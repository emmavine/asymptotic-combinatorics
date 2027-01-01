module

/- Adapted from ProperPlex/Low/Test.lean of the library ProperPlex. -/

public import Splitting.Port.Low.Size

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

def pick (i j : Fin m) : ℝ := if j = i then 3 else 0

def test (b i : Fin m) : Angles b V :=
  fun j _ => (pick i j - pick i b) / (6 * Real.pi)

theorem test_le (i : Fin m) (j : Free b) (v : V) :
    |test b i j v| ≤ 1 := by
  rw [test,abs_div,abs_of_pos (by positivity : 0 < 6*Real.pi),
    div_le_iff₀ (by positivity : 0 < 6*Real.pi),abs_le]
  unfold pick
  split_ifs <;> constructor <;> linarith only [Real.pi_gt_three]

theorem test_rad (ht : triples A) (e : E) (i j : Fin m) :
    radians A (test b i) e j = pick i j - pick i b := by
  by_cases hj : j = b
  · subst j; simp
  rw [radians,cell,extend_ne _ hj]
  simp only [cellSum,test,sum_const,nsmul_eq_mul,ht e,Nat.cast_ofNat]
  field_simp
  ring

theorem Low.test_slope (h : Low A D r a) (hs : Scale n r) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (i : Fin m) :
    Fourier.slope A D p (angles a) (test b i) = 6 * ∑ e ∈ D, p e i * noise A p a e i := by
  rw [Fourier.slope,mul_sum]
  refine sum_congr rfl fun e he => ?_
  simp_rw [h.diff hs he,increment,test_rad ht,sub_sub_sub_cancel_right,
    cov_pairs (hl.total e),cov_raw (hl.total e)]
  rw [sum_eq_single i (fun j _ hj => by simp [pick,hj]) (by simp)]
  simp only [noise,pick,if_true]
  ring

def Stationary (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a : Domain b V M) (δ : ℝ) : Prop :=
  ∀ x : Angles b V, (∀ i v, |x i v| ≤ 1) → |Fourier.slope A D p (angles a) x| ≤ δ

theorem Low.tilt_sum (h : Low A D r a) (hs : Scale n r) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (hz : Stationary A D p a (1 / (r : ℝ))) (i : Fin m) :
    |∑ e, tilt A D p a (e,i)| ≤ 1 / (r : ℝ) := by
  have he := hz (test b i) (test_le i)
  rw [h.test_slope hs ht hl,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)] at he
  rw [← sum_subset (subset_univ D)]
  · rw [sum_congr rfl (g := fun e => -(p e i * noise A p a e i) / 2)
      (fun e he => by simp [tilt,he]),← sum_div,sum_neg_distrib,abs_div,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [he,abs_nonneg (∑ e ∈ D, p e i * noise A p a e i)]
  · exact fun e _ he => by simp [tilt,he]

end

end ProperPlex.Central
