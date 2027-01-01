module

/- Adapted from ProperPlex/Diagonal/Test.lean of the library ProperPlex. -/

public import Splitting.Port.Rows.Total

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Z : ℝ} {e f : E} {i j : Fin m} {v : V}

def mark (i j : Fin m) : ℝ := if j = i then 1 else 0

def test (b i : Fin m) (v : V) : Angles b V :=
  fun j u => if v = u then (mark i j.val - mark i b) / (2 * Real.pi) else 0

theorem test_apply (b i j : Fin m) (v u : V) :
    extend (test b i v) j u =
      if v = u then (mark i j - mark i b) / (2 * Real.pi) else 0 := by
  by_cases hj : j = b
  · subst j; simp
  rw [extend_ne _ hj]
  rfl

theorem test_angle (b : Fin m) (A : E → Finset V) (i j : Fin m) (v : V) (f : E) :
    radians A (test b i v) f j = if v ∈ A f then mark i j - mark i b else 0 := by
  simp only [radians,cell,cellSum,test_apply,sum_ite_eq]
  split
  · exact mul_div_cancel₀ _ (by positivity)
  rw [mul_zero]

theorem test_center (hl : Law A n r ρ α k b D G p) (i j : Fin m) (v : V) (f : E) :
    form A p f j (test b i v) = if v ∈ A f then mark i j - p f i else 0 := by
  by_cases hv : v ∈ A f
  · have hh : (∑ l, p f l * mark i l) = p f i := by
      simp [mark,mul_ite]
    simp only [form,centered,mean,test_angle,if_pos hv,mul_sub,sum_sub_distrib,
      ← sum_mul,hl.total,hh]
    ring
  simp [form,centered,mean,test_angle,hv]

theorem form_mean (hl : Law A n r ρ α k b D G p) (x : Angles b V) (e : E) :
    ∑ i, p e i * form A p e i x = 0 := centered_mean (hl.total _) _

theorem form_zero (hl : Law A n r ρ α k b D G p) (x : Angles b V) (i : Fin m)
    (hf : f ∉ D) : p f i * form A p f i x = 0 := by
  by_cases hi : i = b
  · subst i
    have hh := form_mean hl x f
    rw [sum_eq_single b] at hh
    · exact hh
    · intro j _ hj
      rw [hl.zero _ hf _ hj,zero_mul]
    · simp
  · rw [hl.zero _ hf _ hi,zero_mul]

theorem gram_full (hl : Law A n r ρ α k b D G p) (x y : Angles b V) :
    gram A D p x y = gram A univ p x y := by
  apply sum_subset (subset_univ D)
  intro f _ hf
  exact sum_eq_zero fun j _ => by rw [form_zero hl x _ hf,zero_mul]

theorem gram_test (hl : Law A n r ρ α k b D G p) (x : Angles b V) (i : Fin m) (v : V) :
    gram A D p x (test b i v) = ∑ f ∈ star A v, p f i * form A p f i x := by
  rw [gram_full hl,gram,star,sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases hv : v ∈ A f
  · simp only [test_center hl,if_pos hv,mul_sub,sum_sub_distrib,← sum_mul,form_mean hl,
      zero_mul,sub_zero]
    simp [mark,mul_ite]
  simp [test_center hl,hv]

theorem Directions.star_eval (U : Directions b A q w D p) (hl : Law A n r ρ α k b D G p)
    (e : E) (i : Fin m) {v : V} (hv : v ∈ A e) :
    ∑ f ∈ ProperPlex.star A v, p f i * form A p f i (U.u e i) = 1 - p e i := by
  rw [← gram_test hl,U.represents,test_center hl,if_pos hv]
  simp [mark]

end

end ProperPlex.Covariance
