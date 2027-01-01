module

public import ProperPlex.Probabilities.Fits

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

variable {X : Finset V} {B : Finset E}

theorem weight_eval (A : E → Finset V) (q : ℕ) (G : Finset E) (e : E) :
    ∑ f ∈ G, (weight A q f e : ℝ) =
    (∑ v ∈ A e, (degree A G v : ℝ)) - if e ∈ G then (q : ℝ) else 0 := by
  simp_rw [fun f => weight_symm A q f e]
  simp only [weight,Int.cast_sub,Int.cast_natCast,apply_ite Int.cast, Int.cast_zero,
    sum_sub_distrib,sum_ite_eq,← Nat.cast_sum,overlaps,degree]

theorem retained_zero (A : E → Finset V) (B : Finset E) {v : V} (hv : v ∈ X) :
    degree A (retained A X B) v = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨he,hv'⟩ := mem_filter.mp he
  exact disjoint_left.mp (mem_retained.mp he).1 hv' hv

theorem degree_loss (hr : regular A ρ) (G : Finset E) (v : V) :
    (star A v \ G).card + degree A G v = ρ := by
  have he : G.filter (fun e => v ∈ A e) = star A v ∩ G := by
    ext e
    simp [and_comm]
  rw [degree, he, card_sdiff_add_card_inter, hr v]

theorem scale_degree (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) (v : V) :
    |(degree A (retained A s.X s.B) v : ℝ) - (if v ∈ s.X then 0 else (ρ : ℝ))| *
      (r : ℝ)^3 ≤ 6 * ρ := by
  by_cases hv : v ∈ s.X
  · simp [hv,retained_zero A s.B hv]
  rw [if_neg hv]
  obtain ⟨hl,hd⟩ := retain_loss hg.linear h.included hv
  have hx : s.X.card * r^3 ≤ n := by
    apply (Nat.mul_le_mul_right _ (h.letter_bound (by have := hs.large; omega))).trans
    rw [show r^24 * r^3 = r^27 by ring]
    exact hs.pow_le (by decide)
  have he := degree_loss hg.reg (retained A s.X s.B) v
  have ht : (star A v \ retained A s.X s.B).card * r^3 ≤ 6 * ρ := by
    apply (Nat.mul_le_mul_right _ hl).trans
    rw [Nat.add_mul]
    have := hg.degree_lo
    omega
  have h' : (degree A (retained A s.X s.B) v : ℝ) - ρ =
      -((star A v \ retained A s.X s.B).card : ℝ) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast at hh
    linarith
  rw [h',abs_neg,Nat.abs_cast]
  exact_mod_cast ht

theorem degree_sum (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) (e : E) :
    |(∑ v ∈ A e, (degree A (retained A s.X s.B) v : ℝ)) -
      ((A e \ s.X).card : ℝ) * ρ| * (r : ℝ)^3 ≤ 18 * ρ := by
  have he : ((A e \ s.X).card : ℝ) * ρ =
      ∑ v ∈ A e, if v ∈ s.X then 0 else (ρ : ℝ) := by
    rw [show A e \ s.X = (A e).filter fun v => v ∉ s.X by ext; simp]
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    simp
  rw [he,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [sum_mul]
  apply (sum_le_sum fun v (_ : v ∈ A e) => scale_degree hs hg h v).trans
  rw [sum_const,nsmul_eq_mul,hg.three]
  norm_num
  linarith

end

end ProperPlex.Probabilities
