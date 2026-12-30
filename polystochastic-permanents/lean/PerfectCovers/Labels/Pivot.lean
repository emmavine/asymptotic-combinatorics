module

public import PerfectCovers.Labels.Fourier

@[expose] public section

/-! Recovering characters from relative phases at one reference letter. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

variable {s : H → Fin n → ℂ}

def rel (s : H → Fin n → ℂ) (t x : Fin n) (g : H) := s g x * conj (s g t)

def loss (s : H → Fin n → ℂ) (c : H → H → ℂ) (x : Fin n) (g h : H) :=
  ‖s (g+h) x - c g h * (s g x * s h x)‖^2

theorem rel_gap {a b d e : ℂ} (ha : ‖a‖ = 1) (he : ‖e‖ = 1) :
    ‖a*conj d - b*conj e‖^2 ≤ 2*(‖a-b‖^2+‖d-e‖^2) := by
  have ht := square_split (a*conj d) (a*conj e) (b*conj e)
  rw [← mul_sub,← sub_mul,← map_sub,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_conj,ha,he,one_mul,mul_one,add_comm] at ht
  exact ht

theorem response (hs : ∀ g x, ‖s g x‖ = 1) (c : H → H → ℂ) (hc : ∀ g h, ‖c g h‖ = 1)
    (t x : Fin n) (g h : H) :
    ‖rel s t x g * rel s t x h - rel s t x (g+h)‖^2 ≤
      2*(loss s c x g h + loss s c t g h) := by
  have he : rel s t x g * rel s t x h =
      c g h * (s g x * s h x) * conj (c g h * (s g t * s h t)) := by
    rw [map_mul,map_mul]
    conv_lhs => rw [← one_mul (rel _ _ _ _ * _), ← Local.mul_conj_eq (hc g h)]
    unfold rel
    ring
  rw [he,norm_sub_rev]
  exact rel_gap (hs (g+h) x) (by simp [norm_mul,hs,hc])

theorem average_pivot (hn : 0 < n) (hs : ∀ g x, ‖s g x‖ = 1)
    (he : ∀ g h, Block (s (g+h)) (s g*s h) M) :
    ∃ t, ∑ x, ∑ g, ∑ h, ‖rel s t x g * rel s t x h - rel s t x (g+h)‖^2 ≤
      4*M*(Fintype.card H:ℝ)^2 := by
  unfold Block at he
  choose c hc hB using he
  let R := fun x => ∑ g, ∑ h, loss s c x g h
  have hu : ∑ x, R x ≤ M*(Fintype.card H:ℝ)^2 := by
    unfold R
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : H, ∑ _ : H, M := by
        apply sum_le_sum
        intro g _
        rw [sum_comm]
        exact sum_le_sum fun h _ => hB g h
      _ = _ := by simp; ring
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨t,_,ht⟩ := exists_min_image univ R univ_nonempty
  refine ⟨t,?_⟩
  calc
    _ ≤ ∑ x, 4*R x := by
      refine sum_le_sum fun x hx => ?_
      apply le_trans (sum_le_sum (fun g _ => sum_le_sum fun h _ => response hs c hc t x g h))
      simp only [← mul_sum,sum_add_distrib]
      change 2*(R x + R t) ≤ _
      linarith [ht x hx]
    _ ≤ _ := by rw [← mul_sum]; linarith only [hu]

def phase_cost (s : H → Fin n → ℂ) (t : Fin n) (a : Fin n → AddChar H ℂ) (g : H) :=
  ∑ x, ‖s g x - s g t * a x g‖^2

theorem decoded_mean (hn : 0 < n) (hs : ∀ g x, ‖s g x‖ = 1)
    (he : ∀ g h, Block (s (g+h)) (s g*s h) M) :
    ∃ t a, ∑ g, phase_cost s t a g ≤ 4*M*Fintype.card H := by
  obtain ⟨t,ht⟩ := average_pivot hn hs he
  choose a ha using fun x => closest (rel s t x) (by intro h; simp [rel,norm_mul,hs])
  refine ⟨t,a,?_⟩
  have hh (g : H) (x : Fin n) :
      ‖s g x - s g t * a x g‖ = ‖rel s t x g - a x g‖ := by
    conv_rhs => rw [← one_mul ‖_ - _‖,← hs g t,← norm_mul]
    rw [rel,mul_sub,mul_left_comm (s g t), Local.mul_conj_eq (hs g t),mul_one]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card H:ℝ))
  simp only [phase_cost,hh]
  rw [sum_comm,mul_sum]
  exact ((sum_le_sum fun x _ => ha x).trans ht).trans_eq (by ring)

end Labelling

end

end PerfectCovers
