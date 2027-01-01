module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Centres
public import BlockLaws.Damping.Main

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

theorem in_cube {ι : Type} {v : ι → ℝ} (hv : v ∈ cube ι) (d : ι) :
    |v d| ≤ Real.pi := abs_le.mpr ⟨hv.1 d, hv.2 d⟩

theorem outer_nonneg (n : ℕ) (c : ℝ) : 0 ≤ outer n c := by unfold outer; positivity

theorem low_outer (n : ℕ) (hc : c ≤ 1 / 128) :
    4 * Real.exp (-(cut n ^ 2) / 128) ≤ outer n c := by
  unfold outer
  rw [← square_cut n]
  gcongr
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (cut n))]

theorem uniform_kernel {ι Ω : Type} [Fintype ι] [Fintype Ω] {p : Ω → ℝ}
    {r : Colour k → ℝ} {M : Matrix ι ι ℝ} {f : Ω → Fin n → Colour k → ι → ℝ} {w v : ι → ℝ}
    {d : ℝ} (hd : 0 ≤ d) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a ≤ 1)
    (h : ∀ a, p a ≠ 0 → ‖kernel M r (f a) w v‖ ≤ d) :
    ‖mixture M r p f w v‖ ≤ d := by
  refine (mix_le hp).trans ?_
  calc
    _ ≤ ∑ a, p a * d := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : p a = 0
      · simp [ha]
      exact mul_le_mul_of_nonneg_left (h a ha) (hp a)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hd hm

namespace Setup

variable (h : Setup A l s t u K C T)
include h

theorem low_margin (hc : c ≤ 1 / 128) (v : Fin k → ℝ)
    (hv : v ∈ cube (Fin k)) (ht : cut n ^ 2 < q (axis n u) v) :
    ‖mixture (axis n u) (prob n u) oneProb (oneReader n u) 0 v‖ ≤ outer n c := by
  have B := h.widths
  have h0 := h.single_central
  have hw : q (axis n u) 0 ≤ cut n ^ 2 := by simpa [Gaussian.q] using sq_nonneg (cut n)
  apply uniform_kernel (outer_nonneg n c) h0.nonneg h0.total_le
  intro a ha
  have he := h0.condition a ha
  exact (Damping.low_kernel h0.law B.hh h.hu.2.2 he.centred_obs
    (fun z d => (he.small _ hw z d).trans B.tiny)
    (Damping.low_margin n (prob n u) v (in_cube hv)) (h0.at_origin hw a ha)
    (h0.above ht a ha) B.radius).trans (low_outer n hc)

theorem low_joint (hc : c ≤ 1 / 128) {w v : Coord D i j k → ℝ}
    (hw : q (both A s t u) w ≤ cut n ^ 2)
    (hv : v ∈ cube (Coord D i j k)) (ht : cut n ^ 2 < q (both A s t u) v)
    (hsmall : ∀ b, |v (.inl b)| ≤ 1 / (4 * C * Real.sqrt n * cut n)) :
    ‖mixture (both A s t u) (prob n u) (screened A s t C) (reader A s t u) w v‖ ≤
      outer n c := by
  have B := h.widths
  have h0 := h.full_central
  apply uniform_kernel (outer_nonneg n c) h0.nonneg h0.total_le
  intro a ha
  have he := h0.condition a ha
  have hg := (has_held ha).2.2
  exact (Damping.low_kernel h0.law B.hh h.hu.2.2 he.centred_obs
    (fun z d => (he.small _ hw z d).trans B.tiny)
    (Damping.low_blocks (prob n u) v hg.1 hsmall (fun d => in_cube hv (.inr d)))
    (h0.at_origin hw a ha) (h0.above ht a ha) B.radius).trans (low_outer n hc)

end Setup

end
end BlockLaws.Resolution
