module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Colours
public import BlockLaws.Model.Uncentre

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {ι : Type}

/-- Sum of the observations for one word. -/
def total (F : Fin n → Colour k → ι → ℝ) (Z : Paint n k) : ι → ℝ :=
  fun a => ∑ z, F z (Z z) a

/-- Only one coordinate needs to witness nonmembership in the target fibre. -/
def Detects (v : ι → ℝ) (E : Prop) : Prop :=
  (E → v = 0) ∧ (¬ E → ∃ a, v a ≠ 0 ∧ ∃ m : ℤ, v a = (m : ℝ))

theorem wrong_margin (hu : Valid n u) {Z : Paint n k} (hz : ¬ Fits u Z) :
    ∃ c : Fin k, countColour Z (some c) ≠ u (some c) := by
  by_contra! h
  apply hz
  funext a
  cases a with
  | some c => exact h c
  | none =>
    have hh := (count_sum Z).trans hu.2.1.symm
    rw [Fintype.sum_option,Fintype.sum_option] at hh
    simp_rw [h] at hh
    omega

theorem margin_test (hu : Valid n u) (hn : 0 < n) (Z : Paint n k) :
    Detects (total (marginObs n (prob n u)) Z - 0) (Fits u Z) := by
  rw [sub_zero]
  constructor
  · intro hz
    funext a
    exact dev_sum hn hz a
  · intro hz
    obtain ⟨c,hc⟩ := wrong_margin hu hz
    have e : total (marginObs n (prob n u)) Z c =
        (countColour Z (some c) : ℝ) - u (some c) := by
      simp only [total, marginObs, dev, sum_sub_distrib, hit_count, sum_const, card_univ,
        Fintype.card_fin,nsmul_eq_mul, prob_scale hn]
    refine ⟨c, ?_, (countColour Z (some c) : ℤ) - u (some c), ?_⟩
    · rw [e]
      exact sub_ne_zero.mpr (by exact_mod_cast hc)
    · rw [e]
      push_cast
      rfl

theorem joint_test (hu : Valid n u) (hn : 0 < n) (h : Lines A l)
    {X : Paint n i} {Y : Paint n j} (hx : Fits s X) (hy : Fits t Y)
    (x : Block D i j k → ℤ) (Z : Paint n k) :
    let F := observation (slice A (prob n s) (prob n t) X Y) (prob n u)
    Detects (total F Z - rawTarget n l s t u x) (Fits u Z ∧ free A X Y Z = x) := by
  dsimp only
  constructor
  · rintro ⟨hz,rfl⟩
    apply sub_eq_zero.mpr
    funext b
    cases b with
    | inl b => exact raw_blocks hn h hx hy hz b
    | inr c => exact dev_sum hn hz c
  · intro he
    by_cases hz : Fits u Z
    · have hne : ¬ ∀ b, free A X Y Z b = x b :=
        fun e => he ⟨hz,funext e⟩
      obtain ⟨b,hb⟩ := not_forall.mp hne
      refine ⟨.inl b, ?_, free A X Y Z b - x b, ?_⟩
      · simp only [Pi.sub_apply,total,rawTarget,Sum.elim_inl,raw_blocks hn h hx hy hz]
        apply sub_ne_zero.mpr
        intro heq
        have hbc : (free A X Y Z b : ℝ) = x b := sub_left_inj.mp heq
        exact hb (by exact_mod_cast hbc)
      · simp only [Pi.sub_apply,total,rawTarget,Sum.elim_inl,raw_blocks hn h hx hy hz,
          Int.cast_sub]
        ring
    · obtain ⟨c,hc,hm⟩ := (margin_test hu hn Z).2 hz
      exact ⟨.inr c,hc,hm⟩

end
end BlockLaws.Model
