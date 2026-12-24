module

public import OneFactorizations.Cumulants.Cumulant

/-!
# Small cumulants from a product formula

If `f_N(S) = ∏_{∅ ≠ Y ⊆ S} (1 + t_Y(N))` with `t_Y = O(N^{-(χ(Y)-1)})`, `χ` the number of labels met, then the cumulant
of `f_N` on `S` is `O(N^{-(χ(S)-1)})`. The factors are added one at a time.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset Filter Asymptotics
open OneFactorizations.Cumulants
open OneFactorizations.Cumulants.SF

variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] {lab : α → β}

/-- The cumulants are small. -/
def SmallCum (lab : α → β) (f : ℕ → SF α) : Prop :=
  (∀ N, f N ∅ = 1) ∧ ∀ S : Finset α, S.Nonempty → Ord (chi lab S - 1) fun N => cum (f N) S

/-- A scalar as a set function. -/
def sc (t : ℝ) : SF α := fun S => if S = ∅ then t else 0

omit [Fintype α] in
lemma sc_mul (t : ℝ) (g : SF α) (S : Finset α) : (sc t * g : SF α) S = t * g S := by
  rw [SF.mul_apply, sum_eq_single ∅]
  · simp [sc]
  · intro T _ hT; simp [sc, hT]
  · simp

omit [Fintype α] in
lemma D_sc (c : α) (t : ℝ) : SF.D c (sc t) = 0 := by
  refine SF.ext fun S => ?_
  rw [D_apply]
  split_ifs with h
  · have : S ≠ ∅ := fun e => by subst e; exact absurd h (notMem_empty _)
    simp [sc, this]; rfl
  · rfl

/-- Restriction to the sets which contain `Y`. -/
def DD (Y : Finset α) (f : SF α) : SF α := fun S => if Y ⊆ S then f S else 0

lemma exists_quotient {f : ℕ → SF α} (hf : SmallCum lab f) {B : Finset α} :
    ∀ Y : Finset α, (∀ y ∈ Y, ∀ b ∈ B, lab b ≠ lab y) →
      ∃ E : ℕ → SF α, Cls lab B E ∧ ∀ N, DD Y (f N) = f N * E N := by
  intro Y
  induction Y using Finset.induction with
  | empty =>
    intro _
    refine ⟨fun _ => 1, fun T => ?_, fun N => ?_⟩
    · simp only [SF.one_apply]
      split_ifs with h
      · subst h; exact ord_const 1
      · exact isBigO_zero _ _
    · rw [mul_one]; exact SF.ext fun S => if_pos (empty_subset S)
  | insert y Y _ ih =>
    intro hY
    obtain ⟨E, hE, h⟩ := ih fun z hz => hY z (mem_insert_of_mem hz)
    have hK : Cls lab B fun N => SF.D y (cum (f N)) := by
      intro T
      simp only [D_apply]
      split_ifs with hy
      · refine (hf.2 T ⟨y, hy⟩).mono ?_
        have : chi lab (T ∩ B) + 1 ≤ chi lab T := by
          unfold chi
          rw [← card_insert_of_notMem (a := lab y)]
          · refine card_le_card fun b hb => ?_
            rcases mem_insert.1 hb with rfl | hb
            · exact mem_image_of_mem _ hy
            · exact image_subset_image inter_subset_left hb
          · intro h'
            obtain ⟨b, hb, e⟩ := mem_image.1 h'
            exact hY y (mem_insert_self _ _) b (mem_inter.1 hb).2 e
        omega
      · exact isBigO_zero _ _
    refine ⟨fun N => SF.D y (cum (f N)) * E N + SF.D y (E N), fun T => ((hK.mul hE) T).add (hE.D y T), fun N => ?_⟩
    have e : DD (insert y Y) (f N) = SF.D y (DD Y (f N)) := by
      refine SF.ext fun S => ?_
      rw [D_apply]
      unfold DD
      simp only [insert_subset_iff]
      by_cases h1 : y ∈ S <;> by_cases h2 : Y ⊆ S <;> simp [h1, h2]
    rw [e, h N, D_mul, ← mul_D_cum (hf.1 N) y]
    ring

/-- One more factor. -/
lemma SmallCum.step {f : ℕ → SF α} (hf : SmallCum lab f) {Y : Finset α} (hY : Y.Nonempty) {t : ℕ → ℝ}
    (ht : Ord (chi lab Y - 1) t) :
    SmallCum lab fun N => (fun S => f N S * (1 + if Y ⊆ S then t N else 0) : SF α) := by
  set B : Finset α := univ.filter fun b => lab b ∉ Y.image lab with hB
  obtain ⟨E, hE, h⟩ := exists_quotient hf (B := B) Y fun y hy b hb e =>
    (mem_filter.1 hb).2 (e ▸ mem_image_of_mem _ hy)
  have hE0 : ∀ N S, ¬Y ⊆ S → E N S = 0 := by
    intro N S hS
    have e : E N = SF.inv (f N) * DD Y (f N) := by
      rw [h N, ← mul_assoc, mul_comm (SF.inv _), SF.mul_inv (hf.1 N), one_mul]
    rw [e, SF.mul_apply]
    refine sum_eq_zero fun T _ => ?_
    unfold DD
    rw [if_neg fun h' => hS (h'.trans sdiff_subset), mul_zero]
  have hY0 : ¬Y ⊆ ∅ := fun h' => hY.ne_empty (subset_empty.1 h')
  set f' : ℕ → SF α := fun N S => f N S * (1 + if Y ⊆ S then t N else 0) with hf'
  have hf0 : ∀ N, f' N ∅ = 1 := fun N => by simp only [hf']; rw [hf.1 N, if_neg hY0]; norm_num
  have hcum : ∀ N S, S.Nonempty → cum (f' N) S = cum (f N) S + t N * E N S := by
    intro N S hS
    obtain ⟨c, hc⟩ := hS
    have e1 : f' N = f N + sc (t N) * (f N * E N) := by
      refine SF.ext fun U => ?_
      rw [SF.add_apply, sc_mul, ← h N]
      simp only [hf', DD]
      split_ifs <;> ring
    have e2 : (E N) * SF.D c (E N) = 0 := by
      refine SF.ext fun U => ?_
      rw [SF.mul_apply]
      refine sum_eq_zero fun T _ => ?_
      by_cases h1 : Y ⊆ T
      · rw [D_apply]
        obtain ⟨y, hy⟩ := hY
        rw [hE0 N (U \ T) fun h2 => (Finset.mem_sdiff.1 (h2 hy)).2 (h1 hy)]
        simp
      · rw [hE0 N T h1, zero_mul]
    suffices hs : f' N * SF.D c (cum (f N) + sc (t N) * E N) = SF.D c (f' N) by
      rw [← cum_unique (hf0 N) hc hs, SF.add_apply, sc_mul]
    have hadd : ∀ g g' : SF α, SF.D c (g + g') = SF.D c g + SF.D c g' := fun g g' => SF.ext fun U => by
      simp only [D_apply, SF.add_apply]; split_ifs <;> simp
    have e3 := mul_D_cum (hf.1 N) c
    rw [e1, hadd, hadd, D_mul, D_sc, D_mul, D_sc, D_mul, ← e3]
    linear_combination (sc (t N) * sc (t N) * f N) * e2
  refine ⟨hf0, fun S hS => ?_⟩
  simp only [hcum _ S hS]
  refine IsBigO.add (hf.2 S hS) ?_
  by_cases hYS : Y ⊆ S
  · refine (ht.mul (hE S)).mono ?_
    have h1 : chi lab S ≤ chi lab Y + chi lab (S ∩ B) := by
      unfold chi
      refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hb
      by_cases h' : lab s ∈ Y.image lab
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_image_of_mem _ (mem_inter.2 ⟨hs, mem_filter.2 ⟨mem_univ _, h'⟩⟩))
    have h2 : 1 ≤ chi lab Y := card_pos.2 (hY.image _)
    omega
  · simp only [hE0 _ S hYS, mul_zero]
    exact isBigO_zero _ _

/-- The constant function `1`. -/
def oneF : SF α := fun _ => 1

/-- Its cumulant. -/
def oneK : SF α := fun S => if S.card = 1 then 1 else 0

lemma smallCum_one : SmallCum lab fun _ => (oneF : SF α) := by
  refine ⟨fun _ => rfl, fun S hS => ?_⟩
  have : ∀ S : Finset α, S.Nonempty → cum (oneF : SF α) S = oneK S := by
    intro S hS
    obtain ⟨c, hc⟩ := hS
    refine (cum_unique (f := (oneF : SF α)) rfl hc ?_).symm
    refine SF.ext fun U => ?_
    rw [mul_comm, SF.mul_apply, D_apply]
    simp only [oneF, mul_one, D_apply]
    split_ifs with hU
    · rw [sum_eq_single {c}]
      · simp [oneK]
      · intro T _ hT
        split_ifs with h1
        · unfold oneK
          rw [if_neg]
          intro h2
          obtain ⟨a, rfl⟩ := card_eq_one.1 h2
          rw [mem_singleton] at h1; subst h1; exact hT rfl
        · rfl
      · intro h; exact absurd (mem_powerset.2 (singleton_subset_iff.2 hU)) h
    · refine sum_eq_zero fun T hT => ?_
      rw [if_neg fun h => hU (mem_powerset.1 hT h)]
  simp only [this S hS, oneK]
  split_ifs with h
  · have : chi lab S ≤ 1 := by rw [← h]; exact card_image_le
    exact (ord_const 1).mono (by omega)
  · exact isBigO_zero _ _

/-- **Small cumulants from the product formula.** -/
theorem smallCum_prod (t : Finset α → ℕ → ℝ) (ht : ∀ Y, Y.Nonempty → Ord (chi lab Y - 1) (t Y)) :
    SmallCum lab fun N => (fun S => ∏ Y ∈ S.powerset.erase ∅, (1 + t Y N) : SF α) := by
  have key : ∀ A : Finset (Finset α), (∀ Y ∈ A, Y.Nonempty) →
      SmallCum lab fun N => (fun S => ∏ Y ∈ A, (1 + if Y ⊆ S then t Y N else 0) : SF α) := by
    intro A
    induction A using Finset.induction with
    | empty => intro _; simp only [prod_empty]; exact smallCum_one
    | insert Y A hYA ih =>
      intro hA
      have h := (ih fun Z hZ => hA Z (mem_insert_of_mem hZ)).step (hA Y (mem_insert_self _ _))
        (ht Y (hA Y (mem_insert_self _ _)))
      have e : ∀ (N : ℕ) (S : Finset α), ∏ Z ∈ insert Y A, (1 + if Z ⊆ S then t Z N else 0) =
          (∏ Z ∈ A, (1 + if Z ⊆ S then t Z N else 0)) * (1 + if Y ⊆ S then t Y N else 0) := fun N S => by
        rw [prod_insert hYA, mul_comm]
      simp only [e]
      exact h
  have h := key (univ.erase ∅) fun Y hY => nonempty_iff_ne_empty.2 (ne_of_mem_erase hY)
  have e : ∀ (N : ℕ) (S : Finset α), ∏ Y ∈ (univ : Finset (Finset α)).erase ∅, (1 + if Y ⊆ S then t Y N else 0) =
      ∏ Y ∈ S.powerset.erase ∅, (1 + t Y N) := by
    intro N S
    symm
    refine prod_subset_one_on_sdiff (erase_subset_erase _ (subset_univ _)) (fun Y hY => ?_) fun Y hY => ?_
    · rw [Finset.mem_sdiff, mem_erase, mem_erase, mem_powerset, not_and] at hY
      rw [if_neg (hY.2 hY.1.1), add_zero]
    · rw [mem_erase, mem_powerset] at hY
      rw [if_pos hY.2]
  simp only [e] at h
  exact h

end TwoFactorizations.Taylor
