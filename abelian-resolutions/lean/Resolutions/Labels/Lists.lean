module

public import Resolutions.Steps
public import Groups.Labels.Asym

/-!
# Moves and balanced operations together (`StepLists`, theorem 5.2)
-/

@[expose] public section

namespace Resolutions.Lab

open Finset Filter
open Groups (qq Small Signs Forbidden)
open scoped Classical

section
variable {W ι : Type} [DecidableEq W] [DecidableEq ι]

theorem move_pos {x : Move W ι} (ne : x.1.1 ≠ x.1.2) {p : ι × W} (h : x.Pos p) : x.ent p = 1 := by
  obtain ⟨a, b⟩ := h
  have c : p.1 ≠ x.1.2 := a ▸ ne
  unfold Move.ent
  rw [if_pos a, if_neg c, if_pos b]; rfl

theorem move_neg {x : Move W ι} (ne : x.1.1 ≠ x.1.2) {p : ι × W} (h : x.Neg p) : x.ent p = -1 := by
  obtain ⟨a, b⟩ := h
  have c : p.1 ≠ x.1.1 := a ▸ ne.symm
  unfold Move.ent
  rw [if_neg c, if_pos a, if_pos b]; rfl

theorem move_off {x : Move W ι} {p : ι × W} (h : ¬x.Pos p) (h' : ¬x.Neg p) : x.ent p = 0 := by
  unfold Move.Pos at h
  unfold Move.Neg at h'
  unfold Move.ent
  by_cases c : p.2 ∈ x.2
  · rw [if_neg fun q => h ⟨q, c⟩, if_neg fun q => h' ⟨q, c⟩, sub_self, zero_mul]
  · rw [if_neg c, mul_zero]

end

theorem stepLists : StepLists := by
  intro moves labels a ha
  have a0 := ha.1
  have a1 : a ≤ 1 / 100 := le_trans ha.2 (by norm_num)
  obtain ⟨Ck, labels⟩ := labels a ha
  refine ⟨Ck, fun K => ?_⟩
  obtain ⟨Cm, n1, mv⟩ := moves (99 / 100 * a) (by positivity) (by linarith) K
  obtain ⟨C, n2, ops⟩ := labels K
  set Cm' := max Cm 0 with hCm
  have Cm0 : 0 ≤ Cm' := le_max_right _ _
  obtain ⟨n3, big⟩ := eventually_atTop.1 ((Groups.Labels.log_pow_mul_le (2 * (Cm' + 1)) 1
      (x := 1 - 99 / 100 * a) (y := 1 - 98 / 100 * a) (by linarith)).and
    ((Groups.Labels.log_pow_mul_le Cm' 1 (x := 1 - 99 / 100 * a) (y := 1 - a / 13) (by linarith)).and
    ((Groups.Labels.log_ge 1).and (eventually_ge_atTop 1))))
  refine ⟨C, max (max n1 n2) n3, fun W _ _ _ ι _ _ V E Ψ U sg Φ hn S ΨE Ψc supp hs hf => ?_⟩
  have h1 : n1 ≤ Fintype.card W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : n2 ≤ Fintype.card W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨b1, b2, b3, b4⟩ := big _ (le_trans (le_max_right _ _) hn)
  rw [pow_one] at b1 b2
  set n := Fintype.card W with hn'
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast b4
  obtain ⟨M, ml, gen⟩ := mv W ι V E Ψ U sg Φ h1 S ΨE Ψc hs hf
  set z : ℝ := (n : ℝ) ^ (1 - 99 / 100 * a) with hz
  have z0 : 0 ≤ z := by positivity
  have l0 : 0 ≤ Real.log n := by linarith
  have mz : Cm * (z * Real.log n) ≤ Cm' * (z * Real.log n) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  set sg' : ι × W → ℤ := fun p => sg p - ∑ x ∈ M, x.ent p with hsg'
  have used1 : ∀ x ∈ M, ∀ p, x.Pos p ∨ x.Neg p → sg' p = -x.ent p := by
    intro x hx p h
    have s : ∑ y ∈ M, y.ent p = x.ent p := by
      refine sum_eq_single_of_mem x hx fun y hy ne => move_off (fun c => ne ?_) fun c => ne ?_
      · exact ml.one y hy x hx p (Or.inl c) h
      · exact ml.one y hy x hx p (Or.inr c) h
    simp only [hsg']
    rw [s, (ml.out x hx p h).1, zero_sub]
  have free : ∀ p, (∀ x ∈ M, ¬(x.Pos p ∨ x.Neg p)) → sg' p = sg p := by
    intro p h
    have s : ∑ y ∈ M, y.ent p = 0 :=
      sum_eq_zero fun y hy => move_off (fun c => h y hy (Or.inl c)) fun c => h y hy (Or.inr c)
    simp only [hsg']
    rw [s, sub_zero]
  have val' : ∀ p, sg' p = -1 ∨ sg' p = 0 ∨ sg' p = 1 := by
    intro p
    by_cases h : ∃ x ∈ M, x.Pos p ∨ x.Neg p
    · obtain ⟨x, hx, h⟩ := h
      rw [used1 x hx p h]
      rcases h with h | h
      · rw [move_pos (ml.ne x hx) h]; exact Or.inl rfl
      · rw [move_neg (ml.ne x hx) h]; exact Or.inr (Or.inr (by norm_num))
    · rw [free p fun x hx c => h ⟨x, hx, c⟩]; exact hs.val p
  have supp' : ∀ p, sg' p ≠ 0 → p.2 ∈ V := by
    intro p h
    by_cases u : ∃ x ∈ M, x.Pos p ∨ x.Neg p
    · obtain ⟨x, hx, u⟩ := u
      have m : p.2 ∈ x.2 := by
        rcases u with u | u
        exacts [u.2, u.2]
      exact (S.sys.triple x.2 (ml.block x hx).1).1 m
    · rw [free p fun x hx c => u ⟨x, hx, c⟩] at h
      exact supp p h
  have sum2 : z + Cm' * (z * Real.log n) ≤ (n : ℝ) ^ (1 - 98 / 100 * a) := by
    have a' : z ≤ z * Real.log n := le_mul_of_one_le_right z0 b3
    have c : 0 ≤ Cm' * (z * Real.log n) := by positivity
    have e : 2 * (Cm' + 1) * Real.log n * z = 2 * (Cm' * (z * Real.log n)) + 2 * (z * Real.log n) := by ring
    have e' : 2 * (Cm' + 1) * Real.log n * (n : ℝ) ^ (1 - 99 / 100 * a) = 2 * (Cm' + 1) * Real.log n * z := rfl
    have d : 0 ≤ z * Real.log n := by positivity
    linarith
  have zle : z ≤ (n : ℝ) ^ (1 - 98 / 100 * a) := le_trans (le_add_of_nonneg_right (by positivity)) sum2
  have signs : Signs sg' ((n : ℝ) ^ (1 - 98 / 100 * a)) := by
    refine ⟨val', fun i => ?_, fun v => ?_⟩
    · have c : (univ.filter fun v => sg' (i, v) ≠ 0) ⊆ (univ.filter fun v => sg (i, v) ≠ 0) ∪
          univ.filter fun v => ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v) := by
        intro v hv
        rw [mem_union, mem_filter, mem_filter]
        by_cases u : ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v)
        · exact Or.inr ⟨mem_univ _, u⟩
        · rw [mem_filter, free _ fun x hx c => u ⟨x, hx, c⟩] at hv
          exact Or.inl ⟨mem_univ _, hv.2⟩
      have h := (card_le_card c).trans (card_union_le _ _)
      have h' : ((univ.filter fun v => sg' (i, v) ≠ 0).card : ℝ) ≤ (univ.filter fun v => sg (i, v) ≠ 0).card +
          (univ.filter fun v => ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v)).card := by exact_mod_cast h
      linarith [hs.row i, ml.row i]
    · have c : (univ.filter fun i => sg' (i, v) ≠ 0) ⊆ (univ.filter fun i => sg (i, v) ≠ 0) ∪
          univ.filter fun i => ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v) := by
        intro i hi
        rw [mem_union, mem_filter, mem_filter]
        by_cases u : ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v)
        · exact Or.inr ⟨mem_univ _, u⟩
        · rw [mem_filter, free _ fun x hx c => u ⟨x, hx, c⟩] at hi
          exact Or.inl ⟨mem_univ _, hi.2⟩
      have h := (card_le_card c).trans (card_union_le _ _)
      have h' : ((univ.filter fun i => sg' (i, v) ≠ 0).card : ℝ) ≤ (univ.filter fun i => sg (i, v) ≠ 0).card +
          (univ.filter fun i => ∃ x ∈ M, x.Pos (i, v) ∨ x.Neg (i, v)).card := by exact_mod_cast h
      linarith [hs.col v, ml.col v]
  have forb : Forbidden sg' Φ ((n : ℝ) ^ (1 - 98 / 100 * a)) := by
    refine ⟨fun p hp => ?_, fun i => (hf.row i).trans zle, fun v => (hf.col v).trans zle⟩
    rw [free p fun x hx c => (ml.out x hx p c).2 hp]
    exact hf.out p hp
  obtain ⟨l, ol, lgen⟩ := ops W ι V E U sg' Φ h2 S supp' signs forb
  have qn : qq a n * n = (n : ℝ) ^ (1 - a / 13) := by
    unfold Groups.qq
    have n0 : (0 : ℝ) < n := by linarith
    rw [← Real.rpow_add_one n0.ne']; congr 1; ring
  have mm : Cm * (z * Real.log n) ≤ qq a n * n := by
    rw [qn]
    refine mz.trans (le_trans (le_of_eq ?_) b2)
    ring
  have apart : ∀ x ∈ M, ∀ o ∈ l, ∀ p, (x.Pos p → ¬o.Pos p) ∧ (x.Neg p → ¬o.Neg p) := by
    intro x hx o ho p
    refine ⟨fun c d => ?_, fun c d => ?_⟩
    · exact ((ol.sign o ho p).1 d).1 (by rw [used1 x hx p (Or.inl c), move_pos (ml.ne x hx) c])
    · exact ((ol.sign o ho p).2 d).1 (by rw [used1 x hx p (Or.inr c), move_neg (ml.ne x hx) c]; rfl)
  refine ⟨M, l, ⟨⟨ml.ne, ml.block, ml.inj, ml.out, ml.one, fun i => (ml.row i).trans mm, fun v => (ml.col v).trans mm⟩,
    ⟨ol.ok, fun o ho p => ⟨fun c => ?_, fun c => ?_⟩, ol.mult, ol.partner, ol.row, ol.col⟩, apart, fun D hD => ?_⟩⟩
  · obtain ⟨d, e⟩ := (ol.sign o ho p).1 c
    refine ⟨fun q => d ?_, e⟩
    rw [free p fun x hx u => ?_, q]
    rw [(ml.out x hx p u).1] at q
    exact absurd q (by decide)
  · obtain ⟨d, e⟩ := (ol.sign o ho p).2 c
    refine ⟨fun q => d ?_, e⟩
    rw [free p fun x hx u => ?_, q]
    rw [(ml.out x hx p u).1] at q
    exact absurd q (by decide)
  · obtain ⟨Q, QM, hD'⟩ := gen D hD
    obtain ⟨Sl, Sl_sub, clean, ssum⟩ := lgen _ hD'
    refine ⟨Q, QM, Sl, Sl_sub, fun p => ?_, fun p => by rw [ssum p]; ring⟩
    have one : ∀ (P : Move W ι → Prop) [DecidablePred P], (∀ x, P x → x.Pos p ∨ x.Neg p) → (Q.filter P).card ≤ 1 := by
      intro P _ h
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨xQ, xp⟩ := mem_filter.1 hx
      obtain ⟨yQ, yp⟩ := mem_filter.1 hy
      exact ml.one x (QM xQ) y (QM yQ) p (h x xp) (h y yp)
    constructor
    · by_cases h : ∃ x ∈ Q, x.Pos p
      · obtain ⟨x, xQ, xp⟩ := h
        have e : (Sl.filter fun o => o.Pos p) = ∅ :=
          filter_eq_empty_iff.2 fun o ho => (apart x (QM xQ) o (Sl_sub ho) p).1 xp
        rw [e, card_empty, add_zero]
        exact one _ fun _ h => Or.inl h
      · have e : (Q.filter fun x => x.Pos p) = ∅ := filter_eq_empty_iff.2 fun x hx c => h ⟨x, hx, c⟩
        rw [e, card_empty, zero_add]
        exact (clean p).1
    · by_cases h : ∃ x ∈ Q, x.Neg p
      · obtain ⟨x, xQ, xp⟩ := h
        have e : (Sl.filter fun o => o.Neg p) = ∅ :=
          filter_eq_empty_iff.2 fun o ho => (apart x (QM xQ) o (Sl_sub ho) p).2 xp
        rw [e, card_empty, add_zero]
        exact one _ fun _ h => Or.inr h
      · have e : (Q.filter fun x => x.Neg p) = ∅ := filter_eq_empty_iff.2 fun x hx c => h ⟨x, hx, c⟩
        rw [e, card_empty, zero_add]
        exact (clean p).2

end Resolutions.Lab
