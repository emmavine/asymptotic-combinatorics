module

public import PermutationDecompositions.Words.Orbit

@[expose] public section

/-! A short word for each three-cycle and each even permutation. -/

namespace PermutationDecompositions.Words

open Equiv Equiv.Perm Finset

variable {s n c : ℕ} {Γ : Type} [Group Γ]
variable {ι : Γ →* Perm (Fin n)} {T : Finset Γ}

private theorem moved {p : Perm (Fin n)} (hp : p ≠ 1) :
    ∃ a : Fin n, p a ≠ a := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hp)
  exact ⟨a, mem_support.mp ha⟩

theorem three (hn : s+5 ≤ n) (h : Sparse s ι T) (ht : T.Nonempty)
    (p : Perm (Fin n)) (hp : p.IsThreeCycle) :
    HasWord ι T p (4 * n^(2*s) + 2) := by
  obtain ⟨t, ht⟩ := ht
  have hne : ι t ≠ 1 := by
    intro he
    have := h.faithful (he.trans (map_one ι).symm)
    exact h.one (this ▸ ht)
  obtain ⟨a, ha⟩ := moved hne
  have hfixed : 0 < (ι t).supportᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := h.size t ht
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hfixed
  have hz' := notMem_support.mp (mem_compl.mp hz)
  have hza : z ≠ a := by intro he; subst z; contradiction
  have hzb : z ≠ ι t a := fun he => hza ((ι t).injective (hz'.trans he))
  let q := swap z a * swap z (ι t a)
  have hq : q.IsThreeCycle := isThreeCycle_swap_mul_swap_same hza hzb ha.symm
  have he : q = (swap z a * ι t * (swap z a)⁻¹) * (ι t)⁻¹ := by
    unfold q
    rw [swap_inv, mul_assoc (swap z a) (ι t), mul_swap_eq_swap_mul (ι t) z a, hz']
    simp [mul_assoc]
  obtain ⟨π, rfl⟩ := isConj_iff.mp
    (isConj_of_cycleType_eq (hq.cycleType.trans hp.cycleType.symm))
  have hw := (conjugate_generator hn h ht (π * swap z a)).mul
    (conjugate_generator hn h (h.inverse _ ht) π)
  have hw' := hw.mono (m := 4 * n^(2*s) + 2) (by omega)
  rw [he]
  simpa [mul_assoc] using hw'

private theorem common_letter (hc : ∀ p : Perm (Fin n), p.IsThreeCycle → HasWord ι T p c)
    {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) :
    HasWord ι T (swap a b * swap a d) c := by
  by_cases hbd : b = d
  · rw [hbd, swap_mul_self]
    exact HasWord.one
  exact hc _ (isThreeCycle_swap_mul_swap_same hab had hbd)

/-- Insert a cancelling pair to reduce to two products with a common letter. -/
theorem pair (hc : ∀ p : Perm (Fin n), p.IsThreeCycle → HasWord ι T p c)
    {a b d e : Fin n} (hab : a ≠ b) (hde : d ≠ e) :
    HasWord ι T (swap a b * swap d e) (c+c) := by
  by_cases had : a = d
  · subst d
    exact (common_letter hc hab hde).mono (by omega)
  have he : swap a b * swap d e = (swap a b * swap a d) * (swap d a * swap d e) := by
    simp [swap_comm d a, mul_assoc]
  rw [he]
  exact (common_letter hc hab had).mul (common_letter hc (Ne.symm had) hde)

/-- Two swaps reduce the support twice and preserve parity. -/
theorem even_word (hc : ∀ p : Perm (Fin n), p.IsThreeCycle → HasWord ι T p c)
    (p : Perm (Fin n)) (hp : sign p = 1) (m : ℕ) (hm : p.support.card ≤ m) :
    HasWord ι T p (m*c) := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases h1 : p = 1
    · rw [h1]
      exact HasWord.one
    obtain ⟨a, ha⟩ := moved h1
    let q := swap a (p a) * p
    have hq : sign q = -1 := by
      unfold q
      rw [map_mul, sign_swap ha.symm, hp, mul_one]
    have hq1 : q ≠ 1 := by
      intro he
      rw [he, map_one] at hq
      exact (by decide : (1 : ℤˣ) ≠ -1) hq
    have hqsize : q.support.card < p.support.card := card_support_swap_mul ha
    obtain ⟨b, hb⟩ := moved hq1
    let r := swap b (q b) * q
    have hr : sign r = 1 := by
      unfold r
      rw [map_mul, sign_swap hb.symm, hq, Int.units_mul_self]
    have hrsize : r.support.card < q.support.card := card_support_swap_mul hb
    have hw := ih r.support.card (by omega) r hr le_rfl
    have he : swap a (p a) * swap b (q b) * r = p := by
      rw [mul_assoc]
      unfold r
      rw [swap_mul_self_mul]
      unfold q
      rw [swap_mul_self_mul]
    have hprod := (pair hc ha.symm hb.symm).mul hw
    rw [he] at hprod
    refine hprod.mono ?_
    have hl := Nat.mul_le_mul_right c (show r.support.card + 2 ≤ m by omega)
    rw [Nat.add_mul, two_mul] at hl
    omega

end PermutationDecompositions.Words
