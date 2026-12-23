module

public import RuskeySavage.Selection.GlobalLaw

@[expose] public section

/-!
# `law_exactL`: the mirror of `law_exactR`

A rightward position that is in no forbidden pair keeps its local conditional law (used for the certificates
at the start of the odd readings).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

namespace IData

variable {D : IData N A}

theorem law_exactL (h : D.Good) {j : Fin N} (hG : ∀ i ω, D.G i j ω = ∅) (ω : Fin N → A) {a : ℕ}
    (ha : a ≤ D.bStart j) :
    marg (ivl a (j.val + 1)) D.law ω = D.pL j ω * marg (ivl a j.val) D.law ω := by
  have hle := bStart_le_self h.mono j
  have hjN := j.isLt
  obtain ⟨n, hn⟩ : ∃ n, a + n = j.val := ⟨j.val - a, by omega⟩
  have e2 : ∀ (m b : ℕ) (ω : Fin N → A), b + m ≤ N →
      marg (ivl b (b + m)) D.law ω = D.Qn m b ω := fun m b ω hm => marg_law h _ _ hm ω
  have e1 : marg (ivl a j.val) D.law ω = D.Qn n a ω := by rw [← hn]; exact e2 _ _ _ (by omega)
  have e3 : marg (ivl a (j.val + 1)) D.law ω = D.Qn (n + 1) a ω := by
    rw [show j.val + 1 = a + (n + 1) by omega]; exact e2 _ _ _ (by omega)
  rw [e1, e3]
  clear e1 e2 e3
  have block : ∀ (m b : ℕ) (ω : Fin N → A), b + m = j.val → b = D.bStart j →
      D.Qn (m + 1) b ω = D.pL j ω * D.Qn m b ω := by
    intro m b ω hm hb
    have hb1 : D.OneBlock b (b + (m + 1)) := by
      intro k l hk hl
      rw [mem_ivl] at hk hl
      have key : ∀ k : Fin N, D.bStart j ≤ k.val → k.val ≤ j.val → D.blk k = D.blk j :=
        fun k h1 h2 => le_antisymm (h.mono h2) ((bStart_le h.mono).1 h1)
      rw [key k (by omega) (by omega), key l (by omega) (by omega)]
    have hb2 : D.OneBlock b (b + m) := oneBlock_sub hb1 le_rfl (by omega)
    rw [D.Qn_block hb1, D.Qn_block hb2, show b + (m + 1) = j.val + 1 by omega, hm]
    unfold pL
    rw [← hb]
    rcases eq_or_ne (marg (ivl b j.val) D.Pi ω) 0 with hz | hz
    · rw [hz, div_zero, zero_mul]
      refine le_antisymm ?_ (marg_nonneg _ h.Pi_nonneg _)
      rw [← hz]
      exact marg_anti (fun k hk => by rw [mem_ivl] at hk ⊢; omega) h.Pi_nonneg _
    · rw [div_mul_cancel₀ _ hz]
  induction n using Nat.strong_induction_on generalizing a ω with
  | _ n ih =>
    rcases ha.eq_or_lt with he | he
    · exact block n a ω hn he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set i : Fin N := ⟨a, by omega⟩ with hi
    have hiv : i.val = a := rfl
    have hjv : j.val = a + (m + 1) := by omega
    have hbl : ¬ D.OneBlock a (a + (m + 2)) := by
      intro hbl
      have := hbl i j (by rw [mem_ivl]; omega) (by rw [mem_ivl]; omega)
      have := (bStart_le h.mono (j := j) (k := i)).2 this.ge
      omega
    have hij : i ≠ j := fun e => by
      have := congrArg Fin.val e; omega
    have f0 := facts h m
    have f1 := facts h (m + 1)
    rw [D.Qn_couple hbl (by omega) hiv hjv, hG, kap_empty]
    set μ := D.Qn m (a + 1) ω with hμ
    rcases (f0.nonneg (a + 1) (by omega) ω).eq_or_lt with hm | hm
    · have s' : ∑ x, D.Qn (m + 1) a (Function.update ω i x) = D.Qn m (a + 1) ω :=
        f1.margL m rfl a (by omega) i hiv ω
      have μ0 : μ = 0 := hm.symm
      rw [show D.Qn m (a + 1) ω = 0 from hm.symm] at s'
      have := (sum_eq_zero_iff_of_nonneg fun y _ => f1.nonneg a (by omega) _).1 s'
        (ω i) (mem_univ _)
      rw [Function.update_eq_self] at this
      rw [μ0, zero_mul, this, mul_zero]
    have prev := ih m (by omega) ω (a := a + 1) (by omega) (by omega)
    have hμ0 : μ ≠ 0 := hm.ne'
    rw [Function.update_eq_self, Function.update_eq_self, prev, ← hμ]
    field_simp

end IData

end Combined.Draw
