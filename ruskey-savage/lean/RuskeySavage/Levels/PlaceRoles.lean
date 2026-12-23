module

public import RuskeySavage.Levels.Preparation
public import RuskeySavage.Levels.SuccessfulRows

@[expose] public section

/-!
# Roles of the places

`Coords`: every active place `p` is the place of the piece `pc p` on the side `sn p`. In the outcome `ω` the place `p`
has the role `ρ = (exit?, level)` if its piece has the role `need (sn p) ρ`. `rows_places`: concentration of the
number of rows of protected positions whose privileged places receive prescribed roles.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel
open Classical

variable {n : ℕ} {ι : Type} [Fintype ι] {k : ℕ}

/-- Piece and side of the active places. -/
structure Coords (P : Finset (Sym2 (V n))) (pa pb : ι → Place n) (pc : Place n → ι) (sn : Place n → Bool) :
    Prop where
  eq : ∀ p, Active P p → sd pa pb (sn p) (pc p) = p

/-- The role of a piece that gives the role `ρ` to its place on the side `s`. -/
def need (s : Bool) (ρ : Bool × ZMod k) : Bool × ZMod k := (if ρ.1 then s else !s, ρ.2)

lemma need_inj {s : Bool} {ρ ρ' : Bool × ZMod k} (h : need s ρ = need s ρ') : ρ = ρ' := by
  obtain ⟨e, i⟩ := ρ
  obtain ⟨e', i'⟩ := ρ'
  simp only [need, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  refine Prod.ext ?_ rfl
  cases s <;> cases e <;> cases e' <;> simp at h1 ⊢

/-- The place `p` has the role `ρ` in the outcome `ω`. -/
def PlRole {T : Type} (R : RoleSys ι T k) (pc : Place n → ι) (sn : Place n → Bool) (ω : R.Pr.Outcome) (p : Place n)
    (ρ : Bool × ZMod k) : Prop := R.rl ω (pc p) = need (sn p) ρ

section

variable {P : Finset (Sym2 (V n))} {pa pb : ι → Place n} {pc : Place n → ι} {sn : Place n → Bool}
  (hI : PcIdx P pa pb) (hc : Coords P pa pb pc sn)
include hI hc

lemma Coords.sd (x : ι) (s : Bool) : pc (sd pa pb s x) = x ∧ sn (sd pa pb s x) = s :=
  hI.inj _ _ _ _ (hc.eq _ (hI.active x s))

/-- Two active places with the same piece are equal or form this piece. -/
lemma Coords.same {p q : Place n} (hp : Active P p) (hq : Active P q) (h : pc p = pc q) :
    p = q ∨ SamePiece P p q := by
  by_cases hs : sn p = sn q
  · left; rw [← hc.eq p hp, ← hc.eq q hq, h, hs]
  · right
    have h1 := hI.samePiece (pc p) (sn p)
    rw [hc.eq p hp] at h1
    have h2 : (!sn p) = sn q := by revert hs; cases sn p <;> cases sn q <;> simp
    rw [h2, h, hc.eq q hq] at h1; exact h1

end

/-! ## Rows of protected positions -/

/-- **Rows of positions.** `f j s` is the `j`-th position of the row `s`, and `ρ s j` the prescribed role. -/
theorem rows_places {T L : Type} {P : Finset (Sym2 (V n))} {pa pb : ι → Place n} {pc : Place n → ι}
    {sn : Place n → Bool} (hI : PcIdx P pa pb) (hc : Coords P pa pb pc sn) {R : RoleSys ι T k} {u v : ι → T}
    {N₁ : ℕ} {c : ℝ} (hR : R.OK u v N₁ c) (hc0 : 0 < c) (hN : 0 < N₁) (priv : V n → Bool) (S : Finset L)
    (f : Fin 3 → L → V n) (ρ : L → Fin 3 → Bool × ZMod k) (hf : ∀ j, Function.Injective (f j))
    (hact : ∀ s ∈ S, ∀ j, Active P (pv priv (f j s)) ∧ pc (pv priv (f j s)) ∉ R.rest)
    (hdif : ∀ s ∈ S, ∀ j j', ¬ SamePiece P (pv priv (f j s)) (pv priv (f j' s)))
    (hρ : ∀ s ∈ S, ∀ j j', f j s = f j' s → ρ s j = ρ s j') (hS : S.Nonempty) :
    R.Pr.prob (fun ω => (cntS R S (fun s j => pc (pv priv (f j s)))
      (fun s j => need (sn (pv priv (f j s))) (ρ s j)) ω : ℝ) < c / 2 * S.card) ≤
      2 * Real.exp (-(c ^ 2 * S.card / (36 * N₁))) := by
  have h := rows_prob hR S (fun s j => pc (pv priv (f j s))) (fun s j => need (sn (pv priv (f j s))) (ρ s j))
    (μ := 6) hc0 (fun s hs j j' h => ?_) (fun s hs j => (hact s hs j).2) (fun x => ?_) hS (by omega)
  · refine h.trans (le_of_eq ?_)
    congr 4; push_cast; ring
  · -- same piece: same position
    have h1 : f j s = f j' s := by
      rcases hc.same hI (hact s hs j).1 (hact s hs j').1 h with h1 | h1
      · exact congrArg Prod.fst h1
      · exact absurd h1 (hdif s hs j j')
    rw [h1, hρ s hs j j' h1]
  · -- a piece has two places, and each of them occurs at most once for each `j`
    have h1 : (S.filter fun s => ∃ j, pc (pv priv (f j s)) = x) ⊆
        (univ : Finset (Fin 3 × Bool)).biUnion fun q => S.filter fun s => f q.1 s = (sd pa pb q.2 x).1 := by
      intro s hs
      obtain ⟨h1, j, h2⟩ := mem_filter.1 hs
      refine mem_biUnion.2 ⟨(j, sn (pv priv (f j s))), mem_univ _, mem_filter.2 ⟨h1, ?_⟩⟩
      show f j s = (sd pa pb (sn (pv priv (f j s))) x).1
      rw [← h2, hc.eq _ (hact s h1 j).1]; rfl
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans ?_))
    · refine card_le_one.2 fun s hs s' hs' => hf q.1 ?_
      rw [(mem_filter.1 hs).2, (mem_filter.1 hs').2]
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num

/-- What a successful row means. -/
lemma succ_iff {T L : Type} {R : RoleSys ι T k} {pc : Place n → ι} {sn : Place n → Bool} {priv : V n → Bool}
    {f : Fin 3 → L → V n} {ρ : L → Fin 3 → Bool × ZMod k} {ω : R.Pr.Outcome} {s : L} :
    Succ R (fun s j => pc (pv priv (f j s))) (fun s j => need (sn (pv priv (f j s))) (ρ s j)) ω s ↔
      ∀ j, PlRole R pc sn ω (pv priv (f j s)) (ρ s j) := Iff.rfl

/-! ## Sectors -/

/-- A sector: level of the exits, type of the exits. -/
abbrev Sct (k : ℕ) := ZMod k × (Bool × Bool)

/-- Role, in the sector `γ`, of the places of parity `e`. -/
def secρ (γ : Sct k) (e : Bool) : Bool × ZMod k := if e = γ.2.2 then (true, γ.1) else (false, γ.1 + 1)

/-- The place `p` belongs to the sector `γ`. -/
def SecAct {T : Type} (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (R : RoleSys ι T k) (pc : Place n → ι)
    (sn : Place n → Bool) (ω : R.Pr.Outcome) (γ : Sct k) (p : Place n) : Prop :=
  Active P p ∧ regBit o p.1 = γ.2.1 ∧ PlRole R pc sn ω p (secρ γ (ptype o p).2)

/-- Exit, entry and level of the pieces in the outcome `ω`. -/
def oOut {T : Type} (R : RoleSys ι T k) (pa pb : ι → Place n) (ω : R.Pr.Outcome) (x : ι) : Place n :=
  sd pa pb (R.rl ω x).1 x

def oInn {T : Type} (R : RoleSys ι T k) (pa pb : ι → Place n) (ω : R.Pr.Outcome) (x : ι) : Place n :=
  sd pa pb (!(R.rl ω x).1) x

def oLev {T : Type} (R : RoleSys ι T k) (ω : R.Pr.Outcome) (x : ι) : ZMod k := (R.rl ω x).2

section Sec

variable {T : Type} {o : Option (Fin n)} {P : Finset (Sym2 (V n))} {pa pb : ι → Place n} {pc : Place n → ι}
  {sn : Place n → Bool} {R : RoleSys ι T k} (hI : PcIdx P pa pb) (hc : Coords P pa pb pc sn)
include hI hc

/-- The roles of `LevelData`. -/
lemma plRole_iff (ω : R.Pr.Outcome) {p : Place n} (hp : Active P p) (ρ : Bool × ZMod k) :
    PlRole R pc sn ω p ρ ↔ HasRole (oInn R pa pb ω) (oOut R pa pb ω) (oLev R ω) p ρ := by
  obtain ⟨e, i⟩ := ρ
  constructor
  · intro h
    unfold PlRole need at h
    refine ⟨pc p, (congrArg Prod.snd h : (R.rl ω (pc p)).2 = i), ?_⟩
    have h1 : (R.rl ω (pc p)).1 = if e then sn p else !sn p := congrArg Prod.fst h
    cases e
    · show p = sd pa pb (!(R.rl ω (pc p)).1) (pc p)
      rw [h1]; simp only [Bool.false_eq_true, if_false, Bool.not_not]; exact (hc.eq p hp).symm
    · show p = sd pa pb (R.rl ω (pc p)).1 (pc p)
      rw [h1]; simp only [if_true]; exact (hc.eq p hp).symm
  · rintro ⟨x, h1, h2⟩
    unfold PlRole need
    cases e
    · have h3 : p = sd pa pb (!(R.rl ω x).1) x := h2
      obtain ⟨h4, h5⟩ := hc.sd hI x (!(R.rl ω x).1)
      rw [h3, h4, h5]
      refine Prod.ext ?_ h1
      simp
    · have h3 : p = sd pa pb (R.rl ω x).1 x := h2
      obtain ⟨h4, h5⟩ := hc.sd hI x (R.rl ω x).1
      rw [h3, h4, h5]
      exact Prod.ext (by simp) h1

/-- The sectors of `LevelData`. -/
lemma secAct_iff (ω : R.Pr.Outcome) (γ : Sct k) (p : Place n) : SecAct o P R pc sn ω γ p ↔
    InSector o (oInn R pa pb ω) (oOut R pa pb ω) (oLev R ω) γ.1 γ.2 p := by
  obtain ⟨i, rg, e⟩ := γ
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [plRole_iff hI hc ω h1] at h3
    obtain ⟨x, h4, h5⟩ := h3
    unfold secρ at h4 h5
    by_cases he : (ptype o p).2 = e
    · simp only [he, if_true] at h4 h5
      exact Or.inl ⟨x, h4, h5, Prod.ext h2 he⟩
    · simp only [he, if_false, Bool.false_eq_true] at h4 h5
      refine Or.inr ⟨x, h4, h5, Prod.ext h2 ?_⟩
      show (ptype o p).2 = !e
      revert he; cases (ptype o p).2 <;> cases e <;> simp
  · rintro (⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩)
    · have ha : Active P p := by rw [h2]; exact hI.active _ _
      refine ⟨ha, congrArg Prod.fst h3, (plRole_iff hI hc ω ha _).2 ⟨x, ?_, ?_⟩⟩
      · have : (ptype o p).2 = e := congrArg Prod.snd h3
        simp only [secρ, this, if_true]; exact h1
      · have : (ptype o p).2 = e := congrArg Prod.snd h3
        simp only [secρ, this, if_true]; exact h2
    · have ha : Active P p := by rw [h2]; exact hI.active _ _
      have he : (ptype o p).2 = !e := congrArg Prod.snd h3
      have hne : ¬ (!e) = e := by cases e <;> simp
      refine ⟨ha, congrArg Prod.fst h3, (plRole_iff hI hc ω ha _).2 ⟨x, ?_, ?_⟩⟩
      · simp only [secρ, he, hne, if_false]; exact h1
      · simp only [secρ, he, hne, if_false, Bool.false_eq_true]; exact h2

end Sec

end Combined.Lev
