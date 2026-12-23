module

public import RuskeySavage.Levels.ChoiceHypotheses

@[expose] public section

/-!
# Numbers of places of each role

`lt_count`: there are `2 k · lt t` places of type `t`. `card_exits`, `card_entries`: `lt t` of them are exits, and
`lt t` are entries, at each level and in every state. `sys_bal`: hypothesis (iv) of the choice theorem.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

section Main

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c)

lemma ptype_sd (s : Bool) (x : ι) :
    sd (fun x => ptype o (pa x)) (fun x => ptype o (pb x)) s x = ptype o (sd pa pb s x) := by
  cases s <;> rfl

lemma exists_outcome (Pr : FinProd) : Nonempty Pr.Outcome := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := Pr.sum_weight
  simp at this

include hQ

/-- Exits of type `t` at level `i`. -/
lemma card_exits (ω : R.Pr.Outcome) (i : ZMod k) (t : Bool × Bool) :
    (univ.filter fun x => oLev R ω x = i ∧ ptype o (oOut R pa pb ω x) = t).card = R.lt t := by
  rw [← (hQ.role.bal ω i t).1]
  refine le_antisymm (card_filter_mono _ fun x _ h => ?_) (card_filter_mono _ fun x _ h => ?_)
  · exact ⟨h.1, by rw [ptype_sd]; exact h.2⟩
  · exact ⟨h.1, by have := h.2; rw [ptype_sd] at this; exact this⟩

/-- Entries of type `t` at level `i`. -/
lemma card_entries (ω : R.Pr.Outcome) (i : ZMod k) (t : Bool × Bool) :
    (univ.filter fun x => oLev R ω x = i ∧ ptype o (oInn R pa pb ω x) = t).card = R.lt t := by
  rw [← (hQ.role.bal ω i t).2]
  refine le_antisymm (card_filter_mono _ fun x _ h => ?_) (card_filter_mono _ fun x _ h => ?_)
  · exact ⟨h.1, by rw [ptype_sd]; exact h.2⟩
  · exact ⟨h.1, by have := h.2; rw [ptype_sd] at this; exact this⟩

/-- **Number of places of a type.** -/
lemma lt_count (t : Bool × Bool) :
    (univ.filter fun p : Place n => Active P p ∧ ptype o p = t).card = 2 * k * R.lt t := by
  obtain ⟨ω⟩ := exists_outcome R.Pr
  have h1 : (univ.filter fun x => ptype o (oOut R pa pb ω x) = t).card = k * R.lt t := by
    rw [card_eq_sum_card_fiberwise (f := oLev R ω) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
      sum_congr rfl fun i _ => (?_ : _ = R.lt t), sum_const, card_univ, ZMod.card, smul_eq_mul]
    rw [← card_exits hQ ω i t, filter_filter]
    exact congrArg Finset.card (filter_congr fun x _ => and_comm)
  have h2 : (univ.filter fun x => ptype o (oInn R pa pb ω x) = t).card = k * R.lt t := by
    rw [card_eq_sum_card_fiberwise (f := oLev R ω) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
      sum_congr rfl fun i _ => (?_ : _ = R.lt t), sum_const, card_univ, ZMod.card, smul_eq_mul]
    rw [← card_entries hQ ω i t, filter_filter]
    exact congrArg Finset.card (filter_congr fun x _ => and_comm)
  rw [hQ.idx.card_type o t]
  have h3 : (univ.filter fun x => ptype o (pa x) = t).card + (univ.filter fun x => ptype o (pb x) = t).card =
      (univ.filter fun x => ptype o (oOut R pa pb ω x) = t).card +
        (univ.filter fun x => ptype o (oInn R pa pb ω x) = t).card := by
    simp only [card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold oOut oInn
    cases (R.rl ω x).1
    · rfl
    · exact add_comm _ _
  rw [h3, h1, h2]; ring

/-- The two parities have the same numbers. -/
lemma lt_bal (j e : Bool) : R.lt (j, e) = R.lt (j, true) := by
  cases e
  · have h1 := Wiring.balance hQ.wire j
    rw [lt_count hQ, lt_count hQ] at h1
    have hk : 0 < 2 * k := by have := Nat.pos_of_ne_zero (NeZero.ne k); omega
    exact (Nat.eq_of_mul_eq_mul_left hk h1).symm
  · rfl

variable (hc : Coords P pa pb pc sn)
include hc

/-- Active places of a sector, of each parity. -/
lemma card_sec (ω : R.Pr.Outcome) (γ : Sct k) (e : Bool) :
    (univ.filter fun p => SecAct o P R pc sn ω γ p ∧ (ptype o p).2 = e).card = R.lt (γ.2.1, true) := by
  obtain ⟨i, r, b⟩ := γ
  have hI := hQ.idx
  by_cases he : e = b
  · subst he
    rw [← lt_bal hQ r e, ← card_exits hQ ω i (r, e)]
    symm
    refine card_bij (fun x _ => oOut R pa pb ω x) (fun x hx => ?_) (fun x _ y _ h => (hI.inj _ _ _ _ h).1)
      fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, (secAct_iff hI hc ω _ _).2 (Or.inl ⟨x, h1, rfl, h2⟩), congrArg Prod.snd h2⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      rcases (secAct_iff hI hc ω _ _).1 h1 with ⟨x, h3, h4, h5⟩ | ⟨x, h3, h4, h5⟩
      · exact ⟨x, mem_filter.2 ⟨mem_univ _, h3, by rw [← h4]; exact h5⟩, h4.symm⟩
      · rw [h5] at h2; exact absurd h2 (by cases e <;> simp)
  · have he' : e = !b := by revert he; cases e <;> cases b <;> simp
    subst he'
    rw [← lt_bal hQ r (!b), ← card_entries hQ ω (i + 1) (r, !b)]
    symm
    refine card_bij (fun x _ => oInn R pa pb ω x) (fun x hx => ?_) (fun x _ y _ h => (hI.inj _ _ _ _ h).1)
      fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, (secAct_iff hI hc ω _ _).2 (Or.inr ⟨x, h1, rfl, h2⟩), congrArg Prod.snd h2⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      rcases (secAct_iff hI hc ω _ _).1 h1 with ⟨x, h3, h4, h5⟩ | ⟨x, h3, h4, h5⟩
      · rw [h5] at h2; exact absurd h2 (by cases b <;> simp)
      · exact ⟨x, mem_filter.2 ⟨mem_univ _, h3, by rw [← h4]; exact h5⟩, h4.symm⟩

omit hc in
/-- Demand of a vertex of the system. -/
lemma sys_dem (ω : R.Pr.Outcome) (u : Vx o P k) :
    (sSys o P R pc sn W).D ω u = if Von R pc sn ω u then 1 else 0 := by
  show wdeg (sY o P k W) u * sL R pc sn u ω = _
  rw [sY_deg hQ]; exact sL_cases u ω

/-- **(iv)**: exact balance of each sector. -/
theorem sys_bal (ω : R.Pr.Outcome) (γ : Sct k) :
    ∑ v ∈ univ.filter (fun v : Vx o P k => v.1.1 = γ), sgn v.1.2.1 * (sSys o P R pc sn W).D ω v = 0 := by
  rw [sum_filter]
  have h1 : ∀ v : Vx o P k, (if v.1.1 = γ then sgn v.1.2.1 * (sSys o P R pc sn W).D ω v else 0) =
      (fun q : Sct k × Place n => if q.1 = γ then sgn q.2.1 *
        (if PlRole R pc sn ω q.2 (secρ q.1 (ptype o q.2).2) then 1 else 0) else 0) v.1 := fun v => by
    rw [sys_dem hQ]; rfl
  rw [sum_congr rfl fun v _ => h1 v]
  refine (sum_vx (o := o) (P := P) (k := k) fun q : Sct k × Place n => if q.1 = γ then sgn q.2.1 *
    (if PlRole R pc sn ω q.2 (secρ q.1 (ptype o q.2).2) then 1 else 0) else 0).trans ?_
  rw [sum_eq_single γ]
  · -- one sector: as many even places as odd places
    have h2 : ∀ p : Place n, (if Active P p ∧ regBit o p.1 = γ.2.1 then
        (if γ = γ then sgn p.1 * (if PlRole R pc sn ω p (secρ γ (ptype o p).2) then 1 else 0) else 0) else 0) =
        (if SecAct o P R pc sn ω γ p ∧ (ptype o p).2 = true then (1 : ℝ) else 0) -
          if SecAct o P R pc sn ω γ p ∧ (ptype o p).2 = false then 1 else 0 := by
      intro p
      rw [if_pos (rfl : γ = γ)]
      by_cases h : SecAct o P R pc sn ω γ p
      · obtain ⟨g1, g2, g3⟩ := h
        rw [if_pos ⟨g1, g2⟩, if_pos g3]
        have hs : SecAct o P R pc sn ω γ p := ⟨g1, g2, g3⟩
        unfold sgn
        by_cases he : IsEvenV p.1
        · have : (ptype o p).2 = true := decide_eq_true he
          simp [hs, this, he]
        · have : (ptype o p).2 = false := decide_eq_false he
          simp [hs, this, he]
      · have g1 : (if SecAct o P R pc sn ω γ p ∧ (ptype o p).2 = true then (1 : ℝ) else 0) = 0 :=
          if_neg fun h' => h h'.1
        have g2 : (if SecAct o P R pc sn ω γ p ∧ (ptype o p).2 = false then (1 : ℝ) else 0) = 0 :=
          if_neg fun h' => h h'.1
        rw [g1, g2, sub_zero]
        clear g1 g2
        split_ifs with g1 g2
        · exact absurd ⟨g1.1, g1.2, g2⟩ h
        · ring
        · rfl
    refine (sum_congr rfl fun p _ => h2 p).trans ?_
    rw [sum_sub_distrib, sum_boole, sum_boole, card_sec hQ hc, card_sec hQ hc, sub_self]
  · intro γ' _ hne
    exact sum_eq_zero fun p _ => by split_ifs <;> rfl
  · exact fun h => absurd (mem_univ _) h

end Main

end Combined.Lev
