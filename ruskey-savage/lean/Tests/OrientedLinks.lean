module

public import RuskeySavage.Paths.OneRegion

@[expose] public section

/-!
# Why the orientation of the paths is given up

If `M` is perfect, every piece of a forest `P ⊇ M` has its two ends of opposite parities (`samePiece_sgn`). A link from
the exit of `x` to the entry of `y` therefore keeps the parity of the exit. But exits of both parities occur at every
level. Hence the pieces cannot be joined into a single cycle by links that all lead from an exit to an entry
(`Old.not_oneCycle_of_perfect`). For this reason the merging of the cycles does not use the orientation.

The definitions in the namespace `Combined.Old` are a variant of those of `RuskeySavage/Statements/Levels.lean`, with a
stronger condition (iii). They are used in this file only.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

lemma sgn_ne_zero (v : V n) : sgn v ≠ 0 := by unfold sgn; split_ifs <;> norm_num

lemma sgn_eq_iff {u v : V n} : sgn u = sgn v ↔ (IsEvenV u ↔ IsEvenV v) := by
  unfold sgn; by_cases h : IsEvenV u <;> by_cases h' : IsEvenV v <;> simp [h, h'] <;> norm_num

/-- For `M` perfect, the two ends of a piece have opposite parities. -/
theorem samePiece_sgn {M P : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) (hsub : M ⊆ P)
    (hle : P ⊆ M ∪ freeE M) (hP : IsLinearForest P) {p q : Place n} (h : SamePiece P p q) :
    sgn p.1 = -sgn q.1 := by
  classical
  obtain ⟨hp, hq, hpq, hr⟩ := h
  have hQ : ∀ e ∈ P, e ∈ (Q n).edgeSet := fun e he => by
    rcases mem_union.1 (hle he) with h | h
    · exact hM.1.1 e h
    · exact (mem_freeE.1 h).1
  have hdeg1 : ∀ v, 1 ≤ deg P v := fun v => by
    have h1 : deg M v ≤ deg P v := card_le_card (filter_subset_filter _ hsub)
    rwa [hM.2 v] at h1
  -- both places have copy `false`, hence distinct positions
  have hc : ∀ {p : Place n}, Active P p → p.2 = false := by
    rintro ⟨v, c⟩ hp
    cases c with
    | false => rfl
    | true => have := hdeg1 v; simp [Active] at hp; omega
  have hne : p.1 ≠ q.1 := fun h' => hpq (Prod.ext h' ((hc hp).trans (hc hq).symm))
  have hp1 : deg P p.1 = 1 := le_antisymm hp.deg_le_one (hdeg1 _)
  have hq1 : deg P q.1 = 1 := le_antisymm hq.deg_le_one (hdeg1 _)
  set K := univ.filter (fun y => Reach P p.1 y) with hK
  set EK := P.filter (fun e => ∀ y ∈ e, Reach P p.1 y) with hEK
  have hpK : p.1 ∈ K := mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
  have hqK : q.1 ∈ K := mem_filter.2 ⟨mem_univ _, hr⟩
  -- (1) the sum of the signs over the component is zero: the partner is an involution
  have hpart : ∀ v, ∃ w, s(v, w) ∈ M := fun v => by
    have : 0 < deg M v := by rw [hM.2 v]; exact one_pos
    obtain ⟨e, he⟩ := card_pos.1 this
    obtain ⟨he, hv⟩ := mem_filter.1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨w, he⟩
  choose m hm using hpart
  have hmm : ∀ v, m (m v) = v := fun v => by
    have h1 : s(m v, v) ∈ M := by rw [Sym2.eq_swap]; exact hm v
    have := eq_of_deg_le_one (hM.1.2 (m v)) (hm (m v)) h1 (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.1 this
  have hms : ∀ v, sgn v + sgn (m v) = 0 := fun v => by
    rw [sgn_adj (hM.1.1 _ (hm v))]; ring
  have h1 : ∑ y ∈ K, sgn y = 0 := by
    refine sum_involution (fun v _ => m v) (fun v _ => hms v) (fun v _ hv h' => ?_) (fun v hv => ?_)
      (fun v _ => hmm v)
    · have := hms v; rw [h'] at this; exact hv (by linarith)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.trans'
        (Components.reach_of_pair_mem (hsub (hm v)))⟩
  -- (2) the sum of the signs times degrees is zero
  have hdegK : ∀ y ∈ K, deg EK y = deg P y := by
    intro y hy
    have hy' : Reach P p.1 y := (mem_filter.1 hy).2
    exact deg_filter_eq _ _ _ fun e he hye z hz => hy'.trans' (reach_of_mem hP.1 he hye hz)
  have hdeg0 : ∀ y ∉ K, deg EK y = 0 := by
    intro y hy
    rw [deg_eq_zero_iff]
    intro e he hye
    exact hy (mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2 y hye⟩)
  have hw : IsWeight EK (indic EK) :=
    ⟨fun e => by unfold indic; split_ifs <;> norm_num, fun e he => if_neg he⟩
  have h2 : ∑ y ∈ K, sgn y * (deg P y : ℝ) = 0 := by
    have h := signed_sum_wdeg hw (σ := sgn) fun u v huv =>
      sgn_adj (hQ _ (mem_filter.1 huv).1)
    simp_rw [wdeg_indic] at h
    rw [← h, ← sum_subset (subset_univ K)]
    · exact sum_congr rfl fun y hy => by rw [hdegK y hy]
    · intro y _ hy; rw [hdeg0 y hy]; simp
  -- (3) outside `p, q`, every vertex of the component has degree two
  have hcomp := comp_rr_le hP.1 hP.2.1 p.1
  have hrest : ∀ y ∈ K, y ≠ p.1 → y ≠ q.1 → deg P y = 2 := by
    intro y hy h1 h2
    have hsubs : ({p.1, q.1, y} : Finset (V n)) ⊆ K := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3 := (sum_le_sum_of_subset (f := ForestPieces.rr P) hsubs).trans hcomp
    rw [sum_insert (by simp [hne, h1.symm]), sum_pair h2.symm] at h3
    unfold ForestPieces.rr at h3
    have := hP.2.1 y
    omega
  have h3 : ∑ y ∈ K, sgn y * (2 - (deg P y : ℝ)) = sgn p.1 + sgn q.1 := by
    rw [← sum_subset (s₁ := {p.1, q.1})]
    · rw [sum_pair hne, hp1, hq1]; push_cast; ring
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro y hy hy'
      simp only [mem_insert, mem_singleton, not_or] at hy'
      rw [hrest y hy hy'.1 hy'.2]; push_cast; ring
  have h4 : ∑ y ∈ K, sgn y * (2 - (deg P y : ℝ)) =
      2 * ∑ y ∈ K, sgn y - ∑ y ∈ K, sgn y * (deg P y : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [h3, h1, h2] at h4
  linarith

namespace Old

/-- The pieces of the forest `P`, oriented and indexed by `ι`. -/
structure PieceSystem (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
    (Lk : Finset (Sym2 (Place n))) {ι : Type} (inn out : ι → Place n) : Prop where
  sub : M ⊆ P
  le : P ⊆ M ∪ freeE M
  forest : IsLinearForest P
  inn_inj : Function.Injective inn
  out_inj : Function.Injective out
  inn_ne_out : ∀ x y, inn x ≠ out y
  active : ∀ p, Active P p ↔ (∃ x, inn x = p) ∨ ∃ x, out x = p
  same : ∀ x, SamePiece P (inn x) (out x)
  /-- a link joins two active places of different pieces, along a horizontal free edge -/
  link : ∀ p q, s(p, q) ∈ Lk →
    Active P p ∧ Active P q ∧ s(p.1, q.1) ∈ freeHor M o ∧ ¬ SamePiece P p q

/-- Role of a place: `(true, i)` = exit at level `i`, `(false, i)` = entry at level `i`. -/
def HasRole {ι : Type} {k : ℕ} (inn out : ι → Place n) (lev : ι → ZMod k) (p : Place n)
    (ρ : Bool × ZMod k) : Prop :=
  ∃ x, lev x = ρ.2 ∧ p = if ρ.1 then out x else inn x

/-- A square of links `p, q₁, q₃, q₂`: distinct positions and pieces. `q₁, q₂` are the neighbours of `p`, `q₃`
is the opposite place. -/
def IsSquare (P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) (p q₁ q₂ q₃ : Place n) :
    Prop :=
  s(p, q₁) ∈ Lk ∧ s(p, q₂) ∈ Lk ∧ s(q₁, q₃) ∈ Lk ∧ s(q₂, q₃) ∈ Lk ∧
    p.1 ≠ q₃.1 ∧ q₁.1 ≠ q₂.1 ∧ ¬ SamePiece P p q₃ ∧ ¬ SamePiece P q₁ q₂

/-- Places of the sector `(i, t)`: exits of type `t` at level `i`, entries of type `t̄` at level `i + 1`. -/
def InSector {ι : Type} {k : ℕ} (o : Option (Fin n)) (inn out : ι → Place n) (lev : ι → ZMod k)
    (i : ZMod k) (t : Bool × Bool) (p : Place n) : Prop :=
  (∃ x, lev x = i ∧ p = out x ∧ ptype o p = t) ∨
    ∃ x, lev x = i + 1 ∧ p = inn x ∧ ptype o p = (t.1, !t.2)

open Classical in
/-- Systems of levels whose pieces are oriented: `l` is the number of places per level, role and parity. -/
structure LevelData (a B C : ℝ) (k : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) {ι : Type} [Fintype ι]
    (inn out : ι → Place n) (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ) : Prop where
  pieces : PieceSystem M o P Lk inn out
  /-- (i) -/
  l_low : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ l
  l_high : l ≤ 2 ^ n
  count_inn : ∀ i e, (univ.filter fun x => lev x = i ∧ (ptype o (inn x)).2 = e).card = l
  count_out : ∀ i e, (univ.filter fun x => lev x = i ∧ (ptype o (out x)).2 = e).card = l
  count_type : ∀ i e, ∀ j j' : Bool, (o = none → j = false ∧ j' = false) →
    (l : ℝ) * (n : ℝ) ^ (-C) ≤ (univ.filter fun x => lev x = i ∧ ptype o (inn x) = (j, e) ∧
      ptype o (out x) = (j', !e)).card
  /-- (ii) -/
  nonneg : ∀ e, 0 ≤ W e
  supp : ∀ p q, W s(p, q) ≠ 0 → s(p, q) ∈ Lk ∧
    ∃ x y, lev y = lev x + 1 ∧ s(p, q) = s(out x, inn y)
  deg_one : ∀ p, Active P p → wdeg W p = 1
  max_le : ∀ e, W e ≤ (n : ℝ) ^ (-a)
  gap : ∀ i t, HasGap (restrictTo W (univ.filter fun p => InSector o inn out lev i t p))
    ((n : ℝ) ^ (-B))
  /-- (iii): at least `n^{11/10}` squares per place and per prescription of the roles of the three other places -/
  squares : ∀ p, Active P p → ∀ ρ₁ ρ₂ ρ₃ : Bool × ZMod k, (n : ℝ) ^ (11 / 10 : ℝ) ≤
    (univ.filter fun q : Place n × Place n × Place n => IsSquare P Lk p q.1 q.2.1 q.2.2 ∧
      HasRole inn out lev q.1 ρ₁ ∧ HasRole inn out lev q.2.1 ρ₂ ∧
      HasRole inn out lev q.2.2 ρ₃).card

namespace PieceSystem

variable {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n}

/-- An oriented link keeps the parity of the exit, if `M` is perfect. -/
lemma sgn_link (hS : PieceSystem M o P Lk inn out) (hM : IsPerfectMatchingOf (Q n) M) {x y : ι}
    (h : s(out x, inn y) ∈ Lk) : sgn (out y).1 = sgn (out x).1 := by
  classical
  have h1 := samePiece_sgn hM hS.sub hS.le hS.forest (hS.same y)
  have h2 : s((out x).1, (inn y).1) ∈ freeE M := by
    have := (hS.link _ _ h).2.2.1
    unfold freeHor at this
    exact (mem_filter.1 this).1
  have h3 := sgn_adj (show (Q n).Adj _ _ from (mem_freeE.1 h2).1)
  linarith

end PieceSystem

/-- Both parities of exits occur. -/
lemma LevelData.exists_both {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
    {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ} (hn : 1 ≤ n)
    (hD : LevelData a B C k M o P Lk inn out lev W l) :
    ∃ x y, sgn (out x).1 ≠ sgn (out y).1 := by
  classical
  have hl : 0 < l := by
    have h0 : (0 : ℝ) < l := lt_of_lt_of_le
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)) hD.l_low
    exact_mod_cast h0
  have hx : ∀ e : Bool, ∃ x, (ptype o (out x)).2 = e := fun e => by
    have := hD.count_out 0 e
    obtain ⟨x, hx⟩ := card_pos.1 (this ▸ hl)
    exact ⟨x, (mem_filter.1 hx).2.2⟩
  obtain ⟨x, hx1⟩ := hx true
  obtain ⟨y, hy1⟩ := hx false
  refine ⟨x, y, fun h => ?_⟩
  rw [sgn_eq_iff] at h
  simp only [ptype, decide_eq_true_eq, decide_eq_false_iff_not] at hx1 hy1
  exact hy1 (h.1 hx1)

/-- **The parity obstruction.** If `M` is perfect, the pieces cannot be joined into a single cycle by links that all lead
from an exit to an entry. -/
theorem not_oneCycle_of_perfect {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
    {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ} (hn : 1 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) (hD : LevelData a B C k M o P Lk inn out lev W l) :
    ¬ ∃ h : Equiv.Perm ι, (∀ x y, h.SameCycle x y) ∧ ∀ x, s(out x, inn (h x)) ∈ Lk := by
  rintro ⟨h, hc, hl⟩
  obtain ⟨x, y, hxy⟩ := hD.exists_both hn
  obtain ⟨i, rfl⟩ := (hc x y).exists_nat_pow_eq
  refine hxy ?_
  clear hxy
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hD.pieces.sgn_link hM (hl _)]; exact ih

end Old

end Combined
