module

public import RuskeySavage.Levels.SimultaneousChoice

@[expose] public section

/-!
# From the chosen outcome to the levels

The final weight `fW` is the sum over the sectors of the chosen weights, read on the places. Each place belongs to one
sector, so only one term is nonzero. `level_of`: the conclusion `LevelData`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

/-- The final weight on the places. -/
noncomputable def fW [NeZero k] {o : Option (Fin n)} {P : Finset (Sym2 (V n))} (Z : Sym2 (Vx o P k) → ℝ)
    (e : Sym2 (Place n)) : ℝ := ∑ γ : Sct k, toPl γ Z e

section Main

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool} {ω : R.Pr.Outcome} {Cr : ℝ} {Z : Sym2 (Vx o P k) → ℝ}

/-- Support of the reading of `Z`. -/
lemma toPl_sec {K : ℝ} (hZ : OnSec R pc sn ω W Cr K Z) {γ : Sct k} {p q : Place n} (h : toPl γ Z s(p, q) ≠ 0) :
    SecAct o P R pc sn ω γ p ∧ SecAct o P R pc sn ω γ q ∧ W s(p, q) ≠ 0 := by
  obtain ⟨hp, hq, h1, -⟩ := toPl_ne h
  obtain ⟨-, h2, h3, h4⟩ := hZ.supp _ _ h1
  exact ⟨secAct_vx.2 ⟨hp, h2⟩, secAct_vx.2 ⟨hq, h3⟩, h4⟩

/-- Only the sector of `p` counts. -/
lemma fW_eq {K : ℝ} (hZ : OnSec R pc sn ω W Cr K Z) {γ : Sct k} {p : Place n} (hp : SecAct o P R pc sn ω γ p)
    (q : Place n) : fW Z s(p, q) = toPl γ Z s(p, q) := by
  refine sum_eq_single γ (fun γ' _ hne => ?_) fun h => absurd (mem_univ _) h
  by_contra h0
  exact hne (secAct_uniq (toPl_sec hZ h0).1 hp)

lemma fW_ne {K : ℝ} (hZ : OnSec R pc sn ω W Cr K Z) {p q : Place n} (h : fW Z s(p, q) ≠ 0) :
    ∃ γ, SecAct o P R pc sn ω γ p ∧ SecAct o P R pc sn ω γ q ∧ W s(p, q) ≠ 0 ∧
      fW Z s(p, q) = toPl γ Z s(p, q) := by
  obtain ⟨γ, -, hγ⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2, h3⟩ := toPl_sec hZ hγ
  exact ⟨γ, h1, h2, h3, fW_eq hZ h1 q⟩

variable (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn)

/-- Pairs of places of the same piece, counted by pieces. -/
lemma pairs_le (hI : PcIdx P pa pb) (hc : Coords P pa pb pc sn) (hP : IsLinearForest P) (t t' : Bool × Bool) :
    (univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧
      ptype o pq.2 = t').card ≤ (univ.filter fun x => ptype o (pa x) = t ∧ ptype o (pb x) = t').card +
        (univ.filter fun x => ptype o (pa x) = t' ∧ ptype o (pb x) = t).card := by
  set S := univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧ ptype o pq.2 = t'
  -- a pair is given by its piece and by the side of its first place
  have hpair : ∀ pq ∈ S, pq.1 = sd pa pb (sn pq.1) (pc pq.1) ∧ pq.2 = sd pa pb (!sn pq.1) (pc pq.1) := by
    intro pq hpq
    have h1 := (mem_filter.1 hpq).2.1
    have h2 := hc.eq _ h1.1
    refine ⟨h2.symm, ?_⟩
    have h3 := hI.samePiece (pc pq.1) (sn pq.1)
    rw [h2] at h3
    exact (existsUnique_mate hP h1.1).unique h1 h3
  have hside : ∀ s : Bool, (S.filter fun pq => sn pq.1 = s).card ≤
      (univ.filter fun x => ptype o (sd pa pb s x) = t ∧ ptype o (sd pa pb (!s) x) = t').card := by
    intro s
    refine card_le_card_of_injOn (fun pq => pc pq.1) (fun pq hpq => ?_) fun pq hpq pq' hpq' h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hpq)
      obtain ⟨h3, h4⟩ := hpair pq h1
      rw [h2] at h3 h4
      obtain ⟨-, -, h5, h6⟩ := mem_filter.1 h1
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [← h3]; exact h5, by rw [← h4]; exact h6⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hpq)
      obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 hpq')
      obtain ⟨h3, h4⟩ := hpair pq h1
      obtain ⟨h3', h4'⟩ := hpair pq' h1'
      have h' : pc pq.1 = pc pq'.1 := h
      rw [h2, h'] at h3 h4
      rw [h2'] at h3' h4'
      exact Prod.ext (h3.trans h3'.symm) (h4.trans h4'.symm)
  have hsplit : S.card = (S.filter fun pq => sn pq.1 = false).card + (S.filter fun pq => sn pq.1 = true).card := by
    rw [← card_filter_add_card_filter_not (s := S) (fun pq => sn pq.1 = false)]
    congr 2
    ext pq; simp
  rw [hsplit]
  refine add_le_add (hside false) ((hside true).trans (le_of_eq ?_))
  exact congrArg Finset.card (filter_congr fun x _ => and_comm)

include hQ hc

/-- A sector for each active place. -/
lemma exists_sec (ω : R.Pr.Outcome) {p : Place n} (hp : Active P p) : ∃ γ : Sct k, SecAct o P R pc sn ω γ p := by
  have hI := hQ.idx
  obtain ⟨x, s, rfl⟩ := (hI.act p).1 hp
  by_cases hs : s = (R.rl ω x).1
  · refine ⟨(oLev R ω x, ptype o (sd pa pb s x)), (secAct_iff hI hc ω _ _).2 (Or.inl ⟨x, rfl, ?_, rfl⟩)⟩
    rw [hs]; rfl
  · refine ⟨(oLev R ω x - 1, ((ptype o (sd pa pb s x)).1, !(ptype o (sd pa pb s x)).2)),
      (secAct_iff hI hc ω _ _).2 (Or.inr ⟨x, by simp, ?_, by simp⟩)⟩
    have : s = !(R.rl ω x).1 := by revert hs; cases s <;> cases (R.rl ω x).1 <;> simp
    rw [this]; rfl

/-- **The levels.** -/
theorem level_of (hk : 3 ≤ k) (hn : 20 ≤ n) (hMQ : ∀ e ∈ M, e ∈ (Q n).edgeSet) (hM : ∀ v, deg M v ≤ 1)
    (hc0 : 0 < c) (ht₁ : 0 < t₁) (hω : ∀ t, ¬ badT M o W Prot priv A R c pc sn t ω) (hCr0 : 0 ≤ Cr)
    (hCr : (n : ℝ) ^ (-Cr) * regSize o ≤ c / 2 * t₄) (hZ : OnSec R pc sn ω W Cr 1 Z)
    (hdeg : ∀ u, wdeg Z u = if Von R pc sn ω u then 1 else 0)
    (hmax : ∀ u v : Vx o P k, Z s(u, v) ≤ 4 * k * W s(u.1.2, v.1.2))
    (d1 : 4 * k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))) {C' : ℝ} (hC' : 0 ≤ C')
    (d2 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') * (2 * k) + 12 * k ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-C)) :
    LevelData (a / 2) (2 * Cr + 7) C' k M o P (univ.filter fun e => W e ≠ 0) (oInn R pa pb ω) (oOut R pa pb ω)
      (oLev R ω) (fW Z) (R.lt (false, true) + R.lt (true, true)) := by
  have hI := hQ.idx
  have hW := hQ.wire
  have h0 := k_pos (k := k)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlk : ∀ p q : Place n, s(p, q) ∈ univ.filter (fun e => W e ≠ 0) ↔ W s(p, q) ≠ 0 := fun p q =>
    ⟨fun h => (mem_filter_i.1 h).2, fun h => mem_filter_i.2 ⟨mem_univ _, h⟩⟩
  have hSec := fun (γ : Sct k) (p : Place n) => secAct_iff (o := o) hI hc ω γ p
  have hio : ∀ x, oInn R pa pb ω x ≠ oOut R pa pb ω x := fun x h => by
    have := (hI.inj _ _ _ _ h).2
    revert this; cases (R.rl ω x).1 <;> simp
  have hio' : ∀ x y, oInn R pa pb ω x ≠ oOut R pa pb ω y := fun x y h => by
    have h1 := (hI.inj _ _ _ _ h).1
    subst h1; exact hio x h
  have hfn : ∀ e, 0 ≤ fW Z e := fun e => sum_nonneg fun γ _ => toPl_nonneg hZ.nonneg e
  -- the total numbers
  have hl : ∀ e, R.lt (false, e) + R.lt (true, e) = R.lt (false, true) + R.lt (true, true) := fun e => by
    rw [lt_bal hQ false e, lt_bal hQ true e]
  have hlow : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') ≤ (R.lt (false, true) + R.lt (true, true) : ℕ) := by
    have h1 := hQ.many false false fun _ => ⟨rfl, rfl⟩
    have h2 : (univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (false, true) ∧
        ptype o pq.2 = (false, false)).card ≤ 2 * k * R.lt (false, true) := by
      rw [← lt_count hQ]
      refine card_le_card_of_injOn Prod.fst (fun pq hpq => ?_) fun pq hpq pq' hpq' h => ?_
      · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hpq)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.1, h2⟩)
      · have h2 := (mem_filter.1 (mem_coe.1 hpq)).2.1
        have h3 := (mem_filter.1 (mem_coe.1 hpq')).2.1
        have h' : pq.1 = pq'.1 := h
        rw [← h'] at h3
        exact Prod.ext h' ((existsUnique_mate hW.forest h2.1).unique h2 h3)
    have h3 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ 2 * k * R.lt (false, true) := by
      refine h1.trans ?_
      have h4 : ((univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (false, true) ∧
        ptype o pq.2 = (false, false)).card : ℝ) ≤ ((2 * k * R.lt (false, true) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h4
      refine le_trans ((Nat.cast_le (α := ℝ)).2 (card_filter_mono _ fun x _ h => h)) h4
    have h5 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') * (2 * k) ≤ R.lt (false, true) * (2 * k) := by linarith
    have h6 := le_of_mul_le_mul_right h5 (by positivity)
    push_cast
    have : (0 : ℝ) ≤ R.lt (true, true) := Nat.cast_nonneg _
    linarith
  have hhigh : R.lt (false, true) + R.lt (true, true) ≤ 2 ^ n := by
    have h1 : 2 * k * (R.lt (false, true) + R.lt (true, true)) ≤ 2 * 2 ^ n := by
      rw [mul_add, ← lt_count hQ, ← lt_count hQ, ← card_union_of_disjoint]
      · refine (card_le_univ _).trans (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; ring
      · rw [Finset.disjoint_left]
        intro p h1 h2
        exact absurd ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2) (by simp)
    nlinarith [Nat.zero_le (R.lt (false, true) + R.lt (true, true))]
  -- counts by parity
  have hcnt : ∀ (f : ι → Place n), (∀ i t, (univ.filter fun x => oLev R ω x = i ∧ ptype o (f x) = t).card = R.lt t) →
      ∀ i e, (univ.filter fun x => oLev R ω x = i ∧ (ptype o (f x)).2 = e).card =
        R.lt (false, true) + R.lt (true, true) := by
    intro f hf i e
    rw [← hl e, ← hf i (false, e), ← hf i (true, e), ← card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        cases h3 : (ptype o (f x)).1
        · exact Or.inl ⟨h1, Prod.ext h3 h2⟩
        · exact Or.inr ⟨h1, Prod.ext h3 h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by rw [h2]⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      exact absurd ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2) (by simp)
  refine
    { pieces := ?_, l_low := hlow, l_high := hhigh, count_inn := hcnt _ fun i t => card_entries hQ ω i t
      count_out := hcnt _ fun i t => card_exits hQ ω i t, count_type := fun i e j j' hj => ?_
      nonneg := hfn, supp := fun p q h => ?_, deg_one := fun p hp => ?_, max_le := fun e => ?_
      gap := fun i t => ?_, squares := fun p hp ρ₁ ρ₂ ρ₃ => ?_ }
  · refine
      { sub := hW.sub, le := hW.le, forest := hW.forest
        inn_inj := fun x y h => (hI.inj _ _ _ _ h).1, out_inj := fun x y h => (hI.inj _ _ _ _ h).1
        inn_ne_out := hio', active := fun p => ⟨fun hp => ?_, ?_⟩, same := fun x => ?_
        link := fun p q h => hW.link p q ((hlk p q).1 h) }
    · obtain ⟨x, s, rfl⟩ := (hI.act p).1 hp
      by_cases hs : s = (R.rl ω x).1
      · exact Or.inr ⟨x, by rw [hs]; rfl⟩
      · refine Or.inl ⟨x, ?_⟩
        have : s = !(R.rl ω x).1 := by revert hs; cases s <;> cases (R.rl ω x).1 <;> simp
        rw [this]; rfl
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact hI.active _ _
    · have h1 := hI.samePiece x (!(R.rl ω x).1)
      rw [Bool.not_not] at h1; exact h1
  · -- many pieces of each pair of types at each level
    set tin : Bool × Bool := (j, e)
    set tout : Bool × Bool := (j', !e)
    set X := univ.filter fun x => oLev R ω x = i ∧ ptype o (oInn R pa pb ω x) = (j, e) ∧
      ptype o (oOut R pa pb ω x) = (j', !e) with hX
    have h1 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ ((univ.filter fun x => ptype o (pa x) = tin ∧ ptype o (pb x) = tout).card +
        (univ.filter fun x => ptype o (pa x) = tout ∧ ptype o (pb x) = tin).card : ℕ) := by
      have key : ∀ t t' : Bool × Bool, (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ (univ.filter fun pq : Place n × Place n =>
          SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧ ptype o pq.2 = t').card → (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤
          ((univ.filter fun x => ptype o (pa x) = t ∧ ptype o (pb x) = t').card +
            (univ.filter fun x => ptype o (pa x) = t' ∧ ptype o (pb x) = t).card : ℕ) := fun t t' h =>
        h.trans (by exact_mod_cast pairs_le (o := o) hI hc hW.forest t t')
      cases e
      · have h2 := key (j', true) (j, false) (le_trans (hQ.many j' j fun h => ⟨(hj h).2, (hj h).1⟩)
          ((Nat.cast_le (α := ℝ)).2 (card_filter_mono _ fun x _ h => h)))
        rw [add_comm] at h2; exact h2
      · exact key (j, true) (j', false) (le_trans (hQ.many j j' hj)
          ((Nat.cast_le (α := ℝ)).2 (card_filter_mono _ fun x _ h => h)))
    have h2 := hQ.role.many ω (true, i) tin tout
    have h3 := hQ.role.many ω (false, i) tout tin
    have h4 : (univ.filter fun x => R.rl ω x = (true, i) ∧ ptype o (pa x) = tin ∧ ptype o (pb x) = tout).card +
        (univ.filter fun x => R.rl ω x = (false, i) ∧ ptype o (pa x) = tout ∧ ptype o (pb x) = tin).card ≤ X.card := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun x hx => ?_
        rcases mem_union.1 hx with hx | hx
        · obtain ⟨-, g1, g2, g3⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨mem_univ _, congrArg Prod.snd g1, ?_, ?_⟩
          · unfold oInn; rw [g1]; exact g2
          · unfold oOut; rw [g1]; exact g3
        · obtain ⟨-, g1, g2, g3⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨mem_univ _, congrArg Prod.snd g1, ?_, ?_⟩
          · unfold oInn; rw [g1]; exact g3
          · unfold oOut; rw [g1]; exact g2
      · rw [Finset.disjoint_left]
        intro x g1 g2
        exact absurd ((mem_filter.1 g1).2.1.symm.trans (mem_filter.1 g2).2.1) (by simp)
    have h5 : (univ.filter fun x => ptype o (pa x) = tin ∧ ptype o (pb x) = tout).card +
        (univ.filter fun x => ptype o (pa x) = tout ∧ ptype o (pb x) = tin).card ≤ 2 * k * X.card + 12 * k := by
      have g1 : (univ.filter fun x => ptype o (pa x) = tin ∧ ptype o (pb x) = tout).card ≤ 2 * k *
          (univ.filter fun x => R.rl ω x = (true, i) ∧ ptype o (pa x) = tin ∧ ptype o (pb x) = tout).card + 6 * k :=
        (card_filter_mono _ fun x _ h => h).trans (h2.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (card_filter_mono _ fun x _ h => h)) _))
      have g2 : (univ.filter fun x => ptype o (pa x) = tout ∧ ptype o (pb x) = tin).card ≤ 2 * k *
          (univ.filter fun x => R.rl ω x = (false, i) ∧ ptype o (pa x) = tout ∧ ptype o (pb x) = tin).card + 6 * k :=
        (card_filter_mono _ fun x _ h => h).trans (h3.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (card_filter_mono _ fun x _ h => h)) _))
      have g3 := Nat.mul_le_mul_left (2 * k) h4
      rw [Nat.mul_add] at g3
      omega
    have h6 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ 2 * k * X.card + 12 * k := by
      refine h1.trans ?_
      exact_mod_cast h5
    have h7 : ((R.lt (false, true) + R.lt (true, true) : ℕ) : ℝ) * (n : ℝ) ^ (-C') ≤ 2 ^ n * (n : ℝ) ^ (-C') :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh) (Real.rpow_nonneg hn0.le _)
    have h8 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') * (2 * k) ≤ X.card * (2 * k) := by linarith
    refine h7.trans ((le_of_mul_le_mul_right h8 (by positivity)).trans ?_)
    exact (Nat.cast_le (α := ℝ)).2 (card_filter_mono _ fun x _ h => h)
  · -- support
    obtain ⟨γ, h1, h2, h3, -⟩ := fW_ne hZ h
    refine ⟨(hlk p q).2 h3, ?_⟩
    have hty := Wiring.ptype_eq hW h3
    rcases (hSec γ p).1 h1 with ⟨x, g1, g2, g3⟩ | ⟨x, g1, g2, g3⟩ <;>
      rcases (hSec γ q).1 h2 with ⟨y, g4, g5, g6⟩ | ⟨y, g4, g5, g6⟩
    · rw [g3, g6] at hty
      exact absurd (congrArg Prod.snd hty) (by cases γ.2.2 <;> simp)
    · exact ⟨x, y, by rw [g4, g1], by rw [g2, g5]⟩
    · exact ⟨y, x, by rw [g4, g1], by rw [g2, g5, Sym2.eq_swap]⟩
    · rw [g3, g6] at hty
      exact absurd (congrArg Prod.snd hty) (by cases γ.2.2 <;> simp)
  · -- degrees
    obtain ⟨γ, hγ⟩ := exists_sec hQ hc ω hp
    obtain ⟨h1, h2⟩ := secAct_vx.1 hγ
    have h3 : wdeg (fW Z) p = wdeg (toPl γ Z) p := sum_congr rfl fun q _ => fW_eq hZ hγ q
    rw [h3, toPl_deg (fun u v h => (hZ.supp u v h).1) h1, hdeg, if_pos h2]
  · -- maximum
    by_cases h : fW Z e = 0
    · rw [h]; exact Real.rpow_nonneg hn0.le _
    · induction e using Sym2.ind with
      | h p q =>
        obtain ⟨γ, -, -, -, h4⟩ := fW_ne hZ h
        rw [h4] at h ⊢
        obtain ⟨hp, hq, -, h5⟩ := toPl_ne h
        rw [h5]
        refine (hmax _ _).trans ((mul_le_mul_of_nonneg_left (hW.max_le _) (by positivity)).trans d1)
  · -- gaps
    by_cases ht : o = none → t.1 = false
    · let S : Finset (Place n) := univ.filter fun p => InSector o (oInn R pa pb ω) (oOut R pa pb ω) (oLev R ω) i t p
      have hS : ∀ p, p ∈ S ↔ SecAct o P R pc sn ω (i, t) p := fun p => by
        rw [hSec]; simp [S]
      have h1 := gap_place hM hn hc0 ht₁ hQ hω hCr0 zero_le_one hCr hZ (γ := (i, t)) ht hS
      rw [div_one] at h1
      have h2 : restrictTo (fW Z) S = restrictTo (toPl (i, t) Z) S := by
        funext e
        induction e using Sym2.ind with
        | h p q =>
          rw [restrictTo_mk, restrictTo_mk]
          by_cases h : p ∈ S ∧ q ∈ S
          · rw [if_pos h, if_pos h]; exact fW_eq hZ ((hS p).1 h.1) q
          · rw [if_neg h, if_neg h]
      rw [← h2] at h1
      convert h1 using 3
    · push Not at ht
      refine gap_zero (fun e => ?_) _
      induction e using Sym2.ind with
      | h p q =>
        rw [restrictTo_mk]
        refine if_neg fun h => ht.2 ?_
        have h1 := (hSec (i, t) p).2 (mem_filter_i.1 h.1).2
        have h2 : regBit o p.1 = t.1 := h1.2.1
        rw [← h2, ht.1]; rfl
  · -- squares
    obtain ⟨q₁, q₂, q₃, h1, ⟨a1, r1⟩, ⟨a2, r2⟩, a3, r3⟩ := square_of_good hQ hc0 ht₁ hω (by omega) hMQ
      ⟨0, by omega⟩ hp ρ₁ ρ₂ ρ₃
    exact ⟨q₁, q₂, q₃, h1, (plRole_iff hI hc ω a1 _).1 r1, (plRole_iff hI hc ω a2 _).1 r2,
      (plRole_iff hI hc ω a3 _).1 r3⟩

end Main

end Combined.Lev
