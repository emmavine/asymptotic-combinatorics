module

public import Decomp.Large.Orient
public import Decomp.Large.Copies
public import Decomp.Large.Near

@[expose] public section

/-!
# One part and two parts: a common frame

* `Base`: an antisymmetric relation from `I` to `J` inside the host, with a gap and nearly constant degrees; in one part it is an orientation, in
  two parts all the edges.
* `Pat`: the arcs of the commutator, directed from `I` to `J`, and the law of the copies.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph of an antisymmetric relation. -/
def symG (U : V → V → Prop) (hU : ∀ x y, U x y → ¬ U y x) : SimpleGraph V where
  Adj x y := U x y ∨ U y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (fun h => hU x x h h) fun h => hU x x h h⟩

/-- The common frame. -/
structure Base (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (B : V → V → Prop) (μ : ℕ) (Γ er : ℝ) : Prop where
  mem : ∀ x y, B x y → x ∈ I ∧ y ∈ J
  adj : ∀ x y, B x y → G.Adj x y
  anti : ∀ x y, B x y → ¬ B y x
  gap : Gap (ones (rct B I J)) Γ
  row : ∀ x : I, |∑ y, ones (rct B I J) x y - d / μ| ≤ er
  col : ∀ y : J, |∑ x, ones (rct B I J) x y - d / μ| ≤ er
  mu : μ = 1 ∨ μ = 2
  deg : ∀ (U : V → V → Prop) (hU : ∀ x y, U x y → ¬ U y x) (t : ℕ), (∀ x y, U x y → x ∈ I ∧ y ∈ J) → (∀ x ∈ I, {y | U x y}.ncard = t) →
    (∀ y ∈ J, {x | U x y}.ncard = t) → IsRegular (symG U hU) (μ * t)

/-- The arcs of the pattern from `I` to `J`. -/
structure Pat (d : ℕ) (I J : Finset V) (τ : ℝ) (ν : (Vertex → V) → ℝ) (Arr : Finset (Vertex × Vertex)) (side : Vertex → Finset V) : Prop where
  law : ArrLaw #I d τ Arr side ν
  one : ∀ a ∈ Arr, side a.1 = I ∧ side a.2 = J
  arc : ∀ a ∈ Arr, commutator.Arc a.1 a.2 ∨ commutator.Arc a.2 a.1
  all : ∀ p q, commutator.Arc p q → (p, q) ∈ Arr ∨ (q, p) ∈ Arr
  anti : ∀ p q, (p, q) ∈ Arr → (q, p) ∉ Arr
  nonempty : Arr.Nonempty
  card : ∀ p, #(side p) = #I
  even : ∀ p, Even (commutator.stage p) → side p = I
  odd : ∀ p, Odd (commutator.stage p) → side p = J

lemma block_sub {B : V → V → Prop} {I J : Finset V} {Γ : ℝ}
    (h : ∀ f g : V → ℝ, ∃ m : ℝ, Γ * (∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2) ≤ ∑ x ∈ I, ∑ y ∈ J, ones B x y * (f x - g y) ^ 2) : Gap (ones (rct B I J)) Γ := by
  intro f
  obtain ⟨m, hm⟩ := h (fun v => if h : v ∈ I then f (.inl ⟨v, h⟩) else 0) fun v => if h : v ∈ J then f (.inr ⟨v, h⟩) else 0
  refine ⟨m, le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_))⟩
  · rw [Fintype.sum_sum_type]
    congr 2
    · rw [← sum_coe_sort I]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
    · rw [← sum_coe_sort J]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
  · unfold En
    rw [← sum_coe_sort I]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort J]
    exact sum_congr rfl fun y _ => by rw [dif_pos x.2, dif_pos y.2]; rfl

lemma walk_ones (G : SimpleGraph V) (d : ℕ) (x y : V) : walkMatrix G d x y = ones G.Adj x y / d := walk_adjM G d x y

lemma Gap.mono {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} {γ γ' : ℝ} (h : Gap M γ) (hγ : γ' ≤ γ) : Gap M γ' := by
  intro f
  obtain ⟨m, hm⟩ := h f
  exact ⟨m, (mul_le_mul_of_nonneg_right hγ (sum_nonneg fun _ _ => sq_nonneg _)).trans hm⟩

/-- **One part.** -/
lemma base_one {a γ : ℝ} {d w : ℕ} {G : SimpleGraph V} (hG : IsRegular G d) (hg : HasBlockGap (walkMatrix G d) univ univ γ) (hw : 1 ≤ w) (d0 : 0 < d)
    (hN : (2 * Fintype.card V : ℝ) ≤ Real.exp w) (h1 : 24 * √(d * w) ≤ d * γ) : ∃ B, Base G d univ univ B 2 (d * γ / 4) (6 * √(d * w)) := by
  obtain ⟨O, o1, o2, o3, o4⟩ := orientation hG hw hN
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have rowG : ∀ x, ∑ y, ones G.Adj x y = d := fun x => by rw [Reserve.sum_ones_row]; exact_mod_cast hG x
  have sub : ∀ (F : V → ℝ), ∑ x : (univ : Finset V), F x = ∑ x, F x := fun F => sum_coe_sort univ F
  have hrow : ∀ x, |∑ y, ones O x y - d / 2| ≤ 6 * √(d * w) := by
    intro x
    have h2 := o4 (Pi.single (.inl x) 1)
    have e : ∀ M : V → V → ℝ, En M (Pi.single (.inl x) 1) = ∑ y, M x y := fun M => by
      unfold En
      rw [sum_eq_single x (fun x' _ ne => sum_eq_zero fun y _ => by simp [ne]) (by simp)]
      exact sum_congr rfl fun y _ => by simp
    have e2 : ∑ z : V ⊕ V, (Pi.single (.inl x) 1 : V ⊕ V → ℝ) z ^ 2 = 1 := by
      rw [sum_eq_single (.inl x) (fun z _ ne => by simp [ne]) (by simp)]; simp
    rw [e, e, e2, rowG, mul_one] at h2
    exact h2
  have hcol : ∀ y, |∑ x, ones O x y - d / 2| ≤ 6 * √(d * w) := by
    intro x
    have h2 := o4 (Pi.single (.inr x) 1)
    have e : ∀ M : V → V → ℝ, En M (Pi.single (.inr x) 1) = ∑ y, M y x := fun M => by
      unfold En
      refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single x (fun x' _ ne => by simp [ne]) (by simp)]; simp
    have e2 : ∑ z : V ⊕ V, (Pi.single (.inr x) 1 : V ⊕ V → ℝ) z ^ 2 = 1 := by
      rw [sum_eq_single (.inr x) (fun z _ ne => by simp [ne]) (by simp)]; simp
    rw [e, e, e2, mul_one, sum_congr rfl fun y _ => ones_comm' G y x, rowG] at h2
    exact h2
  refine ⟨O, fun x y _ => ⟨mem_univ _, mem_univ _⟩, o1, o2, block_sub fun f g => ?_, fun x => ?_, fun y => ?_, .inr rfl, fun U hU t _ hr hc v => ?_⟩
  · obtain ⟨m, hm⟩ := hg f g
    refine ⟨m, ?_⟩
    have h2 := (abs_le.1 (o4 (Sum.elim (fun x => f x - m) fun x => g x - m))).1
    have e : ∀ M : V → V → ℝ, En M (Sum.elim (fun x => f x - m) fun x => g x - m) = ∑ x, ∑ y, M x y * (f x - g y) ^ 2 := fun M => by
      unfold En; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_; simp only [Sum.elim_inl, Sum.elim_inr]; ring
    rw [e, e, Fintype.sum_sum_type] at h2
    simp only [Sum.elim_inl, Sum.elim_inr] at h2
    have e3 : ∑ x, ∑ y, walkMatrix G d x y * (f x - g y) ^ 2 = (∑ x, ∑ y, ones G.Adj x y * (f x - g y) ^ 2) / d := by
      rw [sum_div]; refine sum_congr rfl fun x _ => ?_
      rw [sum_div]; exact sum_congr rfl fun y _ => by rw [walk_ones]; ring
    rw [e3, le_div_iff₀ dr] at hm
    have q0 : 0 ≤ ∑ x, (f x - m) ^ 2 + ∑ y, (g y - m) ^ 2 := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right h1 q0
    push_cast
    nlinarith
  · have := hrow x
    push_cast
    rw [← sub fun y => ones O x y] at this
    exact this
  · have := hcol y
    push_cast
    rw [← sub fun x => ones O x y] at this
    exact this
  · have e : (symG U hU).neighborSet v = {y | U v y} ∪ {y | U y v} := rfl
    rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun y h h' => hU _ _ h h') (Set.toFinite _) (Set.toFinite _), hr v (mem_univ _), hc v (mem_univ _)]
    ring
where
  ones_comm' (H : SimpleGraph V) (x y : V) : ones H.Adj x y = ones H.Adj y x := by
    unfold ones; congr 1; exact propext (H.adj_comm _ _)

/-- **Two parts.** -/
lemma base_two {γ er : ℝ} {d : ℕ} {G : SimpleGraph V} {I J : Finset V} (hG : IsRegular G d) (hJ : J = Iᶜ) (hS : ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J))
    (hg : HasBlockGap (walkMatrix G d) I J γ) (hγ : 0 ≤ γ) (her : 0 ≤ er) (d0 : 0 < d) :
    ∃ B, Base G d I J B 1 (d * γ / 4) er := by
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have nIJ : ∀ x, x ∈ I → x ∉ J := fun x hx h => by rw [hJ] at h; exact mem_compl.1 h hx
  have cov : ∀ x, x ∉ I → x ∈ J := fun x hx => by rw [hJ]; exact mem_compl.2 hx
  have sh : Shape G I J := .inr ⟨hJ, hS⟩
  let B : V → V → Prop := fun x y => x ∈ I ∧ y ∈ J ∧ G.Adj x y
  have oB : ∀ x ∈ I, ∀ y ∈ J, ones B x y = ones G.Adj x y := fun x hx y hy => by
    by_cases c : G.Adj x y
    · rw [ones_of c, ones_of (show B x y from ⟨hx, hy, c⟩)]
    · rw [ones_not c, ones_not fun h => c h.2.2]
  refine ⟨B, fun x y h => ⟨h.1, h.2.1⟩, fun x y h => h.2.2, fun x y h h' => nIJ x h.1 h'.2.1, Gap.mono (γ := d * γ) (block_sub fun f g => ?_) (by nlinarith [mul_nonneg dr.le hγ]), fun x => ?_, fun y => ?_, .inl rfl, fun U hU t hm hr hc v => ?_⟩
  · obtain ⟨m, hm⟩ := hg f g
    refine ⟨m, ?_⟩
    have e3 : ∑ x ∈ I, ∑ y ∈ J, walkMatrix G d x y * (f x - g y) ^ 2 = (∑ x ∈ I, ∑ y ∈ J, ones B x y * (f x - g y) ^ 2) / d := by
      rw [sum_div]; refine sum_congr rfl fun x hx => ?_
      rw [sum_div]; exact sum_congr rfl fun y hy => by rw [walk_ones, oB x hx y hy]; ring
    rw [e3, le_div_iff₀ dr] at hm
    linarith
  · have h1 : ∑ y, ones (rct B I J) x y = d := by
      rw [← hG x, ← row_reg sh x]; exact sum_congr rfl fun y _ => oB x x.2 y y.2
    rw [h1, Nat.cast_one, div_one, sub_self, abs_zero]; exact her
  · have h1 : ∑ x, ones (rct B I J) x y = d := by
      rw [← hG y, ← col_reg sh y]; exact sum_congr rfl fun x _ => oB x x.2 y y.2
    rw [h1, Nat.cast_one, div_one, sub_self, abs_zero]; exact her
  · rw [one_mul]
    by_cases hv : v ∈ I
    · rw [← hr v hv]
      congr 1; ext y
      exact ⟨fun h => h.elim id fun h => absurd (hm _ _ h).2 (nIJ v hv), .inl⟩
    · rw [← hc v (cov v hv)]
      congr 1; ext y
      exact ⟨fun h => h.elim (fun h => absurd (hm _ _ h).1 hv) id, .inr⟩

lemma arc_stage {p q : Vertex} (h : commutator.Arc p q) : commutator.stage q = commutator.stage p + 1 := h.stage_succ

lemma exists_arc : ∃ p q, commutator.Arc p q := by
  by_contra c
  push Not at c
  have h1 : ∀ p q : Vertex, Relation.EqvGen commutator.Arc p q → p = q := fun p q h => by
    induction h with
    | rel p q h => exact absurd h (c p q)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h2 := h1 _ _ (commutator_connected (.inl (0, true, 0)) (.inl (0, true, 1)))
  simp at h2

/-- A finite set of pairs given by a relation. -/
lemma exists_arr {P : Type} [Fintype P] (A : P → P → Prop) : ∃ Arr : Finset (P × P), ∀ p q, (p, q) ∈ Arr ↔ A p q := by
  classical exact ⟨univ.filter fun a => A a.1 a.2, fun p q => by simp⟩

/-- The pattern in one part or two parts. -/
lemma exists_pat {τ : ℝ} {d : ℕ} {G : SimpleGraph V} {I J : Finset V} {ν : (Vertex → V) → ℝ} (hS : Shape G I J) (hI : I.Nonempty) (H : ExactLaw τ G d I J ν) :
    ∃ Arr side, Pat d I J τ ν Arr side := by
  classical
  let side : Vertex → Finset V := fun p => if Even (commutator.stage p) then I else J
  have se : ∀ p, Even (commutator.stage p) → side p = I := fun p h => if_pos h
  have so : ∀ p, Odd (commutator.stage p) → side p = J := fun p h => if_neg (Nat.not_even_iff_odd.2 h)
  have ν0 := H.nonneg
  have I0 : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hI
  have zero : ∀ (p : Vertex) (x : V), x ∉ side p → prob ν (fun φ => φ p = x) = 0 := by
    intro p x hx
    rw [prob_as]
    refine sum_eq_zero fun φ _ => ?_
    split_ifs with h
    · by_contra c
      refine hx (h ▸ ?_)
      rcases Nat.even_or_odd (commutator.stage p) with e | e
      · rw [se p e]; exact H.even φ c p e
      · rw [so p e]; exact H.odd φ c p e
    · rfl
  have one : ∀ p x, prob ν (fun φ => φ p = x) = if x ∈ side p then (#I : ℝ)⁻¹ else 0 := by
    intro p x
    split_ifs with hx
    · rcases Nat.even_or_odd (commutator.stage p) with e | e
      · rw [se p e] at hx; exact H.one_even p e x hx
      · rw [so p e] at hx; exact H.one_odd p e x hx
    · exact zero p x hx
  have card : ∀ p, #(side p) = #I := by
    intro p
    have h1 : ∑ x, prob ν (fun φ => φ p = x) = 1 := by
      simp only [prob_as]
      rw [sum_comm, ← H.sum_one]
      exact sum_congr rfl fun φ _ => by simp
    simp only [one] at h1
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_inv_eq_one₀ I0.ne'] at h1
    exact_mod_cast h1
  obtain ⟨p₀, q₀, h₀⟩ := exists_arc
  rcases hS with ⟨rfl, rfl⟩ | -
  · have all : ∀ p, side p = univ := fun p => by simp [side]
    obtain ⟨Arr, mA⟩ := exists_arr commutator.Arc
    refine ⟨Arr, side, ⟨ν0, H.sum_one, one, fun a ha => H.arcs _ _ ((mA a.1 a.2).1 ha), H.pair, fun a ha h => ?_⟩,
      fun a _ => ⟨all _, all _⟩, fun a ha => .inl ((mA a.1 a.2).1 ha), fun p q h => .inl ((mA p q).2 h), fun p q h h' => ?_, ⟨(p₀, q₀), (mA _ _).2 h₀⟩, card, se, so⟩
    · have h1 := arc_stage ((mA a.1 a.2).1 ha); rw [h] at h1; exact absurd h1 (Nat.succ_ne_self _).symm
    · have h1 := arc_stage ((mA p q).1 h); have h2 := arc_stage ((mA q p).1 h'); omega
  · have oth : ∀ p q, Even (commutator.stage p) → (commutator.Arc p q ∨ commutator.Arc q p) → Odd (commutator.stage q) := fun p q h h' => by
      rcases h' with h' | h'
      · rw [arc_stage h']; exact h.add_one
      · rw [arc_stage h'] at h; exact Nat.not_even_iff_odd.1 fun c => Nat.not_even_iff_odd.2 c.add_one h
    have oth' : ∀ p q, Odd (commutator.stage p) → commutator.Arc p q → Even (commutator.stage q) := fun p q h h' => by
      rw [arc_stage h']; exact h.add_one
    obtain ⟨Arr, mA⟩ := exists_arr fun p q => Even (commutator.stage p) ∧ (commutator.Arc p q ∨ commutator.Arc q p)
    refine ⟨Arr, side, ⟨ν0, H.sum_one, one, fun a ha x y => ?_, H.pair, fun a ha h => ?_⟩,
      fun a ha => ?_, fun a ha => ((mA a.1 a.2).1 ha).2, fun p q h => ?_, fun p q h h' => ?_, ?_, card, se, so⟩
    · rcases ((mA a.1 a.2).1 ha).2 with h | h
      · exact H.arcs _ _ h x y
      · refine le_trans (le_of_eq ?_) (H.arcs _ _ h y x)
        congr 1; funext φ; exact propext and_comm
    · obtain ⟨h1, h2⟩ := (mA a.1 a.2).1 ha
      have h3 := oth _ _ h1 h2
      rw [← h] at h3
      exact Nat.not_even_iff_odd.2 h3 h1
    · obtain ⟨h1, h2⟩ := (mA a.1 a.2).1 ha
      exact ⟨se _ h1, so _ (oth _ _ h1 h2)⟩
    · rcases Nat.even_or_odd (commutator.stage p) with e | e
      · exact .inl ((mA _ _).2 ⟨e, .inl h⟩)
      · exact .inr ((mA _ _).2 ⟨oth' _ _ e h, .inr h⟩)
    · obtain ⟨h1, h2⟩ := (mA _ _).1 h
      exact Nat.not_even_iff_odd.2 (oth _ _ h1 h2) ((mA _ _).1 h').1
    · rcases Nat.even_or_odd (commutator.stage p₀) with e | e
      · exact ⟨(p₀, q₀), (mA _ _).2 ⟨e, .inl h₀⟩⟩
      · exact ⟨(q₀, p₀), (mA _ _).2 ⟨oth' _ _ e h₀, .inr h₀⟩⟩

end Decomp.Large
