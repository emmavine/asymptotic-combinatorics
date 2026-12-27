module

public import Schedules.EdgeProbability

/-!
# Lemma 2: finer expansion of the edge probabilities in the complement of a regular graph

`G` is the host, `(N - 1 - t)`-regular on `N` vertices; `F = Gᶜ` is the `t`-regular graph already used.
`A` is what is left after removing `2m` vertices, `fdeg G A x` is the number of `F`-neighbours of `x` among the removed
vertices.
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of `F`-neighbours of `x` outside `A`. -/
def fdeg (A : Finset V) (x : V) : ℕ := (Aᶜ.filter fun w => ¬G.Adj x w).card

/-- `F`-neighbourhood of `x`. -/
def fN (x : V) : Finset V := univ.filter fun w => w ≠ x ∧ ¬G.Adj x w

/-- `G` is the complement of a `t`-regular graph on `N` vertices. -/
structure IsHost (N t : ℕ) : Prop where
  card : Fintype.card V = N
  deg : ∀ v : V, (nbr G univ v).card + t + 1 = N

/-- The regularity event `Reg(t)`: double and triple codegrees of `F` are concentrated. -/
structure Reg (N t : ℕ) (R : ℝ) : Prop where
  two : ∀ u v : V, u ≠ v → |((fN G u ∩ fN G v).card : ℝ) - (t : ℝ) ^ 2 / N| ≤ R
  three : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
    |((fN G u ∩ fN G v ∩ fN G w).card : ℝ) - (t : ℝ) ^ 3 / N ^ 2| ≤ R

variable {G} {N t m : ℕ} {A : Finset V} {u v v' w x : V}

theorem mem_fN : w ∈ fN G x ↔ w ≠ x ∧ ¬G.Adj x w := by simp [fN]

theorem card_fN (h : IsHost G N t) (x : V) : (fN G x).card = t := by
  have e : fN G x = miss G univ x := rfl
  have h1 := nbr_card_add_miss (G := G) (A := univ) (mem_univ x)
  have h2 := h.deg x
  have h3 := h.card
  rw [card_univ] at h1
  rw [e]; omega

theorem card_compl_eq (h : IsHost G N t) (hA : A.card + 2 * m = N) : (Aᶜ).card = 2 * m := by
  rw [card_compl, h.card]; omega

theorem fdeg_le (h : IsHost G N t) (hA : A.card + 2 * m = N) (x : V) : fdeg G A x ≤ 2 * m :=
  (card_filter_le _ _).trans (card_compl_eq h hA).le

theorem fdeg_le_t (h : IsHost G N t) (hx : x ∈ A) : fdeg G A x ≤ t := by
  refine le_trans (card_le_card fun w hw => ?_) (card_fN h x).le
  obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
  exact mem_fN.2 ⟨fun e => mem_compl.1 hw1 (e ▸ hx), hw2⟩

/-- Degrees in the induced host: `j - 2m + f(x)`. -/
theorem card_nbr (h : IsHost G N t) (hA : A.card + 2 * m = N) (hx : x ∈ A) :
    ((nbr G A x).card : ℝ) = ((N : ℝ) - 1 - t) - 2 * m + fdeg G A x := by
  have h1 := h.deg x
  have h2 : (nbr G univ x).card = (nbr G A x).card + (Aᶜ.filter (G.Adj x)).card := by
    unfold nbr
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
      union_compl]
  have h3 := card_filter_add_card_filter_not (s := Aᶜ) (G.Adj x)
  rw [card_compl_eq h hA] at h3
  change _ + fdeg G A x = _ at h3
  have : (nbr G A x).card + 2 * m + t + 1 = N + fdeg G A x := by omega
  have : ((nbr G A x).card : ℝ) + 2 * m + t + 1 = N + fdeg G A x := by exact_mod_cast this
  linarith

theorem card_miss_le (h : IsHost G N t) (x : V) : (miss G A x).card ≤ t := by
  refine le_trans (card_le_card fun w hw => ?_) (card_fN h x).le
  obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
  exact mem_fN.2 ⟨hw1, hw2⟩

theorem abs_deg_sub_le (h : IsHost G N t) (hA : A.card + 2 * m = N) (hx : x ∈ A) :
    |((nbr G A x).card : ℝ) - ((N : ℝ) - 1 - t)| ≤ (2 * m : ℕ) := by
  rw [card_nbr h hA hx]
  have h1 : (fdeg G A x : ℝ) ≤ 2 * m := by exact_mod_cast fdeg_le h hA x
  have h0 : (0 : ℝ) ≤ fdeg G A x := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

/-! ## Data of one removal step -/

theorem card_sdiff_pair (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) : (A \ {u, v}).card + 2 = A.card := by
  have s : {u, v} ⊆ A := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hu
    · rw [mem_singleton] at hz; exact hz ▸ hv
  have := card_sdiff_add_card_eq_card s
  rwa [card_pair huv] at this

theorem compl_sdiff_pair (A : Finset V) (u v : V) : (A \ {u, v})ᶜ = insert u (insert v Aᶜ) := by
  ext z
  simp only [mem_compl, mem_sdiff, mem_insert, mem_singleton]
  tauto

theorem fdeg_sdiff_pair (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (x : V) :
    fdeg G (A \ {u, v}) x = fdeg G A x + (if G.Adj x u then 0 else 1) + (if G.Adj x v then 0 else 1) := by
  unfold fdeg
  have nu : u ∉ Aᶜ := fun h => mem_compl.1 h hu
  have nv : v ∉ Aᶜ := fun h => mem_compl.1 h hv
  have key : ∀ (s : Finset V) (a : V), a ∉ s → ((insert a s).filter fun w => ¬G.Adj x w).card =
      (s.filter fun w => ¬G.Adj x w).card + if G.Adj x a then 0 else 1 := by
    intro s a ha
    rw [filter_insert]
    split_ifs with h
    · rfl
    · rw [card_insert_of_notMem (fun hm => ha (mem_filter.1 hm).1)]
  rw [compl_sdiff_pair, key _ u (by simp [huv, nu]), key _ v nv]
  omega

/-- The set `T'` of the identity: `F`-neighbours of `a` which are `G`-neighbours of `b`, inside `A`. -/
theorem card_diffN (h : IsHost G N t) (hA : A.card + 2 * m = N) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (R : ℝ) (hR : |((fN G a ∩ fN G b).card : ℝ) - (t : ℝ) ^ 2 / N| ≤ R) :
    |((diffN G A a b).card : ℝ) - (t - (t : ℝ) ^ 2 / N)| ≤ R + 2 * m + 1 := by
  have sub : diffN G A a b ⊆ fN G a \ fN G b := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
    obtain ⟨-, bx⟩ := mem_filter.1 h1
    exact mem_sdiff.2 ⟨mem_fN.2 ⟨h3, h2⟩, fun q => (mem_fN.1 q).2 bx⟩
  have sup : fN G a \ fN G b ⊆ diffN G A a b ∪ insert b Aᶜ := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    obtain ⟨xa, ax⟩ := mem_fN.1 h1
    rw [mem_union, mem_insert, mem_compl]
    by_cases xb : x = b
    · exact Or.inr (Or.inl xb)
    by_cases xA : x ∈ A
    · refine Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨xA, ?_⟩, ax, xa⟩)
      by_contra bx
      exact h2 (mem_fN.2 ⟨xb, bx⟩)
    · exact Or.inr (Or.inr xA)
  have c1 := card_le_card sub
  have c2 := (card_le_card sup).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  rw [card_compl_eq h hA] at c2
  have e := card_sdiff_add_card_inter (fN G a) (fN G b)
  rw [card_fN h a] at e
  have e' : ((fN G a \ fN G b).card : ℝ) = t - (fN G a ∩ fN G b).card := by
    have : ((fN G a \ fN G b).card : ℝ) + (fN G a ∩ fN G b).card = t := by exact_mod_cast e
    linarith
  have d1 : ((diffN G A a b).card : ℝ) ≤ (fN G a \ fN G b).card := by exact_mod_cast c1
  have d2 : ((fN G a \ fN G b).card : ℝ) ≤ (diffN G A a b).card + 2 * m + 1 := by
    have : (fN G a \ fN G b).card ≤ (diffN G A a b).card + 2 * m + 1 := by omega
    exact_mod_cast this
  have := abs_le.1 hR
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

theorem card_diffN_le (h : IsHost G N t) (a b : V) : (diffN G A a b).card ≤ t := by
  refine le_trans (card_le_card fun x hx => ?_) (card_fN h a).le
  obtain ⟨-, h2, h3⟩ := mem_filter.1 hx
  exact mem_fN.2 ⟨h3, h2⟩

/-- Sum over `T'` of the number of `F`-neighbours among the removed vertices and `u`. -/
theorem sum_diffN_fdeg (h : IsHost G N t) (hA : A.card + 2 * m = N) {a b : V} (hu : u ∈ A) (ha : a ∈ A)
    (hb : b ∈ A) (au : G.Adj u a) (bu : G.Adj u b) (hab : a ≠ b) {R : ℝ} (hR : Reg G N t R) :
    |(∑ x ∈ diffN G A a b, ((fdeg G A x : ℝ) + if G.Adj x u then 0 else 1)) -
      (2 * m + 1) * ((t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N ^ 2)| ≤ (2 * m + 1) * (2 * R + 2 * m + 1) := by
  set W := insert u Aᶜ with hW
  have nu : u ∉ Aᶜ := fun h => mem_compl.1 h hu
  have cW : W.card = 2 * m + 1 := by rw [hW, card_insert_of_notMem nu, card_compl_eq h hA]
  have swap : (∑ x ∈ diffN G A a b, ((fdeg G A x : ℝ) + if G.Adj x u then 0 else 1)) =
      ∑ w ∈ W, (((diffN G A a b).filter fun x => ¬G.Adj x w).card : ℝ) := by
    have e1 : ∀ x, (fdeg G A x : ℝ) + (if G.Adj x u then 0 else 1) = ∑ w ∈ W, if G.Adj x w then 0 else 1 := by
      intro x
      rw [hW, sum_insert nu, add_comm]
      congr 1
      unfold fdeg
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun w _ => by split_ifs <;> simp_all
    have e2 : ∀ w, (((diffN G A a b).filter fun x => ¬G.Adj x w).card : ℝ) =
        ∑ x ∈ diffN G A a b, if G.Adj x w then 0 else 1 := by
      intro w
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
    simp only [e1, e2]
    exact sum_comm
  have each : ∀ w ∈ W, |((((diffN G A a b).filter fun x => ¬G.Adj x w).card : ℝ)) -
      ((t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N ^ 2)| ≤ 2 * R + 2 * m + 1 := by
    intro w hw
    have wa : a ≠ w := by
      rintro rfl
      rcases mem_insert.1 hw with rfl | hw
      · exact au.ne rfl
      · exact mem_compl.1 hw ha
    have wb : b ≠ w := by
      rintro rfl
      rcases mem_insert.1 hw with rfl | hw
      · exact bu.ne rfl
      · exact mem_compl.1 hw hb
    set P := fN G a ∩ fN G w with hP
    have sub : (diffN G A a b).filter (fun x => ¬G.Adj x w) ⊆ P \ fN G b := by
      intro x hx
      obtain ⟨hx1, xw⟩ := mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx1
      obtain ⟨xA, bx⟩ := mem_filter.1 h1
      refine mem_sdiff.2 ⟨mem_inter.2 ⟨mem_fN.2 ⟨h3, h2⟩, mem_fN.2 ⟨?_, fun q => xw q.symm⟩⟩,
        fun q => (mem_fN.1 q).2 bx⟩
      intro e
      rcases mem_insert.1 hw with q | q
      · exact h2 (by rw [e, q]; exact au.symm)
      · exact mem_compl.1 q (e ▸ xA)
    have sup : P \ fN G b ⊆ (diffN G A a b).filter (fun x => ¬G.Adj x w) ∪ insert b Aᶜ := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨q1, q2⟩ := mem_inter.1 h1
      obtain ⟨xa, ax⟩ := mem_fN.1 q1
      obtain ⟨xw, wx⟩ := mem_fN.1 q2
      rw [mem_union, mem_insert, mem_compl]
      by_cases xb : x = b
      · exact Or.inr (Or.inl xb)
      by_cases xA : x ∈ A
      swap
      · exact Or.inr (Or.inr xA)
      refine Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨xA, ?_⟩, ax, xa⟩, fun q => wx q.symm⟩)
      by_contra bx
      exact h2 (mem_fN.2 ⟨xb, bx⟩)
    have c1 := card_le_card sub
    have c2 := (card_le_card sup).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_compl_eq h hA] at c2
    have e := card_sdiff_add_card_inter P (fN G b)
    have e' : ((P \ fN G b).card : ℝ) = P.card - (P ∩ fN G b).card := by
      have : ((P \ fN G b).card : ℝ) + (P ∩ fN G b).card = P.card := by exact_mod_cast e
      linarith
    have i3 : P ∩ fN G b = fN G a ∩ fN G b ∩ fN G w := by rw [hP]; exact inter_right_comm _ _ _
    have r2 := abs_le.1 (hR.two a w wa)
    have r3 := abs_le.1 (hR.three a b w hab wa wb)
    rw [← hP] at r2
    rw [← i3] at r3
    have d1 : ((((diffN G A a b).filter fun x => ¬G.Adj x w).card : ℝ)) ≤ (P \ fN G b).card := by
      exact_mod_cast c1
    have d2 : ((P \ fN G b).card : ℝ) ≤
        (((diffN G A a b).filter fun x => ¬G.Adj x w).card : ℝ) + 2 * m + 1 := by
      have : (P \ fN G b).card ≤ ((diffN G A a b).filter fun x => ¬G.Adj x w).card + 2 * m + 1 := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [r2.1, r2.2, r3.1, r3.2]
  have e : (2 * (m : ℝ) + 1) * ((t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N ^ 2) =
      ∑ w ∈ W, ((t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N ^ 2) := by
    rw [sum_const, cW, nsmul_eq_mul]; push_cast; ring
  rw [swap, e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [cW, nsmul_eq_mul]; push_cast; ring

end Schedules
