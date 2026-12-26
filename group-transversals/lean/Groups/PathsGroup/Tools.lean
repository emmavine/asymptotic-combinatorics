module

public import Groups.PathsGroup.Setup

/-!
# The probability of an event (`Qf`), and the facts of `PathFacts` as real inequalities

Used by `Defects` and `Counts`.
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical

section Pr

variable {J X : Type} [Fintype J] [DecidableEq J] (S : J → Finset X)

theorem pr_mono {A B : (J → X) → Prop} (h : ∀ c ∈ Fintype.piFinset S, A c → B c) : pr S A ≤ pr S B := by
  unfold pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)
  obtain ⟨c1, c2⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨c1, h c c1 c2⟩

theorem pr_false {A : (J → X) → Prop} (h : ∀ c, ¬A c) : pr S A = 0 := by
  unfold pr
  rw [filter_eq_empty_iff.2 fun c _ => h c, card_empty, Nat.cast_zero, zero_div]

theorem pr_le_one (A : (J → X) → Prop) : pr S A ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem pr_union {T : Type} [Fintype T] (A : T → (J → X) → Prop) : pr S (fun c => ∃ i, A i c) ≤ ∑ i, pr S (A i) := by
  unfold pr
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have sub : ((Fintype.piFinset S).filter fun c => ∃ i, A i c) ⊆ univ.biUnion fun i => (Fintype.piFinset S).filter fun c => A i c := by
    intro c hc
    obtain ⟨c1, i, c2⟩ := mem_filter.1 hc
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨c1, c2⟩⟩
  have q := (card_le_card sub).trans card_biUnion_le
  exact_mod_cast (by convert q)

end Pr

theorem nam_pj {H : Type} [Group H] (p : H × H) (κ : Fin 2) : nam p κ.castSucc = pj p κ := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two κ with rfl | rfl <;> rfl

namespace Inp

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (I : Inp G)

/-- Events depending on the common colours and the paths. -/
abbrev Ev : Type := I.Om → (Fin I.k → Fin (I.m + 2) → G) → Prop

variable {I}

theorem n_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos

theorem W0 (h : I.Half) : (0 : ℝ) < I.Wc.card := by
  have a : (0 : ℝ) < Fintype.card I.Om := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨((fun _ => 0, fun _ => 1) : I.Om)⟩
  have b : (Fintype.card I.Om : ℝ) ≤ 2 * I.Wc.card := h
  linarith

theorem Qf_le (h0 : I.Half) {A : I.Ev} {B : ℝ} (h : ∀ ω ∈ I.Wc, pr (I.S ω) (A ω) ≤ B) : I.Qf A ≤ B := by
  unfold Qf
  rw [div_le_iff₀ (W0 h0), mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

theorem Qf_mono {A B : I.Ev} (h : ∀ ω ∈ I.Wc, ∀ c ∈ Fintype.piFinset (I.S ω), A ω c → B ω c) : I.Qf A ≤ I.Qf B :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω hω => pr_mono _ (h ω hω)) (Nat.cast_nonneg _)

theorem Qf_union {T : Type} [Fintype T] (A : T → I.Ev) : I.Qf (fun ω c => ∃ i, A i ω c) ≤ ∑ i, I.Qf (A i) := by
  unfold Qf
  rw [← sum_div, sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => pr_union _ fun i => A i ω) (Nat.cast_nonneg _)

/-- Union of a family of events of the same probability. -/
theorem sum_const_le {T : Type} [Fintype T] {F : T → ℝ} {B : ℝ} (h : ∀ i, F i ≤ B) : ∑ i, F i ≤ (Fintype.card T : ℝ) * B := by
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## The facts for one path -/

section Facts

variable {Cp : ℕ} (F : I.PathFacts Cp) {ω : I.Om} (hω : ω ∈ I.Wc)

/-- The bound for one coincidence. -/
noncomputable abbrev C1 (G : Type) [Fintype G] (Cp : ℕ) : ℝ := Cp / Fintype.card G

theorem C1_nonneg : 0 ≤ C1 G Cp := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ofnat {X : Type} {A S : Finset X} (j : ℕ) (h : A.card * Fintype.card G ^ j ≤ Cp * S.card) :
    (A.card : ℝ) ≤ Cp / (Fintype.card G : ℝ) ^ j * S.card := by
  have := n_pos (G := G)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem ofnat1 {X : Type} {A S : Finset X} (h : A.card * Fintype.card G ≤ Cp * S.card) : (A.card : ℝ) ≤ C1 G Cp * S.card := by
  have := ofnat (G := G) (Cp := Cp) (A := A) (S := S) 1 (by rwa [pow_one])
  rwa [pow_one] at this

include F hω

theorem Sne (l : Fin I.k) : (I.S ω l).Nonempty := (F ω hω l).1

theorem pr_vertex (l : Fin I.k) {t : ℕ} (a : 0 < t) (b : t < I.L) (g : G) :
    pr (I.S ω) (fun c => vert (I.D ω l) (c l) t = g) ≤ C1 G Cp :=
  pr_one (I.S ω) l (Sne F hω) (fun x => vert (I.D ω l) x t = g) _ (ofnat1 (by convert (F ω hω l).2.1 t a b g <;> rfl))

theorem pr_vertex2 (l l' : Fin I.k) (ll : l ≠ l') {t : ℕ} (a : 0 < t) (b : t < I.L) (t' : ℕ) :
    pr (I.S ω) (fun c => vert (I.D ω l) (c l) t = vert (I.D ω l') (c l') t') ≤ C1 G Cp :=
  pr_two (I.S ω) l l' ll (Sne F hω) (fun x y => vert (I.D ω l) x t = vert (I.D ω l') y t') _ fun _ _ =>
    ofnat1 (by convert (F ω hω l).2.1 t a b _ <;> rfl)

theorem pr_same (l : Fin I.k) {t t' : ℕ} (a : t < t') (b : t' ≤ I.L) (h : side (I.σ l) t = side (I.σ l) t') :
    pr (I.S ω) (fun c => vert (I.D ω l) (c l) t = vert (I.D ω l) (c l) t') ≤ C1 G Cp :=
  pr_one (I.S ω) l (Sne F hω) (fun x => vert (I.D ω l) x t = vert (I.D ω l) x t') _
    (ofnat1 (by convert (F ω hω l).2.2.1 t t' a b h <;> rfl))

theorem pr_colour (l : Fin I.k) (i : Fin (I.m + 2)) (g : G) : pr (I.S ω) (fun c => c l i = g) ≤ C1 G Cp :=
  pr_one (I.S ω) l (Sne F hω) (fun x => x i = g) _ (ofnat1 (by convert (F ω hω l).2.2.2.1 i g <;> rfl))

theorem pr_colour2 {l l' : Fin I.k} {i j : Fin (I.m + 2)} (h : (l, i) ≠ (l', j)) :
    pr (I.S ω) (fun c => c l i = c l' j) ≤ C1 G Cp := by
  by_cases ll : l = l'
  · subst ll
    have ij : i ≠ j := fun q => h (by rw [q])
    exact pr_one (I.S ω) l (Sne F hω) (fun x => x i = x j) _ (ofnat1 (by convert (F ω hω l).2.2.2.2.1 i j ij <;> rfl))
  · exact pr_two (I.S ω) l l' ll (Sne F hω) (fun x y => x i = y j) _ fun _ _ =>
      ofnat1 (by convert (F ω hω l).2.2.2.1 i _ <;> rfl)

theorem pr_edge (l : Fin I.k) {t : ℕ} (h : FreeEdge I.m t) (g g' : G) :
    pr (I.S ω) (fun c => vert (I.D ω l) (c l) t = g ∧ vert (I.D ω l) (c l) (t + 1) = g') ≤ Cp / (Fintype.card G : ℝ) ^ 2 :=
  pr_one (I.S ω) l (Sne F hω) (fun x => vert (I.D ω l) x t = g ∧ vert (I.D ω l) x (t + 1) = g') _
    (ofnat 2 (by convert (F ω hω l).2.2.2.2.2 t h g g' <;> rfl))

end Facts

/-! ## The ends -/

theorem side_L (x : Fin 2) : side x I.L = x := by
  unfold side Inp.L
  rw [if_pos (by omega)]

theorem vert_L {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} (hc : c ∈ Fintype.piFinset (I.S ω)) (l : Fin I.k) :
    vert (I.D ω l) (c l) I.L = I.vv l := (mem_filter.1 (Fintype.mem_piFinset.1 hc l)).2

end Inp

end Groups.PG
