module

public import Schedules.Lemma8A

/-!
# Fourth order centred moments of two pairs of disjoint edges (from lemma 3)
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

def verts (e : Fin N × Fin N) : Finset (Fin N) := {e.1, e.2}

theorem apart2_iff {e f : Fin N × Fin N} : Apart2 e f ↔ Disjoint (verts e) (verts f) := by
  unfold Apart2 verts
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
  tauto

theorem card_verts {e : Fin N × Fin N} (h : e ∈ edges G) : (verts e).card = 2 :=
  card_pair (mem_filter.1 h).2.1.ne

/-- The common bound, in terms of the number of common vertices. -/
noncomputable def pb (N : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 + (if 1 ≤ k then 10 ^ 16 / (N : ℝ) ^ 5 else 0) +
    (if 2 ≤ k then 10 ^ 16 / (N : ℝ) ^ 4 else 0) + (if 3 ≤ k then 10 ^ 13 / (N : ℝ) ^ 3 else 0) +
    (if 4 ≤ k then 10 ^ 13 / (N : ℝ) ^ 2 else 0)

theorem pb_ge {R : ℝ} (R0 : 0 ≤ R) (k : ℕ) :
    10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 ≤ pb N R k ∧ (1 ≤ k → 10 ^ 16 / (N : ℝ) ^ 5 ≤ pb N R k) ∧
      (2 ≤ k → 10 ^ 16 / (N : ℝ) ^ 4 ≤ pb N R k) ∧ (3 ≤ k → 10 ^ 13 / (N : ℝ) ^ 3 ≤ pb N R k) ∧
      (4 ≤ k → 10 ^ 13 / (N : ℝ) ^ 2 ≤ pb N R k) := by
  have a : (0 : ℝ) ≤ 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 := div_nonneg (by positivity) (by positivity)
  have z : ∀ (p : Prop) [Decidable p] (x : ℝ), 0 ≤ x → 0 ≤ if p then x else 0 := fun p _ x hx => by
    split_ifs <;> [exact hx; rfl]
  have z1 := z (1 ≤ k) (10 ^ 16 / (N : ℝ) ^ 5) (by positivity)
  have z2 := z (2 ≤ k) (10 ^ 16 / (N : ℝ) ^ 4) (by positivity)
  have z3 := z (3 ≤ k) (10 ^ 13 / (N : ℝ) ^ 3) (by positivity)
  have z4 := z (4 ≤ k) (10 ^ 13 / (N : ℝ) ^ 2) (by positivity)
  unfold pb
  refine ⟨by linarith, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [if_pos h]; linarith
  · rw [if_pos h]; linarith
  · rw [if_pos h]; linarith
  · rw [if_pos h]; linarith

theorem prod_list_edges (j : ℝ) (L : List (Fin N × Fin N)) (σ : Perm (Fin N)) :
    (L.map fun e => me j e σ).prod = ∏ e ∈ L.toFinset, me j e σ ^ L.count e :=
  prod_list_map_count L _

/-- Lemma 3 for a list of edges. -/
theorem abs_ex_list_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (L : List (Fin N × Fin N))
    (hL : ∀ e ∈ L, e ∈ edges G) (l8 : L.length ≤ 8) (I : Finset (Fin N × Fin N)) (hI : Isolated L.toFinset I)
    (hI1 : ∀ e ∈ I, L.count e = 1) :
    |ex G (fun σ => (L.map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤ 10 ^ 13 / (N : ℝ) ^ L.toFinset.card ∧
      (I.Nonempty → |ex G (fun σ => (L.map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤
        10 ^ 16 / (N : ℝ) ^ (L.toFinset.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, Reg G N t R → 0 ≤ R → R ≤ N →
        |ex G (fun σ => (L.map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤
          10 ^ 19 * (R + 1) / (N : ℝ) ^ (L.toFinset.card + 2)) := by
  have e : (fun σ => (L.map fun e => me ((N : ℝ) - 1 - t) e σ).prod) =
      fun σ => ∏ e ∈ L.toFinset, me ((N : ℝ) - 1 - t) e σ ^ L.count e :=
    funext fun σ => prod_list_edges _ _ _
  rw [e]
  exact abs_ex_prod_pow_le h s hev (fun e he => hL e (List.mem_toFinset.1 he))
    ((List.toFinset_card_le L).trans l8) hI _ (fun e he => List.count_pos_iff.2 (List.mem_toFinset.1 he)) hI1

/-- The case where the two pairs share the edge `a`. -/
private theorem pair_common {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (R0 : 0 ≤ R)
    {a b d : Fin N × Fin N} (ha : a ∈ edges G) (hb : b ∈ edges G) (hd : d ∈ edges G) (ab : Apart2 a b)
    (ad : Apart2 a d) :
    |ex G (fun σ => ([a, b, a, d].map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤
      pb N R ((verts a ∪ verts b) ∩ (verts a ∪ verts d)).card := by
  have ne : ∀ x y : Fin N × Fin N, x ∈ edges G → Apart2 x y → x ≠ y := by
    rintro x y - q rfl
    exact q.1 rfl
  have nab := ne a b ha ab
  have nad := ne a d ha ad
  have mem : ∀ e ∈ [a, b, a, d], e ∈ edges G := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have va := card_verts ha
  have sub : verts a ⊆ (verts a ∪ verts b) ∩ (verts a ∪ verts d) :=
    subset_inter subset_union_left subset_union_left
  have p := pb_ge (N := N) R0 ((verts a ∪ verts b) ∩ (verts a ∪ verts d)).card
  have two : 2 ≤ ((verts a ∪ verts b) ∩ (verts a ∪ verts d)).card := va ▸ card_le_card sub
  by_cases bd : b = d
  · subst bd
    have tf : [a, b, a, b].toFinset = {a, b} := by
      ext x; simp [List.mem_toFinset]
    have c : [a, b, a, b].toFinset.card = 2 := by rw [tf, card_pair nab]
    have four : 4 ≤ ((verts a ∪ verts b) ∩ (verts a ∪ verts b)).card := by
      rw [inter_self, card_union_of_disjoint (apart2_iff.1 ab), va, card_verts hb]
    have r := (abs_ex_list_le h s hev [a, b, a, b] mem (by simp) ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
    rw [c] at r
    exact r.trans (p.2.2.2.2 four)
  have tf : [a, b, a, d].toFinset = {a, b, d} := by
    ext x; simp [List.mem_toFinset]; tauto
  have c : [a, b, a, d].toFinset.card = 3 := by
    rw [tf, card_insert_of_notMem, card_pair bd]
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨nab, nad⟩
  by_cases bdap : Apart2 b d
  · have iso : Isolated [a, b, a, d].toFinset {b} := by
      rw [tf]
      refine ⟨by simp, fun i hi e he ne' => ?_⟩
      rw [mem_singleton] at hi
      subst hi
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [apart2_symm ab, absurd rfl ne', bdap]
    have cnt : ∀ e ∈ ({b} : Finset (Fin N × Fin N)), [a, b, a, d].count e = 1 := by
      intro e he
      rw [mem_singleton] at he
      subst he
      rw [List.count_cons_of_ne nab, List.count_cons_self, List.count_cons_of_ne nab,
        List.count_cons_of_ne (Ne.symm bd), List.count_nil]
    have r := (abs_ex_list_le h s hev [a, b, a, d] mem (by simp) {b} iso cnt).2.1 (singleton_nonempty _)
    rw [c] at r
    exact r.trans (p.2.2.1 two)
  · have three : 3 ≤ ((verts a ∪ verts b) ∩ (verts a ∪ verts d)).card := by
      rw [apart2_iff, not_disjoint_iff] at bdap
      obtain ⟨z, zb, zd⟩ := bdap
      have za : z ∉ verts a := fun q => disjoint_left.1 (apart2_iff.1 ab) q zb
      have : insert z (verts a) ⊆ (verts a ∪ verts b) ∩ (verts a ∪ verts d) :=
        insert_subset (mem_inter.2 ⟨mem_union_right _ zb, mem_union_right _ zd⟩) sub
      have := card_le_card this
      rw [card_insert_of_notMem za, va] at this
      exact this
    have r := (abs_ex_list_le h s hev [a, b, a, d] mem (by simp) ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
    rw [c] at r
    exact r.trans (p.2.2.2.1 three)

set_option maxHeartbeats 1600000 in
/-- `E m_a m_b m_c m_d` for two pairs `(a, b)` and `(c, d)` of disjoint edges. -/
theorem abs_ex_two_pairs_le {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R)
    (R0 : 0 ≤ R) (RN : R ≤ N) {a b c d : Fin N × Fin N} (ha : a ∈ edges G) (hb : b ∈ edges G) (hc : c ∈ edges G)
    (hd : d ∈ edges G) (ab : Apart2 a b) (cd : Apart2 c d) :
    |ex G (fun σ => me ((N : ℝ) - 1 - t) a σ * me ((N : ℝ) - 1 - t) b σ * me ((N : ℝ) - 1 - t) c σ *
        me ((N : ℝ) - 1 - t) d σ)| ≤ pb N R ((verts a ∪ verts b) ∩ (verts c ∪ verts d)).card := by
  set j := (N : ℝ) - 1 - t with hj
  have prod : ∀ σ : Perm (Fin N), me j a σ * me j b σ * me j c σ * me j d σ =
      ([a, b, c, d].map fun e => me j e σ).prod := fun σ => by simp [mul_assoc]
  have comm : ∀ x y z w : Fin N × Fin N, x ∈ edges G → y ∈ edges G → w ∈ edges G → Apart2 x y → Apart2 x w →
      z = x → |ex G (fun σ => ([x, y, z, w].map fun e => me j e σ).prod)| ≤
        pb N R ((verts x ∪ verts y) ∩ (verts z ∪ verts w)).card := by
    rintro x y z w hx hy hw xy xw rfl
    exact pair_common h s hev R0 hx hy hw xy xw
  have rw4 : ∀ x y z w : Fin N × Fin N, (∀ σ : Perm (Fin N), me j a σ * me j b σ * me j c σ * me j d σ =
      ([x, y, z, w].map fun e => me j e σ).prod) →
      ex G (fun σ => me j a σ * me j b σ * me j c σ * me j d σ) =
        ex G (fun σ => ([x, y, z, w].map fun e => me j e σ).prod) := fun x y z w q => ex_congr fun σ _ => q σ
  by_cases h1 : c = a
  · rw [rw4 a b c d prod]
    exact comm a b c d ha hb hd ab (h1 ▸ cd) h1
  by_cases h2 : d = a
  · rw [rw4 a b d c (fun σ => by simp; ring), show verts c ∪ verts d = verts d ∪ verts c from union_comm _ _]
    exact comm a b d c ha hb hc ab (h2 ▸ apart2_symm cd) h2
  by_cases h3 : c = b
  · rw [rw4 b a c d (fun σ => by simp; ring), show verts a ∪ verts b = verts b ∪ verts a from union_comm _ _]
    exact comm b a c d hb ha hd (apart2_symm ab) (h3 ▸ cd) h3
  by_cases h4 : d = b
  · rw [rw4 b a d c (fun σ => by simp; ring), show verts a ∪ verts b = verts b ∪ verts a from union_comm _ _,
      show verts c ∪ verts d = verts d ∪ verts c from union_comm _ _]
    exact comm b a d c hb ha hc (apart2_symm ab) (h4 ▸ apart2_symm cd) h4
  -- four distinct edges
  rw [rw4 a b c d prod]
  have ne : ∀ x y : Fin N × Fin N, Apart2 x y → x ≠ y := by
    rintro x y q rfl
    exact q.1 rfl
  have nab := ne a b ab
  have ncd := ne c d cd
  have mem : ∀ e ∈ [a, b, c, d], e ∈ edges G := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have nd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true]
    exact ⟨⟨nab, Ne.symm h1, Ne.symm h2⟩, ⟨Ne.symm h3, Ne.symm h4⟩, ncd⟩
  have card : [a, b, c, d].toFinset.card = 4 := by rw [List.toFinset_card_of_nodup nd]; rfl
  have cnt : ∀ e ∈ [a, b, c, d], [a, b, c, d].count e = 1 := fun e he => List.count_eq_one_of_mem nd he
  have p := pb_ge (N := N) R0 ((verts a ∪ verts b) ∩ (verts c ∪ verts d)).card
  set k := ((verts a ∪ verts b) ∩ (verts c ∪ verts d)).card with hk
  rcases Nat.lt_or_ge k 2 with k2 | k2
  swap
  · have r := (abs_ex_list_le h s hev [a, b, c, d] mem (by simp) ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
    rw [← hj, card] at r
    refine r.trans (le_trans ?_ (p.2.2.1 k2))
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rcases Nat.eq_zero_or_pos k with k0 | k1
  · have dis : Disjoint (verts a ∪ verts b) (verts c ∪ verts d) := by
      rw [disjoint_iff_inter_eq_empty]; exact card_eq_zero.1 k0
    simp only [disjoint_union_left, disjoint_union_right, ← apart2_iff] at dis
    have iso : Isolated [a, b, c, d].toFinset [a, b, c, d].toFinset := by
      refine ⟨Subset.rfl, fun x hx y hy ne' => ?_⟩
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      obtain ⟨⟨ac, bc⟩, ad, bd⟩ := dis
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl ne'
        | assumption
        | exact apart2_symm (by assumption)
    have r := (abs_ex_list_le h s hev [a, b, c, d] mem (by simp) _ iso
      (fun e he => cnt e (List.mem_toFinset.1 he))).2.2 (by omega) R hR R0 RN
    rw [← hj, card] at r
    exact r.trans p.1
  · -- exactly one common vertex: one of `a`, `b` is isolated
    obtain ⟨z, hz⟩ := card_eq_one.1 (show k = 1 by omega)
    have out : ∀ x ∈ verts a ∪ verts b, x ≠ z → x ∉ verts c ∪ verts d := by
      intro x hx xz q
      have : x ∈ (verts a ∪ verts b) ∩ (verts c ∪ verts d) := mem_inter.2 ⟨hx, q⟩
      rw [hz, mem_singleton] at this
      exact xz this
    have key : ∀ x y : Fin N × Fin N, x ∈ [a, b] → y ∈ [a, b] → x ≠ y → Apart2 x y → z ∉ verts x →
        |ex G (fun σ => ([a, b, c, d].map fun e => me j e σ).prod)| ≤ pb N R k := by
      intro x y hx hy xy ap zx
      have xin : verts x ⊆ verts a ∪ verts b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact subset_union_left; exact subset_union_right]
      have far : Disjoint (verts x) (verts c ∪ verts d) :=
        disjoint_left.2 fun w hw => out w (xin hw) (fun q => zx (q ▸ hw))
      rw [disjoint_union_right] at far
      have iso : Isolated [a, b, c, d].toFinset {x} := by
        refine ⟨?_, fun i hi e he ne' => ?_⟩
        · rw [singleton_subset_iff, List.mem_toFinset]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          tauto
        rw [mem_singleton] at hi
        subst hi
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
        have other : e = a ∨ e = b → Apart2 i e := by
          intro q
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl <;> rcases q with rfl | rfl
          exacts [absurd rfl ne', ab, apart2_symm ab, absurd rfl ne']
        rcases he with rfl | rfl | rfl | rfl
        exacts [other (Or.inl rfl), other (Or.inr rfl), apart2_iff.2 far.1, apart2_iff.2 far.2]
      have r := (abs_ex_list_le h s hev [a, b, c, d] mem (by simp) {x} iso (fun e he => cnt e (by
        rw [mem_singleton] at he
        subst he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto))).2.1 (singleton_nonempty _)
      rw [← hj, card] at r
      exact r.trans (p.2.1 k1)
    by_cases za : z ∈ verts a
    · exact key b a (by simp) (by simp) nab.symm (apart2_symm ab)
        (disjoint_left.1 (apart2_iff.1 ab) za)
    · exact key a b (by simp) (by simp) nab ab za

end Schedules
