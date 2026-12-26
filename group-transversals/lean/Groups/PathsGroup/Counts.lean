module

public import Groups.PathsGroup.Tools

/-!
# The probabilities of the names and of the cells of the output
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical

namespace Inp

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {I : Inp G}

theorem σk (l : Fin I.k) : (I.σ l).castSucc ≠ I.s l := by
  have h := I.hs l
  unfold σ sig
  have : ∀ x : Fin 3, x ≠ 2 → (if x = 0 then (1 : Fin 2) else 0).castSucc ≠ x := by decide
  exact this _ h

/-- A cell of the output is an edge of a path. -/
theorem out_edge {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} {q : G × G} (h : q ∈ I.OO ω c ∪ I.II ω c) :
    ∃ l, ∃ t < I.L, edge (I.D ω l) (c l) t = q := by
  rcases mem_union.1 h with h | h <;> obtain ⟨⟨l, j⟩, -, e'⟩ := mem_image.1 h
  · exact ⟨l, 2 * j.val, by have := j.isLt; unfold Inp.L; omega, e'⟩
  · exact ⟨l, 2 * j.val + 1, by have := j.isLt; unfold Inp.L; omega, e'⟩

/-- The two vertices of an edge. -/
theorem edge_ends {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} {q : G × G} {l : Fin I.k} {t : ℕ} (h : edge (I.D ω l) (c l) t = q) :
    pj q (side (I.σ l) t) = vert (I.D ω l) (c l) t ∧ pj q (side (I.σ l) (t + 1)) = vert (I.D ω l) (c l) (t + 1) := by
  rw [← h]; exact pj_edge (I.D ω l) (c l) t

theorem edge_colour {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} {q : G × G} {l : Fin I.k} {t : ℕ} (h : edge (I.D ω l) (c l) t = q) :
    q.1 * q.2 = word (I.D ω l) (c l) t := by rw [← h, colour_edge]

/-! ## The common colours -/

theorem lamQ (h0 : I.Half) (hl : I.LamVal) (l : Fin I.k) (z : G) {A : I.Ev} {B : ℝ} (B0 : 0 ≤ B)
    (h1 : ∀ ω ∈ I.Wc, pr (I.S ω) (A ω) ≤ B) (h2 : ∀ ω c, A ω c → I.lam ω l = z) : I.Qf A ≤ 2 / Fintype.card G * B := by
  have w0 := W0 h0
  have n0 := n_pos (G := G)
  unfold Qf
  rw [div_le_iff₀ w0]
  have each : ∀ ω ∈ I.Wc, pr (I.S ω) (A ω) ≤ if I.lam ω l = z then B else 0 := by
    intro ω hω
    split_ifs with q
    · exact h1 ω hω
    · rw [pr_false _ fun c h => q (h2 ω c h)]
  refine (sum_le_sum each).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have a : ((I.Wc.filter fun ω => I.lam ω l = z).card : ℝ) * Fintype.card G ≤ Fintype.card I.Om := by
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (subset_univ _)))) (hl l z)
  have b : ((I.Wc.filter fun ω => I.lam ω l = z).card : ℝ) ≤ 2 / Fintype.card G * I.Wc.card := by
    have h0 : (Fintype.card I.Om : ℝ) ≤ 2 * I.Wc.card := h0
    rw [div_mul_eq_mul_div, le_div_iff₀ n0]
    linarith
  exact (mul_le_mul_of_nonneg_right b B0).trans (le_of_eq (by ring))

/-- An inner vertex with a given value. -/
theorem inner {Cp : ℕ} (h0 : I.Half) (F : I.PathFacts Cp) (l : Fin I.k) (t : ℕ) (g : G) :
    I.Qf (fun ω c => 0 < t ∧ t < I.L ∧ vert (I.D ω l) (c l) t = g) ≤ C1 G Cp := by
  refine Qf_le h0 fun ω hω => ?_
  by_cases q : 0 < t ∧ t < I.L
  · exact (pr_mono _ fun c _ h => h.2.2).trans (pr_vertex F hω l q.1 q.2 g)
  · exact le_of_eq_of_le (pr_false _ fun c h => q ⟨h.1, h.2.1⟩) C1_nonneg

theorem cardV : (Fintype.card (Fin I.k × Fin (I.L + 1)) : ℝ) = (I.k : ℝ) * ((I.L : ℝ) + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-! ## A name -/

/-- The events which give the name `z`: an inner vertex, a colour, a common colour. -/
def Ena (z : G) : (Fin I.k × Fin (I.L + 1)) ⊕ (Fin I.k × Fin (I.m + 2)) ⊕ Fin I.k → I.Ev
  | .inl p => fun ω c => 0 < p.2.val ∧ p.2.val < I.L ∧ vert (I.D ω p.1) (c p.1) p.2.val = z
  | .inr (.inl p) => fun _ c => c p.1 p.2 = z
  | .inr (.inr l) => fun ω _ => I.lam ω l = z

theorem name_event (v : (grModel G).Nam) (hv : ¬Imposed (grModel G) I.e I.f I.s v) {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G}
    (hc : c ∈ Fintype.piFinset (I.S ω)) (h : (grModel G).deg (I.OO ω c ∪ I.II ω c) v ≠ 0) : ∃ i, Ena v.2 i ω c := by
  obtain ⟨q, hq⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  obtain ⟨qm, qv⟩ := mem_filter.1 hq
  obtain ⟨l, t, tL, e'⟩ := out_edge qm
  have qv : nam q v.1 = v.2 := qv
  have tL' : t < 2 * I.m + 8 := tL
  obtain ⟨r, hr⟩ := I.meven
  have m2 := I.m2
  have imp : ∀ κ, v.1 = κ → κ ≠ I.s l → (nam (I.e l) κ = v.2 ∨ nam (I.f l) κ = v.2) → False := fun κ e ne h =>
    hv ⟨l, by rw [e]; exact ne, by rw [e]; exact h⟩
  have two3 : v.1 = 2 ∨ ∃ x : Fin 2, v.1 = x.castSucc := by
    have : ∀ i : Fin 3, i = 2 ∨ ∃ x : Fin 2, i = x.castSucc := by decide
    exact this _
  rcases two3 with h2 | ⟨x, h2⟩
  · rw [h2] at qv
    have qv : q.1 * q.2 = v.2 := qv
    rw [edge_colour e', word_eq (I.D ω) I.Z.nxt (fun _ => rfl) c l m2] at qv
    have no := imp 2 h2 (Ne.symm (I.hs l))
    unfold tau val at qv
    rcases kd_cases I.m t tL' with ⟨i, e', -⟩ | ⟨e', cs⟩ | ⟨e', cs⟩ | ⟨e', cs⟩ <;> rw [e'] at qv <;> dsimp only at qv
    · split_ifs at qv
      · exact ⟨.inr (.inl (I.Z.nxt l, i)), qv⟩
      · exact ⟨.inr (.inl (l, i)), qv⟩
    · rw [if_neg (by omega)] at qv
      exact (no (Or.inl qv)).elim
    · rw [if_neg (by omega)] at qv
      exact (no (Or.inr qv)).elim
    · split_ifs at qv
      · exact ⟨.inr (.inr (I.Z.nxt l)), qv⟩
      · exact ⟨.inr (.inr l), qv⟩
  · rw [h2, nam_pj] at qv
    have both : ∃ t', t' ≤ I.L ∧ x = side (I.σ l) t' ∧ vert (I.D ω l) (c l) t' = v.2 := by
      have h := edge_ends e'
      by_cases xs : x = side (I.σ l) t
      · exact ⟨t, tL.le, xs, by rw [← h.1, ← xs]; exact qv⟩
      · have xs' : x = side (I.σ l) (t + 1) := by
          rw [side_succ]
          exact (show ∀ a b : Fin 2, a ≠ b → a = 1 - b by decide) _ _ xs
        exact ⟨t + 1, tL, xs', by rw [← h.2, ← xs']; exact qv⟩
    obtain ⟨t', tl, xs, vz⟩ := both
    have no := imp _ h2
    by_cases q0 : t' = 0
    · subst q0
      have xσ : x = I.σ l := xs
      exact (no (by rw [xσ]; exact σk l) (Or.inl (by rw [nam_pj, xσ]; exact vz))).elim
    by_cases qL : t' = I.L
    · subst qL
      have xσ : x = I.σ l := by rw [xs, side_L]
      rw [vert_L hc] at vz
      exact (no (by rw [xσ]; exact σk l) (Or.inr (by rw [nam_pj, xσ]; exact vz))).elim
    exact ⟨.inl (l, ⟨t', Nat.lt_succ_of_le tl⟩), Nat.pos_of_ne_zero q0, lt_of_le_of_ne tl qL, vz⟩

theorem count_name {Cp : ℕ} (hl : I.LamVal) (h0 : I.Half) (F : I.PathFacts Cp) (v : (grModel G).Nam)
    (hv : ¬Imposed (grModel G) I.e I.f I.s v) :
    I.Qf (fun ω c => (grModel G).deg (I.OO ω c ∪ I.II ω c) v ≠ 0) ≤
      ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp + (I.k : ℝ) * ((I.m : ℝ) + 2) * Cp + 4 * I.k) / Fintype.card G := by
  refine (Qf_mono fun ω _ c hc h => name_event v hv hc h).trans ((Qf_union _).trans ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have b1 := sum_const_le fun p : Fin I.k × Fin (I.L + 1) => inner h0 F p.1 p.2.val v.2
  have b2 := sum_const_le fun p : Fin I.k × Fin (I.m + 2) =>
    Qf_le h0 (A := Ena v.2 (.inr (.inl p))) fun ω hω => pr_colour F hω p.1 p.2 v.2
  have b3 := sum_const_le fun l : Fin I.k =>
    lamQ h0 hl l v.2 (A := Ena v.2 (.inr (.inr l))) zero_le_one (fun ω _ => pr_le_one _ _) fun ω c h => h
  rw [cardV] at b1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at b2
  rw [Fintype.card_fin] at b3
  refine (add_le_add b1 (add_le_add b2 b3)).trans ?_
  have n0 := n_pos (G := G)
  have k0 : (0 : ℝ) ≤ I.k / Fintype.card G := by positivity
  have e : ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp + (I.k : ℝ) * ((I.m : ℝ) + 2) * Cp + 4 * I.k) / Fintype.card G =
      (I.k : ℝ) * ((I.L : ℝ) + 1) * (Cp / Fintype.card G) + (I.k * ((I.m : ℝ) + 2) * (Cp / Fintype.card G) +
        I.k * (2 / Fintype.card G * 1)) + 2 * (I.k / Fintype.card G) := by ring
  rw [e]
  linarith

/-! ## A cell -/

/-- An inner vertex of the cell `q` at the place `p`. -/
def Evc (q : G × G) (p : Fin I.k × Fin (I.L + 1)) : I.Ev := fun ω c => 0 < p.2.val ∧ p.2.val < I.L ∧
  vert (I.D ω p.1) (c p.1) p.2.val = pj q (side (I.σ p.1) p.2.val)

theorem cell_vertex (q : G × G) {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} (h : q ∈ I.OO ω c ∪ I.II ω c) :
    ∃ p, Evc q p ω c := by
  obtain ⟨l, t, tL, e'⟩ := out_edge h
  have h := edge_ends e'
  have tL' : t < 2 * I.m + 8 := tL
  rcases Nat.eq_zero_or_pos t with t0 | t0
  · have a : t + 1 < I.L := by unfold Inp.L; omega
    exact ⟨(l, ⟨t + 1, Nat.lt_succ_of_lt a⟩), Nat.succ_pos t, a, h.2.symm⟩
  · exact ⟨(l, ⟨t, Nat.lt_succ_of_lt tL⟩), t0, tL, h.1.symm⟩

theorem count_cell {Cp : ℕ} (h0 : I.Half) (F : I.PathFacts Cp) (q : G × G) :
    I.Qf (fun ω c => q ∈ I.OO ω c ∪ I.II ω c) ≤ ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp) / Fintype.card G := by
  have a1 : I.Qf (fun ω c => q ∈ I.OO ω c ∪ I.II ω c) ≤ I.Qf (fun ω c => ∃ p, Evc q p ω c) :=
    Qf_mono fun ω _ c _ h => cell_vertex q h
  have a2 : ∀ p : Fin I.k × Fin (I.L + 1), I.Qf (Evc q p) ≤ C1 G Cp := fun p =>
    inner h0 F p.1 p.2.val (pj q (side (I.σ p.1) p.2.val))
  have a3 := sum_const_le a2
  rw [cardV] at a3
  refine (a1.trans (Qf_union (Evc q))).trans (a3.trans (le_of_eq ?_))
  unfold C1
  ring

/-! ## A cell without imposed name -/

/-- The events which give the cell `q`: a free edge, or an edge with a common colour. -/
def Ece (q : G × G) : (Fin I.k × Fin (I.L + 1)) ⊕ Fin I.k ⊕ Fin I.k → I.Ev
  | .inl p => fun ω c => FreeEdge I.m p.2.val ∧ vert (I.D ω p.1) (c p.1) p.2.val = pj q (side (I.σ p.1) p.2.val) ∧
      vert (I.D ω p.1) (c p.1) (p.2.val + 1) = pj q (side (I.σ p.1) (p.2.val + 1))
  | .inr (.inl l) => fun ω c => I.lam ω (I.Z.nxt l) = q.1 * q.2 ∧
      vert (I.D ω l) (c l) (I.m + 4) = pj q (side (I.σ l) (I.m + 4))
  | .inr (.inr l) => fun ω c => I.lam ω l = q.1 * q.2 ∧
      vert (I.D ω l) (c l) (2 * I.m + 5) = pj q (side (I.σ l) (2 * I.m + 5))

theorem cell_event (q : G × G) (free : ∀ κ, ¬Imposed (grModel G) I.e I.f I.s (κ, (grModel G).na q κ)) {ω : I.Om}
    {c : Fin I.k → Fin (I.m + 2) → G} (hc : c ∈ Fintype.piFinset (I.S ω)) (h : q ∈ I.OO ω c ∪ I.II ω c) : ∃ i, Ece q i ω c := by
  obtain ⟨l, t, tL, e'⟩ := out_edge h
  have h := edge_ends e'
  have col := edge_colour e'
  have tL' : t < 2 * I.m + 8 := tL
  have m2 := I.m2
  have imp : ∀ κ : Fin 3, κ ≠ I.s l → (nam (I.e l) κ = nam q κ ∨ nam (I.f l) κ = nam q κ) → False :=
    fun κ ne w => free κ ⟨l, ne, w⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    exact imp _ (σk l) (Or.inl (by rw [nam_pj, nam_pj]; exact h.1.symm))
  have tlast : t ≠ 2 * I.m + 7 := by
    intro t7
    have b : t + 1 = I.L := by unfold Inp.L; omega
    have a := h.2
    rw [b, side_L, vert_L hc] at a
    exact imp _ (σk l) (Or.inr (by rw [nam_pj, nam_pj]; exact a.symm))
  have ta : t ≠ I.m + 2 := by
    rintro rfl
    have w : word (I.D ω l) (c l) (I.m + 2) = I.aa l := by
      unfold word
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl]; rfl
    exact imp 2 (Ne.symm (I.hs l)) (Or.inl (show I.aa l = q.1 * q.2 by rw [col, w]))
  have td : t ≠ I.m + 3 := by
    rintro rfl
    have w : word (I.D ω l) (c l) (I.m + 3) = I.dd l := by
      unfold word
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
    exact imp 2 (Ne.symm (I.hs l)) (Or.inr (show I.dd l = q.1 * q.2 by rw [col, w]))
  by_cases tm : t = I.m + 4
  · subst tm
    have w : word (I.D ω l) (c l) (I.m + 4) = I.lam ω (I.Z.nxt l) := by
      unfold word
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
    exact ⟨.inr (.inl l), by rw [col, w], h.1.symm⟩
  by_cases tl : t = 2 * I.m + 5
  · subst tl
    have w : word (I.D ω l) (c l) (2 * I.m + 5) = I.lam ω l := by
      unfold word
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_neg (by omega), if_pos rfl]; rfl
    exact ⟨.inr (.inr l), by rw [col, w], h.1.symm⟩
  have fe : FreeEdge I.m t := ⟨by omega, by omega, ta, td, tm, tl⟩
  exact ⟨.inl (l, ⟨t, Nat.lt_succ_of_lt tL⟩), fe, h.1.symm, h.2.symm⟩

theorem count_free {Cp : ℕ} (hl : I.LamVal) (h0 : I.Half) (F : I.PathFacts Cp) (q : G × G)
    (free : ∀ κ, ¬Imposed (grModel G) I.e I.f I.s (κ, (grModel G).na q κ)) :
    I.Qf (fun ω c => q ∈ I.OO ω c ∪ I.II ω c) ≤
      ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp + 4 * I.k * Cp) / (Fintype.card G : ℝ) ^ 2 := by
  refine (Qf_mono fun ω _ c hc h => cell_event q free hc h).trans ((Qf_union _).trans ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have n0 := n_pos (G := G)
  have b1 := sum_const_le fun p : Fin I.k × Fin (I.L + 1) =>
    Qf_le h0 (A := Ece q (.inl p)) (B := Cp / (Fintype.card G : ℝ) ^ 2) fun ω hω => by
      by_cases fr : FreeEdge I.m p.2.val
      · exact (pr_mono _ fun c _ h => h.2).trans (pr_edge F hω p.1 fr _ _)
      · exact le_of_eq_of_le (pr_false _ fun c h => fr h.1) (by positivity)
  have lamv : ∀ (l l' : Fin I.k) (t : ℕ), 0 < t → t < I.L →
      I.Qf (fun ω c => I.lam ω l' = q.1 * q.2 ∧ vert (I.D ω l) (c l) t = pj q (side (I.σ l) t)) ≤ 2 / Fintype.card G * C1 G Cp :=
    fun l l' t a b => lamQ h0 hl l' (q.1 * q.2) C1_nonneg
      (fun ω hω => (pr_mono _ fun c _ h => h.2).trans (pr_vertex F hω l a b _)) fun ω c h => h.1
  have b2 := sum_const_le fun l : Fin I.k => lamv l (I.Z.nxt l) (I.m + 4) (by omega) (by unfold Inp.L; omega)
  have b3 := sum_const_le fun l : Fin I.k => lamv l l (2 * I.m + 5) (by omega) (by unfold Inp.L; omega)
  rw [cardV] at b1
  rw [Fintype.card_fin] at b2 b3
  refine (add_le_add b1 (add_le_add b2 b3)).trans (le_of_eq ?_)
  unfold C1
  ring

end Inp

theorem partCounts : PartCounts := by
  intro G _ _ _ I Cp hl h0 F
  exact ⟨fun v hv => Inp.count_name hl h0 F v hv, fun q => Inp.count_cell h0 F q, fun q free => Inp.count_free hl h0 F q free⟩

end Groups.PG
