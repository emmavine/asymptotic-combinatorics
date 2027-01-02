module

public import Duplex.Initial.Charge
public import Duplex.Initial.Runs

@[expose] public section

/-!
# The initial roles with a reserve of cold cells

The cells of the reserve with values of one sign give runs: the partial sums of the keys are distinct, since the values of the phase are
small and have the same sign. Each token is then replaced by another cell of its role and a segment of a run. No demand is kept.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Output K hL E η Q J h F₀ I} {b : Signature.Basis O.layers.last}
  {p q : Letter n}

/-- Small values of the same sign have distinct partial sums on the circle. -/
theorem part_injective {Cell' A : Type} [AddCommGroup A] {κ : Cell' → A} {ν ℓ : ℕ} {c : Fin ν → Fin ℓ → Cell'} {s : Fin ν}
    (φ : A →+ UnitAddCircle) (x : Fin ℓ → ℝ) (hx : ∀ l, φ (κ (c s l)) = x l) (h1 : (∀ l, 0 < x l) ∨ ∀ l, x l < 0) {r : ℝ}
    (hr : ∀ l, |x l| ≤ r) (hr1 : ℓ * r < 1) : Function.Injective (Roles.part κ c s) := by
  have key : ∀ i j : Fin (ℓ + 1), i < j → Roles.part κ c s i ≠ Roles.part κ c s j := fun i j hij he => by
    let S : Finset (Fin ℓ) := {l | i.val ≤ l.val ∧ l.val < j.val}
    have hij' : i.val < j.val := hij
    have h2 : Roles.part κ c s j = Roles.part κ c s i + ∑ l ∈ S, κ (c s l) := by
      rw [Roles.part, Roles.part, ← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [S, mem_union, mem_filter, mem_univ, true_and]
        omega
      · rw [disjoint_filter]
        intro l _ h
        omega
    have h3 : ∑ l ∈ S, κ (c s l) = 0 := by rwa [h2, left_eq_add] at he
    have h4 : ((∑ l ∈ S, x l : ℝ) : UnitAddCircle) = 0 := by
      have h5 := congrArg φ h3
      rw [map_sum, map_zero, sum_congr rfl fun l _ => hx l] at h5
      rw [← h5]
      exact map_sum (QuotientAddGroup.mk' _) _ _
    have hS : S.Nonempty := ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_refl _, hij'⟩⟩
    have hr0 : 0 ≤ r := (abs_nonneg _).trans (hr hS.choose)
    have h5 : |∑ l ∈ S, x l| < 1 := by
      refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ r fun l _ => hr l)) (lt_of_le_of_lt ?_ hr1)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hr0
      exact_mod_cast (card_le_univ S).trans (by simp)
    have h6 := eq_zero_of_coe h4 h5
    rcases h1 with h1 | h1
    · exact (sum_pos (fun l _ => h1 l) hS).ne' h6
    · exact (sum_neg (fun l _ => h1 l) hS).ne h6
  intro i j he
  rcases lt_trichotomy i j with h2 | h2 | h2
  · exact (key i j h2 he).elim
  · exact h2
  · exact (key j i h2 he.symm).elim

/-- The cells of the reserve are off the domain. -/
theorem reserve_off (H : Setting K E η Q J h) {θ : Phase n} {res : Finset (Cell n)} (hr : K.Reserve θ res) {e : Cell n}
    (he : e ∈ res) : e ∉ O.sel.dom O.sel.m := fun h1 => by
  have h2 : O.sel.dom O.sel.m = dom K O.last := by rw [← last_C]; exact O.layers.last_dom.symm
  rw [h2, mem_dom] at h1
  have h3 := (hr.cold e he).2
  rcases h1.2 with h4 | ⟨f, hf, h4⟩
  · exact H.valid.hot_cell e h4 h3
  · obtain ⟨v, h5, h6⟩ := not_disjoint_iff.mp h4
    exact disjoint_left.mp h3 h6 ((O.sizes.subset_H hf H).2 h5)

/-- The value of the key of a cold cell at the phase of the reserve. -/
theorem exists_value (H : Setting K E η Q J h) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) {θ : Phase n}
    {res : Finset (Cell n)} (hr : K.Reserve θ res) : ∃ φ : Dual K p q →+ UnitAddCircle, ∀ e ∈ res,
      (∀ w ∈ latin L e, w ∉ O.sel.X 0) → φ (key K p q (O.sel.X 0) e) = (rep (cellSum (latin L) θ e) : ℝ) := by
  obtain ⟨χ, ⟨h1, γ, h2, h3⟩, -⟩ := exists_normal hpq H.valid.dense.inside hp hq hr.exact
  refine ⟨AddMonoidHom.eval ⟨χ, h1⟩, fun e he hX => ?_⟩
  rw [coe_rep]
  refine (key_apply ⟨χ, h1⟩ e).trans ?_
  have h4 : osum L (O.sel.X 0) χ e = cellSum (latin L) χ e := by rw [osum, filter_true_of_mem hX]; rfl
  rw [show osum L (O.sel.X 0) ((⟨χ, h1⟩ : exactGroup L K.act K.H p q) : Phase n) e = _ from h4]
  have h5 : cellSum (latin L) θ e = cellSum (latin L) (fun v => χ v + γ v.1) e :=
    sum_congr rfl fun v hv => h3 v ((hr.cold e he).1 hv)
  rw [h5, show cellSum (latin L) (fun v => χ v + γ v.1) e = cellSum (latin L) χ e + cellSum (latin L) (fun v => γ v.1) e from
    cell_add _ _ _, cell_gauge h2, add_zero]

/-- The number of runs. -/
def runs (n : ℕ) : ℕ := ⌊n ^ᵣ 0.36⌋₊
/-- The length of a run. -/
def len (n : ℕ) : ℕ := ⌊n ^ᵣ 0.44⌋₊

theorem runs_le (H : Setting K E η Q J h) : (runs n : ℝ) ≤ n ^ᵣ 0.36 := Nat.floor_le (H.large.pos _).le
theorem len_le (H : Setting K E η Q J h) : (len n : ℝ) ≤ n ^ᵣ 0.44 := Nat.floor_le (H.large.pos _).le

/-- **The runs exist.** -/
theorem exists_reserve_runs (H : Setting K E η Q J h) (g : Exchange.Grid O.sel b.G) {θ : Phase n} {res : Finset (Cell n)}
    (hr : K.Reserve θ res) : ∃ c : Fin (runs n) → Fin (len n) → Cell n, (∀ s l, c s l ∈ res ∧ ∀ w ∈ latin L (c s l), w ∈ allowed O g.c) ∧
      (∀ s l s' l' w, w ∈ latin L (c s l) → w ∈ latin L (c s' l') → s = s' ∧ l = l') ∧
      ((∀ s l, 0 < rep (cellSum (latin L) θ (c s l))) ∨ ∀ s l, rep (cellSum (latin L) θ (c s l)) < 0) := by
  classical
  have hη := H.margin
  have hl := H.large
  let clean : Finset (Cell n) := {e ∈ res | ∀ w ∈ latin L e, w ∉ marked O g.c}
  let up : Finset (Cell n) := {e ∈ clean | 0 < rep (cellSum (latin L) θ e)}
  let down : Finset (Cell n) := {e ∈ clean | rep (cellSum (latin L) θ e) < 0}
  have h1 : res ⊆ (up ∪ down) ∪ univ.filter fun e => ∃ w ∈ marked O g.c, w ∈ latin L e := fun e he => by
    by_cases h2 : ∃ w ∈ marked O g.c, w ∈ latin L e
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · push Not at h2
      have h3 : e ∈ clean := mem_filter.mpr ⟨he, fun w hw hw' => h2 w hw' hw⟩
      have h4 : rep (cellSum (latin L) θ e) ≠ 0 := fun h => (hr.val e he).1 (by rw [← coe_rep (cellSum (latin L) θ e), h, AddCircle.coe_zero])
      refine mem_union_left _ (mem_union.mpr ?_)
      exact (lt_or_gt_of_ne h4).symm.imp (fun h => mem_filter.mpr ⟨h3, h⟩) fun h => mem_filter.mpr ⟨h3, h⟩
  have h2 : #(univ.filter fun e => ∃ w ∈ marked O g.c, w ∈ latin L e) ≤ #(marked O g.c) * n :=
    (card_le_card fun e he => mem_biUnion.mpr (by
      obtain ⟨w, hw, hw'⟩ := (mem_filter.mp he).2
      exact ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hw'⟩⟩)).trans
      (card_biUnion_le_card_mul (marked O g.c) (fun w => {e | w ∈ latin L e}) n fun w _ => (card_star hL w).le)
  have h3 : (#res : ℝ) ≤ #up + #down + #(marked O g.c) * n := by
    exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) h2))
  have h4 := hl.le_mul (c := 1.51) (card_marked H g) hl.self.le (Nat.cast_nonneg _) (by norm_num)
  have h5 := hl.absorb (C := 10) (a := 1.51) (b := 1.86) (by linarith [H.Q_large]) (by expo E)
  have h6 := hr.card
  have h7 : ((runs n * len n * (3 * n) : ℕ) : ℝ) ≤ 0.1 * n ^ᵣ 1.86 := by
    have h8 := hl.le_mul (c := 0.80) (runs_le H) (len_le H) (Nat.cast_nonneg _) (by norm_num)
    have h9 := hl.le_mul (c := 1.80) h8 hl.self.le (Nat.cast_nonneg _) (by norm_num)
    have h10 := hl.absorb (C := 30) (a := 1.80) (b := 1.86) (by linarith [H.Q_large]) (by expo E)
    push_cast
    linarith
  have h8 : 0 < n ^ᵣ 1.86 := hl.pos _
  have build : ∀ M ⊆ clean, (0.3 * n ^ᵣ 1.86 : ℝ) ≤ #M → ∃ c : Fin (runs n) → Fin (len n) → Cell n, (∀ s l, c s l ∈ M) ∧
      ∀ s l s' l' w, w ∈ latin L (c s l) → w ∈ latin L (c s' l') → s = s' ∧ l = l' := fun M _ hM => by
    obtain ⟨c, h9, h10⟩ := exists_disjoint (Exchange.ofLatin hL) M (runs n * len n) (by
      have h9 : ((runs n * len n * (3 * n) : ℕ) : ℝ) < #M := by linarith
      exact_mod_cast h9)
    refine ⟨fun s l => c (finProdFinEquiv (s, l)), fun s l => h9 _, fun s l s' l' w hw hw' => ?_⟩
    exact Prod.ext_iff.mp (finProdFinEquiv.injective (h10 _ _ w hw hw'))
  have hclean : ∀ e ∈ clean, e ∈ res ∧ ∀ w ∈ latin L e, w ∈ allowed O g.c := fun e he => by
    obtain ⟨h9, h10⟩ := mem_filter.mp he
    exact ⟨h9, fun w hw => not_marked ((hr.cold e h9).1 hw) (h10 w hw)⟩
  by_cases h9 : (0.3 * n ^ᵣ 1.86 : ℝ) ≤ #up
  · obtain ⟨c, h10, h11⟩ := build up (filter_subset _ _) h9
    exact ⟨c, fun s l => hclean _ (mem_filter.mp (h10 s l)).1, h11, .inl fun s l => (mem_filter.mp (h10 s l)).2⟩
  · obtain ⟨c, h10, h11⟩ := build down (filter_subset _ _) (by linarith)
    exact ⟨c, fun s l => hclean _ (mem_filter.mp (h10 s l)).1, h11, .inr fun s l => (mem_filter.mp (h10 s l)).2⟩

/-- **The case of a reserve.** -/
theorem initial_reserve {O : Output K hL E η Q J 0 F₀ I} {b : Signature.Basis O.layers.last} (H : Setting K E η Q J 0) {θ : Phase n}
    {res : Finset (Cell n)} (hr : K.Reserve θ res) {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  classical
  have hη := H.margin
  have hη0 := H.eta
  have hl := H.large
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair H
  obtain ⟨hfin, hcard⟩ := finite_dual H hp hq hpq
  have := Fintype.ofFinite (Dual K p q)
  obtain ⟨c, c1, c2, c3⟩ := exists_reserve_runs H g hr
  obtain ⟨φ, hφ⟩ := exists_value (O := O) H hp hq hpq hr
  let κ := key K p q (O.sel.X 0)
  let used : Finset (Letter n) := (univ : Finset (Fin (runs n) × Fin (len n))).biUnion fun a => latin L (c a.1 a.2)
  let W := allowed O g.c \ used
  have hWa : W ⊆ allowed O g.c := sdiff_subset
  set D := roles O W with hD
  have hcX : ∀ s l, ∀ w ∈ latin L (c s l), w ∉ O.sel.X 0 := fun s l w hw hX =>
    (mem_allowed.mp ((c1 s l).2 w hw)).2.1 (X_marks hX)
  have hX : (#(O.sel.X 0) : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε) := O.sel.card_X₀
  have hX0 : (0 : ℝ) ≤ #(O.sel.X 0) := Nat.cast_nonneg _
  -- the runs are separate
  have hsep : D.Separate κ c := by
    refine ⟨hcX, fun s l w hw e he hwe => ?_, fun s l s' l' w hw hw' => c2 s l s' l' w hw hw', fun s => ?_⟩
    · have h1 := Roles.of_letter he hwe (hcX s l w hw)
      exact (mem_sdiff.mp h1).2 (mem_biUnion.mpr ⟨(s, l), mem_univ _, hw⟩)
    · refine part_injective φ (fun l => rep (cellSum (latin L) θ (c s l))) (fun l => hφ _ (c1 s l).1 (hcX s l)) (c3.imp (fun h => h s)
        fun h => h s) (r := n ^ᵣ (-0.56)) (fun l => by rw [abs_rep]; exact (hr.val _ (c1 s l).1).2) ?_
      refine lt_of_le_of_lt (hl.le_mul (c := -0.12) (len_le H) le_rfl (hl.pos _).le (by norm_num)) ?_
      exact (hl.le_inv_const (C := 2) (by linarith [H.Q_large]) (by norm_num) (by expo E)).trans_lt (by norm_num)
  have hruns : n ^ᵣ 0.355 ≤ (runs n : ℝ) := hl.ge_floor le_rfl (by expo E) (by expo E)
  have hruns0 : 0 < runs n := by
    have h1 : (0 : ℝ) < runs n := (hl.pos _).trans_le hruns
    exact_mod_cast h1
  -- the letters which are not allowed
  have hW : (#Wᶜ : ℝ) ≤ n ^ᵣ (1 - 9000 * E.Δ) := by
    have h1 : Wᶜ ⊆ (allowed O g.c)ᶜ ∪ used := fun w hw => by
      by_contra h2
      simp only [mem_union, mem_compl, not_or, not_not] at h2
      exact mem_compl.mp hw (mem_sdiff.mpr h2)
    have h2 : #used ≤ runs n * len n * 3 := (card_biUnion_le_card_mul _ _ 3 fun a _ => (three L _).le).trans (by simp)
    have h3 : (#used : ℝ) ≤ n ^ᵣ 0.81 := by
      refine (Nat.cast_le.mpr h2).trans ?_
      push_cast
      exact hl.le_mul_const (by linarith [H.Q_large]) (hl.le_mul (runs_le H) (len_le H) (Nat.cast_nonneg _) le_rfl) (by positivity) (by expo E)
    have h4 : (#Wᶜ : ℝ) ≤ #(allowed O g.c)ᶜ + #used := by exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    exact h4.trans (hl.le_add (card_not_allowed H g) h3 (by expo E) (by expo E))
  -- the excluded centres
  let B₁ : Finset (Cell n) := {f | ¬ D.Ordinary f}
  let B₂ : Finset (Cell n) := {f | ∃ e ∈ D.hard κ (few n + 1) c, ¬ Disjoint (latin L f) (latin L e)}
  have h1 : (#B₁ : ℝ) ≤ n ^ᵣ (2 - 2 * E.u) := by
    have h2 := few_not_ordinary (O := O) H hW
    convert h2
  have h2 : (#(D.hard κ (few n + 1) c) : ℝ) ≤ n ^ᵣ 0.98 := by
    have h3 : (#(D.hard κ (few n + 1) c) : ℝ) * (len n + 1) ≤ #(O.sel.X 0) * (2 * (Fintype.card (Dual K p q) * (few n + 1 : ℕ))) := by
      exact_mod_cast Roles.card_hard (T := few n + 1) hsep hruns0
    have h4 : n ^ᵣ 0.44 ≤ (len n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h5 : (Fintype.card (Dual K p q) : ℝ) ≤ n ^ᵣ (1 + η) := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard.trans (finite_exact H hp hq hpq).2
    have h6 := hl.le_const_mul (C := 2) (c := 1.40 + 3 * η) (by linarith [H.Q_large]) (hl.le_mul h5 (few_le H) (Nat.cast_nonneg _) le_rfl)
      (by positivity) (by linarith)
    have h7 := h3.trans (hl.le_mul (c := 1.41) hX h6 (by positivity) (by expo E))
    have h8 : (0 : ℝ) < len n + 1 := by positivity
    rw [← le_div_iff₀ h8] at h7
    exact h7.trans (hl.le_div le_rfl h4 (by norm_num))
  have h3 : (#B₂ : ℝ) ≤ n ^ᵣ 1.99 := by
    have h4 := (Exchange.ofLatin hL).card_touch_set (D.hard κ (few n + 1) c)
    refine le_trans (le_trans (le_of_eq ?_) h4) (hl.le_const_mul (by linarith [H.Q_large])
      (hl.le_mul h2 hl.self.le (Nat.cast_nonneg _) le_rfl) (by positivity) (by expo E))
    exact congrArg Nat.cast (filter_card fun _ _ => Iff.rfl)
  refine ⟨B₁ ∪ B₂, ?_, fun f hf hfB => ?_⟩
  · have h4 : (#(B₁ ∪ B₂) : ℝ) ≤ #B₁ + #B₂ := by exact_mod_cast card_union_le _ _
    exact h4.trans (hl.le_add h1 h3 (by expo E) (by expo E))
  simp only [mem_union, not_or] at hfB
  have ho : D.Ordinary f := by
    by_contra h
    exact hfB.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine ⟨∅, initial_of_fill (W₀ := W) ha hball (empty_subset _) (by simp) fun Y hY hYX _ => ?_⟩
  have d1 : #(D.tokens f) = #(O.sel.X 0) * 2 := tokens_card ho
  have d2 := room_few H O hY
  have d3 : 2 * (#Y + #(D.tokens f)) < runs n := by
    have h4 : ((2 * (#Y + #(D.tokens f)) : ℕ) : ℝ) < runs n := by
      rw [d1]
      push_cast
      have h5 := hl.le_const_mul (C := 5) (c := 0.3) (by linarith [H.Q_large]) hX hX0 (by expo E)
      have h6 := hl.mono (a := 0.3) (b := 0.35) (by norm_num)
      have h7 := hl.absorb (C := 5) (a := 0.35) (b := 0.355) (by linarith [H.Q_large]) (by expo E)
      have h8 := hl.pos 0.35
      linarith
    exact_mod_cast h4
  have hB₂ : ∀ e ∈ D.hard κ (few n + 1) c, Disjoint (latin L f) (latin L e) := fun e he => by
    by_contra h
    exact hfB.2 (by simp only [B₂, mem_filter, mem_univ, true_and]; exact ⟨e, he, h⟩)
  obtain ⟨P, p1, P', p2, p3, p4, p5, p7⟩ := Roles.exists_segments hsep (Nat.lt_succ_self (few n)) (D.tokens f)
    (fun e he => ⟨ho.tokens_sub he, fun h => by
      obtain ⟨t, v, hv, rfl⟩ := ho.mem_tokens.mp he
      exact disjoint_left.mp (hB₂ _ h) ((Exchange.ofLatin hL).lab_mem f t) (tok_central (Roles.mem_at.mp hv).2 f)⟩) Y d3 (by omega)
  have hrun : ∀ e ∈ P', ∃ s l, e = c s l := fun e he => (p3 e he).1
  have hcross : ∀ e ∈ P, ∀ e' ∈ P', ∀ w ∈ latin L e, w ∉ latin L e' := fun e he e' he' w hw hw' => by
    obtain ⟨s, l, rfl⟩ := hrun e' he'
    exact hsep.off_R s l w hw' e (p1 he) hw
  have hdis : Disjoint P P' := disjoint_left.mpr fun e he he' => hcross e he e he' _ (label_mem 0 e) (label_mem 0 e)
  have e1 : ∀ e ∈ P ∪ P', ∀ w ∈ latin L e, w ∉ O.sel.X 0 → w ∈ allowed O g.c := fun e he w hw hX => by
    rcases mem_union.mp he with he | he
    · exact hWa (Roles.of_letter (p1 he) hw hX)
    · obtain ⟨s, l, rfl⟩ := hrun e he
      exact (c1 s l).2 w hw
  have e2 : ∀ v ∈ O.sel.X 0, #{e ∈ P ∪ P' | v ∈ latin L e} = 2 := fun v hv => by
    have h4 : ({e ∈ P ∪ P' | v ∈ latin L e} : Finset (Cell n)) = {e ∈ P | v ∈ latin L e} := by
      have h5 : ({e ∈ P' | v ∈ latin L e} : Finset (Cell n)) = ∅ := filter_eq_empty_iff.mpr fun {e} he hve => by
        obtain ⟨s, l, rfl⟩ := hrun e he
        exact hcX s l v hve hv
      rw [filter_union, h5, union_empty]
    rw [h4, deg_role p1 hv]
    exact two_tokens ho p4 hv
  have hS := same_tokens (W := W) (G := live K O.last) (fun w hw => allowed_live (hWa hw)) ho
    (fun e he w hw hX => allowed_live (e1 e he w hw hX)) e2
  have h4 := sigs_eq (b := b) H X_last hp hq hpq hS (by rw [sum_union hdis]; exact p7)
  refine ⟨P ∪ P', empty_subset _, fun e he => ?_, e2, fun e he e' he' hne w hw hw' => ?_, fun e he w hw hw' => ?_, e1, ?_, ?_, fun j => ?_⟩
  · rcases mem_union.mp he with he | he
    · exact not_dom ⟨_, D.role_X e (p1 he), D.role_mem e (p1 he)⟩
    · obtain ⟨s, l, rfl⟩ := hrun e he
      exact reserve_off H hr (c1 s l).1
  · rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
    · exact p5.apart e he e' he' hne w hw hw'
    · exact (hcross e he e' he' w hw hw').elim
    · exact (hcross e' he' e he w hw' hw).elim
    · obtain ⟨s, l, rfl⟩ := hrun e he
      obtain ⟨s', l', rfl⟩ := hrun e' he'
      obtain ⟨rfl, rfl⟩ := c2 s l s' l' w hw hw'
      exact (hne rfl).elim
  · rcases mem_union.mp he with he | he
    · exact p5.off e he w hw (hYX w hw') hw'
    · exact (p3 e he).2 w hw hw'
  · have h5 : #P = #(O.sel.X 0) * 2 := by
      rw [← d1]
      have h6 := congrArg Multiset.card p4
      rwa [Multiset.card_map, Multiset.card_map] at h6
    have h6 : #P' ≤ #(O.sel.X 0) * 2 * len n := p2.trans_eq (by rw [d1])
    have h7 : #(P ∪ P') ≤ 2 * (#(O.sel.X 0) * (len n + 1)) := by
      refine (card_union_le _ _).trans ?_
      calc _ ≤ #(O.sel.X 0) * 2 + #(O.sel.X 0) * 2 * len n := Nat.add_le_add h5.le h6
        _ = _ := by ring
    have h8 : (len n : ℝ) + 1 ≤ n ^ᵣ (0.44 + η) := hl.le_add (len_le H) (hl.one_le_pow le_rfl) le_rfl (by linarith)
    refine (Nat.cast_le.mpr h7).trans ?_
    push_cast
    exact hl.le_const_mul (by linarith [H.Q_large]) (hl.le_mul hX h8 (by positivity) le_rfl) (by positivity) (by expo E)
  · rw [h4]; rfl
  · rw [h4, Prod.snd_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (hl.pos _).le (b.t_pos j).le

end

end Duplex.Initial
