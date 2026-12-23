module

public import RuskeySavage.Tools.Dispersion
public import RuskeySavage.Tools.Diffusion
public import RuskeySavage.Tools.EnergyLoss

@[expose] public section

/-!
# The removal proposition

`p = B + max(1, C₅) + 6`, `j = ⌊2(p+1)/a⌋ + 1` and `H₀ = j + 1`, as in the article. `RemovalHyp` collects the
hypotheses; `cutW` is the weight left after the deletions. The degrees are then corrected by the diffusion lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Walks and iterates of a kernel -/

/-- A nonzero entry of `P^j` gives a walk with `j` edges. -/
lemma exists_walk_of_iterP {P : α → α → ℝ} {G : SimpleGraph α} (hG : ∀ u v, P u v ≠ 0 → G.Adj u v)
    (w : α) (j : ℕ) (u : α) (h : iterP P j (fun v => if v = w then 1 else 0) u ≠ 0) :
    ∃ p : G.Walk u w, p.length = j := by
  induction j generalizing u with
  | zero =>
    have : u = w := by by_contra hc; exact h (by simp [iterP, hc])
    subst this
    exact ⟨Walk.nil, rfl⟩
  | succ j ih =>
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := ih v (right_ne_zero_of_mul hv)
    exact ⟨Walk.cons (hG u v (left_ne_zero_of_mul hv)) p, by rw [Walk.length_cons, hp]⟩

/-- `P^j f` at `u`, when `f` is bounded by `c`, the entries of `P^j` by `m`, and only the vertices of `N`
matter. -/
lemma abs_iterP_sparse_le {P : α → α → ℝ} (hP : ∀ u v, 0 ≤ P u v) {j : ℕ} {u : α} {f : α → ℝ}
    {m c : ℝ} (hm : ∀ w, iterP P j (fun v => if v = w then 1 else 0) u ≤ m)
    (hf : ∀ v, |f v| ≤ c) (N : Finset α)
    (hN : ∀ w, f w ≠ 0 → iterP P j (fun v => if v = w then 1 else 0) u ≠ 0 → w ∈ N) :
    |iterP P j f u| ≤ m * c * N.card := by
  rw [iterP_eq_sum]
  have h0 : ∀ w, 0 ≤ iterP P j (fun v => if v = w then 1 else 0) u := fun w =>
    iterP_nonneg hP (fun v => by split_ifs <;> norm_num) j u
  calc |∑ w, iterP P j (fun v => if v = w then 1 else 0) u * f w|
      = |∑ w ∈ N, iterP P j (fun v => if v = w then 1 else 0) u * f w| := by
        rw [← sum_subset (subset_univ N) fun w _ hw => ?_]
        by_cases hfw : f w = 0
        · rw [hfw, mul_zero]
        · by_cases hq : iterP P j (fun v => if v = w then 1 else 0) u = 0
          · rw [hq, zero_mul]
          · exact absurd (hN w hfw hq) hw
    _ ≤ ∑ w ∈ N, |iterP P j (fun v => if v = w then 1 else 0) u * f w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ N, m * c := sum_le_sum fun w _ => by
        rw [abs_mul, abs_of_nonneg (h0 w)]
        exact mul_le_mul (hm w) (hf w) (abs_nonneg _) ((h0 w).trans (hm w))
    _ = m * c * N.card := by rw [sum_const, nsmul_eq_mul]; ring

/-! ## Hypotheses -/

/-- Hypotheses of the removal proposition. -/
structure RemovalHyp (n : ℕ) (a C₅ c₀ : ℝ) (H₀ : ℕ) (pos : α → V n) (E : Finset (Sym2 α))
    (Y : Sym2 α → ℝ) (S : Finset α) (E₁ E₂ : Finset (Sym2 α)) : Prop where
  fiber : ∀ x, (univ.filter fun p => pos p = x).card ≤ 2
  adj : ∀ p q, s(p, q) ∈ E → (Q n).Adj (pos p) (pos q)
  weight : IsWeight E Y
  deg_one : ∀ p, wdeg Y p = 1
  small : ∀ e, Y e ≤ (n : ℝ) ^ (-a)
  balance : ∑ p ∈ S, sgn (pos p) = 0
  loc : ∀ p, (Nat.card {q // (q ∈ S ∨ ∃ e ∈ E₁, q ∈ e) ∧
    ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} : ℝ) ≤ c₀
  few : (E₂.card : ℝ) ≤ (n : ℝ) ^ C₅
  few_deg : ∀ p, (deg E₂ p : ℝ) ≤ c₀

open Classical in
/-- What remains of `Y` after the deletions. -/
noncomputable def cutW (Y : Sym2 α → ℝ) (S : Finset α) (E₁ E₂ : Finset (Sym2 α)) : Sym2 α → ℝ :=
  fun e => if e ∈ E₁ ∪ E₂ ∨ ∃ p ∈ e, p ∈ S then 0 else Y e

variable {a C₅ c₀ : ℝ} {H₀ : ℕ} {pos : α → V n} {E : Finset (Sym2 α)} {Y : Sym2 α → ℝ}
  {S : Finset α} {E₁ E₂ : Finset (Sym2 α)}

lemma cutW_ne {e : Sym2 α} :
    cutW Y S E₁ E₂ e ≠ 0 ↔ Y e ≠ 0 ∧ e ∉ E₁ ∪ E₂ ∧ ∀ p ∈ e, p ∉ S := by
  classical
  unfold cutW
  split_ifs with h
  · refine ⟨fun h' => absurd rfl h', fun h' => ?_⟩
    rcases h with h | ⟨p, hp, hpS⟩
    · exact absurd h h'.2.1
    · exact absurd hpS (h'.2.2 p hp)
  · push Not at h
    exact ⟨fun h' => ⟨h', h.1, h.2⟩, fun h' => h'.1⟩

lemma cutW_eq_of_ne {e : Sym2 α} (h : cutW Y S E₁ E₂ e ≠ 0) : cutW Y S E₁ E₂ e = Y e := by
  classical
  unfold cutW at h ⊢
  split_ifs at h ⊢ with h1
  · exact absurd rfl h
  · rfl

namespace RemovalHyp

variable (h : RemovalHyp n a C₅ c₀ H₀ pos E Y S E₁ E₂)

include h

lemma cut_nonneg (e : Sym2 α) : 0 ≤ cutW Y S E₁ E₂ e := by
  classical
  unfold cutW; split_ifs <;> [exact le_rfl; exact h.weight.nonneg e]

lemma cut_le (e : Sym2 α) : cutW Y S E₁ E₂ e ≤ Y e := by
  classical
  unfold cutW; split_ifs <;> [exact h.weight.nonneg e; exact le_rfl]

lemma cut_weight : IsWeight E (cutW Y S E₁ E₂) :=
  ⟨h.cut_nonneg, fun e he => le_antisymm ((h.cut_le e).trans_eq (h.weight.off e he)) (h.cut_nonneg e)⟩

lemma adj_of_ne {u v : α} (hY : Y s(u, v) ≠ 0) : (edgeGraph (wsupp Y)).Adj u v := by
  rw [edgeGraph, fromEdgeSet_adj]
  refine ⟨mem_wsupp.2 hY, fun huv => ?_⟩
  subst huv
  exact (h.adj u u (h.weight.mem_of_ne hY)).ne rfl

open Classical in
/-- The touched places within `H₀` links of `v`. -/
noncomputable def touched (_h : RemovalHyp n a C₅ c₀ H₀ pos E Y S E₁ E₂) (v : α) : Finset α :=
  univ.filter fun q => (q ∈ S ∨ ∃ e ∈ E₁, q ∈ e) ∧
    ∃ w : (edgeGraph (wsupp Y)).Walk v q, w.length ≤ H₀

lemma card_touched (v : α) : ((h.touched v).card : ℝ) ≤ c₀ := by
  classical
  have := h.loc v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  exact this

lemma mem_touched {v q : α} :
    q ∈ h.touched v ↔ (q ∈ S ∨ ∃ e ∈ E₁, q ∈ e) ∧
      ∃ w : (edgeGraph (wsupp Y)).Walk v q, w.length ≤ H₀ := by
  classical
  unfold touched; simp

/-- A place has at most `2n` neighbors for `Y`. -/
lemma card_nbr_le (q : α) : (univ.filter fun w => Y s(q, w) ≠ 0).card ≤ 2 * n := by
  classical
  have h1 : (univ.filter fun w => Y s(q, w) ≠ 0).card ≤
      2 * (univ.image fun i : Fin n => fl i (pos q)).card := by
    refine card_le_mul_card_image_of_maps_to (f := pos) (fun w hw => ?_) 2 fun x _ => ?_
    · obtain ⟨i, hi⟩ := adj_iff_flip.1 (h.adj q w (h.weight.mem_of_ne (mem_filter.1 hw).2))
      exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
    · refine (card_le_card fun w hw => ?_).trans (h.fiber x)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩
  refine h1.trans (Nat.mul_le_mul_left 2 (card_image_le.trans_eq ?_))
  rw [card_univ, Fintype.card_fin]

/-- The lost degree at a remaining place: at most `2 c₀ n^{-a}`. -/
lemma loss_le (hH : 1 ≤ H₀) {v : α} (hv : v ∉ S) :
    1 - wdeg (cutW Y S E₁ E₂) v ≤ 2 * c₀ * (n : ℝ) ^ (-a) := by
  classical
  have hη : 0 ≤ (n : ℝ) ^ (-a) := by positivity
  set D₂ := univ.filter fun q => s(v, q) ∈ E₂
  have h2 : (D₂.card : ℝ) ≤ c₀ := by
    refine le_trans ?_ (h.few_deg v)
    have : D₂.card ≤ deg E₂ v := by
      unfold deg
      refine card_le_card_of_injOn (fun q => s(v, q)) (fun q hq => ?_) fun q _ q' _ hqq =>
        Sym2.congr_right.1 hqq
      exact mem_filter.2 ⟨(mem_filter.1 hq).2, Sym2.mem_mk_left _ _⟩
    exact_mod_cast this
  have h3 : ∀ q, Y s(v, q) - cutW Y S E₁ E₂ s(v, q) ≤
      if q ∈ h.touched v ∪ D₂ then (n : ℝ) ^ (-a) else 0 := by
    intro q
    by_cases hc : cutW Y S E₁ E₂ s(v, q) = 0
    · rw [hc, sub_zero]
      by_cases hY : Y s(v, q) = 0
      · rw [hY]; split_ifs <;> [exact hη; exact le_rfl]
      · have hq : q ∈ h.touched v ∪ D₂ := by
          by_contra hq
          rw [mem_union, not_or] at hq
          have hwalk : ∃ w : (edgeGraph (wsupp Y)).Walk v q, w.length ≤ H₀ :=
            ⟨Walk.cons (h.adj_of_ne hY) Walk.nil, by simpa using hH⟩
          refine cutW_ne.2 ⟨hY, fun he => ?_, fun p hp hpS => ?_⟩ hc
          · rcases mem_union.1 he with he | he
            · exact hq.1 (h.mem_touched.2 ⟨Or.inr ⟨_, he, Sym2.mem_mk_right _ _⟩, hwalk⟩)
            · exact hq.2 (mem_filter.2 ⟨mem_univ _, he⟩)
          · rcases Sym2.mem_iff.1 hp with rfl | rfl
            · exact hv hpS
            · exact hq.1 (h.mem_touched.2 ⟨Or.inl hpS, hwalk⟩)
        rw [if_pos hq]; exact h.small _
    · rw [cutW_eq_of_ne hc, sub_self]; split_ifs <;> [exact hη; exact le_rfl]
  calc 1 - wdeg (cutW Y S E₁ E₂) v = ∑ q, (Y s(v, q) - cutW Y S E₁ E₂ s(v, q)) := by
        rw [sum_sub_distrib, ← h.deg_one v]; rfl
    _ ≤ ∑ q, if q ∈ h.touched v ∪ D₂ then (n : ℝ) ^ (-a) else 0 := sum_le_sum fun q _ => h3 q
    _ = (h.touched v ∪ D₂).card * (n : ℝ) ^ (-a) := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * c₀ * (n : ℝ) ^ (-a) := by
        refine mul_le_mul_of_nonneg_right ?_ hη
        have : ((h.touched v ∪ D₂).card : ℝ) ≤ (h.touched v).card + D₂.card := by
          exact_mod_cast card_union_le _ _
        linarith [h.card_touched v]

open Classical in
/-- The places that may have lost some degree, within `H₀ - 1` links of `v`. -/
noncomputable def affected (h : RemovalHyp n a C₅ c₀ H₀ pos E Y S E₁ E₂) (v : α) : Finset α :=
  (h.touched v ∪ E₂.biUnion fun e => univ.filter fun w => w ∈ e) ∪
    (h.touched v).biUnion fun q => univ.filter fun w => Y s(q, w) ≠ 0

lemma card_affected_le (v : α) :
    ((h.affected v).card : ℝ) ≤ (2 * n + 1) * c₀ + 2 * (n : ℝ) ^ C₅ := by
  classical
  have h1 : (h.affected v).card ≤ ((h.touched v).card + E₂.card * 2) +
      (h.touched v).card * (2 * n) := by
    unfold affected
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · refine card_biUnion_le_card_mul _ _ _ fun e _ => ?_
      induction e using Sym2.ind with
      | h x y =>
        refine (card_le_card (t := {x, y}) fun p hp => ?_).trans card_le_two
        simpa using (mem_filter.1 hp).2
    · exact card_biUnion_le_card_mul _ _ _ fun q _ => h.card_nbr_le q
  have h2 : ((h.affected v).card : ℝ) ≤ ((h.touched v).card + E₂.card * 2) +
      (h.touched v).card * (2 * n) := by exact_mod_cast h1
  have h3 := h.card_touched v
  have h4 := h.few
  have h5 : ((h.touched v).card : ℝ) * (2 * n) ≤ c₀ * (2 * n) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

/-- If `w` lost some degree and is at most `H₀ - 1` links away from `v`, it is in `affected v`. -/
lemma mem_affected {v w : α} (hwS : w ∉ S) (hw : wdeg (cutW Y S E₁ E₂) w ≠ 1)
    (p : (edgeGraph (wsupp Y)).Walk v w) (hp : p.length + 1 ≤ H₀) : w ∈ h.affected v := by
  classical
  have h1 : ∃ q, Y s(w, q) ≠ cutW Y S E₁ E₂ s(w, q) := by
    by_contra hc
    push Not at hc
    refine hw ?_
    rw [← h.deg_one w]
    exact (sum_congr rfl fun q _ => (hc q).symm)
  obtain ⟨q, hq⟩ := h1
  have hc0 : cutW Y S E₁ E₂ s(w, q) = 0 := by
    by_contra hc; exact hq (cutW_eq_of_ne hc).symm
  have hY : Y s(w, q) ≠ 0 := fun h' => hq (by rw [hc0, h'])
  unfold affected
  rw [mem_union, mem_union]
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
  refine cutW_ne.2 ⟨hY, fun he => ?_, fun x hx hxS => ?_⟩ hc0
  · rcases mem_union.1 he with he | he
    · exact k1 (h.mem_touched.2 ⟨Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩, p, by omega⟩)
    · exact k2 (mem_biUnion.2 ⟨_, he, mem_filter.2 ⟨mem_univ _, Sym2.mem_mk_left _ _⟩⟩)
  · rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hwS hxS
    · refine k3 (mem_biUnion.2 ⟨x, h.mem_touched.2 ⟨Or.inl hxS, p.concat (h.adj_of_ne hY), ?_⟩,
        mem_filter.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩⟩)
      rw [Walk.length_concat]; exact hp

end RemovalHyp

/-! ## Numerical bounds -/

lemma sgn_eq (v : V n) : sgn v = 1 ∨ sgn v = -1 := by
  unfold sgn; split_ifs <;> simp

/-- `((2n+1) c₀ + 2 n^{C₅}) n^{-(B + m + 6)} ≤ n^{-(B+5)}` with `m = max(1, C₅)`. -/
lemma removal_numeric {B C₅ c₀ x : ℝ} (hc : 1 ≤ c₀) (hx : 3 * c₀ + 2 ≤ x) :
    x ^ (-(B + max 1 C₅ + 6)) * 1 * ((2 * x + 1) * c₀ + 2 * x ^ C₅) ≤ x ^ (-(B + 5)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set m := max 1 C₅
  have h1 : x ≤ x ^ m := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have h2 : x ^ C₅ ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have h3 : (2 * x + 1) * c₀ + 2 * x ^ C₅ ≤ x * x ^ m := by
    have h4 : (2 * x + 1) * c₀ ≤ 3 * c₀ * x ^ m := by nlinarith
    have h5 : (3 * c₀ + 2) * x ^ m ≤ x * x ^ m :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    linarith
  calc _ ≤ x ^ (-(B + m + 6)) * 1 * (x * x ^ m) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = x ^ (-(B + 5)) := by
        rw [mul_one, show x * x ^ m = x ^ (1 + m) by rw [Real.rpow_add hx0, Real.rpow_one],
          ← Real.rpow_add hx0]
        congr 1; ring

/-- Entries of `P^j` for a weight `X ≤ Y` whose nonzero degrees are at least one half. -/
lemma RemovalHyp.entries_le {a C₅ c₀ : ℝ} {H₀ : ℕ} {pos : α → V n} {E : Finset (Sym2 α)}
    {Y : Sym2 α → ℝ} {S : Finset α} {E₁ E₂ : Finset (Sym2 α)}
    (h : RemovalHyp n a C₅ c₀ H₀ pos E Y S E₁ E₂) (ha : 0 < a) {p : ℝ} (hp : 0 < p) {j : ℕ}
    (hj : j = ⌊2 * (p + 1) / a⌋₊ + 1) (hn : (8 * j * 4 : ℝ) ^ ((j : ℝ) / 2) ≤ (n : ℝ))
    {X : Sym2 α → ℝ} (hX : IsWeight E X) (hXY : ∀ e, X e ≤ Y e)
    (hd : ∀ u, wdeg X u = 0 ∨ 1 / 2 ≤ wdeg X u) (u w : α) :
    iterP (walkOf X) j (fun v => if v = w then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
  have hη : 0 ≤ (n : ℝ) ^ (-a) := by positivity
  have e : (fun v => if v = w then (1 : ℝ) else 0) =
      fun v => @ite ℝ (v = w) (Classical.propDecidable _) 1 0 := by funext v; congr
  rw [e]
  classical
  refine dispersion_explicit (pos := pos) ha hp (by norm_num) hj hn (walkOf_nonneg hX)
    (sum_walkOf_le hX) (fun u v hv => ?_) (fun u x => ?_) le_rfl u w
  · refine h.adj u v (hX.mem_of_ne fun h0 => hv ?_)
    unfold walkOf; rw [h0, zero_div]
  · have h1 : ∀ v, walkOf X u v ≤ 2 * (n : ℝ) ^ (-a) := fun v => by
      unfold walkOf
      rcases hd u with h0 | h0
      · rw [h0, div_zero]; positivity
      · rw [div_le_iff₀ (by linarith)]
        have := (hXY s(u, v)).trans (h.small s(u, v))
        nlinarith
    calc ∑ v ∈ univ.filter (fun v => pos v = x), walkOf X u v
        ≤ ∑ _v ∈ univ.filter (fun v => pos v = x), 2 * (n : ℝ) ^ (-a) :=
          sum_le_sum fun v _ => h1 v
      _ = (univ.filter fun v => pos v = x).card * (2 * (n : ℝ) ^ (-a)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * (n : ℝ) ^ (-a)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h.fiber x) (by positivity)
      _ = 4 * (n : ℝ) ^ (-a) := by ring

/-- Average after `j` steps of a function carried by the places that lost some degree. -/
lemma RemovalHyp.average_le {a B C₅ c₀ : ℝ} {pos : α → V n} {E : Finset (Sym2 α)}
    {Y : Sym2 α → ℝ} {S : Finset α} {E₁ E₂ : Finset (Sym2 α)} {j : ℕ}
    (h : RemovalHyp n a C₅ c₀ (j + 1) pos E Y S E₁ E₂) (ha : 0 < a) (hB : 0 < B) (hc : 1 ≤ c₀)
    (hj : j = ⌊2 * ((B + max 1 C₅ + 6) + 1) / a⌋₊ + 1)
    (hn : (8 * j * 4 : ℝ) ^ ((j : ℝ) / 2) ≤ (n : ℝ)) (hn3 : 3 * c₀ + 2 ≤ (n : ℝ))
    {X : Sym2 α → ℝ} (hX : IsWeight E X) (hXY : ∀ e, X e ≤ Y e)
    (hd : ∀ u, wdeg X u = 0 ∨ 1 / 2 ≤ wdeg X u) {f : α → ℝ} (hf1 : ∀ v, |f v| ≤ 1)
    (hf : ∀ w, f w ≠ 0 → w ∉ S ∧ wdeg (cutW Y S E₁ E₂) w ≠ 1) (u : α) :
    |iterP (walkOf X) j f u| ≤ (n : ℝ) ^ (-(B + 5)) := by
  have hm : (1 : ℝ) ≤ max 1 C₅ := le_max_left _ _
  have h1 := abs_iterP_sparse_le (walkOf_nonneg hX) (u := u)
    (fun w => h.entries_le ha (by linarith) hj hn hX hXY hd u w) hf1 (h.affected u)
    (fun w hfw hw => ?_)
  · refine h1.trans (le_trans ?_ (removal_numeric (C₅ := C₅) hc hn3))
    exact mul_le_mul_of_nonneg_left (h.card_affected_le u) (by positivity)
  · have hG : ∀ x y, walkOf X x y ≠ 0 → (edgeGraph (wsupp Y)).Adj x y := fun x y hxy => by
      refine h.adj_of_ne fun h0 => hxy ?_
      have h2 : X s(x, y) = 0 := le_antisymm ((hXY _).trans_eq h0) (hX.nonneg _)
      unfold walkOf; rw [h2, zero_div]
    obtain ⟨p, hp⟩ := exists_walk_of_iterP hG w j u hw
    exact h.mem_affected (hf w hfw).1 (hf w hfw).2 p (by omega)

/-! ## The corollary -/

/-- **The removal proposition**, with every constant explicit. -/
theorem removal_core {a B C₅ c₀ : ℝ} {pos : α → V n} {E : Finset (Sym2 α)} {Y : Sym2 α → ℝ}
    {S : Finset α} {E₁ E₂ : Finset (Sym2 α)} {j : ℕ}
    (h : RemovalHyp n a C₅ c₀ (j + 1) pos E Y S E₁ E₂) (ha : 0 < a) (hB : 0 < B) (hc : 1 ≤ c₀)
    (hj : j = ⌊2 * ((B + max 1 C₅ + 6) + 1) / a⌋₊ + 1)
    (hn : (8 * j * 4 : ℝ) ^ ((j : ℝ) / 2) ≤ (n : ℝ)) (hn3 : 3 * c₀ + 2 ≤ (n : ℝ))
    (hgap : HasGap Y ((n : ℝ) ^ (-B))) {ε : ℝ}
    (hε : ε = (16 * (j : ℝ) ^ 2 * c₀ + 8 * j * c₀ + 2 * c₀) * (n : ℝ) ^ (-a) + 16 * (n : ℝ)⁻¹)
    (hε2 : ε ≤ 1 / 2) :
    ∃ Y' : Sym2 α → ℝ, (∀ e, 0 ≤ Y' e) ∧
      (∀ e, Y' e ≠ 0 ↔ Y e ≠ 0 ∧ e ∉ E₁ ∪ E₂ ∧ ∀ p ∈ e, p ∉ S) ∧
      (∀ p, p ∉ S → wdeg Y' p = 1) ∧ (∀ e, Y' e ≠ 0 → |Y' e - Y e| ≤ ε * Y e) ∧
      ∀ g₀ : ℝ, 0 ≤ g₀ → HasGap Y g₀ → HasGap Y' ((1 - ε) * g₀) := by
  classical
  have hn5 : (5 : ℝ) ≤ n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 1 ≤ n := by exact_mod_cast hn1
  set η : ℝ := (n : ℝ) ^ (-a) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  set i₁ : ℝ := (n : ℝ)⁻¹ with hi₁
  have hi0 : 0 < i₁ := inv_pos.2 hn0
  have hi1 : i₁ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the three partial errors
  set ε₁ := 16 * (j : ℝ) ^ 2 * c₀ * η + 4 * i₁ with hε₁
  set ε₂ := 8 * j * c₀ * η + 12 * i₁ with hε₂
  set ε₃ := 2 * c₀ * η with hε₃
  have hsum : ε = ε₁ + ε₂ + ε₃ := by rw [hε, hε₁, hε₂, hε₃]; ring
  have h1p : 0 ≤ ε₁ := by positivity
  have h2p : 0 ≤ ε₂ := by positivity
  have h3p : 0 ≤ ε₃ := by positivity
  set Z := cutW Y S E₁ E₂ with hZ
  have hZw : IsWeight E Z := h.cut_weight
  have hZle : ∀ e, Z e ≤ Y e := h.cut_le
  have hZS : ∀ v ∈ S, wdeg Z v = 0 := fun v hv => sum_eq_zero fun u _ => by
    by_contra hne
    exact (cutW_ne.1 hne).2.2 v (Sym2.mem_mk_left _ _) hv
  have hloss : ∀ v ∉ S, 1 - wdeg Z v ≤ ε₃ := fun v hv => h.loss_le (by omega) hv
  have hZ1 : ∀ v, wdeg Z v ≤ 1 := fun v => (wdeg_mono hZle v).trans_eq (h.deg_one v)
  have hZhalf : ∀ v ∉ S, 1 / 2 ≤ wdeg Z v := fun v hv => by linarith [hloss v hv]
  have hZd : ∀ v, wdeg Z v = 0 ∨ 1 / 2 ≤ wdeg Z v := fun v => by
    by_cases hv : v ∈ S
    · exact Or.inl (hZS v hv)
    · exact Or.inr (hZhalf v hv)
  have hYd : ∀ v, wdeg Y v = 0 ∨ 1 / 2 ≤ wdeg Y v := fun v => Or.inr (by rw [h.deg_one]; norm_num)
  -- the spectral gap of `Z`
  have hlf : ∀ v, lossFrac Y Z S v = if v ∈ S then 0 else 1 - wdeg Z v := fun v => by
    unfold lossFrac; rw [h.deg_one, div_one]
  have hlf0 : ∀ v, 0 ≤ lossFrac Y Z S v := lossFrac_nonneg h.weight hZle S
  have hlf3 : ∀ v, lossFrac Y Z S v ≤ ε₃ := fun v => by
    rw [hlf]; split_ifs with hv
    · exact h3p
    · exact hloss v hv
  have hB5 : (n : ℝ) ^ (-(B + 5)) = (n : ℝ) ^ (-B) * (n : ℝ) ^ (-(5 : ℝ)) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hsmallpow : ∀ q : ℝ, 1 ≤ q → (n : ℝ) ^ (-q) ≤ i₁ := fun q hq => by
    rw [hi₁, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hgapZ : ∀ l, (n : ℝ) ^ (-B) ≤ l → HasGap Y l → HasGap Z ((1 - ε₁) * l) := by
    intro l hl hgl
    have hl0 : 0 < l := (Real.rpow_pos_of_pos hn0 _).trans_le hl
    have h1 := energy_loss h.weight h.cut_nonneg hZle S (fun e ⟨v, hv, hvS⟩ => by
      by_contra hne; exact (cutW_ne.1 hne).2.2 v hv hvS) hl0 hgl j hlf3
      (H' := (n : ℝ) ^ (-(B + 5))) fun v => (le_abs_self _).trans
        (h.average_le ha hB hc hj hn hn3 h.weight (fun _ => le_rfl) hYd
          (fun w => by rw [abs_of_nonneg (hlf0 w)]; linarith [hlf3 w]) (fun w hw => ?_) v)
    · refine h1.mono (mul_le_mul_of_nonneg_right ?_ hl0.le) hZw.wdeg_nonneg
      have h2 : 4 / l * (n : ℝ) ^ (-(B + 5)) ≤ 4 * i₁ := by
        rw [hB5, div_mul_eq_mul_div, div_le_iff₀ hl0]
        have := mul_le_mul hl (hsmallpow 5 (by norm_num)) (by positivity) hl0.le
        linarith
      have h3 : 8 * (j : ℝ) ^ 2 * ε₃ = 16 * (j : ℝ) ^ 2 * c₀ * η := by rw [hε₃]; ring
      rw [h3, hε₁]; linarith
    · rw [hlf] at hw
      by_cases hv : w ∈ S
      · rw [if_pos hv] at hw; exact absurd rfl hw
      · rw [if_neg hv] at hw
        exact ⟨hv, fun h' => hw (by rw [hZ, h', sub_self])⟩
  have hgapZ1 : HasGap Z ((n : ℝ) ^ (-(B + 1))) := by
    refine (hgapZ _ le_rfl hgap).mono ?_ hZw.wdeg_nonneg
    have e1 : (n : ℝ) ^ (-(B + 1)) = i₁ * (n : ℝ) ^ (-B) := by
      rw [hi₁, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : i₁ ≤ 1 / 5 := by
      rw [hi₁, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn5
    linarith
  -- correction of the degrees
  set σ : α → ℝ := fun v => sgn (pos v) with hσ
  set z : α → ℝ := fun v => if v ∈ S then 0 else 1 - wdeg Z v with hz
  have hσE : ∀ u v, s(u, v) ∈ E → σ u = -σ v := fun u v he => sgn_adj (h.adj u v he)
  have hbal : ∑ v, σ v * z v = 0 := by
    have b1 : ∑ v, σ v * wdeg Y v = 0 := signed_sum_wdeg h.weight hσE
    have b2 : ∑ v, σ v * wdeg Z v = 0 := signed_sum_wdeg hZw hσE
    have b3 : ∀ v, σ v * z v =
        σ v * wdeg Y v - (if v ∈ S then σ v else 0) - σ v * wdeg Z v := fun v => by
      rw [h.deg_one]
      by_cases hv : v ∈ S
      · simp only [hz, if_pos hv, hZS v hv]; ring
      · simp only [hz, if_neg hv]; ring
    simp only [b3, sum_sub_distrib]
    rw [b1, b2, sum_ite_mem, univ_inter]
    have := h.balance
    simp only [hσ]
    rw [this]; ring
  have hmass : ∀ v, 0 < wdeg Z v → ∑ u, wdeg Z u ≤ Real.exp (3 * n) * wdeg Z v := by
    intro v hv
    have hv2 : 1 / 2 ≤ wdeg Z v := (hZd v).resolve_left hv.ne'
    have c1 : (Fintype.card α : ℝ) ≤ 2 * 2 ^ n := by
      have : Fintype.card α ≤ 2 * Fintype.card (V n) := by
        rw [← card_univ, ← card_univ]
        refine (card_le_mul_card_image_of_maps_to (f := pos) (fun p _ => mem_univ _) 2
          fun x _ => h.fiber x)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    have c2 : ∑ u, wdeg Z u ≤ Fintype.card α := by
      calc ∑ u, wdeg Z u ≤ ∑ _u : α, (1 : ℝ) := sum_le_sum fun u _ => hZ1 u
        _ = Fintype.card α := by simp
    have c3 : (4 : ℝ) * 2 ^ n ≤ Real.exp (3 * n) := by
      have d1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have d2 : Real.exp (3 * n) = (Real.exp 1 ^ 3) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have d3 : (8 : ℝ) ≤ Real.exp 1 ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) d1 3
      rw [d2]
      calc (4 : ℝ) * 2 ^ n ≤ 4 ^ n * 2 ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_self_pow₀ (by norm_num) (by omega)
        _ = 8 ^ n := by rw [← mul_pow]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) d3 n
    have := Real.exp_pos (3 * (n : ℝ))
    nlinarith
  obtain ⟨L, hL0, hLdeg, hLb⟩ := diffusion_core (n := n) (B := B + 1) (C₂ := 3) hnN (by linarith)
    (by norm_num) hZw (fun v => sgn_eq (pos v)) hσE (fun v hv => by
      by_cases hvS : v ∈ S
      · simp only [hz, if_pos hvS]
      · linarith [hZhalf v hvS]) hgapZ1 hmass hbal j
  -- size of the correction
  have hfb : ∀ v, |σ v * z v / wdeg Z v| ≤ 2 * ε₃ := fun v => by
    by_cases hvS : v ∈ S
    · simp only [hz, if_pos hvS, mul_zero, zero_div, abs_zero]; positivity
    · have h2 := hZhalf v hvS
      have h3 := hloss v hvS
      have h4 : 0 ≤ 1 - wdeg Z v := by linarith [hZ1 v]
      have h5 : |σ v| = 1 := by
        rcases sgn_eq (pos v) with h5 | h5 <;> simp only [hσ, h5] <;> norm_num
      simp only [hz, if_neg hvS]
      rw [abs_div, abs_mul, h5, one_mul, abs_of_nonneg h4, abs_of_pos (by linarith),
        div_le_iff₀ (by linarith)]
      nlinarith
  have hLe : ∀ e, |L e| ≤ ε₂ * Z e := by
    intro e
    have h1 := hLb (fun i => if i < j then 2 * ε₃ else (n : ℝ) ^ (-(B + 5)))
      (fun i _ => by split_ifs <;> positivity) (fun i hi v => by
        split_ifs with hij
        · exact abs_iterP_le (walkOf_nonneg hZw) (sum_walkOf_le hZw) (by positivity) hfb i v
        · obtain rfl : i = j := by omega
          refine h.average_le ha hB hc hj hn hn3 hZw hZle hZd (fun w => (hfb w).trans (by linarith))
            (fun w hw => ?_) v
          by_cases hwS : w ∈ S
          · simp [hz, hwS] at hw
          · refine ⟨hwS, fun h' => hw ?_⟩
            simp only [hz, if_neg hwS]
            rw [hZ, h', sub_self, mul_zero, zero_div]) e
    have e1 : ∑ i ∈ range j, (if i < j then 2 * ε₃ else (n : ℝ) ^ (-(B + 5))) = j * (2 * ε₃) := by
      rw [sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
    rw [e1, if_neg (lt_irrefl j)] at h1
    have e2 : (n : ℝ) ^ (B + 1 + 1) * (n : ℝ) ^ (-(B + 5)) = (n : ℝ) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have e3 := hsmallpow 3 (by norm_num)
    refine h1.trans ?_
    have hZe := hZw.nonneg e
    calc _ = Z e * (4 * j * ε₃ + 12 * ((n : ℝ) ^ (B + 1 + 1) * (n : ℝ) ^ (-(B + 5)))) := by ring
      _ ≤ Z e * (4 * j * ε₃ + 12 * i₁) := by
          rw [e2]; exact mul_le_mul_of_nonneg_left (by linarith) hZe
      _ = ε₂ * Z e := by rw [hε₂, hε₃]; ring
  -- the corrected weight
  have hlow : ∀ e, (1 - ε₂) * Z e ≤ Z e + L e := fun e => by
    have := (abs_le.1 (hLe e)).1
    linarith
  have hne : ∀ e, Z e + L e ≠ 0 ↔ Z e ≠ 0 := fun e => by
    refine ⟨fun h1 h2 => h1 (by rw [h2, hL0 e h2, add_zero]), fun h1 => ?_⟩
    have h2 : 0 < Z e := lt_of_le_of_ne (hZw.nonneg e) (Ne.symm h1)
    have h3 := hlow e
    have h4 : 0 < (1 - ε₂) * Z e := mul_pos (by linarith) h2
    linarith
  have hdeg' : ∀ v, wdeg (fun e => Z e + L e) v = wdeg Z v + z v := fun v => by
    unfold wdeg; rw [sum_add_distrib, hLdeg v]
  refine ⟨fun e => Z e + L e, fun e => ?_, fun e => (hne e).trans cutW_ne, fun v hv => ?_,
    fun e he => ?_, fun g₀ hg₀ hgY => ?_⟩
  · exact (mul_nonneg (by linarith) (hZw.nonneg e)).trans (hlow e)
  · rw [hdeg']; simp only [hz, if_neg hv]; ring
  · have h1 : Z e = Y e := cutW_eq_of_ne ((hne e).1 he)
    have h2 := hLe e
    change |Z e + L e - Y e| ≤ ε * Y e
    rw [h1] at h2 ⊢
    rw [add_sub_cancel_left]
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (h.weight.nonneg e))
  · -- the gap, with `l = max(g₀, n^{-B})`
    set l := max g₀ ((n : ℝ) ^ (-B)) with hl
    have hlg : HasGap Y l := by
      rcases max_cases g₀ ((n : ℝ) ^ (-B)) with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [hl, h1]; exact hgY
      · rw [hl, h1]; exact hgap
    have hl0 : 0 ≤ l := hg₀.trans (le_max_left _ _)
    intro f
    obtain ⟨b, hb⟩ := hgapZ l (le_max_right _ _) hlg f
    refine ⟨b, ?_⟩
    set T := ∑ v, wdeg (fun e => Z e + L e) v * (f v - b) ^ 2 with hT
    have hT0 : 0 ≤ T := sum_nonneg fun v _ => by
      refine mul_nonneg ?_ (sq_nonneg _)
      exact sum_nonneg fun u _ =>
        (mul_nonneg (by linarith) (hZw.nonneg _)).trans (hlow _)
    have t1 : (1 - ε₃) * T ≤ ∑ v, wdeg Z v * (f v - b) ^ 2 := by
      rw [hT, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hdeg']
      by_cases hvS : v ∈ S
      · simp only [hz, if_pos hvS, hZS v hvS]; simp
      · simp only [hz, if_neg hvS]; linarith [hloss v hvS]
    have t2 : (1 - ε₂) * energy Z f ≤ energy (fun e => Z e + L e) f := by
      unfold energy
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlow e) (sqDiff_nonneg f e)
    have t3 : 1 - ε ≤ (1 - ε₂) * ((1 - ε₁) * (1 - ε₃)) := by
      have q1 : 0 ≤ ε₁ * ε₃ := by positivity
      have q2 : 0 ≤ ε₂ * (ε₁ * (1 - ε₃) + ε₃) := by
        have : 0 ≤ 1 - ε₃ := by linarith
        positivity
      rw [hsum]; nlinarith
    have hlT : 0 ≤ l * T := mul_nonneg hl0 hT0
    calc (1 - ε) * g₀ * T ≤ (1 - ε) * (l * T) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
            (by linarith)
      _ ≤ (1 - ε₂) * ((1 - ε₁) * (1 - ε₃)) * (l * T) := mul_le_mul_of_nonneg_right t3 hlT
      _ = (1 - ε₂) * ((1 - ε₁) * l * ((1 - ε₃) * T)) := by ring
      _ ≤ (1 - ε₂) * ((1 - ε₁) * l * ∑ v, wdeg Z v * (f v - b) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 ?_) (by linarith)
          exact mul_nonneg (by linarith) hl0
      _ ≤ (1 - ε₂) * energy Z f := mul_le_mul_of_nonneg_left hb (by linarith)
      _ ≤ _ := t2

end Combined.Proofs
