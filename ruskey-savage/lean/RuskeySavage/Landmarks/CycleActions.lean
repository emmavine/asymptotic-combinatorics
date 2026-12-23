module

public import RuskeySavage.Landmarks.ChainSums
public import RuskeySavage.Landmarks.ReplacementActions

@[expose] public section

/-!
# The landmark theorem: cycle actions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (R r : ℕ)

abbrev Dc (ι κ : Type) (R r : ℕ) := ι × Fin (R + 1) × (Fin r → κ)

def cycSet (w : Equiv.Perm ι) (x : ι) (l : ℕ) : Finset ι := (range l).image fun m => (w : ι → ι)^[m] x

structure CycValid (w : Equiv.Perm ι) (d : Dc ι κ R r) : Prop where
  rle : r ≤ (d.2.1 : ℕ)
  per : (w : ι → ι)^[d.2.1] d.1 = d.1
  inj : ∀ i < (d.2.1 : ℕ), ∀ j < (d.2.1 : ℕ), (w : ι → ι)^[i] d.1 = (w : ι → ι)^[j] d.1 → i = j
  free : ∀ i < (d.2.1 : ℕ), ¬ F.ex ((w : ι → ι)^[i] d.1)
  mem : ∀ i : Fin r, (w : ι → ι)^[(i : ℕ)] d.1 ∈ F.rows (d.2.2 i)
  avoid : ∀ i : Fin r, ∀ m < (d.2.1 : ℕ), (w : ι → ι)^[m] d.1 ∈ F.rows (d.2.2 i) → m = i
  live : ∀ i, F.K w (d.2.2 i) ≠ 0

variable (r1 : 1 ≤ r) (rk : r ≤ k) (cc : ℝ) (cc0 : 0 ≤ cc)

def cycSupp (w : Equiv.Perm ι) (d : Dc ι κ R r) : Finset ι :=
  cycSet w d.1 d.2.1 ∪ univ.biUnion fun i => F.U (d.2.2 i)

include r1 rk cc0 in
def cycDefects : Defects F (Dc ι κ R r) where
  valid w d := w ∈ F.Om ∧ CycValid F R r w d
  supp := cycSupp F R r
  circ d := List.ofFn d.2.2
  coef _ := cc ^ r
  idx d := d.1
  coef0 _ := pow_nonneg cc0 _
  nodup := by
    rintro w d ⟨hw, h⟩
    rw [List.map_ofFn, List.nodup_ofFn]
    intro i j e
    have hl : ∀ i : Fin r, F.lvl (d.2.2 i) = F.lev d.1 + ((i : ℕ) : ZMod k) := fun i => by
      rw [← F.rows_lev _ _ (h.mem i), lev_iter F hw]
    simp only [Function.comp_apply, hl, add_left_cancel_iff] at e
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 rk), Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 rk)] at this
    exact Fin.ext this
  live := by
    rintro w d ⟨_, h⟩ c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    refine ⟨h.live i, F.rows_U _ (F.K_adm w _ (h.live i)), fun x hx => ?_⟩
    exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)
  idx_mem := by
    rintro w d ⟨_, h⟩
    exact mem_union_left _ (mem_image.2 ⟨0, mem_range.2 (by have := h.rle; omega), rfl⟩)
  loc := by
    rintro w _ w' hw' d ⟨_, h⟩ agree
    have it : ∀ m ≤ (d.2.1 : ℕ), (w' : ι → ι)^[m] d.1 = (w : ι → ι)^[m] d.1 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact (agree _ (mem_union_left _ (mem_image.2 ⟨m, mem_range.2 (by omega), rfl⟩))).symm
    have hK : ∀ i, F.K w' (d.2.2 i) = F.K w (d.2.2 i) := fun i => by
      refine F.K_loc _ hw' _ (by assumption) _ fun x hx => (agree x ?_).symm
      exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)
    have hr : ∀ i : Fin r, (i : ℕ) ≤ d.2.1 := fun i => le_trans i.2.le h.rle
    refine ⟨⟨hw', ⟨h.rle, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
    · rw [it _ le_rfl, h.per]
    · intro i hi j hj e
      rw [it i hi.le, it j hj.le] at e
      exact h.inj i hi j hj e
    · intro i hi; rw [it i hi.le]; exact h.free i hi
    · intro i; rw [it _ (hr i)]; exact h.mem i
    · intro i m hm; rw [it m hm.le]; exact h.avoid i m hm
    · intro i; rw [hK]; exact h.live i
    · unfold cycSupp cycSet
      congr 1
      exact image_congr fun m hm => it m (mem_range.1 hm).le

lemma cycSupp_card {w : Equiv.Perm ι} {d : Dc ι κ R r} :
    (cycSupp F R r w d).card ≤ R + r * F.N := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_range]; exact Nat.le_of_lt_succ d.2.1.2
  · refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun i _ => F.U_card (d.2.2 i)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Availability: the kernel -/

open Classical in
lemma cyc_kernel {w : Equiv.Perm ι} (hw : w ∈ F.Om) {c ε : ℝ} (c0 : 0 < c) (cc_eq : cc = 2 / c)
    (εr : ε * r < 1) {x : ι} {l : ℕ} (hrl : r ≤ l) (hlR : l ≤ R) (hl0 : 0 < l)
    (per : (w : ι → ι)^[l] x = x)
    (inj : ∀ i < l, ∀ j < l, (w : ι → ι)^[i] x = (w : ι → ι)^[j] x → i = j)
    (free : ∀ i, ¬ F.ex ((w : ι → ι)^[i] x))
    (avail : ∀ S : Finset ι, S.card ≤ R → ∃ Ex : Finset ι, (Ex.card : ℝ) ≤ ε * S.card ∧
      (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c * F.P u (w v) ≤
        ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
          ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
      ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2) :
    ∃ (x₀ : ι) (q : Dc ι κ R r → ℝ), (∀ d, 0 ≤ q d) ∧ ∑ d, q d = 1 ∧
      ∀ d, q d ≠ 0 → CycValid F R r w d ∧ d.1 = x₀ ∧ q d ≤ cc ^ r * wt F w (List.ofFn d.2.2) := by
  set f : ι → ι := ⇑w with hf
  set S := cycSet w x l with hS
  have Sc : S.card = l := by
    rw [hS, cycSet, card_image_of_injOn, card_range]
    intro i hi j hj e
    exact inj i (mem_range.1 hi) j (mem_range.1 hj) e
  obtain ⟨Ex, hE, hcirc, hrow⟩ := avail S (by omega)
  -- a rotation whose first `r` rows are not exceptional
  have rot : ∃ j < l, ∀ i < r, f^[j + i] x ∉ Ex := by
    by_contra h
    push Not at h
    have h1 : (range l) ⊆ (range r).biUnion fun i => (range l).filter fun j => f^[j + i] x ∈ Ex := by
      intro j hj
      obtain ⟨i, hi, he⟩ := h j (mem_range.1 hj)
      exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2 ⟨hj, he⟩⟩
    have h2 : ∀ i, ((range l).filter fun j => f^[j + i] x ∈ Ex).card ≤ Ex.card := by
      intro i
      refine card_le_card_of_injOn (fun j => f^[j + i] x) (fun j hj => (mem_filter.1 hj).2) ?_
      intro a ha b hb e
      refine inj a (mem_range.1 (mem_filter.1 ha).1) b (mem_range.1 (mem_filter.1 hb).1) ?_
      simp only [Nat.add_comm _ i, Function.iterate_add_apply] at e
      exact (w.injective.iterate i) e
    have h3 : l ≤ r * Ex.card := by
      have := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun i _ => h2 i))
      rwa [card_range, sum_const, card_range, smul_eq_mul] at this
    have h4 : (l : ℝ) ≤ r * Ex.card := by exact_mod_cast h3
    have h5 : (r : ℝ) * Ex.card ≤ (ε * r) * l := by
      rw [Sc] at hE
      calc (r : ℝ) * Ex.card ≤ r * (ε * l) := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg r)
        _ = (ε * r) * l := by ring
    have h6 : (ε * r) * l < 1 * l := mul_lt_mul_of_pos_right εr (by exact_mod_cast hl0)
    linarith
  obtain ⟨j, hj, hgood⟩ := rot
  set x₀ := f^[j] x with hx₀
  have shift : ∀ m, f^[m] x₀ = f^[m + j] x := fun m => (Function.iterate_add_apply f m j x).symm
  have per0 : f^[l] x₀ = x₀ := by
    rw [shift, Nat.add_comm, Function.iterate_add_apply, per]
  have inj0 : ∀ a < l, ∀ b < l, f^[a] x₀ = f^[b] x₀ → a = b := by
    intro a ha b hb e
    refine inj a ha b hb ?_
    rw [shift, shift, Nat.add_comm a, Nat.add_comm b, Function.iterate_add_apply,
      Function.iterate_add_apply f j b] at e
    exact (w.injective.iterate j) e
  have memS : ∀ m, f^[m] x₀ ∈ S := by
    intro m
    have : f^[m + j] x = f^[(m + j) % l] x :=
      (Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt f l x from per) _).symm
    rw [shift, this]
    exact mem_image.2 ⟨_, mem_range.2 (Nat.mod_lt _ hl0), rfl⟩
  have good0 : ∀ i < r, f^[i] x₀ ∉ Ex := by
    intro i hi
    rw [shift, Nat.add_comm]; exact hgood i hi
  have free0 : ∀ m, ¬ F.ex (f^[m] x₀) := fun m => by rw [shift]; exact free _
  set G : Fin r → Finset κ := fun i => univ.filter fun e => f^[(i : ℕ)] x₀ ∈ F.rows e ∧
    F.K w e ≠ 0 ∧ ∀ m < l, f^[m] x₀ ∈ F.rows e → m = i with hG
  set Z : Fin r → ℝ := fun i => ∑ e ∈ G i, F.K w e with hZ
  have Zlow : ∀ i, c / 2 ≤ Z i := by
    intro i
    set u := f^[(i : ℕ)] x₀ with hu
    have huE : u ∉ Ex := good0 i i.2
    have hux : ¬ F.ex u := free0 _
    have huS : u ∈ S := memS _
    have h1 : (1 : ℝ) / 2 ≤ ∑ v ∈ univ \ (S ∪ Ex), F.P u (w v) := by
      have h2 := sum_sdiff (f := fun v => F.P u (w v)) (subset_univ (S ∪ Ex))
      rw [Equiv.sum_comp w (F.P u), F.row1 u hux] at h2
      have := hrow u hux huE
      linarith
    have h3 : ∑ v ∈ univ \ (S ∪ Ex), c * F.P u (w v) ≤ Z i := by
      have h4 : ∀ v ∈ univ \ (S ∪ Ex), c * F.P u (w v) ≤
          ∑ e ∈ (G i).filter (fun e => F.sg e u = v), F.K w e := by
        intro v hv
        have hv' := (mem_sdiff.1 hv).2
        rw [mem_union, not_or] at hv'
        refine (hcirc u hux huE v hv'.2).trans ?_
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => F.K0 _ _)
        obtain ⟨he, hk⟩ := mem_filter.1 he
        obtain ⟨_, hr, hs, ha⟩ := mem_filter.1 he
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hr, hk, fun m hm hmr => ?_⟩, hs⟩
        rcases ha _ hmr (memS m) with h | h
        · exact inj0 m hm i (lt_of_lt_of_le i.2 hrl) h
        · exact absurd (h ▸ memS m) hv'.1
      refine (sum_le_sum h4).trans ?_
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => F.K0 _ _
    rw [← mul_sum] at h3
    refine le_trans ?_ h3
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1 c0.le
  have Zpos : ∀ i, 0 < Z i := fun i => lt_of_lt_of_le (by positivity) (Zlow i)
  set mk : (Fin r → κ) → Dc ι κ R r := fun e => (x₀, ⟨l, Nat.lt_succ_of_le hlR⟩, e) with hmk
  have mkinj : Function.Injective mk := fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
  set q₀ : (Fin r → κ) → ℝ := fun e => ∏ i, F.K w (e i) / Z i with hq₀
  set q : Dc ι κ R r → ℝ := fun d =>
    if d ∈ (Fintype.piFinset G).image mk then q₀ d.2.2 else 0 with hq
  have q₀0 : ∀ e, 0 ≤ q₀ e := fun e => prod_nonneg fun i _ => div_nonneg (F.K0 _ _) (Zpos i).le
  refine ⟨x₀, q, fun d => ?_, ?_, fun d hd => ?_⟩
  · simp only [hq]; split_ifs
    · exact q₀0 _
    · exact le_rfl
  · simp only [hq]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image mkinj.injOn]
    change ∑ e ∈ Fintype.piFinset G, ∏ i, F.K w (e i) / Z i = 1
    rw [(prod_univ_sum G fun i e => F.K w e / Z i).symm]
    refine prod_eq_one fun i _ => ?_
    rw [← sum_div]
    exact div_self (Zpos i).ne'
  · simp only [hq] at hd ⊢
    split_ifs at hd ⊢ with h
    swap
    · exact absurd rfl hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 h
    have he' := fun i => (mem_filter.1 (Fintype.mem_piFinset.1 he i)).2
    refine ⟨⟨hrl, per0, inj0, fun i _ => free0 i, fun i => (he' i).1, fun i => (he' i).2.2,
      fun i => (he' i).2.1⟩, rfl, ?_⟩
    change ∏ i, F.K w (e i) / Z i ≤ cc ^ r * wt F w (List.ofFn e)
    have : wt F w (List.ofFn e) = ∏ i, F.K w (e i) := by
      unfold wt; rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [this, show cc ^ r = ∏ _i : Fin r, cc by rw [prod_const, card_univ, Fintype.card_fin],
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => div_nonneg (F.K0 _ _) (Zpos i).le) fun i _ => ?_
    rw [div_le_iff₀ (Zpos i), cc_eq]
    have h1 : 1 ≤ 2 / c * Z i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      have := Zlow i; linarith
    calc F.K w (e i) = 1 * F.K w (e i) := (one_mul _).symm
      _ ≤ (2 / c * Z i) * F.K w (e i) := mul_le_mul_of_nonneg_right h1 (F.K0 _ _)
      _ = 2 / c * F.K w (e i) * Z i := by ring

end

end Combined.Landmarks
