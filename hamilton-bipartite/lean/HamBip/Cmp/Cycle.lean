module

public import HamBip.Cmp.Order
public import LatinSeq.Comparison.Cycle

/-!
# Copies with few colours are controlled by the coloured cycles

Transposition of `LatinSeq/Comparison/Cycle.lean` to colours of degree two. A colour and one end of an edge leave two possibilities for
the other end: they are distinguished by the parity of the row.

* `card_usd_le`: the number of the copies with exactly `ν` colours;
* `XwH_le`: if a letter occurs only once, `X_w` is bounded.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Equiv
open LatinSeq (Bip IsPartial Pat inj comps Word)
open LatinSeq.Compare (Fac Em Cyc upe dne letters word incl incl_up incl_dn word_surj word_letters_le card_fiber_le)
open OneFactorizations.Sequential (rot_iter_val)
open scoped Classical

noncomputable section

variable {n t L v w ν : ℕ} (Λ : Lst n t L)

theorem XwH_nonneg (P : Fin L → Pr n) (W : Word) : 0 ≤ XwH W P := by unfold XwH; positivity

theorem sum_cycH_le (P : Fin L → Pr n) (W : Word) : ∑ a, (cycH P W a : ℝ) ≤ XwH W P * (L : ℝ) ^ W.letters := by
  have hc : (Fintype.card (Fin W.letters ↪ Fin L) : ℝ) ≤ (L : ℝ) ^ W.letters := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (XwH_nonneg P W))
  unfold XwH
  rcases eq_or_ne (Fintype.card (Fin W.letters ↪ Fin L) : ℝ) 0 with h | h
  · have : IsEmpty (Fin W.letters ↪ Fin L) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
    simp
  · rw [div_mul_cancel₀ _ h]

/-! ## Copies with a given partition of the edges -/

variable {H : Pat v w} (γ : Cyc H) (π : H → Fin ν)

/-- Copies whose edge `e` has the colour `a (π e)`. -/
def cops (a : Fin ν ↪ Fin L) : Finset (Em v w n) := univ.filter fun f => ∀ e : H, ck Λ f e = (a (π e)).val

theorem card_cops_le (a : Fin ν ↪ Fin L) :
    (cops Λ π a).card ≤ cycH Λ.P (word γ π) ((incl γ π).trans a) * n ^ (comps H - 1) * 2 ^ H.card := by
  have hm0 : 0 < γ.m := by have := γ.hm; omega
  set c0 := H.graph.connectedComponentMk (Sum.inl (γ.x ⟨0, hm0⟩)) with hc0
  set X := univ.filter fun q : (Fin (word γ π).len ↪ Fin n) × (Fin (word γ π).len ↪ Fin n) =>
    ∀ i, edg (Λ.P (((incl γ π).trans a) ((word γ π).up i))) (q.1 i) (q.2 i) ∧
      edg (Λ.P (((incl γ π).trans a) ((word γ π).down i))) (q.1 (finRotate (word γ π).len i)) (q.2 i) with hX
  have hcard : ((X ×ˢ (univ : Finset ({c : H.graph.ConnectedComponent // c ≠ c0} → Fin n))) ×ˢ (univ : Finset (H → Fin 2))).card =
      cycH Λ.P (word γ π) ((incl γ π).trans a) * n ^ (comps H - 1) * 2 ^ H.card := by
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, comps, Nat.card_eq_fintype_card]
    rfl
  rw [← hcard]
  refine card_le_card_of_injOn (fun f => ((((γ.x.trans f.1, γ.y.trans f.2) :
    (Fin (word γ π).len ↪ Fin n) × (Fin (word γ π).len ↪ Fin n)), fun c => ex f c.1.out),
      fun e : H => par (Λ.Φ.col (f.1 e.1.1) (f.2 e.1.2)))) (fun f hf => ?_) ?_
  · have hf := (mem_filter.1 hf).2
    refine mem_product.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ⟨?_, ?_⟩⟩, mem_univ _⟩, mem_univ _⟩
    · refine (Λ.ed _ _ _).2 ((hf (upe γ i)).trans ?_)
      exact (congrArg (fun b => (a b).val) (incl_up γ π i)).symm
    · refine (Λ.ed _ _ _).2 ((hf (dne γ i)).trans ?_)
      exact (congrArg (fun b => (a b).val) (incl_dn γ π i)).symm
  · intro f hf f' hf' h
    have hf := (mem_filter.1 hf).2
    have hf' := (mem_filter.1 hf').2
    obtain ⟨h12, h3⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    have edge : ∀ e ∈ H, (ex f (Sum.inl e.1) = ex f' (Sum.inl e.1) ↔ ex f (Sum.inr e.2) = ex f' (Sum.inr e.2)) := by
      intro e he
      have r := row_eq Λ ((hf ⟨e, he⟩).trans (hf' ⟨e, he⟩).symm) (congrFun h3 ⟨e, he⟩)
      dsimp only at r
      change f.1 e.1 = f'.1 e.1 ↔ f.2 e.2 = f'.2 e.2
      constructor
      · intro hx; rw [hx] at r; exact right_of_row Λ r
      · intro hy; rw [hy] at r; exact left_of_row Λ r
    have step : ∀ x y, H.graph.Adj x y → ex f x = ex f' x → ex f y = ex f' y := by
      intro x y hxy hx
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (edge e he).1 hx
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (edge e he).2 hx
    have closed : ∀ x y, H.graph.Reachable x y → ex f x = ex f' x → ex f y = ex f' y := by
      intro x y hr hx
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact hx
      | tail _ hadj ih => exact step _ _ hadj ih
    refine ex_inj fun u => ?_
    by_cases hu : H.graph.connectedComponentMk u = c0
    · refine closed _ u (SimpleGraph.ConnectedComponent.exact (hu.trans hc0).symm) ?_
      exact DFunLike.congr_fun (congrArg Prod.fst h1) ⟨0, hm0⟩
    · have hr : H.graph.Reachable (H.graph.connectedComponentMk u).out u :=
        SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
      exact closed _ u hr (congrFun h2 ⟨_, hu⟩)

theorem sum_cops_le : ∑ a : Fin ν ↪ Fin L, ((cops Λ π a).card : ℝ) ≤
    (L : ℝ) ^ ν * (n : ℝ) ^ (comps H - 1) * 2 ^ H.card * XwH (word γ π) Λ.P := by
  set W := word γ π with hW
  have hσ : W.letters ≤ ν := word_letters_le γ π
  have h1 : ∑ a : Fin ν ↪ Fin L, (cycH Λ.P W ((incl γ π).trans a) : ℝ) ≤
      (L : ℝ) ^ (ν - W.letters) * ∑ a', (cycH Λ.P W a' : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := fun a : Fin ν ↪ Fin L => (incl γ π).trans a) (fun _ _ => mem_univ _), mul_sum]
    refine sum_le_sum fun a' _ => ?_
    have : ∀ a ∈ univ.filter (fun a : Fin ν ↪ Fin L => (incl γ π).trans a = a'),
        (cycH Λ.P W ((incl γ π).trans a) : ℝ) = cycH Λ.P W a' := by
      intro a ha
      rw [(mem_filter.1 ha).2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_fiber_le (incl γ π) a'
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_cycH_le Λ.P W) (by positivity))
  have h3 : (L : ℝ) ^ (ν - W.letters) * (XwH W Λ.P * (L : ℝ) ^ W.letters) = (L : ℝ) ^ ν * XwH W Λ.P := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hσ, mul_comm]
  rw [h3] at h2
  refine le_trans (sum_le_sum fun a _ => (?_ : ((cops Λ π a).card : ℝ) ≤
    (cycH Λ.P W ((incl γ π).trans a) : ℝ) * ((n : ℝ) ^ (comps H - 1) * 2 ^ H.card))) ?_
  · have := card_cops_le Λ γ π a
    rw [mul_assoc] at this
    exact_mod_cast this
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  ring

/-- **Copies with exactly `ν` colours.** -/
theorem card_usd_le : ((univ.filter fun f : Em v w n => sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν).card : ℝ) ≤
      (L : ℝ) ^ ν * (n : ℝ) ^ (comps H - 1) * 2 ^ H.card * ∑ π : H → Fin ν, XwH (word γ π) Λ.P := by
  have h1 : (univ.filter fun f : Em v w n => sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν) ⊆
      (univ : Finset (H → Fin ν)).biUnion fun π => univ.biUnion fun a => cops Λ π a := by
    intro f hf
    obtain ⟨-, h0, hν⟩ := mem_filter.1 hf
    have lt : ∀ c ∈ usd Λ H f, c < L := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      refine lt_of_le_of_ne (Λ.k_le _ _) fun q => ?_
      exact absurd (mem_filter.2 ⟨he, q⟩) (by rw [card_eq_zero.1 h0]; exact notMem_empty _)
    set q := (usd Λ H f).equivFin.trans (finCongr hν) with hq
    set π : H → Fin ν := fun e => q ⟨ck Λ f e.1, mem_image_of_mem _ e.2⟩ with hπ
    set a : Fin ν ↪ Fin L := ⟨fun i => ⟨(q.symm i).1, lt _ (q.symm i).2⟩, fun i i' h =>
      q.symm.injective (Subtype.ext (congrArg Fin.val h))⟩ with ha
    refine mem_biUnion.2 ⟨π, mem_univ _, mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨mem_univ _, fun e => ?_⟩⟩⟩
    change _ = (q.symm (q ⟨ck Λ f e.1, mem_image_of_mem _ e.2⟩)).1
    rw [Equiv.symm_apply_apply]
  rw [mul_sum]
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun π _ => ?_
  refine le_trans ?_ (sum_cops_le Λ γ π)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 card_biUnion_le

/-! ## A letter which occurs only once -/

theorem reach_rot {l : ℕ} (s i : Fin l) : ∃ k < l, (finRotate l)^[k] s = i := by
  have hl : 0 < l := by have := s.isLt; omega
  refine ⟨(i.val + l - s.val) % l, Nat.mod_lt _ hl, Fin.ext ?_⟩
  have := s.isLt
  rw [rot_iter_val, Nat.add_mod_mod, show s.val + (i.val + l - s.val) = i.val + l by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem back_rot {l : ℕ} (s : Fin l) (k : ℕ) (h0 : 0 < k) (hk : k < l) : (finRotate l)^[k] s ≠ s := by
  intro h
  have h1 := congrArg Fin.val h
  rw [rot_iter_val] at h1
  have h4 : (s.val + k) % l = (s.val + 0) % l := by rw [h1, Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
  have h5 := Nat.ModEq.add_left_cancel' s.val h4
  unfold Nat.ModEq at h5
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hk] at h5
  omega

/-- The rows of the edges `x_i y_i` except one, and those of the edges `x_{i+1} y_i`, determine the cycle from one vertex. -/
theorem det_up {T : Fin n → Perm (Fin n)} {l : ℕ} {U D U' D' : Fin l → Fin n} (t0 : Fin l) (hU : ∀ i, i ≠ t0 → U i = U' i) (hD : ∀ i, D i = D' i)
    {q q' : (Fin l ↪ Fin n) × (Fin l ↪ Fin n)}
    (h : ∀ i, T (U i) (q.1 i) = q.2 i ∧ T (D i) (q.1 (finRotate l i)) = q.2 i)
    (h' : ∀ i, T (U' i) (q'.1 i) = q'.2 i ∧ T (D' i) (q'.1 (finRotate l i)) = q'.2 i) (hg : q.2 t0 = q'.2 t0) : q = q' := by
  have step : ∀ i, q.2 i = q'.2 i → q.1 (finRotate l i) = q'.1 (finRotate l i) := by
    intro i e
    have e1 := (h i).2
    have e2 := (h' i).2
    rw [← hD i, ← e, ← e1] at e2
    exact ((T _).injective e2).symm
  have key : ∀ k < l, q.2 ((finRotate l)^[k] t0) = q'.2 ((finRotate l)^[k] t0) := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      have e := step _ (ih (by omega))
      rw [← Function.iterate_succ_apply' (finRotate l) k t0] at e
      rw [← (h _).1, ← (h' _).1, e, hU _ (back_rot t0 _ (Nat.succ_pos k) hk)]
  have h2 : q.2 = q'.2 := by
    ext i
    obtain ⟨k, hk, rfl⟩ := reach_rot t0 i
    rw [key k hk]
  refine Prod.ext ?_ h2
  ext i
  obtain ⟨s, rfl⟩ := (finRotate l).surjective i
  rw [step s (by rw [h2])]

theorem det_down {T : Fin n → Perm (Fin n)} {l : ℕ} {U D U' D' : Fin l → Fin n} (t0 : Fin l) (hU : ∀ i, U i = U' i) (hD : ∀ i, i ≠ t0 → D i = D' i)
    {q q' : (Fin l ↪ Fin n) × (Fin l ↪ Fin n)}
    (h : ∀ i, T (U i) (q.1 i) = q.2 i ∧ T (D i) (q.1 (finRotate l i)) = q.2 i)
    (h' : ∀ i, T (U' i) (q'.1 i) = q'.2 i ∧ T (D' i) (q'.1 (finRotate l i)) = q'.2 i)
    (hg : q.1 (finRotate l t0) = q'.1 (finRotate l t0)) : q = q' := by
  have step : ∀ i, q.1 i = q'.1 i → q.2 i = q'.2 i := by
    intro i e
    rw [← (h i).1, ← (h' i).1, e, hU i]
  have key : ∀ k < l, q.1 ((finRotate l)^[k] (finRotate l t0)) = q'.1 ((finRotate l)^[k] (finRotate l t0)) := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      have e := step _ (ih (by omega))
      have hne : (finRotate l)^[k] (finRotate l t0) ≠ t0 := by
        rw [← Function.iterate_succ_apply]
        exact back_rot t0 _ (Nat.succ_pos k) hk
      have e1 := (h ((finRotate l)^[k] (finRotate l t0))).2
      have e2 := (h' ((finRotate l)^[k] (finRotate l t0))).2
      rw [← hD _ hne, ← e, ← e1] at e2
      rw [Function.iterate_succ_apply']
      exact ((T _).injective e2).symm
  have h2 : q.1 = q'.1 := by
    ext i
    obtain ⟨k, hk, rfl⟩ := reach_rot (finRotate l t0) i
    rw [key k hk]
  refine Prod.ext h2 ?_
  ext i
  rw [step i (by rw [h2])]

/-- **If a letter occurs only once, `X_w` is bounded.** -/
theorem XwH_le (W : Word) (c : Fin W.letters)
    (hc : (univ.filter fun i => W.up i = c).card + (univ.filter fun i => W.down i = c).card = 1) (hL : 2 * W.letters ≤ L) :
    XwH W Λ.P ≤ 4 * 4 ^ W.len := by
  set A := univ.filter fun q : (Fin W.letters ↪ Fin L) × ((Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n)) =>
    ∀ i, edg (Λ.P (q.1 (W.up i))) (q.2.1 i) (q.2.2 i) ∧ edg (Λ.P (q.1 (W.down i))) (q.2.1 (finRotate W.len i)) (q.2.2 i) with hA
  have hsum : ∑ a, cycH Λ.P W a = A.card := by
    rw [hA, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    unfold cycH
    rw [card_filter]
  -- the rows
  let U : (Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n) → Fin W.len → Fin n := fun q i => Λ.Φ.col (q.1 i) (q.2 i)
  let D : (Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n) → Fin W.len → Fin n := fun q i => Λ.Φ.col (q.1 (finRotate W.len i)) (q.2 i)
  have rows : ∀ q i, Λ.Φ.T (U q i) (q.1 i) = q.2 i ∧ Λ.Φ.T (D q i) (q.1 (finRotate W.len i)) = q.2 i := fun q i =>
    ⟨Λ.Φ.apply_col _ _, Λ.Φ.apply_col _ _⟩
  -- a cycle is determined by the other letters, the parities and one vertex
  obtain ⟨g, hg⟩ : ∃ g : (Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n) → Fin n, ∀ x ∈ A, ∀ x' ∈ A, (∀ c', c' ≠ c → x.1 c' = x'.1 c') →
      (∀ i, par (U x.2 i) = par (U x'.2 i)) → (∀ i, par (D x.2 i) = par (D x'.2 i)) → g x.2 = g x'.2 → x = x' := by
    have up : ∀ x ∈ A, ∀ x' ∈ A, ∀ i, x.1 (W.up i) = x'.1 (W.up i) → par (U x.2 i) = par (U x'.2 i) → U x.2 i = U x'.2 i := by
      intro x hx x' hx' i e p
      refine row_eq Λ ?_ p
      have a := (Λ.ed _ _ _).1 ((mem_filter.1 hx).2 i).1
      have b := (Λ.ed _ _ _).1 ((mem_filter.1 hx').2 i).1
      exact a.trans (by rw [e]; exact b.symm)
    have down : ∀ x ∈ A, ∀ x' ∈ A, ∀ i, x.1 (W.down i) = x'.1 (W.down i) → par (D x.2 i) = par (D x'.2 i) → D x.2 i = D x'.2 i := by
      intro x hx x' hx' i e p
      refine row_eq Λ ?_ p
      have a := (Λ.ed _ _ _).1 ((mem_filter.1 hx).2 i).2
      have b := (Λ.ed _ _ _).1 ((mem_filter.1 hx').2 i).2
      exact a.trans (by rw [e]; exact b.symm)
    have fin : ∀ (x x' : (Fin W.letters ↪ Fin L) × ((Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n))), (∀ c', c' ≠ c → x.1 c' = x'.1 c') →
        x.1 c = x'.1 c → x.2 = x'.2 → x = x' := by
      intro x x' h h' h2
      refine Prod.ext ?_ h2
      ext c'
      by_cases e : c' = c
      · rw [e, h']
      · rw [h c' e]
    rcases (by omega : (univ.filter fun i => W.up i = c).card = 1 ∧ (univ.filter fun i => W.down i = c).card = 0 ∨
      (univ.filter fun i => W.up i = c).card = 0 ∧ (univ.filter fun i => W.down i = c).card = 1) with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · obtain ⟨t0, ht0⟩ := card_eq_one.1 h1
      have ut : W.up t0 = c := (mem_filter.1 (ht0 ▸ mem_singleton_self t0 : t0 ∈ _)).2
      have uo : ∀ i, i ≠ t0 → W.up i ≠ c := by
        intro i hi h
        have : i ∈ univ.filter fun i => W.up i = c := mem_filter.2 ⟨mem_univ _, h⟩
        rw [ht0] at this
        exact hi (mem_singleton.1 this)
      have dn : ∀ i, W.down i ≠ c := fun i h =>
        absurd (mem_filter.2 ⟨mem_univ i, h⟩ : i ∈ univ.filter fun i => W.down i = c) (by rw [card_eq_zero.1 h0]; exact notMem_empty _)
      refine ⟨fun q => q.2 t0, fun x hx x' hx' ha pU pD e => ?_⟩
      have q := det_up t0 (fun i hi => up x hx x' hx' i (ha _ (uo i hi)) (pU i)) (fun i => down x hx x' hx' i (ha _ (dn i)) (pD i)) (rows x.2) (rows x'.2) e
      refine fin x x' ha ?_ q
      have a := (Λ.ed _ _ _).1 ((mem_filter.1 hx).2 t0).1
      have b := (Λ.ed _ _ _).1 ((mem_filter.1 hx').2 t0).1
      rw [q, b, ut] at a
      exact Fin.ext a.symm
    · obtain ⟨t0, ht0⟩ := card_eq_one.1 h1
      have dt : W.down t0 = c := (mem_filter.1 (ht0 ▸ mem_singleton_self t0 : t0 ∈ _)).2
      have don : ∀ i, i ≠ t0 → W.down i ≠ c := by
        intro i hi h
        have : i ∈ univ.filter fun i => W.down i = c := mem_filter.2 ⟨mem_univ _, h⟩
        rw [ht0] at this
        exact hi (mem_singleton.1 this)
      have un : ∀ i, W.up i ≠ c := fun i h =>
        absurd (mem_filter.2 ⟨mem_univ i, h⟩ : i ∈ univ.filter fun i => W.up i = c) (by rw [card_eq_zero.1 h0]; exact notMem_empty _)
      refine ⟨fun q => q.1 (finRotate W.len t0), fun x hx x' hx' ha pU pD e => ?_⟩
      have q := det_down t0 (fun i => up x hx x' hx' i (ha _ (un i)) (pU i)) (fun i hi => down x hx x' hx' i (ha _ (don i hi)) (pD i)) (rows x.2) (rows x'.2) e
      refine fin x x' ha ?_ q
      have a := (Λ.ed _ _ _).1 ((mem_filter.1 hx).2 t0).2
      have b := (Λ.ed _ _ _).1 ((mem_filter.1 hx').2 t0).2
      rw [q, b, dt] at a
      exact Fin.ext a.symm
  set ρ : (Fin W.letters ↪ Fin L) → ({c' : Fin W.letters // c' ≠ c} ↪ Fin L) := fun a => (Function.Embedding.subtype _).trans a with hρ
  have hinj : A.card ≤ Fintype.card ((({c' : Fin W.letters // c' ≠ c} ↪ Fin L) × Fin n) × ((Fin W.len → Fin 2) × (Fin W.len → Fin 2))) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x => ((ρ x.1, g x.2), (fun i => par (U x.2 i), fun i => par (D x.2 i)))) (fun _ _ => mem_univ _) ?_
    intro x hx x' hx' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h1, h3⟩ := Prod.mk.inj h1
    obtain ⟨h4, h5⟩ := Prod.mk.inj h2
    exact hg x hx x' hx' (fun c' h' => DFunLike.congr_fun h1 ⟨c', h'⟩) (congrFun h4) (congrFun h5) h3
  have hl : 0 < W.letters := Fin.pos c
  have hcard1 : Fintype.card ({c' : Fin W.letters // c' ≠ c} ↪ Fin L) = L.descFactorial (W.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hcard2 : Fintype.card (Fin W.letters ↪ Fin L) = (L - (W.letters - 1)) * L.descFactorial (W.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, ← Nat.descFactorial_succ, Nat.sub_add_cancel hl]
  have hpos : (0 : ℝ) < Fintype.card (Fin W.letters ↪ Fin L) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  unfold XwH
  rw [div_le_iff₀ hpos, ← Nat.cast_sum, hsum]
  have h6 : n ≤ 4 * (L - (W.letters - 1)) := by have := Λ.h; have := Λ.ht; omega
  have h7 : A.card ≤ 4 * 4 ^ W.len * Fintype.card (Fin W.letters ↪ Fin L) := by
    refine hinj.trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, hcard1, hcard2, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have e4 : 2 ^ W.len * 2 ^ W.len = 4 ^ W.len := by rw [← mul_pow]; norm_num
    rw [e4]
    calc L.descFactorial (W.letters - 1) * n * 4 ^ W.len
        ≤ L.descFactorial (W.letters - 1) * (4 * (L - (W.letters - 1))) * 4 ^ W.len := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
      _ = _ := by ring
  exact_mod_cast h7

end

end HamBip.Cmp
