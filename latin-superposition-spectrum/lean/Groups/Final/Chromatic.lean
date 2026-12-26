module

public import Groups.General

/-!
# The chromatic number (`StepChromatic`)
-/

@[expose] public section

namespace Groups.ChromaticProof

open Finset
open scoped Classical

/-- A large estimate forbids the value `0`. -/
theorem ne_zero_of_estimate (c C : ℝ) (c0 : 0 < c) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ,
    |Real.log N - (n : ℝ) ^ 2 * (Real.log n - 3)| ≤ C * (n : ℝ) ^ (2 - c) → N ≠ 0 := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have a : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ min c 1) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (lt_min c0 one_pos)).comp cast
  have l : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp cast
  obtain ⟨n0, h⟩ := Filter.eventually_atTop.1 ((a.eventually_gt_atTop |C|).and
    ((l.eventually_ge_atTop 4).and (Filter.eventually_ge_atTop 1)))
  refine ⟨n0, fun n hn N est zero => ?_⟩
  obtain ⟨big, lg, n1⟩ := h n hn
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0' : (0 : ℝ) < n := by linarith
  rw [zero, Nat.cast_zero, Real.log_zero, zero_sub, abs_neg] at est
  have p : (0 : ℝ) < (n : ℝ) ^ (2 - c) := Real.rpow_pos_of_pos n0' _
  have s : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 - c) * (n : ℝ) ^ c := by
    rw [← Real.rpow_add n0', sub_add_cancel, ← Real.rpow_natCast]; norm_num
  have q : (n : ℝ) ^ min c 1 ≤ (n : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le nR (min_le_left _ _)
  have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (Real.log n - 3) := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have h2 : C * (n : ℝ) ^ (2 - c) < (n : ℝ) ^ 2 := by
    rw [s, mul_comm]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self C) (lt_of_lt_of_le big q)) p
  have := le_abs_self ((n : ℝ) ^ 2 * (Real.log n - 3))
  linarith

section

variable {G : Type} [Group G] [Fintype G]

/-- A row is a clique. -/
theorem lower_n (m : ℕ) (h : (latinGraph fun x y : G => x * y).Colorable m) : Fintype.card G ≤ m := by
  obtain ⟨col⟩ := h
  have inj : Function.Injective fun y : G => col (1, y) := by
    intro a b e
    by_contra ne
    exact col.valid (show (latinGraph fun x y : G => x * y).Adj (1, a) (1, b) from
      ⟨fun q => ne (Prod.mk.inj q).2, 0, rfl⟩) e
  have := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fin] at this

/-- Without a transversal, `n + 1` colours are not enough. -/
theorem lower_two (ne : ∏ g : G, Abelianization.of g ≠ 1) (obs : TheoremObstruction)
    (h : (latinGraph fun x y : G => x * y).Colorable (Fintype.card G + 1)) : False := by
  obtain ⟨col⟩ := h
  set n := Fintype.card G with hn
  have npos : 0 < n := Fintype.card_pos
  have small : ∀ j : Fin (n + 1), (univ.filter fun c : G × G => col c = j).card + 1 ≤ n := by
    intro j
    set Q := univ.filter fun c : G × G => col c = j with hQ
    have inj : ∀ k : Fin 3, Set.InjOn (fun c : G × G => nm (fun x y : G => x * y) c k) Q := by
      intro k c hc d hd e
      by_contra ne'
      have a := (mem_filter.1 (mem_coe.1 hc)).2
      have b := (mem_filter.1 (mem_coe.1 hd)).2
      exact col.valid (show (latinGraph fun x y : G => x * y).Adj c d from ⟨ne', k, e⟩) (a.trans b.symm)
    have le : Q.card ≤ n := card_le_card_of_injOn _ (fun _ _ => mem_univ _) (inj 0)
    by_contra full
    have full : Q.card = n := by omega
    have all : ∀ k : Fin 3, ∀ x : G, ∃! c, c ∈ (Q : Set (G × G)) ∧ nm (fun x y : G => x * y) c k = x := by
      intro k x
      have img : Q.image (fun c => nm (fun x y : G => x * y) c k) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn (inj k), full, card_univ])
      obtain ⟨c, hc, e⟩ := mem_image.1 (img.symm ▸ mem_univ x)
      exact ⟨c, ⟨hc, e⟩, fun d hd => inj k hd.1 hc (hd.2.trans e.symm)⟩
    exact obs G ne Q ⟨fun x => all 0 x, fun y => all 1 y, fun s => all 2 s⟩
  have total : ∑ j : Fin (n + 1), (univ.filter fun c : G × G => col c = j).card = n * n := by
    rw [← card_eq_sum_card_fiberwise fun c _ => mem_univ _, card_univ, Fintype.card_prod]
  have s := sum_le_sum fun j (_ : j ∈ univ) => small j
  rw [sum_add_distrib, total, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at s
  have e : (n + 1) * n = n * n + n := by ring
  omega

/-- A partial transversal with a prescribed small set of symbols. -/
theorem pick (S : Finset G) (small : 2 * S.card ≤ Fintype.card G + 1) :
    ∃ f : G → G × G, (∀ s ∈ S, (f s).1 * (f s).2 = s) ∧ Set.InjOn (fun s => (f s).1) S ∧
      Set.InjOn (fun s => (f s).2) S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => (1, 1), by simp, by simp, by simp⟩
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha] at small
    obtain ⟨f, val, r, c⟩ := ih (by omega)
    set bad := S.image (fun s => (f s).1) ∪ S.image (fun s => a * (f s).2⁻¹) with hbad
    have few : bad.card < Fintype.card G := by
      have := (card_union_le (S.image (fun s => (f s).1)) (S.image (fun s => a * (f s).2⁻¹))).trans
        (add_le_add card_image_le card_image_le)
      rw [← hbad] at this
      omega
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := bad) (t := univ) (by rwa [card_univ])
    rw [hbad, mem_union, not_or] at hx
    set g := Function.update f a (x, x⁻¹ * a) with hg
    have old : ∀ s ∈ S, g s = f s := fun s hs => Function.update_of_ne (show s ≠ a from fun e => ha (e ▸ hs)) _ _
    have new : g a = (x, x⁻¹ * a) := Function.update_self _ _ _
    have row : ∀ s ∈ S, (f s).1 ≠ x := fun s hs e => hx.1 (mem_image.2 ⟨s, hs, e⟩)
    have col : ∀ s ∈ S, (f s).2 ≠ x⁻¹ * a := by
      intro s hs e
      refine hx.2 (mem_image.2 ⟨s, hs, ?_⟩)
      rw [e, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    refine ⟨g, fun s hs => ?_, fun s hs t ht e => ?_, fun s hs t ht e => ?_⟩
    · rcases mem_insert.1 hs with q | q
      · rw [q, new]; exact mul_inv_cancel_left _ _
      · rw [old s q]; exact val s q
    · rcases mem_insert.1 (mem_coe.1 hs) with q | q <;> rcases mem_insert.1 (mem_coe.1 ht) with q' | q'
      · rw [q, q']
      · simp only [q, new, old t q'] at e
        exact absurd e.symm (row t q')
      · simp only [q', new, old s q] at e
        exact absurd e (row s q)
      · simp only [old s q, old t q'] at e
        exact r q q' e
    · rcases mem_insert.1 (mem_coe.1 hs) with q | q <;> rcases mem_insert.1 (mem_coe.1 ht) with q' | q'
      · rw [q, q']
      · simp only [q, new, old t q'] at e
        exact absurd e.symm (col t q')
      · simp only [q', new, old s q] at e
        exact absurd e (col s q)
      · simp only [old s q, old t q'] at e
        exact c q q' e

theorem sigma_sq : (∏ g : G, Abelianization.of g) * ∏ g : G, Abelianization.of g = 1 := by
  have inv : ∏ g : G, Abelianization.of g⁻¹ = ∏ g : G, Abelianization.of g :=
    Equiv.prod_comp (Equiv.inv G) fun g => Abelianization.of g
  conv_lhs => arg 2; rw [← inv]
  rw [← prod_mul_distrib]
  exact prod_eq_one fun g _ => by rw [map_inv, mul_inv_cancel]

/-- The classes of a completion, and two more classes for the other cells. -/
noncomputable def glue {n : ℕ} {E : Finset (G × G)} (F : E → Fin n) (last : G × G → Fin 2) (c : G × G) : Fin n ⊕ Fin 2 :=
  if h : c ∈ E then .inl (F ⟨c, h⟩) else .inr (last c)

/-- **The construction.** Two partial transversals (given by `last`) whose complement `E` has balanced gaps: every completion gives a
partition into `n + 2` partial transversals. -/
theorem split : ∃ (E : Finset (G × G)) (U : Fin (Fintype.card G) → Finset (Name G)), Gaps 2 (fun x y : G => x * y) E U ∧
    (∀ i, ProdBalanced (U i)) ∧ ∃ last : G × G → Fin 2, ∀ F : E → Fin (Fintype.card G),
      IsCompletion (fun x y : G => x * y) E U F → ∀ c d, (latinGraph fun x y : G => x * y).Adj c d → glue F last c ≠ glue F last d := by
  set n := Fintype.card G with hndef
  set σ := ∏ g : G, Abelianization.of g with hσ
  obtain ⟨t, ht⟩ : ∃ t : G, Abelianization.of t = σ := QuotientGroup.mk_surjective _
  -- two partial transversals which use every symbol once
  obtain ⟨S, -, cS⟩ := exists_subset_card_eq (s := (univ : Finset G)) (n := n / 2)
    (by rw [card_univ]; omega)
  have s1 : 2 * S.card ≤ n + 1 := by omega
  have s2 : 2 * Sᶜ.card ≤ n + 1 := by rw [card_compl, cS, ← hndef]; omega
  obtain ⟨f1, v1, r1, c1'⟩ := pick S s1
  obtain ⟨f2, v2, r2, c2'⟩ := pick Sᶜ s2
  set q : G → G × G := fun s => if s ∈ S then f1 s else f2 s with hq
  have qv : ∀ s, (q s).1 * (q s).2 = s := by
    intro s
    simp only [hq]
    split_ifs with h
    · exact v1 s h
    · exact v2 s (mem_compl.2 h)
  have qinj : Function.Injective q := fun x y e => by rw [← qv x, ← qv y, e]
  set Q := univ.image q with hQ
  set E := Qᶜ with hE
  set ei : Fin n ≃ G := (Fintype.equivFin G).symm with hei
  set U : Fin n → Finset (Name G) := fun i => {(0, (q (ei i)).1), (1, (q (ei i)).2), (2, ei i * t)} with hU
  have mem : ∀ i (k : Fin 3) (x : G), (k, x) ∈ U i ↔
      x = ![(q (ei i)).1, (q (ei i)).2, ei i * t] k := by
    intro i k x
    simp only [hU, mem_insert, mem_singleton, Prod.mk.injEq]
    fin_cases k <;> simp
  have one : ∀ i (k : Fin 3), (U i).filter (fun v => v.1 = k) = {(k, ![(q (ei i)).1, (q (ei i)).2, ei i * t] k)} := by
    intro i k
    ext ⟨k', x⟩
    rw [mem_filter, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, e⟩
      have e : k' = k := e
      subst e
      exact ⟨rfl, (mem _ _ _).1 h⟩
    · rintro ⟨e, h⟩
      subst e
      exact ⟨(mem _ _ _).2 h, rfl⟩
  set val : Fin n → Fin 3 → G := fun i k => ![(q (ei i)).1, (q (ei i)).2, ei i * t] k with hval
  -- the number of cells of `Q` containing a name
  have count : ∀ v : Name G, (univ.filter fun c : G × G => c ∉ E ∧ nm (fun x y : G => x * y) c v.1 = v.2).card =
      (univ.filter fun i : Fin n => v ∈ U i).card := by
    intro v
    have e1 : (univ.filter fun c : G × G => c ∉ E ∧ nm (fun x y : G => x * y) c v.1 = v.2) =
        (univ.filter fun s : G => nm (fun x y : G => x * y) (q s) v.1 = v.2).image q := by
      ext c
      rw [mem_filter, mem_image, hE, mem_compl, not_not, hQ, mem_image]
      constructor
      · rintro ⟨-, ⟨s, -, rfl⟩, h⟩
        exact ⟨s, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨mem_univ _, ⟨s, mem_univ _, rfl⟩, (mem_filter.1 hs).2⟩
    rw [e1, card_image_of_injective _ qinj]
    obtain ⟨k, x⟩ := v
    by_cases k2 : k = 2
    · subst k2
      have a : (univ.filter fun s : G => nm (fun x y : G => x * y) (q s) 2 = x) = {x} := by
        ext s
        rw [mem_filter, mem_singleton]
        change _ ∧ (q s).1 * (q s).2 = x ↔ _
        rw [qv]; simp
      have b : (univ.filter fun i : Fin n => ((2 : Fin 3), x) ∈ U i) = {ei.symm (x * t⁻¹)} := by
        ext i
        rw [mem_filter, mem_singleton, mem, Equiv.eq_symm_apply]
        change _ ∧ x = ei i * t ↔ _
        constructor
        · rintro ⟨-, h⟩; rw [h, mul_inv_cancel_right]
        · intro h; exact ⟨mem_univ _, by rw [h, inv_mul_cancel_right]⟩
      rw [a, b, card_singleton, card_singleton]
    · symm
      refine card_bij (fun i _ => ei i) (fun i hi => ?_) (fun a _ b _ h => ei.injective h) fun s hs => ?_
      · have h := (mem _ _ _).1 (mem_filter.1 hi).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        fin_cases k
        · exact h.symm
        · exact h.symm
        · exact absurd rfl k2
      · refine ⟨ei.symm s, mem_filter.2 ⟨mem_univ _, (mem _ _ _).2 ?_⟩, ei.apply_symm_apply s⟩
        have h := (mem_filter.1 hs).2
        rw [ei.apply_symm_apply]
        fin_cases k
        · exact h.symm
        · exact h.symm
        · exact absurd rfl k2
  have le2 : ∀ v : Name G, (univ.filter fun i : Fin n => v ∈ U i).card ≤ 2 := by
    intro v
    rw [← count]
    have part : ∀ (T : Finset G) (f : G → G × G), (∀ s ∈ T, (f s).1 * (f s).2 = s) →
        Set.InjOn (fun s => (f s).1) T → Set.InjOn (fun s => (f s).2) T →
        (T.filter fun s => nm (fun x y : G => x * y) (f s) v.1 = v.2).card ≤ 1 := by
      intro T f val r c
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨xT, ex⟩ := mem_filter.1 hx
      obtain ⟨yT, ey⟩ := mem_filter.1 hy
      have e := ex.trans ey.symm
      obtain ⟨k, z⟩ := v
      fin_cases k
      · exact r xT yT e
      · exact c xT yT e
      · change (f x).1 * (f x).2 = (f y).1 * (f y).2 at e
        rwa [val x xT, val y yT] at e
    have sub : (univ.filter fun c : G × G => c ∉ E ∧ nm (fun x y : G => x * y) c v.1 = v.2) ⊆
        (S.filter fun s => nm (fun x y : G => x * y) (f1 s) v.1 = v.2).image f1 ∪
        (Sᶜ.filter fun s => nm (fun x y : G => x * y) (f2 s) v.1 = v.2).image f2 := by
      intro c hc
      obtain ⟨-, out, h⟩ := mem_filter.1 hc
      rw [hE, mem_compl, not_not, hQ, mem_image] at out
      obtain ⟨s, -, rfl⟩ := out
      rw [mem_union]
      by_cases sS : s ∈ S
      · have e : q s = f1 s := if_pos sS
        rw [e] at h ⊢
        exact Or.inl (mem_image.2 ⟨s, mem_filter.2 ⟨sS, h⟩, rfl⟩)
      · have e : q s = f2 s := if_neg sS
        rw [e] at h ⊢
        exact Or.inr (mem_image.2 ⟨s, mem_filter.2 ⟨mem_compl.2 sS, h⟩, rfl⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (card_image_le.trans (part S f1 v1 r1 c1')) (card_image_le.trans (part Sᶜ f2 v2 r2 c2'))
  have gaps : Gaps 2 (fun x y : G => x * y) E U := by
    refine ⟨by rw [Fintype.card_fin], fun v => ?_, fun v => ?_, fun i k => ?_, fun i => ?_⟩
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
      exact count v
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact le2 v
    · have a : ((U i).filter fun v => v.1 = k).card = 1 := by
        have := congrArg card (one i k)
        rw [card_singleton] at this
        convert this
      have b : ((U i).filter fun v => v.1 = 0).card = 1 := by
        have := congrArg card (one i 0)
        rw [card_singleton] at this
        convert this
      exact a.trans b.symm
    · have b : ((U i).filter fun v => v.1 = 0).card = 1 := by
        have := congrArg card (one i 0)
        rw [card_singleton] at this
        convert this
      exact b.le.trans (by norm_num)
  have bal : ∀ i, ProdBalanced (U i) := by
    intro i
    unfold ProdBalanced
    have p : ∀ k : Fin 3, ∏ v ∈ (U i).filter (fun v => v.1 = k), Abelianization.of v.2 =
        Abelianization.of (val i k) := by
      intro k
      have e : ((U i).filter fun v => v.1 = k) = {(k, val i k)} := by
        convert one i k
      rw [e, prod_singleton]
    rw [p, p, p, ← hσ]
    change Abelianization.of (q (ei i)).1 * Abelianization.of (q (ei i)).2 = Abelianization.of (ei i * t) * σ
    rw [← map_mul, qv, map_mul, ht, mul_assoc, sigma_sq, mul_one]
  have outQ : ∀ c ∉ E, q (c.1 * c.2) = c := by
    intro c h
    rw [hE, mem_compl, not_not, hQ, mem_image] at h
    obtain ⟨s, -, rfl⟩ := h
    rw [qv]
  refine ⟨E, U, gaps, bal, fun c => if c.1 * c.2 ∈ S then 0 else 1, fun F hF c d adj eq => ?_⟩
  obtain ⟨ne', k, ek⟩ := adj
  simp only [glue] at eq
  by_cases hc : c ∈ E <;> by_cases hd : d ∈ E
  · rw [dif_pos hc, dif_pos hd] at eq
    have eq := Sum.inl.inj eq
    set i := F ⟨c, hc⟩ with hi
    set v : Name G := (k, nm (fun x y : G => x * y) c k) with hv
    by_cases m : v ∈ U i
    · exact (hF i v).2 m ⟨c, hc⟩ rfl rfl
    · have u := ((hF i v).1 m).unique (y₁ := ⟨c, hc⟩) (y₂ := ⟨d, hd⟩) ⟨rfl, rfl⟩ ⟨eq.symm, ek.symm⟩
      exact ne' (congrArg Subtype.val u)
  · rw [dif_pos hc, dif_neg hd] at eq
    exact absurd eq (by simp)
  · rw [dif_neg hc, dif_pos hd] at eq
    exact absurd eq (by simp)
  · rw [dif_neg hc, dif_neg hd] at eq
    have eq := Sum.inr.inj eq
    have qc := outQ c hc
    have qd := outQ d hd
    set x := c.1 * c.2 with hx
    set y := d.1 * d.2 with hy
    have same : (x ∈ S ↔ y ∈ S) := by
      by_cases a1 : x ∈ S <;> by_cases a2 : y ∈ S <;> simp [a1, a2] at eq ⊢
    have xy : x = y := by
      have part : ∀ (T : Finset G) (f : G → G × G), (∀ s ∈ T, (f s).1 * (f s).2 = s) →
          Set.InjOn (fun s => (f s).1) T → Set.InjOn (fun s => (f s).2) T → x ∈ T → y ∈ T →
          f x = c → f y = d → x = y := by
        intro T f val' r cl xT yT fc fd
        rw [← fc, ← fd] at ek
        fin_cases k
        · exact r xT yT ek
        · exact cl xT yT ek
        · change (f x).1 * (f x).2 = (f y).1 * (f y).2 at ek
          rwa [val' x xT, val' y yT] at ek
      by_cases a1 : x ∈ S
      · have a2 := same.1 a1
        exact part S f1 v1 r1 c1' a1 a2 ((if_pos a1 : q x = f1 x).symm.trans qc)
          ((if_pos a2 : q y = f1 y).symm.trans qd)
      · have a2 : y ∉ S := fun h => a1 (same.2 h)
        exact part Sᶜ f2 v2 r2 c2' (mem_compl.2 a1) (mem_compl.2 a2) ((if_neg a1 : q x = f2 x).symm.trans qc)
          ((if_neg a2 : q y = f2 y).symm.trans qd)
    exact ne' (by rw [← qc, ← qd, xy])

end

theorem stepChromatic : StepChromatic := by
  intro comp grp
  obtain ⟨c1, c10, C1, n1, est1⟩ := grp
  obtain ⟨c2, c20, comp⟩ := comp
  obtain ⟨C2, n2, est2⟩ := comp 2
  obtain ⟨m1, z1⟩ := ne_zero_of_estimate c1 C1 c10
  obtain ⟨m2, z2⟩ := ne_zero_of_estimate c2 C2 c20
  refine ⟨max (max n1 m1) (max n2 m2), fun G _ _ hn => ⟨fun one => ?_, fun ne => ?_⟩⟩
  · set n := Fintype.card G with hndef
    have a : n1 ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
    have b : m1 ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
    have e := est1 G a one
    unfold Estimate at e
    rw [Nat.card_eq_fintype_card, ← hndef] at e
    have nz := z1 n b _ e
    obtain ⟨⟨P, hP⟩⟩ := (Nat.card_ne_zero.1 nz).1
    have row : ∀ T : P, ∃! c, c ∈ T.1 ∧ c.1 = (1 : G) := fun T => (hP.1 T.1 T.2).1 1
    have which : ∀ c : G × G, ∃ T : P, c ∈ T.1 := fun c => by
      obtain ⟨T, ⟨TP, m⟩, -⟩ := hP.2 c
      exact ⟨⟨T, TP⟩, m⟩
    choose wh whm using which
    have col : (latinGraph fun x y : G => x * y).Coloring P := by
      refine SimpleGraph.Coloring.mk wh fun {c d} adj eq => ?_
      obtain ⟨ne, k, e⟩ := adj
      have T := hP.1 (wh c).1 (wh c).2
      have dm : d ∈ (wh c).1 := eq ▸ whm d
      have key : ∃! x, x ∈ (wh c).1 ∧ nm (fun x y : G => x * y) x k = nm (fun x y : G => x * y) c k := by
        fin_cases k
        · exact T.1 _
        · exact T.2.1 _
        · exact T.2.2 _
      exact ne (key.unique ⟨whm c, rfl⟩ ⟨dm, e.symm⟩)
    have Pfin : Fintype P := Fintype.ofFinite _
    have cP : Fintype.card P ≤ n := by
      choose cl hc uniq using fun T : P => (row T).exists.imp fun c hc =>
        (⟨hc, fun c' h => (row T).unique h hc⟩ :
          (c ∈ T.1 ∧ c.1 = (1 : G)) ∧ ∀ c', c' ∈ T.1 ∧ c'.1 = (1 : G) → c' = c)
      refine Fintype.card_le_of_injective (fun T : P => (cl T).2) fun x y h => ?_
      have e : cl x = cl y := Prod.ext (by rw [(hc x).2, (hc y).2]) h
      exact Subtype.ext ((hP.2 (cl x)).unique (y₁ := x.1) (y₂ := y.1) ⟨x.2, (hc x).1⟩ ⟨y.2, e ▸ (hc y).1⟩)
    have up : (latinGraph fun x y : G => x * y).Colorable n := col.colorable.mono cP
    refine le_antisymm up.chromaticNumber_le ?_
    rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    exact fun m h => lower_n m h
  · set n := Fintype.card G with hndef
    have a : n2 ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
    have b : m2 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
    obtain ⟨E, U, gaps, bal, last, split⟩ := split (G := G)
    have e := est2 G (Fin n) E U a gaps bal
    unfold EstimateN at e
    rw [← hndef] at e
    have nz := z2 n b _ e
    obtain ⟨⟨F, hF⟩⟩ := (Nat.card_ne_zero.1 nz).1
    have col : (latinGraph fun x y : G => x * y).Coloring (Fin n ⊕ Fin 2) :=
      SimpleGraph.Coloring.mk (glue F last) fun {c d} adj => split F hF c d adj
    have up : (latinGraph fun x y : G => x * y).Colorable (n + 2) := by
      have := col.colorable
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    refine le_antisymm (by exact_mod_cast up.chromaticNumber_le) ?_
    have low : ∀ m, (latinGraph fun x y : G => x * y).Colorable m → n + 2 ≤ m := by
      intro m h
      by_contra c
      exact lower_two ne theoremObstruction (h.mono (show m ≤ n + 1 by omega))
    exact_mod_cast SimpleGraph.le_chromaticNumber_iff_colorable.2 low

end Groups.ChromaticProof
