module

public import Mathlib

@[expose] public section

/-!
# Packets without internal arcs, and the number of balanced level maps
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset

section Swap

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G]

open Classical in
/-- A relabelling of the classes with no edge inside a class. -/
theorem exists_independent_relabel (grp : ι → G) (adj : ι → ι → Prop) (symm : ∀ x y, adj x y → adj y x)
    (irr : ∀ x, ¬ adj x x) {Δ s : ℕ} (deg : ∀ x, (univ.filter fun y => adj x y).card ≤ Δ)
    (fib : ∀ g, (univ.filter fun x => grp x = g).card ≤ s) (big : s + 2 * (s * Δ) < Fintype.card ι) :
    ∃ σ : Equiv.Perm ι, ∀ x y, adj x y → grp (σ x) ≠ grp (σ y) := by
  set I : Equiv.Perm ι → Finset (ι × ι) := fun σ =>
    univ.filter fun p => adj p.1 p.2 ∧ grp (σ p.1) = grp (σ p.2) with hI
  obtain ⟨σ, -, hmin⟩ := exists_min_image univ (fun σ => (I σ).card) univ_nonempty
  refine ⟨σ, fun u v huv heq => ?_⟩
  have fib' : ∀ g, (univ.filter fun x => grp (σ x) = g).card ≤ s := fun g => by
    refine le_trans (card_le_card_of_injOn σ (fun x hx => ?_) σ.injective.injOn) (fib g)
    simpa using hx
  set A := univ.filter fun x => grp (σ x) = grp (σ u) with hA
  set Bad : Finset ι := A ∪ (A.biUnion fun a => univ.filter fun w => adj a w) ∪
    ((univ.filter fun z => adj u z).biUnion fun z => univ.filter fun w => grp (σ w) = grp (σ z)) with hBad
  have badc : Bad.card ≤ s + 2 * (s * Δ) := by
    have h1 : A.card ≤ s := fib' _
    have h2 : (A.biUnion fun a => univ.filter fun w => adj a w).card ≤ s * Δ :=
      (card_biUnion_le_card_mul _ _ Δ fun a _ => deg a).trans (Nat.mul_le_mul_right _ h1)
    have h3 : ((univ.filter fun z => adj u z).biUnion fun z =>
        univ.filter fun w => grp (σ w) = grp (σ z)).card ≤ Δ * s :=
      (card_biUnion_le_card_mul _ _ s fun z _ => fib' _).trans (Nat.mul_le_mul_right _ (deg u))
    have h4 := card_union_le (A ∪ (A.biUnion fun a => univ.filter fun w => adj a w))
      ((univ.filter fun z => adj u z).biUnion fun z => univ.filter fun w => grp (σ w) = grp (σ z))
    have h5 := card_union_le A (A.biUnion fun a => univ.filter fun w => adj a w)
    rw [← hBad] at h4
    have e : Δ * s = s * Δ := Nat.mul_comm _ _
    omega
  have ex : ∃ w, w ∉ Bad := by
    by_contra h
    push Not at h
    have : univ ⊆ Bad := fun w _ => h w
    have := card_le_card this
    rw [card_univ] at this
    omega
  obtain ⟨w, hw⟩ := ex
  simp only [hBad, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, not_or, not_exists, not_and,
    hA] at hw
  obtain ⟨⟨wA, wN⟩, wC⟩ := hw
  set τ : Equiv.Perm ι := (Equiv.swap u w).trans σ with hτ
  have τu : grp (σ (Equiv.swap u w u)) = grp (σ w) := by rw [Equiv.swap_apply_left]
  have τw : grp (σ (Equiv.swap u w w)) = grp (σ u) := by rw [Equiv.swap_apply_right]
  have τo : ∀ x, x ≠ u → x ≠ w → grp (σ (Equiv.swap u w x)) = grp (σ x) := fun x h1 h2 => by
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- no internal edge of the new labelling touches `u` or `w`
  have atu : ∀ y, adj u y → grp (σ (Equiv.swap u w u)) ≠ grp (σ (Equiv.swap u w y)) := by
    intro y hy h
    have yu : y ≠ u := fun c => irr u (c ▸ hy)
    have yw : y ≠ w := fun c => wN u rfl (c ▸ hy)
    rw [τu, τo y yu yw] at h
    exact wC y hy h
  have atw : ∀ y, adj w y → grp (σ (Equiv.swap u w w)) ≠ grp (σ (Equiv.swap u w y)) := by
    intro y hy h
    have yw : y ≠ w := fun c => irr w (c ▸ hy)
    have yu : y ≠ u := fun c => wN u rfl (symm _ _ (c ▸ hy))
    rw [τw, τo y yu yw] at h
    exact wN y h.symm (symm _ _ hy)
  have sub : I τ ⊆ (I σ).erase (u, v) := by
    intro p hp
    simp only [hI] at hp ⊢
    rw [mem_filter] at hp
    obtain ⟨-, ha, he⟩ := hp
    simp only [hτ, Equiv.trans_apply] at he
    have h1 : p.1 ≠ u := fun c => atu p.2 (c ▸ ha) (by simpa only [c] using he)
    have h2 : p.1 ≠ w := fun c => atw p.2 (c ▸ ha) (by simpa only [c] using he)
    have h3 : p.2 ≠ u := fun c => atu p.1 (c ▸ symm _ _ ha) (by simpa only [c] using he.symm)
    have h4 : p.2 ≠ w := fun c => atw p.1 (c ▸ symm _ _ ha) (by simpa only [c] using he.symm)
    rw [τo _ h1 h2, τo _ h3 h4] at he
    exact mem_erase.2 ⟨fun c => h1 (by rw [c]), mem_filter.2 ⟨mem_univ _, ha, he⟩⟩
  have mem : (u, v) ∈ I σ := by
    simp only [hI]
    exact mem_filter.2 ⟨mem_univ _, huv, heq⟩
  have := card_le_card sub
  have := card_erase_lt_of_mem mem
  have := hmin τ (mem_univ _)
  omega

end Swap

open Classical in
/-- Packets of size divisible by `k`, at most `k (2m+1)`, with no edge inside. -/
theorem exists_packets {ι : Type} [Fintype ι] [DecidableEq ι] {k L m Δ : ℕ} (hk : 0 < k) (hm : 0 < m)
    (card : Fintype.card ι = k * L) (mL : m ≤ L) (adj : ι → ι → Prop) (symm : ∀ x y, adj x y → adj y x)
    (irr : ∀ x, ¬ adj x x) (deg : ∀ x, (univ.filter fun y => adj x y).card ≤ Δ)
    (big : k * (2 * m + 1) + 2 * (k * (2 * m + 1) * Δ) < Fintype.card ι) :
    ∃ G : ℕ, G * m ≤ L ∧ ∃ grp : ι → Fin G,
      (∀ g, k ∣ Fintype.card {x // grp x = g}) ∧
      (∀ g, Fintype.card {x // grp x = g} ≤ k * (2 * m + 1)) ∧
      ∀ x y, adj x y → grp x ≠ grp y := by
  set G := L / m with hG
  have G0 : 0 < G := Nat.div_pos mL hm
  have LG : L / G ≤ 2 * m := by
    have h1 : L < m * (G + 1) := Nat.lt_mul_div_succ L hm
    have h2 : m * (G + 1) ≤ 2 * m * G := by
      have := Nat.mul_le_mul_left m (show G + 1 ≤ 2 * G by omega)
      refine this.trans (le_of_eq (by ring))
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm G]; omega)
  have e : ι ≃ Fin L × Fin k :=
    Fintype.equivOfCardEq (by rw [card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm])
  set cl : Fin G → Finset (Fin L) := fun g => univ.filter fun j : Fin L => j.1 % G = g.1 with hcl
  set grp0 : ι → Fin G := fun x => ⟨(e x).1.1 % G, Nat.mod_lt _ G0⟩ with hgrp0
  have fibc : ∀ g, (univ.filter fun x => grp0 x = g).card = (cl g).card * k := by
    intro g
    have h : (univ.filter fun x => grp0 x = g) = (cl g ×ˢ univ).map e.symm.toEmbedding := by
      ext x
      simp [mem_map_equiv, hcl, hgrp0, Fin.ext_iff]
    rw [h, card_map, card_product, card_univ, Fintype.card_fin]
  have clc : ∀ g, (cl g).card ≤ 2 * m + 1 := by
    intro g
    have h : (cl g).card ≤ (range (L / G + 1)).card := by
      refine card_le_card_of_injOn (fun j : Fin L => j.1 / G) (fun j _ => ?_) (fun i hi j hj h => ?_)
      · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right j.2.le))
      · simp only [hcl, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
        refine Fin.ext ?_
        rw [← Nat.div_add_mod i.1 G, ← Nat.div_add_mod j.1 G, hi, hj]
        simp only at h
        rw [h]
    rw [card_range] at h
    omega
  have fibs : ∀ g, (univ.filter fun x => grp0 x = g).card ≤ k * (2 * m + 1) := fun g => by
    rw [fibc, Nat.mul_comm k]; exact Nat.mul_le_mul_right _ (clc g)
  obtain ⟨σ, hσ⟩ := exists_independent_relabel grp0 adj symm irr deg fibs big
  have cnt : ∀ g, Fintype.card {x // grp0 (σ x) = g} = (cl g).card * k := by
    intro g
    rw [← fibc, ← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun x => Iff.rfl)
  refine ⟨G, Nat.div_mul_le_self L m, fun x => grp0 (σ x), fun g => ?_, fun g => ?_, hσ⟩
  · rw [cnt]; exact Nat.dvd_mul_left k _
  · rw [cnt, Nat.mul_comm k]; exact Nat.mul_le_mul_right _ (clc g)

/-! ## Balanced maps -/

lemma factorial_mul_pow_le (c n : ℕ) : c.factorial * c ^ n ≤ n.factorial * c ^ c := by
  rcases le_total c n with h | h
  · have h1 := Nat.factorial_mul_pow_sub_le_factorial h
    have e : c ^ n = c ^ (n - c) * c ^ c := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h1
  · have h1 : c.factorial ≤ n.factorial * c ^ (c - n) := by
      have h2 := Nat.factorial_mul_ascFactorial n (c - n)
      rw [Nat.add_sub_cancel' h] at h2
      rw [← h2]
      refine Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add _ _).trans ?_)
      exact Nat.pow_le_pow_left (by omega) _
    have e : c ^ c = c ^ (c - n) * c ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h1

variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- Number of points sent to `i`. -/
def cnt (f : α → κ) (i : κ) : ℕ := (univ.filter fun a => f a = i).card

lemma card_cnt_mul (f0 : α → κ) :
    (univ.filter fun f : α → κ => cnt f = cnt f0).card * ∏ i, (cnt f0 i).factorial
      = (Fintype.card α).factorial := by
  set S := univ.filter fun f : α → κ => cnt f = cnt f0 with hS
  have maps : ∀ g ∈ (univ : Finset (Equiv.Perm α)), f0 ∘ g ∈ S := by
    intro g _
    refine mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩
    exact card_bij (fun a _ => g a) (fun a ha => by simpa [cnt] using ha)
      (fun _ _ _ _ h => g.injective h) (fun b hb => ⟨g.symm b, by simpa [cnt] using hb, by simp⟩)
  have h := card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm α => f0 ∘ g) (t := S) maps
  rw [card_univ, Fintype.card_perm] at h
  have each : ∀ f ∈ S, (univ.filter fun g : Equiv.Perm α => f0 ∘ g = f).card
      = ∏ i, (cnt f0 i).factorial := by
    intro f hf
    have hc : cnt f = cnt f0 := (mem_filter.1 hf).2
    -- some permutation carries `f0` to `f`
    have ex : ∃ g : Equiv.Perm α, f0 ∘ g = f := by
      have e : ∀ i, {a // f a = i} ≃ {a // f0 a = i} := fun i =>
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype]
          exact congrFun hc i)
      exact ⟨Equiv.ofFiberEquiv e, funext fun a => Equiv.ofFiberEquiv_map e a⟩
    obtain ⟨g0, hg0⟩ := ex
    have stab : (univ.filter fun g : Equiv.Perm α => f0 ∘ g = f0).card = ∏ i, (cnt f0 i).factorial := by
      rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
      exact prod_congr rfl fun i _ => by rw [Fintype.card_subtype]; rfl
    rw [← stab]
    refine card_bij (fun g _ => g * g0⁻¹) (fun g hg => ?_) (fun _ _ _ _ h => mul_right_cancel h)
      (fun g hg => ?_)
    · rw [mem_filter] at hg ⊢
      refine ⟨mem_univ _, funext fun a => ?_⟩
      have h1 := congrFun hg.2 (g0⁻¹ a)
      have h2 := congrFun hg0 (g0⁻¹ a)
      simp only [Function.comp, Equiv.Perm.coe_mul] at h1 h2 ⊢
      rw [h1, ← h2]
      simp
    · rw [mem_filter] at hg
      refine ⟨g * g0, mem_filter.2 ⟨mem_univ _, funext fun a => ?_⟩, by group⟩
      have h1 := congrFun hg.2 (g0 a)
      have h2 := congrFun hg0 a
      simp only [Function.comp, Equiv.Perm.coe_mul] at h1 h2 ⊢
      rw [h1, h2]
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at h
  exact h.symm

/-- **The multinomial bound.** -/
theorem pow_le_card_balanced {c : ℕ} (card : Fintype.card α = Fintype.card κ * c) :
    Fintype.card κ ^ Fintype.card α ≤ (Fintype.card α + 1) ^ Fintype.card κ *
      (univ.filter fun s : α → κ => ∀ j, cnt s j * Fintype.card κ = Fintype.card α).card := by
  set u := Fintype.card α with hu
  set k := Fintype.card κ with hk
  set Bal := univ.filter fun s : α → κ => ∀ j, cnt s j * k = u with hBal
  rcases Nat.eq_zero_or_pos u with h0 | u0
  · haveI : IsEmpty α := Fintype.card_eq_zero_iff.1 (by rw [← hu]; exact h0)
    have : 0 < Bal.card := by
      refine card_pos.2 ⟨isEmptyElim, mem_filter.2 ⟨mem_univ _, fun j => ?_⟩⟩
      rw [h0]
      have : cnt (isEmptyElim : α → κ) j = 0 := by
        unfold cnt
        rw [Finset.eq_empty_of_isEmpty (univ.filter _), card_empty]
      rw [this, Nat.zero_mul]
    rw [h0, pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) this
  have k0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.zero_mul] at card; omega
    · exact h
  have c0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at card; omega
    · exact h
  haveI : Nonempty κ := Fintype.card_pos_iff.1 (by rw [← hk]; exact k0)
  -- one balanced map
  have exbal : ∃ s0 : α → κ, ∀ j, cnt s0 j = c := by
    have e : α ≃ κ × Fin c :=
      Fintype.equivOfCardEq (by rw [← hu, card, Fintype.card_prod, Fintype.card_fin])
    refine ⟨fun a => (e a).1, fun j => ?_⟩
    have h : (univ.filter fun a => (e a).1 = j) = (({j} : Finset κ) ×ˢ (univ : Finset (Fin c))).map
        e.symm.toEmbedding := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, mem_product, mem_singleton,
        and_true]
    unfold cnt
    rw [h, card_map, card_product, card_singleton, card_univ, Fintype.card_fin, Nat.one_mul]
  obtain ⟨s0, hs0⟩ := exbal
  have balset : (univ.filter fun f : α → κ => cnt f = cnt s0) ⊆ Bal := by
    intro f hf
    refine mem_filter.2 ⟨mem_univ _, fun j => ?_⟩
    rw [(mem_filter.1 hf).2, hs0, card, Nat.mul_comm]
  have balc : (Fintype.card α).factorial ≤ Bal.card * (c.factorial) ^ k := by
    rw [← card_cnt_mul s0]
    have : ∏ i, (cnt s0 i).factorial = c.factorial ^ k := by
      simp only [hs0, prod_const, card_univ, ← hk]
    rw [this]
    exact Nat.mul_le_mul_right _ (card_le_card balset)
  have each : ∀ f0 : α → κ, (univ.filter fun f : α → κ => cnt f = cnt f0).card ≤ Bal.card := by
    intro f0
    have tot : ∑ i, cnt f0 i = k * c := by
      have := card_eq_sum_card_fiberwise (f := f0) (s := univ) (t := univ) fun _ _ => mem_univ _
      rw [card_univ, ← hu, card] at this
      exact this.symm
    have low : c.factorial ^ k ≤ ∏ i, (cnt f0 i).factorial := by
      have h := prod_le_prod' (s := (univ : Finset κ)) fun i _ => factorial_mul_pow_le c (cnt f0 i)
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow_eq_pow_sum, tot,
        card_univ, ← hk, ← pow_mul, Nat.mul_comm c k] at h
      exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos c0)
    refine Nat.le_of_mul_le_mul_right (c := c.factorial ^ k) ?_ (Nat.pow_pos (Nat.factorial_pos c))
    refine le_trans (Nat.mul_le_mul_left _ low) ?_
    rw [card_cnt_mul]
    exact balc
  -- partition of all maps by their counts
  set V : (α → κ) → (κ → Fin (u + 1)) := fun f i =>
    ⟨cnt f i, Nat.lt_succ_of_le (card_le_univ _)⟩ with hV
  have h := card_eq_sum_card_fiberwise (f := V) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fun, ← hu, ← hk] at h
  have fibre : ∀ v, (univ.filter fun f => V f = v).card ≤ Bal.card := by
    intro v
    rcases (univ.filter fun f => V f = v).eq_empty_or_nonempty with he | ⟨f0, hf0⟩
    · rw [he]; exact Nat.zero_le _
    refine le_trans (card_le_card fun f hf => ?_) (each f0)
    rw [mem_filter] at hf hf0 ⊢
    refine ⟨mem_univ _, funext fun i => ?_⟩
    have := congrFun (hf.2.trans hf0.2.symm) i
    exact congrArg Fin.val this
  rw [h]
  refine (sum_le_sum fun v _ => fibre v).trans ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← hk]

end Realization.OneClassMain
