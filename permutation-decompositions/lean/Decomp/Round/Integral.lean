module

public import Decomp.Thin.Defs

@[expose] public section

/-!
# Integrality, and regular subgraphs with prescribed edges

* `integral_matrix`: a matrix with entries in `[0, 1]` and integer row and column sums can be rounded to a `0-1` matrix with the same
  sums, without changing the entries `0` and `1`. Each entry `(x, y)` takes a token of its row or a token of its column; Hall's theorem.
* `integralSubgraph : IntegralSubgraph` (Lemma 7.2 of the article).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Realization Decomp.Sector

noncomputable section

/-- A doubly stochastic matrix has a bijection in its support. -/
lemma bijection_of_stochastic {ι T : Type} [Fintype ι] [Fintype T] [DecidableEq ι] [DecidableEq T] (D : ι → T → ℝ) (D0 : ∀ e t, 0 ≤ D e t)
    (h1 : ∀ e, ∑ t, D e t = 1) (h2 : ∀ t, ∑ e, D e t = 1) : ∃ f : ι ≃ T, ∀ e, D e (f e) ≠ 0 := by
  classical
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion fun e => univ.filter fun t => D e t ≠ 0) := by
    intro s
    set N := s.biUnion fun e => univ.filter fun t => D e t ≠ 0 with hN
    have : (#s : ℝ) ≤ #N := by
      calc (#s : ℝ) = ∑ e ∈ s, ∑ t, D e t := by rw [sum_congr rfl fun e _ => h1 e]; simp
        _ = ∑ e ∈ s, ∑ t ∈ N, D e t := sum_congr rfl fun e he => (sum_subset (subset_univ N) fun t _ ht => by
            by_contra c; exact ht (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, c⟩⟩)).symm
        _ = ∑ t ∈ N, ∑ e ∈ s, D e t := sum_comm
        _ ≤ ∑ t ∈ N, ∑ e, D e t := sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => D0 e t
        _ = #N := by rw [sum_congr rfl fun t _ => h2 t]; simp
    exact_mod_cast this
  obtain ⟨f, hf, hfR⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : Fintype.card ι = Fintype.card T := by
    have : (Fintype.card ι : ℝ) = Fintype.card T := by
      calc (Fintype.card ι : ℝ) = ∑ e, ∑ t, D e t := by rw [sum_congr rfl fun e _ => h1 e]; simp
        _ = ∑ t, ∑ e, D e t := sum_comm
        _ = _ := by rw [sum_congr rfl fun t _ => h2 t]; simp
    exact_mod_cast this
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩), fun e => (mem_filter.1 (hfR e)).2⟩

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Integrality.** -/
theorem integral_matrix (M : α → β → ℝ) (r : α → ℕ) (c : β → ℕ) (M0 : ∀ x y, 0 ≤ M x y) (M1 : ∀ x y, M x y ≤ 1) (hr : ∀ x, ∑ y, M x y = r x)
    (hc : ∀ y, ∑ x, M x y = c y) : ∃ G : α → β → Prop, (∀ x y, G x y → M x y ≠ 0) ∧ (∀ x y, M x y = 1 → G x y) ∧ (∀ x, ∑ y, ones G x y = r x) ∧
      ∀ y, ∑ x, ones G x y = c y := by
  classical
  set m := Fintype.card α with hm
  have cm : ∀ y, c y ≤ m := fun y => by
    have : (c y : ℝ) ≤ m := by
      rw [← hc y]; exact (sum_le_sum fun x _ => M1 x y).trans_eq (by simp [hm])
    exact_mod_cast this
  have hc' : ∀ y, ∑ x, (1 - M x y) = ((m - c y : ℕ) : ℝ) := fun y => by
    rw [sum_sub_distrib, hc, Nat.cast_sub (cm y)]; simp [hm]
  set T := (Σ x : α, Fin (r x)) ⊕ (Σ y : β, Fin (m - c y)) with hT
  set D : α × β → T → ℝ := fun e t => Sum.elim (fun k : Σ x : α, Fin (r x) => if k.1 = e.1 then M e.1 e.2 / r e.1 else 0)
    (fun k : Σ y : β, Fin (m - c y) => if k.1 = e.2 then (1 - M e.1 e.2) / (m - c e.2 : ℕ) else 0) t with hD
  have D0 : ∀ e t, 0 ≤ D e t := by
    rintro e (k | k)
    · simp only [hD, Sum.elim_inl]; split_ifs; exacts [div_nonneg (M0 _ _) (Nat.cast_nonneg _), le_rfl]
    · simp only [hD, Sum.elim_inr]; split_ifs; exacts [div_nonneg (sub_nonneg.2 (M1 _ _)) (Nat.cast_nonneg _), le_rfl]
  have full : ∀ {z : ℝ} {k : ℕ}, (k = 0 → z = 0) → ∑ _i : Fin k, z / k = z := by
    intro z k h
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h h0]; simp
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have z1 : ∀ x y, r x = 0 → M x y = 0 := fun x y h => by
    have := hr x
    rw [h, Nat.cast_zero, sum_eq_zero_iff_of_nonneg fun y _ => M0 x y] at this
    exact this y (mem_univ y)
  have z2 : ∀ x y, m - c y = 0 → 1 - M x y = 0 := fun x y h => by
    have := hc' y
    rw [h, Nat.cast_zero, sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (M1 x y)] at this
    exact this x (mem_univ x)
  obtain ⟨f, hf⟩ := bijection_of_stochastic D D0 (fun e => by
      rw [Fintype.sum_sum_type]
      simp only [hD, Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      rw [sum_eq_single e.1 (fun x _ hx => sum_eq_zero fun i _ => if_neg hx) (by simp),
        sum_eq_single e.2 (fun x _ hx => sum_eq_zero fun i _ => if_neg hx) (by simp)]
      simp only [if_true]
      rw [full (z1 _ _), full (z2 _ _)]; ring) (fun t => by
      rw [Fintype.sum_prod_type]
      rcases t with ⟨x, i⟩ | ⟨y, i⟩
      · have hx : (r x : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
        simp only [hD, Sum.elim_inl]
        rw [sum_eq_single x (fun x' _ hx => sum_eq_zero fun y _ => if_neg (Ne.symm hx)) (by simp)]
        simp only [if_true]
        rw [← sum_div, hr, div_self hx]
      · have hy : ((m - c y : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
        simp only [hD, Sum.elim_inr]
        rw [sum_comm, sum_eq_single y (fun y' _ hy => sum_eq_zero fun x _ => if_neg (Ne.symm hy)) (by simp)]
        simp only [if_true]
        rw [← sum_div, hc', div_self hy])
  -- the tokens
  have inj2 : ∀ y (i i' : Fin (m - c y)), (Sum.inr ⟨y, i⟩ : T) = Sum.inr ⟨y, i'⟩ → i' = i := fun y i i' h => by cases h; rfl
  have left : ∀ e k, f e = .inl k → k.1 = e.1 ∧ M e.1 e.2 ≠ 0 := fun e k h => by
    have := hf e
    rw [h] at this
    simp only [hD, Sum.elim_inl] at this
    split_ifs at this with h'
    · exact ⟨h', fun z => this (by rw [z, zero_div])⟩
    · exact absurd rfl this
  have right : ∀ e k, f e = .inr k → k.1 = e.2 ∧ M e.1 e.2 ≠ 1 := fun e k h => by
    have := hf e
    rw [h] at this
    simp only [hD, Sum.elim_inr] at this
    split_ifs at this with h'
    · exact ⟨h', fun z => this (by rw [z, sub_self, zero_div])⟩
    · exact absurd rfl this
  set G : α → β → Prop := fun x y => ∃ k, f (x, y) = .inl k with hG
  have cnt1 : ∀ x y, ones G x y = ∑ i : Fin (r x), if f (x, y) = .inl ⟨x, i⟩ then (1 : ℝ) else 0 := by
    intro x y
    unfold ones
    split_ifs with h
    · obtain ⟨⟨x', i⟩, hk⟩ := h
      have e : x' = x := (left _ _ hk).1
      subst e
      rw [sum_eq_single i (fun i' _ hi => if_neg fun h => hi (eq_of_heq (Sigma.mk.inj (Sum.inl_injective (hk.symm.trans h))).2).symm) (by simp), if_pos hk]
    · exact (sum_eq_zero fun i _ => if_neg fun h' => h ⟨_, h'⟩).symm
  have cnt2 : ∀ x y, 1 - ones G x y = ∑ i : Fin (m - c y), if f (x, y) = .inr ⟨y, i⟩ then (1 : ℝ) else 0 := by
    intro x y
    unfold ones
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      rw [sum_eq_zero fun i _ => if_neg fun h' => by rw [hk] at h'; cases h']; ring
    · rcases hk : f (x, y) with k | ⟨y', i⟩
      · exact absurd ⟨k, hk⟩ h
      · have e : y' = y := (right _ _ hk).1
        subst e
        refine Eq.trans ?_ (Fintype.sum_eq_single i fun i' hi => if_neg fun h => hi (inj2 _ _ _ h)).symm
        rw [if_pos rfl]; ring
  refine ⟨G, fun x y ⟨k, hk⟩ => (left _ _ hk).2, fun x y h => ?_, fun x => ?_, fun y => ?_⟩
  · rcases hk : f (x, y) with k | k
    · exact ⟨k, hk⟩
    · exact absurd h (right _ _ hk).2
  · rw [sum_congr rfl fun y _ => cnt1 x y, sum_comm]
    rw [sum_congr rfl fun i _ => show ∑ y, (if f (x, y) = .inl ⟨x, i⟩ then (1 : ℝ) else 0) = 1 by
      obtain ⟨⟨x', y⟩, he⟩ : ∃ e, f e = .inl ⟨x, i⟩ := f.surjective _
      have e : x = x' := (left _ _ he).1
      subst e
      rw [sum_eq_single y (fun y' _ hy => if_neg fun h => hy (Prod.ext_iff.1 (f.injective (h.trans he.symm))).2) (by simp), if_pos he]]
    simp
  · have h2 : ∑ x, (1 - ones G x y) = ((m - c y : ℕ) : ℝ) := by
      rw [sum_congr rfl fun x _ => cnt2 x y, sum_comm]
      rw [sum_congr rfl fun i _ => show ∑ x, (if f (x, y) = .inr ⟨y, i⟩ then (1 : ℝ) else 0) = 1 by
        obtain ⟨⟨x, y'⟩, he⟩ : ∃ e, f e = .inr ⟨y, i⟩ := f.surjective _
        have e : y = y' := (right _ _ he).1
        subst e
        rw [sum_eq_single x (fun x' _ hx => if_neg fun h => hx (Prod.ext_iff.1 (f.injective (h.trans he.symm))).1) (by simp), if_pos he]]
      simp
    rw [sum_sub_distrib, Nat.cast_sub (cm y)] at h2
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hm] at h2
    linarith

lemma ones_nonneg (A : α → β → Prop) (x : α) (y : β) : 0 ≤ ones A x y := by unfold ones; split_ifs <;> norm_num

lemma ones_le (A : α → β → Prop) (x : α) (y : β) : ones A x y ≤ 1 := by unfold ones; split_ifs <;> norm_num

/-- **Regular subgraph with prescribed edges.** -/
theorem integralSubgraph : IntegralSubgraph := by
  intro α β _ _ _ _ M r c E η M0 M3 hr hc η0 η1 hE
  classical
  set Z : α → β → ℝ := fun x y => ones E x y * (1 - M x y) with hZ
  set W : α → β → ℝ := fun x y => M x y - ones E x y * M x y with hW
  have W0 : ∀ x y, 0 ≤ W x y := fun x y => by
    simp only [hW]; have := mul_nonneg (sub_nonneg.2 (ones_le E x y)) (M0 x y); linarith
  have Z0 : ∀ x y, 0 ≤ Z x y := fun x y => mul_nonneg (ones_nonneg _ _ _) (by linarith [M3 x y])
  have Zle : ∀ x y, Z x y ≤ ones E x y := fun x y => mul_le_of_le_one_right (ones_nonneg _ _ _) (by linarith [M0 x y])
  obtain ⟨Fl, hF1, hF2⟩ := flow_of_cuts (M := W) W0 (b := fun x => -dv Z x) (by rw [sum_neg_distrib, sum_dv_zero, neg_zero]) (t := 1 / 3) (by norm_num)
    fun U => by
      have e : ∑ x, ind U x * -dv Z x = -∑ x, ind U x * dv Z x := by rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [e, abs_neg]
      have a1 := cut_of_flow (F := Z) (M := Z) (t := 1) (fun x y => by rw [one_mul, abs_of_nonneg (Z0 x y)]) U
      have a2 := En_mono Zle (ind U)
      have a3 := hE (ind U)
      have a4 : En W (ind U) = En M (ind U) - En (fun x y => ones E x y * M x y) (ind U) := by
        simp only [hW, En, sub_mul, sum_sub_distrib]
      have a5 := En_mono (M := fun x y => ones E x y * M x y) (M' := ones E) (fun x y => mul_le_of_le_one_right (ones_nonneg _ _ _) (by linarith [M3 x y])) (ind U)
      have a6 := mul_le_mul_of_nonneg_right η1 (En_nonneg M0 (ind U))
      rw [a4]; linarith
  set N : α → β → ℝ := fun x y => M x y + Z x y + Fl x y with hN
  have dN : ∀ z, dv N z = dv M z := fun z => by
    have h1 := dv_add (fun x y => M x y + Z x y) Fl z
    have h2 := dv_add M Z z
    have h3 := hF2 z
    change dv (fun x y => M x y + Z x y + Fl x y) z = _
    rw [h1, h2, h3]; ring
  have onE : ∀ x y, E x y → N x y = 1 := fun x y h => by
    have h1 := hF1 x y
    simp only [hN, hZ, hW, ones, if_pos h, one_mul, sub_self, mul_zero] at h1 ⊢
    rw [abs_nonpos_iff.1 h1]; ring
  have offE : ∀ x y, ¬ E x y → |N x y - M x y| ≤ 1 / 3 * M x y := fun x y h => by
    have h1 := hF1 x y
    simp only [hN, hZ, hW, ones, if_neg h, zero_mul, sub_zero, add_zero, add_sub_cancel_left] at h1 ⊢
    exact h1
  obtain ⟨G, g1, g2, g3, g4⟩ := integral_matrix N r c (fun x y => by
      by_cases h : E x y
      · rw [onE x y h]; exact zero_le_one
      · have := (abs_le.1 (offE x y h)).1; linarith [M0 x y]) (fun x y => by
      by_cases h : E x y
      · rw [onE x y h]
      · have := (abs_le.1 (offE x y h)).2; linarith [M3 x y]) (fun x => by
      have := dN (.inl x)
      simp only [dv, Sum.elim_inl] at this
      rw [this, hr]) fun y => by
      have := dN (.inr y)
      simp only [dv, Sum.elim_inr, neg_inj] at this
      rw [this, hc]
  refine ⟨G, fun x y h => g2 x y (onE x y h), fun x y h => ?_, g3, g4⟩
  by_contra con
  rw [not_or, not_not] at con
  have h1 := offE x y con.2
  rw [con.1, mul_zero, sub_zero] at h1
  exact g1 x y h (abs_nonpos_iff.1 h1)

end

end Decomp.Thin
