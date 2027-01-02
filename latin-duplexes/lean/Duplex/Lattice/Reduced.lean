module

public import Duplex.Lattice.Determinant

@[expose] public section

/-!
# Reduced generators of a lattice of rank at most two, for an arbitrary norm

Let `Λ` be a group with finitely many members in each ball of a seminorm `N`, and let `W` be the real span of its members of norm at
most `B`. If `W` has dimension at most two, the members of `Λ` in `W` are the integer combinations of at most two vectors, of norm
at most `2 B`, and each term of a real combination is at most three times the whole.
-/

namespace Duplex.Lattice
open Finset

noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {N : Seminorm ℝ E} {Λ : AddSubgroup E}

/-- The real span of the members of norm at most `B`. -/
def spanBall (N : Seminorm ℝ E) (Λ : AddSubgroup E) (B : ℝ) : Submodule ℝ E := Submodule.span ℝ {v | v ∈ Λ ∧ N v ≤ B}

theorem exists_least (hfin : ∀ R, {v | v ∈ Λ ∧ N v ≤ R}.Finite) (P : E → Prop) {u : E} (hu : u ∈ Λ) (hP : P u) :
    ∃ v ∈ Λ, P v ∧ ∀ x ∈ Λ, P x → N v ≤ N x := by
  obtain ⟨v, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := Set.exists_min_image ({v | v ∈ Λ ∧ N v ≤ N u} ∩ {v | P v}) N
    ((hfin _).subset Set.inter_subset_left) ⟨u, ⟨hu, le_rfl⟩, hP⟩
  refine ⟨v, h1, h3, fun x hx hPx => ?_⟩
  rcases le_total (N x) (N u) with h5 | h5
  · exact h4 x ⟨⟨hx, h5⟩, hPx⟩
  · exact h2.trans h5

theorem zsmul_cast (k : ℤ) (v : E) : k • v = (k : ℝ) • v := (Int.cast_smul_eq_zsmul ℝ k v).symm

theorem smul_mem_int (k : ℤ) {v : E} (hv : v ∈ Λ) : (k : ℝ) • v ∈ Λ := by
  rw [← zsmul_cast]
  exact Λ.zsmul_mem hv k

/-- Division with remainder on a line, by a member of least norm. -/
theorem line_int (h0 : ∀ v ∈ Λ, N v = 0 → v = 0) {P : E → Prop} (hP : ∀ (v w : E) (k : ℤ), P v → P w → P (v - (k : ℝ) • w))
    {w : E} (hw : w ∈ Λ) (hPw : P w) (hw0 : w ≠ 0) (hmin : ∀ x ∈ Λ, P x ∧ x ≠ 0 → N w ≤ N x) {v : E} (hv : v ∈ Λ) (hPv : P v)
    {t : ℝ} (ht : v = t • w) : ∃ k : ℤ, v = (k : ℝ) • w := by
  refine ⟨round t, ?_⟩
  by_contra hne
  have h1 : v - (round t : ℝ) • w ∈ Λ := Λ.sub_mem hv (smul_mem_int _ hw)
  have h2 := hmin _ h1 ⟨hP _ _ _ hPv hPw, sub_ne_zero.mpr hne⟩
  have h3 : v - (round t : ℝ) • w = (t - round t) • w := by rw [sub_smul, ← ht]
  rw [h3, map_smul_eq_mul, Real.norm_eq_abs] at h2
  have h4 := abs_sub_round t
  have h5 : 0 < N w := lt_of_le_of_ne (apply_nonneg _ _) fun h => hw0 (h0 w hw h.symm)
  nlinarith

/-- **Reduced generators.** -/
theorem exists_reduced (hfin : ∀ R, {v | v ∈ Λ ∧ N v ≤ R}.Finite) (h0 : ∀ v ∈ Λ, N v = 0 → v = 0) {B : ℝ}
    [FiniteDimensional ℝ (spanBall N Λ B)] (hd : Module.finrank ℝ (spanBall N Λ B) ≤ 2) :
    ∃ d ≤ 2, ∃ w : Fin d → E, (∀ j, w j ∈ Λ) ∧ LinearIndependent ℝ w ∧ Submodule.span ℝ (Set.range w) = spanBall N Λ B ∧
      (∀ j, N (w j) ≤ 2 * B) ∧ (∀ (c : Fin d → ℝ) (j), |c j| * N (w j) ≤ 3 * N (∑ i, c i • w i)) ∧
      ∀ v ∈ Λ, v ∈ spanBall N Λ B → ∃ m : Fin d → ℤ, v = ∑ i, (m i : ℝ) • w i := by
  have hfd : Module.Finite ℝ (Submodule.span ℝ {v | v ∈ Λ ∧ N v ≤ B}) := ‹FiniteDimensional ℝ (spanBall N Λ B)›
  obtain ⟨k, hk, f, h1, h2, h3⟩ : ∃ k, Module.finrank ℝ (spanBall N Λ B) = k ∧ ∃ f : Fin k → E,
      (∀ i, f i ∈ Λ ∧ N (f i) ≤ B) ∧ Submodule.span ℝ (Set.range f) = spanBall N Λ B ∧ LinearIndependent ℝ f := by
    obtain ⟨f, h1, h2, h3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ {v | v ∈ Λ ∧ N v ≤ B}
    exact ⟨_, rfl, f, h1, h2, h3⟩
  rw [hk] at hd
  have hf : ∀ i, f i ∈ Λ := fun i => (h1 i).1
  have hfB : ∀ i, N (f i) ≤ B := fun i => (h1 i).2
  have hfW : ∀ i, f i ∈ spanBall N Λ B := fun i => Submodule.subset_span (h1 i)
  have hPint : ∀ (v w : E) (k : ℤ), v ∈ spanBall N Λ B → w ∈ spanBall N Λ B → v - (k : ℝ) • w ∈ spanBall N Λ B :=
    fun v w k hv hw => sub_mem hv (Submodule.smul_mem _ _ hw)
  have hpos : ∀ v ∈ Λ, v ≠ 0 → 0 < N v := fun v hv hne => lt_of_le_of_ne (apply_nonneg _ _) fun h => hne (h0 v hv h.symm)
  clear h1
  set W := spanBall N Λ B with hW
  -- dimension zero
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, by norm_num, f, hf, h3, h2, fun j => j.elim0, fun c j => j.elim0, fun v _ hv => ⟨fun i => i.elim0, ?_⟩⟩
    rw [← h2, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, univ_eq_empty, sum_empty]
  -- the first vector
  let i0 : Fin k := ⟨0, hk0⟩
  obtain ⟨w₁, a1, ⟨a2, a3⟩, a4⟩ := exists_least hfin (fun v => v ∈ W ∧ v ≠ 0) (hf i0) ⟨hfW i0, h3.ne_zero i0⟩
  have a5 : N w₁ ≤ B := (a4 _ (hf i0) ⟨hfW i0, h3.ne_zero i0⟩).trans (hfB i0)
  have hB : 0 < B := (hpos w₁ a1 a3).trans_le a5
  have hline : ∀ v ∈ Λ, v ∈ W → ∀ t : ℝ, v = t • w₁ → ∃ k : ℤ, v = (k : ℝ) • w₁ := fun v hv hvW t ht =>
    line_int (P := fun v => v ∈ W) h0 hPint a1 a2 a3 (fun x hx hx' => a4 x hx hx') hv hvW ht
  by_cases hex : ∃ i, f i ∉ Submodule.span ℝ {w₁}
  swap
  -- dimension one
  · push Not at hex
    have h4 : Submodule.span ℝ {w₁} = W := by
      refine le_antisymm (Submodule.span_le.mpr (by simpa using a2)) ?_
      rw [← h2]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hex i)
    refine ⟨1, by norm_num, fun _ => w₁, fun _ => a1, ?_, ?_, fun _ => by linarith, fun c j => ?_, fun v hv hvW => ?_⟩
    · exact LinearIndependent.of_subsingleton 0 a3
    · rw [Set.range_const, h4]
    · rw [Subsingleton.elim j 0, Fin.sum_univ_one, map_smul_eq_mul, Real.norm_eq_abs]
      have := apply_nonneg N w₁
      have := abs_nonneg (c 0)
      nlinarith [mul_nonneg ‹0 ≤ |c 0|› ‹0 ≤ N w₁›]
    · have h5 := hvW
      rw [← h4, Submodule.mem_span_singleton] at h5
      obtain ⟨t, ht⟩ := h5
      obtain ⟨m, hm⟩ := hline v hv hvW t ht.symm
      exact ⟨fun _ => m, by rw [Fin.sum_univ_one]; exact hm⟩
  -- dimension two: the height above the line
  obtain ⟨i, hi⟩ := hex
  obtain ⟨τ, b1, b2⟩ := Submodule.exists_le_ker_of_notMem hi
  set u := f i with hu
  have b3 : τ w₁ = 0 := LinearMap.mem_ker.mp (b2 (Submodule.mem_span_singleton_self w₁))
  have hli : LinearIndependent ℝ ![w₁, u] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h4 := congrArg τ hst
    rw [map_add, map_smul, map_smul, b3, map_zero, smul_zero, zero_add, smul_eq_mul] at h4
    have h5 : t = 0 := (mul_eq_zero.mp h4).resolve_right b1
    rw [h5, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right a3, h5⟩
  have hspan : ∀ v ∈ W, ∃ s t : ℝ, v = s • w₁ + t • u := by
    have h4 : Submodule.span ℝ (Set.range ![w₁, u]) ≤ W := Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact a2
      · exact hfW i)
    have h5 := Submodule.eq_of_le_of_finrank_le h4 (by rw [finrank_span_eq_card hli, hk, Fintype.card_fin]; exact hd)
    intro v hv
    rw [← h5, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Submodule.mem_span_pair] at hv
    obtain ⟨s, t, hst⟩ := hv
    exact ⟨s, t, hst.symm⟩
  have hker : ∀ v ∈ W, τ v = 0 → ∃ s : ℝ, v = s • w₁ := fun v hv hτ => by
    obtain ⟨s, t, rfl⟩ := hspan v hv
    rw [map_add, map_smul, map_smul, b3, smul_zero, zero_add, smul_eq_mul] at hτ
    exact ⟨s, by rw [(mul_eq_zero.mp hτ).resolve_right b1, zero_smul, add_zero]⟩
  -- a vector of least height
  obtain ⟨v₀, c1, c2, c3, c4⟩ : ∃ v₀ ∈ Λ, v₀ ∈ W ∧ τ v₀ ≠ 0 ∧ ∀ v ∈ Λ, v ∈ W → τ v ≠ 0 → |τ v₀| ≤ |τ v| := by
    obtain ⟨v₀, ⟨⟨d1, -⟩, d2, d3⟩, d4⟩ := Set.exists_min_image
      ({v | v ∈ Λ ∧ N v ≤ N w₁ + N u} ∩ {v | v ∈ W ∧ τ v ≠ 0}) (fun v => |τ v|)
      ((hfin _).subset Set.inter_subset_left)
      ⟨u, ⟨hf i, le_add_of_nonneg_left (apply_nonneg _ _)⟩, hfW i, b1⟩
    refine ⟨v₀, d1, d2, d3, fun v hv hvW hτ => ?_⟩
    rcases le_total |τ u| |τ v| with h4 | h4
    · exact (d4 u ⟨⟨hf i, le_add_of_nonneg_left (apply_nonneg _ _)⟩, hfW i, b1⟩).trans h4
    obtain ⟨s, t, hst⟩ := hspan v hvW
    have h5 : τ (v - (round s : ℝ) • w₁) = τ v := by rw [map_sub, map_smul, b3, smul_zero, sub_zero]
    have h6 : τ v = t * τ u := by rw [hst, map_add, map_smul, map_smul, b3, smul_zero, zero_add, smul_eq_mul]
    have h7 : |t| ≤ 1 := by
      rw [h6, abs_mul] at h4
      exact le_of_mul_le_mul_right (by rwa [one_mul]) (abs_pos.mpr b1)
    have h8 := d4 (v - (round s : ℝ) • w₁) ⟨⟨Λ.sub_mem hv (smul_mem_int _ a1), ?_⟩, hPint _ _ _ hvW a2, by rw [h5]; exact hτ⟩
    · rwa [h5] at h8
    have h9 : v - (round s : ℝ) • w₁ = (s - round s) • w₁ + t • u := by
      conv_lhs => rw [hst]
      rw [sub_smul]
      abel
    rw [h9]
    refine (map_add_le_add N _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (apply_nonneg _ _) ((abs_sub_round s).trans (by norm_num)))
      (mul_le_of_le_one_left (apply_nonneg _ _) h7)
  -- the second vector: least norm among those of least height
  obtain ⟨w₂, e1, ⟨e2, e3, e4⟩, e5⟩ := exists_least hfin (fun v => v ∈ W ∧ τ v ≠ 0 ∧ |τ v| ≤ |τ v₀|) c1 ⟨c2, c3, le_rfl⟩
  have e6 : ∀ v ∈ Λ, v ∈ W → τ v ≠ 0 → |τ w₂| ≤ |τ v| := fun v hv hvW hτ => e4.trans (c4 v hv hvW hτ)
  have e7 : w₂ ≠ 0 := fun h => e3 (by rw [h, map_zero])
  have e8 : N w₁ ≤ N w₂ := a4 w₂ e1 ⟨e2, e7⟩
  have hhalf : ∀ s : ℝ, N w₂ / 2 ≤ N (w₂ + s • w₁) := fun s => by
    have h4 : N w₂ ≤ N (w₂ - ((-round s : ℤ) : ℝ) • w₁) := by
      have h5 : τ (w₂ - ((-round s : ℤ) : ℝ) • w₁) = τ w₂ := by rw [map_sub, map_smul, b3, smul_zero, sub_zero]
      exact e5 _ (Λ.sub_mem e1 (smul_mem_int _ a1)) ⟨hPint _ _ _ e2 a2, by rw [h5]; exact e3, by rw [h5]; exact e4⟩
    have h5 : w₂ - ((-round s : ℤ) : ℝ) • w₁ = (w₂ + s • w₁) + (round s - s) • w₁ := by
      rw [sub_smul]
      push_cast
      rw [neg_smul]
      abel
    have h6 := map_add_le_add N (w₂ + s • w₁) ((round s - s) • w₁)
    rw [← h5, map_smul_eq_mul, Real.norm_eq_abs, abs_sub_comm] at h6
    have h7 := mul_le_mul_of_nonneg_right (abs_sub_round s) (apply_nonneg N w₁)
    linarith
  have hhalf' : ∀ s t : ℝ, |t| * N w₂ ≤ 2 * N (s • w₁ + t • w₂) := fun s t => by
    by_cases ht : t = 0
    · rw [ht, abs_zero, zero_mul]
      exact mul_nonneg (by norm_num) (apply_nonneg _ _)
    have h4 : s • w₁ + t • w₂ = t • (w₂ + (s / t) • w₁) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ht, add_comm]
    rw [h4, map_smul_eq_mul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (hhalf (s / t)) (abs_nonneg t)]
  have hint : ∀ v ∈ Λ, v ∈ W → ∃ m₁ m₂ : ℤ, v = (m₁ : ℝ) • w₁ + (m₂ : ℝ) • w₂ := fun v hv hvW => by
    let k := round (τ v / τ w₂)
    have h4 : v - (k : ℝ) • w₂ ∈ Λ := Λ.sub_mem hv (smul_mem_int _ e1)
    have h5 : τ (v - (k : ℝ) • w₂) = 0 := by
      by_contra hne
      have h6 := e6 _ h4 (hPint _ _ _ hvW e2) hne
      have h7 : τ (v - (k : ℝ) • w₂) = (τ v / τ w₂ - k) * τ w₂ := by
        rw [map_sub, map_smul, smul_eq_mul, sub_mul, div_mul_cancel₀ _ e3]
      rw [h7, abs_mul] at h6
      have h8 : |τ v / τ w₂ - k| ≤ 1 / 2 := abs_sub_round _
      have h9 := abs_pos.mpr e3
      nlinarith
    obtain ⟨s, hs⟩ := hker _ (hPint _ _ _ hvW e2) h5
    obtain ⟨m, hm⟩ := hline _ h4 (hPint _ _ _ hvW e2) s hs
    exact ⟨m, k, by rw [← hm, sub_add_cancel]⟩
  have hli' : LinearIndependent ℝ ![w₁, w₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h4 := congrArg τ hst
    rw [map_add, map_smul, map_smul, b3, map_zero, smul_zero, zero_add, smul_eq_mul] at h4
    have h5 : t = 0 := (mul_eq_zero.mp h4).resolve_right e3
    rw [h5, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right a3, h5⟩
  have e9 : N w₂ ≤ 2 * B := by
    obtain ⟨m₁, m₂, h4⟩ := hint u (hf i) (hfW i)
    have h5 : m₂ ≠ 0 := fun h => b1 (by rw [h4, h, map_add, map_smul, map_smul, b3, Int.cast_zero, zero_smul, smul_zero, add_zero])
    have h6 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    have h7 := hhalf' m₁ m₂
    rw [← h4] at h7
    nlinarith [apply_nonneg N w₂, hfB i]
  refine ⟨2, le_rfl, ![w₁, w₂], ?_, hli', ?_, ?_, fun c => ?_, fun v hv hvW => ?_⟩
  · intro j
    fin_cases j
    · exact a1
    · exact e1
  · refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_)
      (by rw [finrank_span_eq_card hli', hk, Fintype.card_fin]; exact hd)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact a2
    · exact e2
  · intro j
    fin_cases j
    · change N w₁ ≤ _
      linarith
    · exact e9
  · rw [Fin.sum_univ_two]
    change ∀ j, |c j| * N (![w₁, w₂] j) ≤ 3 * N (c 0 • w₁ + c 1 • w₂)
    have h4 := hhalf' (c 0) (c 1)
    have h5 := apply_nonneg N (c 0 • w₁ + c 1 • w₂)
    intro j
    fin_cases j
    · change |c 0| * N w₁ ≤ _
      have h6 := map_sub_le_add N (c 0 • w₁ + c 1 • w₂) (c 1 • w₂)
      rw [add_sub_cancel_right, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h6
      linarith
    · change |c 1| * N w₂ ≤ _
      linarith
  · obtain ⟨m₁, m₂, h4⟩ := hint v hv hvW
    exact ⟨![m₁, m₂], by rw [Fin.sum_univ_two]; exact h4⟩

end

end Duplex.Lattice
