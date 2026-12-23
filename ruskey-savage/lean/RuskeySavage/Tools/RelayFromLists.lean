module

public import RuskeySavage.Tools.SpectralGap

@[expose] public section

/-!
# The four lists give the hypotheses of the relay lemma

Some positions are protected (`prot`); each carries a privileged place (`priv`). `A x` is the set of the
privileged places above the protected positions of `N_𝓡(x)`. If every list 1, 2, 3 has a row whose
positions are all protected, and every list 4 has at least `n^{-C} L` such rows, then `RelayHyp` holds
with `l₀ = 4` and `ρ₀ = 2` (`relayHyp_of_rows`), so that `C' = 2C + 7` (`gap_of_rows`).

`exists_relayHyp` is the special case where every position is protected and `H` is the set of all horizontal
free edges. It shows that the hypotheses of the relay lemma are satisfiable for every matching of case (a)
or (b), with or without uncovered vertices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `A x`: privileged places above the protected positions of `N_𝓡(x)`. -/
noncomputable def relayA (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (prot : Finset (V n))
    (priv : V n → α) (x : V n) : Finset α := by
  classical exact ((list1 M o x).filter fun i => fl i x ∈ prot).image fun i => priv (fl i x)

lemma mem_relayA {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {prot : Finset (V n)}
    {priv : V n → α} {x : V n} {p : α} :
    p ∈ relayA M o prot priv x ↔ ∃ i, Detour M o i x ∧ fl i x ∈ prot ∧ priv (fl i x) = p := by
  classical
  unfold relayA
  simp only [mem_image, mem_filter, mem_list1, and_assoc]

lemma hammingDist_fl (i : Fin n) (x : V n) : hammingDist x (fl i x) = 1 :=
  RuskeySavage.hammingDist_flip_self i x

lemma hammingDist_fl_fl (i k : Fin n) (x : V n) : hammingDist x (fl i (fl k x)) ≤ 2 := by
  have := hammingDist_triangle x (fl k x) (fl i (fl k x))
  rw [hammingDist_fl, hammingDist_fl] at this
  exact this

/-- **From the lists to the relays.** Successful rows of the lists 1 to 4 give the hypotheses of the relay lemma. -/
theorem relayHyp_of_rows {C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {pos : α → V n} {H : Finset (Sym2 α)} {prot : Finset (V n)} {priv : V n → α}
    (hpos : ∀ p, pos p ∈ region o j) (hfib : ∀ x, (univ.filter fun p => pos p = x).card ≤ 2)
    (hpriv : ∀ v ∈ prot, pos (priv v) = v)
    -- a place at `x` is linked to the privileged places of the protected detour neighbors of `x`
    (hstar : ∀ p i, Detour M o i (pos p) → fl i (pos p) ∈ prot → s(p, priv (fl i (pos p))) ∈ H)
    -- the free horizontal edges between protected positions are links of `H`
    (hH : ∀ u ∈ prot, ∀ v ∈ prot, s(u, v) ∈ freeHor M o → s(priv u, priv v) ∈ H)
    (h1 : ∀ x ∈ region o j, ∃ i ∈ list1 M o x, fl i x ∈ prot)
    (h2 : ∀ x ∈ region o j, ∀ i, GoodPair M o i x → ∃ k ∈ list2 M o i x, line2 i x k ⊆ prot)
    (h3 : ∀ x ∈ region o j, ∀ i i', i ≠ i' → Detour M o i x → Detour M o i' x → fl i x ∈ prot →
      fl i' x ∈ prot → ∃ k ∈ list3 M o i i' x, line3 i i' x k ⊆ prot)
    (h4 : ∀ i ∈ hdirs o, (n : ℝ) ^ (-C) * regSize o ≤
      ((list4 M o j i).filter fun x => line4 i x ⊆ prot).card) :
    RelayHyp C 4 2 M o j pos H (relayA M o prot priv) := by
  classical
  have hpriv_ne : ∀ u ∈ prot, ∀ v ∈ prot, u ≠ v → priv u ≠ priv v := fun u hu v hv huv h =>
    huv (by rw [← hpriv u hu, ← hpriv v hv, h])
  have hadj : ∀ u ∈ prot, ∀ i, i ∈ hdirs o → fl i u ∈ prot → s(u, fl i u) ∈ freeE M →
      (edgeGraph H).Adj (priv u) (priv (fl i u)) := fun u hu i hi hv he => by
    rw [edgeGraph, fromEdgeSet_adj]
    exact ⟨hH u hu _ hv (mem_freeHor_mk.2 ⟨he, hi⟩),
      hpriv_ne u hu _ hv (RuskeySavage.flip_ne i u).symm⟩
  refine ⟨hpos, hfib, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hip⟩ := h1 x hx
    exact ⟨_, mem_relayA.2 ⟨i, mem_list1.1 hi, hip, rfl⟩⟩
  · intro p q hq
    obtain ⟨i, hi, hip, rfl⟩ := mem_relayA.1 hq
    exact hstar p i hi hip
  · intro x hx p hp q hq
    obtain ⟨i, hi, hip, rfl⟩ := mem_relayA.1 hp
    obtain ⟨i', hi', hip', rfl⟩ := mem_relayA.1 hq
    by_cases hne : i = i'
    · subst hne
      refine ⟨Walk.nil, by simp, fun r hr => ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hr
      rw [hr, hpriv _ hip, hammingDist_fl]
      norm_num
    · obtain ⟨k, hk, hkp⟩ := h3 x hx i i' hne hi hi' hip hip'
      obtain ⟨hkh, -, -, e1, e2, e3, e4⟩ := mem_list3.1 hk
      have p1 : fl k (fl i x) ∈ prot := hkp (by simp [line3])
      have p2 : fl k x ∈ prot := hkp (by simp [line3])
      have p3 : fl k (fl i' x) ∈ prot := hkp (by simp [line3])
      have a1 := hadj _ hip k hkh p1 e1
      have a4 := (hadj _ hip' k hkh p3 (by rw [Sym2.eq_swap]; exact e4)).symm
      have a2 : (edgeGraph H).Adj (priv (fl k (fl i x))) (priv (fl k x)) := by
        have := hadj _ p2 i hi.1 (by rw [fl_comm]; exact p1)
          (by rw [Sym2.eq_swap, fl_comm i k]; exact e2)
        rw [fl_comm i k] at this
        exact this.symm
      have a3 : (edgeGraph H).Adj (priv (fl k x)) (priv (fl k (fl i' x))) := by
        have := hadj _ p2 i' hi'.1 (by rw [fl_comm]; exact p3) (by rw [fl_comm i' k]; exact e3)
        rwa [fl_comm i' k] at this
      refine ⟨Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil))), by simp,
        fun r hr => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hpriv _ hip, hammingDist_fl]; norm_num
      · rw [hpriv _ p1]; exact hammingDist_fl_fl _ _ _
      · rw [hpriv _ p2, hammingDist_fl]; norm_num
      · rw [hpriv _ p3]; exact hammingDist_fl_fl _ _ _
      · rw [hpriv _ hip', hammingDist_fl]; norm_num
  · intro x hx i hg
    obtain ⟨k, hk, hkp⟩ := h2 x hx i hg
    obtain ⟨-, d1, d2, e⟩ := mem_list2.1 hk
    have p1 : fl k x ∈ prot := hkp (by simp [line2])
    have p2 : fl i (fl k x) ∈ prot := hkp (by simp [line2])
    refine ⟨priv (fl k x), mem_relayA.2 ⟨k, d1, p1, rfl⟩, priv (fl k (fl i x)),
      mem_relayA.2 ⟨k, d2, by rw [fl_comm]; exact p2, rfl⟩, ?_⟩
    rw [fl_comm k i]
    exact hH _ p1 _ p2 (mem_freeHor_mk.2 ⟨e, hg.1⟩)
  · intro i hi
    have h := h4 i hi
    unfold regSize at h
    push_cast at h
    refine h.trans ?_
    have hsub : ((list4 M o j i).filter fun x => line4 i x ⊆ prot) ⊆
        univ.filter fun x : V n => x ∈ region o j ∧ x i = false ∧
          ∃ p q, pos p = x ∧ pos q = fl i x ∧ s(p, q) ∈ H := by
      intro x hx
      obtain ⟨hx, hxp⟩ := mem_filter.1 hx
      obtain ⟨g1, g2, g3⟩ := mem_list4.1 hx
      have p1 : x ∈ prot := hxp (by simp [line4])
      have p2 : fl i x ∈ prot := hxp (by simp [line4])
      exact mem_filter.2 ⟨mem_univ _, g1, g2, priv x, priv (fl i x), hpriv _ p1, hpriv _ p2,
        hH _ p1 _ p2 (mem_freeHor_mk.2 ⟨g3, hi⟩)⟩
    have := card_le_card hsub
    convert (Nat.cast_le (α := ℝ)).2 this

/-- **The lemma on spectral gaps (ii)**: the gap from successful rows, exponent `C' = 2C + 7`,
threshold `n ≥ 20`. -/
theorem gap_of_rows {C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {pos : α → V n} {H : Finset (Sym2 α)} {prot : Finset (V n)} {priv : V n → α}
    (h : RelayHyp C 4 2 M o j pos H (relayA M o prot priv)) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C)
    (hn : 20 ≤ n) {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (hY : IsWeight R Y)
    (hlow : ∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Y e) {K : ℝ} (hK : ∀ v, wdeg Y v ≤ K) :
    HasGap Y ((n : ℝ) ^ (-(2 * C + 7)) / K) := by
  have h1 := gap_relay h hM hC (by norm_num) (by omega) (relay_threshold_four_two hn) hY hlow
    (fun _ _ => le_rfl) hK
  convert h1 using 3
  push_cast; ring

/-! ## Check: every position protected, all horizontal free edges -/

/-- The horizontal free edges of a region, as edges between its positions. -/
noncomputable def freeOn (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) :
    Finset (Sym2 {v // v ∈ region o j}) := by
  classical exact univ.filter fun e => e.map Subtype.val ∈ freeHor M o

lemma mem_freeOn {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {u v : {v // v ∈ region o j}} : s(u, v) ∈ freeOn M o j ↔ s(u.1, v.1) ∈ freeHor M o := by
  classical simp [freeOn]

/-- **Check for the relay lemma.** For `n ≥ 40` and every matching `M` of case (a) or (b), the hypotheses of
the relay lemma hold with one place per position, all horizontal free edges as links, `C = 2`, `l₀ = 4` and
`ρ₀ = 2`. -/
theorem exists_relayHyp (hn : 40 ≤ n) {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1)
    {o : Option (Fin n)} (hc : InCase M o) (j : Bool) :
    ∃ A : V n → Finset {v // v ∈ region o j},
      RelayHyp 2 4 2 M o j (fun p : {v // v ∈ region o j} => p.1) (freeOn M o j) A := by
  classical
  have hne : (region o j).Nonempty := by
    rw [← card_pos, card_region]; unfold regSize; positivity
  obtain ⟨x₀, hx₀⟩ := hne
  let priv : V n → {v // v ∈ region o j} := fun v => if hv : v ∈ region o j then ⟨v, hv⟩ else ⟨x₀, hx₀⟩
  have hpriv : ∀ v, ∀ hv : v ∈ region o j, priv v = ⟨v, hv⟩ := fun v hv => by simp only [priv, dif_pos hv]
  have hpr : ∀ v ∈ region o j, (priv v).1 = v := fun v hv => by rw [hpriv v hv]
  refine ⟨_, relayHyp_of_rows (prot := region o j) (priv := priv) (fun p => p.2) (fun x => ?_)
    hpr ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine (card_le_one.2 fun p hp q hq => Subtype.ext ?_).trans (by norm_num)
    rw [(mem_filter.1 hp).2, (mem_filter.1 hq).2]
  · intro p i hi hip
    rw [mem_freeOn, hpr _ hip]
    exact mem_freeHor_mk.2 ⟨hi.2.1, hi.1⟩
  · intro u hu v hv he
    rwa [mem_freeOn, hpr _ hu, hpr _ hv]
  · intro x hx
    have h := list1_large hM o hn x
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (list1 M o x).card)
    exact ⟨i, hi, (fl_mem_region (mem_list1.1 hi).1).2 hx⟩
  · intro x hx i hg
    have h := list2_large hM hn hg
    obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < (list2 M o i x).card)
    refine ⟨k, hk, fun z hz => ?_⟩
    have hk' : fl k x ∈ region o j := (fl_mem_region (mem_list2.1 hk).2.1.1).2 hx
    simp only [line2, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hk'
    · exact (fl_mem_region hg.1).2 hk'
  · intro x hx i i' _ hi hi' hip hip'
    have h := list3_large hM hn hi hi'
    obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < (list3 M o i i' x).card)
    refine ⟨k, hk, fun z hz => ?_⟩
    have hkh := (mem_list3.1 hk).1
    simp only [line3, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (fl_mem_region hkh).2 hip
    · exact (fl_mem_region hkh).2 hx
    · exact (fl_mem_region hkh).2 hip'
  · intro i hi
    have h := list4_large hM hc j hi
    have hall : (list4 M o j i).filter (fun x => line4 i x ⊆ region o j) = list4 M o j i := by
      refine filter_true_of_mem fun x hx z hz => ?_
      have hx' := (mem_list4.1 hx).1
      simp only [line4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx'
      · exact (fl_mem_region hi).2 hx'
    rw [hall]
    have h' : (regSize o : ℝ) ≤ 100 * (list4 M o j i).card := by exact_mod_cast h
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 100 := by
      rw [Real.rpow_neg (by linarith), show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 by
        exact_mod_cast Real.rpow_natCast (n : ℝ) 2, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    calc (n : ℝ) ^ (-(2 : ℝ)) * regSize o ≤ 1 / 100 * regSize o :=
          mul_le_mul_of_nonneg_right e (regSize_pos o).le
      _ ≤ _ := by linarith

end Combined.Proofs
