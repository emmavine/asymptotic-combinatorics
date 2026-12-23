module

public import RuskeySavage.Paths.Blocks.SpectralGap

@[expose] public section

/-!
# The crossing proposition: the spectral gap from rows, with at most some neighbours excluded from each relay set

`relayHyp_of_excluded` is `relayHyp_of_rows` where the relay set of `x` avoids the positions `y` with
`ex x y`. `gap_of_excluded` gives the gap of a weight on the positions, restricted to a region.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage
open Combined.Proofs

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- `A x`: places above the protected, non-excluded neighbours of `x`. -/
noncomputable def relayX (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (prot : Finset (V n))
    (ex : V n → V n → Prop) (priv : V n → α) (x : V n) : Finset α :=
  ((list1 M o x).filter fun i => fl i x ∈ prot ∧ ¬ ex x (fl i x)).image fun i => priv (fl i x)

lemma mem_relayX {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {prot : Finset (V n)}
    {ex : V n → V n → Prop} {priv : V n → α} {x : V n} {p : α} :
    p ∈ relayX M o prot ex priv x ↔
      ∃ i, Detour M o i x ∧ (fl i x ∈ prot ∧ ¬ ex x (fl i x)) ∧ priv (fl i x) = p := by
  classical
  unfold relayX
  simp only [mem_image, mem_filter, mem_list1, and_assoc]

/-- Successful rows, with exclusions, give the hypotheses of the relay lemma. -/
theorem relayHyp_of_excluded {C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {pos : α → V n} {H : Finset (Sym2 α)} {prot : Finset (V n)} {priv : V n → α}
    {ex : V n → V n → Prop}
    (hpos : ∀ p, pos p ∈ region o j) (hfib : ∀ x, (univ.filter fun p => pos p = x).card ≤ 2)
    (hpriv : ∀ v ∈ prot, pos (priv v) = v)
    -- a place at `x` is linked to the privileged places of the protected detour neighbors of `x`
    (hstar : ∀ p i, Detour M o i (pos p) → fl i (pos p) ∈ prot → ¬ ex (pos p) (fl i (pos p)) →
      s(p, priv (fl i (pos p))) ∈ H)
    -- the free horizontal edges between protected positions are links of `H`
    (hH : ∀ u ∈ prot, ∀ v ∈ prot, s(u, v) ∈ freeHor M o → s(priv u, priv v) ∈ H)
    (h1 : ∀ x ∈ region o j, ∃ i ∈ list1 M o x, fl i x ∈ prot ∧ ¬ ex x (fl i x))
    (h2 : ∀ x ∈ region o j, ∀ i, GoodPair M o i x → ∃ k ∈ list2 M o i x, line2 i x k ⊆ prot ∧
      ¬ ex x (fl k x) ∧ ¬ ex (fl i x) (fl k (fl i x)))
    (h3 : ∀ x ∈ region o j, ∀ i i', i ≠ i' → Detour M o i x → Detour M o i' x → fl i x ∈ prot →
      fl i' x ∈ prot → ∃ k ∈ list3 M o i i' x, line3 i i' x k ⊆ prot)
    (h4 : ∀ i ∈ hdirs o, (n : ℝ) ^ (-C) * regSize o ≤
      ((list4 M o j i).filter fun x => line4 i x ⊆ prot).card) :
    RelayHyp C 4 2 M o j pos H (relayX M o prot ex priv) := by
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
    exact ⟨_, mem_relayX.2 ⟨i, mem_list1.1 hi, hip, rfl⟩⟩
  · intro p q hq
    obtain ⟨i, hi, hip, rfl⟩ := mem_relayX.1 hq
    exact hstar p i hi hip.1 hip.2
  · intro x hx p hp q hq
    obtain ⟨i, hi, ⟨hip, -⟩, rfl⟩ := mem_relayX.1 hp
    obtain ⟨i', hi', ⟨hip', -⟩, rfl⟩ := mem_relayX.1 hq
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
    obtain ⟨k, hk, hkp, hx1, hx2⟩ := h2 x hx i hg
    obtain ⟨-, d1, d2, e⟩ := mem_list2.1 hk
    have p1 : fl k x ∈ prot := hkp (by simp [line2])
    have p2 : fl i (fl k x) ∈ prot := hkp (by simp [line2])
    refine ⟨priv (fl k x), mem_relayX.2 ⟨k, d1, ⟨p1, hx1⟩, rfl⟩, priv (fl k (fl i x)),
      mem_relayX.2 ⟨k, d2, ⟨by rw [fl_comm]; exact p2, hx2⟩, rfl⟩, ?_⟩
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

/-- `gap_of_rows` for a relay family given directly. -/
lemma gap_of_rows' {C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {pos : α → V n} {H : Finset (Sym2 α)} {A : V n → Finset α}
    (h : RelayHyp C 4 2 M o j pos H A) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C) (hn : 20 ≤ n)
    {Y : Sym2 α → ℝ} (hY : ∀ e, 0 ≤ Y e) (hlow : ∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Y e) {K : ℝ}
    (hK : ∀ v, wdeg Y v ≤ K) : HasGap Y ((n : ℝ) ^ (-(2 * C + 7)) / K) := by
  have h1 := gap_relay h hM hC (by norm_num) (by omega) (relay_threshold_four_two hn)
    (R := univ) (Y := Y) ⟨hY, fun e he => absurd (mem_univ e) he⟩ hlow (fun _ _ => le_rfl) hK
  convert h1 using 3
  push_cast; ring

/-- **Gap with exclusions.** `X` is a weight on the positions. -/
theorem gap_of_excluded (hn : 20 ≤ n) {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {C₀ : ℝ}
    (hM : ∀ v, deg M v ≤ 1) (hC₀ : 0 ≤ C₀) {X : Sym2 (V n) → ℝ} (hX : ∀ e, 0 ≤ X e)
    {act prot : Finset (V n)} {ex : V n → V n → Prop} (hact : ∀ u v, X s(u, v) ≠ 0 → u ∈ act)
    (hpa : prot ⊆ act)
    (hlow1 : ∀ u i, u ∈ act → Detour M o i u → fl i u ∈ prot → ¬ ex u (fl i u) →
      (n : ℝ) ^ (-C₀) ≤ X s(u, fl i u))
    (hlow2 : ∀ u ∈ prot, ∀ v ∈ prot, s(u, v) ∈ freeHor M o → (n : ℝ) ^ (-C₀) ≤ X s(u, v))
    (hdeg : ∀ v, wdeg X v ≤ 4) (j : Bool)
    (h1 : ∀ x, ∃ i ∈ list1 M o x, fl i x ∈ prot ∧ ¬ ex x (fl i x))
    (h2 : ∀ x i, GoodPair M o i x → ∃ k ∈ list2 M o i x, line2 i x k ⊆ prot ∧
      ¬ ex x (fl k x) ∧ ¬ ex (fl i x) (fl k (fl i x)))
    (h3 : ∀ x i i', i ≠ i' → Detour M o i x → Detour M o i' x → ∃ k ∈ list3 M o i i' x,
      line3 i i' x k ⊆ prot)
    (h4 : ∀ j, ∀ i ∈ hdirs o, (n : ℝ) ^ (-C₀) * regSize o ≤
      ((list4 M o j i).filter fun x => line4 i x ⊆ prot).card) :
    HasGap (restrictTo X (region o j)) ((n : ℝ) ^ (-(2 * C₀ + 7)) / 4) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hZact : ∀ u v, X s(u, v) ≠ 0 → u ∈ act ∧ v ∈ act := fun u v h =>
    ⟨hact u v h, hact v u (by rwa [Sym2.eq_swap])⟩
  refine Pl.gap_of_subtype (P := fun v => v ∈ region o j ∧ v ∈ act) (fun u v h => ?_) ?_
  · rw [restrictTo_mk] at h
    split_ifs at h with h1
    · exact ⟨⟨h1.1, (hZact u v h).1⟩, h1.2, (hZact u v h).2⟩
    · exact absurd rfl h
  set β := {v : V n // v ∈ region o j ∧ v ∈ act} with hβ
  have hXe : (fun e : Sym2 β => restrictTo X (region o j) (e.map Subtype.val)) =
      fun e : Sym2 β => X (e.map Subtype.val) := by
    funext e
    induction e using Sym2.ind with
    | h p q =>
      change restrictTo X (region o j) s(p.1, q.1) = X s(p.1, q.1)
      rw [restrictTo_mk, if_pos ⟨p.2.1, q.2.1⟩]
  rw [hXe]
  set X' : Sym2 β → ℝ := fun e => X (e.map Subtype.val) with hX'
  have hX'mk : ∀ p q : β, X' s(p, q) = X s(p.1, q.1) := fun _ _ => rfl
  set prot' := prot.filter fun v => v ∈ region o j with hprot
  have hpr : ∀ v ∈ prot', v ∈ region o j ∧ v ∈ act := fun v hv =>
    ⟨(mem_filter.1 hv).2, hpa (mem_filter.1 hv).1⟩
  have hne : (region o j).Nonempty := by
    rw [← card_pos, card_region]; unfold regSize; positivity
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₁, hi₁, hiU, -⟩ := h1 x₀
  have hy₀ : fl i₁ x₀ ∈ prot' :=
    mem_filter.2 ⟨hiU, (fl_mem_region (mem_list1.1 hi₁).1).2 hx₀⟩
  let priv : V n → β := fun v => if hv : v ∈ region o j ∧ v ∈ act then ⟨v, hv⟩ else ⟨_, hpr _ hy₀⟩
  have hpriv : ∀ v ∈ prot', (priv v).1 = v := fun v hv => by simp only [priv, dif_pos (hpr v hv)]
  set H : Finset (Sym2 β) := univ.filter fun e => (n : ℝ) ^ (-C₀) ≤ X' e with hH
  have hR := relayHyp_of_excluded (C := C₀) (M := M) (o := o) (j := j) (pos := fun p : β => p.1) (H := H)
    (prot := prot') (priv := priv) (ex := ex) (fun p => p.2.1)
    (fun x => (card_le_one.2 fun p hp q hq => Subtype.ext (by
      rw [(mem_filter.1 hp).2, (mem_filter.1 hq).2])).trans (by norm_num)) hpriv
    (fun p i hi hip hex => mem_filter.2 ⟨mem_univ _, by
      rw [hX'mk, hpriv _ hip]; exact hlow1 _ _ p.2.2 hi (mem_filter.1 hip).1 hex⟩)
    (fun u hu v hv he => mem_filter.2 ⟨mem_univ _, by
      rw [hX'mk, hpriv _ hu, hpriv _ hv]
      exact hlow2 _ (mem_filter.1 hu).1 _ (mem_filter.1 hv).1 he⟩)
    (fun x hx => by
      obtain ⟨i, hi, hiU, hex⟩ := h1 x
      exact ⟨i, hi, mem_filter.2 ⟨hiU, (fl_mem_region (mem_list1.1 hi).1).2 hx⟩, hex⟩)
    (fun x hx i hg => by
      obtain ⟨k, hk, hsub, e1, e2⟩ := h2 x i hg
      have h4 : fl k x ∈ region o j := (fl_mem_region (mem_list2.1 hk).2.1.1).2 hx
      refine ⟨k, hk, fun z hz => ?_, e1, e2⟩
      have hz' := hsub hz
      simp only [line2, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hz', h4⟩
      · exact mem_filter.2 ⟨hz', (fl_mem_region hg.1).2 h4⟩)
    (fun x hx i i' hne hi hi' _ _ => by
      obtain ⟨k, hk, hsub⟩ := h3 x i i' hne hi hi'
      have hkh := (mem_list3.1 hk).1
      refine ⟨k, hk, fun z hz => ?_⟩
      have hz' := hsub hz
      simp only [line3, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.2 ⟨hz', (fl_mem_region hkh).2 ((fl_mem_region hi.1).2 hx)⟩
      · exact mem_filter.2 ⟨hz', (fl_mem_region hkh).2 hx⟩
      · exact mem_filter.2 ⟨hz', (fl_mem_region hkh).2 ((fl_mem_region hi'.1).2 hx)⟩)
    (fun i hi => by
      refine (h4 j i hi).trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
      obtain ⟨g1, g2⟩ := mem_filter.1 hx
      have g3 := (mem_list4.1 g1).1
      refine mem_filter.2 ⟨g1, fun z hz => ?_⟩
      have hz' := g2 hz
      simp only [line4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hz', g3⟩
      · exact mem_filter.2 ⟨hz', (fl_mem_region hi).2 g3⟩)
  refine gap_of_rows' hR hM hC₀ hn (Y := X') (fun e => hX _) (fun e he => (mem_filter.1 he).2) fun p => ?_
  calc wdeg X' p = wdeg (restrictTo X (region o j)) p.1 := by
        rw [← hXe]
        exact Pl.sum_subtype_of_zero (P := fun v => v ∈ region o j ∧ v ∈ act)
          (f := fun v => restrictTo X (region o j) s(p.1, v)) fun v hv => by
            rw [restrictTo_mk]
            split_ifs with h1
            · by_contra hne
              exact hv ⟨h1.2, (hZact _ _ hne).2⟩
            · rfl
    _ ≤ wdeg X p.1 := sum_le_sum fun u _ => by
        rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hX _]
    _ ≤ 4 := hdeg _

end Combined.Proofs.Cr
