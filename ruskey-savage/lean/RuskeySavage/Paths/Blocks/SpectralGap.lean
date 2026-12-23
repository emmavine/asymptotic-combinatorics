module

public import RuskeySavage.Tools.RelayFromLists
public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# The proposition on paths and their ends, the spectral gap given by the marks

`gap_of_marks`: a weight that puts at least `n^{-C₀}` on every free edge between an active position and a marked
one has a polynomial spectral gap in each region. This is the relay lemma with one place per active position, the
marked positions being protected.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage

/-! ## Restriction to a subtype -/

section Subtype

variable {α : Type*} [Fintype α] [DecidableEq α] {P : α → Prop} [DecidablePred P]

lemma sum_subtype_of_zero {f : α → ℝ} (h : ∀ v, ¬ P v → f v = 0) : ∑ p : {v // P v}, f p.1 = ∑ v, f v := by
  rw [← Finset.sum_subtype (univ.filter P) (by simp) f, sum_filter]
  exact sum_congr rfl fun v _ => by
    split_ifs with hv
    · rfl
    · exact (h v hv).symm

/-- A gap on the positions that carry the weight is a gap on all positions. -/
lemma gap_of_subtype {X : Sym2 α → ℝ} (hX : ∀ u v, X s(u, v) ≠ 0 → P u ∧ P v) {c : ℝ}
    (hg : HasGap (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) c) : HasGap X c := by
  intro g
  obtain ⟨a, ha⟩ := hg fun p => g p.1
  refine ⟨a, ?_⟩
  have h0 : ∀ u v, ¬ P u → X s(u, v) = 0 := fun u v hu => by
    by_contra hne; exact hu (hX u v hne).1
  have h0' : ∀ u v, ¬ P v → X s(u, v) = 0 := fun u v hv => by
    by_contra hne; exact hv (hX u v hne).2
  have hd : ∀ p : {v // P v}, wdeg (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) p = wdeg X p.1 :=
    fun p => sum_subtype_of_zero (f := fun v => X s(p.1, v)) fun v hv => h0' _ v hv
  have h1 : ∑ p : {v // P v}, wdeg (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) p *
      (g p.1 - a) ^ 2 = ∑ v, wdeg X v * (g v - a) ^ 2 := by
    simp only [hd]
    exact sum_subtype_of_zero (f := fun v => wdeg X v * (g v - a) ^ 2) fun v hv => by
      rw [show wdeg X v = 0 from sum_eq_zero fun u _ => h0 v u hv, zero_mul]
  have h2 : energy (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) (fun p => g p.1) = energy X g := by
    have h3 := two_mul_energy (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) fun p => g p.1
    have h4 := two_mul_energy X g
    have h5 : ∑ p : {v // P v}, ∑ q : {v // P v}, X s(p.1, q.1) * (g p.1 - g q.1) ^ 2 =
        ∑ u, ∑ v, X s(u, v) * (g u - g v) ^ 2 := by
      rw [← sum_subtype_of_zero (P := P) (f := fun u => ∑ v, X s(u, v) * (g u - g v) ^ 2) fun u hu =>
        sum_eq_zero fun v _ => by rw [h0 u v hu, zero_mul]]
      exact sum_congr rfl fun p _ =>
        sum_subtype_of_zero (f := fun v => X s(p.1, v) * (g p.1 - g v) ^ 2) fun v hv => by
          rw [h0' _ v hv, zero_mul]
    have h6 : ∑ p : {v // P v}, ∑ q : {v // P v},
        (fun e : Sym2 {v // P v} => X (e.map Subtype.val)) s(p, q) * (g p.1 - g q.1) ^ 2 =
        ∑ p : {v // P v}, ∑ q : {v // P v}, X s(p.1, q.1) * (g p.1 - g q.1) ^ 2 := rfl
    rw [h6, h5, h4] at h3
    linarith
  rw [← h1, ← h2]; exact ha

end Subtype

variable {n : ℕ}

/-- **Gap from the marks.** -/
theorem gap_of_marks (hn : 40 ≤ n) {M F : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {K : Finset (V n × Fin n)} {c C₀ : ℝ} (hM : ∀ v, deg M v ≤ 1) (hc : 0 < c)
    (hMk : Marks c M o (marked M F) K) (hC₀ : 0 ≤ C₀)
    (hcn : (n : ℝ) ^ (-C₀) ≤ c * (n : ℝ) ^ (-(1 / 5) : ℝ)) {Z : Sym2 (V n) → ℝ}
    (hZ : IsWeight (freeE M) Z) {act : Finset (V n)} (hact : ∀ u v, Z s(u, v) ≠ 0 → u ∈ act)
    (hmact : marked M F ⊆ act)
    (hlow : ∀ u v, s(u, v) ∈ freeE M → u ∈ act → v ∈ marked M F → (n : ℝ) ^ (-C₀) ≤ Z s(u, v))
    (hdeg : ∀ v, wdeg Z v ≤ 4) (j : Bool) :
    HasGap (restrictTo Z (region o j)) ((n : ℝ) ^ (-(2 * C₀ + 7)) / 4) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set U := marked M F with hU
  have hZact : ∀ u v, Z s(u, v) ≠ 0 → u ∈ act ∧ v ∈ act := fun u v h =>
    ⟨hact u v h, hact v u (by rwa [Sym2.eq_swap])⟩
  refine gap_of_subtype (P := fun v => v ∈ region o j ∧ v ∈ act) (fun u v h => ?_) ?_
  · rw [restrictTo_mk] at h
    split_ifs at h with h1
    · exact ⟨⟨h1.1, (hZact u v h).1⟩, h1.2, (hZact u v h).2⟩
    · exact absurd rfl h
  -- the weight on the active positions of the region
  set α := {v : V n // v ∈ region o j ∧ v ∈ act} with hα
  have hXe : (fun e : Sym2 α => restrictTo Z (region o j) (e.map Subtype.val)) =
      fun e : Sym2 α => Z (e.map Subtype.val) := by
    funext e
    induction e using Sym2.ind with
    | h p q =>
      change restrictTo Z (region o j) s(p.1, q.1) = Z s(p.1, q.1)
      rw [restrictTo_mk, if_pos ⟨p.2.1, q.2.1⟩]
  rw [hXe]
  set Z' : Sym2 α → ℝ := fun e => Z (e.map Subtype.val) with hZ'
  have hZ'mk : ∀ p q : α, Z' s(p, q) = Z s(p.1, q.1) := fun _ _ => rfl
  -- successful rows
  have hpow : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hn0 r
  have hex : ∀ {T : Finset (Fin n)}, c * (n : ℝ) ^ (7 / 10 : ℝ) ≤ T.card → ∃ i, i ∈ T := fun {T} h => by
    have h1 : (0 : ℝ) < T.card := lt_of_lt_of_le (mul_pos hc (hpow _)) h
    exact card_pos.1 (by exact_mod_cast h1)
  set prot := U.filter fun v => v ∈ region o j with hprot
  have hpr : ∀ v ∈ prot, v ∈ region o j ∧ v ∈ act := fun v hv =>
    ⟨(mem_filter.1 hv).2, hmact (mem_filter.1 hv).1⟩
  have hne : (region o j).Nonempty := by
    rw [← card_pos, card_region]; unfold regSize; positivity
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₁, hi₁⟩ := hex (hMk.l1 x₀)
  obtain ⟨hi₁, hiU⟩ := mem_filter.1 hi₁
  have hy₀ : fl i₁ x₀ ∈ prot :=
    mem_filter.2 ⟨hiU, (fl_mem_region (mem_list1.1 hi₁).1).2 hx₀⟩
  let priv : V n → α := fun v => if hv : v ∈ region o j ∧ v ∈ act then ⟨v, hv⟩ else ⟨_, hpr _ hy₀⟩
  have hpriv : ∀ v ∈ prot, (priv v).1 = v := fun v hv => by simp only [priv, dif_pos (hpr v hv)]
  set H : Finset (Sym2 α) := univ.filter fun e => (n : ℝ) ^ (-C₀) ≤ Z' e with hH
  have hR := relayHyp_of_rows (C := C₀) (M := M) (o := o) (j := j) (pos := fun p : α => p.1) (H := H)
    (prot := prot) (priv := priv) (fun p => p.2.1) (fun x => (card_le_one.2 fun p hp q hq => Subtype.ext (by
      rw [(mem_filter.1 hp).2, (mem_filter.1 hq).2])).trans (by norm_num)) hpriv
    (fun p i hi hip => mem_filter.2 ⟨mem_univ _, by
      rw [hZ'mk, hpriv _ hip]; exact hlow _ _ hi.2.1 p.2.2 (mem_filter.1 hip).1⟩)
    (fun u hu v hv he => mem_filter.2 ⟨mem_univ _, by
      rw [hZ'mk, hpriv _ hu, hpriv _ hv]
      exact hlow _ _ (mem_filter.1 he).1 (hpr u hu).2 (mem_filter.1 hv).1⟩)
    (fun x hx => by
      obtain ⟨i, hi⟩ := hex (hMk.l1 x)
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      exact ⟨i, h1, mem_filter.2 ⟨h2, (fl_mem_region (mem_list1.1 h1).1).2 hx⟩⟩)
    (fun x hx i hg => by
      obtain ⟨k, hk⟩ := hex (hMk.l2 i x hg)
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hk
      have h4 : fl k x ∈ region o j := (fl_mem_region (mem_list2.1 h1).2.1.1).2 hx
      refine ⟨k, h1, fun z hz => ?_⟩
      simp only [line2, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨h2, h4⟩
      · exact mem_filter.2 ⟨h3, (fl_mem_region hg.1).2 h4⟩)
    (fun x hx i i' hne hi hi' _ _ => by
      obtain ⟨k, hk⟩ := hex (hMk.l3 x i i' hne hi hi')
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hk
      have hkh := (mem_list3.1 h1).1
      refine ⟨k, h1, fun z hz => ?_⟩
      simp only [line3, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h2, (fl_mem_region hkh).2 ((fl_mem_region hi.1).2 hx)⟩
      · exact mem_filter.2 ⟨h3, (fl_mem_region hkh).2 hx⟩
      · exact mem_filter.2 ⟨h4, (fl_mem_region hkh).2 ((fl_mem_region hi'.1).2 hx)⟩)
    (fun i hi => by
      calc (n : ℝ) ^ (-C₀) * regSize o ≤ c * (n : ℝ) ^ (-(1 / 5) : ℝ) * regSize o :=
            mul_le_mul_of_nonneg_right hcn (Nat.cast_nonneg _)
        _ = c * regSize o * (n : ℝ) ^ (-(1 / 5) : ℝ) := by ring
        _ ≤ _ := hMk.l4 j i hi
        _ ≤ _ := by
            refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
            obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
            have h4 := (mem_list4.1 h1).1
            refine mem_filter.2 ⟨h1, fun z hz => ?_⟩
            simp only [line4, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.2 ⟨h2, h4⟩
            · exact mem_filter.2 ⟨h3, (fl_mem_region hi).2 h4⟩)
  refine gap_of_rows hR hM hC₀ (by omega) (R := univ) (Y := Z') ⟨fun e => hZ.nonneg _, fun e he =>
    absurd (mem_univ e) he⟩ (fun e he => (mem_filter.1 he).2) fun p => ?_
  calc wdeg Z' p = wdeg (restrictTo Z (region o j)) p.1 := by
        rw [← hXe]
        exact sum_subtype_of_zero (P := fun v => v ∈ region o j ∧ v ∈ act)
          (f := fun v => restrictTo Z (region o j) s(p.1, v)) fun v hv => by
            rw [restrictTo_mk]
            split_ifs with h1
            · by_contra hne
              exact hv ⟨h1.2, (hZact _ _ hne).2⟩
            · rfl
    _ ≤ wdeg Z p.1 := sum_le_sum fun u _ => by
        rw [restrictTo_mk]; split_ifs <;> [exact le_rfl; exact hZ.nonneg _]
    _ ≤ 4 := hdeg _

end Combined.Proofs.Pl
