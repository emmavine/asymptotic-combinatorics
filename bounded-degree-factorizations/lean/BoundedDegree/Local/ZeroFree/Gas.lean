module

public import Mathlib

@[expose] public section

/-!
# Hard-core polymer gases: no zero and analytic logarithm (Lemma I.9 of the article)

`gas w C` is the sum, over all families of pairwise disjoint nonempty subsets of `C`, of the products of the
weights. If `∑_{B ∋ x} ‖w B‖ 2^{|B|} ≤ 1/10` at every point, then `gas w C ≠ 0`, the ratio obtained by adding one
point is within `1/20` of `1`, and `gas w C` has a logarithm of modulus at most `|C|/10`, holomorphic in any
parameter in which the weights are.
-/

namespace BoundedDegree.Local

open Finset Complex
open scoped Classical

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- The families of pairwise disjoint nonempty subsets of `C`. -/
noncomputable def families (C : Finset α) : Finset (Finset (Finset α)) :=
  (C.powerset.erase ∅).powerset.filter fun P => (P : Set (Finset α)).PairwiseDisjoint id

/-- The partition function of the hard-core gas. -/
def gas (w : Finset α → ℂ) (C : Finset α) : ℂ := ∑ P ∈ families C, ∏ B ∈ P, w B

lemma mem_families {C : Finset α} {P : Finset (Finset α)} :
    P ∈ families C ↔ (∀ B ∈ P, B ≠ ∅ ∧ B ⊆ C) ∧ (P : Set (Finset α)).PairwiseDisjoint id := by
  unfold families
  rw [mem_filter, mem_powerset]
  refine and_congr_left' ⟨fun h B hB => ?_, fun h B hB => ?_⟩
  · have := h hB
    rw [mem_erase, mem_powerset] at this
    exact this
  · rw [mem_erase, mem_powerset]; exact h B hB

@[simp] lemma gas_empty (w : Finset α → ℂ) : gas w ∅ = 1 := by
  have h : families (∅ : Finset α) = {∅} := by
    ext P
    rw [mem_families, mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      refine eq_empty_of_forall_notMem fun B hB => ?_
      obtain ⟨h1, h2⟩ := h B hB
      exact h1 (subset_empty.mp h2)
    · rintro rfl; simp
  simp [gas, h]

/-- Either `a` is uncovered, or it lies in exactly one set of the family. -/
lemma gas_recursion (w : Finset α → ℂ) {C : Finset α} {a : α} (ha : a ∈ C) :
    gas w C = gas w (C.erase a) + ∑ B ∈ C.powerset.filter (fun B => a ∈ B), w B * gas w (C \ B) := by
  unfold gas
  rw [← sum_filter_add_sum_filter_not (families C) (fun P => ∀ B ∈ P, a ∉ B)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext P
    rw [mem_filter, mem_families, mem_families]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun B hB => ⟨(h1 B hB).1, subset_erase.mpr ⟨(h1 B hB).2, h3 B hB⟩⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun B hB => ⟨(h1 B hB).1, (subset_erase.mp (h1 B hB).2).1⟩, h2⟩,
        fun B hB => (subset_erase.mp (h1 B hB).2).2⟩
  · simp only [mul_sum]
    rw [sum_sigma']
    refine (sum_bij (fun (x : Σ _ : Finset α, Finset (Finset α)) _ => insert x.1 x.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨B, P⟩ h
      rw [mem_sigma, mem_filter, mem_powerset, mem_families] at h
      obtain ⟨⟨hBC, haB⟩, h1, h2⟩ := h
      rw [mem_filter, mem_families]
      refine ⟨⟨fun B' hB' => ?_, ?_⟩, fun h => h B (mem_insert_self _ _) haB⟩
      · rcases mem_insert.mp hB' with rfl | hB'
        · exact ⟨ne_empty_of_mem haB, hBC⟩
        · exact ⟨(h1 B' hB').1, (h1 B' hB').2.trans sdiff_subset⟩
      · rw [coe_insert]
        refine h2.insert fun B' hB' _ => ?_
        exact disjoint_of_subset_right (h1 B' hB').2 disjoint_sdiff
    · rintro ⟨B, P⟩ h ⟨B', P'⟩ h' e
      rw [mem_sigma, mem_filter, mem_powerset, mem_families] at h h'
      simp only at e
      have key : ∀ (D : Finset α) (Q : Finset (Finset α)), a ∈ D → (∀ E ∈ Q, E ≠ ∅ ∧ E ⊆ C \ D) →
          ∀ E ∈ Q, a ∉ E := fun D Q haD h E hE haE => (mem_sdiff.mp ((h E hE).2 haE)).2 haD
      have hB : B = B' := by
        have : B ∈ insert B' P' := e ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h0 | h0
        · exact h0
        · exact absurd h.1.2 (key B' P' h'.1.2 h'.2.1 B h0)
      subst hB
      have hn : ∀ (Q : Finset (Finset α)), (∀ E ∈ Q, E ≠ ∅ ∧ E ⊆ C \ B) → B ∉ Q :=
        fun Q hQ hBQ => key B Q h.1.2 hQ B hBQ h.1.2
      have : P = P' := by
        rw [← erase_insert (hn P h.2.1), e, erase_insert (hn P' h'.2.1)]
      subst this; rfl
    · intro P hP
      rw [mem_filter, mem_families] at hP
      obtain ⟨⟨h1, h2⟩, h3⟩ := hP
      push Not at h3
      obtain ⟨B, hB, haB⟩ := h3
      refine ⟨⟨B, P.erase B⟩, ?_, insert_erase hB⟩
      rw [mem_sigma, mem_filter, mem_powerset, mem_families]
      refine ⟨⟨(h1 B hB).2, haB⟩, fun E hE => ?_, h2.subset (by simp)⟩
      obtain ⟨hne, hE⟩ := mem_erase.mp hE
      refine ⟨(h1 E hE).1, subset_sdiff.mpr ⟨(h1 E hE).2, ?_⟩⟩
      exact h2 hE hB hne
    · rintro ⟨B, P⟩ h
      rw [mem_sigma, mem_filter, mem_powerset, mem_families] at h
      have : B ∉ P := fun hBP => (mem_sdiff.mp ((h.2.1 B hBP).2 h.1.2)).2 h.1.2
      rw [prod_insert this]

/-- The convergence condition on the weights. -/
def Small (w : Finset α → ℂ) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∑ B ∈ C.powerset.filter (fun B => x ∈ B), ‖w B‖ * 2 ^ B.card ≤ 1 / 10

/-- Removing points one at a time costs at most a factor `2` each. -/
private lemma norm_gas_sdiff_le {w : Finset α → ℂ} {D : Finset α}
    (h : ∀ E ⊆ D, ∀ x ∈ E, ‖gas w (E.erase x)‖ ≤ 2 * ‖gas w E‖) :
    ∀ T ⊆ D, ‖gas w (D \ T)‖ ≤ 2 ^ T.card * ‖gas w D‖ := by
  intro T
  induction T using Finset.induction with
  | empty => intro _; simp
  | insert x T hx ih =>
    intro hT
    have hTD : T ⊆ D := (subset_insert _ _).trans hT
    have hxD : x ∈ D \ T := mem_sdiff.mpr ⟨hT (mem_insert_self _ _), hx⟩
    rw [sdiff_insert, card_insert_of_notMem hx, pow_succ]
    refine (h _ sdiff_subset x hxD).trans ?_
    calc 2 * ‖gas w (D \ T)‖ ≤ 2 * (2 ^ T.card * ‖gas w D‖) := by
          exact mul_le_mul_of_nonneg_left (ih hTD) (by norm_num)
      _ = _ := by ring

theorem gas_ratio (w : Finset α → ℂ) (C : Finset α) (hw : Small w C) :
    ∀ D ⊆ C, gas w D ≠ 0 ∧ ∀ a ∈ D, ‖gas w D / gas w (D.erase a) - 1‖ ≤ 1 / 20 ∧
      ‖gas w (D.erase a)‖ ≤ 2 * ‖gas w D‖ := by
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
    intro hD
    have step : ∀ a ∈ D, gas w D ≠ 0 ∧ ‖gas w D / gas w (D.erase a) - 1‖ ≤ 1 / 20 ∧
        ‖gas w (D.erase a)‖ ≤ 2 * ‖gas w D‖ := by
      intro a ha
      set D' := D.erase a with hD'
      have hD'D : D' ⊂ D := erase_ssubset ha
      have h0 : gas w D' ≠ 0 := (ih D' hD'D (hD'D.subset.trans hD)).1
      have hpos : 0 < ‖gas w D'‖ := norm_pos_iff.mpr h0
      have hhalf : ∀ E ⊆ D', ∀ x ∈ E, ‖gas w (E.erase x)‖ ≤ 2 * ‖gas w E‖ := by
        intro E hE x hx
        have hED : E ⊂ D := lt_of_le_of_lt hE hD'D
        exact ((ih E hED (hED.subset.trans hD)).2 x hx).2
      have hsum : ‖∑ B ∈ D.powerset.filter (fun B => a ∈ B), w B * gas w (D \ B)‖
          ≤ 1 / 20 * ‖gas w D'‖ := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ B ∈ D.powerset.filter (fun B => a ∈ B),
            ‖w B * gas w (D \ B)‖ ≤ (‖w B‖ * 2 ^ B.card) * (‖gas w D'‖ / 2) := by
          intro B hB
          rw [mem_filter, mem_powerset] at hB
          have e : D \ B = D' \ (B.erase a) := by
            ext x; simp only [hD', mem_sdiff, mem_erase]; grind
          have hsub : B.erase a ⊆ D' := fun x hx => by
            rw [mem_erase] at hx; exact mem_erase.mpr ⟨hx.1, hB.1 hx.2⟩
          have hc : B.card = (B.erase a).card + 1 := by
            rw [card_erase_of_mem hB.2]
            have : 0 < B.card := card_pos.mpr ⟨a, hB.2⟩
            omega
          rw [norm_mul, e, hc, pow_succ]
          refine (mul_le_mul_of_nonneg_left (norm_gas_sdiff_le hhalf _ hsub) (norm_nonneg _)).trans
            (le_of_eq (by ring))
        refine (sum_le_sum hterm).trans ?_
        rw [← sum_mul]
        have hsm : ∑ B ∈ D.powerset.filter (fun B => a ∈ B), ‖w B‖ * 2 ^ B.card ≤ 1 / 10 := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
            (hw a (hD ha))
          exact filter_subset_filter _ (powerset_mono.mpr hD)
        refine (mul_le_mul_of_nonneg_right hsm (by positivity)).trans (le_of_eq (by ring))
      have hrec := gas_recursion w ha
      rw [← hD'] at hrec
      have hge : ‖gas w D'‖ ≤ 2 * ‖gas w D‖ := by
        have h1 : ‖gas w D'‖ ≤ ‖gas w D‖ +
            ‖∑ B ∈ D.powerset.filter (fun B => a ∈ B), w B * gas w (D \ B)‖ := by
          have h2 := norm_sub_le (gas w D)
            (∑ B ∈ D.powerset.filter (fun B => a ∈ B), w B * gas w (D \ B))
          have h3 : gas w D - ∑ B ∈ D.powerset.filter (fun B => a ∈ B), w B * gas w (D \ B)
              = gas w D' := by rw [hrec]; ring
          rwa [h3] at h2
        linarith [norm_nonneg (gas w D)]
      refine ⟨?_, ?_, hge⟩
      · intro h
        rw [h, norm_zero] at hge
        linarith
      · have : gas w D / gas w D' - 1 =
            (∑ B ∈ D.powerset.filter (fun B => a ∈ B), w B * gas w (D \ B)) / gas w D' := by
          rw [hrec]; field_simp; ring
        rw [this, norm_div, div_le_iff₀ hpos]
        exact hsum
    refine ⟨?_, fun a ha => (step a ha).2⟩
    rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · exact (step a ha).1

theorem gas_ne_zero {w : Finset α → ℂ} {C : Finset α} (hw : Small w C) : gas w C ≠ 0 :=
  (gas_ratio w C hw C Subset.rfl).1

/-- The sum of the principal logarithms of the successive ratios along an enumeration. -/
noncomputable def logGas (w : Finset α → ℂ) : List α → ℂ
  | [] => 0
  | a :: l => logGas w l + Complex.log (gas w (insert a l.toFinset) / gas w l.toFinset)

private lemma ratio_bound {w : Finset α → ℂ} {C : Finset α} (hw : Small w C) {a : α} {l : List α}
    (hn : (a :: l).Nodup) (hC : (a :: l).toFinset ⊆ C) :
    ‖gas w (insert a l.toFinset) / gas w l.toFinset - 1‖ ≤ 1 / 20 := by
  rw [List.toFinset_cons] at hC
  have ha : a ∉ l.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.mp hn).1
  have := ((gas_ratio w C hw _ hC).2 a (mem_insert_self _ _)).1
  rwa [erase_insert ha] at this

theorem logGas_spec {w : Finset α → ℂ} {C : Finset α} (hw : Small w C) :
    ∀ l : List α, l.Nodup → l.toFinset ⊆ C →
      Complex.exp (logGas w l) = gas w l.toFinset ∧ ‖logGas w l‖ ≤ (l.length : ℝ) / 10 := by
  intro l
  induction l with
  | nil => intro _ _; simp [logGas]
  | cons a l ih =>
    intro hn hC
    have hl : l.toFinset ⊆ C := fun x hx => hC (by rw [List.toFinset_cons]; exact mem_insert_of_mem hx)
    obtain ⟨h1, h2⟩ := ih (List.nodup_cons.mp hn).2 hl
    have hr := ratio_bound hw hn hC
    have hne : gas w (insert a l.toFinset) / gas w l.toFinset ≠ 0 := by
      intro h
      rw [h] at hr
      norm_num at hr
    constructor
    · rw [logGas, Complex.exp_add, h1, Complex.exp_log hne, List.toFinset_cons,
        mul_div_cancel₀ _ (gas_ne_zero (fun x hx => le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (powerset_mono.mpr hl)) fun _ _ _ => by positivity) (hw x (hl hx))))]
    · have hlog : ‖Complex.log (gas w (insert a l.toFinset) / gas w l.toFinset)‖ ≤ 1 / 10 := by
        have := Complex.norm_log_one_add_half_le_self
          (z := gas w (insert a l.toFinset) / gas w l.toFinset - 1) (hr.trans (by norm_num))
        rw [show (1 : ℂ) + (gas w (insert a l.toFinset) / gas w l.toFinset - 1)
          = gas w (insert a l.toFinset) / gas w l.toFinset by ring] at this
        linarith
      rw [logGas, List.length_cons]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith

/-- Lemma I.9: the logarithm is holomorphic in the parameters. -/
theorem differentiableOn_logGas {w : ℂ → Finset α → ℂ} {C : Finset α} {U : Set ℂ}
    (hd : ∀ B, DifferentiableOn ℂ (fun z => w z B) U) (hw : ∀ z ∈ U, Small (w z) C) :
    ∀ l : List α, l.Nodup → l.toFinset ⊆ C → DifferentiableOn ℂ (fun z => logGas (w z) l) U := by
  have hg : ∀ D : Finset α, DifferentiableOn ℂ (fun z => gas (w z) D) U := by
    intro D
    unfold gas
    exact DifferentiableOn.fun_sum fun P _ => DifferentiableOn.fun_finsetProd fun B _ => hd B
  intro l
  induction l with
  | nil => intro _ _; exact differentiableOn_const _
  | cons a l ih =>
    intro hn hC
    have hl : l.toFinset ⊆ C := fun x hx => hC (by rw [List.toFinset_cons]; exact mem_insert_of_mem hx)
    refine (ih (List.nodup_cons.mp hn).2 hl).add (DifferentiableOn.clog ?_ fun z hz => ?_)
    · refine (hg _).div (hg _) fun z hz => ?_
      exact ((gas_ratio (w z) C (hw z hz)) _ hl).1
    · have hr := ratio_bound (hw z hz) hn hC
      refine Or.inl ?_
      have := (Complex.abs_re_le_norm (gas (w z) (insert a l.toFinset) / gas (w z) l.toFinset - 1)).trans hr
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith [this.1]

end

end BoundedDegree.Local
