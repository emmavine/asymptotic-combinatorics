module

public import Ruskey.LinSys
public import Ruskey.TwoCases
public import Ruskey.Paths
public import ArcMarginals.Realization.Theorem

/-!
# Hamiltonian cycles and paths, and a law on the Hamiltonian cycles
-/

@[expose] public section

namespace Ruskey

open Finset Realization Filter Topology

section Aux

variable {α : Type} [Fintype α] [PartialOrder α]

local notation "n" => Fintype.card α

lemma chi_adj (e : α ≃ Fin n) (ε : ℝ) (x y : LinExt α) (h : (extGraph α).Adj x y) :
    ε * chi e y = -(ε * chi e x) := by
  obtain ⟨k, rfl, hk⟩ := adj_iff.1 h
  change ε * chi e (mv k x) = _
  rw [chi_mv e k x hk]; ring

/-- Replacing the exponent by a smaller one. -/
lemma jumps_min {a : ℝ} (hn : 1 ≤ n) (h : ∀ x : LinExt α, (n : ℝ) ^ a ≤ jumps x) (x : LinExt α) :
    (n : ℝ) ^ (min a 1) ≤ (exSys α).deg x := by
  rw [deg_eq]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (min_le_left _ _)).trans (h x)

/-- A linear extension exists (Szpilrajn). -/
instance : Nonempty (LinExt α) := by
  classical
  let _ : Fintype (LinearExtension α) := ‹Fintype α›
  let f : Fin n ≃o LinearExtension α := Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl
  refine ⟨⟨f.toEquiv, fun i j h => ?_⟩⟩
  have h1 : ∀ u v : α, u < v → (toLinearExtension u : LinearExtension α) ≤ toLinearExtension v :=
    fun u v h => toLinearExtension.monotone h.le
  have h2 : f i ≤ f j := h1 _ _ h
  refine lt_of_le_of_ne (f.le_iff_le.1 h2) ?_
  rintro rfl
  exact lt_irrefl _ h

/-- There are at least three linear extensions as soon as `n` is large. -/
lemma exists_card_ge (a : ℝ) (ha : 0 < a) : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ (α : Type) [Fintype α] [PartialOrder α],
    n₀ ≤ Fintype.card α → (∀ x : LinExt α, (Fintype.card α : ℝ) ^ a ≤ jumps x) →
    2 * Fintype.card α ^ 7 ≤ Fintype.card (LinExt α) := by
  obtain ⟨n₁, h₁⟩ := threshold_card (lt_min ha one_pos)
  refine ⟨max n₁ 2, le_max_right _ _, fun α _ _ hn hj => ?_⟩
  have hn2 : 2 ≤ Fintype.card α := (le_max_right _ _).trans hn
  have h := (h₁ _ ((le_max_left _ _).trans hn)).trans
    (card_ge (good hn2 (Fintype.equivFin α) (Or.inl rfl)) (jumps_min (by omega) hj))
  exact_mod_cast h

end Aux

/-- The balanced matrix and its realization. -/
theorem balanced_law (a : ℝ) (ha : 0 < a) : ∃ (n₀ : ℕ) (C C₀ : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ (α : Type) [Fintype α] [PartialOrder α], n₀ ≤ Fintype.card α →
    (∀ x : LinExt α, (Fintype.card α : ℝ) ^ a ≤ jumps x) → parityGap α = 0 →
    ∃ (W : LinExt α → LinExt α → ℝ) (cls : LinExt α → ZMod 2) (ν : Equiv.Perm (LinExt α) → ℝ),
      EdgeMatrix (exSys α) (Fintype.card α) (min a 1) C (fun _ => 0) W ∧
      RealizationLaw 8 C₀ (ε (Fintype.card α)) (Fintype.card α) W cls ν := by
  have ha' : 0 < min a 1 := lt_min ha one_pos
  have ha1 : min a 1 ≤ 1 := min_le_right _ _
  obtain ⟨C, nn, n₁, hC, H1⟩ := balanced_admissible _ ha' ha1
  obtain ⟨C₀, H2⟩ := realization (min a 1 / 3) 6 8 (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨n₂, ε, hε, H2⟩ := H2 nn
  refine ⟨max 2 (max n₁ n₂), C, C₀, ε, hC, hε, fun α _ _ hn hj hgap => ?_⟩
  simp only [max_le_iff] at hn
  have hS := good hn.1 (Fintype.equivFin α) (Or.inl rfl)
  have h0 : ∑ x : LinExt α, 1 * chi (Fintype.equivFin α) x = 0 := by
    have := gap_cast (α := α)
    rw [hgap, Nat.cast_zero] at this
    simpa using abs_eq_zero.1 this.symm
  obtain ⟨W, cls, hW, hE⟩ := H1 _ _ (LinExt α) (exSys α) _ _ hn.2.1 hS (jumps_min (by omega) hj) h0
  obtain ⟨ν, hν⟩ := H2 _ hn.2.2 (LinExt α) W 2 cls hW
  exact ⟨W, cls, ν, hE, hν⟩

/-- **Hamiltonian cycles and paths in the graph of linear extensions.** -/
theorem hamiltonicity : HamiltonicityTheorem := by
  intro a ha
  have ha' : 0 < min a 1 := lt_min ha one_pos
  have ha1 : min a 1 ≤ 1 := min_le_right _ _
  obtain ⟨n₁, C, C₀, ε, -, -, H1⟩ := balanced_law a ha
  obtain ⟨n₂, hn₂, H2⟩ := exists_card_ge a ha
  obtain ⟨nn, n₃, H3⟩ := gapOne_admissible _ ha' ha1
  obtain ⟨n₄, H4⟩ := marginals_of_realization realization (min a 1 / 3) 6 8 (by linarith) (by linarith)
    (by norm_num) (by norm_num) nn
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun α _ _ hn hj => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  have h2n : 2 ≤ Fintype.card α := hn₂.trans hn2
  have hN : 3 ≤ Fintype.card (LinExt α) := by
    have h1 := H2 α hn2 hj
    have h2 : 2 ^ 7 ≤ Fintype.card α ^ 7 := Nat.pow_le_pow_left h2n 7
    omega
  set e := Fintype.equivFin α with he
  have hχ : ∀ x : LinExt α, 1 * chi e x = 1 ∨ 1 * chi e x = -1 := (good h2n e (Or.inl rfl)).chi
  have hgap := parityGap_eq (α := α) e
  have hcyc : parityGap α = 0 → ∃ (x : LinExt α) (p : (extGraph α).Walk x x), p.IsHamiltonianCycle := by
    intro h0
    obtain ⟨W, cls, ν, hE, hν⟩ := H1 α hn1 hj h0
    obtain ⟨σ, hσ, hs⟩ := hν.law.exists_circuit
    obtain ⟨x0⟩ : Nonempty (LinExt α) := inferInstance
    obtain ⟨p, hp, -⟩ := Applications.Counting.exists_isHamiltonianCycle hσ
      (fun x => adj_iff.2 ((hE.supp _ _).1 (hs x))) hN x0
    exact ⟨x0, p, hp⟩
  refine ⟨⟨fun h => ?_, fun h _ => hcyc h⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, p, hp⟩ := h (by omega)
    have h1 := sum_eq_zero_of_cycle hχ (chi_adj e 1) p hp
    simp only [one_mul] at h1
    rw [h1, abs_zero] at hgap
    exact_mod_cast hgap
  · have h1 := abs_sum_le_of_path hχ (chi_adj e 1) h
    simp only [one_mul] at h1
    rw [← hgap] at h1
    exact_mod_cast h1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · obtain ⟨x, p, hp⟩ := hcyc h
      exact path_of_cycle p hp
    · rw [h, Nat.cast_one] at hgap
      obtain ⟨s, hs, hsum⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∑ x : LinExt α, s * chi e x = 1 := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 hgap.symm with h1 | h1
        · exact ⟨1, Or.inl rfl, by rw [← mul_sum, h1]; norm_num⟩
        · exact ⟨-1, Or.inr rfl, by rw [← mul_sum, h1]; norm_num⟩
      obtain ⟨W, cls, hW, hE⟩ := H3 _ _ (LinExt α) (exSys α) _ _ hn3 (good h2n e hs) (jumps_min (by omega) hj) hsum
      obtain ⟨ν, hν, -⟩ := H4 _ hn4 _ W 2 cls hW
      obtain ⟨σ, hσ, hs'⟩ := hν.exists_circuit
      refine path_of_circuit (by omega) hσ fun x y hxy => adj_iff.2 (hE x y ?_)
      have := hs' (some x)
      rwa [hxy] at this

/-- **A random Hamiltonian cycle with almost prescribed arc probabilities.** -/
theorem law : LawTheorem := by
  classical
  intro a ha
  obtain ⟨n₁, C, C₀, ε, hC, -, H1⟩ := balanced_law a ha
  by_cases ha1 : a ≤ 1
  · refine ⟨n₁, C, fun α _ _ hn hj hgap => ?_⟩
    obtain ⟨W, cls, ν, hE, hν⟩ := H1 α hn hj hgap
    rw [min_eq_left ha1] at hE
    refine ⟨ν, hν.law.nonneg, hν.law.sum_one, fun σ hσ => ?_, fun x y hxy => ?_⟩
    · obtain ⟨h1, h2⟩ := hν.law.supp σ hσ
      exact ⟨h1, fun x => adj_iff.2 ((hE.supp _ _).1 (h2 x))⟩
    · have h1 : (∑ σ with σ x = y, ν σ) = W x y := by
        rw [← hν.marginal x y, sum_filter]
        unfold marg prob
        exact sum_congr rfl fun σ _ => by congr
      rw [h1]
      have h2 := hE.close x y (adj_iff.1 hxy)
      unfold LocalSys.w0 at h2
      rwa [deg_eq, deg_eq] at h2
  · -- more than `n` jumps: impossible
    push Not at ha1
    refine ⟨2, 0, fun α _ _ hn hj _ => ?_⟩
    obtain ⟨x⟩ : Nonempty (LinExt α) := inferInstance
    exfalso
    have h1 := hj x
    rw [← deg_eq] at h1
    have h2 := (exSys α).deg_le x
    have h3 : (Fintype.card α : ℝ) ≤ (Fintype.card α : ℝ) ^ a := by
      conv_lhs => rw [← Real.rpow_one (Fintype.card α : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card α)) ha1.le
    have h4 : ((Fintype.card α - 1 : ℕ) : ℝ) < Fintype.card α := by exact_mod_cast (by omega)
    linarith

/-! ## Width -/

/-- An antichain of size `w` gives at least `w - 1` jumps in every linear extension. -/
lemma jumps_ge_of_antichain {α : Type} [Fintype α] [PartialOrder α] (x : LinExt α) (s : Finset α)
    (hs : IsAntichain (· ≤ ·) (s : Set α)) : s.card ≤ jumps x + 1 := by
  classical
  -- number of jumps before a position; it is injective on the positions of `s`
  set J : Finset (Fin (Fintype.card α - 1)) := univ.filter fun k => Free x k with hJ
  have hjJ : jumps x = J.card := by
    have h1 := deg_eq x
    have h2 : (exSys α).deg x = (J.card : ℝ) := by
      unfold LocalSys.deg LocalSys.av
      rw [hJ, card_filter]; push_cast
      refine sum_congr rfl fun k _ => ?_
      change (if mv k x = x then (0 : ℝ) else 1) = _
      by_cases h : Free x k
      · rw [if_pos h, if_neg (mv_ne_iff.2 h)]
      · rw [if_neg h, if_pos (mv_not_free h)]
    rw [h2] at h1
    exact_mod_cast h1.symm
  set φ : α → ℕ := fun c => (J.filter fun k : Fin (Fintype.card α - 1) => (k : ℕ) < x.pos c).card with hφ
  have hmap : ∀ c ∈ s, φ c ∈ range (J.card + 1) := fun c _ =>
    mem_range.2 (Nat.lt_succ_of_le (card_le_card (filter_subset (fun k : Fin (Fintype.card α - 1) => (k : ℕ) < x.pos c) J)))
  have hx' : ∀ c, x.at (x.pos c) = c := fun c => x.1.apply_symm_apply c
  -- without a jump between two positions, the entries are comparable
  have hchain : ∀ d : ℕ, ∀ p q : Fin (Fintype.card α), (q : ℕ) = p + d →
      (∀ k ∈ J, ¬ ((p : ℕ) ≤ k ∧ (k : ℕ) < q)) → x.at p ≤ x.at q := by
    intro d
    induction d with
    | zero => intro p q h _; rw [show q = p from Fin.ext h]
    | succ d ih =>
      intro p q h hno
      set r : Fin (Fintype.card α) := ⟨p + d, by omega⟩ with hr
      have h1 := ih p r rfl fun k hk hc => hno k hk ⟨hc.1, by have := hc.2; simp only [hr] at this; omega⟩
      set k : Fin (Fintype.card α - 1) := ⟨p + d, by omega⟩ with hk
      have h2 : ¬ Free x k := fun hf => hno k (mem_filter.2 ⟨mem_univ _, hf⟩) ⟨by simp [hk], by simp only [hk]; omega⟩
      unfold Free at h2
      push Not at h2
      have e : q = hi k := Fin.ext h
      rw [e]
      exact h1.trans h2.le
  have hlt : ∀ c ∈ s, ∀ d ∈ s, x.pos c < x.pos d → φ c ≠ φ d := by
    intro c hc d hd hcd he
    have hsub : (J.filter fun k : Fin (Fintype.card α - 1) => (k : ℕ) < x.pos c) ⊆ J.filter fun k : Fin (Fintype.card α - 1) => (k : ℕ) < x.pos d :=
      fun k hk => by
        rw [mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.trans hcd⟩
    have heq := eq_of_subset_of_card_le hsub he.ge
    have h1 := hchain (x.pos d - x.pos c) (x.pos c) (x.pos d) (by have : (x.pos c : ℕ) < x.pos d := hcd; omega)
      fun k hk hc' => by
        have h2 : k ∈ J.filter fun k : Fin (Fintype.card α - 1) => (k : ℕ) < x.pos d := mem_filter.2 ⟨hk, hc'.2⟩
        rw [← heq] at h2
        have := (mem_filter.1 h2).2
        omega
    rw [hx', hx'] at h1
    have hne : c ≠ d := by rintro rfl; exact lt_irrefl _ hcd
    exact hs hc hd hne h1
  have hinj : Set.InjOn φ s := by
    intro c hc d hd he
    by_contra hne
    have hp : x.pos c ≠ x.pos d := fun h => hne (x.1.symm.injective h)
    rcases lt_or_gt_of_ne hp with h | h
    · exact hlt c hc d hd h he
    · exact hlt d hd c hc h he.symm
  have := card_le_card_of_injOn φ hmap hinj
  rw [card_range] at this
  omega

/-- **Posets with a large antichain.** -/
theorem width : WidthCorollary := by
  intro a ha
  obtain ⟨n₁, H⟩ := hamiltonicity (a / 2) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 2)
  refine ⟨max (max n₁ n₂) 1, fun α _ _ hn hs => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨s, hs1, hs2⟩ := hs
  refine H α hn.1.1 fun x => ?_
  have h1 : (s.card : ℝ) ≤ jumps x + 1 := by exact_mod_cast jumps_ge_of_antichain x s hs1
  have h2 := h₂ _ hn.1.2
  have h3 : (Fintype.card α : ℝ) ^ a = (Fintype.card α : ℝ) ^ (a / 2) * (Fintype.card α : ℝ) ^ (a / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hn.2)]; congr 1; ring
  nlinarith

end Ruskey
