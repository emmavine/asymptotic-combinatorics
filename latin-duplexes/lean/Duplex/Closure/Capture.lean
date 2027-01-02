module

public import Duplex.Closure.State

@[expose] public section

/-!
# Projections of small lifts on a closed domain

On a closed domain `D`, every small lift of small norm on a masked domain has the projection of the lift of a word.
Two words of the list cannot have independent projections on `D`, since their combinations would give too many phases.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {D D' R : Finset (Cell n)} {act act' hot A : Finset (Letter n)} {ρ ρ' : Cell n → ℝ} {g g' : ℝ}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ} {cut m r T ε : ℝ} {θ : Phase n} {z y : Cell n → ℝ} {c : ℕ → ℤ}

/-! ## Two domains -/

theorem proj_proj (hD : Duplex.Dense L act D ρ g) (hD' : Duplex.Dense L act' D' ρ' g') (hs : D' ⊆ D) (z : Cell n → ℝ) :
    proj L act' D' (proj L act D z) = proj L act' D' z := by
  rw [← hD'.proj_add_cell z (-pot L act D z)]
  refine hD'.proj_congr fun e he => ?_
  rw [proj_of_mem (hs he)]
  simp [cellSum, sub_eq_add_neg]

theorem proj_idem (hD : Duplex.Dense L act D ρ g) (z : Cell n → ℝ) : proj L act D (proj L act D z) = proj L act D z :=
  proj_proj hD hD (subset_refl _) z

/-- **The projection on a smaller domain** of a function with zero sums: the change is at most a constant times the loss. -/
theorem near_mask (hD' : Duplex.Dense L act' D' ρ' g') (hs : D' ⊆ D) (h0 : ∀ v, ∑ e ∈ D with v ∈ latin L e, y e = 0) :
    ∑ e ∈ D', |proj L act' D' y e - y e| + ∑ e ∈ D \ D', |y e| ≤ boundP g' * ∑ e ∈ D \ D', |y e| := by
  have hn := hD'.npos
  have h1 : ∑ e ∈ D', |proj L act' D' y e - y e| = ∑ e ∈ D', |cellSum (latin L) (pot L act' D' y) e| :=
    sum_congr rfl fun e he => by rw [proj_of_mem he, sub_sub_cancel_left, abs_neg]
  have h2 : ∑ v, |sums L D' y v| ≤ 3 * ∑ e ∈ D \ D', |y e| := by
    have h3 (v : Letter n) : sums L D' y v = -∑ e ∈ D \ D' with v ∈ latin L e, y e := by
      have h4 := h0 v
      rw [sum_filter, ← sum_sdiff hs, ← sum_filter, ← sum_filter] at h4
      rw [sums_apply]
      linarith
    calc _ ≤ ∑ v, ∑ e ∈ D \ D' with v ∈ latin L e, |y e| := sum_le_sum fun v _ => by
          rw [h3, abs_neg]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ D \ D', ∑ v ∈ latin L e, |y e| := (swap _ _).symm
      _ = _ := by simp only [sum_const, three, nsmul_eq_mul, ← mul_sum]; norm_num
  have h5 : ∑ e ∈ D', |cellSum (latin L) (pot L act' D' y) e| ≤ bound g' * (3 * ∑ e ∈ D \ D', |y e|) := by
    refine (sum_cell_le hD'.square _ _).trans ((mul_le_mul_of_nonneg_left (hD'.pot_inverse y).2 hn.le).trans ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left h2 hD'.bound_pos.le
  rw [h1, boundP]
  linarith

/-! ## Words -/

/-- The lift of a word. -/
def comb (δ : ℕ → Cell n → ℝ) (p : ℕ) (c : ℕ → ℤ) : Cell n → ℝ := ∑ i ∈ range p, (c i : ℝ) • δ i

theorem comb_lift (h : Chain L D cut φ δ p) (hc : ∀ i, |c i| ≤ 1) (h0 : 0 ≤ cut) :
    Lift L D (p * cut) (word φ p c) (comb δ p c) :=
  (IsLift.comb _ (fun i hi => .of_lift (h.lift i (mem_range.mp hi))) c).small fun e he => by
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => cut) fun i hi => ?_).trans (by simp))
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    have h1 : |(c i : ℝ)| ≤ 1 := by exact_mod_cast hc i
    exact (mul_le_mul h1 ((h.lift i (mem_range.mp hi)).le e he) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The word with one phase. -/
def unit (j : ℕ) : ℕ → ℤ := fun i => if i = j then 1 else 0

theorem unit_le (j i : ℕ) : |unit j i| ≤ 1 := by unfold unit; split_ifs <;> simp

theorem word_unit {j : ℕ} (hj : j < p) : word φ p (unit j) = φ j := by simp [word, unit, hj]

theorem comb_unit {j : ℕ} (hj : j < p) : comb δ p (unit j) = δ j := by simp [comb, unit, hj]

/-- **The output of the closure**, on the final domain. -/
structure Closed (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (ρ : Cell n → ℝ) (g : ℝ)
    (hot : Finset (Letter n)) (ε cut T m r : ℝ) (φ : ℕ → Phase n) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Prop where
  dense : Duplex.Dense L act D ρ g
  isHot : Hot L hot D ε
  chain : Chain L D cut φ δ p
  cheap : ∀ j < p, cost L D (φ j) ≤ T
  closed : MaskClosed L D φ p m r T
  cut_nonneg : 0 ≤ cut
  small : 2 * (boundP g * (p * cut)) ≤ 1 / 100
  cost_pos : 0 < T
  stars : 0 ≤ m
  cells : 0 ≤ r

/-- The projections of all the words vanish. -/
def Zero (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Prop :=
  ∀ c : ℕ → ℤ, proj L act D (comb δ p c) = 0

theorem zero_of_units (h : ∀ j < p, proj L act D (δ j) = 0) : Zero L act D δ p := fun c => by
  rw [comb, map_sum]
  exact sum_eq_zero fun i hi => by rw [map_smul, h i (mem_range.mp hi), smul_zero]

theorem one_le_boundP (h : Duplex.Dense L act D ρ g) : 1 ≤ boundP g := by
  rw [boundP]
  linarith [h.bound_pos]

namespace Closed

variable (h : Closed L act D ρ g hot ε cut T m r φ δ p)
include h

theorem small' : (p : ℝ) * cut ≤ 1 / 100 := by
  have h1 := one_le_boundP h.dense
  have h2 : 0 ≤ (p : ℝ) * cut := mul_nonneg (Nat.cast_nonneg _) h.cut_nonneg
  nlinarith [h.small]

/-- **Projections of small lifts** on a masked domain. -/
theorem capture (hR : (#R : ℝ) ≤ r) (hA : (#A : ℝ) ≤ m) (hD' : Duplex.Dense L act' (mask L D R A) ρ' g')
    (hz : Lift L (mask L D R A) (1 / 100) θ z) (hT : ∑ e ∈ mask L D R A, |z e| ≤ T) :
    ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧ Near (θ - word φ p c) ∧
      proj L act' (mask L D R A) z = proj L act' (mask L D R A) (proj L act D (comb δ p c)) := by
  obtain ⟨c, hc, hn⟩ := h.closed R A hR hA θ (hz.cost_le.trans hT)
  refine ⟨c, hc, hn, ?_⟩
  rw [proj_proj h.dense hD' (mask_sub _ _ _ _)]
  exact hD'.proj_eq_of_near hz ((comb_lift h.chain hc h.cut_nonneg).mono (mask_sub _ _ _ _) h.small') hn

/-- The same statement on the domain itself. -/
theorem capture_self (hz : Lift L D (1 / 100) θ z) (hT : ∑ e ∈ D, |z e| ≤ T) :
    ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧ Near (θ - word φ p c) ∧ proj L act D z = proj L act D (comb δ p c) := by
  have h1 := h.capture (R := ∅) (A := ∅) (act' := act) (ρ' := ρ) (g' := g) (θ := θ) (z := z) (by simpa using h.cells)
    (by simpa using h.stars)
  rw [mask_empty] at h1
  obtain ⟨c, hc, hn, h2⟩ := h1 h.dense hz hT
  exact ⟨c, hc, hn, h2.trans (by rw [proj_idem h.dense])⟩

/-- **Extension of an exact phase** of a masked domain, when the word close to it has projection zero. -/
theorem extend_of_zero (hD' : Duplex.Dense L act' (mask L D R A) ρ' g')
    (hθ : ∀ e ∈ mask L D R A, cellSum (latin L) θ e = 0) (hc : ∀ i, |c i| ≤ 1) (hn : Near (θ - word φ p c))
    (h0 : proj L act D (comb δ p c) = 0) : ∃ ψ : Phase n, (∀ e ∈ D, cellSum (latin L) ψ e = 0) ∧
      ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ act', θ v = ψ v + γ v.1 := by
  have hs := mask_sub L D R A
  have hw := comb_lift h.chain hc h.cut_nonneg
  refine ⟨correct L act D (word φ p c) (comb δ p c), correct_exact hw.eq h0, ?_⟩
  obtain ⟨b, γ, h1, h2, -, h3⟩ := hD'.extend_self.no_carry ((Lift.zero hθ).mono (subset_refl _) (by norm_num))
    (hw.mono hs h.small') hn
  obtain ⟨β, h4, h5⟩ := hD'.kernel (b := b + pot L act D (comb δ p c)) fun e he => by
    rw [cell_add, ← h3 e he]
    have h6 := congrFun h0 e
    rw [proj_of_mem (hs he), Pi.zero_apply] at h6
    simp only [Pi.zero_apply]
    linarith
  refine ⟨fun i => γ i + (β i : UnitAddCircle), ?_, fun v hv => ?_⟩
  · rw [sum_add_distrib, h1, zero_add]
    have h6 := congrArg (fun x : ℝ => (x : UnitAddCircle)) h4
    simpa [Fin.sum_univ_three, AddCircle.coe_add] using h6
  · have h6 := congrArg (fun x : ℝ => (x : UnitAddCircle)) (h5 v hv)
    simp only [Pi.add_apply, AddCircle.coe_add] at h6
    rw [h2 v] at h6
    simp only [correct]
    rw [← h6]
    abel

/-! ## When all projections vanish -/

theorem zero_proj (h0 : Zero L act D δ p) (hR : (#R : ℝ) ≤ r) (hA : (#A : ℝ) ≤ m)
    (hD' : Duplex.Dense L act' (mask L D R A) ρ' g') (hz : Lift L (mask L D R A) (1 / 100) θ z)
    (hT : ∑ e ∈ mask L D R A, |z e| ≤ T) : proj L act' (mask L D R A) z = 0 := by
  obtain ⟨c, -, -, h1⟩ := h.capture hR hA hD' hz hT
  rw [h1, h0 c, map_zero]

theorem zero_extend (h0 : Zero L act D δ p) (hR : (#R : ℝ) ≤ r) (hA : (#A : ℝ) ≤ m)
    (hD' : Duplex.Dense L act' (mask L D R A) ρ' g') (hθ : ∀ e ∈ mask L D R A, cellSum (latin L) θ e = 0) :
    ∃ ψ : Phase n, (∀ e ∈ D, cellSum (latin L) ψ e = 0) ∧
      ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ act', θ v = ψ v + γ v.1 := by
  obtain ⟨c, hc, hn, -⟩ := h.capture hR hA hD' ((Lift.zero hθ).mono (subset_refl _) (by norm_num))
    (by simpa using h.cost_pos.le)
  exact h.extend_of_zero hD' hθ hc hn (h0 c)

end Closed

/-! ## Counting combinations of lifts -/

/-- The frame without supplementary letters. -/
def plain (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) : Frame n := ⟨L, act, ∅, D, D, 0⟩

theorem plain_valid (h : Duplex.Dense L act D ρ g) : (plain L act D).Valid ρ g 0 where
  dense := h
  disj := disjoint_empty_right _
  sub := subset_refl _
  letters e he := (h.inside e he).trans subset_union_left
  nonneg v hv := absurd hv (notMem_empty v)
  mass v hv := absurd hv (notMem_empty v)
  atom v hv := absurd hv (notMem_empty v)

theorem plain_sect (z : Cell n → ℝ) : (plain L act D).sect z = proj L act D z := by
  have h1 : (plain L act D).spot z = pot L act D z := by
    ext v
    rw [Frame.spot_apply]
    simp [plain]
  ext e
  by_cases he : e ∈ D
  · rw [Frame.sect_of_mem (F := plain L act D) he, h1, proj_of_mem he]
    rfl
  · rw [Frame.sect_of_notMem (F := plain L act D) he, proj_of_notMem he]

/-- Two principal letters of different types. -/
theorem exists_letters (h : Duplex.Dense L act D ρ g) : ∃ p ∈ act, ∃ q ∈ act, p.1 ≠ q.1 := by
  have h1 (i : Fin 3) : ∃ v ∈ act, v.1 = i := by
    have h2 := h.many i
    have h3 : 0 < #{v ∈ act | v.1 = i} := by
      have h4 : (0 : ℝ) < #{v ∈ act | v.1 = i} := lt_of_lt_of_le (by linarith [h.npos]) h2
      exact_mod_cast h4
    obtain ⟨v, hv⟩ := card_pos.mp h3
    exact ⟨v, mem_filter.mp hv⟩
  obtain ⟨v, hv, h2⟩ := h1 0
  obtain ⟨w, hw, h3⟩ := h1 1
  exact ⟨v, hv, w, hw, by rw [h2, h3]; decide⟩

/-- Independent projections, small combinations, and exact phases. -/
theorem box (h : Duplex.Dense L act D ρ g) (hh : Hot L hot D ε) {J : ℕ} (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1)
    {a b : Letter n} (ha : a ∈ act) (hb : b ∈ act) (hab : a.1 ≠ b.1) {ι : Type} [Fintype ι] {θ : ι → Phase n}
    {z : ι → Cell n → ℝ} (hz : ∀ i, IsLift L D (θ i) (z i)) (hli : LinearIndependent ℝ fun i => proj L act D (z i)) {M : ι → ℝ}
    (hM : ∀ i, ∀ e ∈ D, |z i e| ≤ M i) (N : ι → ℕ) (h1 : ∑ i, N i * M i ≤ 1 / 100) (h2 : ∑ i, N i * M i ≤ ε)
    (hM0 : ∀ i, 0 ≤ M i) : (Nat.card (exactGroup L act D a b) : ℝ) * ∏ i, (N i : ℝ) ≤ 8 * 12 ^ J * n := by
  have h3 := (plain_valid h).box_count (hot := hot) (δ := ε) hh hJ hε (p := a) (q := b) (mem_union_left _ ha)
    (mem_union_left _ hb) hab (θ := θ) (z := z) hz (by simpa only [plain_sect] using hli) hM N h1 h2 hM0
  simpa only [plain, union_empty] using h3

/-- **Two words have dependent projections.** -/
theorem dependent (h : Closed L act D ρ g hot ε cut T m r φ δ p) {J N : ℕ} (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1)
    (hN : 8 * 12 ^ J * (n : ℝ) < N ^ 2) (h1 : 2 * N * cut ≤ 1 / 100) (h2 : 2 * N * cut ≤ ε) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h0 : proj L act D (δ i) ≠ 0) : ∃ s : ℝ, proj L act D (δ j) = s • proj L act D (δ i) := by
  by_contra! hc
  have hli : LinearIndependent ℝ ![proj L act D (δ i), proj L act D (δ j)] :=
    (LinearIndependent.pair_iff' h0).mpr fun a ha => hc a ha.symm
  obtain ⟨a, ha, b, hb, hab⟩ := exists_letters h.dense
  obtain ⟨hfin, -⟩ := exactGroup_card h.dense h.dense.extend_self h.isHot ha hb hab hJ hε
  have h3 := box h.dense h.isHot hJ hε ha hb hab (θ := ![φ i, φ j]) (z := ![δ i, δ j]) (M := fun _ => cut) (N := fun _ => N)
    (fun k => by
      fin_cases k
      · exact (h.chain.lift i hi).eq
      · exact (h.chain.lift j hj).eq)
    (by convert hli using 1; ext k; fin_cases k <;> rfl)
    (fun k => by
      fin_cases k
      · exact (h.chain.lift i hi).le
      · exact (h.chain.lift j hj).le)
    (by rw [Fin.sum_univ_two]; linarith) (by rw [Fin.sum_univ_two]; linarith) fun _ => h.cut_nonneg
  rw [Fin.prod_univ_two] at h3
  have h4 : (1 : ℝ) ≤ Nat.card (exactGroup L act D a b) := by exact_mod_cast Nat.card_pos
  nlinarith [sq_nonneg (N : ℝ)]

end

end Duplex.Closure
