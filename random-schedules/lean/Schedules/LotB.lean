module

public import Schedules.LotFTransfer
public import Schedules.LotBPairs

/-!
# Lot B: theorem 6 (two rounds)

`theoremTwoRounds`: two rounds of a uniform one-factorization are close in total variation to a uniform pair of disjoint
matchings.  `theoremTwoRoundsCycles`: the numbers of cycles of given lengths tend to independent Poisson variables.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Equiv.Perm Filter Sequential
open scoped Topology Nat

variable {N : ℕ}

/-! ## Two rounds and a uniform pair -/

theorem isMatching_iff {σ : Perm (Fin N)} : IsMatching σ ↔ σ ∈ pmT (univ : Finset (Fin N)) := by
  rw [mem_pmT]
  exact ⟨fun h => ⟨h.2, fun v hv => absurd (mem_univ v) hv, fun v _ => (h.1 v).symm⟩,
    fun h => ⟨fun v => (h.2.2 v (mem_univ v)).symm, h.1⟩⟩

/-- Any two matchings are conjugate. -/
theorem isConj_matching {σ τ : Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ) : IsConj σ τ := by
  have key : ∀ σ : Perm (Fin N), IsMatching σ → σ.cycleType = Multiset.replicate (N / 2) 2 := by
    intro σ hσ
    have h2 : ∀ x ∈ σ.cycleType, x = 2 := by
      intro x hx
      have h1 : σ ^ 2 = 1 := Perm.ext fun v => by rw [sq, Perm.mul_apply, hσ.2]; rfl
      have h3 : x ∣ 2 := (dvd_of_mem_cycleType hx).trans (orderOf_dvd_of_pow_eq_one h1)
      have h4 := two_le_of_mem_cycleType hx
      exact le_antisymm (Nat.le_of_dvd two_pos h3) h4
    have h5 := Multiset.eq_replicate_card.2 h2
    have h6 := σ.sum_cycleType
    have h7 : σ.support = univ := by ext v; simp [hσ.1 v]
    rw [h7, card_univ, Fintype.card_fin, h5, Multiset.sum_replicate, smul_eq_mul] at h6
    rw [h5]; congr 1; omega
  rw [Perm.isConj_iff_cycleType_eq, key σ hσ, key τ hτ]

/-- Number of matchings disjoint from a given one. -/
def nDisj (σ : Perm (Fin N)) : ℕ := (univ.filter fun τ : Perm (Fin N) => IsMatching τ ∧ ∀ v, σ v ≠ τ v).card

theorem nDisj_eq {σ τ : Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ) : nDisj σ = nDisj τ := by
  obtain ⟨π, hπ⟩ := isConj_iff.1 (isConj_matching hσ hτ)
  have hc : ∀ (π ρ : Perm (Fin N)), IsMatching ρ → IsMatching (π * ρ * π⁻¹) := by
    intro π ρ h
    refine ⟨fun v e => h.1 (π⁻¹ v) ?_, fun v => ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply] at e
      exact π.injective (by rw [e]; simp)
    · simp [Perm.mul_apply, h.2]
  unfold nDisj
  refine card_nbij' (fun ρ => π * ρ * π⁻¹) (fun ρ => π⁻¹ * ρ * π) (fun ρ hρ => ?_) (fun ρ hρ => ?_)
    (fun ρ _ => by group) fun ρ _ => by group
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hρ
    refine mem_filter.2 ⟨mem_univ _, hc π ρ h1, fun v e => h2 (π⁻¹ v) ?_⟩
    rw [← hπ, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply] at e
    exact π.injective e
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hρ
    refine mem_filter.2 ⟨mem_univ _, by simpa using hc π⁻¹ ρ h1, fun v e => h2 (π v) ?_⟩
    rw [← hπ]
    simp only [Perm.mul_apply] at e ⊢
    rw [show π⁻¹ (π v) = v by simp, e]; simp

theorem mem_disjointPairs {p : Perm (Fin N) × Perm (Fin N)} :
    p ∈ disjointPairs N ↔ IsMatching p.1 ∧ IsMatching p.2 ∧ ∀ v, p.1 v ≠ p.2 v := by simp [disjointPairs]

/-- For two rounds, the process is exactly the uniform law on the disjoint pairs. -/
theorem seqLaw_two (σ : Fin 2 → Perm (Fin N)) : seqLaw N 2 σ = disjointLaw N (σ 0, σ 1) := by
  classical
  have hiff : IsSchedule σ ↔ (σ 0, σ 1) ∈ disjointPairs N := by
    rw [mem_disjointPairs]
    constructor
    · exact fun h => ⟨h.1 0, h.1 1, h.2 0 1 (by decide)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · exact h1
        · exact h2
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h3
        · exact fun v => (h3 v).symm
        · exact absurd rfl hij
  unfold seqLaw disjointLaw
  by_cases h : IsSchedule σ
  · rw [if_pos h, if_pos (hiff.1 h), Fin.prod_univ_two, ← mul_inv]
    congr 1
    have a0 : available σ 0 = (univ.filter fun τ : Perm (Fin N) => IsMatching τ).card := by
      unfold available
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      exact filter_congr fun τ _ => ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (by simp)⟩⟩
    have a1 : available σ 1 = nDisj (σ 0) := by
      unfold available nDisj
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      refine filter_congr fun τ _ => and_congr_right fun _ => ⟨fun h v => (h 0 (by decide) v).symm, fun h j hj v => ?_⟩
      have : j = 0 := by omega
      rw [this]; exact (h v).symm
    have hd : (disjointPairs N).card = ∑ τ ∈ univ.filter (fun τ : Perm (Fin N) => IsMatching τ), nDisj τ := by
      unfold disjointPairs nDisj
      rw [card_filter, Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun τ _ => ?_
      rw [card_filter]
      by_cases hτ : IsMatching τ <;> simp [hτ]
    rw [a0, a1, hd, sum_congr rfl fun τ hτ => nDisj_eq (mem_filter.1 hτ).2 (h.1 0), sum_const, smul_eq_mul]
    push_cast; rfl
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]

theorem prob_eq_EU (N : ℕ) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) [DecidablePred P] :
    prob N P = EU N fun F => if P F then (1 : ℝ) else 0 := by
  classical
  unfold prob EU
  rw [sum_boole, smul_eq_mul, div_eq_inv_mul]
  congr 3
  ext F; simp

/-- By exchangeability, any two rounds have the law of the first two. -/
theorem pairLaw_eq (hN : 2 ≤ N - 1) {i k : Fin (N - 1)} (hik : i ≠ k) (p : Perm (Fin N) × Perm (Fin N)) :
    pairLaw N i k p = uniformLaw N 2 ![p.1, p.2] := by
  classical
  obtain ⟨ρ, h0, h1⟩ : ∃ ρ : Perm (Fin (N - 1)), ρ ⟨0, by omega⟩ = i ∧ ρ ⟨1, by omega⟩ = k := by
    let z : Fin (N - 1) := ⟨0, by omega⟩
    let o : Fin (N - 1) := ⟨1, by omega⟩
    have hzo : o ≠ z := fun e => by simpa [z, o] using congrArg Fin.val e
    have hne : swap z i k ≠ z := fun e => hik (by
      have := congrArg (swap z i) e
      rwa [swap_apply_self, swap_apply_left, eq_comm] at this)
    refine ⟨swap z i * swap o (swap z i k), ?_, ?_⟩
    · show (swap z i * swap o (swap z i k)) z = i
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzo.symm hne.symm, swap_apply_left]
    · show (swap z i * swap o (swap z i k)) o = k
      rw [Perm.mul_apply, swap_apply_left, swap_apply_self]
  unfold pairLaw
  rw [prob_eq_EU, uniformLaw_eq_card hN]
  have e := EU_comp_perm (N := N) ρ fun F => if F ⟨0, by omega⟩ = p.1 ∧ F ⟨1, by omega⟩ = p.2 then (1 : ℝ) else 0
  simp only [Function.comp_apply, h0, h1] at e
  rw [e]
  unfold EU
  rw [sum_boole, smul_eq_mul, div_eq_inv_mul]
  congr 3
  refine filter_congr fun F _ => ?_
  constructor
  · rintro ⟨h2, h3⟩
    funext j
    fin_cases j
    · exact (ext_of_lt F (by omega : 0 < N - 1)).trans h2
    · exact (ext_of_lt F (by omega : 1 < N - 1)).trans h3
  · intro h
    exact ⟨(ext_of_lt F (by omega : 0 < N - 1)).symm.trans (congrFun h 0),
      (ext_of_lt F (by omega : 1 < N - 1)).symm.trans (congrFun h 1)⟩

theorem sum_abs_pairLaw (hN : 2 ≤ N - 1) {i k : Fin (N - 1)} (hik : i ≠ k) :
    (1 / 2) * ∑ p, |pairLaw N i k p - disjointLaw N p| = tvDist N 2 := by
  unfold tvDist
  congr 1
  rw [← (finTwoArrowEquiv (Perm (Fin N))).symm.sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [pairLaw_eq hN hik, seqLaw_two]
  rfl

/-- `TheoremTwoRounds`, with the factor `1 / 2`. -/
def TwoRoundsHalf : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i k : Fin (2 * n - 1), i ≠ k →
    (1 / 2) * ∑ p, |pairLaw (2 * n) i k p - disjointLaw (2 * n) p| ≤ ε

theorem twoRoundsHalf : TwoRoundsHalf := by
  intro ε hε
  obtain ⟨n₀, h⟩ := theoremTVLinear (1 / 2) (by norm_num) ε hε
  refine ⟨max n₀ 2, fun n hn i k hik => ?_⟩
  rw [sum_abs_pairLaw (by omega) hik]
  refine h n (by omega) 2 ?_
  have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  push_cast; linarith

/-! ## Cycles -/

/-- Points on the cycles of length `l ≥ 2` of a permutation. -/
theorem cnt_univ {V : Type*} [Fintype V] [DecidableEq V] (g : Perm V) {l : ℕ} (hl : 2 ≤ l) :
    cnt (univ : Finset V) g l = l * g.cycleType.count l := by
  classical
  have horb : ∀ w, w ∈ g.support → orb g w = (g.cycleOf w).support.card := by
    intro w hw
    unfold orb
    congr 1; ext z
    rw [mem_filter, mem_support_cycleOf_iff]
    exact ⟨fun h => ⟨h.2, hw⟩, fun h => ⟨mem_univ _, h.1⟩⟩
  have hfix : ∀ w, w ∉ g.support → orb g w = 1 := by
    intro w hw
    unfold orb
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext z
    rw [mem_filter, mem_singleton]
    refine ⟨fun h => (h.2.eq_of_left (notMem_support.1 hw)).symm, ?_⟩
    rintro rfl; exact ⟨mem_univ _, SameCycle.refl _ _⟩
  unfold cnt
  have hsupp : ∀ w ∈ univ.filter (fun w => orb g w = l), w ∈ g.support := fun w hw => by
    by_contra hn
    have := (mem_filter.1 hw).2
    rw [hfix w hn] at this; omega
  rw [card_eq_sum_card_fiberwise (f := fun w => g.cycleOf w) (t := g.cycleFactorsFinset.filter fun c => c.support.card = l)]
  · have hcard : (g.cycleFactorsFinset.filter fun c => c.support.card = l).card = g.cycleType.count l := by
      rw [cycleType_def, Multiset.count_map]
      change _ = (g.cycleFactorsFinset.filter fun c => l = (Finset.card ∘ support) c).card
      congr 1
      exact filter_congr fun c _ => eq_comm
    rw [sum_congr rfl (g := fun _ => l) fun c hc => ?_, sum_const, hcard, smul_eq_mul, mul_comm]
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    rw [← hc2]
    congr 1
    ext w
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hw : w ∈ g.support := hsupp w (mem_filter.2 ⟨mem_univ _, h1.trans hc2⟩)
      rw [← h2, mem_support_cycleOf_iff]
      exact ⟨SameCycle.refl _ _, hw⟩
    · intro hw
      have h1 := cycle_is_cycleOf hw hc1
      have h2 : w ∈ g.support := mem_cycleFactorsFinset_support_le hc1 hw
      exact ⟨⟨mem_univ _, by rw [horb w h2, ← h1, hc2]⟩, h1.symm⟩
  · intro w hw
    have h1 := hsupp w hw
    exact mem_filter.2 ⟨cycleOf_mem_cycleFactorsFinset_iff.2 h1, by rw [← horb w h1]; exact (mem_filter.1 hw).2⟩

theorem card_univ_fin (n : ℕ) : (univ : Finset (Fin (2 * n))).card = 2 * n := by simp

theorem count_eq_bicolour {n : ℕ} {σ τ : Perm (Fin (2 * n))} (hσ : IsMatching σ) (hτ : IsMatching τ) {l : ℕ}
    (hl : 2 ≤ l) : (ty univ (σ * τ)).count l = bicolourCycles l σ τ := by
  rw [count_ty (on_mul (isMatching_iff.1 hσ) (isMatching_iff.1 hτ)), cnt_univ _ hl, bicolourCycles, mul_comm 2 l]
  exact Nat.mul_div_mul_left _ _ (by omega)

theorem count_one_eq_zero {n : ℕ} {σ τ : Perm (Fin (2 * n))} (hσ : IsMatching σ) (hτ : IsMatching τ) :
    (ty univ (σ * τ)).count 1 = 0 ↔ ∀ v, σ v ≠ τ v := by
  classical
  have hσ' := isMatching_iff.1 hσ
  have hτ' := isMatching_iff.1 hτ
  rw [count_ty (on_mul hσ' hτ')]
  obtain ⟨q, hq⟩ := dvd_cnt n univ (card_univ_fin n) σ hσ' τ hτ' 1
  have h1 : cnt univ (σ * τ) 1 / (2 * 1) = 0 ↔ cnt univ (σ * τ) 1 = 0 := by rw [hq]; omega
  rw [h1]
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  refine forall_congr' fun v => ?_
  simp only [mem_univ, true_imp_iff]
  refine not_congr ?_
  constructor
  · intro h
    unfold orb at h
    have h2 : (σ * τ) v ∈ ({v} : Finset (Fin (2 * n))) := by
      obtain ⟨w, hw⟩ := card_eq_one.1 h
      have a1 : v ∈ ({w} : Finset (Fin (2 * n))) := by rw [← hw]; exact mem_filter.2 ⟨mem_univ _, SameCycle.refl _ _⟩
      have a2 : (σ * τ) v ∈ ({w} : Finset (Fin (2 * n))) := by rw [← hw]; exact mem_filter.2 ⟨mem_univ _, sc_apply _ _⟩
      rw [mem_singleton] at a1 a2 ⊢
      rw [a2, a1]
    rw [mem_singleton, Perm.mul_apply] at h2
    have := congrArg σ h2
    rw [hσ.2] at this; exact this.symm
  · intro h
    have h2 : (σ * τ) v = v := by rw [Perm.mul_apply, ← h, hσ.2]
    unfold orb
    rw [card_eq_one]
    refine ⟨v, ?_⟩
    ext z
    rw [mem_filter, mem_singleton]
    refine ⟨fun h' => (h'.2.eq_of_left h2).symm, ?_⟩
    rintro rfl; exact ⟨mem_univ _, SameCycle.refl _ _⟩

/-- All pairs of matchings on `2 n` points. -/
def allPairs (n : ℕ) : Finset (Perm (Fin (2 * n)) × Perm (Fin (2 * n))) :=
  pmT (univ : Finset (Fin (2 * n))) ×ˢ pmT (univ : Finset (Fin (2 * n)))

theorem sum_allPairs (n : ℕ) (f : Multiset ℕ → ℝ) : ∑ ω ∈ allPairs n, f (ty univ (ω.1 * ω.2)) = urn n f := by
  unfold allPairs
  rw [sum_product, sum_comm]
  exact sum_pairs n univ (card_univ_fin n) f

theorem card_allPairs (n : ℕ) : ((allPairs n).card : ℝ) = urn n fun _ => 1 := by
  have h := sum_allPairs n fun _ => 1
  rw [← h]; simp

/-- Joint law of the numbers of cycles for two independent uniform matchings. -/
theorem tendsto_cycles (s : Finset ℕ) (hs : ∀ l ∈ s, 1 ≤ l) (r : ℕ → ℕ) :
    Tendsto (fun n => (((allPairs n).filter fun ω => ∀ l ∈ s, (ty univ (ω.1 * ω.2)).count l = r l).card : ℝ) /
      (allPairs n).card) atTop (𝓝 (∏ l ∈ s, poi (1 / (2 * l)) (r l))) := by
  refine tendsto_poisson allPairs (fun n ω l => (ty univ (ω.1 * ω.2)).count l) s (fun l => 1 / (2 * l))
    (fun l => 2 ^ l / (2 * l)) (fun l => by positivity) (fun t => ?_) (fun t n => ?_) r
  · refine (tendsto_urn_desc s hs t).congr fun n => ?_
    rw [card_allPairs, ← sum_allPairs n (desc s t)]; rfl
  · refine le_trans (le_of_eq ?_) (urn_desc_le s hs t n)
    rw [card_allPairs, ← sum_allPairs n (desc s t)]; rfl

open scoped Classical in
/-- The same for a uniform pair of disjoint matchings. -/
theorem tendsto_cycles_disjoint (L : ℕ) (r : ℕ → ℕ) :
    Tendsto (fun n => (((disjointPairs (2 * n)).filter fun p : Perm (Fin (2 * n)) × Perm (Fin (2 * n)) => ∀ l ∈ Icc 2 L, bicolourCycles l p.1 p.2 = r l).card : ℝ) /
      (disjointPairs (2 * n)).card) atTop (𝓝 (∏ l ∈ Icc 2 L, poi (1 / (2 * l)) (r l))) := by
  have hdis : ∀ n (p : Perm (Fin (2 * n)) × Perm (Fin (2 * n))),
      p ∈ disjointPairs (2 * n) ↔ p ∈ allPairs n ∧ (ty univ (p.1 * p.2)).count 1 = 0 := by
    intro n p
    rw [mem_disjointPairs, allPairs, mem_product, ← isMatching_iff, ← isMatching_iff, and_assoc]
    exact and_congr_right fun h1 => and_congr_right fun h2 => (count_one_eq_zero h1 h2).symm
  have h1 := tendsto_cycles (insert 1 (Icc 2 L)) (fun l hl => by
    rcases mem_insert.1 hl with rfl | hl
    · exact le_rfl
    · have := (mem_Icc.1 hl).1; omega) (Function.update r 1 0)
  have h2 := tendsto_cycles {1} (fun l hl => (mem_singleton.1 hl).ge) (Function.update r 1 0)
  have hp : poi (1 / (2 * (1 : ℕ))) 0 ≠ 0 := by unfold poi; positivity
  rw [prod_insert (by simp), prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (by have := (mem_Icc.1 hl).1; omega)]] at h1
  rw [prod_singleton] at h2
  rw [Function.update_self] at h1 h2
  have h3 := h1.div h2 hp
  rw [mul_div_cancel_left₀ _ hp] at h3
  refine h3.congr fun n => ?_
  have hc : ((allPairs n).card : ℝ) ≠ 0 := by rw [card_allPairs]; exact (urn_one_pos n).ne'
  rw [Pi.div_apply, div_div_div_cancel_right₀ hc]
  congr 3
  · ext p
    simp only [mem_filter, hdis, and_assoc]
    refine and_congr_right fun hp => ?_
    have hm := mem_product.1 hp
    rw [forall_mem_insert, Function.update_self]
    refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
    have hl2 := (mem_Icc.1 hl).1
    rw [Function.update_of_ne (by omega), count_eq_bicolour (isMatching_iff.2 hm.1) (isMatching_iff.2 hm.2) hl2]
  · ext p
    rw [mem_filter, hdis]; simp

/-- `TheoremTwoRoundsCycles`, with real products. -/
def TwoRoundsCyclesReal : Prop :=
  ∀ (L : ℕ) (r : ℕ → ℕ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i k : Fin (2 * n - 1), i ≠ k →
    |prob (2 * n) (fun F => ∀ l ∈ Icc 2 L, bicolourCycles l (F i) (F k) = r l)
      - ∏ l ∈ Icc 2 L, Real.exp (-(1 / (2 * l))) * (1 / (2 * l)) ^ (r l) / (r l)!| ≤ ε

theorem twoRoundsCyclesReal : TwoRoundsCyclesReal := by
  classical
  intro L r ε hε
  obtain ⟨n₀, h⟩ := twoRoundsHalf (ε / 4) (by positivity)
  have h1 := tendsto_cycles_disjoint L r
  rw [Metric.tendsto_atTop] at h1
  obtain ⟨n₁, h1⟩ := h1 (ε / 2) (by positivity)
  refine ⟨max n₀ n₁, fun n hn i k hik => ?_⟩
  have h2 := h n (by omega) i k hik
  have h3 := h1 n (by omega)
  rw [Real.dist_eq] at h3
  let E : Perm (Fin (2 * n)) × Perm (Fin (2 * n)) → Prop := fun p => ∀ l ∈ Icc 2 L, bicolourCycles l p.1 p.2 = r l
  have e1 : prob (2 * n) (fun F => ∀ l ∈ Icc 2 L, bicolourCycles l (F i) (F k) = r l) =
      ∑ p, pairLaw (2 * n) i k p * if E p then 1 else 0 := by
    simp only [pairLaw, prob_eq_EU]
    unfold EU
    simp only [smul_eq_mul, mul_assoc, ← mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    rw [sum_eq_single (F i, F k)]
    · simp [E]
    · intro p _ hp
      rw [if_neg fun h' => hp (Prod.ext h'.1.symm h'.2.symm), zero_mul]
    · intro h'; exact absurd (mem_univ _) h'
  have e2 : (((disjointPairs (2 * n)).filter E).card : ℝ) / (disjointPairs (2 * n)).card =
      ∑ p, disjointLaw (2 * n) p * if E p then 1 else 0 := by
    unfold disjointLaw
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← mul_sum, sum_boole, div_eq_inv_mul]
  have h4 : |prob (2 * n) (fun F => ∀ l ∈ Icc 2 L, bicolourCycles l (F i) (F k) = r l) -
      (((disjointPairs (2 * n)).filter E).card : ℝ) / (disjointPairs (2 * n)).card| ≤ ε / 2 := by
    rw [e1, e2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun p _ => ?_) (by linarith :
      ∑ p, |pairLaw (2 * n) i k p - disjointLaw (2 * n) p| ≤ ε / 2))
    rw [← sub_mul, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs <;> simp
  have h5 := abs_sub_le (prob (2 * n) fun F => ∀ l ∈ Icc 2 L, bicolourCycles l (F i) (F k) = r l)
    ((((disjointPairs (2 * n)).filter E).card : ℝ) / (disjointPairs (2 * n)).card) (∏ l ∈ Icc 2 L, poi (1 / (2 * l)) (r l))
  have h6 : |(((disjointPairs (2 * n)).filter E).card : ℝ) / (disjointPairs (2 * n)).card -
      ∏ l ∈ Icc 2 L, poi (1 / (2 * l)) (r l)| < ε / 2 := by convert h3
  have h7 := h5.trans (add_le_add h4 h6.le)
  rw [add_halves] at h7
  exact h7

theorem theoremTwoRounds : TheoremTwoRounds := by
  intro ε hε
  obtain ⟨n₀, h⟩ := twoRoundsHalf ε hε
  refine ⟨n₀, fun n hn i k hik => ?_⟩
  have := h n hn i k hik
  rw [Nat.cast_ofNat]
  linarith

theorem theoremTwoRoundsCycles : TheoremTwoRoundsCycles := by
  intro L r ε hε
  have e : ∀ l : ℕ, ((2 * l : ℕ) : ℝ) = 2 * (l : ℝ) := fun l => by rw [Nat.cast_mul, Nat.cast_ofNat]
  simp only [e]
  exact twoRoundsCyclesReal L r ε hε

end Schedules
