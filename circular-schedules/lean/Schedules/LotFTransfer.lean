module

public import Schedules.LotE
public import Sequential.Main

/-!
# Lot F, second part: from the uniform law to the sequential process

* `EU N f`: mean of `f` over the uniform numbered one-factorizations;
* `transfer`: for functions of the first `t ≤ N / 2` rounds, `EU` and the process `qKern` differ by `o(1)`
  (consequence of `Sequential.theoremTVLinear`);
* `EU_comp_perm`: the colours are exchangeable.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Sequential
open scoped Topology

variable {N : ℕ}

/-! ## Means over uniform factorizations -/

theorem mem_factorizations {F : Fin (N - 1) → Perm (Fin N)} : F ∈ factorizations N ↔ IsOneFactorization F := by
  classical
  simp [factorizations]

/-- Rounds numbered by all integers (the identity after the last one). -/
def ext (F : Fin (N - 1) → Perm (Fin N)) (j : ℕ) : Perm (Fin N) := if h : j < N - 1 then F ⟨j, h⟩ else 1

theorem ext_of_lt (F : Fin (N - 1) → Perm (Fin N)) {j : ℕ} (h : j < N - 1) : ext F j = F ⟨j, h⟩ := dif_pos h

/-- The list of the first `t` rounds. -/
def rounds (t : ℕ) (F : Fin (N - 1) → Perm (Fin N)) : List (Perm (Fin N)) := List.ofFn fun i : Fin t => ext F i

theorem length_rounds (t : ℕ) (F : Fin (N - 1) → Perm (Fin N)) : (rounds t F).length = t := by simp [rounds]

theorem getD_rounds {t j : ℕ} (hj : j < t) (F : Fin (N - 1) → Perm (Fin N)) : (rounds t F).getD j 1 = ext F j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_rounds]; exact hj)]
  simp [rounds]

/-- The colours are exchangeable. -/
theorem EU_comp_perm {E : Type*} [AddCommGroup E] [Module ℝ E] (ρ : Perm (Fin (N - 1)))
    (f : (Fin (N - 1) → Perm (Fin N)) → E) : EU N (fun F => f (F ∘ ρ)) = EU N f := by
  unfold EU
  congr 1
  have key : ∀ (ρ : Perm (Fin (N - 1))) (F : Fin (N - 1) → Perm (Fin N)), IsOneFactorization F →
      IsOneFactorization (F ∘ ρ) := by
    intro ρ F hF
    refine ⟨fun i => hF.1 _, fun u v huv => ?_⟩
    obtain ⟨i, hi, hu⟩ := hF.2 u v huv
    exact ⟨ρ.symm i, by simpa using hi, fun j hj => by rw [← hu (ρ j) hj, Equiv.symm_apply_apply]⟩
  refine sum_nbij' (fun F => F ∘ ρ) (fun F => F ∘ ρ.symm) (fun F hF => ?_) (fun F hF => ?_) (fun F _ => ?_) (fun F _ => ?_)
    fun F _ => rfl
  · exact mem_factorizations.2 (key ρ F (mem_factorizations.1 hF))
  · exact mem_factorizations.2 (key ρ.symm F (mem_factorizations.1 hF))
  · funext i; simp
  · funext i; simp

/-! ## The uniform law of the first rounds -/

theorem card_factorizations (N : ℕ) :
    (Nat.card {F : Fin (N - 1) → Perm (Fin N) // IsOneFactorization F}) = (factorizations N).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

theorem uniformLaw_eq_card {t : ℕ} (ht : t ≤ N - 1) (σ : Fin t → Perm (Fin N)) :
    uniformLaw N t σ = (((factorizations N).filter fun F => (fun i : Fin t => ext F i) = σ).card : ℝ) /
      (factorizations N).card := by
  classical
  unfold uniformLaw
  rw [card_factorizations]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext F
  rw [mem_filter, mem_filter, mem_factorizations]
  refine ⟨fun h => ⟨h.2.1, funext fun i => ?_⟩, fun h => ⟨mem_univ _, h.1, fun i => ?_⟩⟩
  · obtain ⟨j, hj, e⟩ := h.2.2 i
    have hi : (i : ℕ) < N - 1 := hj ▸ j.2
    show ext F i = σ i
    rw [← e, ext, dif_pos hi]
    congr 1
    exact Fin.ext hj.symm
  · have hi : (i : ℕ) < N - 1 := i.2.trans_le ht
    exact ⟨⟨i, hi⟩, rfl, by rw [← congrFun h.2 i]; exact (ext_of_lt F hi).symm⟩

theorem sum_uniformLaw {E : Type*} [AddCommGroup E] [Module ℝ E] {t : ℕ} (ht : t ≤ N - 1)
    (f : (Fin t → Perm (Fin N)) → E) :
    ∑ σ, uniformLaw N t σ • f σ = EU N fun F => f fun i : Fin t => ext F i := by
  classical
  unfold EU
  rw [← sum_fiberwise (factorizations N) (fun F => fun i : Fin t => ext F i), smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [uniformLaw_eq_card ht, sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2], sum_const, div_eq_inv_mul,
    mul_smul, Nat.cast_smul_eq_nsmul]

/-! ## The law of the process -/

/-- The expectation of a process, as a sum over the paths. -/
theorem Kern.E_eq_sum {α : Type} [Fintype α] (K : Kern α) {F : Type*} [AddCommGroup F] [Module ℝ F] (n : ℕ)
    (f : List α → F) (h : List α) :
    K.E n f h = ∑ σ : Fin n → α, (∏ i : Fin n, K.p (h ++ (List.ofFn σ).take (i : ℕ)) (σ i)) • f (h ++ List.ofFn σ) := by
  induction n generalizing h with
  | zero => simp [Kern.E]
  | succ n ih =>
    rw [Kern.E, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [smul_smul, Fin.prod_univ_succ]
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The weight of a path of `Q`. -/
noncomputable def pathWeight {t : ℕ} (σ : Fin t → Perm (Fin N)) : ℝ :=
  ∏ i : Fin t, (qKern N).p ((List.ofFn σ).take (i : ℕ)) (σ i)

theorem pathWeight_nonneg {t : ℕ} (σ : Fin t → Perm (Fin N)) : 0 ≤ pathWeight σ :=
  prod_nonneg fun _ _ => (qKern N).nonneg _ _

theorem E_qKern_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℕ) (f : List (Perm (Fin N)) → E) :
    (qKern N).E t f [] = ∑ σ : Fin t → Perm (Fin N), pathWeight σ • f (List.ofFn σ) := by
  rw [Kern.E_eq_sum]; simp [pathWeight]

theorem sum_pathWeight (N t : ℕ) : ∑ σ : Fin t → Perm (Fin N), pathWeight σ = 1 := by
  have h := E_qKern_eq (N := N) t fun _ => (1 : ℝ)
  rw [Kern.E_const] at h
  simpa using h.symm

theorem mem_nextSet_matching {h : List (Perm (Fin N))} (hh : ∀ σ ∈ h, IsMatching σ) {τ : Perm (Fin N)} :
    τ ∈ nextSet h ↔ IsMatching τ ∧ ∀ σ ∈ h, ∀ v, τ v ≠ σ v := by
  rw [nextSet, mem_pm]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨⟨fun v => (h3 v (mem_univ v)).1.symm, h1⟩, fun σ hσ v e => ((h3 v (mem_univ v)).2 σ hσ).1 e.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, fun v hv => absurd (mem_univ v) hv, fun v _ => ⟨(h1 v).symm, fun σ hσ => ⟨(h3 σ hσ v).symm, fun e => ?_⟩⟩⟩
    exact h3 σ hσ v (by rw [← (hh σ hσ).2 (τ v), e])

/-- On the paths which do not get stuck, the two descriptions of `Q` agree. -/
theorem seqLaw_le_pathWeight {t : ℕ} (σ : Fin t → Perm (Fin N)) : seqLaw N t σ ≤ pathWeight σ := by
  classical
  unfold seqLaw
  split_ifs with hσ
  · refine le_of_eq (prod_congr rfl fun i _ => ?_)
    have hl : ∀ τ, τ ∈ (List.ofFn σ).take i ↔ ∃ j < i, σ j = τ := by
      intro τ
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨j, hj, e⟩
        have hj' : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        exact ⟨⟨j, hj'.trans i.2⟩, hj', by rw [← e]; simp⟩
      · rintro ⟨j, hj, e⟩
        have hj' : (j : ℕ) < i := hj
        exact ⟨j, by simp [hj'], by rw [← e]; simp⟩
    have hm : ∀ τ ∈ (List.ofFn σ).take i, IsMatching τ := by
      intro τ hτ
      obtain ⟨j, -, rfl⟩ := (hl τ).1 hτ
      exact hσ.1 j
    have hmem : ∀ τ, τ ∈ nextSet ((List.ofFn σ).take i) ↔ IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v := by
      intro τ
      rw [mem_nextSet_matching hm]
      refine and_congr_right fun _ => ⟨fun h j hj => h _ ((hl _).2 ⟨j, hj, rfl⟩), fun h τ' hτ' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hl τ').1 hτ'
      exact h j hj
    have hin : σ i ∈ nextSet ((List.ofFn σ).take i) := (hmem _).2 ⟨hσ.1 i, fun j hj v => hσ.2 i j hj.ne' v⟩
    have hc : available σ i = (nextSet ((List.ofFn σ).take i)).card := by
      unfold available
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext τ; simp [hmem]
    simp only [qKern]
    rw [if_pos ⟨_, hin⟩, if_pos hin, hc]
  · exact pathWeight_nonneg σ

/-! ## The transfer -/

theorem uniformLaw_nonneg (N t : ℕ) (σ : Fin t → Perm (Fin N)) : 0 ≤ uniformLaw N t σ := by
  unfold uniformLaw; positivity

theorem sum_uniformLaw_one {t : ℕ} (ht : t ≤ N - 1) (hne : (factorizations N).Nonempty) :
    ∑ σ : Fin t → Perm (Fin N), uniformLaw N t σ = 1 := by
  have h := sum_uniformLaw (N := N) ht fun _ => (1 : ℝ)
  have hc : ((factorizations N).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
  simp only [smul_eq_mul, mul_one, EU, sum_const, nsmul_eq_mul] at h
  rw [h, inv_mul_cancel₀ hc]

theorem norm_EU_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℕ} (ht : t ≤ N - 1)
    (hne : (factorizations N).Nonempty) (f : List (Perm (Fin N)) → E) (hf : ∀ h, ‖f h‖ ≤ 1) :
    ‖EU N (fun F => f (rounds t F)) - (qKern N).E t f []‖ ≤ 4 * tvDist N t := by
  have e1 : EU N (fun F => f (rounds t F)) = ∑ σ, uniformLaw N t σ • f (List.ofFn σ) :=
    (sum_uniformLaw ht fun σ => f (List.ofFn σ)).symm
  rw [e1, E_qKern_eq, ← sum_sub_distrib]
  have h1 : ∑ σ : Fin t → Perm (Fin N), |uniformLaw N t σ - pathWeight σ| ≤
      ∑ σ : Fin t → Perm (Fin N), (|uniformLaw N t σ - seqLaw N t σ| + (pathWeight σ - seqLaw N t σ)) := by
    refine sum_le_sum fun σ _ => ?_
    have h2 := seqLaw_le_pathWeight σ
    have h3 := abs_sub_le (uniformLaw N t σ) (seqLaw N t σ) (pathWeight σ)
    rwa [abs_sub_comm (seqLaw N t σ), abs_of_nonneg (sub_nonneg.2 h2)] at h3
  have h2 : ∑ σ : Fin t → Perm (Fin N), (pathWeight σ - seqLaw N t σ) ≤
      ∑ σ : Fin t → Perm (Fin N), |uniformLaw N t σ - seqLaw N t σ| := by
    rw [sum_sub_distrib, sum_pathWeight, ← sum_uniformLaw_one ht hne, ← sum_sub_distrib]
    exact sum_le_sum fun σ _ => le_abs_self _
  have h3 : 2 * tvDist N t = ∑ σ : Fin t → Perm (Fin N), |uniformLaw N t σ - seqLaw N t σ| := by
    unfold tvDist; ring
  calc _ ≤ ∑ σ : Fin t → Perm (Fin N), |uniformLaw N t σ - pathWeight σ| := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
    _ ≤ _ := by rw [sum_add_distrib] at h1; linarith

/-- There are factorizations, for `n` large (consequence of the comparison of laws at time `0`). -/
theorem eventually_nonempty : ∀ᶠ n : ℕ in atTop, (factorizations (2 * n)).Nonempty := by
  obtain ⟨n₀, h⟩ := theoremTVLinear (1 / 2) (by norm_num) (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h1 := h n hn 0 (by push_cast; positivity)
  have h2 : ∀ σ : Fin 0 → Perm (Fin (2 * n)), uniformLaw (2 * n) 0 σ = 0 := by
    intro σ; rw [uniformLaw_eq_card (Nat.zero_le _), hne]; simp
  have h3 : ∀ σ : Fin 0 → Perm (Fin (2 * n)), seqLaw (2 * n) 0 σ = 1 := by
    intro σ
    unfold seqLaw
    rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩]
    simp
  simp only [tvDist, h2, h3] at h1
  norm_num at h1

/-- **Transfer.** Functions of the first `t ≤ n` rounds have almost the same mean under the uniform law and under `Q`. -/
theorem transfer {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (factorizations (2 * n)).Nonempty ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ), t ≤ n →
      ∀ f : List (Perm (Fin (2 * n))) → E, (∀ h, ‖f h‖ ≤ 1) →
        ‖EU (2 * n) (fun F => f (rounds t F)) - (qKern (2 * n)).E t f []‖ ≤ ε := by
  obtain ⟨n₀, h⟩ := theoremTVLinear (1 / 2) (by norm_num) (ε / 4) (by positivity)
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 eventually_nonempty
  refine ⟨max (max n₀ n₁) 1, fun n hn => ⟨h1 n (by omega), ?_⟩⟩
  intro E _ _ t ht f hf
  have h2 := h n (by omega) t (by
    have : (t : ℝ) ≤ n := by exact_mod_cast ht
    push_cast; linarith)
  exact (norm_EU_sub_le (by omega) (h1 n (by omega)) f hf).trans (by linarith)

end Schedules
