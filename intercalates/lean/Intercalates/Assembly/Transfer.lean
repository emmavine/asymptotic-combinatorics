module

public import Intercalates.Steps
public import LatinSeq.Main

@[expose] public section

/-!
# From the uniform law to the sequential process

* `EU n f`: mean of `f` over the uniform Latin squares of order `n`;
* `EU_comp_perm`: the rows are exchangeable;
* `pathWeight_eq_seqLaw`: the law of the first `t ≤ n` rows under `qKern` is `LatinSeq.seqLaw`;
* `norm_EU_sub_le`, `transfer`: `EU` and the process differ by at most `4 tvDist` on bounded functions.
-/

namespace Intercalates.Assembly

open Finset Equiv Filter
open Schedules (Kern)
open scoped Topology

variable {n : ℕ}

/-! ## Means over uniform Latin squares -/

theorem mem_latinSquares {F : Fin n → Perm (Fin n)} : F ∈ latinSquares n ↔ LatinSeq.IsLatinSquare F := by
  classical
  simp [latinSquares]

theorem nonempty_latin (n : ℕ) : (latinSquares n).Nonempty := by
  obtain ⟨F, hF⟩ := LatinSeq.exists_latinSquare n
  exact ⟨F, mem_latinSquares.2 ((LatinSeq.isLatinSquare_iff F).2 hF)⟩

theorem card_latin_ne (n : ℕ) : ((latinSquares n).card : ℝ) ≠ 0 := by
  exact_mod_cast (card_pos.2 (nonempty_latin n)).ne'

/-- Mean over the uniform Latin squares of order `n`. -/
noncomputable def EU (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (Fin n → Perm (Fin n)) → E) : E :=
  ((latinSquares n).card : ℝ)⁻¹ • ∑ F ∈ latinSquares n, f F

theorem EU_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) : EU n (fun _ => c) = c := by
  unfold EU
  rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (card_latin_ne n), one_smul]

/-- Rows numbered by all integers (the identity after the last one). -/
def ext (F : Fin n → Perm (Fin n)) (j : ℕ) : Perm (Fin n) := if h : j < n then F ⟨j, h⟩ else 1

theorem ext_of_lt (F : Fin n → Perm (Fin n)) {j : ℕ} (h : j < n) : ext F j = F ⟨j, h⟩ := dif_pos h

/-- The list of the first `t` rows. -/
def rounds (t : ℕ) (F : Fin n → Perm (Fin n)) : List (Perm (Fin n)) := List.ofFn fun i : Fin t => ext F i

theorem length_rounds (t : ℕ) (F : Fin n → Perm (Fin n)) : (rounds t F).length = t := by simp [rounds]

theorem getD_rounds {t j : ℕ} (hj : j < t) (F : Fin n → Perm (Fin n)) : (rounds t F).getD j 1 = ext F j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_rounds]; exact hj)]
  simp [rounds]

theorem isLatin_comp (ρ : Perm (Fin n)) {F : Fin n → Perm (Fin n)} (hF : LatinSeq.IsLatinSquare F) :
    LatinSeq.IsLatinSquare (F ∘ ρ) := by
  intro c s
  obtain ⟨i, hi, hu⟩ := hF c s
  exact ⟨ρ.symm i, by simpa using hi, fun j hj => by rw [← hu (ρ j) hj, Equiv.symm_apply_apply]⟩

/-- The rows are exchangeable. -/
theorem EU_comp_perm {E : Type*} [AddCommGroup E] [Module ℝ E] (ρ : Perm (Fin n)) (f : (Fin n → Perm (Fin n)) → E) :
    EU n (fun F => f (F ∘ ρ)) = EU n f := by
  unfold EU
  congr 1
  refine sum_nbij' (fun F => F ∘ ρ) (fun F => F ∘ ρ.symm) (fun F hF => ?_) (fun F hF => ?_) (fun F _ => ?_) (fun F _ => ?_)
    fun F _ => rfl
  · exact mem_latinSquares.2 (isLatin_comp ρ (mem_latinSquares.1 hF))
  · exact mem_latinSquares.2 (isLatin_comp ρ.symm (mem_latinSquares.1 hF))
  · funext i; simp
  · funext i; simp

/-! ## The uniform law of the first rows -/

theorem numLatin_eq (n : ℕ) : LatinSeq.numLatin n = (latinSquares n).card := by
  classical
  unfold LatinSeq.numLatin
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

theorem uniformLaw_eq_card {t : ℕ} (ht : t ≤ n) (σ : Fin t → Perm (Fin n)) :
    LatinSeq.uniformLaw n t σ = (((latinSquares n).filter fun F => (fun i : Fin t => ext F i) = σ).card : ℝ) /
      (latinSquares n).card := by
  classical
  unfold LatinSeq.uniformLaw
  rw [numLatin_eq]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext F
  rw [mem_filter, mem_filter, mem_latinSquares]
  refine ⟨fun h => ⟨h.2.1, funext fun i => ?_⟩, fun h => ⟨mem_univ _, h.1, fun i => ?_⟩⟩
  · obtain ⟨j, hj, e⟩ := h.2.2 i
    have hi : (i : ℕ) < n := hj ▸ j.2
    show ext F i = σ i
    rw [← e, ext, dif_pos hi]
    congr 1
    exact Fin.ext hj.symm
  · have hi : (i : ℕ) < n := i.2.trans_le ht
    exact ⟨⟨i, hi⟩, rfl, by rw [← congrFun h.2 i]; exact (ext_of_lt F hi).symm⟩

theorem sum_uniformLaw_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {t : ℕ} (ht : t ≤ n)
    (f : (Fin t → Perm (Fin n)) → E) :
    ∑ σ, LatinSeq.uniformLaw n t σ • f σ = EU n fun F => f fun i : Fin t => ext F i := by
  classical
  unfold EU
  rw [← sum_fiberwise (latinSquares n) (fun F => fun i : Fin t => ext F i), smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [uniformLaw_eq_card ht, sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2], sum_const, div_eq_inv_mul,
    mul_smul, Nat.cast_smul_eq_nsmul]

theorem uniformLaw_nonneg (n t : ℕ) (σ : Fin t → Perm (Fin n)) : 0 ≤ LatinSeq.uniformLaw n t σ := by
  unfold LatinSeq.uniformLaw; positivity

/-! ## The law of the process -/

/-- The expectation of a process, as a sum over the paths. -/
theorem kern_E_eq_sum {α : Type} [Fintype α] (K : Kern α) {F : Type*} [AddCommGroup F] [Module ℝ F] (m : ℕ)
    (f : List α → F) (h : List α) :
    K.E m f h = ∑ σ : Fin m → α, (∏ i : Fin m, K.p (h ++ (List.ofFn σ).take (i : ℕ)) (σ i)) • f (h ++ List.ofFn σ) := by
  induction m generalizing h with
  | zero => simp [Kern.E]
  | succ m ih =>
    rw [Kern.E, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [smul_smul, Fin.prod_univ_succ]
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The weight of a path of `Q`. -/
noncomputable def pathWeight {t : ℕ} (σ : Fin t → Perm (Fin n)) : ℝ :=
  ∏ i : Fin t, (qKern n).p ((List.ofFn σ).take (i : ℕ)) (σ i)

theorem pathWeight_nonneg {t : ℕ} (σ : Fin t → Perm (Fin n)) : 0 ≤ pathWeight σ :=
  prod_nonneg fun _ _ => (qKern n).nonneg _ _

theorem E_qKern_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℕ) (f : List (Perm (Fin n)) → E) :
    (qKern n).E t f [] = ∑ σ : Fin t → Perm (Fin n), pathWeight σ • f (List.ofFn σ) := by
  rw [kern_E_eq_sum]; simp [pathWeight]

theorem sum_pathWeight (n t : ℕ) : ∑ σ : Fin t → Perm (Fin n), pathWeight σ = 1 := by
  have h := E_qKern_eq (n := n) t fun _ => (1 : ℝ)
  rw [Kern.E_const] at h
  simpa using h.symm

theorem seqLaw_le_pathWeight {t : ℕ} (σ : Fin t → Perm (Fin n)) : LatinSeq.seqLaw n t σ ≤ pathWeight σ := by
  classical
  unfold LatinSeq.seqLaw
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
    have hmem : ∀ τ, τ ∈ nextSet ((List.ofFn σ).take i) ↔ ∀ j < i, ∀ c, τ c ≠ σ j c := by
      intro τ
      have e : τ ∈ nextSet ((List.ofFn σ).take i) ↔ ∀ c, ∀ ρ ∈ (List.ofFn σ).take i, ρ c ≠ τ c := by
        have q : τ ∈ nextSet ((List.ofFn σ).take i) ↔ ∀ c, hostG ((List.ofFn σ).take i) c (τ c) := by
          simp [nextSet, matchings]
        exact q
      rw [e]
      constructor
      · exact fun h j hj c => (h c _ ((hl _).2 ⟨j, hj, rfl⟩)).symm
      · intro h c ρ hρ
        obtain ⟨j, hj, rfl⟩ := (hl ρ).1 hρ
        exact (h j hj c).symm
    have hin : σ i ∈ nextSet ((List.ofFn σ).take i) := (hmem _).2 fun j hj c => hσ i j hj.ne' c
    have hc : LatinSeq.available σ i = (nextSet ((List.ofFn σ).take i)).card := by
      unfold LatinSeq.available
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext τ; simp [hmem]
    simp only [qKern]
    rw [if_pos ⟨_, hin⟩, if_pos hin, hc]
  · exact pathWeight_nonneg σ

/-- The law of the first `t ≤ n` rows under `qKern` is the sequential law of `LatinSeq/Statement`. -/
theorem pathWeight_eq_seqLaw {t : ℕ} (ht : t ≤ n) (σ : Fin t → Perm (Fin n)) : pathWeight σ = LatinSeq.seqLaw n t σ := by
  have h : ∑ σ : Fin t → Perm (Fin n), (pathWeight σ - LatinSeq.seqLaw n t σ) = 0 := by
    rw [sum_sub_distrib, sum_pathWeight, LatinSeq.sum_seqLaw ht, sub_self]
  exact sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun τ _ => sub_nonneg.2 (seqLaw_le_pathWeight τ)).1 h σ (mem_univ _))

theorem E_qKern_eq_seq {E : Type*} [AddCommGroup E] [Module ℝ E] {t : ℕ} (ht : t ≤ n) (f : List (Perm (Fin n)) → E) :
    (qKern n).E t f [] = ∑ σ : Fin t → Perm (Fin n), LatinSeq.seqLaw n t σ • f (List.ofFn σ) := by
  rw [E_qKern_eq]
  exact sum_congr rfl fun σ _ => by rw [pathWeight_eq_seqLaw ht]

/-! ## The transfer -/

theorem norm_EU_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℕ} (ht : t ≤ n)
    (f : List (Perm (Fin n)) → E) (hf : ∀ h, ‖f h‖ ≤ 1) :
    ‖EU n (fun F => f (rounds t F)) - (qKern n).E t f []‖ ≤ 2 * LatinSeq.tvDist n t := by
  have e1 : EU n (fun F => f (rounds t F)) = ∑ σ, LatinSeq.uniformLaw n t σ • f (List.ofFn σ) :=
    (sum_uniformLaw_smul ht fun σ => f (List.ofFn σ)).symm
  have h2 : 2 * LatinSeq.tvDist n t =
      ∑ σ : Fin t → Perm (Fin n), |LatinSeq.uniformLaw n t σ - LatinSeq.seqLaw n t σ| := by
    unfold LatinSeq.tvDist; ring
  rw [e1, E_qKern_eq_seq ht, ← sum_sub_distrib, h2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

/-- **Transfer.** Functions of the first `t ≤ n / 2` rows have almost the same mean under the uniform law and under
`Q`. -/
theorem transfer (h : LatinSeq.TheoremTVLinear) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ), 2 * t ≤ n →
      ∀ f : List (Perm (Fin n)) → E, (∀ h, ‖f h‖ ≤ 1) →
        ‖EU n (fun F => f (rounds t F)) - (qKern n).E t f []‖ ≤ ε := by
  obtain ⟨n₀, h0⟩ := h (1 / 2) (by norm_num) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  intro E _ _ t ht f hf
  have h2 := h0 n hn t (by
    have : (2 * t : ℝ) ≤ n := by exact_mod_cast ht
    linarith)
  exact (norm_EU_sub_le (by omega) f hf).trans (by linarith)

end Intercalates.Assembly
