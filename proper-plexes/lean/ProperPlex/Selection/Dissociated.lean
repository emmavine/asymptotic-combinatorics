module

public import ProperPlex.Selection.Reserve
public import ProperPlex.Phases.Bounds
public import Mathlib.Tactic.Abel

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

variable {Γ : Gauges A ok} {C c : ℝ} {S : Finset ι}

def Dissociated (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (θ : ι → V → ℝ) (S : Finset ι) : Prop :=
  ∀ I ⊆ S, ∀ J ⊆ S, I ≠ J → ¬Close C n A Γ ((∑ i ∈ I, θ i) - ∑ j ∈ J, θ j)

def Generated (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (θ : ι → V → ℝ) (S : Finset ι) (φ : V → ℝ) : Prop :=
  ∃ I ⊆ S, ∃ J ⊆ S, Close C n A Γ (φ - ((∑ i ∈ I, θ i) - ∑ j ∈ J, θ j))

theorem close_neg {φ : V → ℝ} (h : Close C n A Γ φ) : Close C n A Γ (-φ) := by
  obtain ⟨γ,hγ,he⟩ := h
  refine ⟨-γ,Γ.neg hγ,?_⟩
  have ht (v) : (-φ) v - (-γ) v = -(φ v - γ v) := by simp; ring
  simp only [ht, turnDist_neg, energy_neg]
  exact he

theorem Dissociated.bound (h : Dissociated C n A Γ θ S)
    (hp : SmallPacking C c n A Γ) {r : ℕ} (hi : Fintype.card ι = r)
    (hs : ∀ i ∈ S, energy A (θ i) ≤ (r : ℝ)^53)
    (hc : (r : ℝ)^55 ≤ c*n) : 2 ^ S.card ≤ 2*n := by
  let ψ : ↥S.powerset → V → ℝ := fun I => ∑ i ∈ I.val, θ i
  have hu (I : ↥S.powerset) : energy A (ψ I) ≤ c*n := by
    have hI := mem_powerset.mp I.property
    have hn : (I.val.card : ℝ) ≤ r := by
      exact_mod_cast (card_le_univ I.val).trans_eq hi
    calc
      _ ≤ _ := energy_sum_le A I.val θ
      _ ≤ (r : ℝ) * ((I.val.card : ℝ) * (r : ℝ)^53) := by
        apply mul_le_mul hn _ (sum_nonneg fun _ _ => energy_nonneg _ _) (by positivity)
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi' => hs i (hI hi')
      _ ≤ (r : ℝ) * (r * (r : ℝ)^53) := by gcongr
      _ = (r : ℝ)^55 := by ring
      _ ≤ _ := hc
  have hsep : Separated C n A Γ ψ :=
    fun I J hne => h _ (mem_powerset.mp I.property) _ (mem_powerset.mp J.property)
      (fun he => hne (Subtype.ext he))
  simpa [card_powerset] using hp ψ hu hsep

variable [DecidableEq ι]

theorem sum_update {i : ι} {φ : V → ℝ} (hi : i ∉ S) {I : Finset ι} (hI : I ⊆ S) :
    ∑ j ∈ I, Function.update θ i φ j = ∑ j ∈ I, θ j := by
  refine sum_congr rfl fun j hj => Function.update_of_ne ?_ _ _
  exact fun h => hi (h ▸ hI hj)

theorem Dissociated.extend {i : ι} {φ : V → ℝ} (h : Dissociated C n A Γ θ S)
    (hi : i ∉ S) (hg : ¬Generated C n A Γ θ S φ) :
    Dissociated C n A Γ (Function.update θ i φ) (insert i S) := by
  intro I hI J hJ hne hc
  have he {T : Finset ι} (ht : T ⊆ insert i S) : T.erase i ⊆ S :=
    (erase_subset_erase i ht).trans (erase_insert_subset i S)
  have heq {T : Finset ι} (ht : T ⊆ insert i S) (hi' : i ∈ T) :
      ∑ j ∈ T, Function.update θ i φ j = φ + ∑ j ∈ T.erase i, θ j := by
    rw [← add_sum_erase T (Function.update θ i φ) hi', Function.update_self,
      sum_update hi (he ht)]
  have he' {T : Finset ι} (ht : T ⊆ insert i S) (hi' : i ∉ T) : T ⊆ S := by
    simpa [erase_eq_of_notMem hi'] using he ht
  by_cases a : i ∈ I
  · rw [heq hI a] at hc
    by_cases b : i ∈ J
    · rw [heq hJ b, add_sub_add_left_eq_sub] at hc
      refine h _ (he hI) _ (he hJ) ?_ hc
      intro hx
      exact hne (by rw [← insert_erase a, hx, insert_erase b])
    · rw [sum_update hi (he' hJ b)] at hc
      apply hg
      exact ⟨J,he' hJ b, I.erase i,he hI, by rw [show
        φ - ((∑ j ∈ J, θ j) - ∑ j ∈ I.erase i, θ j) =
          φ + (∑ j ∈ I.erase i, θ j) - ∑ j ∈ J, θ j by abel]; exact hc⟩
  · rw [sum_update hi (he' hI a)] at hc
    by_cases b : i ∈ J
    · rw [heq hJ b] at hc
      apply hg
      exact ⟨I,he' hI a,J.erase i,he hJ,by rw [show
        φ - ((∑ j ∈ I, θ j) - ∑ j ∈ J.erase i, θ j) =
          -((∑ j ∈ I, θ j) - (φ + ∑ j ∈ J.erase i, θ j)) by abel]; exact close_neg hc⟩
    · rw [sum_update hi (he' hJ b)] at hc
      exact h _ (he' hI a) _ (he' hJ b) hne hc

end

end ProperPlex.Selection
