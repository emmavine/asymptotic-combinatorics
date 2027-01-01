module

public import ProperPlex.Arithmetic.Turns

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n : ℕ}
  {G D : Finset E} {δ : E → ℝ} {b θ : V → ℝ} {K : ℝ}

/-- The weights indexed by G have support contained in the active set D. -/
def Supported (A : E → Finset V) (q : ℕ) (D G : Finset E) : Prop :=
  ∀ f ∈ G, ∀ e ∉ D, weight A q f e = 0

theorem weight_column (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (e : E) (G : Finset E) :
    ∑ f ∈ G, |(weight A q f e : ℝ)| ≤ 4 * (n : ℝ) := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun _ _ _ => abs_nonneg _)).trans
  exact_mod_cast weight_row_norm ht hr hq hρ e

theorem psi_difference (A : E → Finset V) (q : ℕ) (δ δ' : E → ℝ) (f : E) :
    psi A q δ f - psi A q δ' f = psi A q (δ - δ') f := by
  simp [psi, mul_sub,sum_sub_distrib]

theorem Supported.restrict (hd : Supported A q D G) {f : E} (hf : f ∈ G)
    (x : E → ℝ) : psi A q x f = ∑ e ∈ D, (weight A q f e : ℝ) * x e := by
  symm
  exact sum_subset (subset_univ _) fun e _ he => by simp [hd f hf e he]

theorem Supported.change (hd : Supported A q D G) {f : E} (hf : f ∈ G)
    {x y : E → ℝ} (he : ∀ e ∈ D, x e = y e) : psi A q x f = psi A q y f := by
  rw [hd.restrict hf, hd.restrict hf]
  exact sum_congr rfl fun e he' => by rw [he e he']

theorem Supported.defect (hd : Supported A q D G)
    (hw : WeightLaw A q w) (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (h : ∑ e ∈ D, |δ e - cellSum A b e| ≤ K) :
    ∑ f ∈ G, |psi A q δ f - w * ∑ v, b v| ≤ 4 * n * K := by
  calc
    _ ≤ ∑ f ∈ G, ∑ e ∈ D, |(weight A q f e : ℝ)| * |δ e - cellSum A b e| := by
      apply sum_le_sum
      intro f hf
      rw [← hw.psi_letters b f, psi_difference, hd.restrict hf]
      simpa only [abs_mul,Pi.sub_apply] using
        abs_sum_le_sum_abs (fun e => (weight A q f e : ℝ) * (δ - cellSum A b) e) D
    _ ≤ 4 * n * ∑ e ∈ D, |δ e - cellSum A b e| := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro e _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (weight_column ht hr hq hρ e G) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem large_values {ι : Type} (s : Finset ι) (g : ι → ℝ) {a : ℝ}
    (hn : ∀ i ∈ s, 0 ≤ g i) :
    ((s.filter fun i => a ≤ g i).card : ℝ) * a ≤ ∑ i ∈ s, g i := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun i hi => (mem_filter.mp hi).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hn i hi)

theorem common_value {ι : Type} (s : Finset ι) (g : ι → ℝ) {x : ℝ}
    (hg : ∀ i ∈ s, Turns (g i) x) (y : ℝ) :
    ∃ B : Finset ι, B ⊆ s ∧
      (B.card : ℝ) ≤ 4 * ∑ i ∈ s, |g i - y| ∧
      (∀ i ∈ s, i ∉ B → |g i - y| < 1 / 4) ∧
      ∀ i ∈ s, i ∉ B → ∀ j ∈ s, j ∉ B → g i = g j := by
  let B := s.filter (fun i => (1:ℝ)/4 ≤ |g i - y|)
  have hh (i : ι) (hi : i ∈ s) (h : i ∉ B) : |g i - y| < 1/4 :=
    lt_of_not_ge fun hu => h (mem_filter.mpr ⟨hi,hu⟩)
  refine ⟨B,filter_subset _ _,?_,hh,?_⟩
  · have he : (B.card : ℝ)*(1/4) ≤ ∑ i ∈ s, |g i - y| :=
      large_values _ _ fun _ _ => abs_nonneg _
    linarith
  · intro i hi hi' j hj hj'
    apply ((hg i hi).trans (hg j hj).symm).eq_of_close
    have hu := abs_lt.mp (hh i hi hi')
    have hv := abs_lt.mp (hh j hj hj')
    rw [abs_lt]
    constructor <;> linarith

end ProperPlex
