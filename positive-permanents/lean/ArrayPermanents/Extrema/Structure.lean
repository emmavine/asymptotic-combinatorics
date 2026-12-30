module

public import ArrayPermanents.Extrema.Threshold
public import ArrayPermanents.Extrema.Histogram

@[expose] public section

/-! A dense stationary sum is indexed by a label group of multiplicity one or two. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {A S : Finset (Point d n)} {C K M D δ ε : ℝ} {m : ℕ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

structure ModelData (w : Weights d n) (ε D : ℝ) (m : ℕ) (a : Labels d n G)
    (p : AddChar G ℂ → Point d n) : Prop where
  cases : m = 1 ∨ m = 2
  bad : cost w a ≤ D
  fibres : NearlyRegular a m D
  frame : ∀ χ, Frame w (p χ)
  near : ∀ χ, Rays D (p χ) (phase a χ)
  formula : ‖(value w:ℂ) - (multiplier w:ℂ)*(∑ χ, weight w (p χ))/(n:ℂ)‖ ≤ ε

theorem multiplicity_cases (hd : 0 < d) (hn : 0 < n) (hδ : δ ≤ 1/100)
    (hD : D < δ*n) (hq : (1/3+2*δ)*n ≤ (Fintype.card G:ℝ)) (ha : NearlyRegular a m D) :
    m = 1 ∨ m = 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (ha.order hd)
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < δ*n := by linarith
  by_cases hz : m = 0
  · rw [hz,Nat.cast_zero,zero_mul] at hu
    linarith [mul_le_mul_of_nonneg_right hδ hn'.le]
  by_contra hb
  have hm : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)]

theorem assemble_model (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w C A)
    (hm : 0 < M) (hn' : 4*M < n) (hδ : δ ≤ 1/100)
    (hD : 4*(4*M)^2 < δ*n)
    (ht : ∀ S, keep w A K ⊆ S → S ⊆ A → Approximation w S ε)
    (hs : (1/3 + 2*δ)*n ≤ ((keep w A K).card:ℝ)) (hsub : S ⊆ A)
    (hr : Reading w S (keep w A K) M a p) :
    ∃ m, ModelData w ε (M+4*(4*M)^2) m a p := by
  have hr' : Reading w A (keep w A K) M a p :=
    ⟨hr.inj,fun χ => hsub (hr.mem χ),hr.covers,hr.bad,hr.near⟩
  let T := univ.image p
  have ht₁ : keep w A K ⊆ T := by
    intro u hu
    obtain ⟨χ,hχ⟩ := hr.covers u hu
    exact mem_image.mpr ⟨χ,mem_univ _,hχ⟩
  have ht₂ : T ⊆ A := image_subset_iff.mpr fun χ _ => hr'.mem χ
  have hc : T.card = Fintype.card G := by
    rw [show T = univ.image p from rfl,card_image_of_injective _ hr.inj,card_univ,AddChar.card_eq]
  have hq : (1/3+2*δ)*n ≤ (Fintype.card G:ℝ) := by
    rw [← hc]
    exact hs.trans (Nat.cast_le.mpr (card_le_card ht₁))
  obtain ⟨m,ha⟩ := initial_histogram hd hn hw hn' hA hr'
  have hu : M ≤ M+4*(4*M)^2 := le_add_of_nonneg_right (by positivity)
  refine ⟨m,multiplicity_cases (by omega) hn hδ hD hq ha,hr.bad.trans hu,
    fun i => (ha i).trans (le_add_of_nonneg_left hm.le),
    fun χ => hA.frame _ (hr'.mem χ),fun χ => (hr.near χ).mono hu,?_⟩
  have hx := ht T ht₁ ht₂
  unfold Approximation T at hx
  rw [sum_image hr.inj.injOn] at hx
  exact hx

def DenseModel (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∃ D : ℝ, 1 ≤ D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Large w δ →
        ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Labels d n G)
          (p : AddChar G ℂ → Point d n) (m : ℕ), ModelData w ε D m a p

theorem dense_model (hd : 3 ≤ d) (hs : StationaryFormula d) : DenseModel d := by
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hs⟩ := fine_formula hd' hs
  intro δ hδ hδ' ε he he'
  obtain ⟨K,hK,N,hN,h⟩ := hs ε he
  let P := budget d C K
  let M := readingBound d (20000*P)
  have hp : 0 < P := by unfold P budget; positivity
  have hm : 0 < M := by unfold M readingBound; positivity
  obtain ⟨N₁,h₁⟩ := exists_nat_gt (2000000*P)
  obtain ⟨N₂,h₂⟩ := exists_nat_gt (C*(1+34*P)^2 / δ)
  obtain ⟨N₃,h₃⟩ := exists_nat_gt (4*M)
  obtain ⟨N₄,h₄⟩ := exists_nat_gt (4*(4*M)^2 / δ)
  refine ⟨1+(M+4*(4*M)^2),le_add_of_nonneg_right (by positivity),
    N+N₁+N₂+N₃+N₄, by omega,?_⟩
  intro n hn w hw hl
  have hn' : 0 < n := by omega
  have hn₁ : 2000000*P < n := h₁.trans_le (Nat.cast_le.mpr (by omega))
  have hn₂ : C*(1+34*P)^2 < δ*n := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (h₂.trans_le (Nat.cast_le.mpr (by omega)))
  have hn₃ : 4*M < n := h₃.trans_le (Nat.cast_le.mpr (by omega))
  have hn₄ : 4*(4*M)^2 < δ*n := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (h₄.trans_le (Nat.cast_le.mpr (by omega)))
  obtain ⟨A,hA,ht⟩ := h n (by omega) w hw
  obtain ⟨hb,hb'⟩ := threshold_size hd' hn' hw hA hδ hδ' hl he'
    (ht _ (Subset.refl _) (filter_subset _ _))
  have hpool := pool_of_many (by omega) hn' hw hA hK hn₁ (many hA hK hδ hn₂ hb)
  obtain ⟨H,_,_,p,s,hcat⟩ := hpool.catalogue
  obtain ⟨G,_,_,a,q,hq⟩ := read_labels (by omega) hn' hw hC (by positivity) hcat
  obtain ⟨m,hmodel⟩ := assemble_model hd hn' hw hA hm hn₃ hδ' hn₄ ht hb'
    (filter_subset _ _) hq
  have hu : M+4*(4*M)^2 ≤ 1+(M+4*(4*M)^2) := le_add_of_nonneg_left zero_le_one
  exact ⟨G,inferInstance,inferInstance,a,q,m,hmodel.cases,hmodel.bad.trans hu,
    fun i => (hmodel.fibres i).trans hu,hmodel.frame,
    fun χ => (hmodel.near χ).mono hu,hmodel.formula⟩

end

end ArrayPermanents.Extrema
