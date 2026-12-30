module

public import ArrayPermanents.Extrema.Expansion
public import ArrayPermanents.Extrema.Tail
public import ArrayPermanents.Extrema.Orders
public import ArrayPermanents.Extrema.Skeleton

@[expose] public section

/-! Uniform estimates and lower bounds from admissible regular models. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

def regularTarget (d m : ℕ) : ℝ :=
  (if d = 3 then Real.exp (-(1/(m:ℝ))/2) else 1) / m

def RegularEstimate (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G) (m : ℕ), 0 < m →
      Regular a m → balance a = 0 → |value (model a m) - regularTarget d m| ≤ ε

theorem regular_estimate (hd : 2 ≤ d) (hs : StationaryFormula d) : RegularEstimate d := by
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hs⟩ := fine_formula hd' hs
  intro ε he
  obtain ⟨K,hK,N,hN,h⟩ := hs ε he
  obtain ⟨R,hR⟩ := exists_nat_gt (2*(C*K)^d)
  refine ⟨max N R,le_max_of_le_left hN,?_⟩
  intro n hn G _ _ a m hm ha hb
  have hn' : 0 < n := hN.trans (le_of_max_le_left hn)
  have hn'' : 2*(C*K)^d < n := hR.trans_le (Nat.cast_le.mpr (le_of_max_le_right hn))
  obtain ⟨A,hA,hv⟩ := h n (le_of_max_le_left hn) _ (model_valid ha hm)
  have hx := hv (keep (model a m) A K) (Subset.refl _) (filter_subset _ _)
  have hcard : (n:ℝ) = (m:ℝ) * (Fintype.card G:ℝ) := by exact_mod_cast ha.order hd'
  have heq : multiplier (model a m) * (Fintype.card G:ℝ) / n = regularTarget d m := by
    rw [multiplier,model_density hd' hn' ha hm,regularTarget,hcard]
    have hp : (Fintype.card G:ℝ) ≠ 0 := by positivity
    field_simp
  unfold Approximation at hx
  rw [exact_threshold hd hn' ha hm hA hK.le hn'' hb,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_natCast,← Complex.ofReal_div,heq,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx
  exact hx

theorem half_target (he : exceptional d n) : target d n = regularTarget d 2 := by
  rw [target,if_pos he,regularTarget]
  split <;> norm_num

theorem integral_target (he : ¬ exceptional d n) : target d n = regularTarget d 1 := by
  rw [target,if_neg he,regularTarget]
  simp

theorem half_construction (hd : 2 ≤ d) (hs : StationaryFormula d) : HalfConstruction d := by
  intro ε he
  obtain ⟨N,hN,h⟩ := regular_estimate hd hs ε he
  refine ⟨N,hN,?_⟩
  intro n hn hex
  have hn' : 0 < n := hN.trans hn
  have heven : Even n := by
    have hh := hex.2
    rw [Nat.even_iff]
    omega
  refine ⟨double_exists d hn' heven,?_⟩
  intro G _ a ha
  have ha' : Regular a 2 := ha
  let _ := ha'.finite (by omega) (by decide)
  let _ := Fintype.ofFinite G
  rw [← model_half a,half_target hex]
  exact ⟨model_valid ha' (by decide),h n hn G a 2 (by decide) ha' (balance_double ha')⟩

theorem lower (hd : 2 ≤ d) (hs : StationaryFormula d) (hh : HalfConstruction d) :
    Lower d := by
  intro ε he
  obtain ⟨N,hN,h⟩ := regular_estimate hd hs ε he
  obtain ⟨R,hR,hr⟩ := hh ε he
  refine ⟨max N R,le_max_of_le_left hN,?_⟩
  intro n hn
  have hn' : 0 < n := hN.trans (le_of_max_le_left hn)
  by_cases hex : exceptional d n
  · obtain ⟨⟨G,_,a,ha⟩,hh'⟩ := hr n (le_of_max_le_right hn) hex
    obtain ⟨hw,hw'⟩ := hh' G a ha
    exact ⟨_,hw,by linarith [(abs_le.mp hw').1]⟩
  obtain ⟨G,_,_,hc,hb⟩ := admissible_group hn' hex
  let e := (Fintype.equivFinOfCardEq hc).symm
  let a : Labels d n G := fun _ t => e t
  have ha : Regular a 1 := bijective_regular (fun _ => e)
  have hv := h n (le_of_max_le_left hn) G a 1 one_pos ha
    (by rw [balance_of_regular ha,one_smul,hb])
  rw [integral_target hex]
  exact ⟨_,model_valid ha one_pos,by linarith [(abs_le.mp hv).1]⟩

end

end ArrayPermanents.Extrema
