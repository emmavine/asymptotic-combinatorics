module

public import SteinerMatchings.Saturation.Basic
public import SteinerMatchings.Design.Conclusion
public import SteinerMatchings.Signs.Mean

@[expose] public section

/-! Uniform parameters and the two steps of the charge estimate. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}

variable {E : System n} {η γ δ : ℝ}

/-- The probability of a repetition-free word under independent sampling. -/
def distinctPart (d n : ℕ) : ℝ := (n.descFactorial d : ℝ) / (n : ℝ)^d

def pairCount (d : ℕ) : ℝ := (d.choose 2 : ℝ)

def remainder (d : ℕ) : ℝ := (pairCount d)^2 * (1 + (2 : ℝ)^d)

def base (w : Table d n) (v : Vec (Fin n)) : ℝ :=
  value w v * (1 + pairCount d / n)

def modulusProduct (v : Vec (Fin n)) : ℝ := ∏ x, amplitude v x

def purity (v : Vec (Fin n)) : ℝ := ‖∑ x, Directions.phase v x ^ 2‖ / n

def rowAmplitude (v : Vec (Fin n)) (x : Word d n) : ℝ := ∏ i, amplitude v (x i)

def rowValue (v : Vec (Fin n)) (x : Word d n) : ℂ := ∏ i, Directions.scaled v (x i)

def rowError (v : Vec (Fin n)) (x : Word d n) : ℝ :=
  ‖(∏ i, Directions.phase v (x i)) - 1‖^2

def weighted (q : Table d n) (v : Vec (Fin n)) : ℝ :=
  ∑ x, q x * (rowAmplitude v x * rowError v x)

def loss (q : Table d n) (v : Vec (Fin n)) : ℝ :=
  (n : ℝ) * distinctPart d n * weighted q v / 2

structure Margin (d : ℕ) (η γ : ℝ) : Prop where
  pos : 0 < γ
  small : γ ≤ 1 / 32
  point : 8 * γ ≤ η^2
  mean : 2 * γ ≤ η
  block : 32 * d * (2 : ℝ)^d * γ ≤ η

structure Size (d n : ℕ) (δ : ℝ) : Prop where
  dim : 4 ≤ d
  large : 2 * d ≤ n
  twice : 2 * pairCount d ≤ n
  pos : 0 < δ
  slack : remainder d ≤ (n : ℝ) * δ

theorem Size.dn (s : Size d n δ) : d ≤ n := by have := s.large; omega
theorem Size.order (s : Size d n δ) : 0 < n := by have := s.dim; have := s.dn; omega
theorem Size.npos (s : Size d n δ) : (0 : ℝ) < n := Nat.cast_pos.mpr s.order
theorem Size.dpos (s : Size d n δ) : (0 : ℝ) < d :=
  Nat.cast_pos.mpr (by have := s.dim; omega)

theorem choose_margin (hd : 4 ≤ d) (he : 0 < η) : ∃ γ, Margin d η γ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let γ := min (min (1 / 32) (η^2 / 8))
    (min (η / 2) (η / (32 * d * (2 : ℝ)^d)))
  have hp : 0 < γ := by unfold γ; positivity
  refine ⟨γ, hp, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 32 * d * (2 : ℝ)^d)]
    exact (min_le_right _ _).trans (min_le_right _ _)

theorem choose_size (hd : 4 ≤ d) (hp : 0 < δ) :
    ∃ N : ℕ, d ≤ N ∧ ∀ n ≥ N, Size d n δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (remainder d / δ)
  refine ⟨max (max (2 * d) (2 * d.choose 2)) N, by omega, ?_⟩
  intro n hn
  have he : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  refine ⟨hd, by omega, ?_, hp, (div_le_iff₀ hp).mp (hN.le.trans he)⟩
  unfold pairCount
  exact_mod_cast (show 2 * d.choose 2 ≤ n by omega)

structure Cost (d : ℕ) (E : System n) (v : Vec (Fin n)) (δ : ℝ) : Prop where
  mass : 1 / 2 ≤ distinctPart d n
  bound : loss (Laws.genuine d E) v ≤ (n : ℝ) * (1 - base (completion d E) v) + δ

def Result (d : ℕ) (E : System n) (k : ℕ) (v : Vec (Fin n)) (η γ ε : ℝ) : Prop :=
  ‖charge (completion d E) k v‖ ≤ 1 + ε ∧
  (1 - γ ≤ (charge (completion d E) k v).re →
    (∀ x, ‖Directions.phase v x‖ = 1) ∧
    (∀ x, ‖Directions.phase v x - Directions.scaled v x‖ ≤ η) ∧
    (1 - η) * n ≤ ‖∑ x, Directions.phase v x ^ 2‖ ∧
    (n : ℝ) * (∑ x, Laws.genuine d E x * rowError v x) ≤ η)

def CostStep (d : ℕ) : Prop :=
  ∀ {n δ} {E : System n} {v : Vec (Fin n)}, Size d n δ → IsDesign d E →
    Peak (completion d E) (1/4) v → Laws.linear v = 0 → Cost d E v δ

def PowerStep (d : ℕ) : Prop :=
  ∀ {n k δ η γ ε} {E : System n} {v : Vec (Fin n)},
    Size d n δ → Margin d η γ → 0 < η → 2 * δ ≤ γ → 2 * δ ≤ ε → n = d*k + 2 →
    IsDesign d E → Peak (completion d E) (1/4) v → Cost d E v δ → Result d E k v η γ ε

theorem saturation_of (hd : 4 ≤ d) (hc : CostStep d) (hb : PowerStep d) :
    Directions.Saturation d := by
  intro η he
  obtain ⟨γ, hm⟩ := choose_margin hd he
  refine ⟨γ, hm.pos, by linarith [hm.small], ?_⟩
  intro ε hp
  let δ := min (ε/2) (γ/2)
  have hδ : 0 < δ := lt_min (half_pos hp) (half_pos hm.pos)
  obtain ⟨N, hdN, hN⟩ := choose_size hd hδ
  refine ⟨N, hdN, ?_⟩
  intro n hn E hE k hk v hv hl
  have hs := hN n hn
  exact hb hs hm he (by unfold δ; linarith [min_le_right (ε/2) (γ/2)])
    (by unfold δ; linarith [min_le_left (ε/2) (γ/2)]) hk hE hv (hc hs hE hv hl)

end

end SteinerMatchings.Saturation
