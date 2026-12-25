module

public import BoundedDegree.Local.Plan

@[expose] public section

/-!
# Patterns and Corollary II.10

`PatternStep` is reduced here to the estimate of the means under the tilted laws (`MeanStep`, article (16)).
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

/-- A pattern: a multigraph on `Fin v` with adjacency links and constant links. -/
structure Pattern where
  v : ℕ
  adjL : List (Fin v × Fin v)
  cstL : List (Fin v × Fin v)

namespace Pattern

variable (F : Pattern)

/-- The multigraph of all links is connected. -/
def Connected : Prop :=
  (SimpleGraph.fromEdgeSet {e | ∃ p ∈ F.adjL ++ F.cstL, s(p.1, p.2) = e}).Connected

def hasLoop : Prop := ∃ p ∈ F.adjL, p.1 = p.2

def m : ℕ := F.adjL.length
def l : ℕ := F.cstL.length
/-- `z = 1` for trees. -/
def z : ℕ := if F.m + F.l = F.v - 1 then 1 else 0
/-- The edges of the simple graph `H(F)`. -/
def H : Finset (Sym2 (Fin F.v)) := (F.adjL.map fun p => s(p.1, p.2)).toFinset
def u : ℕ := F.H.card
/-- Unordered pairs of distinct edges of `H` sharing a vertex. -/
def iota : ℕ := ((F.H.powersetCard 2).filter fun P => ∃ x, ∀ e ∈ P, x ∈ e).card

def Admissible : Prop := F.hasLoop ∨ F.v ≤ F.u + F.l + F.z

/-- The normalised count (11a). -/
def T (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ :=
  if F.hasLoop then 0 else
    (∑ φ : Fin F.v ↪ Fin N, (F.adjL.map fun p => if G.Adj (φ p.1) (φ p.2) then (1 : ℝ) else 0).prod)
      / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z))

/-- The typical value (11b). -/
def t (N j : ℕ) : ℝ :=
  if F.hasLoop then 0 else
    (N.descFactorial F.v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ F.u / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z))
      * (1 - F.iota * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)))

end Pattern

variable {ι : Type} [Fintype ι]

/-- `Dev = Σ_F |T_F - t_F|`. -/
def devF (F : ι → Pattern) (N j _a : ℕ) (G : SimpleGraph (Fin N)) : ℝ :=
  ∑ i, |(F i).T N j G - (F i).t N j|

/-- The weight of the tilted law `ν_s`. -/
def tilt (F : ι → Pattern) (κ : ι → ℝ) (s : ℝ) (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ :=
  Real.exp (s * ∑ i, κ i * (F i).T N j G)

/-- Article (16): the means of the pattern counts under the tilted laws. -/
def MeanStep (F : ι → Pattern) (ω : ℝ) : Prop :=
  ∀ Γ > (0 : ℝ), ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ j, bN N ≤ j → j ≤ N - 1 → Even (N * j) →
    ∀ s : ℝ, 0 ≤ s → s ≤ (j : ℝ) ^ (1 + ω) → ∀ κ : ι → ℝ, (∀ i, |κ i| ≤ Γ) → ∀ i,
      |(∑ G ∈ regs N j, tilt F κ s N j G * (F i).T N j G) / (∑ G ∈ regs N j, tilt F κ s N j G)
        - (F i).t N j| ≤ C * (j : ℝ) ^ (-1 - 2 * ω)

/-- The exponential moment of a centred linear combination whose tilted means are small. -/
lemma mgf_le {α : Type*} (S : Finset α) (hS : S.Nonempty) (W : α → ℝ) {s1 K : ℝ} (hs : 0 ≤ s1)
    (h : ∀ s, 0 ≤ s → s ≤ s1 → (∑ x ∈ S, Real.exp (s * W x) * W x) / (∑ x ∈ S, Real.exp (s * W x)) ≤ K) :
    (∑ x ∈ S, Real.exp (s1 * W x)) / S.card ≤ Real.exp (K * s1) := by
  have pos : ∀ s : ℝ, 0 < ∑ x ∈ S, Real.exp (s * W x) := fun s => sum_pos (fun _ _ => Real.exp_pos _) hS
  set Ψ : ℝ → ℝ := fun s => Real.log (∑ x ∈ S, Real.exp (s * W x)) - K * s with hΨ
  have der : ∀ s, HasDerivAt Ψ
      ((∑ x ∈ S, Real.exp (s * W x) * W x) / (∑ x ∈ S, Real.exp (s * W x)) - K) s := by
    intro s
    have d : HasDerivAt (fun s => ∑ x ∈ S, Real.exp (s * W x)) (∑ x ∈ S, Real.exp (s * W x) * W x) s := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      exact (hasDerivAt_mul_const (W x)).exp
    exact (d.log (pos s).ne').sub (by simpa using (hasDerivAt_id s).const_mul K)
  have anti : AntitoneOn Ψ (Set.Icc 0 s1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (der s).continuousAt.continuousWithinAt) (fun s _ => (der s).hasDerivWithinAt) fun s hs' => ?_
    rw [interior_Icc] at hs'
    exact sub_nonpos.2 (h s hs'.1.le hs'.2.le)
  have h01 := anti (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs
  simp only [hΨ, zero_mul, Real.exp_zero, mul_zero, sub_zero, sum_const, nsmul_eq_mul, mul_one] at h01
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hS
  rw [div_le_iff₀ c0]
  have := Real.exp_le_exp.2 (show Real.log (∑ x ∈ S, Real.exp (s1 * W x)) ≤ K * s1 + Real.log S.card by linarith)
  rwa [Real.exp_log (pos s1), Real.exp_add, Real.exp_log c0] at this

/-- **Corollary II.10**: `PatternStep` follows from the estimate of the means. -/
theorem patternStep_of_mean (D : Data) (F : ι → Pattern) (hD : D.Dev = devF F) (Δ : ℕ) {ω : ℝ} (hω : 0 < ω)
    (h : MeanStep F ω) : PatternStep D Δ ω := by
  intro Γ hΓ
  obtain ⟨C, N₀, hC, H⟩ := h Γ hΓ
  set K : ℝ := Γ * Fintype.card ι * C with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨2 ^ Fintype.card ι * Real.exp K, max N₀ 2, by positivity, fun N hN j a hR => ?_⟩
  obtain ⟨hb, hj, _, _, he, _⟩ := hR
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hj1 : 1 ≤ j := by
    refine le_trans (Nat.le_floor ?_) hb
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  rw [hD]
  refine ⟨fun G _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  set s1 : ℝ := (j : ℝ) ^ (1 + ω) with hs1
  have s10 : 0 ≤ s1 := Real.rpow_nonneg hj0.le _
  rcases (regs N j).eq_empty_or_nonempty with hS | hS
  · simp only [avg, hS, sum_empty, zero_div]
    positivity
  set W : (ι → Bool) → SimpleGraph (Fin N) → ℝ := fun ε G =>
    ∑ i, (if ε i then Γ else -Γ) * ((F i).T N j G - (F i).t N j) with hW
  have each : ∀ ε, (∑ G ∈ regs N j, Real.exp (s1 * W ε G)) / (regs N j).card ≤ Real.exp K := by
    intro ε
    set κ : ι → ℝ := fun i => if ε i then Γ else -Γ with hκ
    have hκΓ : ∀ i, |κ i| = Γ := fun i => by
      simp only [hκ]; split_ifs <;> simp [abs_of_pos hΓ]
    have step : ∀ s, 0 ≤ s → s ≤ s1 → (∑ G ∈ regs N j, Real.exp (s * W ε G) * W ε G)
        / (∑ G ∈ regs N j, Real.exp (s * W ε G)) ≤ K * (j : ℝ) ^ (-1 - 2 * ω) := by
      intro s s0 ss
      set c : ℝ := ∑ i, κ i * (F i).t N j with hc
      have eW : ∀ G, W ε G = (∑ i, κ i * (F i).T N j G) - c := fun G => by
        rw [hc, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by simp only [hκ]; ring
      have ew : ∀ G, Real.exp (s * W ε G) = Real.exp (-(s * c)) * tilt F κ s N j G := fun G => by
        rw [tilt, ← Real.exp_add, eW]; ring_nf
      set Z := ∑ G ∈ regs N j, tilt F κ s N j G with hZ
      have Z0 : 0 < Z := sum_pos (fun _ _ => Real.exp_pos _) hS
      have den : ∑ G ∈ regs N j, Real.exp (s * W ε G) = Real.exp (-(s * c)) * Z := by
        rw [hZ, mul_sum]; exact sum_congr rfl fun G _ => ew G
      have num : ∑ G ∈ regs N j, Real.exp (s * W ε G) * W ε G
          = Real.exp (-(s * c)) * ∑ G ∈ regs N j, tilt F κ s N j G * W ε G := by
        rw [mul_sum]; exact sum_congr rfl fun G _ => by rw [ew, mul_assoc]
      rw [num, den, mul_div_mul_left _ _ (Real.exp_pos _).ne']
      have split : (∑ G ∈ regs N j, tilt F κ s N j G * W ε G) / Z
          = ∑ i, κ i * ((∑ G ∈ regs N j, tilt F κ s N j G * (F i).T N j G) / Z - (F i).t N j) := by
        have e1 : ∑ G ∈ regs N j, tilt F κ s N j G * W ε G
            = ∑ i, κ i * ((∑ G ∈ regs N j, tilt F κ s N j G * (F i).T N j G) - (F i).t N j * Z) := by
          simp only [hW, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [hZ, mul_sum, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun G _ => by simp only [hκ]; ring
        rw [e1, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_div_assoc, sub_div, mul_div_cancel_right₀ _ Z0.ne']
      rw [split]
      have term : ∀ i, κ i * ((∑ G ∈ regs N j, tilt F κ s N j G * (F i).T N j G) / Z - (F i).t N j)
          ≤ Γ * (C * (j : ℝ) ^ (-1 - 2 * ω)) := by
        intro i
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hκΓ]
        exact mul_le_mul_of_nonneg_left
          (H N hN0 j hb hj he s s0 ss κ (fun i => (hκΓ i).le) i) hΓ.le
      refine (sum_le_sum fun i _ => term i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, hK]; ring
    refine (mgf_le _ hS (W ε) s10 step).trans (Real.exp_le_exp.2 ?_)
    have e : (j : ℝ) ^ (-1 - 2 * ω) * s1 = (j : ℝ) ^ (-ω) := by
      rw [hs1, ← Real.rpow_add hj0]; ring_nf
    have le1 : (j : ℝ) ^ (-ω) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj1) (by linarith)
    rw [mul_assoc, e]
    exact mul_le_of_le_one_right K0 le1
  have pt : ∀ G ∈ regs N j, Real.exp (Γ * (j : ℝ) ^ (1 + ω) * devF F N j a G)
      ≤ ∑ ε : ι → Bool, Real.exp (s1 * W ε G) := by
    intro G _
    set ε : ι → Bool := fun i => decide (0 ≤ (F i).T N j G - (F i).t N j) with hε
    have e : Γ * (j : ℝ) ^ (1 + ω) * devF F N j a G = s1 * W ε G := by
      have : W ε G = Γ * devF F N j a G := by
        rw [hW, devF, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [hε, decide_eq_true_eq]
        by_cases c : 0 ≤ (F i).T N j G - (F i).t N j
        · rw [if_pos c, abs_of_nonneg c]
        · rw [if_neg c, abs_of_neg (not_le.1 c)]; ring
      rw [this, hs1]; ring
    rw [e]
    exact single_le_sum (f := fun ε => Real.exp (s1 * W ε G)) (fun _ _ => Real.exp_nonneg _) (mem_univ ε)
  have c0 : (0 : ℝ) < (regs N j).card := by exact_mod_cast card_pos.2 hS
  unfold avg
  refine (div_le_div_of_nonneg_right (sum_le_sum pt) c0.le).trans ?_
  rw [sum_comm, sum_div]
  refine (sum_le_sum fun ε _ => each ε).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end

end BoundedDegree.Local
