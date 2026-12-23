module

public import RuskeySavage.Tools.Choice.GlobalTests
public import RuskeySavage.Tools.Choice.Correction
public import RuskeySavage.Crossing.SmallChange

@[expose] public section

/-!
# The choice theorem

`choice_labelled` treats any number (at most `n^C`) of graphs with the same variables. A vertex carries a
class `lab v : G × Bool`: its graph and its region. A graph is either *calm* (no crossing edge, each
region balanced in every state) or *crossed* (condition (vi) with its own `m`). The one-graph statement
`ToolChoice` of `RuskeySavage/Statements/ChoiceAndCuts` is `toolChoice`.

The uses with several graphs are the final draw of the crossing proposition (one graph per region) and the levels
theorem (one graph per
sector); they are calm.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

/-! ## Admissible families -/

/-- An admissible family of exponent `C` is admissible of any larger exponent. -/
lemma testFamily_mono {C C' : ℝ} (h : C ≤ C') {n : ℕ} (hn : 1 ≤ n) {P : FinProd} {τ : Type} [Fintype τ]
    {bad : τ → P.Outcome → Prop} (hT : TestFamily C n P bad) : TestFamily C' n P bad := by
  obtain ⟨I, loc, Mt, a, b, c, d, e⟩ := hT.exists_data
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) ^ C ≤ (n : ℝ) ^ C' := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hle' : (n : ℝ) ^ (-C') ≤ (n : ℝ) ^ (-C) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  refine ⟨I, loc, Mt, a, fun t ht => ⟨(b t ht).1.trans hle, (b t ht).2⟩, fun i => (c i).trans hle,
    d.trans hle, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := e t ht
  have hM : 0 ≤ Mt t := le_trans (by positivity) h1
  refine ⟨(mul_le_mul_of_nonneg_left hle' (by positivity)).trans h1,
    h2.trans (mul_le_mul_of_nonneg_left hle hM), h3.trans (Real.exp_le_exp.2 ?_)⟩
  have := mul_le_mul_of_nonneg_left hle' hM
  linarith

/-! ## Numerical conditions -/

/-- `p = A + B + C + a + 4`. -/
noncomputable def chP (a A B C : ℝ) : ℝ := A + B + C + a + 4

/-- Number of steps. -/
noncomputable def chJ (a A B C : ℝ) : ℕ :=
  ⌊2 * ((5 * (2 * A + 2 * C + 1) + 2 * chP a A B C + 5) + 1) / a⌋₊ + 1

/-- The constant `K` of the choice theorem. -/
noncomputable def chK (a A B C : ℝ) : ℝ := 4 * chJ a A B C * 8 ^ (chJ a A B C + 1) + 1

structure MainNum (a A B C : ℝ) (n : ℕ) : Prop where
  eight : 8 ≤ n
  glob : GlobNum C (chP a A B C) n
  cube : 4 * C ^ 3 ≤ (n : ℝ)
  steps : (8 * chJ a A B C * (4 * C)) ^ ((chJ a A B C : ℝ) / 2) ≤ (n : ℝ)
  rel : chK a A B C * (n : ℝ) ^ (-(a / 4)) ≤ 1
  mass : 2 * C * (2 ^ n * (n : ℝ) ^ C) ≤ Real.exp n * ((n : ℝ) ^ (-A) / 4)

lemma eventually_mainNum {a A B C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, MainNum a A B C n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => chK a A B C * (n : ℝ) ^ (-(a / 4))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < a / 4 by positivity)).comp hcast).const_mul
      (chK a A B C)
    simpa using this
  have hb : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A + C) (1 - Real.log 2) hb).comp hcast
  have hK : 0 < (8 * C)⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop 8, eventually_globNum (p := chP a A B C) hC,
    hcast.eventually_ge_atTop (4 * C ^ 3),
    hcast.eventually_ge_atTop ((8 * chJ a A B C * (4 * C)) ^ ((chJ a A B C : ℝ) / 2)),
    h1.eventually (ge_mem_nhds one_pos), h2.eventually (ge_mem_nhds hK)] with n h3 h4 h5 h6 h7 h8
  refine ⟨h3, h4, h5, h6, h7, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [Function.comp_apply] at h8
  have e1 : Real.exp (-(1 - Real.log 2) * n) = 2 ^ n * Real.exp (-n) := by
    have : (2 : ℝ) ^ n = Real.exp (Real.log 2 * n) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [this, ← Real.exp_add]; congr 1; ring
  rw [e1, Real.rpow_add hn0] at h8
  have h9 : (n : ℝ) ^ A * (n : ℝ) ^ C * (2 ^ n * Real.exp (-n)) * (8 * C) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 8 * C by linarith)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have e2 : Real.exp (n : ℝ) * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
  have e3 : (n : ℝ) ^ (-A) * (n : ℝ) ^ A = 1 := by
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  have hpos : 0 ≤ Real.exp n * ((n : ℝ) ^ (-A) / 4) := by positivity
  calc 2 * C * (2 ^ n * (n : ℝ) ^ C)
      = (Real.exp n * Real.exp (-n)) * ((n : ℝ) ^ (-A) * (n : ℝ) ^ A) *
          (2 * C * (2 ^ n * (n : ℝ) ^ C)) := by rw [e2, e3]; ring
    _ = Real.exp n * ((n : ℝ) ^ (-A) / 4) *
          ((n : ℝ) ^ A * (n : ℝ) ^ C * (2 ^ n * Real.exp (-n)) * (8 * C)) := by ring
    _ ≤ Real.exp n * ((n : ℝ) ^ (-A) / 4) * 1 := mul_le_mul_of_nonneg_left h9 hpos
    _ = _ := mul_one _

/-- Relative cost of the last correction. -/
lemma final_cost {a A B C : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) {n : ℕ}
    (hn : 8 ≤ n) :
    2 * (n : ℝ) ^ (C - chP a A B C) + 8 * (n : ℝ) ^ (B + 1) *
      (4 * (2 * (n : ℝ) ^ (-chP a A B C)) / (n : ℝ) ^ (-A) + 8 * (2 * (n : ℝ) ^ (C - chP a A B C))) ≤
      (n : ℝ) ^ (-(a / 4)) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : ∀ q : ℝ, q ≤ -a - 3 → (n : ℝ) ^ q ≤ (n : ℝ) ^ (-a - 3) := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hq
  set y := (n : ℝ) ^ (-a - 3) with hy
  have e1 : (n : ℝ) ^ (-chP a A B C) / (n : ℝ) ^ (-A) = (n : ℝ) ^ (A - chP a A B C) := by
    rw [← Real.rpow_sub hn0]; congr 1; ring
  have h1 : (n : ℝ) ^ (C - chP a A B C) ≤ y := hle _ (by unfold chP; linarith)
  have h2 : (n : ℝ) ^ (B + 1) * (n : ℝ) ^ (A - chP a A B C) ≤ y := by
    rw [← Real.rpow_add hn0]; exact hle _ (by unfold chP; linarith)
  have h3 : (n : ℝ) ^ (B + 1) * (n : ℝ) ^ (C - chP a A B C) ≤ y := by
    rw [← Real.rpow_add hn0]; exact hle _ (by unfold chP; linarith)
  have h4 : y * 512 ≤ (n : ℝ) ^ (-(a / 4)) := by
    have h5 : (512 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
      calc (512 : ℝ) = 8 ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn8 3
        _ = _ := by rw [← Real.rpow_natCast]; norm_num
    calc y * 512 ≤ y * (n : ℝ) ^ (3 : ℝ) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (n : ℝ) ^ (-a) := by rw [hy, ← Real.rpow_add hn0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hn0 _
  calc _ = 2 * (n : ℝ) ^ (C - chP a A B C) +
        64 * ((n : ℝ) ^ (B + 1) * ((n : ℝ) ^ (-chP a A B C) / (n : ℝ) ^ (-A))) +
        128 * ((n : ℝ) ^ (B + 1) * (n : ℝ) ^ (C - chP a A B C)) := by ring
    _ ≤ y * 512 := by rw [e1]; linarith
    _ ≤ _ := h4

/-! ## The theorem -/

namespace ChoiceSys

variable {n : ℕ} {α G : Type} [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G]
  {S : ChoiceSys n α (G × Bool)} {a A B C : ℝ}

/-- From a state where all the tests of the proof succeed to the corrected weight. -/
theorem correct_state (hS : S.Hyp a A C) (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hN : GrpNum a C n) (hM : MainNum a A B C n)
    (hlab : ∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = (S.lab v).1)
    (hbal : ∀ ω γ, ∑ v ∈ univ.filter (fun v => (S.lab v).1 = γ), sgn (S.pos v) * S.D ω v = 0)
    {cr : G → Prop} {m : G → ℝ}
    (hcalm : ∀ γ, ¬ cr γ → (∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = γ → S.lab u = S.lab v) ∧
      ∀ ω, S.bal γ ω = 0)
    (hcr : ∀ γ, cr γ → 0 < m γ) {ω : S.Pr.Outcome}
    (h1 : ∀ g v, wdeg S.Y v / 4 ≤ S.B g ω v)
    (h2 : ∀ g v, |S.gap g ω v| ≤ 2 * (n : ℝ) ^ (-(a / 4)) * wdeg S.Y v)
    (h3 : ∀ g z, |S.x g ω (chJ a A B C) z| ≤ (n : ℝ) ^ (-chP a A B C))
    (h4 : ∀ γ, cr γ → |S.bal γ ω - S.Pr.expect (S.bal γ)| ≤ m γ * (n : ℝ) ^ (-chP a A B C))
    (h5 : ∀ γ, cr γ → |S.crossBal γ ω| ≤ m γ * (n : ℝ) ^ (-chP a A B C))
    (hgap : ∀ l, HasGap (restrictTo (S.Z ω) (univ.filter fun v => S.lab v = l)) ((n : ℝ) ^ (-B)))
    (hmass : ∀ γ, cr γ → m γ * (n : ℝ) ^ (-C) ≤ crossMass (S.Z ω) S.lab γ) :
    ∃ W : Sym2 α → ℝ, IsWeight S.E W ∧ (∀ v, wdeg W v = S.D ω v) ∧
      ∀ e, |W e - S.Z ω e| ≤ chK a A B C * (n : ℝ) ^ (-(a / 4)) * S.Z ω e := by
  classical
  have hn1 : 1 ≤ n := by have := hM.eight; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set η := (n : ℝ) ^ (-(a / 4)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  set J := chJ a A B C with hJ
  set p := chP a A B C with hp
  have hZ := cd_Z_weight hS.data ω
  change IsWeight S.E (S.Z ω) at hZ
  set σ : α → ℝ := fun v => sgn (S.pos v) with hσdef
  have hσ1 : ∀ v, σ v = 1 ∨ σ v = -1 := fun v => sgn_eq _
  have hs2 : ∀ v, σ v * σ v = 1 := fun v => by rcases hσ1 v with h | h <;> rw [h] <;> norm_num
  have hsabs : ∀ v, |σ v| = 1 := fun v => by rcases hσ1 v with h | h <;> rw [h] <;> norm_num
  have hσ : ∀ u v, s(u, v) ∈ S.E → σ u = -σ v := fun u v h => sgn_adj (hS.data.edges u v h)
  have hδ : 2 * η ≤ 1 / 2 := by linarith [hN.low]
  have hdeg : ∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v := deg_Z_le hS hδ h2
  have hD0 : ∀ v, 0 ≤ S.D ω v := fun v => cd_dem_nonneg hS.data v ω
  have he : ∀ g v, |S.e g ω v| ≤ 2 * η * S.D ω v := fun g v => abs_e_le_D hS (h2 g) v
  -- the two flows
  have hflow := fun g => exists_flow hS hn1 (g := g) (ω := ω) (δ := 2 * η) (by positivity) (he g) hdeg
    (h1 g) J
  choose Φ hΦa hΦb hΦc hΦd using hflow
  set Ψ : α → α → ℝ := fun v u => Φ true v u + Φ false v u with hΨ
  set c₁ : ℝ := J * (8 ^ (J + 1) * (2 * η)) with hc₁
  have hΨa : ∀ v u, Ψ v u = -Ψ u v := fun v u => by
    simp only [hΨ]; rw [hΦa true v u, hΦa false v u]; ring
  have hΨb : ∀ v u, |Ψ v u| ≤ 2 * c₁ * S.Z ω s(v, u) := fun v u => by
    simp only [hΨ]
    refine (abs_add_le _ _).trans ?_
    linarith [hΦb true v u, hΦb false v u]
  have hΨ0 : ∀ v u, s(v, u) ∉ S.E → Ψ v u = 0 := fun v u h => by
    have := hΨb v u
    rw [hZ.off _ h, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let F : Sym2 α → ℝ := Sym2.lift ⟨fun v u => (σ v * Ψ v u + σ u * Ψ u v) / 2, fun v u => by
    beta_reduce; ring⟩
  have hF : ∀ v u, F s(v, u) = σ v * Ψ v u := fun v u => by
    change (σ v * Ψ v u + σ u * Ψ u v) / 2 = _
    by_cases h : s(v, u) ∈ S.E
    · rw [hΨa u v, hσ v u h]; ring
    · rw [hΨ0 v u h, hΨ0 u v (by rwa [Sym2.eq_swap])]; ring
  have hFb : ∀ e, |F e| ≤ 2 * c₁ * S.Z ω e := fun e => by
    induction e using Sym2.ind with
    | h v u => rw [hF, abs_mul, hsabs, one_mul]; exact hΨb v u
  have hFoff : ∀ e ∉ S.E, F e = 0 := fun e he' => by
    have := hFb e
    rw [hZ.off _ he', mul_zero] at this
    exact abs_nonpos_iff.1 this
  -- the remaining defect
  set ρ : α → ℝ := fun v => σ v * (S.x true ω J v + S.x false ω J v) with hρ
  have hdegF : ∀ v, wdeg (S.Z ω) v + ∑ u, F s(v, u) = S.D ω v - ρ v := fun v => by
    simp only [hF]
    rw [← mul_sum]
    simp only [hΨ, sum_add_distrib, hΦd]
    have e1 := sum_gap (S := S) ω v
    have e2 : ∀ g, σ v * S.e g ω v = S.el v ω * S.gap g ω v := fun g => by
      unfold e
      calc σ v * (sgn (S.pos v) * S.el v ω * S.gap g ω v) =
            (σ v * σ v) * (S.el v ω * S.gap g ω v) := by simp only [hσdef]; ring
        _ = _ := by rw [hs2, one_mul]
    have e3 : σ v * (S.e true ω v - S.x true ω J v + (S.e false ω v - S.x false ω J v)) =
        S.el v ω * (S.gap true ω v + S.gap false ω v) - ρ v := by
      simp only [hρ]
      rw [mul_add, mul_sub, mul_sub, e2, e2]; ring
    rw [e3, e1]; ring
  have hρb : ∀ v, |ρ v| ≤ 2 * (n : ℝ) ^ (-p) := fun v => by
    simp only [hρ]
    rw [abs_mul, hsabs, one_mul]
    linarith [abs_add_le (S.x true ω J v) (S.x false ω J v), h3 true v, h3 false v]
  have hρ0 : ∀ v, S.D ω v = 0 → ρ v = 0 := fun v hv => by
    have hx0 : ∀ g, S.x g ω J v = 0 := fun g => by
      have := abs_x_le hS hn1 (δ := 2 * η) (by positivity) (he g) hdeg J v
      rw [hv, mul_zero] at this
      exact abs_nonpos_iff.1 this
    simp only [hρ]; rw [hx0, hx0]; ring
  -- `H = Z + F` and its balances
  set H : Sym2 α → ℝ := fun e => S.Z ω e + F e with hH
  have hHoff : ∀ e ∉ S.E, H e = 0 := fun e he' => by
    simp only [hH]; rw [hZ.off _ he', hFoff _ he', add_zero]
  have hHd : ∀ v, ∑ u, H s(v, u) = S.D ω v - ρ v := fun v => by
    rw [← hdegF v]; simp only [hH]; rw [sum_add_distrib]; rfl
  have hρH : ∀ v, σ v * ρ v = σ v * S.D ω v - σ v * ∑ u, H s(v, u) := fun v => by rw [hHd]; ring
  have hbalρ : ∀ γ, ∑ v ∈ univ.filter (fun v => (S.lab v).1 = γ), σ v * ρ v = 0 := fun γ => by
    simp only [hρH]
    rw [sum_sub_distrib, hbal ω γ, zero_sub, neg_eq_zero]
    refine Eq.trans (sum_congr rfl fun v hv => ?_)
      (sum_signed_inner hHoff hσ (univ.filter fun v => (S.lab v).1 = γ))
    congr 1
    refine (sum_subset (filter_subset _ _) fun u _ hu => hHoff _ fun hE => hu ?_).symm
    exact mem_filter.2 ⟨mem_univ _, by rw [← hlab v u hE]; exact (mem_filter.1 hv).2⟩
  -- the balance of `ρ` on the region `false` of `γ`
  have hsplit : ∀ γ (R : Sym2 α → ℝ), (∀ e ∉ S.E, R e = 0) →
      ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)), σ v * ∑ u, R s(v, u) =
        ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)),
          ∑ u ∈ univ.filter (fun u => S.lab u = (γ, true)), σ v * R s(v, u) := by
    intro γ R hR
    have e1 : ∀ v ∈ univ.filter (fun v => S.lab v = (γ, false)), ∑ u, R s(v, u) =
        ∑ u ∈ univ.filter (fun u => S.lab u = (γ, false)), R s(v, u) +
          ∑ u ∈ univ.filter (fun u => S.lab u = (γ, true)), R s(v, u) := fun v hv => by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases hE : s(v, u) ∈ S.E
      · have e2 : (S.lab u).1 = γ := by rw [← hlab v u hE, (mem_filter.1 hv).2]
        cases hb : (S.lab u).2
        · rw [if_pos (Prod.ext e2 hb), if_neg fun h => by rw [h] at hb; simp at hb, add_zero]
        · rw [if_neg fun h => by rw [h] at hb; simp at hb, if_pos (Prod.ext e2 hb), zero_add]
      · rw [hR _ hE]; simp
    have e3 : ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)), σ v * ∑ u, R s(v, u) =
        ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)),
          (σ v * ∑ u ∈ univ.filter (fun u => S.lab u = (γ, false)), R s(v, u) +
            ∑ u ∈ univ.filter (fun u => S.lab u = (γ, true)), σ v * R s(v, u)) :=
      sum_congr rfl fun v hv => by
        rw [e1 v hv, mul_add, mul_sum (univ.filter _)]
        simp only [mul_sum]
    rw [e3, sum_add_distrib, sum_signed_inner hR hσ, zero_add]
  have hpairs : ∀ γ (R : α → α → ℝ), (∀ v u, s(v, u) ∉ S.E → R v u = 0) →
      ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)),
        ∑ u ∈ univ.filter (fun u => S.lab u = (γ, true)), R v u =
        ∑ q ∈ S.crossPairs γ, R q.1 q.2 := by
    intro γ R hR
    rw [← sum_product']
    symm
    refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
    · obtain ⟨e1, e2, -⟩ := (mem_filter.1 hq).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, e1⟩, mem_filter.2 ⟨mem_univ _, e2⟩⟩
    · obtain ⟨e1, e2⟩ := mem_product.1 hq
      exact hR _ _ fun hE => hq' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 e1).2, (mem_filter.1 e2).2, hE⟩)
  set β : G → ℝ := fun γ => ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)), σ v * ρ v with hβ
  have hβval : ∀ γ, β γ = S.bal γ ω - ∑ q ∈ S.crossPairs γ, σ q.1 * S.Z ω s(q.1, q.2) := fun γ => by
    simp only [hβ, hρH]
    rw [sum_sub_distrib, hsplit γ H hHoff,
      hpairs γ (fun v u => σ v * H s(v, u)) fun v u h => by rw [hHoff _ h, mul_zero]]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨e1, e2, -⟩ := (mem_filter.1 hq).2
    have e3 : S.lab q.2 ≠ S.lab q.1 := by rw [e1, e2]; simp
    simp only [hH]
    rw [hF]
    simp only [hΨ]
    rw [hΦc true _ _ e3, hΦc false _ _ e3]; ring
  have hβcr : ∀ γ, cr γ → |β γ| ≤ 2 * (m γ * (n : ℝ) ^ (-p)) := fun γ hγ => by
    have e1 : S.Pr.expect (S.bal γ) = ∑ q ∈ S.crossPairs γ, σ q.1 * S.Y s(q.1, q.2) := by
      rw [expect_bal hS]
      have := hsplit γ S.Y hS.data.weight.off
      rw [hpairs γ (fun v u => σ v * S.Y s(v, u)) fun v u h => by
        rw [hS.data.weight.off _ h, mul_zero]] at this
      exact this
    have e2 : β γ = (S.bal γ ω - S.Pr.expect (S.bal γ)) - S.crossBal γ ω := by
      rw [hβval, e1]
      unfold crossBal
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    linarith [h4 γ hγ, h5 γ hγ]
  have hβcalm : ∀ γ, ¬ cr γ → β γ = 0 := fun γ hγ => by
    obtain ⟨e1, e2⟩ := hcalm γ hγ
    have e3 : S.crossPairs γ = ∅ := filter_eq_empty_iff.2 fun q _ hq => by
      have := e1 _ _ hq.2.2 (by rw [hq.1])
      rw [hq.1, hq.2.1] at this; simp at this
    rw [hβval, e2, e3, sum_empty, sub_zero]
  -- crossing coefficients
  set θ : G → ℝ := fun γ => β γ / crossMass (S.Z ω) S.lab γ with hθ
  have hmpos : ∀ γ, cr γ → 0 < crossMass (S.Z ω) S.lab γ := fun γ hγ =>
    (mul_pos (hcr γ hγ) (Real.rpow_pos_of_pos hn0 _)).trans_le (hmass γ hγ)
  have hθeq : ∀ γ, θ γ * crossMass (S.Z ω) S.lab γ = β γ := fun γ => by
    by_cases hγ : cr γ
    · exact div_mul_cancel₀ _ (hmpos γ hγ).ne'
    · simp only [hθ]; rw [hβcalm γ hγ]; simp
  have hθb : ∀ γ, |θ γ| ≤ 2 * (n : ℝ) ^ (C - p) := fun γ => by
    by_cases hγ : cr γ
    · simp only [hθ]
      rw [abs_div, abs_of_pos (hmpos γ hγ), div_le_iff₀ (hmpos γ hγ)]
      refine (hβcr γ hγ).trans ?_
      calc 2 * (m γ * (n : ℝ) ^ (-p)) = 2 * (n : ℝ) ^ (C - p) * (m γ * (n : ℝ) ^ (-C)) := by
            have : (n : ℝ) ^ (-p) = (n : ℝ) ^ (C - p) * (n : ℝ) ^ (-C) := by
              rw [← Real.rpow_add hn0]; congr 1; ring
            rw [this]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmass γ hγ) (by positivity)
    · simp only [hθ]; rw [hβcalm γ hγ, zero_div, abs_zero]; positivity
  -- total demand
  have hcard : (Fintype.card α : ℝ) ≤ 2 ^ n * (n : ℝ) ^ C := by
    have e1 : (Fintype.card α : ℝ) =
        ∑ x : V n, ((univ.filter fun v => S.pos v = x).card : ℝ) := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := S.pos) (t := univ) fun _ _ => by simp]
      push_cast; rfl
    rw [e1]
    calc _ ≤ ∑ _x : V n, (n : ℝ) ^ C :=
          sum_le_sum fun x _ => le_trans (le_of_eq (by congr!)) (hS.data.copies x)
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have htot : ∑ v, 2 * S.D ω v ≤ Real.exp n * ((n : ℝ) ^ (-A) / 4) := by
    calc ∑ v, 2 * S.D ω v ≤ ∑ _v : α, 2 * C :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (cd_dem_le hS.data v ω) two_pos.le
      _ = 2 * C * Fintype.card α := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ 2 * C * (2 ^ n * (n : ℝ) ^ C) := mul_le_mul_of_nonneg_left hcard (by linarith)
      _ ≤ _ := hM.mass
  obtain ⟨L, hLd, hLb⟩ := final_correction hZ hσ1 hσ hlab hn1 hB hD0
    (Real.rpow_pos_of_pos hn0 (-A)) (fun v => hS.data.dem_low v ω) hdeg
    (fun v => hor_low hS (h1 true v)) htot hgap (r₀ := 2 * (n : ℝ) ^ (-p)) (by positivity) hρb hρ0
    hbalρ θ hθeq (κ := 2 * (n : ℝ) ^ (C - p)) (by positivity) hθb
  have hcost := final_cost ha hA hB (by linarith : 0 ≤ C) hM.eight (a := a)
  rw [← hp, ← hη] at hcost
  have hLe : ∀ e, |L e| ≤ η * S.Z ω e := fun e =>
    (hLb e).trans (mul_le_mul_of_nonneg_right hcost (hZ.nonneg e))
  have htotal : ∀ e, |F e + L e| ≤ chK a A B C * η * S.Z ω e := fun e => by
    have e1 : chK a A B C * η = 2 * c₁ + η := by
      unfold chK; rw [hc₁, ← hJ]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith [hFb e, hLe e]
  refine ⟨fun e => S.Z ω e + (F e + L e), ⟨fun e => ?_, fun e he' => ?_⟩, fun v => ?_, fun e => ?_⟩
  · have e1 := (abs_le.1 (htotal e)).1
    have e2 := mul_le_mul_of_nonneg_right hM.rel (hZ.nonneg e)
    linarith
  · have e1 := htotal e
    rw [hZ.off _ he', mul_zero] at e1
    change S.Z ω e + (F e + L e) = 0
    rw [hZ.off _ he', abs_nonpos_iff.1 e1, add_zero]
  · unfold wdeg
    rw [sum_add_distrib, sum_add_distrib, hLd]
    have := hdegF v
    unfold wdeg at this
    linarith
  · change |S.Z ω e + (F e + L e) - S.Z ω e| ≤ _
    rw [add_sub_cancel_left]; exact htotal e

end ChoiceSys

/-- **The choice theorem**, for at most `n^C` graphs with the same variables. `lab v = (γ, b)`: graph and
region of `v`. `cr γ` says that `γ` has crossing edges; `m γ` is then its number of vertical free edges.
The constants depend on `a, A, B, C` only. -/
theorem choice_labelled {a A B C : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) :
    ∃ (K : ℝ) (n₁ : ℕ), 0 < K ∧ ∀ n ≥ n₁, ∀ (α G : Type) (_ : Fintype α) (_ : DecidableEq α)
      (_ : Fintype G) (_ : DecidableEq G) (S : ChoiceSys n α (G × Bool)) (τ : Type) (_ : Fintype τ)
      (bad : τ → S.Pr.Outcome → Prop) (cr : G → Prop) (m : G → ℝ),
      ChoiceData a A C S.pos S.E S.Y S.Pr S.ix S.el S.cc →
      (Fintype.card G : ℝ) ≤ (n : ℝ) ^ C →
      (∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = (S.lab v).1) →
      (∀ v, ∃ x, ∀ u, s(v, u) ∈ S.E → S.lab u ≠ S.lab v → S.pos u = x) →
      (∀ ω γ, ∑ v ∈ univ.filter (fun v => (S.lab v).1 = γ), sgn (S.pos v) * S.D ω v = 0) →
      TestFamily C n S.Pr bad →
      (∀ γ, ¬ cr γ → (∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = γ → S.lab u = S.lab v) ∧
        ∀ ω, S.bal γ ω = 0) →
      (∀ γ, cr γ → S.Crossed C γ (m γ)) →
      (∀ ω, (∀ t, ¬ bad t ω) → (∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v) →
        (∀ l, HasGap (restrictTo (S.Z ω) (univ.filter fun v => S.lab v = l)) ((n : ℝ) ^ (-B))) ∧
        ∀ γ, cr γ → m γ * (n : ℝ) ^ (-C) ≤ crossMass (S.Z ω) S.lab γ) →
      ∃ (ω : S.Pr.Outcome) (W : Sym2 α → ℝ), (∀ t, ¬ bad t ω) ∧
        (∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v) ∧ IsWeight S.E W ∧ (∀ v, wdeg W v = S.D ω v) ∧
        ∀ e, |W e - S.Z ω e| ≤ K * (n : ℝ) ^ (-(a / 4)) * S.Z ω e := by
  classical
  set p := chP a A B C with hp
  set J := chJ a A B C with hJ
  have hp0 : 0 < p := by rw [hp]; unfold chP; linarith
  -- common exponent of the four families of tests
  set κ : ℝ := C + (C + 1) * ((J + 1 : ℕ) : ℝ) + 2 + (2 * p + 5 * C + 4) with hκ
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hJc : (C + 1) * ((J + 1 : ℕ) : ℝ) = (C + 1) * J + (C + 1) := by push_cast; ring
  have hCJ : 0 ≤ (C + 1) * (J : ℝ) := by positivity
  obtain ⟨n₂, h₂⟩ := exists_coloring (a := a) (A := A) ha hC
  obtain ⟨n₃, h₃⟩ := toolTests (κ + 1 + 1) (by rw [hκ, hJc]; linarith)
  obtain ⟨n₄, h₄⟩ := eventually_atTop.1 (eventually_mainNum (A := A) (B := B) ha hC)
  refine ⟨chK a A B C, max n₂ (max n₃ n₄), by unfold chK; positivity, ?_⟩
  intro n hn α G _ _ _ _ S τ _ bad cr m hd hG hlab hcross hbal hfam hcalm hcr hgood
  obtain ⟨hN, hcol⟩ := h₂ n ((le_max_left _ _).trans hn)
  have hn₃ : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hM := h₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn8 := hM.eight
  have hn1N : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1N
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hC0 : 0 ≤ C := by linarith
  -- fix the colors
  obtain ⟨c, hc⟩ := hcol α inferInstance inferInstance S.pos S.E S.Y S.Pr S.ix S.el S.cc
    (G × Bool) S.lab hd hcross
  let S' : ChoiceSys n α (G × Bool) := { S with c := c }
  have hS : S'.Hyp a A C := ⟨hd, hcross⟩
  -- the four families
  have hF1 : TestFamily κ n S.Pr bad :=
    testFamily_mono (by rw [hκ, hJc]; linarith) hn1N hfam
  let bad₂ : α × (Bool × Bool) → S.Pr.Outcome → Prop := fun t ω =>
    if t.2.1 = true then S'.B t.2.2 ω t.1 < wdeg S.Y t.1 / 4
    else 2 * (n : ℝ) ^ (-(a / 4)) * wdeg S.Y t.1 < |S'.gap t.2.2 ω t.1|
  have hF2 : TestFamily κ n S.Pr bad₂ := by
    refine testFamily_mono (C := C + (C + 1) * (1 : ℕ) + 2) ?_ hn1N
      (testFamily_of_balls (by omega) hC0 hd.degree S.Pr S.ix hd.var_card 1 (by norm_num) ?_ bad₂
        (fun t ω η h => ?_) fun t => ?_)
    · rw [hκ, hJc]; push_cast; linarith
    · have : Fintype.card (Bool × Bool) = 4 := by decide
      rw [this]
      calc ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn2 2
        _ = (n : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    · have e1 : S'.B t.2.2 ω t.1 = S'.B t.2.2 η t.1 := ChoiceSys.B_dep hS t.2.2 t.1 ω η h
      have e2 : S'.gap t.2.2 ω t.1 = S'.gap t.2.2 η t.1 := ChoiceSys.gap_dep hS t.2.2 t.1 ω η h
      simp only [bad₂]; rw [e1, e2]
    · by_cases ht : t.2.1 = true
      · simp only [bad₂, if_pos ht]
        exact ChoiceSys.prob_B_lt hS hN (fun v g => by convert hc v g) t.2.2 t.1
      · simp only [bad₂, if_neg ht]
        exact ChoiceSys.prob_gap_lt hS hN t.2.2 t.1
  let bad₃ : α × Bool → S.Pr.Outcome → Prop := fun t ω => (n : ℝ) ^ (-p) < |S'.x t.2 ω J t.1|
  have hF3 : TestFamily κ n S.Pr bad₃ := by
    refine testFamily_mono (C := C + (C + 1) * ((J + 1 : ℕ) : ℝ) + 1) ?_ hn1N
      (testFamily_of_balls (by omega) hC0 hd.degree S.Pr S.ix hd.var_card (J + 1) zero_le_one ?_ bad₃
        (fun t ω η h => ?_) fun t => ?_)
    · rw [hκ]; linarith
    · rw [Fintype.card_bool, Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ n)
    · have e1 : S'.x t.2 ω J t.1 = S'.x t.2 η J t.1 := ChoiceSys.x_dep hS t.2 J t.1 ω η h
      simp only [bad₃]; rw [e1]
    · exact (ChoiceSys.prob_x_le hS hn8 ha hC hA.le hM.cube hp0 hJ hM.steps t.2 t.1).trans
        (two_exp_le hn2)
  let bad₄ : {γ // cr γ} × Bool → S.Pr.Outcome → Prop := fun t ω =>
    if t.2 = true then m t.1 * (n : ℝ) ^ (-p) < |S'.bal t.1 ω - S.Pr.expect (S'.bal t.1)|
    else m t.1 * (n : ℝ) ^ (-p) < |S'.crossBal t.1 ω|
  have hcr' : ∀ γ, cr γ → S'.Crossed C γ (m γ) := fun γ hγ =>
    ⟨(hcr γ hγ).big, (hcr γ hγ).pairs, (hcr γ hγ).reads⟩
  have hF4 : TestFamily κ n S.Pr bad₄ := by
    have hread : ∀ t : {γ // cr γ} × Bool, ∃ I : Finset S.Pr.ι,
        (I.card : ℝ) ≤ m t.1 * (n : ℝ) ^ (C + 1) ∧ S.Pr.DependsOn (bad₄ t) I := by
      rintro ⟨⟨γ, hγ⟩, b⟩
      have hm0 : 0 < m γ := lt_of_lt_of_le (by positivity) (hcr γ hγ).big
      have e0 : m γ * (n : ℝ) ^ C + m γ * (n : ℝ) ^ C ≤ m γ * (n : ℝ) ^ (C + 1) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
        have : 0 ≤ m γ * (n : ℝ) ^ C := by positivity
        nlinarith
      have e0' : 0 ≤ m γ * (n : ℝ) ^ C := by positivity
      cases b
      · refine ⟨(S'.crossPairs γ).image (fun q => S.ix q.1) ∪
          (S'.crossPairs γ).image (fun q => S.ix q.2), ?_, fun ω η h => ?_⟩
        · have e1 : (((S'.crossPairs γ).image (fun q => S.ix q.1) ∪
              (S'.crossPairs γ).image (fun q => S.ix q.2)).card : ℝ) ≤
              (S'.crossPairs γ).card + (S'.crossPairs γ).card := by
            exact_mod_cast (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
          exact e1.trans ((add_le_add (hcr' γ hγ).pairs (hcr' γ hγ).pairs).trans e0)
        · have e2 : S'.crossBal γ ω = S'.crossBal γ η := sum_congr rfl fun q hq => by
            have e3 : S'.Z ω s(q.1, q.2) = S'.Z η s(q.1, q.2) := by
              unfold ChoiceSys.Z
              rw [choiceZ_mk, choiceZ_mk,
                ChoiceSys.el_congr hS (h _ (mem_coe.2 (mem_union_left _ (mem_image_of_mem _ hq)))),
                ChoiceSys.el_congr hS (h _ (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hq))))]
            rw [e3]
          simp only [bad₄, e2, Bool.false_eq_true, if_false]
      · obtain ⟨I, hI, hdep⟩ := (hcr' γ hγ).reads
        refine ⟨I, hI.trans (by linarith), fun ω η h => ?_⟩
        have e2 : S'.bal γ ω = S'.bal γ η := hdep ω η h
        simp only [bad₄, e2, if_true]
    choose I hI hdep using hread
    have hκ1 : C + 1 ≤ κ := by rw [hκ, hJc]; linarith
    have hκ2 : 2 * p + 5 * C + 4 ≤ κ := by rw [hκ, hJc]; linarith
    refine ⟨I, fun _ => False, fun t => m t.1, hdep, fun t ht => absurd ht id, fun i => ?_, ?_,
      fun t _ => ?_⟩
    · simp; positivity
    · have e1 : ((univ.filter fun _ : {γ // cr γ} × Bool => ¬ False).card : ℝ) ≤
          Fintype.card G * 2 := by
        have e2 : (univ.filter fun _ : {γ // cr γ} × Bool => ¬ False).card ≤ Fintype.card G * 2 := by
          refine (card_le_univ _).trans ?_
          rw [Fintype.card_prod, Fintype.card_bool]
          exact Nat.mul_le_mul_right 2 (Fintype.card_subtype_le _)
        exact_mod_cast e2
      refine le_trans (le_of_eq (by congr!)) (e1.trans ?_)
      calc (Fintype.card G : ℝ) * 2 ≤ (n : ℝ) ^ C * n := mul_le_mul hG hn2 (by norm_num) (by positivity)
        _ = (n : ℝ) ^ (C + 1) := by rw [Real.rpow_add hn0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hκ1
    · have hγ := t.1.2
      have hbig := (hcr' t.1 hγ).big
      have hm0 : 0 < m t.1 := lt_of_lt_of_le (by positivity) hbig
      refine ⟨?_, (hI t).trans ?_, ?_⟩
      · refine le_trans ?_ hbig
        refine mul_le_of_le_one_right (by positivity) ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hκ1) hm0.le
      · have e1 : Real.exp (-m t.1 * (n : ℝ) ^ (-(2 * p + 5 * C + 4))) ≤
            Real.exp (-(m t.1) * (n : ℝ) ^ (-κ)) := by
          rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hm0.le
        refine le_trans ?_ e1
        by_cases ht : t.2 = true
        · simp only [bad₄, if_pos ht]
          exact ChoiceSys.prob_bal_lt hS hC hM.glob (hcr' t.1 hγ)
        · simp only [bad₄, if_neg ht]
          exact ChoiceSys.prob_crossBal_lt hS hC hM.glob (hcr' t.1 hγ) ha
  -- a state where every test succeeds
  obtain ⟨ω, hω⟩ := h₃ n hn₃ S.Pr _ inferInstance _
    (testFamily_sum (by omega) (testFamily_sum (by omega) hF1 hF2) (testFamily_sum (by omega) hF3 hF4))
  have w1 : ∀ t, ¬ bad t ω := fun t => hω (Sum.inl (Sum.inl t))
  have w2 : ∀ t, ¬ bad₂ t ω := fun t => hω (Sum.inl (Sum.inr t))
  have w3 : ∀ t, ¬ bad₃ t ω := fun t => hω (Sum.inr (Sum.inl t))
  have w4 : ∀ t, ¬ bad₄ t ω := fun t => hω (Sum.inr (Sum.inr t))
  have v1 : ∀ g v, wdeg S'.Y v / 4 ≤ S'.B g ω v := fun g v => by
    have := w2 (v, (true, g)); simpa only [bad₂, if_true, not_lt] using this
  have v2 : ∀ g v, |S'.gap g ω v| ≤ 2 * (n : ℝ) ^ (-(a / 4)) * wdeg S'.Y v := fun g v => by
    have := w2 (v, (false, g))
    simpa only [bad₂, Bool.false_eq_true, if_false, not_lt] using this
  have hdeg : ∀ v, wdeg (S'.Z ω) v ≤ 2 * S'.D ω v :=
    ChoiceSys.deg_Z_le hS (by linarith [hN.low]) v2
  obtain ⟨hgap, hmass⟩ := hgood ω w1 hdeg
  obtain ⟨W, hW, hWd, hWe⟩ := ChoiceSys.correct_state (cr := cr) (m := m) hS ha hA.le hB.le hC hN hM
    hlab (fun ω γ => hbal ω γ) hcalm
    (fun γ hγ => lt_of_lt_of_le (by positivity) (hcr γ hγ).big) v1 v2
    (fun g z => not_lt.1 (w3 (z, g)))
    (fun γ hγ => by
      have := w4 (⟨γ, hγ⟩, true); simpa only [bad₄, if_true, not_lt] using this)
    (fun γ hγ => by
      have := w4 (⟨γ, hγ⟩, false)
      simpa only [bad₄, Bool.false_eq_true, if_false, not_lt] using this)
    (fun l => hgap l) hmass
  exact ⟨ω, W, w1, hdeg, hW, hWd, hWe⟩

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs

/-- **The choice theorem** for one graph, as stated in `RuskeySavage/Statements/ChoiceAndCuts`. -/
theorem toolChoice : ToolChoice := by
  classical
  intro a A B C ha hA hB hC
  obtain ⟨K, n₁, hK, h⟩ := choice_labelled ha hA hB hC
  refine ⟨K, max n₁ 1, hK, ?_⟩
  intro n hn o m α _ _ pos E Y Pr ix el cc τ _ bad hd hm hbal hfam hgood hcr
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let S : ChoiceSys n α (Unit × Bool) :=
    { pos := pos, E := E, Y := Y, Pr := Pr, ix := ix, el := el, cc := cc
      lab := fun v => ((), regBit o (pos v)), c := fun _ => false }
  have hlabv : ∀ v b, S.lab v = ((), b) ↔ regBit o (pos v) = b := fun v b => by
    simp only [S, Prod.mk.injEq, true_and]
  -- in two regions, a crossing edge has direction `s`
  have hflip : ∀ s, o = some s → ∀ u v, s(u, v) ∈ E → pos u s ≠ pos v s → pos v = fl s (pos u) := by
    intro s hs u v he hne
    obtain ⟨i, hi⟩ := adj_iff_flip.1 (hd.edges u v he)
    have hi' : pos v = fl i (pos u) := hi
    have : s = i := by
      by_contra h1; exact hne (by rw [hi', fl_other h1])
    rw [this]; exact hi'
  have hreg : ∀ s, o = some s → ∀ v, regBit o (pos v) = pos v s := fun s hs v => by subst hs; rfl
  -- crossing pairs and crossing edges
  have hinj : ∀ s, o = some s → Set.InjOn (fun q : α × α => s(q.1, q.2))
      (S.crossPairs () : Set (α × α)) := by
    intro s hs q hq q' hq' hqq
    obtain ⟨h1, h2, -⟩ := (mem_filter.1 (mem_coe.1 hq)).2
    obtain ⟨h1', h2', -⟩ := (mem_filter.1 (mem_coe.1 hq')).2
    rcases Sym2.eq_iff.1 hqq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · rw [h3, h2'] at h1; simp at h1
  have himg : ∀ s, o = some s → (S.crossPairs ()).image (fun q : α × α => s(q.1, q.2)) =
      E.filter fun e => ∃ u v, e = s(u, v) ∧ pos u s ≠ pos v s := by
    intro s hs
    ext e
    rw [mem_image, mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hq).2
      rw [hlabv, hreg s hs] at h1 h2
      exact ⟨h3, q.1, q.2, rfl, by rw [h1, h2]; simp⟩
    · rintro ⟨he, u, v, rfl, hne⟩
      cases hu : pos u s
      · refine ⟨(u, v), mem_filter.2 ⟨mem_univ _, (hlabv u false).2 (by rw [hreg s hs, hu]),
          (hlabv v true).2 (by rw [hreg s hs]; rw [hu] at hne; simpa using Ne.symm hne), he⟩, rfl⟩
      · refine ⟨(v, u), mem_filter.2 ⟨mem_univ _,
          (hlabv v false).2 (by rw [hreg s hs]; rw [hu] at hne; simpa using Ne.symm hne),
          (hlabv u true).2 (by rw [hreg s hs, hu]), by rw [Sym2.eq_swap]; exact he⟩, Sym2.eq_swap⟩
  obtain ⟨ω, W, g1, g2, g3, g4, g5⟩ := h n ((le_max_left _ _).trans hn) α Unit inferInstance
    inferInstance inferInstance inferInstance S τ inferInstance bad (fun _ => o ≠ none) (fun _ => m)
    hd (by
      rw [Fintype.card_unit]; push_cast
      exact Real.one_le_rpow (by exact_mod_cast hn1) (by linarith))
    (fun _ _ _ => rfl) (fun v => by
      cases ho : o with
      | none => exact ⟨pos v, fun u _ hne => absurd (by simp only [S, ho]; rfl) hne⟩
      | some s =>
        refine ⟨fl s (pos v), fun u he hne => ?_⟩
        refine hflip s ho v u he fun h1 => hne ?_
        simp only [S]; rw [hreg s ho, hreg s ho, h1])
    (fun ω γ => by
      have : (univ.filter fun v => (S.lab v).1 = γ) = univ := filter_true_of_mem fun _ _ => rfl
      rw [this]; exact hbal ω) hfam
    (fun γ hγ => by
      have ho : o = none := not_not.1 hγ
      have h1 : ∀ v, S.lab v = ((), false) := fun v => by simp only [S, ho]; rfl
      refine ⟨fun u v _ _ => by rw [h1, h1], fun ω => ?_⟩
      unfold ChoiceSys.bal
      rw [filter_true_of_mem fun v _ => h1 v]; exact hbal ω)
    (fun γ hγ => by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hγ
      obtain ⟨h1, I, hI, hdep⟩ := hcr s hs
      refine ⟨?_, ?_, I, hI, ?_⟩
      · exact hm hγ
      · refine le_trans ?_ h1
        rw [← card_image_of_injOn (hinj s hs), himg s hs]
      · intro ω η he
        have h2 := hdep ω η he
        have h3 : (univ.filter fun v => S.lab v = ((), false)) =
            univ.filter fun v => pos v s = false :=
          filter_congr fun v _ => by rw [hlabv, hreg s hs]
        unfold ChoiceSys.bal
        change ∑ v ∈ univ.filter (fun v => S.lab v = ((), false)), _ =
          ∑ v ∈ univ.filter (fun v => S.lab v = ((), false)), _
        rw [h3]
        convert h2 <;> rfl)
    (fun ω hω hdeg => by
      obtain ⟨h1, h2⟩ := hgood ω hω hdeg
      refine ⟨fun l => ?_, fun γ hγ => ?_⟩
      · obtain ⟨⟨⟩, b⟩ := l
        cases ho : o with
        | some s =>
          have h3 : (univ.filter fun v => S.lab v = ((), b)) =
              univ.filter fun v => pos v ∈ region o b :=
            filter_congr fun v _ => by rw [hlabv, hreg s ho, ho, mem_region_some]
          have h4 := h1 b
          rw [h3]
          convert h4; rfl
        | none =>
          cases b
          · have h3 : (univ.filter fun v => S.lab v = ((), false)) =
                univ.filter fun v => pos v ∈ region o false :=
              filter_congr fun v _ => by rw [hlabv, ho, region_none]; simp [regBit]
            have h4 := h1 false
            rw [h3]
            convert h4; rfl
          · have h3 : (univ.filter fun v => S.lab v = ((), true)) = (∅ : Finset α) :=
              filter_eq_empty_iff.2 fun v _ hv => by
                rw [hlabv, ho] at hv; simp [regBit] at hv
            rw [h3]
            refine hasGap_of_subsingleton (isWeight_restrictTo (cd_Z_weight hd ω) ∅)
              (fun u v hu _ => absurd (wdeg_restrictTo_of_notMem _ (notMem_empty u)) hu) _
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hγ
        refine (h2 s hs).trans (le_of_eq ?_)
        have h3 : ∑ e ∈ E.filter (fun e => ∃ u v, e = s(u, v) ∧ pos u s ≠ pos v s),
            choiceZ Y el cc ω e = ∑ q ∈ S.crossPairs (), choiceZ Y el cc ω s(q.1, q.2) := by
          rw [← himg s hs, sum_image (hinj s hs)]
        have h4 : crossMass (S.Z ω) S.lab () =
            ∑ q ∈ S.crossPairs (), choiceZ Y el cc ω s(q.1, q.2) := by
          unfold crossMass
          rw [← sum_product']
          symm
          refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
          · obtain ⟨e1, e2, -⟩ := (mem_filter.1 hq).2
            exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, e1⟩, mem_filter.2 ⟨mem_univ _, e2⟩⟩
          · obtain ⟨e1, e2⟩ := mem_product.1 hq
            exact (cd_Z_weight hd ω).off _ fun hE => hq' (mem_filter.2
              ⟨mem_univ _, (mem_filter.1 e1).2, (mem_filter.1 e2).2, hE⟩)
        rw [h4, ← h3])
  exact ⟨ω, W, g1, g2, g3, g4, g5⟩

end Combined
