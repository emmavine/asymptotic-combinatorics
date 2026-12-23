module

public import OneFactorizations.Glue
public import OneFactorizations.SparseFormula

@[expose] public section

/-!
# The intermediate statements and the final argument

The intermediate statements are written as propositions about the objects of `Defs.lean` and proved in the other files.
Here: `b → ∞`, the final argument `K = o(1)` and `Col(K_N) ∼ P_d`.
-/

namespace OneFactorizations

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

/-- `d = N - 1` for `N = 2n`. -/
abbrev dg (n : ℕ) : ℕ := 2 * n - 1

/-- `p = j / d`. -/
def pdens (n j : ℕ) : ℝ := j / dg n

/-! ## Statements of the intermediate results -/

/-- Prescribed edges:
`μ_j(F ⊂ H) / p^e = 1 - α (1/j - 1/d) + O_F(j^{-2} + N^{-3/2})` for `b ≤ j ≤ d`. -/
def InclusionExpansion : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ φ : Fin v ↪ Fin (2 * n),
      |Emu (2 * n) j (fun G => if H.map φ ≤ G then 1 else 0) / pdens n j ^ H.edgeFinset.card -
          (1 - (∑ x, ((H.degree x).choose 2 : ℝ)) * (1 / j - 1 / dg n))| ≤
        C * (((j : ℝ) ^ 2)⁻¹ + ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))

/-- Concentration summed over the degrees. -/
def Concentration : Prop :=
  Tendsto (fun n => ∑ j ∈ Icc (bsize n) (dg n - bsize n),
    Emu (2 * n) j fun G => |(Z G : ℝ) / zbar (2 * n) j - 1|) atTop (𝓝 0)

/-- `Y = A_H / p - 1` off the diagonal. -/
def Ymat {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) (u v : Fin N) : ℝ :=
  if u = v then 0 else (if G.Adj u v then p⁻¹ else 0) - 1

/-- The norm bound `‖Y/N‖_op ≤ j^{-1/3}`. -/
def NormBound (n j : ℕ) (G : SimpleGraph (Fin (2 * n))) : Prop :=
  ∀ x : Fin (2 * n) → ℝ,
    ∑ u, (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * x v) ^ 2 ≤
      ((j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2

def NormTailRegular : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    Emu (2 * n) j (fun G => if NormBound n j G then 0 else 1) ≤ C * (((2 * n : ℕ) : ℝ) ^ K)⁻¹

def NormTailColours : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ facts (2 * n) (dg n), ∀ j, bsize n ≤ j → j ≤ dg n →
    avgSub j F (fun G => if NormBound n j G then 0 else 1) ≤ C * (((2 * n : ℕ) : ℝ) ^ K)⁻¹

/-- `W_H(t) = E_M ∏_{e ∈ M} (1 + t Y_e)`. -/
def Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : Polynomial ℝ :=
  Polynomial.C ((matchings N).card : ℝ)⁻¹ *
    ∑ σ ∈ matchings N, ∏ v ∈ univ.filter (fun v => v < σ v),
      (1 + Polynomial.C (Ymat G p v (σ v)) * Polynomial.X)

/-- No zero on `|t| ≤ j^η`, and the Taylor polynomial of `log W` of bounded degree
approximates `log W(1)` to `O(N^{-4})`. (`log` is the real logarithm: `W` is real and positive on
`[0,1]`; the principal complex logarithm would make the statement false.) -/
def ZeroFree : Prop :=
  ∃ η > (0 : ℝ), ∃ L : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBound n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) -
          ∑ i ∈ Icc 1 L, iteratedDeriv i
            (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        C * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹

/-- `I_k`, as a sum over one permutation of `k` letters at each of the `N` vertices. -/
def cell {N k : ℕ} (π : Fin N → Perm (Fin k)) (i j : Fin k) : Finset (Fin N) :=
  univ.filter fun v => π v i = j

def gaussW {N k : ℕ} (π : Fin N → Perm (Fin k)) : ℝ :=
  ∏ i, ∏ j, if Even (cell π i j).card then (((cell π i j).card - 1).doubleFactorial : ℝ) else 0

def Ik (N k : ℕ) : ℝ := ∑ π : Fin N → Perm (Fin k), gaussW π

def Atypical (C : ℝ) {N k : ℕ} (π : Fin N → Perm (Fin k)) : Prop :=
  (∃ i j, C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N / k) < |((cell π i j).card : ℝ) - N / k|) ∨
  ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
    C * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N / (k * (k - 1))) <
      |((cell π i j ∩ cell π i' j').card : ℝ) - N / (k * (k - 1))|

/-- The Gaussian estimate, uniformly for `3 ≤ k ≤ 2b`. -/
def GaussIntegral : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n →
    |Ik (2 * n) k /
        ((k.factorial : ℝ) ^ (2 * n) *
          (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (((2 * n : ℕ) : ℝ) * k / 2) *
          (2 : ℝ) ^ ((k : ℝ) - 1 / 2) *
          (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))) - 1| ≤ ε) ∧
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n →
    ∑ π ∈ univ.filter (fun π : Fin (2 * n) → Perm (Fin k) => Atypical C π), gaussW π ≤
      Real.exp (-(((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ))) * Ik (2 * n) k

/-- Concentration for few colours: `E_{μ_k} (f_k - 1)^2 → 0` uniformly along `k → ∞`, `k ≤ 2b`. -/
def SmallBlock : Prop :=
  ∀ ε > (0 : ℝ), ∃ k0 : ℕ, ∀ᶠ n in atTop, ∀ k, k0 ≤ k → k ≤ 2 * bsize n →
    Emu (2 * n) k (fun G => (ff (2 * n) k G - 1) ^ 2) ≤ ε

/-- Two blocks: `E_Q f_b(H_1) f_b(H_2) → 1`. -/
def TwoBlocks : Prop :=
  Tendsto (fun n => ∑ σ : Fin (bsize n + bsize n) → Perm (Fin (2 * n)),
    qW σ * ff (2 * n) (bsize n) (colourGraph (σ ∘ Fin.castAdd (bsize n))) *
      ff (2 * n) (bsize n) (colourGraph (σ ∘ Fin.natAdd (bsize n)))) atTop (𝓝 1)

/-- The relative entropy `K` of the first `d - b` colours. -/
def Kn (n : ℕ) : ℝ := Kent (2 * n) (dg n - bsize n)

/-- The entropy gain: `E_* log f_b(G_b) ≤ K/2 + o(1)`. -/
def EntropyGain : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    Epre (2 * n) (dg n - bsize n) (fun σ => Real.log (ff (2 * n) (bsize n) (rem σ))) ≤
      Kn n / 2 + ε

/-- Comparison of the logarithms, uniformly over the factorizations `F`. -/
def Comparison : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, w.Admissible) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F ∈ facts (2 * n) (dg n),
      ∑ j ∈ Ioc (bsize n) (dg n),
          (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n) j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w F

/-- `E_* X_w ≤ K + O_w(1)`. -/
def XwBound : Prop :=
  ∀ w : Word, w.Admissible → ∃ C : ℝ, ∀ᶠ n in atTop, avgF (2 * n) (dg n) (Xw w) ≤ Kn n + C

/-- The lower bound `Col(K_N) / P_d ≥ 1 - o(1)`. -/
def LowerBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    1 - ε ≤ (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n)

/-- The expansion at dense degrees. -/
def DenseExpansion : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
    let p := pdens n j
    let a := (1 - p) / p
    |Real.log (zbar (2 * n) j) -
        (Real.log (((matchings (2 * n)).card : ℝ) * p ^ n) + a / 4 +
          (5 * a + a ^ 2) / (12 * (2 * n : ℕ)))| ≤ ε / (2 * n : ℕ)

/-- `P_d ∼ 2^(n-1) e^(n/2-2/3) (d!^2/d^d)^n`. -/
def ProductAsymptotic : Prop :=
  Tendsto (fun n => Pz (2 * n) (dg n) / mainTerm n) atTop (𝓝 1)

/-! ## The steps -/

/-- The norm tail for a random set of colours. -/
def StepNormColours : Prop := NormTailColours
/-- The Gaussian estimate. -/
def StepGauss : Prop := GaussIntegral
/-- Concentration for few colours, from the sparse formula and the Gaussian estimate. -/
def StepSmallBlock : Prop := McKayWormald → GaussIntegral → SmallBlock
/-- Two blocks, from the concentration for few colours. -/
def StepTwoBlocks : Prop := SmallBlock → TwoBlocks
/-- The entropy gain, from the two blocks. -/
def StepGain : Prop := TwoBlocks → EntropyGain
/-- The zero-free statement. -/
def StepZeroFree : Prop := ZeroFree
/-- Comparison, from the prescribed edges, the norm bounds and the zero-free statement. -/
def StepComparison : Prop :=
  InclusionExpansion → NormTailRegular → NormTailColours → ZeroFree → Comparison
/-- The bound on the cyclic word counts. -/
def StepXw : Prop := XwBound
/-- The lower bound, along typical paths of the sequential process. -/
def StepLower : Prop := SmallBlock → Concentration → LowerBound

/-! ## `b → ∞` -/

theorem tendsto_bsize : Tendsto bsize atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp h)

theorem bsize_le_dg {n : ℕ} (hn : 0 < n) : bsize n ≤ dg n := by
  have h2 : (1 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
  have h : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < ((2 * n : ℕ) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one ((2 * n : ℕ) : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt h2 (by norm_num)
  have : bsize n < 2 * n := by
    unfold bsize
    exact (Nat.floor_lt (by positivity)).2 h
  unfold dg
  omega

/-! ## An averaging inequality -/

theorem abs_avg_le (s : Finset (SimpleGraph (Fin N))) (g : SimpleGraph (Fin N) → ℝ) :
    (∑ G ∈ s, |g G|) / s.card ≤ Real.sqrt ((∑ G ∈ s, g G ^ 2) / s.card) := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast h.card_pos
  have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun G => |g G|)
  simp only [sq_abs] at hs
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

/-! ## The final argument: `K = o(1)` and `Col ∼ P_d` -/

/-- With `L = log (Col/P_d)`: `K + L ≤ K/2 + 2ε + (C/b)(mK + D)` for every `ε`, `L ≥ -o(1)`,
`K ≥ 0` and `b → ∞` force `K → 0` and `L → 0`. -/
theorem squeeze_K_L {K L b : ℕ → ℝ} {C m D : ℝ} (hK : ∀ᶠ n in atTop, 0 ≤ K n)
    (hb : Tendsto b atTop atTop)
    (hL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, -ε ≤ L n)
    (hU : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      K n + L n ≤ K n / 2 + 2 * ε + C / b n * (m * K n + D)) :
    Tendsto K atTop (𝓝 0) ∧ Tendsto L atTop (𝓝 0) := by
  have key : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, K n ≤ 16 * ε ∧ -ε ≤ L n ∧ L n ≤ 3 * ε := by
    intro ε hε
    have h1 : Tendsto (fun n => C * m / b n) atTop (𝓝 0) := hb.const_div_atTop _
    have h2 : Tendsto (fun n => C * D / b n) atTop (𝓝 0) := hb.const_div_atTop _
    filter_upwards [hK, hL ε hε, hU ε hε,
      h1.eventually_le_const (by norm_num : (0:ℝ) < 1 / 4), h2.eventually_le_const hε]
      with n hKn hLn hUn h1n h2n
    have e : C / b n * (m * K n + D) = C * m / b n * K n + C * D / b n := by ring
    rw [e] at hUn
    have h3 := mul_le_mul_of_nonneg_right h1n hKn
    refine ⟨by linarith, hLn, by linarith⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 32) (by positivity), hK] with n h hKn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hKn]
    linarith [h.1]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 6) (by positivity)] with n h
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [h.2.1, h.2.2]

/-- `K = o(1)` and `Col(K_N) ∼ P_d` from the four intermediate results. -/
theorem col_equiv_product (hlow : LowerBound) (hgain : EntropyGain) (hcomp : Comparison)
    (hX : XwBound) :
    Tendsto Kn atTop (𝓝 0) ∧
      Tendsto (fun n => (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n)) atTop (𝓝 1) := by
  obtain ⟨U, C, hU, hC0, hcomp⟩ := hcomp
  have hX' : ∀ w : Word, ∃ c : ℝ, w.Admissible →
      ∀ᶠ n in atTop, avgF (2 * n) (dg n) (Xw w) ≤ Kn n + c := by
    intro w
    by_cases hw : w.Admissible
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  set R : ℕ → ℝ := fun n => (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n) with hR
  have hRpos : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine div_pos ?_ (Pz_pos hn le_rfl)
    exact_mod_cast numOneFactorizations_pos hn
  have hmain : Tendsto Kn atTop (𝓝 0) ∧ Tendsto (fun n => Real.log (R n)) atTop (𝓝 0) := by
    refine squeeze_K_L (b := fun n => (bsize n : ℝ)) (C := C) (m := U.card)
      (D := ∑ w ∈ U, c w) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact Kent_nonneg (m := bsize n) (by have := bsize_le_dg hn; unfold dg at *; omega)
        (card_pos.1 (card_facts_pos hn))
    · exact tendsto_natCast_atTop_atTop.comp tendsto_bsize
    · intro ε hε
      have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      filter_upwards [hlow _ hmin, hRpos] with n hn hpos
      have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hRn : 1 - min (ε / 2) (1 / 2) ≤ R n := hn
      have hl := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (R n)⁻¹ ≤ 1 + ε := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    · intro ε hε
      have hall : ∀ᶠ n in atTop, ∀ w ∈ U, avgF (2 * n) (dg n) (Xw w) ≤ Kn n + c w :=
        (eventually_all_finset U).2 fun w hw => hc w (hU w hw)
      filter_upwards [hgain ε hε, hcomp ε hε, hall, eventually_gt_atTop 0]
        with n hg hcp hxw hn
      have hbd := bsize_le_dg hn
      set k := dg n - bsize n with hk
      set m := bsize n with hm
      have hkm : k + m = 2 * n - 1 := by unfold dg at *; omega
      have hid := entropy_identity (n := n) (k := k) (b := m) hn hkm
      have hne : (facts (2 * n) (k + m)).Nonempty := by
        rw [hkm]; exact card_pos.1 (card_facts_pos hn)
      have hdg : dg n = k + m := by unfold dg at *; omega
      -- the sum of the terms of degree `> b`
      have hsum : ∑ i : Fin k, Epre (2 * n) k
            (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n) (2 * n - 1 - i))) =
          avgF (2 * n) (k + m) (fun F => ∑ j ∈ Ioc m (k + m),
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n) j))) := by
        have hi : ∀ i : Fin k, Epre (2 * n) k
              (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n) (2 * n - 1 - i))) =
            avgF (2 * n) (k + m) (fun F => avgSub (k + m - i) F (fun G => Real.log (Z G)) -
              Real.log (zbar (2 * n) (k + m - i))) := by
          intro i
          have hj : 2 * n - 1 - i.val = k + m - i.val := by omega
          rw [hj, Epre_rem_eq (N := 2 * n) hkm
            (fun G => Real.log (Z G / zbar (2 * n) (k + m - i))) i]
          unfold avgF
          congr 1
          refine sum_congr rfl fun F hF => ?_
          have hz : 0 < zbar (2 * n) (k + m - i) :=
            zbar_pos hn (by have := i.isLt; omega) (by omega)
          have hZ : ∀ S ∈ powersetCard (k + m - i.val) (univ : Finset (Fin (k + m))),
              Real.log (Z (colourGraphOn F S) / zbar (2 * n) (k + m - i)) =
                Real.log (Z (colourGraphOn F S)) - Real.log (zbar (2 * n) (k + m - i)) := by
            intro S hS
            refine Real.log_div ?_ hz.ne'
            have h0 : 0 < Z (colourGraphOn F S) := by
              refine Z_colourGraphOn_pos (mem_facts.1 hF) (card_pos.1 ?_)
              rw [(mem_powersetCard.1 hS).2]
              have := i.isLt
              omega
            exact_mod_cast h0.ne'
          have hcard : (powersetCard (k + m - i.val) (univ : Finset (Fin (k + m)))).card ≠ 0 := by
            rw [card_powersetCard, card_univ, Fintype.card_fin]
            exact (Nat.choose_pos (Nat.sub_le _ _)).ne'
          unfold avgSub
          dsimp only
          rw [sum_congr rfl hZ, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
            mul_div_cancel_left₀]
          exact_mod_cast hcard
        rw [sum_congr rfl fun i _ => hi i]
        unfold avgF
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun F _ => ?_
        refine sum_bij (fun i _ => k + m - i.val) (fun i _ => ?_) (fun a _ b _ h => ?_)
          (fun j hj => ?_) (fun i _ => rfl)
        · have := i.isLt
          exact mem_Ioc.2 ⟨by omega, by omega⟩
        · have := a.isLt
          have := b.isLt
          exact Fin.ext (by omega)
        · rw [mem_Ioc] at hj
          exact ⟨⟨k + m - j, by omega⟩, mem_univ _, by change k + m - (k + m - j) = j; omega⟩
      have hcp' : avgF (2 * n) (k + m) (fun F => ∑ j ∈ Ioc m (k + m),
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n) j))) ≤
          ε + C / m * ∑ w ∈ U, avgF (2 * n) (k + m) (Xw w) := by
        rw [hdg] at hcp
        have hcard : (0 : ℝ) < (facts (2 * n) (k + m)).card := by exact_mod_cast hne.card_pos
        unfold avgF
        rw [div_le_iff₀ hcard]
        refine (sum_le_sum hcp).trans_eq ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm, ← sum_div,
          add_mul, mul_assoc, div_mul_cancel₀ _ hcard.ne', mul_comm ε]
      have hXsum : ∑ w ∈ U, avgF (2 * n) (k + m) (Xw w) ≤ U.card * Kn n + ∑ w ∈ U, c w := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        refine sum_le_sum fun w hw => ?_
        have := hxw w hw
        rwa [hdg] at this
      have hmul := mul_le_mul_of_nonneg_left hXsum
        (div_nonneg hC0 (Nat.cast_nonneg m) : (0:ℝ) ≤ C / m)
      have hKn : Kent (2 * n) k = Kn n := rfl
      have hRn : Real.log (numOneFactorizations (2 * n) / Pz (2 * n) (2 * n - 1)) =
          Real.log (R n) := rfl
      rw [hKn, hRn, hsum] at hid
      linarith
  refine ⟨hmain.1, ?_⟩
  have h := (Real.continuous_exp.tendsto 0).comp hmain.2
  rw [Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [hRpos] with n hn
  exact Real.exp_log hn

/-! ## The theorem -/

end

end OneFactorizations
