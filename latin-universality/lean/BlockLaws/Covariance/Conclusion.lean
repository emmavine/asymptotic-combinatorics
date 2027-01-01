module

public import BlockLaws.Covariance.Entries
public import BlockLaws.Covariance.Widths
public import BlockLaws.Covariance.Comparison

/-!
# Uniform finite covariance estimates

No line-sum assumption is needed here. The perturbation estimate takes the
zero sum of the realized slices as its sole centering hypothesis.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Matrix
noncomputable section

/-- All conclusions at a fixed order, with an explicit sufficient condition on K. -/
theorem pointwise_bounds {D : ℕ} (hD : 0 < D) {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ)
    {K : ℝ} (hk : 1 ≤ K) (hkl : L ^ 2 ≤ K) (hkt : markLoss D L δ ≤ K ^ 2)
    (hkd : D * markLoss D L δ ≤ K) (n : ℕ) (hn : 0 < n)
    {i j k : ℕ} (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (r : Colour k → ℝ) (h : ℝ) (hh : 1 ≤ h) (hb : Bounded A L) (hg : Generates A L δ)
    (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r)
    (hmp : ∀ a, 1 ≤ h * p a) (hmq : ∀ a, 1 ≤ h * q a) (hmr : ∀ a, 1 ≤ h * r a) :
    Bounds A p q r h K := by
  have hh' := zero_lt_one.trans_le hh
  have hL' := zero_lt_one.trans_le hL
  have ht : 0 < markLoss D L δ := by
    unfold markLoss
    positivity
  have hpair := pair_coercive (gram_coercive hn hδ hg) hp hq hmp hmq
  have hblock := block_coercive hpair hr hmr
  have hbp : (covariance A p q r).PosDef :=
    hblock.posDef (by positivity) (block_symm A p q r)
  have hmr' : Coercive (marginCov r) (h ^ 2) := colour_coercive hr hmr
  have hrp : (marginCov r).PosDef :=
    hmr'.posDef (by positivity) (fun a b => cov_symm r b a)
  exact {
    block_pos := hbp
    margin_pos := hrp
    scaled_margin_pos := hrp.smul (by positivity)
    joint_pos := joint_pos hn hbp hrp
    joint_entry := joint_entry hn hL hk hkl hb hp hq hr
    margin_entry := scaled_margin_entry hn hk hr
    block_coord := block_coord hn hh hk ht.le hkt hblock hrp
    margin_coord := margin_coord hn hh hk hbp hr hmr
    single_coord := single_coord hn hh hk hr hmr
    compare := fun hH hC _ _ hgood hu =>
      compare hn ht hkd hh hp hq hr hmp hmq hpair hrp hH hC hgood hu
    single_ss := single_ss n hr
  }

/-- One constant gives all positivity, width, entry and second moment estimates
uniformly over the order, number of colours and choice of laws. -/
theorem bounds (D : ℕ) (hD : 0 < D) (L δ : ℝ) (hL : 1 ≤ L) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ {i j k : ℕ} (A : Array3 n D)
      (p : Colour i → ℝ) (q : Colour j → ℝ) (r : Colour k → ℝ) (h : ℝ),
      1 ≤ h → Bounded A L → Generates A L δ → IsLaw p → IsLaw q → IsLaw r →
      (∀ a, 1 ≤ h * p a) → (∀ a, 1 ≤ h * q a) → (∀ a, 1 ≤ h * r a) →
      Bounds A p q r h K :=
  uniform_of_pointwise hD hL hδ (pointwise_bounds hD hL hδ)

end
end BlockLaws.Covariance
