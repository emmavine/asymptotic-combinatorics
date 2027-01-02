module

public import Duplex.Plan.Basis
public import Duplex.Plan.Chords
public import Duplex.Plan.Line
public import Duplex.Plan.Separation

@[expose] public section

/-!
# The data, and the regions of a segment

`Data` collects the hypotheses of the selection. On a segment `p.1 + s p.2` of functions, most centres have small losses
at all points of bounded load. The `region` of a letter is a compact interval, and a centre without bounded weights gives a point
common to the regions of its three letters.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

/-- **Hypotheses of the selection.** `F` are the centres, `S` the extra cells, `D` the main domain, `Z` the extra letters,
`V` a space of functions of dimension at most two, `b` a linear form which measures the functions on `D`, `G` a large number. -/
structure Data {n : ℕ} (L : Square n) (F S D : Finset (Cell n)) (Z : Finset (Letter n)) (G : ℝ) (V : Submodule ℝ (Cell n → ℝ))
    (b : (Cell n → ℝ) →ₗ[ℝ] ℝ) : Prop where
  square : IsLatin L
  large : 100 ≤ G
  /-- No centre contains an extra letter. -/
  centre : ∀ f ∈ F, ∀ x ∈ latin L f, x ∉ Z
  le : ∀ e ∈ S, prob L F e ≤ G / n
  pos : ∀ v ∈ Z, 0 < mass L F S Z v
  dim : Module.finrank ℝ V ≤ 2
  /-- A function of `V` is determined by its values on `D ∪ S`. -/
  faithful : ∀ z ∈ V, (∀ e ∈ D ∪ S, z e = 0) → z = 0
  mean : ∀ z ∈ V, ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0
  measure : ∀ z ∈ V, |b z| * n = ∑ e ∈ D, |z e|

variable {n : ℕ} {L : Square n} {F S D : Finset (Cell n)} {Z : Finset (Letter n)} {G : ℝ} {V : Submodule ℝ (Cell n → ℝ)}
  {b : (Cell n → ℝ) →ₗ[ℝ] ℝ}

/-- A point of the segment. -/
def line (p : (Cell n → ℝ) × (Cell n → ℝ)) (s : ℝ) : Cell n → ℝ := p.1 + s • p.2

theorem line_mean (p : (Cell n → ℝ) × (Cell n → ℝ)) {α β : ℝ} (h : α + β = 1) (a c : ℝ) :
    line p (α * a + β * c) = α • line p a + β • line p c := by
  ext e
  simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-p.1 e) * h

theorem line_continuous (p : (Cell n → ℝ) × (Cell n → ℝ)) : Continuous (line p) := by
  unfold line
  fun_prop

theorem line_mem {p : (Cell n → ℝ) × (Cell n → ℝ)} (h1 : p.1 ∈ V) (h2 : p.2 ∈ V) (s : ℝ) : line p s ∈ V :=
  V.add_mem h1 (V.smul_mem s h2)

theorem continuous_of_convex {f : (Cell n → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ f) : Continuous f := h.locallyLipschitz.continuous

/-- The losses at the letter stay small wherever the load is bounded. -/
def Good (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (G : ℝ) (p : (Cell n → ℝ) × (Cell n → ℝ))
    (x : Letter n) : Prop :=
  ∀ s ∈ Set.Icc (-1 : ℝ) 1, load L F S Z (G ^ 20) (line p s) ≤ 10 * G ^ 2 → loss L F S Z (G ^ 20) x (line p s) ≤ 2 / G ^ 4

/-- The points of bounded load, where the debt, the size on the domain and the gain at the letter are small. -/
def region (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (G : ℝ) (b : (Cell n → ℝ) →ₗ[ℝ] ℝ)
    (p : (Cell n → ℝ) × (Cell n → ℝ)) (x : Letter n) : Set ℝ :=
  {s | s ∈ Set.Icc (-1 : ℝ) 1 ∧ load L F S Z (G ^ 20) (line p s) ≤ 10 * G ^ 2 ∧
    debt L F S Z (G ^ 20) (line p s) + 1 / G * |b (line p s)| ≤ 7 / G ^ 4 ∧ gain L F S Z (G ^ 20) x (line p s) ≤ 7 / G ^ 4}

namespace Data
variable (h : Data L F S D Z G V b) {p : (Cell n → ℝ) × (Cell n → ℝ)}
include h

theorem G_pos : 0 < G := lt_of_lt_of_le (by norm_num) h.large

theorem cap : 1 < G ^ 20 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h.large) (by norm_num)

theorem load_cont : Continuous fun s => load L F S Z (G ^ 20) (line p s) :=
  (continuous_of_convex (load_convex h.pos h.cap)).comp (line_continuous p)

theorem region_compact (x : Letter n) : IsCompact (region L F S Z G b p x) := by
  have h1 : Continuous fun s => debt L F S Z (G ^ 20) (line p s) + 1 / G * |b (line p s)| :=
    ((continuous_of_convex (debt_convex h.cap)).comp (line_continuous p)).add
      (continuous_const.mul ((b.continuous_of_finiteDimensional.comp (line_continuous p)).abs))
  have h2 : Continuous fun s => gain L F S Z (G ^ 20) x (line p s) :=
    (continuous_of_convex (gain_convex h.pos h.cap x)).comp (line_continuous p)
  exact isCompact_Icc.inter_right ((isClosed_le h.load_cont continuous_const).inter
    ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)))

theorem region_connected (x : Letter n) : (region L F S Z G b p x).OrdConnected := by
  refine Convex.ordConnected fun s hs t ht α β hα hβ hαβ => ?_
  simp only [smul_eq_mul]
  have hl := line_mean p hαβ s t
  have mix {r r' M : ℝ} (h1 : r ≤ M) (h2 : r' ≤ M) : α * r + β * r' ≤ M := by
    have := add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
    rwa [← add_mul, hαβ, one_mul] at this
  refine ⟨convex_Icc (-1 : ℝ) 1 hs.1 ht.1 hα hβ hαβ, ?_, ?_, ?_⟩
  · rw [hl]
    have h1 := load_chord h.pos h.cap hα hβ hαβ (line p s) (line p t)
    have h2 := excess_nonneg h.pos h.cap hα hβ hαβ (line p s) (line p t)
    have h3 := mix hs.2.1 ht.2.1
    linarith
  · rw [hl]
    have h1 := debt_chord (L := L) (F := F) (S := S) (Z := Z) h.cap hα hβ (line p s) (line p t)
    have h2 : |b (α • line p s + β • line p t)| ≤ α * |b (line p s)| + β * |b (line p t)| := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr h.G_pos.le)
    have h4 := mix hs.2.2.1 ht.2.2.1
    linarith
  · rw [hl]
    exact (gain_chord h.pos h.cap hα hβ hαβ (line p s) (line p t) x).trans (mix hs.2.2.2 ht.2.2.2)

omit h in
theorem numbers (hG : 100 ≤ G) : 2 * (10 * G ^ 2 / (1 / G ^ 4) + 2) * ((10 * G ^ 2 + 1 / G ^ 4) / (G ^ 20 - 1) / (1 / G ^ 4)) ≤ 1 / 100 := by
  have h0 : 0 < G := by linarith
  have hq : (10 : ℝ) ^ 12 ≤ G ^ 6 := by
    calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
      _ ≤ G ^ 6 := pow_le_pow_left₀ (by norm_num) hG 6
  have h1 : (G ^ 6) ^ 3 ≤ G ^ 20 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have e1 : 10 * G ^ 2 / (1 / G ^ 4) = 10 * G ^ 6 := by field_simp
  have e2 : (10 * G ^ 2 + 1 / G ^ 4) / (G ^ 20 - 1) / (1 / G ^ 4) = (10 * G ^ 6 + 1) / (G ^ 20 - 1) := by
    have : G ^ 20 - 1 ≠ 0 := by
      have : (1 : ℝ) < G ^ 20 := one_lt_pow₀ (by linarith) (by norm_num)
      linarith
    field_simp
  rw [e1, e2]
  set q := G ^ 6
  have h2 : 0 < G ^ 20 - 1 := by
    have : (1 : ℝ) < G ^ 20 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ h2 (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq), sq_nonneg q]

theorem card_pos_cell (hF : F.Nonempty) : (0 : ℝ) < n := by
  obtain ⟨f, -⟩ := hF
  exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) f.1.2

/-- Sums of `prob` against a function of bounded size. -/
theorem prob_size (hF : F.Nonempty) (z : Cell n → ℝ) : ∑ e ∈ S, prob L F e * |z e| ≤ G / n * size (D ∪ S) z := by
  rw [size, mul_sum]
  refine (sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h.le e he) (abs_nonneg _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun e _ _ =>
    mul_nonneg (div_nonneg h.G_pos.le (Nat.cast_nonneg _)) (abs_nonneg _)

/-- Few centres have a large sum against a function of bounded size. -/
theorem few_large (hF : F.Nonempty) {z : Cell n → ℝ} (hz : size (D ∪ S) z ≤ n) :
    (#{f ∈ F | G ^ 2 < ∑ e ∈ S, common L f e * |z e|} : ℝ) ≤ 1 / 100 * #F := by
  have hn := h.card_pos_cell hF
  have hG := h.G_pos
  have h1 : ∑ f ∈ F, ∑ e ∈ S, common L f e * |z e| ≤ #F * G := by
    rw [prob_sum S fun e => |z e|]
    refine mul_le_mul_of_nonneg_left ((h.prob_size hF z).trans ?_) (Nat.cast_nonneg _)
    calc G / n * size (D ∪ S) z ≤ G / n * n := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = G := div_mul_cancel₀ _ hn.ne'
  refine (card_large F _ (fun f _ => sum_nonneg fun e _ => mul_nonneg (common_nonneg _ _) (abs_nonneg _)) (by positivity) h1).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  have h3 : 100 * G ≤ G ^ 2 := by nlinarith [h.large]
  nlinarith

/-- **Few exceptions.** Most centres have small losses and bounded sums on the whole segment. -/
theorem few_exceptions (hF : F.Nonempty) (h1 : p.1 ∈ V) (h2 : p.2 ∈ V) (h3 : size (D ∪ S) p.1 ≤ n) (h4 : size (D ∪ S) p.2 ≤ n) :
    ∃ X ⊆ F, (#X : ℝ) ≤ 3 / 100 * #F ∧ ∀ f ∈ F, f ∉ X → (∀ x ∈ latin L f, Good L F S Z G p x) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, |centreSum L S f (line p s)| ≤ 2 * G ^ 2 := by
  classical
  have hG := h.G_pos
  have hmean (s : ℝ) := h.mean _ (line_mem h1 h2 s)
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_net (h.load_cont (p := p)) (d := 1 / G ^ 4) (H := 10 * G ^ 2) (by positivity) (by positivity)
    fun s _ => load_nonneg h.pos h.cap (hmean s)
  let X1 := {f ∈ F | G ^ 2 < ∑ e ∈ S, common L f e * |p.1 e|}
  let X2 := {f ∈ F | G ^ 2 < ∑ e ∈ S, common L f e * |p.2 e|}
  let X3 := T.biUnion fun s => {f ∈ F | 1 / G ^ 4 < ∑ x ∈ latin L f, loss L F S Z (G ^ 20) x (line p s)}
  have hR : 0 < G ^ 20 - 1 := by linarith [h.cap]
  have hX3 : (#X3 : ℝ) ≤ 1 / 100 * #F := by
    have h5 (s) (hs : s ∈ T) : (#{f ∈ F | 1 / G ^ 4 < ∑ x ∈ latin L f, loss L F S Z (G ^ 20) x (line p s)} : ℝ) ≤
        #F * ((10 * G ^ 2 + 1 / G ^ 4) / (G ^ 20 - 1)) / (1 / G ^ 4) := by
      refine card_large F _ (fun f _ => sum_nonneg fun x _ => loss_nonneg x _) (by positivity) ?_
      refine (loss_mean h.square h.centre h.pos h.cap (hmean s)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact div_le_div_of_nonneg_right (hT2 s hs).2 hR.le
    have h6 : (#X3 : ℝ) ≤ #T * (#F * ((10 * G ^ 2 + 1 / G ^ 4) / (G ^ 20 - 1)) / (1 / G ^ 4)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact le_trans (by exact_mod_cast card_biUnion_le) (sum_le_sum h5)
    have h7 : (0 : ℝ) ≤ #F * ((10 * G ^ 2 + 1 / G ^ 4) / (G ^ 20 - 1)) / (1 / G ^ 4) := by positivity
    refine h6.trans ((mul_le_mul_of_nonneg_right hT1 h7).trans ?_)
    have h8 := mul_le_mul_of_nonneg_right (numbers h.large) (Nat.cast_nonneg (α := ℝ) #F)
    refine le_trans (le_of_eq ?_) h8
    ring
  refine ⟨X1 ∪ X2 ∪ X3, ?_, ?_, fun f hf hX => ⟨fun x hx s hs hs' => ?_, fun s hs => ?_⟩⟩
  · exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  · have h5 : (#(X1 ∪ X2 ∪ X3) : ℝ) ≤ #X1 + #X2 + #X3 := by
      exact_mod_cast (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
    have h6 : (#X1 : ℝ) ≤ 1 / 100 * #F := h.few_large hF h3
    have h7 : (#X2 : ℝ) ≤ 1 / 100 * #F := h.few_large hF h4
    linarith
  · simp only [mem_union, not_or] at hX
    have small (a) (ha : a ∈ T) : loss L F S Z (G ^ 20) x (line p a) ≤ 1 / G ^ 4 := by
      refine (single_le_sum (fun y _ => loss_nonneg y _) hx).trans ?_
      by_contra! hc
      exact hX.2 (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hf, hc⟩⟩)
    obtain ⟨a, ha, c, hc, h5, h6, h7, h8⟩ := hT3 s hs hs'
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := exists_mean h5 h6
    have h9 := load_chord h.pos h.cap hα hβ hαβ (line p a) (line p c)
    have h10 := loss_chord h.pos h.cap hα hβ hαβ (line p a) (line p c) x
    rw [← line_mean p hαβ] at h9 h10
    have h11 := add_le_add (mul_le_mul_of_nonneg_left h7 hα) (mul_le_mul_of_nonneg_left h8 hβ)
    have h12 := add_le_add (mul_le_mul_of_nonneg_left (small a ha) hα) (mul_le_mul_of_nonneg_left (small c hc) hβ)
    rw [← add_mul, hαβ, one_mul] at h11 h12
    have h13 : 2 / G ^ 4 = 2 * (1 / G ^ 4) := by ring
    have h14 : 0 < 1 / G ^ 4 := by positivity
    linarith
  · simp only [mem_union, not_or] at hX
    have h5 : ∑ e ∈ S, common L f e * |p.1 e| ≤ G ^ 2 := by
      by_contra! hc
      exact hX.1.1 (mem_filter.mpr ⟨hf, hc⟩)
    have h6 : ∑ e ∈ S, common L f e * |p.2 e| ≤ G ^ 2 := by
      by_contra! hc
      exact hX.1.2 (mem_filter.mpr ⟨hf, hc⟩)
    rw [centreSum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h7 : ∀ e ∈ S, |common L f e * line p s e| ≤ common L f e * |p.1 e| + common L f e * |p.2 e| := fun e _ => by
      rw [abs_mul, abs_of_nonneg (common_nonneg _ _), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (common_nonneg _ _)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      change |s * p.2 e| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hs)
    refine (sum_le_sum h7).trans ?_
    rw [sum_add_distrib]
    linarith

/-- **A common point of three regions.** -/
theorem mem_region (hF : F.Nonempty) (h1 : p.1 ∈ V) (h2 : p.2 ∈ V) {f : Cell n} (hf : f ∈ F) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hsize : size (D ∪ S) (line p s) ≤ 2 * n) (hgood : ∀ x ∈ latin L f, Good L F S Z G p x)
    (hsum : |centreSum L S f (line p s)| ≤ 2 * G ^ 2)
    (hsmall : centreSum L S f (line p s) ≤ 1 / G ^ 7 * ∑ e ∈ free L S Z, prob L F e * line p s e - debt L F S Z (G ^ 20) (line p s) +
      2 * (1 - 1 / G ^ 7) * ∑ v ∈ Z, lowest L F S Z (G ^ 20) v (line p s) - 1 / G * |b (line p s)|) :
    ∀ x ∈ latin L f, s ∈ region L F S Z G b p x := by
  have hG := h.G_pos
  have hn := h.card_pos_cell hF
  set z := line p s
  have hmean := h.mean z (line_mem h1 h2 s)
  have hfree : ∑ e ∈ free L S Z, prob L F e * z e ≤ 2 * G := by
    calc ∑ e ∈ free L S Z, prob L F e * z e ≤ ∑ e ∈ free L S Z, prob L F e * |z e| :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le_abs_self _) (prob_nonneg e)
      _ ≤ ∑ e ∈ S, prob L F e * |z e| := sum_le_sum_of_subset_of_nonneg free_subset fun e _ _ =>
          mul_nonneg (prob_nonneg e) (abs_nonneg _)
      _ ≤ G / n * (2 * n) := (h.prob_size hF z).trans (mul_le_mul_of_nonneg_left hsize (by positivity))
      _ = 2 * G := by field_simp
  have hl0 : 0 < 1 / G ^ 7 := by positivity
  have hdebt := debt_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) (by positivity) z
  have hb : 0 ≤ 1 / G * |b z| := by positivity
  have hlow : ∑ v ∈ Z, lowest L F S Z (G ^ 20) v z ≤ 0 := sum_nonpos fun v hv => lowest_nonpos (h.pos v hv) h.cap (hmean v hv)
  set m := ∑ v ∈ Z, lowest L F S Z (G ^ 20) v z
  have hload : load L F S Z (G ^ 20) z = debt L F S Z (G ^ 20) z - 2 * m := rfl
  have hfree' := mul_le_mul_of_nonneg_left hfree hl0.le
  -- small numbers
  have e1 : 1 / G ^ 7 * (2 * G) ≤ 1 / G ^ 4 * (1 / 10) := by
    rw [one_div, one_div, inv_mul_le_iff₀ (by positivity), show G ^ 7 * ((G ^ 4)⁻¹ * (1 / 10)) = G ^ 3 / 10 by field_simp]
    nlinarith [h.large, mul_pos hG hG, mul_le_mul h.large h.large (by norm_num) hG.le]
  have e2 : 1 / G ^ 7 * (10 * G ^ 2) ≤ 1 / G ^ 4 * (1 / 10) := by
    rw [one_div, one_div, inv_mul_le_iff₀ (by positivity), show G ^ 7 * ((G ^ 4)⁻¹ * (1 / 10)) = G ^ 3 / 10 by field_simp]
    nlinarith [h.large, mul_pos hG hG]
  have e3 : 1 / G ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [h.large])
  have e4 : 1 / G ^ 7 ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact (by linarith [h.large] : (2 : ℝ) ≤ G).trans (le_self_pow₀ (by linarith [h.large]) (by norm_num))
  have e5 : 1 ≤ G ^ 2 := one_le_pow₀ (by linarith [h.large])
  have hJ : load L F S Z (G ^ 20) z ≤ 10 * G ^ 2 := by
    rw [hload]
    have h3 := (abs_le.mp hsum).1
    have h4 : (1 - 1 / G ^ 7) * (-m) ≥ 1 / 2 * (-m) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hbal := balance (F := F) (S := S) (R := G ^ 20) (h.centre f hf) z
  rw [← centreSum_apply, sum_sub_distrib] at hbal
  have hlosses : ∑ x ∈ latin L f, loss L F S Z (G ^ 20) x z ≤ 6 * (1 / G ^ 4) := by
    refine (sum_le_card_nsmul _ _ (2 / G ^ 4) fun x hx => hgood x hx s hs hJ).trans_eq ?_
    rw [three, nsmul_eq_mul]
    push_cast
    ring
  have h5 : 1 / G ^ 7 * (-2 * m) ≤ 1 / G ^ 7 * (10 * G ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
  have hall : ∑ x ∈ latin L f, gain L F S Z (G ^ 20) x z + debt L F S Z (G ^ 20) z + 1 / G * |b z| ≤ 7 * (1 / G ^ 4) := by
    have h6 : 0 < 1 / G ^ 4 := by positivity
    nlinarith
  have e6 : 7 / G ^ 4 = 7 * (1 / G ^ 4) := by ring
  intro x hx
  have h7 := single_le_sum (f := fun x => gain L F S Z (G ^ 20) x z) (fun y _ => gain_nonneg y _) hx
  have h8 : 0 ≤ ∑ x ∈ latin L f, gain L F S Z (G ^ 20) x z := sum_nonneg fun y _ => gain_nonneg y _
  have h9 : gain L F S Z (G ^ 20) x z ≤ ∑ x ∈ latin L f, gain L F S Z (G ^ 20) x z := h7
  exact ⟨hs, hJ, by rw [e6]; linarith, by rw [e6]; linarith⟩

end Data

end

end Duplex.Plan
