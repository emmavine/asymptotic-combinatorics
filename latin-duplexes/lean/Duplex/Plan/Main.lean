module

public import Duplex.Plan.Segment

@[expose] public section

/-!
# Selection in a plane

Either at least half of the centres have bounded weights which reproduce their sums on `V`, or one function of `V` is
almost constant on the cells of each extra letter for at least `#F ^ 3 / (65536 n ^ 4)` centres.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {F S D : Finset (Cell n)} {Z : Finset (Letter n)} {G : ℝ} {V : Submodule ℝ (Cell n → ℝ)}
  {b : (Cell n → ℝ) →ₗ[ℝ] ℝ}

open Classical in
/-- **Selection.** -/
theorem selection (h : Data L F S D Z G V b) :
    #F ≤ 2 * #{f ∈ F | Fits L F S Z (1 / G ^ 7) (G ^ 20) (1 / G) V b f} ∨ Drop L F S D Z G V := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact Or.inl (by simp)
  by_cases hhalf : #F ≤ 2 * #{f ∈ F | Fits L F S Z (1 / G ^ 7) (G ^ 20) (1 / G) V b f}
  · exact Or.inl hhalf
  right
  have hG := h.G_pos
  have hn := h.card_pos_cell hF
  let W := {f ∈ F | ¬ Fits L F S Z (1 / G ^ 7) (G ^ 20) (1 / G) V b f}
  have hW : #F ≤ 2 * #W := by
    have h1 : #{f ∈ F | Fits L F S Z (1 / G ^ 7) (G ^ 20) (1 / G) V b f} + #W = #F := card_filter_add_card_filter_not _
    omega
  obtain ⟨T, hT, hT1, hT2⟩ := exists_segments V h.dim (D ∪ S) h.faithful hn
  let small (p : (Cell n → ℝ) × (Cell n → ℝ)) (f : Cell n) : Prop :=
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, centreSum L S f (line p s) ≤
      1 / G ^ 7 * ∑ e ∈ free L S Z, prob L F e * line p s e - debt L F S Z (G ^ 20) (line p s) +
      2 * (1 - 1 / G ^ 7) * ∑ v ∈ Z, lowest L F S Z (G ^ 20) v (line p s) - 1 / G * |b (line p s)|
  have hl1 : 1 / G ^ 7 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [h.large])
  have hcover : W ⊆ T.biUnion fun p => {f ∈ W | small p f} := fun f hf => by
    obtain ⟨z, hz, hz0, hz1⟩ := exists_small h.pos (by positivity) hl1 h.cap (by positivity) h.mean (mem_filter.mp hf).2
    obtain ⟨p, hp, s, hs, t, ht, he⟩ := hT2 z hz hz0
    refine mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hf, s, hs, ?_⟩⟩
    have := hz1 t ht
    rw [he] at this
    exact this
  obtain ⟨p, hp, hp1⟩ : ∃ p ∈ T, #F ≤ 8 * #{f ∈ W | small p f} := by
    by_contra! hc
    have h1 : 8 * #W ≤ ∑ p ∈ T, 8 * #{f ∈ W | small p f} := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
    have hTne : T.Nonempty := by
      by_contra hTe
      rw [not_nonempty_iff_eq_empty.mp hTe, sum_empty] at h1
      have := hF.card_pos
      omega
    have h2 : ∑ p ∈ T, 8 * #{f ∈ W | small p f} < ∑ _p ∈ T, #F := sum_lt_sum_of_nonempty hTne hc
    rw [sum_const, smul_eq_mul] at h2
    have h3 : #T * #F ≤ 4 * #F := Nat.mul_le_mul_right _ hT
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT1 p hp
  exact h.select hF h1 h2 h3 h4 h5 ((filter_subset _ _).trans (filter_subset _ _)) hp1 fun f hf => (mem_filter.mp hf).2

/-! ## The linear form of the main domain -/

/-- The form which measures the multiples of `k` on `D`. -/
def measure (D : Finset (Cell n)) (k : Cell n → ℝ) : (Cell n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := (∑ e ∈ D, |k e|) / (n * ∑ e ∈ D, k e ^ 2) * ∑ e ∈ D, z e * k e
  map_add' y z := by simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
    ring

theorem measure_eq {k z : Cell n → ℝ} {c : ℝ} (hz : ∀ e ∈ D, z e = c * k e) :
    measure D k z = c * (∑ e ∈ D, |k e|) / n := by
  change (∑ e ∈ D, |k e|) / (n * ∑ e ∈ D, k e ^ 2) * ∑ e ∈ D, z e * k e = _
  have h1 : ∑ e ∈ D, z e * k e = c * ∑ e ∈ D, k e ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [hz e he]; ring
  rw [h1]
  rcases eq_or_ne (∑ e ∈ D, k e ^ 2) 0 with h0 | h0
  · have h2 : ∑ e ∈ D, |k e| = 0 := sum_eq_zero fun e he => by
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 e he
      rw [pow_eq_zero_iff (by norm_num) |>.mp this, abs_zero]
    simp [h2]
  · rcases eq_or_ne (n : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp

/-- The hypothesis `measure` of `Data`, for functions proportional to `k` on `D`. -/
theorem measure_abs (hn : 0 < n) {k z : Cell n → ℝ} {c : ℝ} (hz : ∀ e ∈ D, z e = c * k e) :
    |measure D k z| * n = ∑ e ∈ D, |z e| := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [measure_eq hz, abs_div, abs_mul, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _ : 0 ≤ ∑ e ∈ D, |k e|), abs_of_pos h0,
    div_mul_cancel₀ _ h0.ne', mul_sum]
  exact sum_congr rfl fun e he => by rw [hz e he, abs_mul]

/-! ## Functions which are not determined by their values on `D ∪ S` -/

/-- The values on `C`, and zero elsewhere. -/
def cut (C : Finset (Cell n)) : (Cell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun z e := if e ∈ C then z e else 0
  map_add' y z := by
    ext e
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero]

theorem cut_apply {C : Finset (Cell n)} {e : Cell n} (he : e ∈ C) (z : Cell n → ℝ) : cut C z e = z e := if_pos he

theorem sum_cut {C T : Finset (Cell n)} (hT : T ⊆ C) (φ : Cell n → ℝ → ℝ) (z : Cell n → ℝ) :
    ∑ e ∈ T, φ e (cut C z e) = ∑ e ∈ T, φ e (z e) := sum_congr rfl fun e he => by rw [cut_apply (hT he)]

theorem measure_cut (k z : Cell n → ℝ) : measure D k (cut (D ∪ S) z) = measure D k z := by
  change (∑ e ∈ D, |k e|) / (n * ∑ e ∈ D, k e ^ 2) * ∑ e ∈ D, cut (D ∪ S) z e * k e =
    (∑ e ∈ D, |k e|) / (n * ∑ e ∈ D, k e ^ 2) * ∑ e ∈ D, z e * k e
  rw [sum_cut subset_union_left fun e t => t * k e]

open Classical in
/-- **Selection in a plane, final form.** `F` are the centres, `S` the extra cells, `D` the main domain, `Z` the extra letters.
The functions of `V` have dimension at most two, mean zero on the cells of each extra letter, and are proportional to `k` on `D`.
Then at least half of the centres fit, or one function of `V` is almost constant on the cells of each extra letter for many centres. -/
theorem selection_plane (hL : IsLatin L) (hG : 100 ≤ G) (hF : ∀ f ∈ F, ∀ x ∈ latin L f, x ∉ Z)
    (hp : ∀ e ∈ S, prob L F e ≤ G / n) (hv : ∀ v ∈ Z, 0 < mass L F S Z v) (hV : Module.finrank ℝ V ≤ 2)
    (hmean : ∀ z ∈ V, ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0) {k : Cell n → ℝ}
    (hk : ∀ z ∈ V, ∃ c : ℝ, ∀ e ∈ D, z e = c * k e) :
    #F ≤ 2 * #{f ∈ F | Fits L F S Z (1 / G ^ 7) (G ^ 20) (1 / G) V (measure D k) f} ∨ Drop L F S D Z G V := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact Or.inl (by simp)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hFne.choose.1.2
  have hsingle (v) : single L S Z v ⊆ D ∪ S := (single_subset v).trans subset_union_right
  have hfree : free L S Z ⊆ D ∪ S := free_subset.trans subset_union_right
  have hdata : Data L F S D Z G (V.map (cut (D ∪ S))) (measure D k) := by
    refine ⟨hL, hG, hF, hp, hv, (Submodule.finrank_map_le _ _).trans hV, ?_, ?_, ?_⟩
    · rintro _ ⟨z, _, rfl⟩ h
      ext e
      by_cases he : e ∈ D ∪ S
      · exact h e he
      · exact if_neg he
    · rintro _ ⟨z, hz, rfl⟩ v hv'
      rw [sum_cut (hsingle v) fun e t => prob L F e * t]
      exact hmean z hz v hv'
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, hc⟩ := hk z hz
      exact measure_abs hn (c := c) fun e he => by rw [cut_apply (mem_union_left _ he), hc e he]
  rcases selection hdata with h | ⟨_, ⟨z, hz, rfl⟩, m, F', h1, h2, h3, h4, h5, h6, h7, h8⟩
  · left
    refine h.trans (Nat.mul_le_mul_left _ (card_le_card fun f hf => ?_))
    obtain ⟨hf1, w, β, h1, h2, h3⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨hf1, w, β, h1, fun z hz => ?_, h3⟩
    have h4 := h2 _ ⟨z, hz, rfl⟩
    rwa [measure_cut, sum_cut subset_union_right fun e t => common L f e * t, sum_cut subset_union_right fun e t => w e * t] at h4
  · right
    rw [sum_cut le_rfl fun _ t => |t|] at h3 h4
    rw [sum_cut subset_union_left fun _ t => |t|] at h5
    refine ⟨z, hz, m, F', h1, h2, h3, h4, h5, h6, h7, fun f hf => ?_⟩
    have h9 := h8 f hf
    rw [sum_cut hfree fun e t => common L f e * |t|, sum_congr rfl fun v _ => sum_cut (hsingle v) (fun e t => common L f e * |t - m v|) z]
      at h9
    exact h9

/-! ## Use of the weights -/

/-- If the weights of the extra letters are between one and two, all weights on `S` are comparable with `prob`. -/
theorem Fits.bounds {l R δ : ℝ} (hl : 0 ≤ l) (hR : 0 ≤ R) (h1 : ∀ v ∈ Z, 1 ≤ mass L F S Z v) (h2 : ∀ v ∈ Z, mass L F S Z v ≤ 2)
    {f : Cell n} (h : Fits L F S Z l R δ V b f) : ∃ (w : Cell n → ℝ) (β : ℝ), |β| ≤ δ ∧
    (∀ z ∈ V, ∑ e ∈ S, common L f e * z e = ∑ e ∈ S, w e * z e + β * b z) ∧
    (∀ e ∈ S, l * prob L F e ≤ w e ∧ w e ≤ 2 * (R + l) * prob L F e) ∧ ∀ v ∈ Z, ∑ e ∈ single L S Z v, w e = 2 := by
  obtain ⟨w, β, h3, h4, h5, h6, h7⟩ := h
  refine ⟨w, β, h3, h4, fun e he => ?_, h6⟩
  have hp := prob_nonneg (L := L) (F := F) e
  have hq : 0 ≤ (R + l) * prob L F e := mul_nonneg (by linarith) hp
  by_cases h8 : e ∈ free L S Z
  · obtain ⟨h9, h10⟩ := h5 e h8
    exact ⟨h9, by linarith⟩
  · obtain ⟨v, hv⟩ := card_eq_one.mp (not_not.mp fun h9 => h8 (mem_filter.mpr ⟨he, h9⟩))
    have hvZ : v ∈ Z := (mem_inter.mp (hv ▸ mem_singleton_self v)).2
    obtain ⟨h9, h10⟩ := h7 v hvZ e (mem_single.mpr ⟨he, hv⟩)
    have h11 := h1 v hvZ
    have h12 : prob L F e / 2 ≤ prob L F e / mass L F S Z v := div_le_div_of_nonneg_left hp (by linarith) (h2 v hvZ)
    have h13 : prob L F e / mass L F S Z v ≤ prob L F e := div_le_self hp h11
    have h14 := mul_le_mul_of_nonneg_left h12 hl
    have h15 := mul_le_mul_of_nonneg_left h13 (by linarith : 0 ≤ R + l)
    constructor <;> linarith

end

end Duplex.Plan
