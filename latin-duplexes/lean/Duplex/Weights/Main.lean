module

public import Duplex.Weights.Moment
public import ProperPlex.Choice.Dual

@[expose] public section

/-!
# The choice of the density

Start from the first domain of a large Latin square, with one direction `h`. Take the Perron weight of a half of the cells on
which `h` has a constant sign. If `h` is not close to an additive function on the cells with a hot letter, then the core has the
property `Core.Moment`. Otherwise, `Collapse` collects what is known.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {η Q σ ω t : ℝ} {y : Cell n → ℝ} {ψ : Phase n}

/-! ## Opposite direction, and other centres -/

theorem direction_neg (h : K.Direction t y ψ) : K.Direction t (-y) (-ψ) where
  pos := h.pos
  off e he := by rw [Pi.neg_apply, h.off e he, neg_zero]
  sum v := by simp only [Pi.neg_apply, sum_neg_distrib, h.sum v, neg_zero]
  one := by simpa using h.one
  sup e := by simpa using h.sup e
  lift := by
    refine ⟨fun e he => ?_, fun e he => by simpa using h.lift.le e he⟩
    have h1 := h.lift.eq e he
    have h2 : cellSum (latin L) (-ψ) e = -cellSum (latin L) ψ e := by simp [cellSum]
    rw [h2, ← h1, smul_neg, Pi.neg_apply, AddCircle.coe_neg]
  near R A hA := by
    refine le_trans (le_of_eq ?_) (h.near R A hA)
    congr 1
    · refine sum_congr rfl fun e _ => ?_
      rw [map_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    · simp
  line R A hA θ z hz h1 := by
    obtain ⟨k, h2, h3⟩ := h.line R A hA θ z hz h1
    refine ⟨-k, ?_, by simpa using h3⟩
    rw [h2, map_neg, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  group := h.group

/-- The same core with other centres. -/
def withCentres (K : Core L) (C : Finset (Cell n)) : Core L := ⟨K.act, K.hot, K.H, K.ref, C⟩

theorem admits_centres {C : Finset (Cell n)} {R : Finset (Cell n)} {A : Finset (Letter n)}
    (h : (withCentres K C).Admits R A) : K.Admits R A := ⟨h.stars, h.cells, h.light⟩

theorem valid_centres (h : K.Valid σ) {C : Finset (Cell n)} (hC : ∀ f ∈ C, f ∈ K.H ∧ latin L f ⊆ K.hot) :
    (withCentres K C).Valid σ where
  dense := h.dense
  room := h.room
  small := h.small
  even := h.even
  hot_sub := h.hot_sub
  hot_cell := h.hot_cell
  many := h.many
  loss := h.loss
  cen_sub := hC
  extend R A hA := h.extend R A (admits_centres hA)

theorem direction_centres (h : K.Direction t y ψ) (C : Finset (Cell n)) : (withCentres K C).Direction t y ψ where
  pos := h.pos
  off := h.off
  sum := h.sum
  one := h.one
  sup := h.sup
  lift := h.lift
  near R A hA := h.near R A (admits_centres hA)
  line R A hA := h.line R A (admits_centres hA)
  group := h.group

/-! ## Duality -/

/-- The additive functions, as a linear map. -/
def additive (L : Square n) : (Letter n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun b := cellSum (latin L) b
  map_add' a b := funext fun e => cell_add a b e
  map_smul' c b := by
    ext e
    simp [cellSum, mul_sum]

theorem exists_dual (D : Finset (Cell n)) (y : Cell n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ b, Δ ≤ ∑ e ∈ D, |y e - cellSum (latin L) b e|) :
    ∃ g : Cell n → ℝ, (∀ e, |g e| ≤ 1) ∧ (∀ e ∉ D, g e = 0) ∧ (∀ v, ∑ e with v ∈ latin L e, g e = 0) ∧ ∑ e, g e * y e = Δ := by
  obtain ⟨g, h1, h2, h3, h4⟩ := Transfer.dual_weights D (additive L) y hΔ h
  refine ⟨g, h1, h2, fun v => ?_, h4⟩
  have h5 := h3 (Pi.single v 1)
  have h6 (e : Cell n) : additive L (Pi.single v 1) e = if v ∈ latin L e then 1 else 0 := by
    change ∑ u ∈ latin L e, (Pi.single v (1 : ℝ) : Letter n → ℝ) u = _
    simp [Pi.single_apply]
  simp only [h6, mul_ite, mul_one, mul_zero] at h5
  rwa [← sum_filter] at h5

/-! ## The two cases -/

/-- The cells of the domain which contain a letter at which the mean of the weight is not small. -/
def warm (K : Core L) (w : Cell n → ℝ) : Finset (Cell n) := {e ∈ K.H | ¬ Disjoint (latin L e) (hotSet L w)}

/-- **Second case.** The direction `y` is close to an additive function on the cells with a hot letter. -/
structure Collapse (K : Core L) (ω t : ℝ) (y : Cell n → ℝ) (ψ : Phase n) (P : Finset (Cell n)) (w : Cell n → ℝ) (Λ : ℝ)
    (b : Letter n → ℝ) : Prop where
  direction : K.Direction t y ψ
  le : t ≤ n ^ᵣ (1 + ω / 100)
  perron : Perron L P w Λ
  large : NearHalf P
  sub : P ⊆ K.H
  sign : ∀ e ∈ P, y e ≤ 0
  close : ∑ e ∈ warm K w, |y e - cellSum (latin L) b e| < n ^ᵣ (-ω)

/-- The alternative, when `y` is at most zero on almost one half of the cells. -/
theorem alternative_of_half (hV : K.Valid 0.004) (hhot : K.hot = K.act) (hact : (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62)
    (hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) (hd : K.Direction t y ψ)
    (ht : t ≤ n ^ᵣ (1 + ω / 100)) (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4)
    (hP : NearHalf ({e ∈ K.H | y e ≤ 0} : Finset (Cell n))) :
    (∃ C, (withCentres K C).Valid 0.004 ∧ (withCentres K C).Moment ω t y ψ) ∨
      ∃ P w Λ b, Collapse K ω t y ψ P w Λ b := by
  have hI := hV.dense.square
  have hn := hV.dense.pos
  have hn' := hL.n_pos
  have hη := hL.eta
  set P : Finset (Cell n) := {e ∈ K.H | y e ≤ 0} with hPdef
  have hPH : P ⊆ K.H := filter_subset _ _
  have hsign : ∀ e ∈ P, y e ≤ 0 := fun e he => (mem_filter.mp he).2
  have hne : P.Nonempty := by
    rw [← card_pos]
    have h1 : (0 : ℝ) < #P := lt_of_lt_of_le (by positivity) hP
    exact_mod_cast h1
  obtain ⟨w, Λ, hw⟩ := exists_perron (L := L) hn hne
  by_cases hc : ∃ b, ∑ e ∈ warm K w, |y e - cellSum (latin L) b e| < n ^ᵣ (-ω)
  · obtain ⟨b, hb⟩ := hc
    exact .inr ⟨P, w, Λ, b, hd, ht, hw, hP, hPH, hsign, hb⟩
  push Not at hc
  obtain ⟨g, g1, goff, gsum, gy⟩ := exists_dual (warm K w) y (hL.pos _).le hc
  have h0 : n ^ᵣ (0 : ℝ) = 1 := Real.rpow_zero _
  have hκ : n ^ᵣ (-0.004) * n = n ^ᵣ 0.996 := by
    nth_rw 2 [hL.self]
    rw [hL.mul]
    norm_num
  have hδ : 0 < n ^ᵣ (-2 * ω) := hL.pos _
  have hδ1 : n ^ᵣ (-2 * ω) ≤ 1 / 10 ^ 32 := by
    rw [one_div]
    exact hL.le_inv_const (le_trans (by norm_num) hQ) (by norm_num) (by linarith)
  have hκδ : 10 ^ 11 * n ^ᵣ (-0.004) ≤ n ^ᵣ (-2 * ω) := hL.absorb (le_trans (by norm_num) hQ) (by norm_num at hω' ⊢; linarith)
  have hδΔ : 10 ^ 33 * n ^ᵣ (-2 * ω) ≤ n ^ᵣ (-ω) := hL.absorb (le_trans (by norm_num) hQ) (by linarith)
  have hκ1 : 10 ^ 17 * n ^ᵣ (-0.004) ≤ 1 :=
    (hL.absorb (b := 0) (le_trans (by norm_num) hQ) (by norm_num at hω' ⊢; linarith)).trans_eq h0
  have h3 : n ^ᵣ (-3 * ω) ≤ n ^ᵣ (-2 * ω) := hL.mono (by linarith)
  let C : Finset (Cell n) := {e ∈ P | -(n ^ 2 * y e) ≤ -(∑ a, w a * y a) + n ^ᵣ (-2 * ω)}
  have hC : ∀ f ∈ C, f ∈ P := fun f hf => (mem_filter.mp hf).1
  refine .inl ⟨C, valid_centres hV fun f hf => ⟨hPH (hC f hf), hhot ▸ hV.dense.inside f (hPH (hC f hf))⟩,
    { direction_centres hd C with le := ht, hot_eq := hhot, card_cen := ?_, dens := fun f hf c hc => ?_ }⟩
  · refine le_trans ?_ (hw.card_centres hI hn hP hsign hd.one hδ (hδ1.trans (by norm_num)))
    have h4 := hL.absorb (a := 2 - 3 * ω) (b := -2 * ω + 2) (C := 90) (le_trans (by norm_num) hQ) (by linarith)
    have h5 : n ^ᵣ (-2 * ω + 2) = n ^ᵣ (-2 * ω) * (n : ℝ) ^ 2 := by
      rw [← hL.mul, hL.npow 2]
      norm_num
    rw [h5] at h4
    linarith
  · obtain ⟨ρ, h4, h5, h6⟩ := hw.exists_moment (κ := n ^ᵣ (-0.004)) hI hn hP hV.dense.inside hV.dense.many hV.even
      (fun v hv => hκ ▸ hloss v hv) (hκ ▸ hact.trans (hL.mono (by norm_num))) (hL.pos _).le hκ1 hd.off hd.sum hd.one hsign g1
      (fun e he => goff e fun h => he (mem_filter.mp h).1) (fun e he => goff e fun h => (mem_filter.mp h).2 he) gsum gy (hL.pos _)
      hδ hδ1 hκδ hδΔ (hsign f (hC f hf)) (mem_filter.mp hf).2 (hc.trans h3)
    refine ⟨ρ, h4, fun e he => le_trans ?_ (h5 e he), h6⟩
    have h7 := hL.absorb (a := -3 * ω) (b := -2 * ω) (C := 2) (le_trans (by norm_num) hQ) (by linarith)
    linarith

/-- **The alternative for the first domain.** The direction can be replaced by its opposite. -/
theorem moment_or_collapse (hV : K.Valid 0.004) (hhot : K.hot = K.act) (hact : (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62)
    (hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65)
    (hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) (hd : K.Direction t y ψ)
    (ht : t ≤ n ^ᵣ (1 + ω / 100)) (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4) :
    ∃ y ψ, (∃ C, (withCentres K C).Valid 0.004 ∧ (withCentres K C).Moment ω t y ψ) ∨
      ∃ P w Λ b, Collapse K ω t y ψ P w Λ b := by
  have h1 : (#K.H : ℝ) ≤ #{e ∈ K.H | y e ≤ 0} + #{e ∈ K.H | (-y) e ≤ 0} := by
    have h2 : K.H ⊆ ({e ∈ K.H | y e ≤ 0} : Finset (Cell n)) ∪ {e ∈ K.H | (-y) e ≤ 0} := fun e he => by
      simp only [mem_union, mem_filter, he, true_and, Pi.neg_apply, neg_nonpos]
      exact le_total _ _
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  have h2 : (#K.H : ℝ) + #K.Hᶜ = n ^ 2 := by
    have h5 := card_add_card_compl K.H
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h5
    exact_mod_cast h5
  have h3 : 10 ^ 7 * n ^ᵣ 1.65 ≤ (n : ℝ) ^ 2 := by
    rw [hL.npow 2]
    exact hL.absorb (le_trans (by norm_num) hQ) (by norm_num at hω' ⊢; linarith)
  by_cases h4 : NearHalf ({e ∈ K.H | y e ≤ 0} : Finset (Cell n))
  · exact ⟨y, ψ, alternative_of_half hV hhot hact hloss hd ht hL hQ hω hω' h4⟩
  · refine ⟨-y, -ψ, alternative_of_half hV hhot hact hloss (direction_neg hd) ht hL hQ hω hω' ?_⟩
    rw [NearHalf] at h4 ⊢
    rw [not_le] at h4
    linarith [sq_nonneg (n : ℝ)]

/-- **Result of this part.** A large Latin square has a core of the free case, or a core with one moment, or a first domain on
which the direction is close to an additive function on the cells with a hot letter. -/
theorem exists_moment_or_collapse (N₀ : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, Duplex.IsLatin L → ∃ K : Core L,
    K.Valid 0.004 ∧ K.hot = K.act ∧
      (K.Exact (Exps.ω N₀) ∨ (∃ t y ψ, K.Moment (Exps.ω N₀) t y ψ) ∨
        (K.ref = (fun _ => 1) ∧ (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62 ∧ (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65 ∧
          (∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) ∧
            ∃ t y ψ P w Λ b, Collapse K (Exps.ω N₀) t y ψ P w Λ b)) := by
  obtain ⟨η, h0, -, -, h1, n₀, h2⟩ := Exps.exists_threshold N₀ (max (10 ^ 40) (8 * 12 ^ 200))
  have hs := Exps.sets N₀
  have h3 : (Exps.first N₀).p ≤ 1 / 10 ^ 8 := by expo (Exps.first N₀)
  have hω : 1000 * η ≤ Exps.ω N₀ := by linarith [hs.2.1]
  have hω' : Exps.ω N₀ ≤ 1 / 10 ^ 4 := by linarith [hs.2.1, (Exps.first N₀).rel.1]
  refine ⟨n₀, fun n hn L hI => ?_⟩
  have hL := h2 n hn
  have hQ : (10 : ℝ) ^ 40 ≤ max (10 ^ 40) (8 * 12 ^ 200) := le_max_left _ _
  have hr : Range η (max (10 ^ 40) (8 * 12 ^ 200)) 0.60 (1 / 10 ^ 6) 0.009 200 :=
    { eta := by linarith
      low := by norm_num
      high := le_rfl
      cost := by norm_num
      cost_le := by norm_num
      gain_le := le_rfl
      const := le_trans (by norm_num) hQ
      steps := le_trans (by norm_num) hQ
      words := le_max_right _ _
      gain := by push_cast; linarith }
  obtain ⟨K, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exists_first hI hL hr hω hω'
  rcases h11 with h11 | ⟨t, y, ψ, ht, hd⟩
  · exact ⟨K, h4, h5, .inl (h4.exact_of_free h5 hL hr.const (by linarith) h7 h11)⟩
  obtain ⟨y', ψ', ⟨C, h12, h13⟩ | ⟨P, w, Λ, b, h12⟩⟩ := moment_or_collapse h4 h5 h8 h9 h10 hd ht hL hQ hω hω'
  · exact ⟨_, h12, h5, .inr (.inl ⟨t, y', ψ', h13⟩)⟩
  · exact ⟨K, h4, h5, .inr (.inr ⟨h6, h8, h9, h10, t, y', ψ', P, w, Λ, b, h12⟩)⟩

end

end Duplex.Weights
