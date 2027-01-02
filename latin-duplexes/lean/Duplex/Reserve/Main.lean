module

public import Duplex.Reserve.Domain

@[expose] public section

/-!
# The core of a large Latin square

Every large Latin square has a core with one of three forms: one direction with densities of prescribed moment, no direction and
all principal letters hot, or no direction and a reserve of cold cells.
-/

namespace Duplex.Reserve
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Weights Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {η Q ω t : ℝ} {y w : Cell n → ℝ} {ψ : Phase n} {P : Finset (Cell n)} {Λ : ℝ}
  {b : Letter n → ℝ} {J : ℕ}

/-- The density one, when all principal letters are hot. -/
theorem reference_one (hV : K.Valid 0.004) (hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65) (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q)
    (hη : η ≤ 0.1) : Reference K K.act fun _ => 1 where
  sub := subset_rfl
  many := by
    have h1 : ({e ∈ part K K.act | latin L e ⊆ K.act} : Finset (Cell n)) = K.H := by
      ext e
      simp only [part, mem_filter]
      refine ⟨fun h => h.1.1, fun h => ?_⟩
      have h2 := hV.dense.inside e h
      exact ⟨⟨h, not_disjoint_iff.mpr ⟨_, label_mem 0 e, h2 (label_mem 0 e)⟩⟩, h2⟩
    have h2 : (#K.H : ℝ) + #K.Hᶜ = n ^ 2 := by
      have h5 := card_add_card_compl K.H
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h5
      exact_mod_cast h5
    have h3 := hL.absorb (a := 1.65) (b := 2) (C := 10) (le_trans (by norm_num) hQ) (by linarith)
    have h4 : (n : ℝ) ^ 2 = n ^ᵣ 2 := by rw [hL.npow 2]; norm_num
    have h5 : 0 ≤ (n : ℝ) ^ 2 := by positivity
    rw [← h4] at h3
    rw [h1]
    linarith
  dense act D hact inside many loss := by
    have hn := hV.dense.npos
    have h1 : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, (1 : ℝ) ≤ refGap * n / 40 := fun v hv => by
      have h2 := loss v hv
      have h3 : ({e | v ∈ latin L e ∧ e ∉ D ∧ ¬ Disjoint (latin L e) K.act} : Finset (Cell n)) =
          ({e | v ∈ latin L e ∧ e ∉ D} : Finset (Cell n)) := by
        ext e
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, not_disjoint_iff.mpr ⟨v, h.1, hact hv⟩⟩⟩
      rw [h3] at h2
      rw [sum_const, nsmul_eq_mul, mul_one, refGap]
      norm_num at h2 ⊢
      linarith
    exact ⟨(dense_whole hV.dense.square hV.dense.pos).mask (subset_univ _) inside many fun v hv => (h1 v hv).trans (by
      rw [refGap]
      linarith), h1⟩

/-- The density of the Perron weight, for the case with a reserve. -/
theorem reference_half (hV : K.Valid 0.004) (h : Collapse K ω t y ψ P w Λ b) : Reference K (hotSet L w) (half L w) where
  sub := h.perron.hot_sub fun e he => hV.dense.inside e (h.sub he)
  many := by
    have h1 := h.perron.card_hot hV.dense.square hV.dense.pos h.large
    have h2 : (#{e ∈ P | latin L e ⊆ hotSet L w} : ℝ) ≤ #{e ∈ part K (hotSet L w) | latin L e ⊆ hotSet L w} := by
      exact_mod_cast card_le_card fun e he => by
        obtain ⟨h3, h4⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.sub h3, not_disjoint_iff.mpr ⟨_, label_mem 0 e, h4 (label_mem 0 e)⟩⟩, h4⟩
    have h3 : 0 ≤ (n : ℝ) ^ 2 := by positivity
    linarith
  dense act D hact inside many loss := by
    have hn := hV.dense.npos
    refine ⟨(h.perron.dense_half hV.dense.square hV.dense.pos h.large inside many loss).1, fun v hv => ?_⟩
    refine (h.perron.loss_le hV.dense.square hV.dense.pos h.large (loss v hv)).trans ?_
    rw [refGap]
    norm_num
    linarith

/-- **The second case of the choice of the density** gives a core without direction. -/
theorem exists_exact (hV : K.Valid 0.004) (hact : (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62) (hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65)
    (hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) (h : Collapse K ω t y ψ P w Λ b)
    (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4) (hJ1 : 10 ^ 13 * (J : ℝ) ≤ Q)
    (hJ2 : 8 * 12 ^ J ≤ Q) (hJ : 1 ≤ J * (ω / 2 - η)) :
    ∃ K' : Core L, K'.Valid (ω / 20) ∧ K'.Exact ω ∧ (K'.hot = K'.act ∨ ∃ θ res, K'.Reserve θ res) := by
  have hη := hL.eta
  have hI := hV.dense.square
  have hn := hV.dense.pos
  have hn' := hL.n_pos
  obtain ⟨χ, z, hz, hz1, hz2, hbad⟩ := exists_phase hV hH hloss h hL hQ hω hω' hJ1 hJ2 hJ
  let I : Finset (Cell n) := {e ∈ K.H | Disjoint (latin L e) (hotSet L w) ∧ cellSum (latin L) χ e ≠ 0}
  rcases le_or_gt (#I : ℝ) (n ^ᵣ (2 - 0.7 * ω)) with hc | hc
  · -- few cold cells are not exact: all principal letters become hot
    have hB : (#{e ∈ part K K.act | cellSum (latin L) χ e ≠ 0} : ℝ) ≤ n ^ᵣ (2 - 0.69 * ω) := by
      have h1 : ({e ∈ part K K.act | cellSum (latin L) χ e ≠ 0} : Finset (Cell n)) ⊆
          {e ∈ warm K w | cellSum (latin L) χ e ≠ 0} ∪ I := fun e he => by
        simp only [I, part, warm, mem_filter, mem_union] at he ⊢
        tauto
      have h2 : (#{e ∈ part K K.act | cellSum (latin L) χ e ≠ 0} : ℝ) ≤
          #{e ∈ warm K w | cellSum (latin L) χ e ≠ 0} + #I := by exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
      exact h2.trans (hL.le_add hbad hc (by linarith) (by linarith))
    obtain ⟨X, H, -, -, -, -, -, h1, h2⟩ := exists_second hV hact hH hloss (reference_one hV hH hL hQ (by linarith)) hz hz1 hz2 hB
      le_rfl (by linarith) hL hQ hω hω' hJ1 hJ2 hJ
    refine ⟨_, h1, h1.exact_of_free rfl hL (le_trans (by norm_num) hQ) (by linarith) ?_ h2, .inl rfl⟩
    exact filter_true_of_mem fun e he => h1.dense.inside e he
  · -- many cold cells are not exact: they are the reserve
    obtain ⟨X, H, hX1, hX2, h1, h2, h3, h4, h5⟩ := exists_second hV hact hH hloss (reference_half hV h) hz hz1 hz2 hbad
      (by linarith) (by linarith) hL hQ hω hω' hJ1 hJ2 hJ
    have hinside : ∀ e ∈ H, latin L e ⊆ K.act \ X := h4.dense.inside
    have hsmall : 10 ^ 30 * (#(K.act \ X)ᶜ : ℝ) ≤ n := by
      have h6 := hL.absorb (a := 1 - ω / 20) (b := 1) (C := 10 ^ 30) (le_trans (by norm_num) hQ) (by linarith)
      rw [← hL.self] at h6
      have h7 : (#(K.act \ X)ᶜ : ℝ) ≤ n ^ᵣ (1 - ω / 20) := h4.small
      linarith
    refine ⟨_, h4, ⟨fun e he h6 => mem_filter.mpr ⟨he, h6⟩, h5, ?_⟩, .inr ⟨χ, {e ∈ I | Disjoint (latin L e) X}, h2,
      fun e he => ?_, ?_, fun e he => ?_⟩⟩
    · exact h.perron.exists_reserve_density hI hn h.large hinside h4.dense.many h3 h4.even hsmall
        fun e he => (mem_filter.mp (h1 he)).2
    · obtain ⟨h6, h7⟩ := mem_filter.mp he
      obtain ⟨h8, h9, -⟩ := mem_filter.mp h6
      exact ⟨fun v hv => mem_sdiff.mpr ⟨hV.dense.inside e h8 hv, disjoint_left.mp h7 hv⟩,
        disjoint_of_subset_right sdiff_subset h9⟩
    · have h6 : I ⊆ {e ∈ I | Disjoint (latin L e) X} ∪ ({e | ¬ Disjoint (latin L e) X} : Finset (Cell n)) := fun e he => by
        by_cases h7 : Disjoint (latin L e) X
        · exact mem_union_left _ (mem_filter.mpr ⟨he, h7⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h7⟩)
      have h7 := (card_le_card h6).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch hI X) _))
      have h8 : (#I : ℝ) ≤ #{e ∈ I | Disjoint (latin L e) X} + #X * n := by exact_mod_cast h7
      have h9 : (#X : ℝ) * n ≤ n ^ᵣ (2 - 0.76 * ω) := hL.le_mul hX2 hL.self.le hn'.le (by linarith)
      have h10 := hL.ge_sub (c := 1.86) hc.le h9 (by linarith) (by norm_num at hω' ⊢; linarith)
      have h11 := hL.pos 1.86
      linarith
    · obtain ⟨h6, -⟩ := mem_filter.mp he
      obtain ⟨h8, -, h9⟩ := mem_filter.mp h6
      refine ⟨h9, ?_⟩
      rw [← hz e h8]
      exact (norm_coe_le _).trans (hz1 e h8)

/-- **The core of a large Latin square**, for every value of the parameter `N₀`. -/
theorem core_goal (N₀ : ℕ) : Core.Goal N₀ := by
  have hpos := Exps.ω_pos N₀
  let J := ⌈4 / Exps.ω N₀⌉₊
  let Q : ℝ := max (10 ^ 40) (max (10 ^ 13 * J) (8 * 12 ^ J))
  have hQ : (10 : ℝ) ^ 40 ≤ Q := le_max_left _ _
  obtain ⟨η, h0, -, -, h1, n₁, h2⟩ := Exps.exists_threshold N₀ Q
  have hs := Exps.sets N₀
  have h3 : (Exps.first N₀).p ≤ 1 / 10 ^ 8 := by expo (Exps.first N₀)
  have hω : 1000 * η ≤ Exps.ω N₀ := by linarith [hs.2.1]
  have hω' : Exps.ω N₀ ≤ 1 / 10 ^ 4 := by linarith [hs.2.1]
  have hJ : 1 ≤ J * (Exps.ω N₀ / 2 - η) := by
    have h4 : 4 / Exps.ω N₀ ≤ J := Nat.le_ceil _
    rw [div_le_iff₀ hpos] at h4
    have h5 : (J : ℝ) * (Exps.ω N₀ / 4) ≤ J * (Exps.ω N₀ / 2 - η) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨n₂, h4⟩ := exists_moment_or_collapse N₀
  refine ⟨max n₁ n₂, fun n hn L hI => ?_⟩
  have hL := h2 n ((le_max_left _ _).trans hn)
  obtain ⟨K, hV, hhot, h5 | ⟨t, y, ψ, h5⟩ | ⟨-, hact, hH, hloss, t, y, ψ, P, w, Λ, b, h5⟩⟩ := h4 n ((le_max_right _ _).trans hn) L hI
  · exact ⟨K, .inr ⟨hV.mono hL (by linarith), h5, .inl hhot⟩⟩
  · exact ⟨K, .inl ⟨hV, t, y, ψ, h5⟩⟩
  · obtain ⟨K', h6⟩ := exists_exact hV hact hH hloss h5 hL hQ hω hω' ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hJ
    exact ⟨K', .inr h6⟩

end

end Duplex.Reserve
