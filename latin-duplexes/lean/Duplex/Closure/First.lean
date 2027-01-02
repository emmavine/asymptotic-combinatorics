module

public import Duplex.Closure.Second

@[expose] public section

/-!
# The first closure of a Latin square

Every large Latin square has a domain `H`, which contains almost all cells, with the properties `Core.Valid`, and with no
direction or one direction of moderate size. All principal letters are hot and all cells of `H` are allowed centres.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {η Q c σ ω : ℝ} {J : ℕ}

/-- The whole square, with the density one and the gap of reference. -/
theorem dense_whole (hL : Duplex.IsLatin L) (hn : 0 < n) : Duplex.Dense L univ univ (fun _ => 1) refGap where
  square := hL
  pos := hn
  gap_pos := by norm_num [refGap]
  gap_le := by norm_num [refGap]
  inside _ _ := subset_univ _
  many i := by
    have h1 : ({v ∈ (univ : Finset (Letter n)) | v.1 = i}) = ({i} : Finset (Fin 3)) ×ˢ univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [h1, card_product]
    simp
  nonneg _ := zero_le_one
  le _ := by norm_num
  degree v _ := by simp [card_star hL v]
  loss v _ := by simp [refGap]; positivity
  gap X _ := by
    have h1 : 0 ≤ ∑ v, X v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ (1 - refGap) * n * ∑ v, X v ^ 2 := by
      have : (0 : ℝ) ≤ 1 - refGap := by norm_num [refGap]
      positivity
    simpa using h2

theorem hot_whole (hL : Duplex.IsLatin L) (hn : 0 < n) : Hot L univ univ 0 where
  square := hL
  pos := hn
  many := by
    simp only [subset_univ, filter_true, card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]
  lost := by simp

/-- A smaller loss of degree is a stronger property. -/
theorem Core.Valid.mono {K : Core L} {σ' : ℝ} (h : K.Valid σ) (hL : Large η Q n) (hσ : σ' ≤ σ) : K.Valid σ' :=
  { h with
    small := h.small.trans (hL.mono (by linarith))
    loss := fun v hv => (h.loss v hv).trans (hL.mono (by linarith)) }

/-- **The first domain** of every large Latin square. -/
theorem exists_first (hI : Duplex.IsLatin L) (hL : Large η Q n) (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hω : 1000 * η ≤ ω)
    (hω' : ω ≤ 1 / 10 ^ 4) : ∃ K : Core L, K.Valid 0.004 ∧ K.hot = K.act ∧ K.ref = (fun _ => 1) ∧ K.cen = K.H ∧
      (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62 ∧ (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65 ∧
      (∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) ∧
      (K.NoDirection ω ∨ ∃ t y ψ, t ≤ n ^ᵣ (1 + ω / 100) ∧ K.Direction t y ψ) := by
  have hη := hr.eta
  have hη0 := hL.eta
  have hQ := hr.const
  have hn : 0 < n := hL.one
  have hn' := hL.n_pos
  have htype (i : Fin 3) : #{v ∈ (univ : Finset (Letter n)) | v.1 = i} = n := by
    have h1 : ({v ∈ (univ : Finset (Letter n)) | v.1 = i}) = ({i} : Finset (Fin 3)) ×ˢ univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [h1, card_product]
    simp
  obtain ⟨R, X, φ, δ, p, -, heven, hR, hX, hlight, hroom, o⟩ := exists_output hL hr (β := 0.005) (by linarith) le_rfl
    (dense_whole hI hn) ((hot_whole hI hn).mono (subset_refl _) (hL.pos _).le)
    (fun v _ => by simp [refGap]; positivity) fun i => by rw [htype]; linarith
  replace hR := hR.trans (hL.mono (b := 1.61) (by norm_num))
  replace hX := hX.trans (hL.mono (b := 0.62) (by norm_num))
  let K : Core L := ⟨univ \ X, univ \ X, mask L univ R X, fun _ => 1, mask L univ R X⟩
  have hactc : K.actᶜ = X := by
    ext v
    simp [K]
  have hsmall : (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62 := by
    rw [hactc]
    exact hX
  have hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996 := fun v hv => by
    have h0 := loss_mask (D := univ) hI (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => by norm_num) R X
      (mem_sdiff.mp hv).2
    have h1 : (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ 7 * (#{e ∈ R | v ∈ latin L e} + #X) := by
      simpa [K, mask] using h0
    have h2 := hlight v (mem_univ _) (mem_sdiff.mp hv).2
    have h3 : (#{e ∈ R | v ∈ latin L e} : ℝ) + #X ≤ n ^ᵣ 0.9955 :=
      hL.le_add h2 hX (by norm_num; linarith) (by norm_num; linarith)
    exact h1.trans (hL.le_const_mul (by linarith) h3 (by positivity) (by norm_num; linarith))
  have hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65 := by
    have h1 : K.Hᶜ ⊆ R ∪ ({e | ¬ Disjoint (latin L e) X} : Finset (Cell n)) := fun e he => by
      simp only [K, mem_compl, mem_mask, mem_union, mem_filter, mem_univ, true_and] at he ⊢
      tauto
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch hI X) _))
    have h3 : (#K.Hᶜ : ℝ) ≤ #R + #X * n := by exact_mod_cast h2
    refine h3.trans (hL.le_add (a := 1.61) (b := 1.62) hR ?_ (by linarith) (by linarith))
    exact hL.le_mul hX hL.self.le (Nat.cast_nonneg _) (by norm_num)
  have hb : K.Base 0.004 := by
    refine ⟨o.closed.dense, fun v hv => hroom v hv, hsmall.trans (hL.mono (by norm_num)), fun i j => ?_⟩
    have h1 (i : Fin 3) : #{v ∈ K.act | v.1 = i} + #{v ∈ X | v.1 = i} = n := by
      refine Eq.trans ?_ (htype i)
      rw [← card_union_of_disjoint (disjoint_left.mpr fun v h2 h3 =>
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h3).1)]
      congr 1
      ext v
      simp only [K, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have h2 := h1 i
    have h3 := h1 j
    have h4 := heven i j
    omega
  obtain ⟨h1, h2⟩ := first_alternative (K := K) o hL hr hb (by linarith) hω hω'
  refine ⟨K, ⟨hb, subset_refl _, fun e he => ?_, ?_, fun v hv => ?_, fun f hf => ⟨hf, hb.dense.inside f hf⟩, h1⟩, rfl, rfl, rfl, hsmall, hH, hloss, h2⟩
  · exact not_disjoint_iff.mpr ⟨_, label_mem 0 e, hb.dense.inside e he (label_mem 0 e)⟩
  · have h3 : ({e ∈ K.H | latin L e ⊆ K.hot} : Finset (Cell n)) = K.H := filter_true_of_mem fun e he => hb.dense.inside e he
    have h4 : (#K.H : ℝ) + #K.Hᶜ = n ^ 2 := by
      have h5 := card_add_card_compl K.H
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h5
      exact_mod_cast h5
    have h5 := hL.absorb (a := 1.65) (b := 2) (C := 10) (by linarith) (by linarith)
    have h6 := hL.npow 2
    push_cast at h6
    rw [← h6] at h5
    rw [h3]
    nlinarith
  · refine (Nat.cast_le.mpr (card_le_card fun e he => ?_)).trans ((hloss v hv).trans (hL.mono (by norm_num)))
    obtain ⟨h3, h4, -⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, h3, h4⟩

end

end Duplex.Closure
