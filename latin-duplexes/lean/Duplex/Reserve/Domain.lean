module

public import Duplex.Reserve.Collapse

@[expose] public section

/-!
# The second domain

The domain is a part of the first one: the cells with a letter in a given set `h`. A phase `χ` has small values on the first
domain and is exact at almost all cells of the part. Remove the other cells, the stars which lost many cells, and use the
closure again. On the result, `χ` is exact and there is no direction. The same statement serves for the case where all principal
letters are hot, and for the case with a reserve.
-/

namespace Duplex.Reserve
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {h X X' A : Finset (Letter n)} {R R' D : Finset (Cell n)} {ρ : Cell n → ℝ}
  {η Q ω s : ℝ} {χ : Phase n} {z : Cell n → ℝ} {J : ℕ} {v : Letter n}

/-- The cells of the domain with a letter in `h`. -/
def part (K : Core L) (h : Finset (Letter n)) : Finset (Cell n) := {e ∈ K.H | ¬ Disjoint (latin L e) h}

theorem part_sub : part K h ⊆ K.H := filter_subset _ _

/-- A density for the domains which lose few cells with a letter in `h`. -/
structure Reference (K : Core L) (h : Finset (Letter n)) (ρ : Cell n → ℝ) : Prop where
  sub : h ⊆ K.act
  many : 0.33 * (n : ℝ) ^ 2 ≤ #{e ∈ part K h | latin L e ⊆ h}
  dense : ∀ (act : Finset (Letter n)) (D : Finset (Cell n)), act ⊆ K.act → (∀ e ∈ D, latin L e ⊆ act) →
    (∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i}) →
    (∀ v ∈ act, 10 ^ 32 * (#{e | v ∈ latin L e ∧ e ∉ D ∧ ¬ Disjoint (latin L e) h} : ℝ) ≤ n) →
    Duplex.Dense L act D ρ refGap ∧ ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, ρ e ≤ refGap * n / 40

/-- The core with the domain `H`, without the letters of `X`. -/
def second (K : Core L) (h : Finset (Letter n)) (ρ : Cell n → ℝ) (X : Finset (Letter n)) (H : Finset (Cell n)) : Core L :=
  ⟨K.act \ X, h \ X, H, ρ, {e ∈ H | latin L e ⊆ h \ X}⟩

theorem mask_mask : mask L (mask L D R X) R' X' = mask L D (R ∪ R') (X ∪ X') := by
  ext e
  simp only [mem_mask, mem_union, disjoint_union_right]
  tauto

theorem even_sdiff (hA : Even A) (hX : Even X) (h : X ⊆ A) : Even (A \ X) := fun i j => by
  have h1 (i : Fin 3) : #{v ∈ A \ X | v.1 = i} + #{v ∈ X | v.1 = i} = #{v ∈ A | v.1 = i} := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun v h2 h3 =>
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h3).1)]
    congr 1
    ext v
    simp only [mem_union, mem_filter, mem_sdiff]
    have := @h v
    tauto
  have h2 := h1 i
  have h3 := h1 j
  have h4 := hA i j
  have h5 := hX i j
  omega

theorem even_union (hX : Even X) (hX' : Even X') (h : Disjoint X X') : Even (X ∪ X') := fun i j => by
  have h1 (i : Fin 3) : #{v ∈ X ∪ X' | v.1 = i} = #{v ∈ X | v.1 = i} + #{v ∈ X' | v.1 = i} := by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rw [h1, h1, hX i j, hX' i j]

/-- The number of letters of one type in a set with a small complement. -/
theorem type_ge (A : Finset (Letter n)) (i : Fin 3) : (n : ℝ) ≤ #{v ∈ A | v.1 = i} + #Aᶜ := by
  have h1 : n ≤ #{v ∈ A | v.1 = i} + #Aᶜ := by
    refine le_trans ?_ ((card_le_card (s := ({i} : Finset (Fin 3)) ×ˢ (univ : Finset (Fin n))) fun v hv => ?_).trans
      (card_union_le _ _))
    · simp
    · have h6 : v.1 = i := mem_singleton.mp (mem_product.mp hv).1
      by_cases h7 : v ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨h7, h6⟩)
      · exact mem_union_right _ (mem_compl.mpr h7)
  exact_mod_cast h1

theorem compl_sdiff_le (A X : Finset (Letter n)) : (#(A \ X)ᶜ : ℝ) ≤ #Aᶜ + #X := by
  exact_mod_cast (card_le_card fun v hv => by
    simp only [mem_compl, mem_sdiff, mem_union] at hv ⊢
    tauto).trans (card_union_le _ _)

/-- The cells with a letter in `h` which one letter loses, when `R` and the stars of `X` are removed. -/
theorem lost_part (hI : Duplex.IsLatin L) (hv : v ∉ X) :
    (#{e | v ∈ latin L e ∧ e ∉ mask L (part K h) R X ∧ ¬ Disjoint (latin L e) h} : ℝ) ≤
      #{e | v ∈ latin L e ∧ e ∉ K.H} + 7 * (#{e ∈ R | v ∈ latin L e} + #X) := by
  have h1 := loss_mask (D := K.H) hI (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => by norm_num) R X hv
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  refine le_trans ?_ h1
  exact_mod_cast card_le_card fun e he => by
    obtain ⟨h2, h3, h4⟩ := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, h2, fun h5 => h3 ?_⟩
    obtain ⟨h6, h7, h8⟩ := mem_filter.mp h5
    exact mem_mask.mpr ⟨mem_filter.mpr ⟨h6, h4⟩, h7, h8⟩

/-- **The second domain.** -/
theorem exists_second (hV : K.Valid 0.004) (hact : (#K.actᶜ : ℝ) ≤ n ^ᵣ 0.62) (hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65)
    (hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) (r : Reference K h ρ) (hz : IsLift L K.H χ z)
    (hz1 : ∀ e ∈ K.H, |z e| ≤ n ^ᵣ (-0.56)) (hz2 : proj L K.act K.H z ≠ 0)
    (hB : (#{e ∈ part K h | cellSum (latin L) χ e ≠ 0} : ℝ) ≤ n ^ᵣ (2 - s)) (hs : 0.69 * ω ≤ s) (hs' : s ≤ ω)
    (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4) (hJ1 : 10 ^ 13 * (J : ℝ) ≤ Q)
    (hJ2 : 8 * 12 ^ J ≤ Q) (hJ : 1 ≤ J * (ω / 2 - η)) :
    ∃ (X : Finset (Letter n)) (H : Finset (Cell n)), X ⊆ K.act ∧ (#X : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω) ∧ H ⊆ part K h ∧
      (∀ e ∈ H, cellSum (latin L) χ e = 0) ∧
      (∀ v ∈ K.act \ X, 10 ^ 32 * (#{e | v ∈ latin L e ∧ e ∉ H ∧ ¬ Disjoint (latin L e) h} : ℝ) ≤ n) ∧
      (second K h ρ X H).Valid (ω / 20) ∧ (second K h ρ X H).NoDirection ω := by
  have hη := hL.eta
  have hI := hV.dense.square
  have hn := hV.dense.pos
  have hn' := hL.n_pos
  have hQ' : (1000 : ℝ) ≤ Q := le_trans (by norm_num) hQ
  have hr : Range η Q 0.52 (ω / 200) (ω / 2) J :=
    { eta := by linarith
      low := le_rfl
      high := by norm_num
      cost := by linarith
      cost_le := by linarith
      gain_le := by linarith
      const := le_trans (by norm_num) hQ
      steps := hJ1
      words := hJ2
      gain := hJ }
  set B : Finset (Cell n) := {e ∈ part K h | cellSum (latin L) χ e ≠ 0} with hBdef
  -- small sets of letters
  have small {x : ℝ} (hx : x ≤ n ^ᵣ (1 - 0.06 * ω)) : 10 ^ 32 * x ≤ n := by
    have h1 := hL.absorb (a := 1 - 0.06 * ω) (b := 1) (C := 10 ^ 32) (le_trans (by norm_num) hQ) (by linarith)
    rw [← hL.self] at h1
    linarith
  have few {Y : Finset (Letter n)} (hY : (#Y : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω)) : (#Y : ℝ) ≤ n ^ᵣ (1 - 0.58 * ω) :=
    hY.trans (hL.mono (by linarith))
  have hcompl {Y : Finset (Letter n)} (hY : (#Y : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω)) :
      (#(K.act \ Y)ᶜ : ℝ) ≤ n ^ᵣ (1 - 0.5 * ω) :=
    (compl_sdiff_le _ _).trans (hL.le_add hact (few hY) (by linarith) (by linarith))
  have hmany {Y : Finset (Letter n)} (hY : (#Y : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω)) (i : Fin 3) :
      0.6 * (n : ℝ) ≤ #{v ∈ K.act \ Y | v.1 = i} := by
    have h1 := type_ge (K.act \ Y) i
    have h2 := small ((hcompl hY).trans (hL.mono (by linarith)))
    linarith
  have hlost {Y : Finset (Letter n)} {T : Finset (Cell n)} (hY : (#Y : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω)) {v : Letter n}
      (hv : v ∈ K.act \ Y) (hT : (#{e ∈ T | v ∈ latin L e} : ℝ) ≤ n ^ᵣ (1 - 0.095 * ω)) :
      (#{e | v ∈ latin L e ∧ e ∉ mask L (part K h) T Y ∧ ¬ Disjoint (latin L e) h} : ℝ) ≤ n ^ᵣ (1 - 0.06 * ω) := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    refine (lost_part hI h2).trans (hL.le_add (hloss v h1) (a := 0.996) (b := 1 - 0.08 * ω) ?_ (by linarith) (by linarith))
    have h3 : (#{e ∈ T | v ∈ latin L e} : ℝ) + #Y ≤ n ^ᵣ (1 - 0.09 * ω) := hL.le_add hT (few hY) (by linarith) (by linarith)
    exact hL.le_const_mul (by linarith) h3 (by positivity) (by linarith)
  -- the first stars
  have hlac := hL.pos (1 - ω / 10)
  have hY0 : 9 * (#(heavy L K.act B (n ^ᵣ (1 - ω / 10))) : ℝ) ≤ 3 * n ^ᵣ (1 - s + 0.105 * ω) := by
    have h1 := heavy_card L K.act B (n ^ᵣ (1 - ω / 10))
    have h2 : (#(heavy L K.act B (n ^ᵣ (1 - ω / 10))) : ℝ) ≤ 3 * #B / n ^ᵣ (1 - ω / 10) := by
      rw [le_div_iff₀ hlac, mul_comm]
      exact h1
    have h3 : 3 * (3 * #B / n ^ᵣ (1 - ω / 10)) ≤ n ^ᵣ (1 - s + 0.105 * ω) := by
      have h4 : 9 * (#B : ℝ) / n ^ᵣ (1 - ω / 10) ≤ n ^ᵣ (1 - s + 0.105 * ω) :=
        hL.le_div (hL.le_const_mul (by linarith) hB (Nat.cast_nonneg _) le_rfl) le_rfl (by linarith)
      refine le_trans (le_of_eq ?_) h4
      ring
    linarith
  have hY1 : (#(heavy L K.act B (n ^ᵣ (1 - ω / 10))) : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω) := by
    have h1 := hL.mono (a := 1 - s + 0.105 * ω) (b := 1 - s + 0.11 * ω) (by linarith)
    have h2 := hL.pos (1 - s + 0.105 * ω)
    linarith
  obtain ⟨X₁, -, hX1, hX2, hX3, hX4⟩ := exists_even (X := ∅) (Y := heavy L K.act B (n ^ᵣ (1 - ω / 10))) (act := K.act)
    (fun _ _ => rfl) (empty_subset _) (filter_subset _ _) fun i => by
      have h1 := type_ge K.act i
      have h2 := small (hact.trans (hL.mono (by linarith)))
      have h3 := small ((few hY1).trans (hL.mono (by linarith)))
      have h4 : (#(heavy L K.act B (n ^ᵣ (1 - ω / 10))) : ℝ) ≤ #{v ∈ K.act | v.1 = i} := by linarith
      simp only [filter_empty, card_empty, zero_add, sdiff_empty]
      exact_mod_cast h4
  rw [card_empty, zero_add, sdiff_empty] at hX4
  have hX5 : (#X₁ : ℝ) ≤ n ^ᵣ (1 - s + 0.105 * ω) := by
    rw [hX4]
    push_cast
    linarith
  have hX6 : (#X₁ : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω) := hX5.trans (hL.mono (by linarith))
  have hBdeg : ∀ v ∈ K.act, v ∉ X₁ → (#{e ∈ B | v ∈ latin L e} : ℝ) ≤ n ^ᵣ (1 - ω / 10) := fun v h1 h2 => by
    by_contra! h3
    exact h2 (hX1 (mem_filter.mpr ⟨h1, h3⟩))
  have inside {T : Finset (Cell n)} {Y : Finset (Letter n)} : ∀ e ∈ mask L (part K h) T Y, latin L e ⊆ K.act \ Y :=
    fun e he v hv => by
      obtain ⟨h1, -, h2⟩ := mem_mask.mp he
      exact mem_sdiff.mpr ⟨hV.dense.inside e (part_sub h1) hv, disjoint_left.mp h2 hv⟩
  obtain ⟨hD, hroom⟩ := r.dense (K.act \ X₁) (mask L (part K h) B X₁) sdiff_subset inside
    (fun i => by linarith [hmany hX6 i]) fun v hv =>
      small (hlost hX6 hv ((hBdeg v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).trans (hL.mono (by linarith))))
  have hmany0 : 0.3 * (n : ℝ) ^ 2 ≤ #{e | latin L e ⊆ h} := by
    have h2 : (#{e ∈ part K h | latin L e ⊆ h} : ℝ) ≤ #{e | latin L e ⊆ h} := by
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    have h3 : 0 ≤ (n : ℝ) ^ 2 := by positivity
    linarith [r.many]
  have hXn : (#X₁ : ℝ) * n ≤ n ^ᵣ (2 - s + 0.105 * ω) := hL.le_mul hX5 hL.self.le hn'.le (by linarith)
  have hhot : Hot L h (mask L (part K h) B X₁) (n ^ᵣ (-(ω / 2) - η)) := by
    refine ⟨hI, hn, hmany0, ?_⟩
    rw [show -(ω / 2) - η = -(ω / 2 + η) by ring, ← power_split hL]
    have h1 : ({e | ¬ Disjoint (latin L e) h ∧ e ∉ mask L (part K h) B X₁} : Finset (Cell n)) ⊆
        (K.Hᶜ ∪ B) ∪ ({e | ¬ Disjoint (latin L e) X₁} : Finset (Cell n)) := fun e he => by
      obtain ⟨h2, h3⟩ := (mem_filter.mp he).2
      simp only [mem_mask, part, mem_filter, mem_union, mem_compl, mem_univ, true_and] at h3 ⊢
      tauto
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_touch hI X₁)))
    have h3 : (#{e | ¬ Disjoint (latin L e) h ∧ e ∉ mask L (part K h) B X₁} : ℝ) ≤ #K.Hᶜ + #B + #X₁ * n := by exact_mod_cast h2
    refine h3.trans (hL.le_add (a := 2 - s + 2 * η) (b := 2 - s + 0.105 * ω) ?_ hXn (by linarith) (by linarith))
    exact hL.le_add (a := 1.65) (b := 2 - s) hH hB (by linarith) (by linarith)
  -- the closure
  obtain ⟨R, X₂, φ, δ, p, hR1, hR2, hR3, hR4, hR5, hR6, o⟩ := exists_output hL hr (β := ω / 10) (by linarith) (by linarith) hD
    hhot hroom (hmany hX6)
  rw [mask_mask] at o hR6
  have hsd : (K.act \ X₁) \ X₂ = K.act \ (X₁ ∪ X₂) := by
    ext v
    simp only [mem_sdiff, mem_union]
    tauto
  rw [hsd] at o hR6
  set X := X₁ ∪ X₂ with hXdef
  set H := mask L (part K h) (B ∪ R) X with hHdef
  have hXsub : X ⊆ K.act := union_subset hX2 (hR1.trans sdiff_subset)
  have hXc : (#X : ℝ) ≤ n ^ᵣ (1 - s + 0.11 * ω) := by
    have h1 : (#X : ℝ) ≤ #X₁ + #X₂ := by exact_mod_cast card_union_le _ _
    exact h1.trans (hL.le_add hX5 hR4 (by linarith) (by norm_num at hω' ⊢; linarith))
  have hXe : Even X := even_union hX3 hR2 (disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (hR1 h2)).2 h1)
  have hHp : H ⊆ part K h := mask_sub _ _ _ _
  have hHl : ∀ v ∈ K.act \ X,
      (#{e | v ∈ latin L e ∧ e ∉ H ∧ ¬ Disjoint (latin L e) h} : ℝ) ≤ n ^ᵣ (1 - 0.06 * ω) := fun v hv => by
    refine hlost hXc hv ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    rw [hXdef, mem_union, not_or] at h2
    have h3 : (#{e ∈ B ∪ R | v ∈ latin L e} : ℝ) ≤ #{e ∈ B | v ∈ latin L e} + #{e ∈ R | v ∈ latin L e} := by
      rw [filter_union]
      exact_mod_cast card_union_le _ _
    exact h3.trans (hL.le_add (hBdeg v h1 h2.1) (hR5 v (mem_sdiff.mpr ⟨h1, h2.1⟩) h2.2) (by linarith) (by linarith))
  have hχ : ∀ e ∈ H, cellSum (latin L) χ e = 0 := fun e he => by
    obtain ⟨h1, h2, -⟩ := mem_mask.mp he
    by_contra h3
    exact h2 (mem_union_left _ (mem_filter.mpr ⟨h1, h3⟩))
  have hb : (second K h ρ X H).Base (ω / 20) :=
    ⟨o.closed.dense, hR6, (hcompl hXc).trans (hL.mono (by linarith)), even_sdiff hV.even hXe hXsub⟩
  obtain ⟨he, h0⟩ := second_alternative (K := second K h ρ X H) (ω := ω) o hL hr hb (by linarith) (by linarith) hV.dense hχ
    (hz.small hz1) hz2
  refine ⟨X, H, hXsub, hXc, hHp, hχ, fun v hv => small (hHl v hv), ⟨hb, sdiff_subset_sdiff r.sub subset_rfl, fun e he => ?_, ?_,
    fun v hv => ?_, fun f hf => ⟨(mem_filter.mp hf).1, (mem_filter.mp hf).2⟩, he⟩, h0⟩
  · obtain ⟨h1, -, h2⟩ := mem_mask.mp he
    obtain ⟨v, h3, h4⟩ := not_disjoint_iff.mp (mem_filter.mp h1).2
    exact not_disjoint_iff.mpr ⟨v, h3, mem_sdiff.mpr ⟨h4, disjoint_left.mp h2 h3⟩⟩
  · have h1 : ({e ∈ part K h | latin L e ⊆ h} : Finset (Cell n)) ⊆
        ({e ∈ H | latin L e ⊆ h \ X} ∪ (B ∪ R)) ∪ ({e | ¬ Disjoint (latin L e) X} : Finset (Cell n)) := fun e he => by
      obtain ⟨h2, h3⟩ := mem_filter.mp he
      by_cases h4 : Disjoint (latin L e) X
      · by_cases h5 : e ∈ B ∪ R
        · exact mem_union_left _ (mem_union_right _ h5)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_mask.mpr ⟨h2, h5, h4⟩,
            fun v hv => mem_sdiff.mpr ⟨h3 hv, disjoint_left.mp h4 hv⟩⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)) (card_touch hI X)))
    have h3 : (#{e ∈ part K h | latin L e ⊆ h} : ℝ) ≤ #{e ∈ H | latin L e ⊆ h \ X} + (#B + #R) + #X * n := by exact_mod_cast h2
    have h4 : (#X : ℝ) * n ≤ n ^ᵣ (2 - 0.58 * ω) := hL.le_mul (few hXc) hL.self.le hn'.le (by linarith)
    have h5 : (#B : ℝ) + #R ≤ n ^ᵣ (2 - 0.58 * ω) := hL.le_add hB hR3 (by linarith) (by norm_num at hω' ⊢; linarith)
    have h6 := hL.absorb (a := 2 - 0.58 * ω) (b := 2) (C := 1000) hQ' (by linarith)
    have h7 : (n : ℝ) ^ 2 = n ^ᵣ 2 := by rw [hL.npow 2]; norm_num
    have h8 := r.many
    change 0.3 * (n : ℝ) ^ 2 ≤ #{e ∈ H | latin L e ⊆ h \ X}
    rw [h7] at h8 ⊢
    linarith
  · refine le_trans ?_ ((hHl v hv).trans (hL.mono (by linarith)))
    exact_mod_cast card_le_card fun e he => by
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, h1, h2, fun h4 => h3 (disjoint_of_subset_right sdiff_subset h4)⟩

end

end Duplex.Reserve
