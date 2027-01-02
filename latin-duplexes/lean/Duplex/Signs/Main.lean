module

public import Duplex.Signs.Copies

@[expose] public section

/-!
# A diagonal without repeated cells

A law on copies of letters which satisfies `Inputs` has a diagonal of positive weight whose cells are distinct. `Comparison` is an
hypothesis here. It is proved in `Compare/Main`, and `Compare/Final` combines the two.
-/

namespace Duplex.Signs
open Finset Function Duplex Filter
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {β : Type}

/-- What is asked of the weight on the copies. The phases are counted up to the energy `4 θ / 3`. -/
structure Inputs (g t c J θ δ : ℝ) (C : Copies m β) : Prop where
  regular : Regular g J C.weight
  phases : FewPhases c (4 / 3 * θ) C.weight
  coherent : Coherent t δ C.weight

/-- A diagonal of positive weight with distinct cells. -/
def Copies.HasSimple (C : Copies m β) : Prop :=
  ∃ σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), (∀ a, 0 < C.weight (Copies.entry σ a)) ∧
    Injective fun a => C.cell (Copies.entry σ a)

theorem exists_log : ∃ m₁ : ℕ, ∀ m ≥ m₁, 0 < m ∧ 30 * Real.log m < 3 / 8 * m := by
  have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 100 by norm_num))
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  obtain ⟨m₁, hm⟩ := eventually_atTop.mp h2
  refine ⟨max m₁ 1, fun m h => ?_⟩
  have h0 : 0 < m := le_of_max_le_right h
  have h3 := hm m (le_of_max_le_left h)
  have h4 : (0 : ℝ) < m := Nat.cast_pos.mpr h0
  simp only [id, Real.norm_eq_abs, abs_of_pos h4] at h3
  exact ⟨h0, by linarith [le_abs_self (Real.log m)]⟩

/-- The numerical margin, with signs of size `1/4` and the error `1/100`. -/
theorem margin {E E' : ℝ} (h0 : E ≤ 1 + 0.51 ^ 2) (h1 : E' ≤ (1 + (1 / 4) ^ 2) * E) :
    1 - (1 / 4 : ℝ) ^ 2 < Real.exp ((E - E') / 2) - 1 / 100 := by
  have := Real.add_one_le_exp ((E - E') / 2)
  norm_num at *
  linarith

/-- **Simple diagonals from the comparison.** -/
theorem simple_diagonal (hC : Comparison) {g : ℝ} (hg : 0 < g) :
    ∃ N₀ : ℕ, ∃ t c : ℝ, 0 < N₀ ∧ 0 < t ∧ t ≤ g / 100 ∧ 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ J θ : ℝ, 1 ≤ J → J ^ N₀ ≤ m → 1 ≤ θ ^ N₀ * m → 0 < θ →
        ∀ (β : Type) [Fintype β] (C : Copies m β), Inputs g t c J θ δ C → C.HasSimple := by
  obtain ⟨N₀, t, c, hN, ht, htg, hc, hC⟩ := hC g hg
  obtain ⟨δ, hδ, m₀, hC⟩ := hC (1 / 100) (by norm_num)
  obtain ⟨m₁, hm₁⟩ := exists_log
  refine ⟨N₀, t, c, hN, ht, htg, hc, δ, hδ, max m₀ m₁, ?_⟩
  intro m hm J θ hJ hJm hθm hθ β _ C hI
  obtain ⟨hm0, hlog⟩ := hm₁ m (le_of_max_le_right hm)
  have hw := hI.regular.nonneg
  by_contra hno
  have hno' : ∀ σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), (∀ a, C.weight (Copies.entry σ a) ≠ 0) →
      ¬Injective fun a => C.cell (Copies.entry σ a) := fun σ h1 h2 =>
    hno ⟨σ, fun a => (hw _).lt_of_ne' (h1 a), h2⟩
  have key : ∀ s : (Fin 3 → β) → Bool, 0 < diagonals C.weight ∧
      (1 - (1 / 4 : ℝ) ^ 2) * diagonals C.weight < diagonals (C.color (1 / 4) s) := by
    intro s
    have h := C.colored (η := 1 / 4) (by norm_num) le_rfl hw s
    have h1 := hC m (le_of_max_le_left hm) J θ hJ hJm hθm hθ C.weight (C.color (1 / 4) s) (by
      intro ξ hξ
      rcases hξ with rfl | hξ
      · refine ⟨hI.regular, ?_, hI.coherent⟩
        have := h.plain.fewPhases hI.phases
        rwa [paint_zero] at this
      · rw [Set.mem_singleton_iff.mp hξ]
        exact ⟨h.regular hm0 hI.regular, h.fewPhases hI.phases, h.coherent hm0 hI.regular.norm hlog hI.coherent⟩)
      (fun i j hij => (h.pair_eq hij).symm) (h.peak hm0 hI.regular.norm hlog t)
    refine ⟨h1.1, ?_⟩
    have h2 := (abs_le.mp h1.2).1
    have h3 := mul_lt_mul_of_pos_right (margin (energy_regular hm0 hI.regular) h.energy_le) h1.1
    change (1 - (1 / 4 : ℝ) ^ 2) * diagonals C.weight <
      (Real.exp ((energy C.weight - energy (C.color (1 / 4) s)) / 2) - 1 / 100) * diagonals C.weight at h3
    linarith
  have h1 := C.mean_le (η := 1 / 4) (by norm_num) le_rfl hw hno'
  have h2 := sum_lt_sum_of_nonempty (univ_nonempty (α := (Fin 3 → β) → Bool)) fun s _ => (key s).2
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  linarith

/-- The cells of a simple diagonal: every letter occurs as many times as it has copies. -/
theorem Copies.HasSimple.cells [Fintype β] {C : Copies m β} (h : C.HasSimple) :
    ∃ S : Finset (Fin 3 → β), (∀ x ∈ S, ∃ e, C.cell e = x ∧ 0 < C.weight e) ∧
      ∀ i b, #{x ∈ S | x i = b} = #{a | C.letter i a = b} := by
  obtain ⟨σ, hp, hi⟩ := h
  refine ⟨univ.image fun a => C.cell (entry σ a), fun x hx => ?_, fun i b => ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    exact ⟨_, rfl, hp a⟩
  · rw [filter_image, card_image_of_injective _ hi]
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin m), ∀ a, entry σ a i = π a := by
      fin_cases i
      · exact ⟨1, fun a => rfl⟩
      · exact ⟨σ.1, fun a => rfl⟩
      · exact ⟨σ.2, fun a => rfl⟩
    refine card_bij (fun a _ => π a) (fun a ha => ?_) (fun a _ b _ h => π.injective h) fun a ha => ?_
    · have := (mem_filter.mp ha).2
      simp only [cell, hπ] at this
      exact mem_filter.mpr ⟨mem_univ _, this⟩
    · refine ⟨π.symm a, mem_filter.mpr ⟨mem_univ _, ?_⟩, π.apply_symm_apply a⟩
      simp only [cell, hπ, π.apply_symm_apply]
      exact (mem_filter.mp ha).2

/-- The weight of the application: a cell weight shared equally between the triples of copies. -/
def ofCells (letter : Fin 3 → Fin m → β) (few : ∀ i b, #{x | letter i x = b} ≤ 2) (q : (Fin 3 → β) → ℝ) :
    Copies m β where
  letter := letter
  few := few
  weight e := q (fun i => letter i (e i)) / (m * ∏ i, (#{x | letter i x = letter i (e i)} : ℝ))
  flat e f h := by simp only [h]

end

end Duplex.Signs
