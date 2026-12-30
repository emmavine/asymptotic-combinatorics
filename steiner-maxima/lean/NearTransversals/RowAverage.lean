module

public import NearTransversals.RowLaw

@[expose] public section

/-! Integrating conditional costs, including internal and external coincidences. -/

namespace NearTransversals.Reveal

open Finset
open scoped Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]
    {n N k : ℕ} {β R : ℝ} {D : L → ℝ} {μ : Finset L → ℝ}

theorem Law.atom (h : Law n R k μ) {S : Finset L} (hs : S.card = 3) :
    μ S ≤ 36 / (n:ℝ)^2 := by
  obtain ⟨x,y,z,hx,_,_,rfl⟩ := card_eq_three.mp hs
  have hh := h.two x y hx
  refine le_trans ?_ ((single_le_sum (s := univ)
    (f := fun S => μ S * flag (x ∈ S ∧ y ∈ S))
    (fun _ _ => mul_nonneg (h.nonneg _) (flag_nonneg _)) (mem_univ {x,y,z})).trans hh)
  rw [flag_pos (by simp : x ∈ ({x,y,z} : Finset L) ∧ y ∈ ({x,y,z} : Finset L)), mul_one]

theorem Law.copies (h : Law n R k μ) (b : Budget n N β R D)
    {H : Finset (Finset L)} (hh : H.card ≤ N) :
    (∑ S, μ S * flag (S.card=3 ∧ S ∈ H)) * (R*(β⁻¹)^4) ≤ 36 := by
  have hn : (0:ℝ) < n := by exact_mod_cast b.scale.order
  have hp := b.pos
  have hr := b.rpos
  let V := H.filter (fun S => S.card = 3)
  have he : ∑ S, μ S * flag (S.card=3 ∧ S ∈ H) = ∑ S ∈ V, μ S := by
    rw [sum_flags V]
    exact sum_congr rfl fun S _ => by simp only [V, mem_filter, and_comm, mul_comm]
  have hc : (V.card:ℝ) ≤ N := by exact_mod_cast (card_filter_le _ _).trans hh
  have hu := sum_le_sum (s := V) fun S hS => h.atom (mem_filter.mp hS).2
  rw [sum_const, nsmul_eq_mul] at hu
  rw [he]
  calc
    _ ≤ ((N:ℝ)*(36/(n:ℝ)^2:ℝ)) * (N*(β⁻¹)^4) := by
      exact mul_le_mul (hu.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
        (mul_le_mul_of_nonneg_right b.rle (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← b.scale.square]; field_simp

theorem Law.repeat_letters (h : Law n R k μ) (E : Finset L) :
    ∑ S, (μ S * flag (Repeated k S)) * (∑ x ∈ S, flag (x ∈ E)) ≤
      E.card * (6/(n:ℝ)^2) := by
  rw [single_sum]
  have he : ∑ x, flag (x ∈ E) = (E.card:ℝ) := by
    simpa using (sum_flags E (fun _ => 1)).symm
  rw [← he, sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_comm (flag _)]
  exact mul_le_mul_of_nonneg_right (h.repeatedAt x) (flag_nonneg _)

theorem Law.repeats (h : Law n R k μ) (b : Budget n N β R D)
    {E : Finset L} (he : E.card ≤ 3*N) :
    ∑ S, μ S * (flag (Repeated k S) * repeatCost β R E S) ≤ 24 := by
  have hn : (0:ℝ) < n := by exact_mod_cast b.scale.order
  have hp := b.pos
  have hr := b.rpos
  have hc : (E.card:ℝ) ≤ 3*N := by exact_mod_cast he
  let t (S : Finset L) := μ S * flag (Repeated k S)
  have hu (S : Finset L) : μ S * (flag (Repeated k S) * repeatCost β R E S) =
      R * (β⁻¹)^2 * (t S + (β⁻¹)^2 * (t S * ∑ x ∈ S, flag (x ∈ E))) := by
    unfold t repeatCost
    ring
  simp only [hu, ← mul_sum, sum_add_distrib]
  calc
    _ ≤ R * (β⁻¹)^2 * (6/n + (β⁻¹)^2 * (E.card * (6/(n:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add h.repeated (mul_le_mul_of_nonneg_left
        (h.repeat_letters E) (sq_nonneg _))) (by positivity)
    _ ≤ (N:ℝ) * (β⁻¹)^2 * (6/n + (β⁻¹)^2 * (3*N * (6/(n:ℝ)^2))) := by
      have := b.rle
      gcongr
    _ = _ := by rw [← b.scale.square]; field_simp; ring

theorem Law.row_bound (h : Law n R k μ) (b : Budget n N β R D)
    {H : Finset (Finset L)} (hh : H.card ≤ N) (he : (visited H).card ≤ 3*N) :
    ∑ S, μ S * rowCost β R D k H S ≤ 65536 := by
  have hr := b.rpos
  have hp : (∑ S, μ S * flag (S.card=2)) * R ≤ 1 := (le_div_iff₀ hr).mp h.pairMass
  simp only [rowCost, mul_add, sum_add_distrib]
  rw [show ∑ S, μ S * (flag (S.card=2) * R) = (∑ S, μ S * flag (S.card=2)) * R by
    simp only [sum_mul, mul_assoc]]
  rw [show ∑ S, μ S * (flag (S.card=3 ∧ S ∈ H) * (R*(β⁻¹)^4)) =
    (∑ S, μ S * flag (S.card=3 ∧ S ∈ H)) * (R*(β⁻¹)^4) by
    simp only [sum_mul, mul_assoc]]
  linarith only [h.packet_bound b he, hp, h.copies b hh, h.repeats b he]

end

end NearTransversals.Reveal
