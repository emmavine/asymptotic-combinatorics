module

public import OneFactorizations.RegularGraphs.Logs

@[expose] public section

/-!
# The integral representation of the number of regular graphs of the middle degree
-/

namespace OneFactorizations.MiddleDegree

open Finset MeasureTheory Real Complex
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- Pairs `j < k`. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := univ.filter fun p => p.1 < p.2

def Pc (θ : Fin N → ℝ) : ℝ := ∏ p ∈ pairs N, Real.cos ((θ p.1 + θ p.2) / 2)

def Sm (θ : Fin N → ℝ) : ℝ := ∑ j, θ j

def Fc (θ : Fin N → ℝ) : ℂ := (Pc θ : ℂ) * cexp (-(I / 2) * Sm θ)

def box (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Ioc (-π) π

lemma card_pairs (N : ℕ) : (pairs N).card = N.choose 2 := by
  have h : (pairs N).card = ∑ k : Fin N, (k : ℕ) := by
    have e : pairs N = (univ : Finset (Fin N)).biUnion fun k => (Iio k).image fun j => (j, k) := by
      ext ⟨a, b⟩
      simp [pairs]
    rw [e, card_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [card_image_of_injective, Fin.card_Iio]
      intro a b h
      exact (Prod.mk.inj h).1
    · intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro x hx hy
      simp only [mem_image] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hy
      exact hab (Prod.mk.inj h).2.symm
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

/-- Degree of `j` in a set of pairs. -/
def deg (E : Finset (Fin N × Fin N)) (j : Fin N) : ℕ :=
  (E.filter fun p => p.1 = j).card + (E.filter fun p => p.2 = j).card

lemma sum_ends (E : Finset (Fin N × Fin N)) (θ : Fin N → ℝ) :
    ∑ p ∈ E, (θ p.1 + θ p.2) = ∑ j, (deg E j : ℝ) * θ j := by
  have h : ∀ f : Fin N × Fin N → Fin N,
      ∑ p ∈ E, θ (f p) = ∑ j, ((E.filter fun p => f p = j).card : ℝ) * θ j := by
    intro f
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => θ j) (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const,
      nsmul_eq_mul]
  rw [sum_add_distrib, h Prod.fst, h Prod.snd, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold deg; push_cast; ring

lemma integral_char (k : ℤ) :
    ∫ x in Set.Ioc (-π) π, cexp ((k : ℂ) * I * x) = if k = 0 then (2 * π : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have e : cexp ((k : ℂ) * I * (π : ℝ)) = cexp ((k : ℂ) * I * (-π : ℝ)) := by
      have : (k : ℂ) * I * (π : ℝ) = (k : ℂ) * I * (-π : ℝ) + (k : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e, sub_self, zero_div]

/-- The graphs, as sets of pairs. -/
lemma card_regs_eq (N n : ℕ) :
    (regs N n).card = ((pairs N).powerset.filter fun E => ∀ j, deg E j = n).card := by
  let f : SimpleGraph (Fin N) → Finset (Fin N × Fin N) :=
    fun G => (pairs N).filter fun p => G.Adj p.1 p.2
  have hdeg : ∀ (G : SimpleGraph (Fin N)) (j : Fin N),
      deg (f G) j = (univ.filter (G.Adj j)).card := by
    intro G j
    have h1 : ((f G).filter fun p => p.1 = j) =
        ((univ.filter (G.Adj j)).filter fun k => j < k).image fun k => (j, k) := by
      ext ⟨a, b⟩
      simp only [f, pairs, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨b, ⟨h2, h1⟩, rfl, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨h2, h1⟩, rfl⟩
    have h2 : ((f G).filter fun p => p.2 = j) =
        ((univ.filter (G.Adj j)).filter fun k => ¬ j < k).image fun k => (k, j) := by
      ext ⟨a, b⟩
      simp only [f, pairs, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hlt, hadj'⟩, rfl⟩
        exact ⟨a, ⟨hadj'.symm, not_lt.2 hlt.le⟩, rfl, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨lt_of_le_of_ne (not_lt.1 h2) h1.ne', h1.symm⟩, rfl⟩
    unfold deg
    rw [h1, h2, card_image_of_injective, card_image_of_injective, card_filter_add_card_filter_not]
    · intro a b h; exact (Prod.mk.inj h).1
    · intro a b h; exact (Prod.mk.inj h).2
  have hadj : ∀ (G : SimpleGraph (Fin N)) (a b : Fin N), a < b → (G.Adj a b ↔ (a, b) ∈ f G) := by
    intro G a b h
    simp [f, pairs, h]
  refine card_bij (fun G _ => f G) ?_ ?_ ?_
  · intro G hG
    simp only [regs, mem_filter, mem_univ, true_and] at hG
    rw [mem_filter, mem_powerset]
    exact ⟨filter_subset _ _, fun j => by rw [hdeg]; exact hG j⟩
  · intro G _ H _ h
    ext a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [hadj G a b hab, hadj H a b hab, h]
    · simp
    · rw [G.adj_comm, H.adj_comm, hadj G b a hab, hadj H b a hab, h]
  · intro E hE
    rw [mem_filter, mem_powerset] at hE
    let G : SimpleGraph (Fin N) := SimpleGraph.fromRel fun a b => (a, b) ∈ E
    have hfG : f G = E := by
      ext ⟨a, b⟩
      simp only [f, mem_filter, G, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hp, _, h | h⟩
        · exact h
        · have h1 := hE.1 h
          simp only [pairs, mem_filter, mem_univ, true_and] at hp h1
          exact absurd h1 (lt_asymm hp)
      · intro h
        have h1 := hE.1 h
        refine ⟨h1, ?_, Or.inl h⟩
        simp only [pairs, mem_filter, mem_univ, true_and] at h1
        exact h1.ne
    refine ⟨G, ?_, hfG⟩
    simp only [regs, mem_filter, mem_univ, true_and]
    intro v
    rw [← hdeg, hfG]
    exact hE.2 v

lemma volume_box_restrict :
    (volume : Measure (Fin N → ℝ)).restrict (box N) =
      Measure.pi fun _ => volume.restrict (Set.Ioc (-π) π) := by
  unfold box
  rw [volume_pi, Measure.restrict_pi_pi]

lemma integrable_box {E : Type*} [NormedAddCommGroup E] {f : (Fin N → ℝ) → E}
    (hf : Continuous f) : IntegrableOn f (box N) := by
  refine (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := -π) (b := π))).mono_set ?_
  exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

lemma continuous_Pc : Continuous (Pc (N := N)) := by
  unfold Pc; fun_prop

lemma continuous_Sm : Continuous (Sm (N := N)) := by
  unfold Sm; fun_prop

lemma continuous_Fc : Continuous (Fc (N := N)) := by
  have := continuous_Pc (N := N)
  have := continuous_Sm (N := N)
  unfold Fc; fun_prop

lemma prod_one_add_exp (n : ℕ) (θ : Fin (2 * n) → ℝ) :
    (∑ E ∈ (pairs (2 * n)).powerset, ∏ j, cexp ((((deg E j : ℤ) - n : ℤ) : ℂ) * I * θ j)) =
      (2 : ℂ) ^ ((2 * n).choose 2) * Fc θ := by
  have h1 : ∀ E : Finset (Fin (2 * n) × Fin (2 * n)),
      ∏ j, cexp ((((deg E j : ℤ) - n : ℤ) : ℂ) * I * θ j) =
        (∏ p ∈ E, cexp (I * ((θ p.1 + θ p.2 : ℝ) : ℂ))) * cexp (-(n : ℂ) * I * Sm θ) := by
    intro E
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have h := congrArg (fun t : ℝ => (t : ℂ)) (sum_ends E θ)
    push_cast at h
    have e1 : ∑ p ∈ E, I * ((θ p.1 + θ p.2 : ℝ) : ℂ) = I * ∑ j, (deg E j : ℂ) * θ j := by
      rw [← h, mul_sum]; push_cast; rfl
    rw [e1]
    unfold Sm
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [← sum_mul, ← prod_one_add]
  have h2 : ∀ u : ℝ, 1 + cexp (I * u) = 2 * (Real.cos (u / 2) : ℂ) * cexp (I * (u / 2 : ℝ)) := by
    intro u
    rw [Complex.ofReal_cos, Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show (u : ℂ) / 2 * I + I * (u / 2) = I * u by ring,
      show -((u : ℂ) / 2) * I + I * (u / 2) = 0 by ring, Complex.exp_zero, add_comm]
  simp only [h2]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_pairs, ← Complex.exp_sum]
  unfold Fc Pc
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  have h := congrArg (fun t : ℝ => (t : ℂ)) (sum_ends (pairs (2 * n)) θ)
  push_cast at h
  have hd : ∀ j : Fin (2 * n), deg (pairs (2 * n)) j + 1 = 2 * n := by
    intro j
    have h1 : ((pairs (2 * n)).filter fun p => p.1 = j) = (Ioi j).image fun k => (j, k) := by
      ext ⟨a, b⟩
      simp only [pairs, mem_filter, mem_univ, true_and, mem_image, mem_Ioi, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl, rfl⟩
      · rintro ⟨k, h, rfl, rfl⟩; exact ⟨h, rfl⟩
    have h2 : ((pairs (2 * n)).filter fun p => p.2 = j) = (Iio j).image fun k => (k, j) := by
      ext ⟨a, b⟩
      simp only [pairs, mem_filter, mem_univ, true_and, mem_image, mem_Iio, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩
      · rintro ⟨k, h, rfl, rfl⟩; exact ⟨h, rfl⟩
    unfold deg
    rw [h1, h2, card_image_of_injective, card_image_of_injective, Fin.card_Ioi, Fin.card_Iio]
    · have := j.isLt; omega
    · intro a b h; exact (Prod.mk.inj h).1
    · intro a b h; exact (Prod.mk.inj h).2
  have e2 : ∑ p ∈ pairs (2 * n), I * (((θ p.1 : ℂ) + θ p.2) / 2) =
      I / 2 * ∑ p ∈ pairs (2 * n), ((θ p.1 : ℂ) + θ p.2) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have e3 : ∑ j, (deg (pairs (2 * n)) j : ℂ) * θ j = (2 * n - 1) * (Sm θ : ℂ) := by
    unfold Sm
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := congrArg (fun t : ℕ => (t : ℂ)) (hd j)
    push_cast at this
    rw [← this]; ring
  rw [e2, h, e3]
  ring

/-- **The integral representation.** -/
theorem card_regs_integral (n : ℕ) :
    ((regs (2 * n) n).card : ℂ) * (2 * π : ℂ) ^ (2 * n) =
      (2 : ℂ) ^ ((2 * n).choose 2) * ∫ θ in box (2 * n), Fc θ := by
  rw [← integral_const_mul]
  simp only [← prod_one_add_exp]
  rw [integral_finsetSum]
  · have h : ∀ E : Finset (Fin (2 * n) × Fin (2 * n)),
        ∫ θ in box (2 * n), ∏ j, cexp ((((deg E j : ℤ) - n : ℤ) : ℂ) * I * θ j) =
          if ∀ j, deg E j = n then (2 * π : ℂ) ^ (2 * n) else 0 := by
      intro E
      rw [volume_box_restrict, integral_fintype_prod_eq_prod
        (f := fun j (x : ℝ) => cexp ((((deg E j : ℤ) - n : ℤ) : ℂ) * I * x))]
      simp only [integral_char]
      split_ifs with h
      · rw [prod_congr rfl (g := fun _ => (2 * π : ℂ)) (fun j _ => by rw [ite_eq_left_iff.2 fun c => absurd (by rw [h j]; simp) c]),
          prod_const, card_univ, Fintype.card_fin]
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact prod_eq_zero (mem_univ j) (if_neg (by omega))
    simp only [h]
    rw [← sum_filter, sum_const, ← card_regs_eq, nsmul_eq_mul]
  · intro E _
    exact integrable_box (by fun_prop)

end

end OneFactorizations.MiddleDegree
