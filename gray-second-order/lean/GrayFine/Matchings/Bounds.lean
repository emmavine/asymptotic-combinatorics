module

public import GrayFine.Matchings.Upper
public import GrayFine.Skeleton
public import Gray.Schrijver
public import Gray.FiniteGray

/-!
# Consequences of Proposition 3.1

Schrijver's lower bound for the cube, and the upper half of the theorem.
-/

@[expose] public section

open Finset Real SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open Gray3.DegreeModel

noncomputable section

namespace GrayFine

/-! ## The lower bound `β_d ≤ F_d` -/

section Lower

variable {d : ℕ}

/-- The vertices of one colour. -/
abbrev Even (d : ℕ) := {v : V d // cubeColour v = true}

lemma colour_flip (i : Fin d) (v : V d) : cubeColour (bitFlip i v) = !cubeColour v :=
  cube_colour d (RuskeySavage.adj_flip i v)

/-- `u` and the partner of `v` are adjacent. -/
def rel (i₀ : Fin d) (u v : Even d) : Prop := (Gray3.Q d).Adj u.1 (bitFlip i₀ v.1)

instance (i₀ : Fin d) : DecidableRel (rel i₀) := fun u v => inferInstanceAs (Decidable ((Gray3.Q d).Adj _ _))

lemma rel_regular (i₀ : Fin d) : Gray3.Bipartite.Regular (rel i₀) d := by
  have hi : ∀ (u : Even d) (i : Fin d), cubeColour (bitFlip i₀ (bitFlip i u.1)) = true := fun u i => by
    rw [colour_flip, colour_flip, u.2]; rfl
  have hi' : ∀ (u : Even d) (i : Fin d), cubeColour (bitFlip i (bitFlip i₀ u.1)) = true := fun u i => by
    rw [colour_flip, colour_flip, u.2]; rfl
  constructor
  · intro u
    refine Eq.trans (Eq.symm ?_) (card_fin d)
    refine card_bij (fun i _ => ⟨bitFlip i₀ (bitFlip i u.1), hi u i⟩) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun v hv => ?_)
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (Gray3.Q d).Adj u.1 (bitFlip i₀ (bitFlip i₀ (bitFlip i u.1)))
      rw [RuskeySavage.flip_flip]
      exact RuskeySavage.adj_flip i u.1
    · have h1 := congrArg (fun w : Even d => bitFlip i₀ w.1) h
      simp only [RuskeySavage.flip_flip] at h1
      exact RuskeySavage.flip_inj_left h1
    · obtain ⟨i, hi⟩ := RuskeySavage.adj_iff_flip.mp (mem_filter.mp hv).2
      refine ⟨i, mem_univ _, Subtype.ext ?_⟩
      change bitFlip i₀ (bitFlip i u.1) = v.1
      rw [← hi, RuskeySavage.flip_flip]
  · intro v
    refine Eq.trans (Eq.symm ?_) (card_fin d)
    refine card_bij (fun i _ => ⟨bitFlip i (bitFlip i₀ v.1), hi' v i⟩) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun u hu => ?_)
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (RuskeySavage.adj_flip i (bitFlip i₀ v.1)).symm
    · exact RuskeySavage.flip_inj_left (congrArg Subtype.val h)
    · obtain ⟨i, hi⟩ := RuskeySavage.adj_iff_flip.mp (mem_filter.mp hu).2.symm
      exact ⟨i, mem_univ _, Subtype.ext hi.symm⟩

lemma card_even (i₀ : Fin d) : 2 * Fintype.card (Even d) = 2 ^ d := by
  have h1 : (univ.filter fun v : V d => cubeColour v = true).card = (univ.filter fun v : V d => ¬ cubeColour v = true).card := by
    refine card_bij (fun v _ => bitFlip i₀ v) (fun v hv => ?_) (fun v _ w _ h => ?_) (fun w hw => ?_)
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [colour_flip, (mem_filter.mp hv).2]
      decide
    · have := congrArg (bitFlip i₀) h
      simpa using this
    · refine ⟨bitFlip i₀ w, mem_filter.mpr ⟨mem_univ _, ?_⟩, RuskeySavage.flip_flip _ _⟩
      rw [colour_flip]
      simpa using (mem_filter.mp hw).2
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V d))) (p := fun v => cubeColour v = true)
  rw [Fintype.card_subtype]
  rw [← h1, card_univ, show Fintype.card (V d) = 2 ^ d by simp [V]] at h2
  omega

/-- The matching of a permutation. -/
def matchOf (i₀ : Fin d) (σ : Even d ≃ Even d) : Finset (Sym2 (V d)) :=
  univ.image fun u : Even d => s(u.1, bitFlip i₀ (σ u).1)

lemma matchOf_even {i₀ : Fin d} {σ : Even d ≃ Even d} {u : Even d} {e : Sym2 (V d)} (he : e ∈ matchOf i₀ σ) (hu : u.1 ∈ e) :
    e = s(u.1, bitFlip i₀ (σ u).1) := by
  obtain ⟨w, -, rfl⟩ := mem_image.mp he
  rcases Sym2.mem_iff.mp hu with h | h
  · rw [Subtype.ext h]
  · have := congrArg cubeColour h
    rw [colour_flip, u.2, (σ w).2] at this
    exact absurd this (by decide)

lemma matchOf_perfect {i₀ : Fin d} {σ : Even d ≃ Even d} (hσ : ∀ u, rel i₀ u (σ u)) :
    matchOf i₀ σ ∈ perfect (Gray3.Q d) := by
  have hdeg : ∀ v, RuskeySavage.deg (matchOf i₀ σ) v = 1 := by
    intro v
    unfold RuskeySavage.deg
    rw [card_eq_one]
    by_cases hv : cubeColour v = true
    · refine ⟨s(v, bitFlip i₀ (σ ⟨v, hv⟩).1), ?_⟩
      ext e
      rw [mem_filter, mem_singleton]
      constructor
      · exact fun h => matchOf_even (u := ⟨v, hv⟩) h.1 h.2
      · rintro rfl
        exact ⟨mem_image.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩, Sym2.mem_mk_left _ _⟩
    · have hw : cubeColour (bitFlip i₀ v) = true := by rw [colour_flip]; simpa using hv
      set u := σ.symm ⟨bitFlip i₀ v, hw⟩ with hu
      have hσu : bitFlip i₀ (σ u).1 = v := by rw [hu, Equiv.apply_symm_apply, RuskeySavage.flip_flip]
      refine ⟨s(u.1, bitFlip i₀ (σ u).1), ?_⟩
      ext e
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, -, rfl⟩ := mem_image.mp h1
        rcases Sym2.mem_iff.mp h2 with h | h
        · exact absurd (h ▸ w.2) hv
        · have : σ w = σ u := by
            apply Subtype.ext
            rw [hu, Equiv.apply_symm_apply]
            change (σ w).1 = bitFlip i₀ v
            rw [h, RuskeySavage.flip_flip]
          rw [σ.injective this]
      · rintro rfl
        refine ⟨mem_image.mpr ⟨u, mem_univ _, rfl⟩, ?_⟩
        rw [hσu]
        exact Sym2.mem_mk_right _ _
  refine mem_perfect.mpr ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩
  obtain ⟨u, -, rfl⟩ := mem_image.mp he
  exact hσ u

lemma matchOf_inj (i₀ : Fin d) : Function.Injective (matchOf i₀) := by
  intro σ τ h
  ext1 u
  have h1 : s(u.1, bitFlip i₀ (σ u).1) ∈ matchOf i₀ τ := h ▸ mem_image.mpr ⟨u, mem_univ _, rfl⟩
  have h2 := matchOf_even h1 (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.mp h2 with ⟨_, h3⟩ | ⟨h3, h4⟩
  · have := congrArg (bitFlip i₀) h3
    simp only [RuskeySavage.flip_flip] at this
    exact Subtype.ext this
  · have := congrArg cubeColour h3
    rw [colour_flip, u.2, (τ u).2] at this
    exact absurd this (by decide)

/-- **Schrijver's bound for the cube**, the lower half of (3.1). -/
theorem perfectMatchingLower : PerfectMatchingLower := by
  intro d hd
  have hd1 : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd1⟩
  have h := Gray3.Bipartite.schrijver (rel i₀) hd1 (rel_regular i₀)
  have hcard : (Gray3.Bregman.good (rel i₀)).card ≤ PM (Gray3.Q d) := by
    refine card_le_card_of_injOn (matchOf i₀) (fun σ hσ => ?_) (matchOf_inj i₀).injOn
    exact matchOf_perfect (mem_filter.mp hσ).2
  have hpos := Gray3.Bipartite.count_pos (rel i₀) hd1 (rel_regular i₀)
  have h2 : log (Gray3.Bregman.good (rel i₀)).card ≤ log (PM (Gray3.Q d)) :=
    log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  have hE : (Fintype.card (Even d) : ℝ) = 2 ^ d / 2 := by
    have : (2 * Fintype.card (Even d) : ℝ) = 2 ^ d := by exact_mod_cast card_even i₀
    linarith
  have hb : Gray3.Bipartite.b d = 2 * beta d := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    rw [Gray3.Bipartite.b, beta, one_sub_div hd0.ne', log_div (by linarith) hd0.ne']
    ring
  rw [hE, hb] at h
  change beta d ≤ (2 ^ d : ℝ)⁻¹ * log (PM (Gray3.Q d))
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end Lower

/-! ## The upper half of the theorem -/

lemma log_one_sub_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) : log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have h := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h₀] : |x| < 1)
  have := sum_le_hasSum (range 2) (fun i _ => by positivity) h
  norm_num [sum_range_succ] at this
  linarith

/-- `β_n + β_{n-1} ≤ log n - 1 + 2/n^2`; the terms of order `1/n` cancel. -/
lemma beta_sum {n : ℕ} (hn : 3 ≤ n) : beta n + beta (n - 1) ≤ log n - 1 + 2 / (n : ℝ) ^ 2 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : log ((n : ℝ) - 1) = log n + log (1 - 1 / n) := by
    rw [← log_mul hn0.ne' (by rw [one_sub_div hn0.ne']; exact (div_pos (by linarith) hn0).ne')]
    congr 1
    field_simp
  have e2 : log ((n : ℝ) - 2) = log n + log (1 - 2 / n) := by
    rw [← log_mul hn0.ne' (by rw [one_sub_div hn0.ne']; exact (div_pos (by linarith) hn0).ne')]
    congr 1
    field_simp
  have h : beta n + beta (n - 1) = log n - 1 + (log (1 - 1 / n) + (n - 2) / 2 * log (1 - 2 / n) + 1) := by
    unfold beta
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show (n : ℝ) - 1 - 1 = n - 2 by ring,
      show (n : ℝ) - 1 - 2 = n - 3 by ring, e1, e2]
    ring
  rw [h]
  have h1 := log_one_sub_le (x := 1 / n) (by positivity) (by rw [div_lt_one hn0]; linarith)
  have h2 := log_one_sub_le (x := 2 / n) (by positivity) (by rw [div_lt_one hn0]; linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ ((n : ℝ) - 2) / 2)
  have h5 : ((n : ℝ) - 2) / 2 * (-(2 / n) - (2 / n) ^ 2 / 2) = -1 + 1 / n + 2 / (n : ℝ) ^ 2 := by
    field_simp
    ring
  have h6 : 0 ≤ (1 / (n : ℝ)) ^ 2 / 2 := by positivity
  linarith

theorem upperStep : UpperStep := by
  rintro ⟨C, d₀, h⟩
  refine ⟨5 * |C| + 2, max (d₀ + 1) 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnd : d₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog1 : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]
    linarith [exp_one_lt_d9]
  -- the finite bound
  have hH : (0 : ℝ) < Gray3.H n := by exact_mod_cast Gray3.H_pos n (by omega)
  have hP : (0 : ℝ) < PM (Gray3.Q n) := by exact_mod_cast pm_pos (by omega : 0 < n)
  have hP' : (0 : ℝ) < PM (Gray3.Q (n - 1)) := by exact_mod_cast pm_pos (by omega : 0 < n - 1)
  have h1 : (Gray3.H n : ℝ) ≤ PM (Gray3.Q n) * PM (Gray3.Q (n - 1)) ^ 2 := by
    have : (2 * Gray3.H n : ℝ) ≤ PM (Gray3.Q n) * PM (Gray3.Q (n - 1)) ^ 2 := by
      exact_mod_cast finite_gray n (by omega)
    linarith
  have h2 := log_le_log hH h1
  rw [log_mul hP.ne' (by positivity), log_pow] at h2
  have e1 : log (PM (Gray3.Q n)) = 2 ^ n * freeEnergy n := by
    change _ = 2 ^ n * ((2 ^ n : ℝ)⁻¹ * log (PM (Gray3.Q n)))
    field_simp
  have e2 : 2 * log (PM (Gray3.Q (n - 1))) = 2 ^ n * freeEnergy (n - 1) := by
    change _ = 2 ^ n * ((2 ^ (n - 1) : ℝ)⁻¹ * log (PM (Gray3.Q (n - 1))))
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  have h4 : log (Gray3.H n) / 2 ^ n ≤ freeEnergy n + freeEnergy (n - 1) := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at h2
    linarith
  -- the two estimates
  have h5 := h n (by omega)
  have h6 := h (n - 1) (by omega)
  rw [hcast] at h6
  have h7 : C * log n / (n : ℝ) ^ 2 ≤ |C| * (log n / (n : ℝ) ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h8 : C * log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2 ≤ |C| * (4 * (log n / (n : ℝ) ^ 2)) := by
    rw [mul_div_assoc]
    have hl0 : 0 ≤ log ((n : ℝ) - 1) := log_nonneg (by linarith)
    refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
    rw [← mul_div_assoc, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : log ((n : ℝ) - 1) ≤ log n := log_le_log (by linarith) (by linarith)
    have : (n : ℝ) ^ 2 ≤ 4 * (n - 1) ^ 2 := by nlinarith
    calc log ((n : ℝ) - 1) * (n : ℝ) ^ 2 ≤ log n * (4 * (n - 1) ^ 2) := by gcongr
      _ = _ := by ring
  have h9 : 2 / (n : ℝ) ^ 2 ≤ 2 * (log n / (n : ℝ) ^ 2) := by
    rw [← mul_div_assoc]
    gcongr
    linarith
  have h10 := beta_sum hn3
  have h11 : (5 * |C| + 2) * log n / (n : ℝ) ^ 2 =
      |C| * (log n / (n : ℝ) ^ 2) + |C| * (4 * (log n / (n : ℝ) ^ 2)) + 2 * (log n / (n : ℝ) ^ 2) := by ring
  rw [h11]
  linarith

/-- **The upper half of the theorem**, without hypotheses. -/
theorem upperBound : UpperBound := upperStep perfectMatchingUpper

end GrayFine
