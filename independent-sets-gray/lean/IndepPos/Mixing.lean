module

public import IndepPos.Basic

/-!
# Poincaré inequality for the truncated weights on the sets avoiding `R`

`base` is the family of the independent sets avoiding `R`, with the weight `2 ^ |kept X| = 2 ^ min (w X) θ`. From a
Poincaré inequality for the uniform weight we deduce one for the truncated weight (`base_gap`). The part where `w` is
small is controlled by the function `2 ^ (- min w t)` (`level_step`): emptying the neighbourhood of an element of `R`
increases `w`, and this happens much more often than the opposite.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Setup

variable {s : Setup V}

/-- Weight of a base set: the size of its truncated block. -/
noncomputable def nu (s : Setup V) (X : Finset V) : ℝ := (2 : ℝ) ^ (s.kept X).card

/-- Energy of `f` for the single moves, with the truncated weight. -/
noncomputable def En (s : Setup V) (f : Finset V → ℝ) : ℝ :=
  ∑ X ∈ s.base, ∑ v ∈ X, s.nu X * (f X - f (X.erase v)) ^ 2

/-- Poincaré inequality for the truncated weight. -/
def BaseGap (s : Setup V) (K : ℝ) : Prop :=
  ∀ f : Finset V → ℝ, ∃ c : ℝ, ∑ X ∈ s.base, s.nu X * (f X - c) ^ 2 ≤ K * s.En f

lemma nu_pos (X : Finset V) : 0 < s.nu X := by unfold nu; positivity

lemma nu_anti {X Y : Finset V} (h : X ⊆ Y) : s.nu Y ≤ s.nu X := by
  unfold nu
  refine pow_le_pow_right₀ one_le_two ?_
  rw [card_kept, card_kept]; exact min_le_min_right _ (w_anti h)

lemma nu_eq {X : Finset V} (h : s.θ ≤ s.w X) : s.nu X = 2 ^ s.θ := by
  unfold nu; rw [card_kept, min_eq_right h]

lemma base_sub {X Y : Finset V} (hX : X ∈ s.base) (h : Y ⊆ X) : Y ∈ s.base := by
  rw [mem_base] at hX ⊢
  exact ⟨hX.1.mono h, disjoint_of_subset_left h hX.2⟩

lemma empty_mem_base : (∅ : Finset V) ∈ s.base := by
  rw [mem_base]; exact ⟨fun a ha => by simp at ha, disjoint_empty_left _⟩

lemma w_empty : s.w ∅ = s.R.card := by unfold w av; simp

/-! ## Changes of variables -/

lemma sum_erase_le (φ : Finset V → ℝ) (hφ : ∀ X, 0 ≤ φ X) (v : V) :
    ∑ X ∈ s.base.filter (fun X => v ∈ X), φ (X.erase v) ≤ ∑ X ∈ s.base, φ X := by
  rw [← sum_image (s := s.base.filter fun X => v ∈ X) (g := fun X => X.erase v) (f := φ)]
  · refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => hφ _
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
    exact base_sub (mem_filter.1 hX).1 (erase_subset _ _)
  · intro X hX Y hY h
    have hX' := (mem_filter.1 (mem_coe.1 hX)).2
    have hY' := (mem_filter.1 (mem_coe.1 hY)).2
    have h' : X.erase v = Y.erase v := h
    rw [← insert_erase hX', ← insert_erase hY', h']

lemma sum_erase_le_two (φ : Finset V → ℝ) (hφ : ∀ X, 0 ≤ φ X) (v : V) :
    ∑ X ∈ s.base, φ (X.erase v) ≤ 2 * ∑ X ∈ s.base, φ X := by
  rw [← sum_filter_add_sum_filter_not s.base (fun X => v ∈ X), two_mul]
  refine add_le_add (sum_erase_le φ hφ v) ?_
  refine le_trans (sum_le_sum fun X hX => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hφ _)
  rw [erase_eq_of_notMem (mem_filter.1 hX).2]

lemma sdiff_insert' (X T : Finset V) (v : V) : X \ insert v T = (X.erase v) \ T := by
  ext a; simp only [mem_sdiff, mem_insert, mem_erase]; tauto

lemma sum_sdiff_le (φ : Finset V → ℝ) (hφ : ∀ X, 0 ≤ φ X) (T : Finset V) :
    ∑ X ∈ s.base, φ (X \ T) ≤ 2 ^ T.card * ∑ X ∈ s.base, φ X := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    simp only [sdiff_insert']
    rw [card_insert_of_notMem hv, pow_succ', mul_assoc]
    exact (sum_erase_le_two (fun X => φ (X \ T)) (fun X => hφ _) v).trans (mul_le_mul_of_nonneg_left ih two_pos.le)

/-- Removing a set `T` in one step costs at most `4 ^ |T|` times the single removals. -/
lemma sdiff_energy (f : Finset V → ℝ) (T : Finset V) :
    ∑ X ∈ s.base, s.nu X * (f X - f (X \ T)) ^ 2 ≤
      4 ^ T.card * ∑ v ∈ T, ∑ X ∈ s.base, s.nu X * (f X - f (X.erase v)) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    simp only [sdiff_insert']
    rw [card_insert_of_notMem hv, sum_insert hv]
    set b : Finset V → ℝ := fun Z => s.nu Z * (f Z - f (Z \ T)) ^ 2 with hb
    have hb0 : ∀ Z, 0 ≤ b Z := fun Z => mul_nonneg (nu_pos Z).le (sq_nonneg _)
    have h1 : ∑ X ∈ s.base, s.nu X * (f X - f ((X.erase v) \ T)) ^ 2 ≤
        2 * ∑ X ∈ s.base, s.nu X * (f X - f (X.erase v)) ^ 2 + 2 * ∑ X ∈ s.base, b (X.erase v) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      have k1 : (f X - f ((X.erase v) \ T)) ^ 2 ≤
          2 * (f X - f (X.erase v)) ^ 2 + 2 * (f (X.erase v) - f ((X.erase v) \ T)) ^ 2 := by
        nlinarith [sq_nonneg ((f X - f (X.erase v)) - (f (X.erase v) - f ((X.erase v) \ T)))]
      have k2 := mul_le_mul_of_nonneg_left k1 (nu_pos (s := s) X).le
      have k3 : s.nu X * (f (X.erase v) - f ((X.erase v) \ T)) ^ 2 ≤ b (X.erase v) :=
        mul_le_mul_of_nonneg_right (nu_anti (erase_subset _ _)) (sq_nonneg _)
      linarith
    have h2 := sum_erase_le_two (s := s) b hb0 v
    set A := ∑ X ∈ s.base, s.nu X * (f X - f (X.erase v)) ^ 2
    have hA : 0 ≤ A := sum_nonneg fun X _ => mul_nonneg (nu_pos X).le (sq_nonneg _)
    set C := ∑ v ∈ T, ∑ X ∈ s.base, s.nu X * (f X - f (X.erase v)) ^ 2
    have h4 : (1 : ℝ) ≤ 4 ^ T.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h4 hA]

lemma sum_single (f : Finset V → ℝ) :
    ∑ v : V, ∑ X ∈ s.base, s.nu X * (f X - f (X.erase v)) ^ 2 = s.En f := by
  rw [sum_comm]
  refine sum_congr rfl fun X _ => (sum_subset (subset_univ X) fun v _ hv => ?_).symm
  rw [erase_eq_of_notMem hv]; simp

lemma En_nonneg (f : Finset V → ℝ) : 0 ≤ s.En f :=
  sum_nonneg fun X _ => sum_nonneg fun v _ => mul_nonneg (nu_pos X).le (sq_nonneg _)

/-! ## The region where few elements are available -/

/-- Mass of `f ^ 2` on `w < t`. -/
noncomputable def low (s : Setup V) (f : Finset V → ℝ) (t : ℕ) : ℝ :=
  ∑ X ∈ s.base.filter (fun X => s.w X < t), s.nu X * f X ^ 2

lemma low_le_total (f : Finset V → ℝ) (t : ℕ) : s.low f t ≤ ∑ X ∈ s.base, s.nu X * f X ^ 2 :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => mul_nonneg (nu_pos X).le (sq_nonneg _)

lemma low_nonneg (f : Finset V → ℝ) (t : ℕ) : 0 ≤ s.low f t :=
  sum_nonneg fun X _ => mul_nonneg (nu_pos X).le (sq_nonneg _)

lemma ratio_ineq (a b : ℝ) {q : ℝ} (hq : 0 < q) : a ^ 2 * (1 - 1 / q) - b ^ 2 * (q - 1) ≤ (a - b) ^ 2 := by
  have h : 0 ≤ (a - q * b) ^ 2 / q := div_nonneg (sq_nonneg _) hq.le
  have e : (a - q * b) ^ 2 / q = a ^ 2 * (1 / q) - 2 * a * b + q * b ^ 2 := by field_simp; ring
  rw [e] at h
  nlinarith

/-- Emptying the neighbourhood of `r` makes `r` available. -/
lemma mem_av_sdiff {r : V} (hr : r ∈ s.R) (X : Finset V) : r ∈ s.av (X \ s.nb r) :=
  mem_av.2 ⟨hr, fun a ha hadj => (mem_sdiff.1 ha).2 (s.mem_nb.2 hadj)⟩

lemma level_sum (f : Finset V → ℝ) (t : ℕ) :
    ∑ X ∈ s.base.filter (fun X => s.w X < t), ((s.R.card : ℝ) - s.w X) / 2 * (s.nu X * f X ^ 2) ≤
      2 ^ (s.Δ + s.Δ * s.Δ) *
        ∑ X ∈ s.base.filter (fun X => s.w X < t + s.Δ * s.Δ), (s.w X : ℝ) * (s.nu X * f X ^ 2) +
      ∑ r ∈ s.R, ∑ X ∈ s.base, s.nu X * (f X - f (X \ s.nb r)) ^ 2 := by
  -- exponents
  set d : V → Finset V → ℕ := fun r X => min (s.w (X \ s.nb r)) t - min (s.w X) t with hd
  have hq : ∀ r X, (0 : ℝ) < 2 ^ d r X := fun r X => by positivity
  have hmono : ∀ r X, s.w X ≤ s.w (X \ s.nb r) := fun r X => w_anti sdiff_subset
  have hup : ∀ r X, s.w (X \ s.nb r) ≤ s.w X + s.Δ * s.Δ := fun r X =>
    (w_sdiff_le X (s.nb r)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_nb r)) _)
  -- the inequality for one move
  have h1 : ∀ r ∈ s.R, ∀ X ∈ s.base, s.nu X * f X ^ 2 * (1 - 1 / 2 ^ d r X) ≤
      s.nu X * (f (X \ s.nb r) ^ 2 * (2 ^ d r X - 1)) + s.nu X * (f X - f (X \ s.nb r)) ^ 2 := by
    intro r _ X _
    have := mul_le_mul_of_nonneg_left (ratio_ineq (f X) (f (X \ s.nb r)) (hq r X)) (nu_pos (s := s) X).le
    linarith
  -- lower bound of the left side
  have h2 : ∑ X ∈ s.base.filter (fun X => s.w X < t), ((s.R.card : ℝ) - s.w X) / 2 * (s.nu X * f X ^ 2) ≤
      ∑ r ∈ s.R, ∑ X ∈ s.base, s.nu X * f X ^ 2 * (1 - 1 / 2 ^ d r X) := by
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun X _ => ?_
    have hν : 0 ≤ s.nu X * f X ^ 2 := mul_nonneg (nu_pos X).le (sq_nonneg _)
    have hterm : ∀ r, 0 ≤ s.nu X * f X ^ 2 * (1 - 1 / 2 ^ d r X) := fun r => by
      refine mul_nonneg hν ?_
      have : 1 / (2 : ℝ) ^ d r X ≤ 1 := by
        rw [div_le_one (hq r X)]; exact one_le_pow₀ one_le_two
      linarith
    split_ifs with hw
    · have h3 : ∀ r ∈ s.R \ s.av X, s.nu X * f X ^ 2 / 2 ≤ s.nu X * f X ^ 2 * (1 - 1 / 2 ^ d r X) := by
        intro r hr
        rw [mem_sdiff] at hr
        have hlt : s.w X < s.w (X \ s.nb r) := by
          refine card_lt_card ⟨av_anti sdiff_subset, fun h => hr.2 (h (mem_av_sdiff hr.1 X))⟩
        have hd1 : 1 ≤ d r X := by simp only [hd]; omega
        have h4 : (2 : ℝ) ≤ 2 ^ d r X := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ one_le_two hd1
        have h5 : 1 / (2 : ℝ) ^ d r X ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h4
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith) hν
      have hcard : ((s.R \ s.av X).card : ℝ) = s.R.card - s.w X := by
        rw [card_sdiff_of_subset (av_subset X), Nat.cast_sub (card_le_card (av_subset X))]; rfl
      calc _ = ∑ r ∈ s.R \ s.av X, s.nu X * f X ^ 2 / 2 := by
            rw [sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ ∑ r ∈ s.R \ s.av X, s.nu X * f X ^ 2 * (1 - 1 / 2 ^ d r X) := sum_le_sum h3
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun r _ _ => hterm r
    · exact sum_nonneg fun r _ => hterm r
  -- upper bound of the first term on the right side
  have h6 : ∀ r ∈ s.R, ∑ X ∈ s.base, s.nu X * (f (X \ s.nb r) ^ 2 * (2 ^ d r X - 1)) ≤
      2 ^ (s.Δ + s.Δ * s.Δ) *
        ∑ X ∈ s.base, if r ∈ s.av X ∧ s.w X < t + s.Δ * s.Δ then s.nu X * f X ^ 2 else 0 := by
    intro r hr
    set φ : Finset V → ℝ := fun Z =>
      2 ^ (s.Δ * s.Δ) * if r ∈ s.av Z ∧ s.w Z < t + s.Δ * s.Δ then s.nu Z * f Z ^ 2 else 0 with hφ
    have hφ0 : ∀ Z, 0 ≤ φ Z := fun Z => by
      simp only [hφ]
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (nu_pos Z).le (sq_nonneg _))
      · simp
    have h7 : ∀ X ∈ s.base, s.nu X * (f (X \ s.nb r) ^ 2 * (2 ^ d r X - 1)) ≤ φ (X \ s.nb r) := by
      intro X _
      by_cases hw : s.w X < t
      · have hc : r ∈ s.av (X \ s.nb r) ∧ s.w (X \ s.nb r) < t + s.Δ * s.Δ :=
          ⟨mem_av_sdiff hr X, by have := hup r X; omega⟩
        simp only [hφ]
        rw [if_pos hc]
        have k1 : (2 : ℝ) ^ d r X - 1 ≤ 2 ^ (s.Δ * s.Δ) := by
          have : (2 : ℝ) ^ d r X ≤ 2 ^ (s.Δ * s.Δ) :=
            pow_le_pow_right₀ one_le_two (by have := hup r X; simp only [hd]; omega)
          linarith
        have k0 : 0 ≤ (2 : ℝ) ^ d r X - 1 := by
          have : (1 : ℝ) ≤ 2 ^ d r X := one_le_pow₀ one_le_two
          linarith
        have k2 := nu_anti (s := s) (sdiff_subset : X \ s.nb r ⊆ X)
        calc _ ≤ s.nu (X \ s.nb r) * (f (X \ s.nb r) ^ 2 * 2 ^ (s.Δ * s.Δ)) :=
              mul_le_mul k2 (mul_le_mul_of_nonneg_left k1 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) k0)
                (nu_pos _).le
          _ = _ := by ring
      · have : d r X = 0 := by have := hmono r X; simp only [hd]; omega
        rw [this]; simpa using hφ0 _
    refine (sum_le_sum h7).trans ((sum_sdiff_le φ hφ0 (s.nb r)).trans ?_)
    have h8 : (2 : ℝ) ^ (s.nb r).card ≤ 2 ^ s.Δ := pow_le_pow_right₀ one_le_two (card_nb r)
    refine (mul_le_mul_of_nonneg_right h8 (sum_nonneg fun Z _ => hφ0 Z)).trans_eq ?_
    simp only [hφ]
    rw [← mul_sum, ← mul_assoc, ← pow_add]
  have h9 : ∑ r ∈ s.R, ∑ X ∈ s.base, (if r ∈ s.av X ∧ s.w X < t + s.Δ * s.Δ then s.nu X * f X ^ 2 else 0) =
      ∑ X ∈ s.base.filter (fun X => s.w X < t + s.Δ * s.Δ), (s.w X : ℝ) * (s.nu X * f X ^ 2) := by
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with hw
    · simp only [hw, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext r
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨av_subset X h, h⟩⟩
    · simp [hw]
  calc _ ≤ _ := h2
    _ ≤ ∑ r ∈ s.R, (2 ^ (s.Δ + s.Δ * s.Δ) *
          (∑ X ∈ s.base, if r ∈ s.av X ∧ s.w X < t + s.Δ * s.Δ then s.nu X * f X ^ 2 else 0) +
          ∑ X ∈ s.base, s.nu X * (f X - f (X \ s.nb r)) ^ 2) := by
        refine sum_le_sum fun r hr => ?_
        refine (sum_le_sum (h1 r hr)).trans ?_
        rw [sum_add_distrib]
        exact add_le_add (h6 r hr) le_rfl
    _ = _ := by rw [sum_add_distrib, ← mul_sum, h9]

/-- One step between levels. -/
lemma level_step (f : Finset V → ℝ) {t L : ℕ} (hR : 0 < s.R.card) (hL : L * (16 * 2 ^ (s.Δ + s.Δ * s.Δ)) ≤ s.R.card)
    (ht : t + s.Δ * s.Δ ≤ L) :
    s.low f t ≤ s.low f (t + s.Δ * s.Δ) / 4 + 4 ^ (s.Δ + 1) * s.En f := by
  have h := level_sum (s := s) f t
  set M : ℝ := (s.R.card : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast hR
  set c : ℝ := 2 ^ (s.Δ + s.Δ * s.Δ) with hc
  have hc1 : 1 ≤ c := one_le_pow₀ one_le_two
  have hL' : (L : ℝ) * (16 * c) ≤ M := by rw [hc, hM]; exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have ht' : (t : ℝ) + s.Δ * s.Δ ≤ L := by exact_mod_cast ht
  have hD0 : (0 : ℝ) ≤ s.Δ * s.Δ := by positivity
  have hLM : (L : ℝ) ≤ M / 16 := by nlinarith
  have h1 : M / 4 * s.low f t ≤
      ∑ X ∈ s.base.filter (fun X => s.w X < t), (M - s.w X) / 2 * (s.nu X * f X ^ 2) := by
    unfold low
    rw [mul_sum]
    refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (nu_pos X).le (sq_nonneg _))
    have : (s.w X : ℝ) < t := by exact_mod_cast (mem_filter.1 hX).2
    linarith
  have h2 : c * ∑ X ∈ s.base.filter (fun X => s.w X < t + s.Δ * s.Δ), (s.w X : ℝ) * (s.nu X * f X ^ 2) ≤
      M / 16 * s.low f (t + s.Δ * s.Δ) := by
    have h3 : ∑ X ∈ s.base.filter (fun X => s.w X < t + s.Δ * s.Δ), (s.w X : ℝ) * (s.nu X * f X ^ 2) ≤
        L * s.low f (t + s.Δ * s.Δ) := by
      unfold low
      rw [mul_sum]
      refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (nu_pos X).le (sq_nonneg _))
      have : s.w X < t + s.Δ * s.Δ := (mem_filter.1 hX).2
      exact_mod_cast (by omega : s.w X ≤ L)
    calc _ ≤ c * (L * s.low f (t + s.Δ * s.Δ)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (L * (16 * c)) / 16 * s.low f (t + s.Δ * s.Δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (low_nonneg _ _)
  have h4 : ∑ r ∈ s.R, ∑ X ∈ s.base, s.nu X * (f X - f (X \ s.nb r)) ^ 2 ≤ M * (4 ^ s.Δ * s.En f) := by
    rw [hM, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r _ => (sdiff_energy f (s.nb r)).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_nb r)) ?_
      (sum_nonneg fun v _ => sum_nonneg fun X _ => mul_nonneg (nu_pos X).le (sq_nonneg _)) (by positivity)
    rw [← sum_single]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      sum_nonneg fun X _ => mul_nonneg (nu_pos X).le (sq_nonneg _)
  have h5 : M / 4 * s.low f t ≤ M / 4 * (s.low f (t + s.Δ * s.Δ) / 4 + 4 ^ (s.Δ + 1) * s.En f) := by
    refine (h1.trans (h.trans (add_le_add h2 h4))).trans_eq ?_
    rw [pow_succ]; ring
  exact le_of_mul_le_mul_left h5 (by linarith)

lemma level_iter (f : Finset V → ℝ) {L : ℕ} (hR : 0 < s.R.card)
    (hL : L * (16 * 2 ^ (s.Δ + s.Δ * s.Δ)) ≤ s.R.card) (j : ℕ) :
    ∀ t : ℕ, t + j * (s.Δ * s.Δ) ≤ L → s.low f t ≤
      (1 / 4) ^ j * ∑ X ∈ s.base, s.nu X * f X ^ 2 + 2 * (4 ^ (s.Δ + 1) * s.En f) := by
  have hE : 0 ≤ 4 ^ (s.Δ + 1) * s.En f := mul_nonneg (by positivity) (En_nonneg f)
  induction j with
  | zero =>
    intro t _
    rw [pow_zero, one_mul]; linarith [low_le_total (s := s) f t]
  | succ j ih =>
    intro t ht
    have h1 := level_step f hR hL (t := t) (by rw [add_mul, one_mul] at ht; omega)
    have h2 := ih (t + s.Δ * s.Δ) (by rw [add_mul, one_mul] at ht; omega)
    rw [pow_succ]
    linarith

/-! ## Conclusion -/

/-- **Truncated weights.** -/
theorem base_gap {K : ℝ} (hK : 0 ≤ K) (h : PartGap s.H s.R K) {j : ℕ} (hR : 0 < s.R.card)
    (hL : (s.θ + s.Δ + j * (s.Δ * s.Δ)) * (16 * 2 ^ (s.Δ + s.Δ * s.Δ)) ≤ s.R.card)
    (hj : 2 * (1 + K * Fintype.card V) ≤ 4 ^ j) :
    s.BaseGap (2 * ((1 + K * Fintype.card V) * (2 * 4 ^ (s.Δ + 1)) + K)) := by
  intro f
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set big := s.base.filter (fun X => s.θ ≤ s.w X) with hbig
  have hθR : s.θ ≤ s.R.card := by
    have h1 : 1 ≤ 16 * 2 ^ (s.Δ + s.Δ * s.Δ) := by have := Nat.one_le_two_pow (n := s.Δ + s.Δ * s.Δ); omega
    calc s.θ ≤ (s.θ + s.Δ + j * (s.Δ * s.Δ)) * 1 := by omega
      _ ≤ _ := (Nat.mul_le_mul_left _ h1).trans hL
  have hne : big.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_base, by rw [w_empty]; exact hθR⟩⟩
  -- the mean over the region `θ ≤ w`
  set m : ℝ := (∑ X ∈ big, f X) / big.card with hm
  have hcard : (big.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hm0 : ∑ X ∈ big, (f X - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm]; field_simp; ring
  refine ⟨m, ?_⟩
  set F : Finset V → ℝ := fun X => f X - m with hF
  have hEF : s.En F = s.En f := by
    unfold En; simp only [hF, sub_sub_sub_cancel_right]
  set T := ∑ X ∈ s.base, s.nu X * F X ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun X _ => mul_nonneg (nu_pos X).le (sq_nonneg _)
  set a := s.low F (s.θ + s.Δ) with ha
  have ha0 : 0 ≤ a := low_nonneg _ _
  have h1 : a ≤ (1 / 4) ^ j * T + 2 * (4 ^ (s.Δ + 1) * s.En f) := by
    rw [← hEF]; exact level_iter F hR hL j _ le_rfl
  -- the uniform inequality for `F` cut off below `θ`
  set g : Finset V → ℝ := fun X => if s.θ ≤ s.w X then F X else 0 with hg
  obtain ⟨c, hc⟩ := h g
  change ∑ X ∈ s.base, (g X - c) ^ 2 ≤ K * ∑ X ∈ s.base, ∑ v ∈ X, (g X - g (X.erase v)) ^ 2 at hc
  have h2 : ∑ X ∈ big, F X ^ 2 ≤ ∑ X ∈ s.base, (g X - c) ^ 2 := by
    have e1 : ∑ X ∈ s.base, g X = 0 := by
      simp only [hg]; rw [← sum_filter]; exact hm0
    have e2 : ∑ X ∈ s.base, g X ^ 2 = ∑ X ∈ big, F X ^ 2 := by
      rw [hbig, sum_filter]
      refine sum_congr rfl fun X _ => ?_
      simp only [hg]; split_ifs <;> simp
    have e3 : ∑ X ∈ s.base, (g X - c) ^ 2 =
        ∑ X ∈ s.base, g X ^ 2 - 2 * c * ∑ X ∈ s.base, g X + s.base.card * c ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun X _ => by ring
    rw [e3, e1, e2]
    have : 0 ≤ (s.base.card : ℝ) * c ^ 2 := by positivity
    linarith
  set ψ : Finset V → ℝ := fun Z => if s.w Z < s.θ + s.Δ then s.nu Z * F Z ^ 2 else 0 with hψ
  have hψ0 : ∀ Z, 0 ≤ ψ Z := fun Z => by
    simp only [hψ]; split_ifs
    · exact mul_nonneg (nu_pos Z).le (sq_nonneg _)
    · exact le_rfl
  have h3 : ∀ X, ∀ v, 2 ^ s.θ * (g X - g (X.erase v)) ^ 2 ≤
      s.nu X * (f X - f (X.erase v)) ^ 2 + ψ (X.erase v) := by
    intro X v
    have k0 : 0 ≤ s.nu X * (f X - f (X.erase v)) ^ 2 := mul_nonneg (nu_pos X).le (sq_nonneg _)
    have k1 := w_anti (s := s) (erase_subset v X)
    by_cases hX : s.θ ≤ s.w X
    · simp only [hg]
      rw [if_pos hX, if_pos (hX.trans k1), nu_eq hX]
      simp only [hF, sub_sub_sub_cancel_right]
      linarith [hψ0 (X.erase v)]
    · by_cases hY : s.θ ≤ s.w (X.erase v)
      · have k2 := w_erase_le (s := s) X v
        have k3 : ψ (X.erase v) = 2 ^ s.θ * F (X.erase v) ^ 2 := by
          simp only [hψ]; rw [if_pos (by omega), nu_eq hY]
        simp only [hg]
        rw [if_neg hX, if_pos hY, k3, zero_sub, neg_sq]
        linarith
      · simp only [hg]
        rw [if_neg hX, if_neg hY]
        simpa using add_nonneg k0 (hψ0 _)
  have h4 : 2 ^ s.θ * ∑ X ∈ s.base, ∑ v ∈ X, (g X - g (X.erase v)) ^ 2 ≤ s.En f + n * a := by
    have k1 : ∑ X ∈ s.base, ∑ v ∈ X, ψ (X.erase v) ≤ n * a := by
      have e1 : ∑ X ∈ s.base, ∑ v ∈ X, ψ (X.erase v) =
          ∑ v : V, ∑ X ∈ s.base.filter (fun X => v ∈ X), ψ (X.erase v) := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun X _ => ?_
        rw [sum_ite_mem, univ_inter]
      rw [e1]
      have e2 : ∀ v : V, ∑ X ∈ s.base.filter (fun X => v ∈ X), ψ (X.erase v) ≤ a := fun v => by
        refine (sum_erase_le ψ hψ0 v).trans_eq ?_
        rw [ha, low, sum_filter]
      refine (sum_le_sum fun v _ => e2 v).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
    refine le_trans (sum_le_sum fun X _ => ?_) (le_trans (sum_add_distrib (f := fun X => ∑ v ∈ X,
      s.nu X * (f X - f (X.erase v)) ^ 2) (g := fun X => ∑ v ∈ X, ψ (X.erase v))).le (add_le_add le_rfl k1))
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => h3 X v
  have h5 : ∑ X ∈ big, s.nu X * F X ^ 2 ≤ K * (s.En f + n * a) := by
    have e1 : ∑ X ∈ big, s.nu X * F X ^ 2 = 2 ^ s.θ * ∑ X ∈ big, F X ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun X hX => by rw [nu_eq (mem_filter.1 hX).2]
    rw [e1]
    calc _ ≤ 2 ^ s.θ * (K * ∑ X ∈ s.base, ∑ v ∈ X, (g X - g (X.erase v)) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.trans hc) (by positivity)
      _ = K * (2 ^ s.θ * ∑ X ∈ s.base, ∑ v ∈ X, (g X - g (X.erase v)) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK
  have h6 : T ≤ a + ∑ X ∈ big, s.nu X * F X ^ 2 := by
    rw [hT, ← sum_filter_add_sum_filter_not s.base (fun X => s.θ ≤ s.w X), add_comm]
    refine add_le_add ?_ le_rfl
    refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => mul_nonneg (nu_pos X).le (sq_nonneg _)
    rw [mem_filter] at hX ⊢
    exact ⟨hX.1, by omega⟩
  have h7 : (1 + K * n) * (1 / 4) ^ j ≤ 1 / 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have h8 : 0 ≤ 1 + K * n := by positivity
  have h9 := mul_le_mul_of_nonneg_left h1 h8
  have h10 := mul_le_mul_of_nonneg_right h7 hT0
  change T ≤ _
  linarith

end Setup

end IndepPos
