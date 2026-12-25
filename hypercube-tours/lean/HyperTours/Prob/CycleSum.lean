module

public import HyperTours.Prob.Incident

/-!
# Inequality (4.1): the cheap cycles through an edge
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace HyperTours

open Cyc

/-- The sum over the lengths, for given `d`. -/
lemma cycle_sum_le {d l : ℕ} (R : Finset (Sym2 (Cube d))) (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1)
    {D q p x : ℝ} (hD : ∀ a : Cube d, (#{c | flipAt c a ∈ vertsOf R} : ℝ) ≤ D)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 1 ≤ x) (hq : 1 ≤ q) (h1 : p * d ≤ q) (h2 : p * x * D ≤ q)
    (hl : l ≤ d) {a : Cube d} {c₁ : Fin d} (hc : s(a, flipAt c₁ a) ∉ R) (H : ℕ → ℕ) :
    ∑ γ ∈ cycSets d l with s(a, flipAt c₁ a) ∈ γ, p ^ #(γ \ R)
      ≤ ∑ m ∈ Finset.Icc 2 (l / 2),
        ((2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H m)
          + p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H m+1)) := by
  classical
  set Γ := (cycSets d l).filter fun γ => s(a, flipAt c₁ a) ∈ γ with hΓ
  have hw : ∀ γ : Γ, ∃ t : List (Fin d), IsWord a c₁ γ.1 t ∧ t.length + 1 ≤ l ∧ 2 ≤ t.length :=
    fun γ => exists_word (mem_filter.1 γ.2).1 (mem_filter.1 γ.2).2
  choose t ht using hw
  have hinj : Function.Injective t := fun γ γ' h => Subtype.ext (by
    rw [← (ht γ).1.edges, ← (ht γ').1.edges, h])
  set W := Γ.attach.image t with hW
  have hterm : ∀ γ : Γ, p ^ #(γ.1 \ R)
      = p ^ ((t γ).length + 1 - nres R a (c₁ :: t γ)) := by
    intro γ
    congr 1
    have hE := (ht γ).1.edges
    have hn := (ht γ).1.nodup
    have h1 : #γ.1 = (t γ).length + 1 := by
      rw [← hE, List.toFinset_card_of_nodup hn, length_wEdges, List.length_cons]
    have h2 : #(γ.1 ∩ R) = nres R a (c₁ :: t γ) := by
      unfold nres
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _), ← hE]
      congr 1; ext e; simp
    have h3 := card_sdiff_add_card_inter γ.1 R
    omega
  have hsum : ∑ γ ∈ Γ, p ^ #(γ \ R) = ∑ u ∈ W, p ^ (u.length + 1 - nres R a (c₁ :: u)) := by
    rw [← sum_attach Γ, hW, sum_image fun _ _ _ _ h => hinj h]
    exact sum_congr rfl fun γ _ => hterm γ
  have hmem : ∀ u ∈ W, ∃ γ : Γ, t γ = u := fun u hu => by
    obtain ⟨γ, -, h⟩ := mem_image.1 hu
    exact ⟨γ, h⟩
  have hcls : ∀ u ∈ W, (u.length + 1) / 2 ∈ Finset.Icc 2 (l / 2)
      ∧ 2 * ((u.length + 1) / 2) = u.length + 1 := by
    intro u hu
    obtain ⟨γ, rfl⟩ := hmem u hu
    obtain ⟨hI, h1, h2⟩ := ht γ
    have h3 : Even ((t γ).length + 1) := by
      have h4 : ∑ j ∈ (c₁ :: t γ).toFinset, (c₁ :: t γ).count j = (c₁ :: t γ).length :=
        List.sum_toFinset_count_eq_length _
      rw [List.length_cons] at h4
      rw [← h4]
      exact even_sum _ fun j _ => hI.even j
    obtain ⟨k, hk⟩ := h3
    exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  rw [hsum, ← sum_fiberwise_of_maps_to (g := fun u => (u.length + 1) / 2)
    fun u hu => (hcls u hu).1]
  refine sum_le_sum fun m hm' => ?_
  obtain ⟨hm2, hml⟩ := Finset.mem_Icc.1 hm'
  refine one_length R hm hD hp hp1 hx hq h1 h2 a c₁ hc m (H m) (by omega) (by omega) _
    fun u hu => ?_
  obtain ⟨huW, hum⟩ := mem_filter.1 hu
  have h3 := (hcls u huW).2
  obtain ⟨γ, rfl⟩ := hmem u huW
  exact ⟨by omega, (ht γ).1.nodup, (ht γ).1.even⟩

/-- **Inequality (4.1).** The expected number of cheap cycles through an ordinary edge is small. -/
theorem cycle_sum (P : Params) {s : ℝ} (hP : P.Valid s) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ R, Admissible P d R → ∀ e ∈ (Q d).edgeSet, e ∉ R →
      ∑ γ ∈ cycSets d (P.ℓ d) with e ∈ γ, P.h0 d ^ #(γ \ R) ≤ C * (d:ℝ) ^ (-(3/2) : ℝ) := by
  have hρ0 := hP.ρ0
  have hρ1 := hP.ρ1
  set ρ := P.ρ with hρ
  set θ := P.θ with hθ
  have hθv : θ = ρ ^ 2 / 10 ^ 4 := rfl
  have hθ0 : 0 < θ := by rw [hθv]; positivity
  have hθρ : θ ≤ ρ / 1000 := by
    rw [hθv]; nlinarith
  set M0 : ℕ := ⌈64 / ρ⌉₊ with hM0
  have hM01 : 64 / ρ ≤ M0 := Nat.le_ceil _
  have hM02 : (M0:ℝ) < 64 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hθM : θ * (2 * M0) ≤ 1 / 100 := by
    have h1 : θ * (2 * (64 / ρ + 1)) = ρ * (128 + 2 * ρ) / 10 ^ 4 := by
      rw [hθv]; field_simp; ring
    have h2 : θ * (2 * M0) ≤ θ * (2 * (64 / ρ + 1)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hθ0.le
    rw [h1] at h2
    nlinarith
  set K : ℝ := 2 ^ (2 * M0) * (M0:ℝ) ^ M0 + 4 ^ M0 with hK
  refine ⟨(M0 + 1) * K + 4 * 4 ^ M0, by positivity, ?_⟩
  have hsmall : ∀ᶠ d : ℕ in atTop, 4 * (d:ℝ) ^ (-(ρ/8)) ≤ 1 / 2 := by
    have h := (tendsto_rpow_neg_atTop (show 0 < ρ/8 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.const_mul 4
    rw [mul_zero] at h2
    exact h2.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop 2] with d hr hd2 R hR e he heR
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast le_trans (by norm_num) hd2
  have hd0 : (0:ℝ) < d := one_pos.trans_le hd1
  -- the edge is `s(a, flipAt c₁ a)`
  obtain ⟨a, c₁, rfl⟩ : ∃ a c, e = s(a, flipAt c a) := by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨c, hc⟩ := (adj_iff_update a b).1 he
      exact ⟨a, c, by rw [hc]; rfl⟩
  set ν : ℝ := 5 * ρ with hν
  set p : ℝ := P.h0 d with hp
  set q : ℝ := (d:ℝ) ^ θ with hq
  set x : ℝ := (d:ℝ) ^ (1 - ν) with hx
  set D : ℝ := (d:ℝ) ^ ν with hDd
  have hpv : p = (d:ℝ) ^ (-1 + θ) := rfl
  have hp0 : 0 ≤ p := Real.rpow_nonneg hd0.le _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
  have hx1 : 1 ≤ x := Real.one_le_rpow hd1 (by linarith)
  have hq1 : 1 ≤ q := Real.one_le_rpow hd1 hθ0.le
  have h1 : p * d ≤ q := by
    rw [hpv, hq]
    conv_lhs => arg 2; rw [← Real.rpow_one (d:ℝ)]
    rw [← Real.rpow_add hd0]
    exact le_of_eq (by congr 1; ring)
  have h2 : p * x * D ≤ q := by
    rw [hpv, hx, hDd, hq, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    exact le_of_eq (by congr 1; ring)
  have hD : ∀ a : Cube d, (#{c | flipAt c a ∈ vertsOf R} : ℝ) ≤ D := by
    intro a
    refine le_trans (Nat.cast_le.2 ?_) (hR.near a)
    refine card_le_card_of_injOn (fun c => flipAt c a) (fun c hc => ?_) fun c _ c' _ h => ?_
    · rw [mem_coe, mem_filter] at hc
      rw [mem_coe, mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨adj_flipAt c a, hc.2⟩
    · by_contra hne
      have := congrFun h c
      beta_reduce at this
      rw [flipAt_apply, flipAt_apply, if_pos rfl, if_neg hne] at this
      revert this; cases a c <;> simp
  have hld : P.ℓ d ≤ d := by
    refine Nat.floor_le_of_le ?_
    conv_rhs => rw [← Real.rpow_one (d:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  set H : ℕ → ℕ := fun m => if m < M0 then 1 else ⌊ρ * m / 4⌋₊ with hH
  refine (cycle_sum_le R hR.matching hD hp0 hp1 hx1 hq1 h1 h2 hld heR H).trans ?_
  -- the second term
  have hT2 : ∀ m : ℕ, 1 ≤ m → p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H m+1)
      ≤ 4 ^ m * (d:ℝ) ^ (-1 + θ * (2*m) - (1 - ν) * (H m)) := by
    intro m hm
    have hx0 : (0:ℝ) < x := one_pos.trans_le hx1
    have e1 : p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H m+1)
        ≤ 2 * p * (2 * q) ^ (2*m-1) / x ^ (H m) := by
      rw [div_le_div_iff₀ (pow_pos hx0 _) (pow_pos hx0 _), pow_succ]
      have h3 : p * (1 + x) ≤ 2 * p * x := by nlinarith
      have h4 : 0 ≤ (2 * q) ^ (2*m-1) * x ^ (H m) :=
        mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx0.le _)
      have := mul_le_mul_of_nonneg_right h3 h4
      nlinarith
    refine e1.trans ?_
    have e2 : 2 * p * (2 * q) ^ (2*m-1) = 4 ^ m * (p * q ^ (2*m-1)) := by
      have h3 : (4:ℝ) ^ m = 2 * 2 ^ (2*m-1) := by
        rw [← pow_succ', show 2*m-1+1 = 2*m by omega, pow_mul]; norm_num
      rw [h3, mul_pow]; ring
    have e3 : p * q ^ (2*m-1) = (d:ℝ) ^ (-1 + θ * (2*m)) := by
      rw [hpv, hq, ← Real.rpow_natCast ((d:ℝ) ^ θ), ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0]
      congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e4 : x ^ (H m) = (d:ℝ) ^ ((1 - ν) * (H m)) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    rw [e2, e3, e4, mul_div_assoc, ← Real.rpow_sub hd0]
  -- the first term
  have hT1 : ∀ m : ℕ, 1 ≤ m → H m ≤ 2 * m →
      (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H m)
        ≤ 4 ^ m * (m:ℝ) ^ m * (d:ℝ) ^ (((m:ℝ) - 1) + (-1 + θ) * (2 * m - H m)) := by
    intro m hm hHm
    have h3 : (2:ℝ) ^ (2*m-1) ≤ 4 ^ m := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h4 : (d:ℝ) ^ (m-1) * p ^ (2 * m - H m)
        = (d:ℝ) ^ (((m:ℝ) - 1) + (-1 + θ) * (2 * m - H m)) := by
      rw [hpv, ← Real.rpow_natCast ((d:ℝ) ^ (-1 + θ)), ← Real.rpow_mul hd0.le,
        ← Real.rpow_natCast (d:ℝ), ← Real.rpow_add hd0, Nat.cast_sub hm, Nat.cast_sub hHm]
      push_cast; ring_nf
    rw [← h4]
    have h5 : 0 ≤ (m:ℝ) ^ m * ((d:ℝ) ^ (m-1) * p ^ (2 * m - H m)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hp0 _))
    calc (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H m)
        = 2 ^ (2*m-1) * ((m:ℝ) ^ m * ((d:ℝ) ^ (m-1) * p ^ (2 * m - H m))) := by ring
      _ ≤ 4 ^ m * ((m:ℝ) ^ m * ((d:ℝ) ^ (m-1) * p ^ (2 * m - H m))) :=
          mul_le_mul_of_nonneg_right h3 h5
      _ = _ := by ring
  set T : ℕ → ℝ := fun m => (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H m)
    + p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H m+1) with hT
  change ∑ m ∈ Finset.Icc 2 (P.ℓ d / 2), T m ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun m => m < M0), add_mul]
  refine add_le_add ?_ ?_
  · -- short cycles
    have hK0 : 0 ≤ K * (d:ℝ) ^ (-(3/2) : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _)
    have hone : ∀ m ∈ (Finset.Icc 2 (P.ℓ d / 2)).filter (fun m => m < M0),
        T m ≤ K * (d:ℝ) ^ (-(3/2) : ℝ) := by
      intro m hm
      obtain ⟨hm', hmM⟩ := mem_filter.1 hm
      have hm2 := (Finset.mem_Icc.1 hm').1
      have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm2
      have hHm : H m = 1 := by simp [hH, hmM]
      have hθm : θ * (2 * m) ≤ 1 / 100 :=
        le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmM.le) zero_le_two) hθ0.le) hθM
      have a1 := hT1 m (by omega) (by omega)
      have a2 := hT2 m (by omega)
      rw [hHm] at a1 a2
      have hT' : T m = (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - 1)
          + p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (1+1) := by simp only [hT, hHm]
      rw [hT', hK, add_mul]
      refine add_le_add (a1.trans ?_) (a2.trans ?_)
      · refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hd0.le _) (by positivity)
        · have c1 : (4:ℝ) ^ m ≤ 2 ^ (2 * M0) := by
            rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
            exact pow_le_pow_right₀ one_le_two (by omega)
          have c2 : (m:ℝ) ^ m ≤ (M0:ℝ) ^ M0 := by
            refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hmM.le) m).trans ?_
            exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M0 by omega)) hmM.le
          exact mul_le_mul c1 c2 (by positivity) (by positivity)
        · refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
          push_cast
          nlinarith
      · refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hmM.le)
          (Real.rpow_le_rpow_of_exponent_le hd1 ?_) (Real.rpow_nonneg hd0.le _) (by positivity)
        push_cast
        linarith
    refine (sum_le_card_nsmul _ _ _ hone).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    have : (Finset.Icc 2 (P.ℓ d / 2)).filter (fun m => m < M0) ⊆ range M0 := fun m hm =>
      mem_range.2 (mem_filter.1 hm).2
    have h3 := card_le_card this
    rw [card_range] at h3
    exact_mod_cast h3.trans (Nat.le_succ _)
  · -- long cycles
    set r : ℝ := 4 * (d:ℝ) ^ (-(ρ/8)) with hr'
    have hr0 : 0 ≤ r := mul_nonneg (by norm_num) (Real.rpow_nonneg hd0.le _)
    have hone : ∀ m ∈ (Finset.Icc 2 (P.ℓ d / 2)).filter (fun m => ¬ m < M0),
        T m ≤ 2 * r ^ m := by
      intro m hm
      obtain ⟨hm', hmM⟩ := mem_filter.1 hm
      obtain ⟨hm2, hml⟩ := Finset.mem_Icc.1 hm'
      have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm2
      have hHm : H m = ⌊ρ * m / 4⌋₊ := by simp [hH, hmM]
      have hH1 : (H m : ℝ) ≤ ρ * m / 4 := by
        rw [hHm]; exact Nat.floor_le (by positivity)
      have hH2 : ρ * m / 4 - 1 ≤ (H m : ℝ) := by
        rw [hHm]; linarith [Nat.lt_floor_add_one (ρ * m / 4)]
      have hH3 : H m ≤ 2 * m := by
        have : (H m : ℝ) ≤ 2 * m := by nlinarith
        exact_mod_cast this
      have hrm : r ^ m = 4 ^ m * (d:ℝ) ^ (-(ρ/8) * m) := by
        rw [hr', mul_pow, ← Real.rpow_natCast ((d:ℝ) ^ (-(ρ/8))), ← Real.rpow_mul hd0.le]
      have hmd : (m:ℝ) ^ m ≤ (d:ℝ) ^ ((1 - ρ) * m) := by
        have h3 : (m:ℝ) ≤ (d:ℝ) ^ (1 - ρ) := by
          have h4 : m ≤ P.ℓ d := by omega
          exact le_trans (by exact_mod_cast h4)
            (Nat.floor_le (Real.rpow_nonneg hd0.le _))
        rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) h3 _
      have b1 : (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H m) ≤ r ^ m := by
        refine (hT1 m (by omega) hH3).trans ?_
        rw [hrm, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (mul_le_mul_of_nonneg_right hmd (Real.rpow_nonneg hd0.le _)).trans ?_
        rw [← Real.rpow_add hd0]
        refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
        have hH0 : (0:ℝ) ≤ H m := Nat.cast_nonneg _
        have f1 : θ * (2 * m - H m) ≤ ρ / 1000 * (2 * m) :=
          mul_le_mul hθρ (by linarith only [hH0]) (by
            have : (H m : ℝ) ≤ 2 * m := by exact_mod_cast hH3
            linarith only [this]) (by linarith only [hρ0])
        have f0 : (1 - ρ) * m + (((m:ℝ) - 1) + (-1 + θ) * (2 * m - H m))
            = -1 - ρ * m + H m + θ * (2 * m - H m) := by ring
        have f4 : 0 ≤ ρ * m := mul_nonneg hρ0.le (Nat.cast_nonneg _)
        rw [f0]
        linarith only [f1, f4, hH1]
      have b2 : p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H m+1) ≤ r ^ m := by
        refine (hT2 m (by omega)).trans ?_
        rw [hrm]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_)
          (by positivity)
        have f1 : θ * (2 * m) ≤ ρ / 1000 * (2 * m) :=
          mul_le_mul_of_nonneg_right hθρ (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        have f4 : 0 ≤ ρ * m := mul_nonneg hρ0.le (Nat.cast_nonneg _)
        have f2 : (1 - ν) * (ρ * m / 4) - (1 - ν) ≤ (1 - ν) * (H m) := by
          have := mul_le_mul_of_nonneg_left hH2 (show 0 ≤ 1 - ν by linarith only [hν, hρ1])
          rwa [mul_sub, mul_one] at this
        have f3 : (7:ℝ)/8 * (ρ * m / 4) ≤ (1 - ν) * (ρ * m / 4) :=
          mul_le_mul_of_nonneg_right (by linarith only [hν, hρ1]) (by linarith only [f4])
        have f5 : 0 ≤ ν := by linarith only [hν, hρ0]
        linarith only [f1, f2, f3, f4, f5]
      rw [two_mul]; exact add_le_add b1 b2
    refine (sum_le_sum hone).trans ?_
    rw [← mul_sum]
    have hsub : (Finset.Icc 2 (P.ℓ d / 2)).filter (fun m => ¬ m < M0)
        ⊆ Finset.Ico M0 (P.ℓ d / 2 + 1) := fun m hm => by
      obtain ⟨hm', hmM⟩ := mem_filter.1 hm
      have := (Finset.mem_Icc.1 hm').2
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hgeo : ∑ m ∈ Finset.Ico M0 (P.ℓ d / 2 + 1), r ^ m ≤ 2 * r ^ M0 := by
      have h3 := geom_sum_Ico_le_of_lt_one (m := M0) (n := P.ℓ d / 2 + 1) hr0
        (lt_of_le_of_lt hr (by norm_num))
      refine h3.trans ?_
      have h5 : (0:ℝ) < 1 - r := by linarith only [hr]
      rw [div_le_iff₀ h5]
      have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - r) by linarith only [hr])
        (pow_nonneg hr0 M0)
      linarith only [h6]
    have hrM : r ^ M0 ≤ 4 ^ M0 * (d:ℝ) ^ (-(3/2) : ℝ) := by
      rw [hr', mul_pow, ← Real.rpow_natCast ((d:ℝ) ^ (-(ρ/8))), ← Real.rpow_mul hd0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_) (by positivity)
      have h3 : 64 ≤ ρ * M0 := by
        rw [div_le_iff₀ hρ0] at hM01; linarith only [hM01]
      linarith only [h3]
    have h4 := (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => pow_nonneg hr0 m).trans hgeo
    linarith only [h4, hrM]

end HyperTours
