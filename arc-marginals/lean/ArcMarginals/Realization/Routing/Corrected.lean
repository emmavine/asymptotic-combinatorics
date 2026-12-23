module

public import ArcMarginals.Realization.Network.Routed

@[expose] public section

/-!
# The random network from the routed marks
-/

set_option linter.unusedSectionVars false

namespace Realization.Routing

open Finset Filter Topology Toolbox Realization.System Realization.Network

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- What the marks `A` must satisfy, for the walk `P` and the touched set `D`. -/
structure MSide (P : ι → ι → ℝ) (D A : Finset ι) (n t J : ℕ) (d e c C : ℝ) : Prop
    extends Side P D A n t J d c C where
  /-- the touched points have small mass after `j ∈ [t/2, t]` steps -/
  mass : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP P j (ind D) v ≤ (n : ℝ) ^ (e - d)

/-- The marks of the two kinds, the second one for the reversed walk. -/
structure MMarked (R : Finset (ι × ι)) (P : ι → ι → ℝ) (A Z : Finset ι) (n t J : ℕ) (d e c C : ℝ) : Prop where
  subA : A ⊆ exits R
  offA : ∀ a ∈ A, a ∉ entries R
  subZ : Z ⊆ entries R
  offZ : ∀ z ∈ Z, z ∉ exits R
  sideA : MSide P (touchedBy R) A n t J d e c C
  sideZ : MSide (fun x y => P y x) (touchedBy R) Z n t J d e c C

open Classical in
/-- **The routed random network**, corrected. -/
def StepRoutedMass : Prop :=
  ∀ (a B D cd M : ℝ) (H₀ : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < M →
  ∃ (d e : ℝ) (t J : ℕ), 0 < d ∧ Even t ∧ d + 2 < a * t / 8 ∧ 1 ≤ J ∧ e + 1 ≤ a * J ∧
  ∃ k₀ cD : ℕ, ∀ k ≥ k₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (P : ι → ι → ℝ) (Γ : SimpleGraph ι),
      SystemData a B D cd nn n lev P Γ →
      ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (R : Ω → Finset (ι × ι)) (A Z : Ω → Finset ι),
        (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ x, prob q (fun ω => x ∈ touchedBy (R ω)) ≤ (n : ℝ) ^ (-M)) ∧
        ∀ ω, q ω ≠ 0 →
          Nonempty (Frame lev (R ω) P) ∧
          (∀ x, (inBall Γ H₀ x (touchedBy (R ω))).card ≤ cD) ∧
          MMarked (R ω) P (A ω) (Z ω) n t J d e c C

/-- Bound for the lost mass, using the mass of `D` for the late visits. -/
lemma mloss_le {P : ι → ι → ℝ} (hP : Stoch P) {D A : Finset ι} {t J : ℕ} {Cx δ e m : ℝ}
    (hC : 0 ≤ Cx) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hm : 0 ≤ m)
    (sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ u, iterP P j (ind A) u ≤ Cx)
    (mass : ∀ j, t ≤ 2 * j → j ≤ t → ∀ u, iterP P j (ind D) u ≤ m)
    (hD : ∀ u, ∑ y, P u y * ind D y ≤ δ)
    (small : ∀ u, iterP P J (ind A) u ≤ e)
    (clear : ∀ w ∈ D, ∀ i, 1 ≤ i → i < J → iterP P i (ind A) w = 0)
    (v : ι) : loss P D A t v ≤ t * (Cx * δ + e * m) := by
  have h0 := hP.nonneg
  have B1 : 0 ≤ Cx * δ := mul_nonneg hC hδ
  have B2 : 0 ≤ e * m := mul_nonneg he hm
  have each : ∀ i ∈ range (t - 1),
      iterP P (i + 1) (fun w => ind D w * iterP P (t - 1 - i) (ind A) w) v ≤ Cx * δ + e * m := by
    intro i hi
    rw [mem_range] at hi
    set r := t - 1 - i with hr
    rcases le_or_gt t (2 * r) with c | c
    · have b1 : ∀ w, ind D w * iterP P r (ind A) w ≤ Cx * ind D w := fun w => by
        rw [mul_comm Cx]
        exact mul_le_mul_of_nonneg_left (sup r c (by omega) w) (ind_nonneg D w)
      have b2 : ∀ u, iterP P 1 (fun w => ind D w * iterP P r (ind A) w) u ≤ Cx * δ := fun u => by
        calc ∑ w, P u w * (ind D w * iterP P r (ind A) w) ≤ ∑ w, Cx * (P u w * ind D w) :=
              sum_le_sum fun w _ => (mul_le_mul_of_nonneg_left (b1 w) (h0 _ _)).trans_eq (by ring)
          _ = Cx * ∑ w, P u w * ind D w := by rw [mul_sum]
          _ ≤ Cx * δ := mul_le_mul_of_nonneg_left (hD u) hC
      rw [iter_add _ 1 i v]
      exact (iter_le hP b2 i v).trans (le_add_of_nonneg_right B2)
    · have b : ∀ w, ind D w * iterP P r (ind A) w ≤ e * ind D w := by
        intro w
        by_cases hw : w ∈ D
        · rw [show ind D w = 1 from if_pos hw, one_mul, mul_one]
          rcases lt_or_ge r J with s | s
          · rw [clear w hw r (by omega) s]; exact he
          · rw [show r = (r - J) + J by omega, iter_add]
            exact iter_le hP small _ _
        · rw [show ind D w = 0 from if_neg hw, zero_mul, mul_zero]
      have mono := iterP_scale' (Q := P) (Q' := P) zero_le_one h0 (fun x y => (one_mul (P x y)).symm.le)
        (f := fun w => ind D w * iterP P r (ind A) w)
        (fun w => mul_nonneg (ind_nonneg D w) (iter_nonneg h0 (ind_nonneg A) _ w))
      have le2 : iterP P (i + 1) (fun w => ind D w * iterP P r (ind A) w) v ≤
          e * iterP P (i + 1) (ind D) v := by
        have : ∀ (j : ℕ) (u : ι), iterP P j (fun w => ind D w * iterP P r (ind A) w) u ≤
            e * iterP P j (ind D) u := by
          intro j
          induction j with
          | zero => exact fun u => b u
          | succ j ih =>
            intro u
            change ∑ y, P u y * iterP P j _ y ≤ e * ∑ y, P u y * iterP P j (ind D) y
            rw [mul_sum]
            exact sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (ih y) (h0 _ _)).trans_eq (by ring)
        exact this _ _
      refine (le2.trans (mul_le_mul_of_nonneg_left (mass (i + 1) (by omega) (by omega) v) he)).trans
        (le_add_of_nonneg_left B1)
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t 1) (add_nonneg B1 B2)

/-- Access on one side, at one rank. -/
lemma mside_access {P : ι → ι → ℝ} (hP : Stoch P) {R : Finset (ι × ι)} {A : Finset ι} {n t J : ℕ}
    {d g c C b δ eb : ℝ} {m : ℕ} (H : MSide P (touchedBy R) A n t J d g c C) (hA : ∀ a ∈ A, a ∉ entries R)
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m) (hb : 0 ≤ b)
    (norm : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE P S T b)
    (hC : 0 ≤ C * (n : ℝ) ^ (-d)) (hδ : 0 ≤ δ) (hD : ∀ u, ∑ y, P u y * ind (touchedBy R) y ≤ δ)
    (he : b ^ J * (n : ℝ) ^ (g - d) ≤ eb) (hmass : (0 : ℝ) ≤ (n : ℝ) ^ (g - d))
    (v : ι) (hv : v ∉ exits R)
    (small : (t : ℝ) * (C * (n : ℝ) ^ (-d) * δ + eb) ≤ c / 2 * (n : ℝ) ^ (-d)) :
    c / 2 * (n : ℝ) ^ (-d) ≤ iterP (freeW R P) t (ind A) v := by
  have l := mloss_le hP (D := touchedBy R) (A := A) hC hδ (pow_nonneg hb J) hmass H.sup H.mass hD
    (fun u => side_small H.toSide hm hcol hb norm u)
    (fun w hw i h1 h2 => by
      rw [iter_ind]
      exact sum_eq_zero fun a ha => H.clear w hw a ha i h1 h2) v
  have f := free_ge (R := R) hP.nonneg hA (t - 1) v hv
  rw [Nat.sub_add_cancel ht] at f
  have mono : (t : ℝ) * (C * (n : ℝ) ^ (-d) * δ + b ^ J * (n : ℝ) ^ (g - d)) ≤
      (t : ℝ) * (C * (n : ℝ) ^ (-d) * δ + eb) := by gcongr
  have dn := H.dense v
  linarith

/-- **The reduction.** -/
theorem stepNetwork_of_mass (H : StepRoutedMass) : StepNetwork := by
  classical
  intro a B D cd M H₀ ha ha1 hB hD hcd hM
  obtain ⟨d, g, t, J, hd, ht, hat, J1, aJ, k₀, cD, Net⟩ :=
    H a B D cd (M + 1) (max H₀ 1) ha ha1 hB hD hcd (by linarith)
  refine ⟨d, t, hd, ht, hat, k₀, cD, fun k hk => ?_⟩
  obtain ⟨c, C, c0, C0, Net⟩ := Net k hk
  refine ⟨c / 2, C, half_pos c0, C0, fun nn => ?_⟩
  obtain ⟨n₁, Net⟩ := Net nn
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with z | z
    · rw [z, Nat.cast_zero, mul_zero, zero_div] at hat; linarith
    · exact z
  set C' := ⌈D⌉₊ * J with hC'
  -- the losses tend to zero
  have lim : Tendsto (fun n : ℕ => (t : ℝ) * (C * ((cD : ℝ) * (cd * (n : ℝ) ^ (-a))) + cd ^ J * (n : ℝ) ^ (-(1 : ℝ))))
      atTop (𝓝 ((t : ℝ) * (C * ((cD : ℝ) * (cd * 0)) + cd ^ J * 0))) := by
    have la : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
    have l1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
    exact ((((la.const_mul cd).const_mul (cD : ℝ)).const_mul C).add (l1.const_mul (cd ^ J))).const_mul (t : ℝ)
  simp only [mul_zero, add_zero] at lim
  have ev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ 2 ≤ n ∧ nn 0 ≤ n ∧ nn C' ≤ n ∧
      (t : ℝ) * (C * ((cD : ℝ) * (cd * (n : ℝ) ^ (-a))) + cd ^ J * (n : ℝ) ^ (-(1 : ℝ))) ≤ c / 2 := by
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop 2, eventually_ge_atTop (nn 0),
      eventually_ge_atTop (nn C'), lim.eventually_le_const (half_pos c0)] with n a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn ι _ _ lev P Γ Sd => ?_⟩
  obtain ⟨m1, n2, -, nnC, small⟩ := hn₀ n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨Ω, fΩ, q, R, A, Z, q0, q1, qx, Q⟩ := Net n m1 ι lev P Γ Sd
  obtain ⟨q', q'0, q'1, q'x, Q'⟩ := condition_card q0 q1 (fun ω => touchedBy (R ω)) n2 qx
  refine ⟨Ω, fΩ, q', R, A, Z, q'0, q'1, q'x, fun ω hω => ?_⟩
  obtain ⟨hq, hcard⟩ := Q' ω hω
  obtain ⟨⟨F⟩, hball, Mk⟩ := Q ω hq
  have P0 := Sd.weights.nonneg
  have ball : ∀ (H H' : ℕ), H ≤ H' → ∀ (x : ι), inBall Γ H x (touchedBy (R ω)) ⊆ inBall Γ H' x (touchedBy (R ω)) := by
    intro H H' hH x y hy
    unfold inBall at hy ⊢
    rw [mem_filter] at hy ⊢
    obtain ⟨hyS, w, hw⟩ := hy
    exact ⟨hyS, w, hw.trans hH⟩
  refine ⟨network_of_frame F, hcard, fun x => (card_le_card (ball H₀ _ (le_max_left _ _) x)).trans (hball x), ?_⟩
  -- the constants at rank `n`
  have PS : Stoch P := ⟨P0, fun x => Sd.weights.row x (by simp [exits])⟩
  have TS : Stoch (fun x y => P y x) := ⟨fun x y => P0 y x, fun y => Sd.weights.col y (by simp [entries])⟩
  set m := ⌊(n : ℝ) ^ D⌋₊ with hm
  have nD : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow n1 (by linarith)
  have m1' : 1 ≤ m := Nat.le_floor (by simpa using nD)
  have col : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m := fun y => Nat.le_floor (Sd.dispersed.col_deg y)
  have row : ∀ x, (univ.filter fun y => P x y ≠ 0).card ≤ m := fun x => Nat.le_floor (Sd.dispersed.row_deg x)
  set b := cd * (n : ℝ) ^ (-a) with hb
  have b0 : 0 ≤ b := mul_nonneg hcd.le (Real.rpow_nonneg n0.le _)
  have mJ : ((m ^ J : ℕ) : ℝ) ≤ (n : ℝ) ^ C' := by
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ ⌈D⌉₊ := by
      refine (Nat.floor_le (by linarith)).trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil D)
    rw [hC', pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 J
  have norm : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE P S T b := fun S T hS hT =>
    Sd.dispersed.localNorm C' nnC S T ((Nat.cast_le.2 hS).trans mJ) ((Nat.cast_le.2 hT).trans mJ)
  have normT : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE (fun x y => P y x) S T b := by
    intro S T hS hT f g
    have h := norm T S hT hS g f
    have e : ∑ x ∈ S, ∑ y ∈ T, P y x * f x * g y = ∑ y ∈ T, ∑ x ∈ S, P y x * g y * f x := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    exact h.trans_eq (by ring)
  have entry : ∀ x y, P x y ≤ b := by
    intro x y
    have mm : m ^ 1 ≤ m ^ J := Nat.pow_le_pow_right m1' J1
    have h := entry_pow (P := P) (J := 1) m1' col b0 (fun S T hS hT => norm S T (hS.trans mm) (hT.trans mm)) y x
    have e : iterP P 1 (ind {y}) x = P x y := by
      change ∑ z, P x z * ind {y} z = P x y
      simp [ind]
    rwa [e, pow_one] at h
  set δ := (cD : ℝ) * b with hδ
  have δ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) b0
  -- mass on the touched points, for a matrix supported on the edges of `Γ`
  have mass : ∀ (U : ι → ι → ℝ), (∀ x y, 0 ≤ U x y) → (∀ x y, U x y ≤ b) →
      (∀ x y, U x y ≠ 0 → x = y ∨ Γ.Adj x y) → ∀ u, ∑ y, U u y * ind (touchedBy (R ω)) y ≤ δ := by
    intro U U0 Ub Us u
    have sub : ∑ y, U u y * ind (touchedBy (R ω)) y =
        ∑ y ∈ inBall Γ (max H₀ 1) u (touchedBy (R ω)), U u y := by
      have e : ∀ y, U u y * ind (touchedBy (R ω)) y = if y ∈ touchedBy (R ω) then U u y else 0 := fun y => by
        unfold ind; split_ifs <;> simp
      simp only [e]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      refine (sum_subset (fun y hy => ?_) fun y hy h => ?_).symm
      · unfold inBall at hy; exact (mem_filter.1 hy).1
      · by_contra c
        refine h ?_
        unfold inBall
        rw [mem_filter]
        refine ⟨hy, ?_⟩
        rcases Us u y c with rfl | adj
        · exact ⟨SimpleGraph.Walk.nil, by simp⟩
        · exact ⟨SimpleGraph.Walk.cons adj SimpleGraph.Walk.nil, by simp⟩
    rw [sub]
    refine (sum_le_card_nsmul _ _ _ fun y _ => Ub u y).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hball u) b0
  set χ := (n : ℝ) ^ (-d) with hχ
  have χ0 : 0 ≤ χ := Real.rpow_nonneg n0.le _
  set e := cd ^ J * (n : ℝ) ^ (-(1 : ℝ)) * χ with he
  have bJ : b ^ J * (n : ℝ) ^ (g - d) ≤ e := by
    rw [hb, mul_pow, he, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcd.le _)
    rw [hχ, ← Real.rpow_add n0, ← Real.rpow_mul_natCast n0.le, ← Real.rpow_add n0]
    refine Real.rpow_le_rpow_of_exponent_le n1 ?_
    linarith
  have lossSmall : (t : ℝ) * (C * χ * δ + e) ≤ c / 2 * χ := by
    have e' : (t : ℝ) * (C * χ * δ + e) =
        (t : ℝ) * (C * ((cD : ℝ) * (cd * (n : ℝ) ^ (-a))) + cd ^ J * (n : ℝ) ^ (-(1 : ℝ))) * χ := by
      rw [hδ, hb, he]; ring
    rw [e']
    exact mul_le_mul_of_nonneg_right small χ0
  have Cχ : 0 ≤ C * χ := mul_nonneg C0.le χ0
  refine
    { subA := Mk.subA
      subZ := Mk.subZ
      accA := fun v hv => ?_
      accZ := fun v hv => ?_
      accsup := fun j h1 h2 v => ⟨?_, ?_⟩ }
  · exact mside_access PS Mk.sideA Mk.offA t1 m1' col b0 norm Cχ δ0
      (mass P P0 entry Sd.contains) bJ (Real.rpow_nonneg n0.le _) v hv lossSmall
  · have off : ∀ z ∈ Z ω, z ∉ entries ((R ω).image Prod.swap) := by
      rw [entries_swap]; exact Mk.offZ
    have touched : touchedBy ((R ω).image Prod.swap) = touchedBy (R ω) := by
      unfold touchedBy; rw [exits_swap, entries_swap, union_comm]
    have mT := mass (fun x y => P y x) (fun x y => P0 y x) (fun x y => entry y x) fun x y h =>
      (Sd.contains y x h).imp Eq.symm fun a => a.symm
    have h := mside_access TS (R := (R ω).image Prod.swap) (by rw [touched]; exact Mk.sideZ) off t1 m1' row b0
      normT Cχ δ0 (by rw [touched]; exact mT) bJ (Real.rpow_nonneg n0.le _) v (by rw [exits_swap]; exact hv)
      lossSmall
    rw [freeW_swap] at h
    exact h
  · exact (free_le P0 (R ω) (A ω) j v).trans (Mk.sideA.sup j h1 h2 v)
  · have h := free_le (P := fun x y => P y x) (fun x y => P0 y x) ((R ω).image Prod.swap) (Z ω) j v
    rw [freeW_swap] at h
    exact h.trans (Mk.sideZ.sup j h1 h2 v)

/-- Hence the assembly step, from the routed network. -/
theorem stepSystemAssembly_of_mass (H : StepRoutedMass) : StepSystemAssembly :=
  stepSystemAssembly_of_network (stepNetwork_of_mass H)

end Realization.Routing
