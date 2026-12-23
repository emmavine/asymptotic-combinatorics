module

public import ArcMarginals.Realization.SlicingEstimates.Energy

@[expose] public section

/-!
# Balanced slicing without losing the gap
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology Matrix ArcMarginals Realization.Witness

lemma exp_tail {t V x : ℝ} (V0 : 0 < V) (h : x * V ≤ 2 * t ^ 2) :
    2 * Real.exp (-2 * t ^ 2 / V) ≤ 2 * Real.exp (-x) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  rw [div_le_iff₀ V0]
  linarith

/-- A large power of the base beats the exponential of the number of places. -/
lemma huge {n : ℝ} (hn : 8 ≤ n) {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (c0 : 0 ≤ c)
    (hc : c ≤ Real.exp n) : c * Real.exp (n ^ m) * Real.exp (-n ^ (m + 2)) ≤ Real.exp (-n) := by
  have n1 : (1 : ℝ) ≤ n := by linarith
  have h1 : n ≤ n ^ m := le_self_pow₀ n1 (by omega)
  have h2 : n ^ m + 2 * n ≤ n ^ (m + 2) := by
    rw [pow_add]
    have a : 0 ≤ n ^ m := by positivity
    have b : 64 ≤ n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left b a
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

set_option maxHeartbeats 2000000 in
theorem slicingEstimates : SlicingEstimates := by
  intro a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
  set EB : ℕ := ⌈B⌉₊ with hEB
  set ED : ℕ := ⌈D⌉₊ + 1 with hED
  have BEB : B ≤ (EB : ℝ) := Nat.le_ceil B
  set L0 : ℝ := B + 2 * D + 3 with hL0
  set J : ℕ := ⌈(4 * L0 + 4) / a⌉₊ with hJ
  set Nq : ℕ := 3 * ED + 9 with hNq
  set J1 : ℕ := ⌈2 * (2 * (Nq : ℝ) + EB + 2) / a⌉₊ with hJ1
  set X : ℕ := ED * (J + 1) + ED + EB + 5 with hX
  set J2 : ℕ := ⌈2 * (X : ℝ) / a⌉₊ with hJ2
  set Y : ℕ := ED * (J + 1) + 3 with hY
  have aJ : 4 * L0 + 4 ≤ a * J := by
    have := (div_le_iff₀ ha).1 (Nat.le_ceil ((4 * L0 + 4) / a))
    rw [← hJ] at this
    linarith
  have aJ1 : 2 * (2 * (Nq : ℝ) + EB + 2) ≤ a * J1 := by
    have := (div_le_iff₀ ha).1 (Nat.le_ceil (2 * (2 * (Nq : ℝ) + EB + 2) / a))
    rw [← hJ1] at this
    linarith
  have aJ2 : 2 * (X : ℝ) ≤ a * J2 := by
    have := (div_le_iff₀ ha).1 (Nat.le_ceil (2 * (X : ℝ) / a))
    rw [← hJ2] at this
    linarith
  -- the threshold for the total variation
  have tv : ∀ e L : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      4 * ((n : ℝ) ^ Y * (2 * Real.exp (-(n : ℝ) ^ (a / 8)))) * (n : ℝ) ^ e
        + ((k : ℝ) + 1) * Real.exp (-(n : ℝ)) ≤ (n : ℝ) ^ (-L) := by
    intro e L
    refine eventually_atTop.1 ?_
    filter_upwards [ev_exp 16 ((Y : ℝ) + e + L) (show (0 : ℝ) < a / 8 by linarith),
      ev_exp (2 * ((k : ℝ) + 1)) L one_pos, eventually_ge_atTop 1] with n h1 h2 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have nL : (n : ℝ) ^ (-L) * (n : ℝ) ^ L = 1 := by
      rw [← Real.rpow_add n0, neg_add_cancel, Real.rpow_zero]
    have LL : (0 : ℝ) < (n : ℝ) ^ L := Real.rpow_pos_of_pos n0 _
    refine le_of_mul_le_mul_right ?_ LL
    rw [nL]
    rw [Real.rpow_add n0, Real.rpow_add n0, Real.rpow_natCast] at h1
    rw [Real.rpow_one] at h2
    nlinarith [h1, h2]
  choose nv hnv using tv
  -- the thresholds
  have ev : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ k ≤ n ∧ nn (ED * 1) ≤ n ∧ nn (ED * J) ≤ n ∧
      nn (ED * J1) ≤ n ∧ nn (ED * J2) ≤ n ∧
      cd * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(7 * a / 8)) ∧
      Real.log n ^ C ≤ (n : ℝ) ^ (a / 16) ∧
      4 / p * (n : ℝ) ^ (-a / 4) ≤ (n : ℝ) ^ (0 : ℝ) ∧
      (1 / p ^ 2) * (n : ℝ) ^ (-(11 * a / 16)) ≤ (n : ℝ) ^ (-(a / 2)) ∧
      (4 * (4 / p) ^ (2 * J) / p ^ 2) * (n : ℝ) ^ (a / 8 + a / 16 - 7 * a / 8 * J)
        ≤ (n : ℝ) ^ (-(2 * L0)) ∧
      (8 * (4 / p) ^ (2 * J1)) * (n : ℝ) ^ (B - 7 * a / 8 * J1) ≤ (n : ℝ) ^ (-(2 * (Nq : ℝ))) ∧
      (1024 / p ^ 3) * (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (0 : ℝ) ∧
      (1024 / p ^ 3) * (n : ℝ) ^ (a / 16 - 7 * a / 8) ≤ (n : ℝ) ^ (0 : ℝ) ∧
      (8192 * (4 / p) ^ (2 * J2) / p ^ 3) * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (0 : ℝ) ∧
      32 * (n : ℝ) ^ (((ED * (J + 1) : ℕ) : ℝ) + Y) * Real.exp (-(n : ℝ) ^ (a / 8)) ≤ 1 ∧
      32 * (n : ℝ) ^ ((Y : ℝ) + (B + 1)) * Real.exp (-(n : ℝ) ^ (a / 8)) ≤ 1 ∧
      (8 : ℝ) * (n : ℝ) ^ (((2 * ED + 3 : ℕ) : ℝ)) * Real.exp (-(n : ℝ) ^ (1 : ℝ)) ≤ 1 ∧
      4 * (n : ℝ) ^ (2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 : ℝ)) ≤ 1 := by
    have e8 : (0 : ℝ) < a / 8 := by linarith
    have c1 : (-a : ℝ) < -(7 * a / 8) := by linarith
    have c2 : (-a / 4 : ℝ) < 0 := by linarith
    have c3 : (-(11 * a / 16) : ℝ) < -(a / 2) := by linarith
    have c4 : a / 8 + a / 16 - 7 * a / 8 * J < -(2 * L0) := by
      have : 0 ≤ L0 := by rw [hL0]; linarith
      linarith
    have c5 : B - 7 * a / 8 * J1 < -(2 * (Nq : ℝ)) := by
      have : (0 : ℝ) ≤ Nq := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ EB := Nat.cast_nonneg _
      linarith
    have c6 : (-(2 : ℝ)) < 0 := by norm_num
    have c7 : a / 16 - 7 * a / 8 < 0 := by linarith
    have c8 : (-(1 : ℝ)) < 0 := by norm_num
    filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop k, eventually_ge_atTop (nn (ED * 1)),
      eventually_ge_atTop (nn (ED * J)), eventually_ge_atTop (nn (ED * J1)),
      eventually_ge_atTop (nn (ED * J2)), ev_rpow cd c1, ev_log C (show (0 : ℝ) < a / 16 by linarith),
      ev_rpow (4 / p) c2, ev_rpow (1 / p ^ 2) c3, ev_rpow (4 * (4 / p) ^ (2 * J) / p ^ 2) c4,
      ev_rpow (8 * (4 / p) ^ (2 * J1)) c5, ev_rpow (1024 / p ^ 3) c6, ev_rpow (1024 / p ^ 3) c7,
      ev_rpow (8192 * (4 / p) ^ (2 * J2) / p ^ 3) c8, ev_exp 32 (((ED * (J + 1) : ℕ) : ℝ) + Y) e8,
      ev_exp 32 ((Y : ℝ) + (B + 1)) e8, ev_exp 8 (((2 * ED + 3 : ℕ) : ℝ)) one_pos,
      ev_exp 4 2 one_pos] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨1, zero_le_one, J, fun n => 2 / (n : ℝ), tendsto_const_div_atTop_nhds_zero_nat 2, nv, n₀,
    fun n hn => ?_⟩
  intro α β _ _ _ _ W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  classical
  -- degenerate cases
  by_cases deg : k = 0 ∨ IsEmpty α
  · set Te : Tests (coloured P) :=
      { T := Empty
        vars := fun t => t.elim
        fails := fun t _ => t.elim
        local_ := fun t => t.elim } with hTe
    haveI : IsEmpty Te.T := by rw [hTe]; infer_instance
    refine ⟨Te, 1, 0, 0, 0, fun _ => True, ∅, one_pos, le_rfl, one_pos, one_pos,
      fun t => isEmptyElim t, fun i => ?_, fun t => isEmptyElim t, by simp, ?_, ?_,
      fun t => isEmptyElim t, ?_, ?_⟩
    · rw [eq_empty_of_isEmpty (univ : Finset Te.T)]
      simp
    · intro Jt _
      unfold prob
      exact le_of_eq (sum_eq_zero fun o _ => if_neg (not_not_intro trivial))
    · intro x y T _ _ _ j
      rcases deg with h | h
      · subst h; exact j.elim0
      have hα : Fintype.card α = 0 := Fintype.card_eq_zero
      haveI : IsEmpty β := Fintype.card_eq_zero_iff.1 ((card_eq_of_bistochastic hW).trans hα)
      refine ⟨fun u => isEmptyElim u, fun g _ => ?_, fun _ => true, fun _ u => isEmptyElim u,
        fun _ u => isEmptyElim u, fun _ u => isEmptyElim u⟩
      have z : ∀ ξ : α ⊕ β → ℝ, Qf (placeWalk W) ξ g = 0 := fun ξ => by
        unfold Qf
        rw [Fintype.sum_empty, zero_div]
      rw [z, z, mul_zero, mul_zero, Fintype.sum_empty]
      exact ⟨le_rfl, le_rfl⟩
    · have : (0 : ℝ) ≤ 2 / (n : ℝ) * (k * (Fintype.card α + Fintype.card β)) := by positivity
      simpa using this
    · intro e L _
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-L)
      simpa using this
  -- main case
  obtain ⟨k0, hα⟩ := not_or.1 deg
  rw [not_isEmpty_iff] at hα
  obtain ⟨h8, hkn, hn1, hnJ, hnJ1, hnJ2, ecd, elog, etp, eV1, eV3, eκ, eχ, egb, eret, esmall,
    eδ, esamp, eexp⟩ := hn₀ n hn
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have rp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => Real.rpow_pos_of_pos n0 x
  set θ : ℝ := 2 * Real.exp (-(n : ℝ) ^ (a / 8)) with hθ
  have θ0 : 0 ≤ θ := by positivity
  -- degrees
  set d0 : ℕ := ⌊(n : ℝ) ^ D⌋₊ with hd0
  have DED : (n : ℝ) ^ D + 1 ≤ (n : ℝ) ^ ED := by
    have h1 : (n : ℝ) ^ D ≤ (n : ℝ) ^ (⌈D⌉₊) := by
      rw [← Real.rpow_natCast (n : ℝ) ⌈D⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil D)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (⌈D⌉₊) := one_le_pow₀ n1
    rw [hED, pow_succ]
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ n by linarith)
      (pow_nonneg n0.le ⌈D⌉₊)
    linarith
  have d0n : d0 + 1 ≤ n ^ ED := by
    have h1 : (d0 : ℝ) ≤ (n : ℝ) ^ D := Nat.floor_le (rp D).le
    have : (d0 : ℝ) + 1 ≤ (n : ℝ) ^ ED := by linarith
    exact_mod_cast this
  have hdeg0 : ∀ u : α ⊕ β, (univ.filter fun v => placeWalk W u v ≠ 0).card ≤ d0 := by
    intro u
    refine Nat.le_floor ?_
    rcases u with x | y
    · have sub : (univ.filter fun v => placeWalk W (Sum.inl x) v ≠ 0)
          ⊆ (univ.filter fun y => W x y ≠ 0).image Sum.inr := by
        intro v hv
        rcases v with x' | y'
        · exact absurd rfl (mem_filter.1 hv).2
        · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩)
      exact le_trans (by exact_mod_cast (card_le_card sub).trans card_image_le) (hdisp.row_deg x)
    · have sub : (univ.filter fun v => placeWalk W (Sum.inr y) v ≠ 0)
          ⊆ (univ.filter fun x => W x y ≠ 0).image Sum.inl := by
        intro v hv
        rcases v with x' | y'
        · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩)
        · exact absurd rfl (mem_filter.1 hv).2
      exact le_trans (by exact_mod_cast (card_le_card sub).trans card_image_le) (hdisp.col_deg y)
  have hnear : ∀ u : α ⊕ β, (near W u).card ≤ n ^ ED := by
    intro u
    have sub : near W u ⊆ insert u (univ.filter fun v => placeWalk W u v ≠ 0) := by
      intro v hv
      by_cases c : u = v
      · exact mem_insert.2 (Or.inl c.symm)
      refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have := (mem_filter.1 hv).2
      rwa [Matrix.add_apply, Matrix.one_apply_ne c, zero_add] at this
    exact ((card_le_card sub).trans (card_insert_le _ _)).trans
      (le_trans (by have := hdeg0 u; omega) d0n)
  -- entries of the powers
  have entry : ∀ j : ℕ, nn (ED * j) ≤ n → ∀ u v : α ⊕ β,
      (Mw W ^ j) u v ≤ (n : ℝ) ^ (-(7 * a / 8) * j) := by
    intro j hj u v
    have loc : ∀ (S : Finset α) (T : Finset β), S.card ≤ (n ^ ED) ^ j → T.card ≤ (n ^ ED) ^ j →
        LocalNormLE W S T ((n : ℝ) ^ (-(7 * a / 8))) := by
      intro S T hS hT f g
      rw [← pow_mul] at hS hT
      have h := hdisp.localNorm (ED * j) hj S T (by exact_mod_cast hS) (by exact_mod_cast hT) f g
      refine h.trans ?_
      have := pow_le_pow_left₀ (mul_nonneg hcd.le (rp _).le) ecd 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this
        (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
    have h := Mpow_entry hW hnear (Nat.one_le_pow _ _ (by omega)) (rp (-(7 * a / 8))).le loc u v
    rwa [← Real.rpow_natCast ((n : ℝ) ^ (-(7 * a / 8))) j, ← Real.rpow_mul n0.le] at h
  have hb : ∀ u v : α ⊕ β, placeWalk W u v ≤ (n : ℝ) ^ (-(7 * a / 8)) := by
    intro u v
    have := entry 1 hn1 u v
    rwa [pow_one, Nat.cast_one, mul_one] at this
  -- groups
  set g : ℝ := (n : ℝ) ^ (a / 16) with hg
  have g0 : 0 < g := rp _
  have hgr : ∀ i, ((univ.filter fun z => grp z = i).card : ℝ) ≤ g := fun i => (hgrp i).trans elog
  set gg : ℕ := ⌊g⌋₊ with hgg
  have ggr : (gg : ℝ) ≤ g := Nat.floor_le g0.le
  have gg0 : 0 < gg := Nat.floor_pos.2 (Real.one_le_rpow n1 (by linarith))
  have hgr' : ∀ i, (univ.filter fun z => grp z = i).card ≤ gg := fun i => Nat.le_floor (hgr i)
  have ggn : gg ≤ n := by
    have : g ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    rw [Real.rpow_one] at this
    exact_mod_cast ggr.trans this
  have hedge' : ∀ u v : α ⊕ β, placeWalk W u v ≠ 0 → grp u ≠ grp v := by
    intro u v h
    rcases u with x | y <;> rcases v with x' | y'
    · exact absurd rfl h
    · exact hedge x y' h
    · exact (hedge x' y h).symm
    · exact absurd rfl h
  -- the gap
  set l : ℝ := (n : ℝ) ^ (-B) / 2 with hl
  have l0 : 0 < l := div_pos (rp _) zero_lt_two
  have hgapP : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h := by
    intro h
    obtain ⟨m, hm⟩ := hgap (fun x => h (Sum.inl x)) (fun y => h (Sum.inr y))
    refine ⟨m, ?_⟩
    unfold Q1
    rw [Qf_placeWalk, Fintype.sum_sum_type]
    simpa only [Pi.one_apply, mul_one] using hm
  -- the tests
  set τ : ℝ := (n : ℝ) ^ (-L0) with hτ
  set t0 : ℝ := (n : ℝ) ^ (-a / 4) with ht0
  set Te : Tests (coloured P) := theTests hW grp act hdet p t0 τ J with hTe
  set s : ℕ := (n ^ ED) ^ (J + 1) with hs
  set Δ : ℕ := n ^ Y with hΔ
  have s0 : 0 < s := pow_pos (pow_pos (by omega) _) _
  set G : ℝ := (Δ : ℝ) * θ with hG
  have G0 : 0 ≤ G := mul_nonneg (Nat.cast_nonneg _) θ0
  have Gn : G = (n : ℝ) ^ Y * θ := by rw [hG, hΔ, Nat.cast_pow]
  have Gsmall : 16 * G ≤ (n : ℝ) ^ (-(B + 1)) := by
    have e : (n : ℝ) ^ (-(B + 1)) * (n : ℝ) ^ (B + 1) = 1 := by
      rw [← Real.rpow_add n0, neg_add_cancel, Real.rpow_zero]
    refine le_of_mul_le_mul_right ?_ (rp (B + 1))
    rw [e]
    rw [Real.rpow_add n0, Real.rpow_natCast] at eδ
    rw [Gn, hθ]
    linarith
  have Gn1 : 2 * G ≤ 1 / (n : ℝ) := by
    have : (n : ℝ) ^ (-(B + 1)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    rw [Real.rpow_neg_one, inv_eq_one_div] at this
    linarith
  set η : ℝ := ((k : ℝ) + 1) * Real.exp (-(n : ℝ)) with hη
  have η0 : 0 ≤ η := by positivity
  have ηn : 2 * η ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ n0]
    rw [Real.rpow_one] at eexp
    have e2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
    rw [e2] at eexp
    have kn : (k : ℝ) + 1 ≤ 2 * n := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    have := mul_le_mul_of_nonneg_right kn (mul_nonneg (Real.exp_pos (-(n : ℝ))).le n0.le)
    rw [hη]
    nlinarith [this, eexp]
  have ηhalf : η ≤ 1 / 2 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact n1
    linarith
  have vars_card : ∀ t : Te.T, (Te.vars t).card ≤ s := fun t =>
    card_image_le.trans (ball_card (J + 1) hnear _)
  have hdegT : ∀ i : P.ι, (@Finset.filter Te.T (fun t => i ∈ Te.vars t) (Classical.decPred _)
      univ).card ≤ Δ := by
    intro i
    set V : Finset (α ⊕ β) := (univ.filter fun z => grp z = i).biUnion (ball W (J + 1)) with hV
    have sub : (@Finset.filter Te.T (fun t => i ∈ Te.vars t) (Classical.decPred _) univ)
        ⊆ ((univ : Finset (Fin 4)) ×ˢ (univ : Finset (Fin k)) ×ˢ (univ : Finset Bool) ×ˢ V :
          Finset (Fin 4 × Fin k × Bool × (α ⊕ β))) := by
      intro t ht
      obtain ⟨z, hz, ez⟩ := mem_image.1 (mem_filter.1 ht).2
      have : t.2.2.2 ∈ V := mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, ez⟩, (ball_symm _ _ _).1 hz⟩
      exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _,
        mem_product.2 ⟨mem_univ _, this⟩⟩⟩
    have Vc : V.card ≤ n * s := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ s fun z _ =>
        ball_card (J + 1) hnear z).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((hgr' i).trans ggn)
    refine (card_le_card sub).trans ?_
    erw [card_product, card_product, card_product]
    rw [card_univ, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool]
    have e : Δ = n * (n * (n * s)) := by
      rw [hΔ, hs, ← pow_mul, hY, pow_succ, pow_succ, pow_succ]; ring
    rw [e]
    calc 4 * (k * (2 * V.card)) = 8 * (k * V.card) := by ring
      _ ≤ n * (n * (n * s)) := Nat.mul_le_mul h8 (Nat.mul_le_mul hkn Vc)
  have small : 16 * (s : ℝ) * ((Δ : ℝ) * θ) ≤ 1 := by
    rw [← hG, Gn, hθ]
    rw [Real.rpow_add n0, Real.rpow_natCast, Real.rpow_natCast] at esmall
    have : (s : ℝ) = (n : ℝ) ^ (ED * (J + 1)) := by rw [hs, ← pow_mul, Nat.cast_pow]
    rw [this]
    linarith
  have θ1 : θ < 1 := by
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast s0
    have D1 : (1 : ℝ) ≤ Δ := by
      have : 0 < Δ := pow_pos (by omega) _
      exact_mod_cast this
    have h1 : θ ≤ (Δ : ℝ) * θ := le_mul_of_one_le_left θ0 D1
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ 16 * s by linarith)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ) θ0)
    linarith
  have fails : ∀ t : Te.T, (coloured P).prob (Te.fails t) ≤ θ := by
    rintro ⟨kind, j, i, v⟩
    set b : ℝ := (n : ℝ) ^ (-(7 * a / 8)) with hbdef
    set e : ℝ := (n : ℝ) ^ (-(7 * a / 8) * J) with hedef
    have b0 : 0 < b := rp _
    have e0 : 0 < e := rp _
    have pp : (0 : ℝ) < 4 / p := by positivity
    set V1 : ℝ := g * (b / p) * (1 / p) with hV1
    set V3 : ℝ := g * (2 * ((4 / p) ^ J * e) / p) * (2 * (4 / p) ^ J / p) with hV3
    have V10 : 0 < V1 := by positivity
    have V30 : 0 < V3 := by positivity
    have t00 : 0 ≤ t0 := (rp _).le
    have tp : t0 ≤ p / 4 := by
      rw [Real.rpow_zero] at etp
      have := mul_le_mul_of_nonneg_left etp (show (0 : ℝ) ≤ p / 4 by positivity)
      have c : p / 4 * (4 / p * t0) = t0 := by field_simp
      rw [c, mul_one] at this
      exact this
    have sq0 : ∀ x : ℝ, ((n : ℝ) ^ x) ^ 2 = (n : ℝ) ^ (2 * x) := by
      intro x
      rw [← Real.rpow_natCast ((n : ℝ) ^ x) 2, ← Real.rpow_mul n0.le]
      congr 1; push_cast; ring
    refine tests_fail hW grp act hdet hp hp1 hprob hedge' (g := g) (b := b) (e := e) (V1 := V1)
      (V3 := V3) g0 hgr b0 hb e0 (entry J hnJ) le_rfl V10 le_rfl V30 t00 (rp _).le tp ?_ ?_
      j kind i v
    · refine exp_tail V10 ?_
      have c : (n : ℝ) ^ (a / 8) * V1 = 1 / p ^ 2 * (n : ℝ) ^ (-(11 * a / 16)) := by
        have r : (n : ℝ) ^ (-(11 * a / 16))
            = (n : ℝ) ^ (a / 8) * ((n : ℝ) ^ (a / 16) * (n : ℝ) ^ (-(7 * a / 8))) := by
          rw [← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; ring
        rw [r, hV1, hg, hbdef]; field_simp
      have d : (n : ℝ) ^ (-(a / 2)) = t0 ^ 2 := by
        rw [ht0, sq0]; congr 1; ring
      rw [c]
      rw [d] at eV1
      linarith [sq_nonneg t0]
    · refine exp_tail V30 ?_
      have c : (n : ℝ) ^ (a / 8) * V3
          = 4 * (4 / p) ^ (2 * J) / p ^ 2 * (n : ℝ) ^ (a / 8 + a / 16 - 7 * a / 8 * J) := by
        have r : (n : ℝ) ^ (a / 8 + a / 16 - 7 * a / 8 * J)
            = (n : ℝ) ^ (a / 8) * ((n : ℝ) ^ (a / 16) * e) := by
          rw [hedef, ← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; ring
        rw [r, hV3, hg, two_mul J, pow_add]; ring
      have d : (n : ℝ) ^ (-(2 * L0)) = τ ^ 2 := by
        rw [hτ, sq0]; congr 1; ring
      rw [c]
      rw [d] at eV3
      linarith [sq_nonneg τ]
  -- the global event
  set δ : ℝ := (n : ℝ) ^ (-(B + 1)) with hδ
  set τT : Finset P.ι → α ⊕ β → ℝ := fun T z => if grp z ∈ T then 1 else 0 with hτT
  set Ev : (coloured P).Outcome × (coloured P).Outcome × Finset P.ι → Prop := fun o =>
    (∀ j, Sample W p (xi act j (uncolour o.1))) ∧
    (∀ v, ((Mw W ^ J2) *ᵥ τT o.2.2) v ≤ δ) ∧
    (∀ i ∉ o.2.2, o.2.1 i = o.1 i) with hEv
  -- size of the block
  have cardN : (Fintype.card (α ⊕ β) : ℝ) ≤ 2 * Real.exp ((n : ℝ) ^ ED) := by
    have hc : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ ED) := by
      have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
      rw [← Real.log_le_iff_le_exp pos]
      exact hsize.trans (by linarith)
    rw [Fintype.card_sum, card_eq_of_bistochastic hW, Nat.cast_add]
    linarith
  have ED1 : 1 ≤ ED := by omega
  have exp2 : ∀ c : ℝ, 0 ≤ c → c ≤ Real.exp n → ∀ Z : ℝ, Z ≤ c * Real.exp ((n : ℝ) ^ ED)
      * Real.exp (-(n : ℝ) ^ (ED + 2)) → Z ≤ Real.exp (-(n : ℝ)) :=
    fun c c0 hc Z hZ => hZ.trans (huge nR ED1 c0 hc)
  -- sampling
  have sampling : ∀ j : Fin k, P.prob (fun x => ¬ Sample W p (xi act j x)) ≤ Real.exp (-(n : ℝ)) := by
    intro j
    set e : ℝ := (n : ℝ) ^ (-(7 * a / 8) * J1) with hedef
    set κ : ℝ := 4 * e * ((p / 4)⁻¹ ^ J1) ^ 2 / l with hκ
    set t : ℝ := ((n : ℝ) ^ (2 * ED + 5))⁻¹ with ht
    set q : ℕ := n ^ Nq with hq
    have t0' : 0 < t := inv_pos.2 (pow_pos n0 _)
    have t1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ n1)
    have q2 : 2 ≤ q := by
      have : n ^ 1 ≤ n ^ Nq := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at this
      omega
    set χ : ℕ := 2 * gg * (d0 + 1) ^ 2 + 1 with hχ
    have χn : χ ≤ n ^ (2 * ED + 3) := by
      have h1 : (d0 + 1) ^ 2 ≤ (n ^ ED) ^ 2 := Nat.pow_le_pow_left d0n 2
      have h2 : 2 * gg * (d0 + 1) ^ 2 ≤ 2 * n * (n ^ ED) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ggn) h1
      have e1 : n ^ (2 * ED + 3) = n * (n * (n * (n ^ ED) ^ 2)) := by
        rw [← pow_mul, pow_succ, pow_succ, pow_succ, mul_comm ED 2]; ring
      have pos : 1 ≤ n * (n ^ ED) ^ 2 :=
        Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (pow_ne_zero _ (pow_ne_zero _ (by omega))))
      have h3 : 3 * (n * (n ^ ED) ^ 2) ≤ n * (n * (n * (n ^ ED) ^ 2)) := by
        rw [← mul_assoc n n]
        exact Nat.mul_le_mul_right _ (le_trans (by omega : 3 ≤ 8 * 8) (Nat.mul_le_mul h8 h8))
      have e2 : 2 * n * (n ^ ED) ^ 2 = 2 * (n * (n ^ ED) ^ 2) := by ring
      rw [e1, hχ]
      omega
    have χnR : (χ : ℝ) ≤ (n : ℝ) ^ (2 * ED + 3) := by exact_mod_cast χn
    have n2 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg n0.le]; exact_mod_cast congrArg Inv.inv (Real.rpow_natCast (n : ℝ) 2)
    have χt : (χ : ℝ) * t ≤ p ^ 3 / 1024 := by
      have h1 : (χ : ℝ) * t ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        refine (mul_le_mul_of_nonneg_right χnR t0'.le).trans_eq ?_
        have e1 : (n : ℝ) ^ (2 * ED + 5) = (n : ℝ) ^ (2 * ED + 3) * (n : ℝ) ^ 2 := by
          rw [← pow_add]
        have ne : (n : ℝ) ^ (2 * ED + 3) ≠ 0 := pow_ne_zero _ n0.ne'
        rw [n2, ht, e1, mul_inv, mul_inv_cancel_left₀ ne]
      rw [Real.rpow_zero] at eχ
      have h2 := mul_le_mul_of_nonneg_left eχ (show (0 : ℝ) ≤ p ^ 3 / 1024 by positivity)
      have c : p ^ 3 / 1024 * (1024 / p ^ 3 * (n : ℝ) ^ (-(2 : ℝ))) = (n : ℝ) ^ (-(2 : ℝ)) := by
        field_simp
      rw [c, mul_one] at h2
      exact h1.trans h2
    have gb : (gg : ℝ) * (n : ℝ) ^ (-(7 * a / 8)) ≤ p ^ 3 / 1024 := by
      have h1 : (gg : ℝ) * (n : ℝ) ^ (-(7 * a / 8)) ≤ (n : ℝ) ^ (a / 16 - 7 * a / 8) := by
        refine (mul_le_mul_of_nonneg_right ggr (rp _).le).trans_eq ?_
        rw [hg, ← Real.rpow_add n0]; congr 1
      rw [Real.rpow_zero] at egb
      have h2 := mul_le_mul_of_nonneg_left egb (show (0 : ℝ) ≤ p ^ 3 / 1024 by positivity)
      have c : p ^ 3 / 1024 * (1024 / p ^ 3 * (n : ℝ) ^ (a / 16 - 7 * a / 8))
          = (n : ℝ) ^ (a / 16 - 7 * a / 8) := by field_simp
      rw [c, mul_one] at h2
      exact h1.trans h2
    have h := sample_fail hW grp act hdet hp hp1 hprob hedge' (l := l) (κ := κ) (t := t)
      (b := (n : ℝ) ^ (-(7 * a / 8))) (q := q) (gg := gg) (d0 := d0) (J := J1) l0 hgapP gg0 hgr'
      hdeg0 hb (rp _).le (e := e) (rp _).le (entry J1 hnJ1) hκ.symm t0'.le q2 χt gb j
    have qR : (q : ℝ) = (n : ℝ) ^ Nq := by rw [hq, Nat.cast_pow]
    have q0 : (0 : ℝ) < q := by rw [qR]; exact pow_pos n0 _
    have κ0 : 0 ≤ κ := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rp _).le) (sq_nonneg _)) l0.le
    have κq : κ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      have c : κ = 8 * (4 / p) ^ (2 * J1) * (n : ℝ) ^ (B - 7 * a / 8 * J1) := by
        have r : (n : ℝ) ^ (B - 7 * a / 8 * J1) = (n : ℝ) ^ B * e := by
          rw [hedef, ← Real.rpow_add n0]; congr 1; ring
        rw [hκ, hl, r, Real.rpow_neg n0.le, inv_div, ← pow_mul, mul_comm J1 2]
        field_simp
        ring
      have d : (n : ℝ) ^ (-(2 * (Nq : ℝ))) = ((q : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg n0.le, qR, ← pow_mul]
        congr 1
        rw [← Real.rpow_natCast, Nat.cast_mul]
        congr 1; push_cast; ring
      rw [c, ← d]; exact eκ
    have qt : (q : ℝ) * t = (n : ℝ) ^ (ED + 4) := by
      have e1 : (n : ℝ) ^ Nq = (n : ℝ) ^ (ED + 4) * (n : ℝ) ^ (2 * ED + 5) := by
        rw [← pow_add]; congr 1; omega
      rw [qR, e1, ht, mul_inv_cancel_right₀ (pow_ne_zero _ n0.ne')]
    have qt8 : 8 ≤ (q : ℝ) * t := by
      rw [qt]; exact nR.trans (le_self_pow₀ n1 (by omega))
    have κ4 : 4 * q * κ ≤ t / 2 := by
      have h1 : 4 * q * κ ≤ 4 / q := by
        refine (mul_le_mul_of_nonneg_left κq (by positivity)).trans_eq ?_
        field_simp
      refine h1.trans ?_
      rw [div_le_iff₀ q0]
      linarith
    have ratio : (1 + 4 * q * κ) / (1 + t) ≤ Real.exp (-(t / 4)) := by
      have h1 : (1 + 4 * q * κ) / (1 + t) ≤ 1 - t / 4 := by
        rw [div_le_iff₀ (by linarith)]
        have : t * t ≤ t := mul_le_of_le_one_left t0'.le t1
        nlinarith
      refine h1.trans ?_
      have := Real.add_one_le_exp (-(t / 4))
      linarith
    have rpow' : ((1 + 4 * q * κ) / (1 + t)) ^ q ≤ Real.exp (-(n : ℝ) ^ (ED + 2)) := by
      refine (pow_le_pow_left₀ (div_nonneg (add_nonneg zero_le_one
        (mul_nonneg (by positivity) κ0)) (by linarith)) ratio q).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 : 4 * (n : ℝ) ^ (ED + 2) ≤ (n : ℝ) ^ (ED + 4) := by
        rw [show ED + 4 = ED + 2 + 2 by omega, pow_add _ (ED + 2), mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (le_trans (show (4 : ℝ) ≤ n by linarith only [nR]) (le_self_pow₀ n1 two_ne_zero))
          (pow_nonneg n0.le _)
      have c : (q : ℝ) * -(t / 4) = -((q : ℝ) * t) / 4 := by ring
      rw [c, qt]
      linarith
    have samp' : 8 * (n : ℝ) ^ (2 * ED + 3) ≤ Real.exp n := by
      rw [Real.rpow_natCast, Real.rpow_one, Real.exp_neg] at esamp
      rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at esamp
    refine exp2 (8 * (n : ℝ) ^ (2 * ED + 3)) (by positivity) samp' _ (h.trans ?_)
    have h1 : 4 * (χ : ℝ) * Fintype.card (α ⊕ β)
        ≤ 8 * (n : ℝ) ^ (2 * ED + 3) * Real.exp ((n : ℝ) ^ ED) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left χnR (by norm_num : (0 : ℝ) ≤ 4)) cardN
        (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact mul_le_mul h1 rpow' (pow_nonneg (div_nonneg (add_nonneg zero_le_one
      (mul_nonneg (by positivity) κ0)) (by linarith)) _) (by positivity)
  have expn : ∀ c : ℝ, c ≤ 8 → c ≤ Real.exp n := by
    intro c hc
    have := Real.add_one_le_exp (n : ℝ)
    linarith
  -- the event is likely
  have likely : ∀ Jt, ResampleLaw (coloured P) Te s G Jt → prob Jt (fun o => ¬ Ev o) ≤ η := by
    intro Jt R
    have p1 : ∑ o, (if ∀ j, Sample W p (xi act j (uncolour o.1)) then 0 else Jt o)
        ≤ (k : ℝ) * Real.exp (-(n : ℝ)) := by
      have e : ∑ o, (if ∀ j, Sample W p (xi act j (uncolour o.1)) then 0 else Jt o)
          = (coloured P).prob (fun ω => ¬ ∀ j, Sample W p (xi act j (uncolour ω))) := by
        unfold FinProd.prob
        have split : ∀ x : (coloured P).Outcome,
            (if ¬ ∀ j, Sample W p (xi act j (uncolour x)) then (coloured P).weight x else 0)
              = ∑ o, if o.1 = x then
                (if ∀ j, Sample W p (xi act j (uncolour o.1)) then 0 else Jt o) else 0 := by
          intro x
          by_cases c : ∀ j, Sample W p (xi act j (uncolour x))
          · rw [if_neg (not_not_intro c)]
            refine (sum_eq_zero fun o _ => ?_).symm
            split_ifs with h1 h2
            · rfl
            · exact absurd (h1 ▸ c) h2
            · rfl
          · rw [if_pos c, ← R.initial x]
            refine sum_congr rfl fun o _ => ?_
            by_cases h1 : o.1 = x
            · rw [if_pos h1, if_pos h1, if_neg (h1.symm ▸ c)]
            · rw [if_neg h1, if_neg h1]
        symm
        refine (sum_congr rfl fun x _ => ?_).trans (sum_comm.trans
          (sum_congr rfl fun o _ => (sum_ite_eq univ o.1 (fun _ => if ∀ j, Sample W p (xi act j (uncolour o.1))
            then (0 : ℝ) else Jt o)).trans (if_pos (mem_univ _))))
        convert split x
      rw [e]
      refine coloured_prob_le (P := P) (fun x _ => ¬ ∀ j, Sample W p (xi act j x)) fun _ => ?_
      refine le_trans (prob_mono' P (B := fun x => ∃ j ∈ (univ : Finset (Fin k)),
        ¬ Sample W p (xi act j x)) fun x h => ?_) ((prob_exists_le P univ _).trans ?_)
      · obtain ⟨j, hj⟩ := not_forall.1 h
        exact ⟨j, mem_univ _, hj⟩
      · refine (sum_le_sum fun j _ => sampling j).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have p2 : ∑ o, (if ∀ v, ((Mw W ^ J2) *ᵥ τT o.2.2) v ≤ δ then 0 else Jt o)
        ≤ Real.exp (-(n : ℝ)) := by
      set e : ℝ := (n : ℝ) ^ (-(7 * a / 8) * J2) with hedef
      have e0 : 0 < e := rp _
      have h := retouch_fail (P := coloured P) hW grp R s0 G0 (J := J2) (g := g) (e := e) (δ := δ)
        g0 e0 (entry J2 hnJ2) hgr Gsmall
      refine h.trans ?_
      have sR : (s : ℝ) = (n : ℝ) ^ (ED * (J + 1)) := by rw [hs, ← pow_mul, Nat.cast_pow]
      have s0R : (0 : ℝ) < s := by exact_mod_cast s0
      have big : (n : ℝ) ^ (ED + 2) * (8 * s * (g * e)) ≤ δ := by
        have c : (n : ℝ) ^ (ED + 2) * (8 * s * (g * e))
            = 8 * (n : ℝ) ^ (((ED + 2 : ℕ) : ℝ) + ((ED * (J + 1) : ℕ) : ℝ) + a / 16
              + -(7 * a / 8) * J2) := by
          rw [Real.rpow_add n0, Real.rpow_add n0, Real.rpow_add n0, Real.rpow_natCast,
            Real.rpow_natCast, sR, hg, hedef]
          ring
        have expo : ((ED + 2 : ℕ) : ℝ) + ((ED * (J + 1) : ℕ) : ℝ) + a / 16 + -(7 * a / 8) * J2
            ≤ -(1 : ℝ) + -(B + 1) := by
          have hXr : (X : ℝ) = ((ED * (J + 1) : ℕ) : ℝ) + ED + EB + 5 := by
            rw [hX]; push_cast; ring
          have X0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
          have r : ((ED + 2 : ℕ) : ℝ) = (ED : ℝ) + 2 := by push_cast; ring
          rw [r]
          linarith
        rw [c]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 expo)
          (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
        rw [Real.rpow_add n0, ← mul_assoc, Real.rpow_neg_one, ← hδ]
        refine mul_le_of_le_one_left (rp _).le ?_
        rw [← div_eq_mul_inv, div_le_one n0]
        exact nR
      have exple : Real.exp (-δ / (8 * s * (g * e))) ≤ Real.exp (-(n : ℝ) ^ (ED + 2)) := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      refine exp2 2 zero_le_two (expn 2 (by norm_num)) _ ?_
      exact mul_le_mul cardN exple (Real.exp_pos _).le (by positivity)
    have split : prob Jt (fun o => ¬ Ev o)
        ≤ ∑ o, (if ∀ j, Sample W p (xi act j (uncolour o.1)) then 0 else Jt o)
          + ∑ o, (if ∀ v, ((Mw W ^ J2) *ᵥ τT o.2.2) v ≤ δ then 0 else Jt o) := by
      unfold prob
      rw [← sum_add_distrib]
      refine sum_le_sum fun o _ => ?_
      have J0 := R.nonneg o
      have nonneg : ∀ (A : Prop) [Decidable A], 0 ≤ if A then (0 : ℝ) else Jt o := fun A _ => by
        split_ifs; exacts [le_rfl, J0]
      by_cases hz : Jt o = 0
      · simp only [hz, ite_self, add_zero, le_refl]
      have agree := (R.supp o hz).2.2
      split_ifs with h1 h2 h3 h3
      all_goals try linarith
      exact absurd ⟨h2, h3, agree⟩ h1
    refine split.trans ((add_le_add p1 p2).trans_eq ?_)
    rw [hη]; ring
  -- good outcomes pass the tests of every copy
  have good : ∀ (x y : (coloured P).Outcome) (T : Finset P.ι), (∀ t, ¬ Te.fails t y) → Ev (x, y, T) →
      ∀ j : Fin k, CopyTests W (activeSet act (uncolour y) j Sum.inl)
        (activeSet act (uncolour y) j Sum.inr) a B D p 1 J n := by
    intro x y T nofail hE j
    obtain ⟨hsamp, hret, agree⟩ := hE
    unfold CopyTests
    rw [xi_ind]
    set col : α ⊕ β → Bool := fun z => (y (grp z)).2 with hcol
    obtain ⟨c1, c3⟩ := of_not_bad (W := W) hW (a := a) (B := B) (D := D) (p := p) (J := J) (n := n)
      (ξ := xi act j (uncolour y)) (fun z => xi01 _ _ _ _) (col := col)
      (fun kind i v => nofail (kind, j, i, v))
    refine ⟨c1, fun g' hg' => ?_, col, c3⟩
    have δ0 : 0 ≤ δ := (rp _).le
    have hsm : 4 * δ * ((p / 4)⁻¹ ^ J2) ^ 2 / l ≤ p ^ 3 / 1024 := by
      have c : 4 * δ * ((p / 4)⁻¹ ^ J2) ^ 2 / l = 8 * (4 / p) ^ (2 * J2) * (n : ℝ) ^ (-(1 : ℝ)) := by
        have r : δ = (n : ℝ) ^ (-B) * (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [hδ, ← Real.rpow_add n0]; congr 1; ring
        have ne : (n : ℝ) ^ (-B) ≠ 0 := (rp _).ne'
        rw [r, hl, inv_div, ← pow_mul, mul_comm J2 2]
        field_simp
        ring
      rw [c]
      rw [Real.rpow_zero] at eret
      have h2 := mul_le_mul_of_nonneg_left eret (show (0 : ℝ) ≤ p ^ 3 / 1024 by positivity)
      have d : p ^ 3 / 1024 * (8192 * (4 / p) ^ (2 * J2) / p ^ 3 * (n : ℝ) ^ (-(1 : ℝ)))
          = 8 * (4 / p) ^ (2 * J2) * (n : ℝ) ^ (-(1 : ℝ)) := by
        field_simp
        ring
      rw [d, mul_one] at h2
      exact h2
    refine repair_energy hW hp hp1 l0 hgapP (J := J2) δ0 hsm (xi act j (uncolour x))
      (xi act j (uncolour y)) (τT T) (fun u => xi01 _ _ _ _) (fun u => xi01 _ _ _ _)
      (fun u => ?_) (fun u hu => ?_) hret (hsamp j) g' hg'
    · simp only [hτT]; split_ifs <;> simp
    · have nm : grp u ∉ T := by
        intro c
        simp only [hτT, if_pos c] at hu
        exact one_ne_zero hu
      have e : uncolour y (grp u) = uncolour x (grp u) := congrArg Prod.fst (agree _ nm)
      unfold xi
      rw [hdet (uncolour y) (uncolour x) j u e]
  -- assembly
  set U : Finset P.ι := univ.image grp with hU
  refine ⟨Te, s, Δ, θ, η, Ev, U, s0, θ0, θ1, by linarith, vars_card, hdegT, fails, small, likely,
    fun x y T _ nofail hE => good x y T nofail hE, fun t => image_subset_image (subset_univ _), ?_, ?_⟩
  · rw [← hG]
    have Uc : (U.card : ℝ) ≤ Fintype.card (α ⊕ β) := by
      exact_mod_cast card_image_le.trans_eq card_univ
    have Nsum : (Fintype.card (α ⊕ β) : ℝ) = Fintype.card α + Fintype.card β := by
      rw [Fintype.card_sum, Nat.cast_add]
    rw [← Nsum]
    set N : ℝ := (Fintype.card (α ⊕ β) : ℝ) with hN
    have N1 : 1 ≤ N := by
      have : 0 < Fintype.card (α ⊕ β) := Fintype.card_pos_iff.2 ⟨Sum.inl hα.some⟩
      show (1 : ℝ) ≤ (Fintype.card (α ⊕ β) : ℝ)
      exact_mod_cast this
    have k1 : (1 : ℝ) ≤ k := by
      have : 0 < k := Nat.pos_of_ne_zero k0
      exact_mod_cast this
    have lg : -(2 * η) ≤ Real.log (1 - η) := by
      have pos : 0 < 1 - η := by linarith
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos)
      have : (1 - η)⁻¹ ≤ 1 + 2 * η := by
        rw [inv_le_iff_one_le_mul₀ pos]
        nlinarith
      linarith
    have m1 : 2 * G * U.card ≤ 1 / (n : ℝ) * N :=
      mul_le_mul Gn1 Uc (Nat.cast_nonneg _) (by positivity)
    have m2 : 1 / (n : ℝ) ≤ 1 / (n : ℝ) * N := le_mul_of_one_le_right (by positivity) N1
    have m3 : 2 / (n : ℝ) * N ≤ 2 / (n : ℝ) * ((k : ℝ) * N) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) k1) (by positivity)
    have m4 : 2 / (n : ℝ) * N = 1 / (n : ℝ) * N + 1 / (n : ℝ) * N := by ring
    linarith
  · intro e L hL
    rw [← hG, Gn]
    exact hnv e L n hL

/-- balanced splitting without losing the gap. -/
theorem stepSlicing : StepSlicing := stepSlicing_of_estimates slicingEstimates

end Realization.Slicing
