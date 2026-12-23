module

public import RuskeySavage.Merging.Connections.FromWalks

@[expose] public section

/-!
# The lemma on disjoint connections

`stepPaths`: the statement `StepPaths` holds. It uses the bridge lemma (`Bridge`), the local lemma and its form for
exponential moments (`Select`), and the dispersion hypotheses of the statement.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset SimpleGraph RuskeySavage Combined Combined.Skel Combined.Mix Filter Topology
open Classical

/-- Thresholds in `n`. -/
lemma path_num (a F E₀ d : ℝ) (H₀ J₁ J₂ t k : ℕ) (ha : 0 < a) (hF : 0 < F) (hE : E₀ = 10 * F + 100)
    (hd : 0 < d) (hJ : H₀ ≤ J₁) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ ∀ L : ℕ, (L : ℝ) ≤ (n : ℝ) ^ F →
      48 * (256 * ((J₂ : ℝ) ^ 2 * (4 * (n : ℝ) ^ (-a)) + (L + 1 : ℝ) ^ 2 *
        ((((8 * n + 9) ^ (2 * H₀) : ℕ) + 1 : ℝ) *
          (4 * (8 * n + 9 : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-(E₀ + 5 * J₁ + 20)))))) ≤ 1 ∧
      (∀ K : ℝ, 0 ≤ K → K ≤ 4 * k * (t + 1) * 2 ^ n →
        K * Real.exp ((4 * (16 * ((L + 1 : ℝ) * ((n : ℝ) ^ 8 * (n : ℝ) ^ (-d)))) -
          (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) / 2) /
            (2 * ((L + 1 : ℝ) * (n : ℝ) ^ (-(5 * d + 200))))) < 1) ∧
      (n : ℝ) ^ 8 * (n : ℝ) ^ (-d) + (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) / 2 ≤
        (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop ha).comp hcast
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hcast
  have t3 : Tendsto (fun n : ℕ => 48 * 256 * ((J₂ : ℝ) ^ 2 * 4) * (n : ℝ) ^ (-a) +
      48 * 256 * (32 * (9 : ℝ) ^ (4 * J₁)) * (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa using (t1.const_mul (48 * 256 * ((J₂ : ℝ) ^ 2 * 4))).add
      (t2.const_mul (48 * 256 * (32 * (9 : ℝ) ^ (4 * J₁))))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (t3.eventually (ge_mem_nhds one_pos))
  refine ⟨n₁ + 4 * k * (t + 1) + 100, fun n hn => ?_⟩
  have h100 : 100 ≤ n := by omega
  have hx : (100 : ℝ) ≤ n := by exact_mod_cast h100
  have hK0 : 4 * (k : ℝ) * (t + 1) ≤ n := by exact_mod_cast (by omega : 4 * k * (t + 1) ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hge : (1 : ℝ) ≤ n := by linarith
  have hp : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hn0 r
  have hadd : ∀ r s : ℝ, (n : ℝ) ^ r * (n : ℝ) ^ s = (n : ℝ) ^ (r + s) := fun r s =>
    (Real.rpow_add hn0 r s).symm
  have hnat : ∀ m : ℕ, (n : ℝ) ^ m = (n : ℝ) ^ (m : ℝ) := fun m => (Real.rpow_natCast _ m).symm
  have hone : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  refine ⟨by omega, fun L hL => ?_⟩
  have hF1 : 1 ≤ (n : ℝ) ^ F := Real.one_le_rpow hge hF.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (L + 1 : ℝ) ≤ 2 * (n : ℝ) ^ F := by linarith
  -- `n^8 ≤ n^(F + 15) / 256`
  have h815 : 512 * (n : ℝ) ^ (F + 8) ≤ (n : ℝ) ^ (F + 15) := by
    have e1 : (n : ℝ) ^ (F + 15) = (n : ℝ) ^ (F + 8) * (n : ℝ) ^ 7 := by
      rw [hnat, hadd]; congr 1; push_cast; ring
    have e2 : (512 : ℝ) ≤ (n : ℝ) ^ 7 := by
      calc (512 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx 7
    rw [e1, mul_comm]; exact mul_le_mul_of_nonneg_left e2 (hp _).le
  refine ⟨?_, fun K hK hK1 => ?_, ?_⟩
  · -- local lemma
    have h9 : (8 * n + 9 : ℝ) ≤ 9 * n := by linarith
    have h90 : (0 : ℝ) ≤ 8 * n + 9 := by linarith
    have h91 : (1 : ℝ) ≤ 9 * n := by linarith
    have hb : (((8 * n + 9) ^ (2 * H₀) : ℕ) + 1 : ℝ) ≤ 2 * (9 * n : ℝ) ^ (2 * J₁) := by
      push_cast
      have e1 : (8 * n + 9 : ℝ) ^ (2 * H₀) ≤ (9 * n : ℝ) ^ (2 * J₁) :=
        (pow_le_pow_left₀ h90 h9 _).trans (pow_le_pow_right₀ h91 (by omega))
      have e2 : (1 : ℝ) ≤ (9 * n : ℝ) ^ (2 * J₁) := one_le_pow₀ h91
      linarith
    have hb2 : (8 * n + 9 : ℝ) ^ (2 * J₁) ≤ (9 * n : ℝ) ^ (2 * J₁) := pow_le_pow_left₀ h90 h9 _
    have e1 : (L + 1 : ℝ) ^ 2 * ((((8 * n + 9) ^ (2 * H₀) : ℕ) + 1 : ℝ) *
        (4 * (8 * n + 9 : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-(E₀ + 5 * J₁ + 20)))) ≤
        32 * (9 : ℝ) ^ (4 * J₁) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have hq := hp (-(E₀ + 5 * J₁ + 20))
      calc _ ≤ (2 * (n : ℝ) ^ F) ^ 2 * ((2 * (9 * n : ℝ) ^ (2 * J₁)) *
            (4 * (9 * n : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-(E₀ + 5 * J₁ + 20)))) := by
            refine mul_le_mul (pow_le_pow_left₀ (by linarith) hL1 2) ?_ (by positivity) (by positivity)
            refine mul_le_mul hb ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (by norm_num)) hq.le
        _ = 32 * (9 : ℝ) ^ (4 * J₁) * ((n : ℝ) ^ F * (n : ℝ) ^ F * (n : ℝ) ^ (4 * J₁) *
              (n : ℝ) ^ (-(E₀ + 5 * J₁ + 20))) := by
            rw [mul_pow, mul_pow, show 4 * J₁ = 2 * J₁ + 2 * J₁ by ring, pow_add, pow_add]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hnat, hadd, hadd, hadd]
            refine Real.rpow_le_rpow_of_exponent_le hge ?_
            have : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
            push_cast; rw [hE]; linarith
    have h3 := hn₁ n (by omega)
    nlinarith
  · -- the masses
    have hexp : (4 * (16 * ((L + 1 : ℝ) * ((n : ℝ) ^ 8 * (n : ℝ) ^ (-d)))) -
        (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) / 2) /
          (2 * ((L + 1 : ℝ) * (n : ℝ) ^ (-(5 * d + 200)))) ≤ -((n : ℝ) ^ 2) := by
      have hm := hp (-(5 * d + 200))
      have hc := hp (-d)
      rw [div_le_iff₀ (by positivity)]
      have e1 : (L + 1 : ℝ) * ((n : ℝ) ^ 8 * (n : ℝ) ^ (-d)) ≤ 2 * ((n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 8)) := by
        calc _ ≤ 2 * (n : ℝ) ^ F * ((n : ℝ) ^ 8 * (n : ℝ) ^ (-d)) :=
              mul_le_mul_of_nonneg_right hL1 (by positivity)
          _ = _ := by
              rw [show (n : ℝ) ^ (F + 8) = (n : ℝ) ^ F * (n : ℝ) ^ 8 by
                rw [hnat, hadd]; push_cast; ring_nf]
              ring
      have e2 : (n : ℝ) ^ (-d) * (512 * (n : ℝ) ^ (F + 8)) ≤ (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) :=
        mul_le_mul_of_nonneg_left h815 hc.le
      have e3 : (n : ℝ) ^ 2 * (2 * ((L + 1 : ℝ) * (n : ℝ) ^ (-(5 * d + 200)))) ≤
          (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) / 4 := by
        calc _ ≤ (n : ℝ) ^ 2 * (2 * (2 * (n : ℝ) ^ F * (n : ℝ) ^ (-(5 * d + 200)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hL1 hm.le) (by norm_num)) (by positivity)
          _ = 4 * (n : ℝ) ^ (2 + F + -(5 * d + 200)) := by
              rw [← hadd, ← hadd, hnat]; push_cast; ring
          _ ≤ (n : ℝ) / 4 * (n : ℝ) ^ (2 + F + -(5 * d + 200)) :=
              mul_le_mul_of_nonneg_right (by linarith) (hp _).le
          _ = (n : ℝ) ^ (1 + (2 + F + -(5 * d + 200))) / 4 := by
              rw [← hadd 1, Real.rpow_one]; ring
          _ ≤ (n : ℝ) ^ (-d + (F + 15)) / 4 := by
              refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge ?_) (by norm_num)
              linarith
          _ = _ := by rw [hadd]
      nlinarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hK) ?_
    have e1 : (2 : ℝ) ^ n ≤ Real.exp n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith) n
    have e2 : (n : ℝ) < Real.exp n := by have := Real.add_one_le_exp (n : ℝ); linarith
    have e3 : K < Real.exp ((n : ℝ) ^ 2) := by
      calc K ≤ 4 * k * (t + 1) * 2 ^ n := hK1
        _ ≤ n * Real.exp n := mul_le_mul hK0 e1 (by positivity) hn0.le
        _ < Real.exp n * Real.exp n := mul_lt_mul_of_pos_right e2 (Real.exp_pos _)
        _ = Real.exp (n + n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact e3
  · have e1 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ (F + 8) := by
      rw [hnat]; exact Real.rpow_le_rpow_of_exponent_le hge (by push_cast; linarith)
    have e2 : (n : ℝ) ^ (-d) * (n : ℝ) ^ 8 ≤ (n : ℝ) ^ (-d) * ((n : ℝ) ^ (F + 15) / 2) :=
      mul_le_mul_of_nonneg_left (by have := hp (F + 8); linarith) (hp _).le
    nlinarith

/-- **The lemma on disjoint connections.** -/
theorem _root_.Combined.stepPaths : StepPaths := by
  intro a B C F E₀ H₀ J₁ J₂ H t k ha hB hC hF hPar ht hk
  obtain ⟨hE, hJ₁, hJ₂, hH, htJ⟩ := hPar
  have hF0 : 0 < F := by linarith
  have hHJ : H₀ ≤ J₁ := by
    have h1 : (H₀ : ℝ) ≤ J₁ := by rw [hE] at hJ₁; linarith
    exact_mod_cast h1
  obtain ⟨n₀, hn₀⟩ := path_num a F E₀ (10 * (H : ℝ) + 100) H₀ J₁ J₂ t k ha hF0 hE (by positivity) hHJ
  refine ⟨n₀, ?_⟩
  intro n hn M o P Lk ι _ inn out lev W l T Typ A Z Mn sqA sqZ sqM Δ _ st gl len hD hT hRet hsp1 hsp2 hsp3
    hmax hac hst hgl hne hmem hlen
  obtain ⟨hn1, hnum⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl : 0 < l := by
    have : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 10 * (H : ℝ) + 100 := ⟨_, rfl⟩
  rw [← hd] at hsp3 hnum
  simp only [← hd] at hac ⊢
  set S := Retained.all A Z Mn sqA sqZ sqM with hS
  let Fam : SkelSquare ι → Prop := fun q =>
    ∃ u, (u ∈ A ∧ q = sqA u) ∨ (u ∈ Z ∧ q = sqZ u) ∨ (u ∈ Mn ∧ q = sqM u)
  have hq : Sqs inn out H Fam S := by
    refine ⟨fun x => ?_, fun q q' h h' => hRet.far q q' h h'⟩
    rw [hS]
    unfold Retained.all
    simp only [mem_union, mem_biUnion]
    constructor
    · rintro ((⟨u, hu, hx⟩ | ⟨u, hu, hx⟩) | ⟨u, hu, hx⟩)
      · exact ⟨_, ⟨u, Or.inl ⟨hu, rfl⟩⟩, hx⟩
      · exact ⟨_, ⟨u, Or.inr (Or.inl ⟨hu, rfl⟩)⟩, hx⟩
      · exact ⟨_, ⟨u, Or.inr (Or.inr ⟨hu, rfl⟩)⟩, hx⟩
    · rintro ⟨q, ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩, hx⟩
      · exact Or.inl (Or.inl ⟨u, hu, hx⟩)
      · exact Or.inl (Or.inr ⟨u, hu, hx⟩)
      · exact Or.inr ⟨u, hu, hx⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * T + k := ⟨_, rfl⟩
  have hLF : (L : ℝ) ≤ (n : ℝ) ^ F := by
    refine le_trans ?_ hT
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    rw [hL]; push_cast; linarith
  obtain ⟨num1, num2, num3⟩ := hnum L hLF
  have hQ : Dem (passM inn out W) l T L S st gl len :=
    { nonneg := pass_nonneg hD, row := pass_row hD, col := pass_col hD, l_pos := hl, max := hmax
      adm := fun i => (hlen i).2.2, len_le := fun i => by have := (hlen i).2.1; omega
      st_inj := hst, gl_inj := hgl, ne := hne, mem := hmem }
  have hs := small_of hD hq (H₀ := H₀) (J₁ := J₁) (J₂ := J₂) (by omega) hHJ hsp2
  -- the tests: the rows of the powers between `t / 2` and `t`
  let f : Bool × Fin (t + 1) × ι → ι → ℝ := fun r w =>
    if t ≤ 2 * (r.2.1 : ℕ) then iterP (dir (passM inn out W) r.1) r.2.1 (indS {w}) r.2.2 else 0
  have hκ0 : 0 ≤ (n : ℝ) ^ 8 * (n : ℝ) ^ (-d) := by positivity
  have hcard : (Fintype.card (Bool × Fin (t + 1) × ι) : ℝ) ≤ 4 * k * (t + 1) * 2 ^ n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      card_pieces (by omega) hD]
    have h1 : (l : ℝ) ≤ 2 ^ n := by exact_mod_cast hD.l_high
    push_cast
    calc 2 * ((t + 1 : ℝ) * (2 * k * l)) = 4 * k * (t + 1) * l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨ω, hω1, hω2, hω3, hω4⟩ := draw hQ hs (by omega) num1 f
    (fun r w => by
      simp only [f]; split_ifs
      · exact it_nonneg (dir_nonneg hD _) (indS_nonneg _) _ _
      · exact le_rfl)
    (m₁ := (n : ℝ) ^ (-(5 * d + 200))) (κ := (n : ℝ) ^ 8 * (n : ℝ) ^ (-d))
    (θ := (n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15) / 2) (Real.rpow_pos_of_pos hn0 _)
    (fun r w => by
      simp only [f]; split_ifs with h
      · exact hsp3 r.2.1 0 (by omega) _ (dir_mem r.1) _ (dir_mem true) r.2.2 w
      · exact (Real.rpow_pos_of_pos hn0 _).le)
    (fun r e τ _ => by
      by_cases h : t ≤ 2 * (r.2.1 : ℕ)
      · have h1 : ∑ w, f r w * iterP (dir (passM inn out W) e) τ (indS S) w =
            iterP (dir (passM inn out W) r.1) r.2.1 (iterP (dir (passM inn out W) e) τ (indS S)) r.2.2 := by
          rw [iterP_sum]
          exact sum_congr rfl fun w _ => by simp only [f, if_pos h]; rfl
        rw [h1]
        have h2 : (r.2.1 : ℕ) ≤ t := by have := r.2.1.2; omega
        by_cases h3 : τ ≤ t
        · exact hac _ h h2 τ h3 _ (dir_mem r.1) _ (dir_mem e) _
        · obtain ⟨s, rfl⟩ : ∃ s, τ = s + t := ⟨τ - t, by omega⟩
          refine it_le (dir_nonneg hD _) (fun x => (dir_row hD _ x).le) hκ0 (fun v => ?_) _ _
          rw [it_add]
          exact it_le (dir_nonneg hD _) (fun x => (dir_row hD _ x).le) hκ0
            (fun v => hac t (by omega) le_rfl 0 (Nat.zero_le _) _ (dir_mem e) _ (dir_mem true) v) _ _
      · refine le_trans (le_of_eq (sum_eq_zero fun w _ => ?_)) hκ0
        simp only [f, if_neg h, zero_mul])
    (num2 _ (Nat.cast_nonneg _) hcard)
  have hGood : Good inn out W S T H₀ J₁ J₂ st gl len ω := ⟨hω1, hω2, hω3⟩
  obtain ⟨path, hp1, hp2, hp3, hp4, hp5⟩ := paths_of hD hq hQ (fun i => (hlen i).1) hGood (by omega)
  refine ⟨path, hp1, hp2, hp3, fun D hDm => ?_, fun i m x hx q hF hz _ => hp5 i m x hx q hF hz⟩
  have hDv : ∀ x ∈ D, x ∈ S ∨ ∃ i e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x := fun x hx =>
    ((hDm x).1 hx).imp id fun ⟨i, hi⟩ => ⟨i, hp4 i x hi⟩
  refine ⟨local_count hD hq hQ (fun i => (hlen i).1) hGood (by omega) hDv, fun j hj1 hj2 U hU x => ?_⟩
  obtain ⟨e, rfl⟩ := mem_dir hU
  refine (mass_count hQ.len_le ω hDv (dir_nonneg hD e) j x).trans ?_
  have h1 := hac j hj1 hj2 0 (Nat.zero_le _) _ (dir_mem e) _ (dir_mem true) x
  have h2 := hω4 (e, ⟨j, by omega⟩, x)
  simp only [f, if_pos hj1] at h2
  exact (add_le_add h1 h2).trans num3

end Combined.Paths
