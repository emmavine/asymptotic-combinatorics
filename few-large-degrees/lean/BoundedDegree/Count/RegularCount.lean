module

public import BoundedDegree.Assembled

@[expose] public section

/-!
# The number of regular graphs (Proposition 3.3 of the article) from the local estimate

For `s ≤ 4 b` this is `regularCount_small`; for `s ≥ N - 1 - 4 b` one takes complements; in between one removes two
degrees at a time (double counting and `LocalEstimate` with `Δ = 2`).
-/

namespace BoundedDegree

open Finset Filter Topology
open scoped Classical

noncomputable section

lemma Bf_compl {N s : ℕ} (hs : s ≤ N - 1) : Bf N (N - 1) (N - 1 - s) = Bf N (N - 1) s := by
  unfold Bf
  rw [show N - 1 - (N - 1 - s) = s by omega, mul_comm (W N (N - 1 - s))]

/-- `B(N-1,j) B(j,2) = B(N-1,j-2) B(N-1-j+2,2)`. -/
lemma Bf_two_step {N j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ N - 1) :
    Bf N (N - 1) j * Bf N j 2 = Bf N (N - 1) (j - 2) * Bf N (N - 1 - (j - 2)) 2 := by
  unfold Bf
  rw [show N - 1 - (j - 2) - 2 = N - 1 - j by omega]
  have := W_ne N j
  have := W_ne N 2
  have := W_ne N (j - 2)
  have := W_ne N (N - 1 - j)
  have := W_ne N (N - 1 - (j - 2))
  field_simp

/-- The double counting of the pairs (`j`-regular graph, `2`-factor). -/
lemma two_step_identity {N j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ N - 1) :
    ((regs N j).card : ℝ) * Bf N j 2 * avg (regs N j) (Xv j 2)
      = ((regs N (j - 2)).card : ℝ) * Bf N (N - 1 - (j - 2)) 2
          * avg (regs N (N - 1 - (j - 2))) (Xv (N - 1 - (j - 2)) 2) := by
  have hsum : ∑ G ∈ regs N j, Zf G 2 = ∑ G ∈ regs N (N - 1 - (j - 2)), Zf G 2 := by
    have h := sum_regs_factors (N := N) (j := j) (a := 2) h2 (fun _ _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at h
    unfold Zf
    rw [h]
    exact sum_regs_compl (N := N) (j := j - 2) (by omega) (fun H => (factorsOf H 2).card)
  have hc : (regs N (j - 2) : Finset (SimpleGraph (Fin N))).card
      = (regs N (N - 1 - (j - 2)) : Finset (SimpleGraph (Fin N))).card := card_regs_compl (by omega)
  have key : ∀ m : ℕ, ((regs N m : Finset (SimpleGraph (Fin N))).card : ℝ) * Bf N m 2
      * avg (regs N m) (Xv m 2) * Real.exp (uu 2 / N) = ((∑ G ∈ regs N m, Zf G 2 : ℕ) : ℝ) := by
    intro m
    rcases (regs N m : Finset (SimpleGraph (Fin N))).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hne : ((regs N m : Finset (SimpleGraph (Fin N))).card : ℝ) ≠ 0 := by
        exact_mod_cast h.card_pos.ne'
      rw [Nat.cast_sum]
      simp_rw [Zf_eq_mul_Xv m 2]
      rw [← mul_sum]
      unfold avg
      field_simp
  have h1 := key j
  have h2' := key (N - 1 - (j - 2))
  rw [hsum, ← h2', ← hc] at h1
  exact mul_right_cancel₀ (Real.exp_pos _).ne' h1

lemma abs_log_le_two {x δ : ℝ} (h : |x - 1| ≤ δ) (hδ : δ ≤ 1 / 2) : |Real.log x| ≤ 2 * δ := by
  have hx := abs_le.1 h
  have hxpos : 0 < x := by linarith [hx.1]
  have h1 := Real.log_le_sub_one_of_pos hxpos
  have h2 := Real.one_sub_inv_le_log_of_pos hxpos
  have h3 : -(2 * δ) ≤ 1 - x⁻¹ := by
    have h4 : x⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_eq_one_div, div_le_iff₀ hxpos]
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
      nlinarith [hx.1]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [hx.2, (abs_nonneg (x - 1)).trans h]

/-- **Proposition 3.3**, conditional on the local estimate only. -/
theorem regularCount_of_local (hloc : LocalEstimate) : RegularCount := by
  intro ε hε
  obtain ⟨C, ω, e, N1, hC, he, heω, hest⟩ := hloc 2
  have hω : 0 < ω := he.trans heω
  set η : ℝ := min ε 1 / 12 with hηdef
  have hηpos : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη : η ≤ 1 / 12 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 12 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  clear hηdef
  clear_value η
  obtain ⟨N2, h2⟩ := regularCount_small η hηpos
  have ev : ∀ᶠ N : ℕ in atTop, (N1 ≤ N ∧ N2 ≤ N) ∧ C * tailSum N ω ≤ η ∧
      C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2 ∧ 3 ≤ bN N := by
    have a1 : ∀ᶠ N : ℕ in atTop, C * tailSum N ω ≤ η := by
      have h := (tendsto_tailSum hω).const_mul C
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds hηpos)
    have a3 : ∀ᶠ N : ℕ in atTop, C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2 := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + ω by linarith)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_bN)).const_mul C
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, a1, a3,
      tendsto_bN.eventually_ge_atTop 3] with N b1 b2 c1 c3 c4
    exact ⟨⟨b1, b2⟩, c1, c3, c4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN s hs1 hs2 hev => ?_⟩
  obtain ⟨⟨hN1, hN2⟩, htail, hhalf, hb3⟩ := hN₀ N hN
  have hsmallε : η ≤ ε := by linarith
  by_cases hsa : s ≤ 4 * bN N
  · exact (h2 N hN2 s hs1 hsa hev).trans hsmallε
  by_cases hsb : N - 1 - s ≤ 4 * bN N
  · have hsD : s ≤ N - 1 := by omega
    have hev' : Even (N * (N - 1 - s)) := by
      have h1 : Even (N * (N - 1)) := Nat.even_mul_pred_self N
      rw [Nat.mul_sub]
      exact (Nat.even_sub (Nat.mul_le_mul_left _ hsD)).2 (iff_of_true h1 hev)
    have h := h2 N hN2 (N - 1 - s) (by omega) hsb hev'
    rw [Bf_compl hsD, ← card_regs_compl hsD] at h
    exact h.trans hsmallε
  -- the middle range
  set b := bN N with hbdef
  obtain ⟨k, hk⟩ : ∃ k, k = (s - (b + 2)) / 2 := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = s - 2 * k := ⟨_, rfl⟩
  have hs0b : b + 2 ≤ s0 ∧ s0 ≤ b + 3 := by omega
  have hsk : s = s0 + 2 * k := by omega
  have hevs : ∀ i, Even (N * (s0 + 2 * i)) := by
    intro i
    have h0 : Even (N * s0) := by
      have h : N * s = N * s0 + 2 * (N * k) := by rw [hsk]; ring
      rw [h, Nat.even_add] at hev
      exact hev.2 (even_two_mul _)
    rw [show N * (s0 + 2 * i) = N * s0 + 2 * (N * i) by ring]
    exact h0.add (even_two_mul _)
  set δ : ℕ → ℝ := fun n => C * (n : ℝ) ^ (-(1 + ω)) with hδ
  have hδhalf : ∀ n, b ≤ n → δ n ≤ 1 / 2 := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hhalf
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < b by omega))
      (by exact_mod_cast hn) (by linarith)
  have hX : ∀ m, b ≤ m → m ≤ N - 1 → Even (N * m) → (regs N m : Finset (SimpleGraph (Fin N))).Nonempty →
      |avg (regs N m) (Xv m 2) - 1| ≤ δ m := by
    intro m m1 m2 m3 m4
    exact (abs_avg_sub_one_le m4 _).trans
      (hest N hN1 m 2 m1 m2 (by norm_num) le_rfl m3 ((even_two_mul 1).mul_left N)).1
  set R : ℕ → ℝ := fun m => ((regs N m : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) m with hR
  have hR0 := h2 N hN2 s0 (by omega) (by omega) (by simpa using hevs 0)
  have hR0pos : 0 < R s0 := by
    have := (abs_le.1 hR0).1
    have e : R s0 = ((regs N s0 : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s0 := rfl
    rw [e]; linarith
  have hind : ∀ i, i ≤ k → 0 < R (s0 + 2 * i) ∧ |Real.log (R (s0 + 2 * i)) - Real.log (R s0)|
      ≤ ∑ t ∈ range i, (2 * δ (s0 + 2 * t + 2) + 2 * δ (N - 1 - (s0 + 2 * t))) := by
    intro i
    induction i with
    | zero => intro _; simp [hR0pos]
    | succ i ih =>
      intro hi
      obtain ⟨hpos, hdiff⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j = s0 + 2 * (i + 1) := ⟨_, rfl⟩
      have hj2 : j - 2 = s0 + 2 * i := by omega
      have hjs : j ≤ s := by omega
      have hjD : j ≤ N - 1 := by omega
      have hjb : b ≤ j := by omega
      have h2j : 2 ≤ j := by omega
      obtain ⟨j', hj'⟩ : ∃ j', j' = N - 1 - (j - 2) := ⟨_, rfl⟩
      have hj'b : b ≤ j' := by omega
      have hj'D : j' ≤ N - 1 := by omega
      have hevj : Even (N * j) := hj ▸ hevs (i + 1)
      have hevj' : Even (N * j') := by
        have h1 : Even (N * (N - 1)) := Nat.even_mul_pred_self N
        rw [hj', Nat.mul_sub]
        have h3 : Even (N * (j - 2)) := hj2 ▸ hevs i
        exact (Nat.even_sub (Nat.mul_le_mul_left _ (by omega))).2 (iff_of_true h1 h3)
      have hBpos := Bf_pos N (N - 1) (s0 + 2 * i)
      have hcardpos : (0 : ℝ) < ((regs N (j - 2) : Finset (SimpleGraph (Fin N))).card : ℝ) := by
        have e : R (s0 + 2 * i)
            = ((regs N (s0 + 2 * i) : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) (s0 + 2 * i) :=
          rfl
        rw [e] at hpos
        have h := mul_pos hpos hBpos
        rw [div_mul_cancel₀ _ hBpos.ne'] at h
        rw [hj2]; exact h
      have hne' : (regs N j' : Finset (SimpleGraph (Fin N))).Nonempty := by
        have hc : (regs N (j - 2) : Finset (SimpleGraph (Fin N))).card
            = (regs N j' : Finset (SimpleGraph (Fin N))).card := by
          rw [hj']; exact card_regs_compl (by omega)
        rw [← card_pos, ← hc]; exact_mod_cast hcardpos
      have hE' := hX j' hj'b hj'D hevj' hne'
      have hE'pos : 0 < avg (regs N j') (Xv j' 2) := by
        linarith [(abs_le.1 hE').1, hδhalf j' hj'b]
      have hid := two_step_identity (N := N) (j := j) h2j hjD
      rw [← hj'] at hid
      have hrhs : 0 < ((regs N (j - 2) : Finset (SimpleGraph (Fin N))).card : ℝ) * Bf N j' 2
          * avg (regs N j') (Xv j' 2) := mul_pos (mul_pos hcardpos (Bf_pos _ _ _)) hE'pos
      have hne : (regs N j : Finset (SimpleGraph (Fin N))).Nonempty := by
        rcases (regs N j : Finset (SimpleGraph (Fin N))).eq_empty_or_nonempty with h | h
        · rw [h, card_empty, Nat.cast_zero, zero_mul, zero_mul] at hid
          rw [← hid] at hrhs; exact absurd hrhs (lt_irrefl _)
        · exact h
      have hE := hX j hjb hjD hevj hne
      have hEpos : 0 < avg (regs N j) (Xv j 2) := by linarith [(abs_le.1 hE).1, hδhalf j hjb]
      have hratio : R j * avg (regs N j) (Xv j 2) = R (j - 2) * avg (regs N j') (Xv j' 2) := by
        have hb2 := Bf_two_step (N := N) (j := j) h2j hjD
        rw [← hj'] at hb2
        have p1 := (Bf_pos N (N - 1) j).ne'
        have p2 := (Bf_pos N (N - 1) (j - 2)).ne'
        have p3 := (Bf_pos N j 2).ne'
        have p4 := (Bf_pos N j' 2).ne'
        simp only [hR]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff p1 p2]
        refine mul_right_cancel₀ p3 ?_
        linear_combination (Bf N (N - 1) (j - 2)) * hid
          - (((regs N (j - 2) : Finset (SimpleGraph (Fin N))).card : ℝ) * avg (regs N j') (Xv j' 2)) * hb2
      have hRj2 : 0 < R (j - 2) := hj2 ▸ hpos
      have hRj : 0 < R j := by
        have h := mul_pos hRj2 hE'pos
        rw [← hratio] at h
        exact pos_of_mul_pos_left h hEpos.le
      rw [← hj]
      refine ⟨hRj, ?_⟩
      have hlog := congrArg Real.log hratio
      rw [Real.log_mul hRj.ne' hEpos.ne', Real.log_mul hRj2.ne' hE'pos.ne', hj2] at hlog
      have l1 := abs_log_le_two hE (hδhalf j hjb)
      have l2 := abs_log_le_two hE' (hδhalf j' hj'b)
      have e1 : s0 + 2 * i + 2 = j := by omega
      have e2 : N - 1 - (s0 + 2 * i) = j' := by omega
      rw [sum_range_succ, e1, e2]
      have t : |Real.log (R j) - Real.log (R s0)|
          ≤ |Real.log (R (s0 + 2 * i)) - Real.log (R s0)|
            + (|Real.log (avg (regs N j) (Xv j 2))| + |Real.log (avg (regs N j') (Xv j' 2))|) := by
        have e : Real.log (R j) - Real.log (R s0)
            = (Real.log (R (s0 + 2 * i)) - Real.log (R s0))
              + (Real.log (avg (regs N j') (Xv j' 2)) - Real.log (avg (regs N j) (Xv j 2))) := by
          linarith
        rw [e]
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [add_comm]
      linarith
  obtain ⟨hpos, hdiff⟩ := hind k le_rfl
  rw [← hsk] at hpos hdiff
  -- the sum of the errors
  have htailsum : ∀ (f : ℕ → ℕ), (∀ t < k, b ≤ f t ∧ f t ≤ N) →
      (∀ t < k, ∀ t' < k, f t = f t' → t = t') → ∑ t ∈ range k, δ (f t) ≤ C * tailSum N ω := by
    intro f hf hinj
    have e : ∑ t ∈ range k, δ (f t) = C * ∑ n ∈ (range k).image f, hterm N ω n := by
      rw [sum_image (fun t ht t' ht' h => hinj t (mem_range.1 ht) t' (mem_range.1 ht') h), mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have h := (hf t (mem_range.1 ht)).1
      rw [hterm, if_pos (hbdef ▸ h)]
    rw [e]
    refine mul_le_mul_of_nonneg_left (sum_hterm_le_tail fun n hn => ?_) hC.le
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (Nat.lt_succ_of_le (hf t (mem_range.1 ht)).2)
  have s1 : ∑ t ∈ range k, δ (s0 + 2 * t + 2) ≤ C * tailSum N ω := htailsum (fun t => s0 + 2 * t + 2) (fun t ht => by omega) (fun t _ t' _ h => by omega)
  have s2 : ∑ t ∈ range k, δ (N - 1 - (s0 + 2 * t)) ≤ C * tailSum N ω := htailsum (fun t => N - 1 - (s0 + 2 * t)) (fun t ht => by omega) (fun t ht t' ht' h => by omega)
  have esum : ∑ t ∈ range k, (2 * δ (s0 + 2 * t + 2) + 2 * δ (N - 1 - (s0 + 2 * t)))
      = 2 * (∑ t ∈ range k, δ (s0 + 2 * t + 2)) + 2 * ∑ t ∈ range k, δ (N - 1 - (s0 + 2 * t)) := by
    rw [sum_add_distrib, mul_sum, mul_sum]
  rw [esum] at hdiff
  have l0 : |Real.log (R s0)| ≤ 2 * η := abs_log_le_two hR0 (show η ≤ 1 / 2 by linarith)
  have hlogs : |Real.log (R s)| ≤ 6 * η := by
    have t := abs_add_le (Real.log (R s) - Real.log (R s0)) (Real.log (R s0))
    rw [sub_add_cancel] at t
    linarith
  have h1 : |Real.log (R s)| ≤ 1 := by linarith
  have h5 := Real.abs_exp_sub_one_le h1
  rw [Real.exp_log hpos] at h5
  change |R s - 1| ≤ ε
  linarith

end

end BoundedDegree
