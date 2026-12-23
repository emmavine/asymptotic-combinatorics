module

public import RuskeySavage.Circuits.MassEstimates

@[expose] public section

/-!
# The circuit theorem

`stepCircuitsFixed` proves the statement `StepCircuitsFixed`. Absolute constants: `C₂ = 3`, `c = 1/4000`. Exponent:
`C₁ = B + 5 + 10 J`, where `J` is the time of the dispersion lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Combined

open Finset Matrix SimpleGraph RuskeySavage Filter Topology Proofs Circuits

lemma Circuits.tendsto_eps (a C k K : ℝ) (ha : 0 < a) (hC : 0 < C) :
    Tendsto (fun n : ℕ => K * (Real.logb 2 (C * (n : ℝ) ^ k) * (n : ℝ) ^ (-a))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log n * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have h3 := ((h1.const_mul (Real.log C)).add (h2.const_mul k)).const_mul (K / Real.log 2)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.logb, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn0 k).ne', Real.log_rpow hn0]
  ring

/-- **The circuit theorem**. -/
theorem stepCircuitsFixed : StepCircuitsFixed := by
  classical
  refine ⟨3, 1 / 4000, by norm_num, by norm_num, fun a B ha hB => ?_⟩
  obtain ⟨J, hJ⟩ := toolDispersionSeq a (3 * B + 20) ha (by linarith)
  refine ⟨B + 5 + 10 * J, fun c₀ e hc he => ?_⟩
  obtain ⟨J', hJ'⟩ := toolDispersionSeq a (e + B + 10) ha (by linarith)
  obtain ⟨n₁, h1⟩ := hJ c₀ hc
  obtain ⟨n₂, h2⟩ := hJ' c₀ hc
  set θ : ℕ → ℝ := fun n =>
    8 * c₀ ^ 2 * (Real.logb 2 (16 * c₀ * (n : ℝ) ^ (e + 2)) * (n : ℝ) ^ (-a)) with hθ
  set ε : ℕ → ℝ := fun n => 2 * (400 * (J' : ℝ)) ^ 2 * θ n with hε
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := Circuits.tendsto_eps a (16 * c₀) (e + 2) (2 * (400 * (J' : ℝ)) ^ 2 * (8 * c₀ ^ 2)) ha
      (by positivity)
    exact this.congr fun n => by simp only [hε, hθ]; ring
  have hsmall : Tendsto (fun n : ℕ => ((J : ℝ) + 1) ^ 2 * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul (((J : ℝ) + 1) ^ 2)
  have hev : ∀ᶠ n : ℕ in atTop, 30000 ≤ n ∧ c₀ ≤ (n : ℝ) ∧ 4 * J ≤ n ∧ n₁ ≤ n ∧ n₂ ≤ n ∧
      ((J : ℝ) + 1) ^ 2 * (n : ℝ) ^ (-a) ≤ 1 / 2000 ∧ ε n < 1 := by
    filter_upwards [eventually_ge_atTop 30000,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop c₀, eventually_ge_atTop (4 * J),
      eventually_ge_atTop n₁, eventually_ge_atTop n₂,
      hsmall.eventually_le_const (show (0 : ℝ) < 1 / 2000 by norm_num),
      hεt.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨ε, hεt, n₀, fun n hn => ?_⟩
  obtain ⟨hn3, hcn, hJn, hn1, hn2, hsm, hε1⟩ := hn₀ n hn
  intro ρ χ _ _ _ _ pr pc W hm2 hm4 hrow hcol hW hgap hadj hfr hfc
  have hnR : (30000 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set L := ⌈(n : ℝ) ^ (B + 4)⌉₊ with hLd
  have hpow4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (B + 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by push_cast; linarith)
  have hLlo : (n : ℝ) ^ (B + 4) ≤ L := Nat.le_ceil _
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1' (by norm_num)
  have hLn : n ≤ L := by exact_mod_cast hn4.trans (hpow4.trans hLlo)
  have hLup : (L : ℝ) ≤ 2 * (n : ℝ) ^ (B + 4) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (B + 4) by positivity)
    rw [← hLd] at h
    linarith
  set z : ℝ := 1 - 1 / (L : ℝ) with hz
  set nbr : ρ → Finset ρ := fun u => univ.filter fun v => ∃ x, W u x ≠ 0 ∧ W v x ≠ 0 with hnbr
  have hnbrs : ∀ u v, v ∈ nbr u → u ∈ nbr v := by
    intro u v h
    obtain ⟨x, h1', h2'⟩ := (mem_filter.1 h).2
    exact mem_filter.2 ⟨mem_univ _, x, h2', h1'⟩
  have hnc : (1 : ℝ) ≤ n * c₀ := one_le_mul_of_one_le_of_one_le hn1' hc
  -- degrees
  have hrowc : ∀ u (s : Finset χ), (∀ x ∈ s, W u x ≠ 0) → (s.card : ℝ) ≤ n * c₀ := fun u s hs =>
    card_nbr_le pc hfc (pr u) s fun x hx => hadj u x (hs x hx)
  have hcolc : ∀ x (s : Finset ρ), (∀ u ∈ s, W u x ≠ 0) → (s.card : ℝ) ≤ n * c₀ := fun x s hs =>
    card_nbr_le pr hfr (pc x) s fun u hu => (hadj u x (hs u hu)).symm
  have hdeg : ∀ u, (nbr u).card ≤ ⌊(n * c₀) ^ 2⌋₊ := by
    intro u
    refine Nat.le_floor ?_
    have hsub : nbr u ⊆ (univ.filter fun x => W u x ≠ 0).biUnion
        fun x => univ.filter fun v => W v x ≠ 0 := by
      intro v hv
      obtain ⟨x, h1', h2'⟩ := (mem_filter.1 hv).2
      exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h1'⟩, mem_filter.2 ⟨mem_univ _, h2'⟩⟩
    have h3 := (card_le_card hsub).trans card_biUnion_le
    calc ((nbr u).card : ℝ) ≤ ∑ x ∈ univ.filter (fun x => W u x ≠ 0),
          ((univ.filter fun v => W v x ≠ 0).card : ℝ) := by exact_mod_cast h3
      _ ≤ ∑ _x ∈ univ.filter (fun x => W u x ≠ 0), (n * c₀ : ℝ) :=
          sum_le_sum fun x _ => hcolc x _ fun v hv => (mem_filter.1 hv).2
      _ ≤ (n * c₀) * (n * c₀) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hrowc u _ fun x hx => (mem_filter.1 hx).2)
            (by positivity)
      _ = (n * c₀) ^ 2 := by ring
  -- size of the balls
  have hball : ∀ X : Finset ρ, X.card ≤ 2 * L →
      ((ball nbr (2 * J) X).card : ℝ) ≤ (n : ℝ) ^ (B + 5 + 10 * J) := by
    intro X hX
    set Δ := ⌊(n * c₀) ^ 2⌋₊ with hΔ
    have h1' : ((ball nbr (2 * J) X).card : ℝ) ≤ (X.card : ℝ) * (1 + (Δ : ℝ)) ^ (2 * J) := by
      exact_mod_cast card_ball nbr X hdeg (2 * J)
    have h2' : (1 + (Δ : ℝ)) ≤ (n : ℝ) ^ 5 := by
      have h3 : (Δ : ℝ) ≤ (n * c₀) ^ 2 := Nat.floor_le (by positivity)
      have h4 : (n * c₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        rw [show (n : ℝ) ^ 4 = (n * n) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcn hn0.le) 2
      have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1'
      have h6 : 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        rw [pow_succ _ 4, mul_comm _ (n : ℝ)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h7 : (X.card : ℝ) ≤ (n : ℝ) ^ (B + 5) := by
      have h8 : (X.card : ℝ) ≤ 2 * L := by exact_mod_cast hX
      have h9 : (n : ℝ) ^ (B + 5) = (n : ℝ) ^ (B + 4) * n := by
        rw [show B + 5 = (B + 4) + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
      have h10 : (n : ℝ) ^ (B + 4) * 4 ≤ (n : ℝ) ^ (B + 4) * n :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine h1'.trans ?_
    have e : (n : ℝ) ^ (B + 5 + 10 * J) = (n : ℝ) ^ (B + 5) * ((n : ℝ) ^ 5) ^ (2 * J) := by
      rw [← pow_mul, ← Real.rpow_natCast (n : ℝ) (5 * (2 * J)), ← Real.rpow_add hn0]
      congr 1; push_cast; ring
    rw [e]
    exact mul_le_mul h7 (pow_le_pow_left₀ (by positivity) h2' _) (by positivity) (by positivity)
  set adm : Circuit ρ → Prop := fun c => c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)
    with hadm
  have hadm2 : ∀ c, adm c → c.rows.card ≤ 2 * L := by
    intro c h
    rcases h with h | h
    · omega
    · exact h.2
  set Us : Circuit ρ → Finset ρ := fun c => if adm c then ball nbr (2 * J) c.rows else ∅ with hUs
  refine ⟨muw W J z, Kw W J L z, Us, fun x => ball nbr (2 * J) {x}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h
    unfold muw
    split_ifs with hs
    · exact mul_pos (prod_pos fun u _ => lt_of_le_of_ne (hW u (h u)).1 (Ne.symm (hs u)))
        (Real.exp_pos _)
    · exact one_pos
  · intro h c
    have hD : ∀ u v, 0 ≤ Dm W h u v := fun u v => (hW u (h v)).1
    have hz0 : 0 ≤ z := by
      rw [hz, sub_nonneg, div_le_one (by exact_mod_cast (by omega : 0 < L))]
      exact_mod_cast (by omega : 1 ≤ L)
    unfold Kw
    split_ifs
    · exact prod_nonneg fun u _ => hD _ _
    · exact mul_nonneg (mul_nonneg (by positivity)
        (prod_nonneg fun u _ => mul_nonneg hz0 (hD _ _))) (Real.exp_pos _).le
    · exact le_rfl
    · exact le_rfl
  · intro h c hK
    exact (Kw_ne hK).2.1
  · intro h c hK
    exact (Kw_ne hK).2.2
  · intro h c hs
    exact reversible hs c
  · intro c
    refine ⟨rfl, ?_⟩
    simp only [hUs]
    split_ifs with h
    · exact hball _ (hadm2 c h)
    · rw [card_empty, Nat.cast_zero]; positivity
  · intro c h
    simp only [hUs, if_pos (show adm c from h)]
    exact ball_mono_k nbr c.rows (Nat.zero_le _)
  · -- locality
    intro h h' c hs hs' hag
    by_cases hc' : adm c
    swap
    · have h1' : c.rows.card ≠ 1 := fun e => hc' (Or.inl e)
      have h2' : ¬ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L) := fun e => hc' (Or.inr e)
      unfold Kw
      simp only [if_neg h1', if_neg h2', ite_self]
    simp only [hUs, if_pos hc'] at hag
    have hrows : c.rows ⊆ ball nbr (2 * J) c.rows := ball_mono_k nbr c.rows (Nat.zero_le _)
    have hXY : ∀ u v, v ∈ ball nbr (2 * J) c.rows → Dm W h u v = Dm W h' u v := fun u v hv => by
      show W u (h v) = W u (h' v)
      rw [hag v hv]
    have hsup : ∀ (g : ρ ≃ χ), Supp W g → ∀ u v, Dm W g u v ≠ 0 → v ∈ nbr u := fun g hg u v huv =>
      mem_filter.2 ⟨mem_univ _, g v, huv, hg v⟩
    have hT : Tr J z (Dm W h) - Tr J z (res (Dm W h) c.rowsᶜ) =
        Tr J z (Dm W h') - Tr J z (res (Dm W h') c.rowsᶜ) := by
      unfold Tr
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := trace_local nbr (hsup h hs) (hsup h' hs') hnbrs c.rows J hXY i (mem_Icc.1 hi).2
      rw [← sub_div, ← sub_div, ← mul_sub, ← mul_sub, this]
    have hmove : ∀ u ∈ c.rows, c.σ u ∈ c.rows := by
      intro u hu
      rcases c.valid with ⟨_, hr⟩ | ⟨h1', _⟩
      · rw [hr] at hu ⊢; exact Equiv.Perm.apply_mem_support.2 hu
      · rw [h1']; exact hu
    have hP : ∀ u ∈ c.rows, Dm W h u (c.σ u) = Dm W h' u (c.σ u) := fun u hu =>
      hXY u _ (hrows (hmove u hu))
    unfold Kw
    rw [if_pos (show Supp W h from hs), if_pos (show Supp W h' from hs'), hT,
      prod_congr rfl hP, prod_congr rfl (fun u hu => show z * Dm W h u (c.σ u) =
        z * Dm W h' u (c.σ u) by rw [hP u hu])]
  · -- the fixed lists of rows
    intro x
    refine ⟨hball _ (by rw [card_singleton]; omega), fun c hx => ?_⟩
    simp only [hUs] at hx
    split_ifs at hx with h
    · obtain ⟨u, hu, h'⟩ := exists_ball nbr hx
      exact ⟨u, ball_symm nbr hnbrs h', hu⟩
    · simp at hx
  · intro h hs
    set A := Dm W h with hAd
    have hA : Dbl A := ⟨fun u v => (hW u (h v)).1,
      fun u => by
        show ∑ v, W u (h v) = 1
        rw [Equiv.sum_comp h (fun x => W u x), hrow],
      fun v => hcol (h v)⟩
    have hAadj : ∀ u v, A u v ≠ 0 → (Q n).Adj (pr u) (pc (h v)) := fun u v huv => hadj u (h v) huv
    set m : ℝ := (Fintype.card ρ : ℝ) with hm
    have hm0 : 0 < m := by
      rw [hm]; exact_mod_cast (by omega : 0 < Fintype.card ρ)
    have hfib : ∀ x, ((univ.filter fun v => pc (h v) = x).card : ℝ) ≤ c₀ := by
      intro x
      refine le_trans ?_ (hfc x)
      refine Nat.cast_le.2 (card_le_card_of_injOn h (fun v hv => ?_) h.injective.injOn)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
    have hout : ∀ u, ((univ.filter fun v => A u v ≠ 0).card : ℝ) ≤ c₀ * n := fun u => by
      rw [mul_comm]
      exact card_nbr_le (fun v => pc (h v)) hfib (pr u) _ fun v hv => hAadj u v (mem_filter.1 hv).2
    have hin : ∀ v, ((univ.filter fun u => A u v ≠ 0).card : ℝ) ≤ c₀ * n := fun v => by
      rw [mul_comm]
      exact card_nbr_le pr hfr (pc (h v)) _ fun u hu => (hAadj u v (mem_filter.1 hu).2).symm
    have hna : 0 ≤ (n : ℝ) ^ (-a) := by positivity
    have hsmallA : ∀ u v, A u v ≤ (n : ℝ) ^ (-a) := fun u v => (hW u (h v)).2
    -- dispersion
    have hdisp : ∀ (p : ℝ) (j : ℕ), (∀ (α : Type) (_ : Fintype α) (pd pa : ℕ → α → V n)
          (P : ℕ → α → α → ℝ),
          (∀ s u v, 0 ≤ P s u v ∧ P s u v ≤ c₀ * (n : ℝ) ^ (-a)) →
          (∀ s u, ∑ v, P s u v ≤ 1) → (∀ s v, ∑ u, P s u v ≤ 1) →
          (∀ s u v, P s u v ≠ 0 → (Q n).Adj (pd s u) (pa s v)) →
          (∀ s x, ((univ.filter fun u => pd s u = x).card : ℝ) ≤ c₀ ∧
            ((univ.filter fun u => pa s u = x).card : ℝ) ≤ c₀) →
          (∀ s u, ((univ.filter fun v => P s u v ≠ 0).card : ℝ) ≤ c₀ * n ∧
            ((univ.filter fun v => P s v u ≠ 0).card : ℝ) ≤ c₀ * n) →
          ∀ m ≥ j, ∀ u v, seqP P m (fun w => if w = v then 1 else 0) u ≤ (n : ℝ) ^ (-p)) →
        ∀ t, j ≤ t → ∀ u v, (A ^ t) u v ≤ (n : ℝ) ^ (-p) := by
      intro p j hyp t ht u v
      rw [← seqP_const]
      convert hyp ρ inferInstance (fun _ => pr) (fun _ v => pc (h v)) (fun _ a b => A a b)
        (fun _ a b => ⟨hA.nonneg a b, (hsmallA a b).trans (le_mul_of_one_le_left hna hc)⟩)
        (fun _ a => (hA.row a).le) (fun _ b => (hA.col b).le) (fun _ a b => hAadj a b)
        (fun _ x => ⟨hfr x, hfib x⟩) (fun _ a => ⟨hout a, hin a⟩) t ht u v using 6
    have hlate := hdisp (3 * B + 20) J (h1 n hn1)
    have hlate' := hdisp (e + B + 10) J' (h2 n hn2)
    set η₁ : ℝ := (n : ℝ) ^ (-a) with hη₁
    set η₂ : ℝ := (n : ℝ) ^ (-(3 * B + 20)) with hη₂
    have hfirst : ∀ d, 1 ≤ d → ∀ x y, (A ^ d) x y ≤ η₁ := by
      intro d hd x y
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      rw [pow_succ, Matrix.mul_apply]
      refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hsmallA w y)
        ((hA.pow k).nonneg x w)).trans_eq ?_
      rw [← sum_mul, (hA.pow k).row, one_mul]
    have hsm2 : (2 * (L : ℝ) + 1) * (2 * L + 2) * η₂ ≤ 1 / 2000 := by
      have h3 : (2 * (L : ℝ) + 1) * (2 * L + 2) ≤ 30 * ((n : ℝ) ^ (B + 4)) ^ 2 := by
        have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (B + 4) := Real.one_le_rpow hn1' (by linarith)
        have h5 : 2 * (L : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (B + 4) := by linarith
        have h6 : 2 * (L : ℝ) + 2 ≤ 6 * (n : ℝ) ^ (B + 4) := by linarith
        exact (mul_le_mul h5 h6 (by positivity) (by positivity)).trans_eq (by ring)
      have h7 : ((n : ℝ) ^ (B + 4)) ^ 2 * η₂ ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [hη₂, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1' (by push_cast; linarith)
      have h8 : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 60000 := by
        rw [Real.rpow_neg hn0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      have h9 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ η₂ by positivity)
      linarith
    have hJL : 4 * J ≤ L := hJn.trans hLn
    have hmN : (n : ℝ) ^ (3 * B + 20) ≤ m := by
      obtain ⟨u⟩ : Nonempty ρ := Fintype.card_pos_iff.1 (by omega)
      have h3 : (1 : ℝ) ≤ m * η₂ := by
        rw [← (hA.pow J).row u]
        refine (sum_le_sum fun v _ => hlate J le_rfl u v).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [hη₂, Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (by positivity)] at h3
      exact h3
    set γ : ℝ := (n : ℝ) ^ (-B) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
    have hcontr : ∀ f : ρ → ℝ, ∑ y, f y = 0 →
        ∑ x, (∑ y, A x y * f y) ^ 2 ≤ (1 - γ) * ∑ y, f y ^ 2 := by
      intro f hf
      set k : ρ → ℝ := fun x => ∑ y, A x y * f y with hk
      have hksum : ∑ x, k x = 0 := by
        simp only [hk]
        rw [sum_comm]
        simp only [← sum_mul, hA.col, one_mul, hf]
      obtain ⟨μ, hμ⟩ := hgap k (fun x => f (h.symm x))
      have hL1 : ∑ u, (k u - μ) ^ 2 = ∑ u, k u ^ 2 + m * μ ^ 2 := by
        have : ∀ u, (k u - μ) ^ 2 = k u ^ 2 - 2 * μ * k u + μ ^ 2 := fun u => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hksum, sum_const, card_univ,
          nsmul_eq_mul, ← hm]
        ring
      have hfs : ∑ x : χ, f (h.symm x) = 0 := by
        rw [Equiv.sum_comp h.symm f, hf]
      have hL2 : ∑ x : χ, (f (h.symm x) - μ) ^ 2 = ∑ u, f u ^ 2 + m * μ ^ 2 := by
        rw [Equiv.sum_comp h.symm (fun u => (f u - μ) ^ 2)]
        have : ∀ u, (f u - μ) ^ 2 = f u ^ 2 - 2 * μ * f u + μ ^ 2 := fun u => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, card_univ,
          nsmul_eq_mul, ← hm]
        ring
      have hR : ∑ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 = ∑ u, f u ^ 2 - ∑ u, k u ^ 2 := by
        have e1 : ∀ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 =
            k u ^ 2 * ∑ v, A u v - 2 * k u * ∑ v, A u v * f v + ∑ v, A u v * f v ^ 2 := by
          intro u
          rw [← Equiv.sum_comp h]
          simp only [Equiv.symm_apply_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun v _ => ?_
          show W u (h v) * (k u - f v) ^ 2 = k u ^ 2 * W u (h v) - 2 * k u * (W u (h v) * f v) +
            W u (h v) * f v ^ 2
          ring
        have e2 : ∑ u, ∑ v, A u v * f v ^ 2 = ∑ u, f u ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ => by rw [← sum_mul, hA.col, one_mul]
        have e3 : ∀ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 =
            ∑ v, A u v * f v ^ 2 - k u ^ 2 := fun u => by
          rw [e1, hA.row, show ∑ v, A u v * f v = k u from rfl]; ring
        rw [sum_congr rfl fun u _ => e3 u, sum_sub_distrib, e2]
      rw [hL1, hL2, hR] at hμ
      have h3 : 0 ≤ γ * (m * μ ^ 2) := by positivity
      have h4 : 0 ≤ γ * ∑ u, k u ^ 2 := mul_nonneg hγ0.le (sum_nonneg fun _ _ => sq_nonneg _)
      show ∑ x, k x ^ 2 ≤ (1 - γ) * ∑ y, f y ^ 2
      nlinarith
    have hmix : ∀ t, L ≤ 4 * t → ∀ x y, 1 / 2 / m ≤ (A ^ t) x y ∧ (A ^ t) x y ≤ 3 / 2 / m := by
      intro t ht x y
      have h3 := mixing hA hγ1 hcontr t x y
      have h4 : (1 - γ) ^ t ≤ (1 / 2 / m) ^ 2 := by
        have h5 : (1 - γ) ^ t ≤ Real.exp (-((n : ℝ) ^ 4 / 4)) := by
          have h6 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
          refine (pow_le_pow_left₀ (by linarith) h6 t).trans ?_
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have h7 : (n : ℝ) ^ (B + 4) ≤ 4 * t := hLlo.trans (by exact_mod_cast ht)
          have h8 : γ * (n : ℝ) ^ (B + 4) = (n : ℝ) ^ 4 := by
            rw [hγ, ← Real.rpow_add hn0, ← Real.rpow_natCast]
            congr 1; push_cast; ring
          have h9 := mul_le_mul_of_nonneg_left h7 hγ0.le
          rw [h8] at h9
          linarith
        have h10 : 2 * m ≤ Real.exp ((n : ℝ) ^ 4 / 8) := by
          have h11 : m ≤ (2 : ℝ) ^ (2 * n) := by rw [hm]; exact_mod_cast hm4
          have h12 : 2 * m ≤ (2 : ℝ) ^ (2 * n + 1) := by rw [pow_succ]; linarith
          have h13 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          refine h12.trans ((pow_le_pow_left₀ (by norm_num) h13 _).trans ?_)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have h14 : (n : ℝ) * 24 ≤ (n : ℝ) ^ 4 := by
            rw [pow_succ']
            refine mul_le_mul_of_nonneg_left ?_ hn0.le
            exact le_trans (by linarith) (le_self_pow₀ hn1' (by norm_num : (3 : ℕ) ≠ 0))
          push_cast
          linarith
        refine h5.trans ?_
        have h15 : Real.exp (-((n : ℝ) ^ 4 / 4)) = (1 / Real.exp ((n : ℝ) ^ 4 / 8)) ^ 2 := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        rw [h15]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) h10
      have h16 := abs_le_of_sq_le_sq' (h3.trans h4) (by positivity)
      rw [← hm] at h16
      have e1 : (1 : ℝ) / 2 / m = m⁻¹ - 1 / 2 / m := by field_simp; ring
      have e2 : (3 : ℝ) / 2 / m = m⁻¹ + 1 / 2 / m := by field_simp; ring
      constructor
      · linarith [h16.1]
      · linarith [h16.2]
    have D : Data A L z J η₁ η₂ :=
      { dbl := hA
        L100 := by omega
        z_eq := hz
        JL := hJL
        eta1 := hna
        eta2 := by positivity
        first := hfirst
        late := hlate
        mix := hmix
        small1 := hsm
        small2 := hsm2 }
    obtain ⟨hz2, hz1, -⟩ := D.zbounds
    have hz0 : 0 ≤ z := by linarith
    -- the weights of this state
    have hK0 : ∀ c, 0 ≤ Kw W J L z h c := by
      intro c
      unfold Kw
      split_ifs
      · exact prod_nonneg fun u _ => hA.nonneg _ _
      · exact mul_nonneg (mul_nonneg (by positivity)
          (prod_nonneg fun u _ => mul_nonneg hz0 (hA.nonneg _ _))) (Real.exp_pos _).le
      · exact le_rfl
      · exact le_rfl
    have hKloop : ∀ u, Kw W J L z h (loopC u) = A u u := fun u => by
      unfold Kw
      rw [if_pos (show Supp W h from hs), if_pos (show (loopC u).rows.card = 1 from card_singleton u)]
      exact prod_singleton _ _
    have hKne : ∀ c : Circuit ρ, c.rows.card ≠ 1 → Kw W J L z h c ≠ 0 →
        L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L := fun c h1' h2' => ((Kw_ne h2').2.1).resolve_left h1'
    have hKlong : ∀ c : Circuit ρ, L ≤ c.rows.card → c.rows.card ≤ 2 * L → c.rows.card ≠ 1 →
        Kw W J L z h c = m / L * (∏ x ∈ c.rows, z * A x (c.σ x)) *
          Real.exp (Tr J z A - Tr J z (res A c.rowsᶜ)) := fun c h1' h2' h3' => by
      unfold Kw
      rw [if_pos (show Supp W h from hs), if_neg h3', if_pos ⟨h1', h2'⟩]
    have hpair := upper_pair (Kw W J L z h) D hK0 (fun u => (hKloop u).le) hKne
      (fun c h1' h2' h3' => (hKlong c h1' h2' h3').le)
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · intro u
      have h3 := sum_fiberwise (univ.filter fun c : Circuit ρ => u ∈ c.rows) (fun c => c.σ u)
        (fun c => Kw W J L z h c)
      simp only [filter_filter] at h3
      have h4 : ∑ r, 3 * A u r = 3 := by rw [← mul_sum, hA.row, mul_one]
      have h5 := (sum_le_sum (s := univ) fun r (_ : r ∈ univ) => hpair u r).trans_eq h4
      refine le_of_eq_of_le ?_ (h3.symm.le.trans h5)
      convert rfl
    · intro u v
      refine le_of_eq_of_le ?_ (hpair u v)
      congr
    · intro S hS
      have hL1 : (1 : ℕ) ≤ 2 * L := by omega
      set q : ρ → ρ → ℝ := fun u v => ∑ j ∈ Icc 1 (2 * L), ((A ^ j) u v + (A ^ j) v u) with hq
      have hq0 : ∀ u v, 0 ≤ q u v := fun u v => sum_nonneg fun j _ =>
        add_nonneg ((hA.pow j).nonneg _ _) ((hA.pow j).nonneg _ _)
      have hεn0 : 0 ≤ ε n := by
        have h3 : 0 ≤ Real.logb 2 (16 * c₀ * (n : ℝ) ^ (e + 2)) := by
          refine Real.logb_nonneg (by norm_num) ?_
          have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (e + 2) := Real.one_le_rpow hn1' (by linarith)
          exact one_le_mul_of_one_le_of_one_le (by linarith) h4
        simp only [hε, hθ]
        positivity
      have hb : ∀ E : Finset ρ, E.card ≤ S.card → (∀ u ∈ E, 1 / 100 < ∑ v ∈ S ∪ E, q u v) →
          (E.card : ℝ) ≤ ε n * S.card := by
        intro E hE hEq
        set T := S ∪ E with hT
        have hTc : (T.card : ℝ) ≤ 2 * S.card := by
          have := (card_union_le S E).trans (Nat.add_le_add_left hE _)
          rw [← hT] at this
          exact_mod_cast this.trans_eq (two_mul _).symm
        have hne : (T.card : ℝ) ≤ 2 * (n : ℝ) ^ e := hTc.trans (by linarith)
        -- one step from a small set
        have hstep : ∀ (B' : Matrix ρ ρ ℝ) (P : ρ → ρ → ℝ) (pd pa : ρ → V n),
            StepHyp n c₀ η₁ P pd pa → (∀ u v, P u v = B' v u) →
            (∀ u, ((univ.filter fun v => P u v ≠ 0).card : ℝ) ≤ c₀ * n) →
            ∑ u, (∑ v ∈ T, B' u v) ^ 2 ≤ θ n * T.card := by
          intro B' P pd pa hsp hP hdeg'
          set x : ρ → ℝ := fun w => if w ∈ T then 1 else 0 with hx
          set Bs := T.biUnion fun w => univ.filter fun v => P w v ≠ 0 with hBs
          have hBc : (Bs.card : ℝ) ≤ T.card * (c₀ * n) := by
            calc (Bs.card : ℝ) ≤ ∑ w ∈ T, ((univ.filter fun v => P w v ≠ 0).card : ℝ) := by
                  exact_mod_cast card_biUnion_le
              _ ≤ ∑ _w ∈ T, c₀ * n := sum_le_sum fun w _ => hdeg' w
              _ = _ := by rw [sum_const, nsmul_eq_mul]
          have hN : (T.card : ℝ) + Bs.card ≤ 16 * c₀ * (n : ℝ) ^ (e + 2) := by
            have h3 : (n : ℝ) ^ (e + 2) = (n : ℝ) ^ e * (n : ℝ) ^ 2 := by
              rw [Real.rpow_add hn0, Real.rpow_two]
            have h4 : (T.card : ℝ) * (c₀ * n) ≤ 2 * (n : ℝ) ^ e * (c₀ * n) :=
              mul_le_mul_of_nonneg_right hne (by positivity)
            have h5 : (T.card : ℝ) ≤ 2 * (n : ℝ) ^ e * (c₀ * n) := by
              refine hne.trans (le_mul_of_one_le_right (by positivity) ?_)
              rw [mul_comm]; exact hnc
            have h6 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1' (by norm_num)
            have h7 : (n : ℝ) ^ e * c₀ * n ≤ (n : ℝ) ^ e * c₀ * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
            have h8 : 0 ≤ (n : ℝ) ^ e * c₀ * (n : ℝ) ^ 2 := by positivity
            rw [h3]
            linarith
          have hN1 : (1 : ℝ) ≤ 16 * c₀ * (n : ℝ) ^ (e + 2) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hn1' (by linarith))
          have h9 := step_sq_le hsp hna (A := T) (B := Bs)
            (fun u hu v hv => mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, hv⟩⟩) hN1 hN (x := x)
            (fun u hu => if_neg hu)
          have e1 : ∀ v, ∑ u, x u * P u v = ∑ w ∈ T, B' v w := by
            intro v
            simp only [hx, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, hP]
          have e2 : ∑ u, x u ^ 2 = T.card := by
            simp [hx, ite_pow, sum_ite_mem]
          simp only [e1, e2] at h9
          refine h9.trans_eq ?_
          simp only [hθ, hη₁]
          ring
        have hone : ∑ u, (∑ v ∈ T, A u v) ^ 2 ≤ θ n * T.card :=
          hstep A (fun u v => A v u) (fun v => pc (h v)) pr
            ⟨fun u v => hA.nonneg v u, fun u v => hsmallA v u, fun u => (hA.col u).le,
              fun v => (hA.row v).le, fun u v huv => (hAadj v u huv).symm, hfib, hfr⟩
            (fun _ _ => rfl) hin
        have hone' : ∑ u, (∑ v ∈ T, Aᵀ u v) ^ 2 ≤ θ n * T.card :=
          hstep Aᵀ (fun u v => A u v) pr (fun v => pc (h v))
            ⟨hA.nonneg, hsmallA, fun u => (hA.row u).le, fun v => (hA.col v).le, hAadj, hfr, hfib⟩
            (fun _ _ => rfl) hout
        set η' : ℝ := (n : ℝ) ^ (-(e + B + 10)) with hη'
        have hη'0 : 0 ≤ η' := by positivity
        have hs1 := sum_powers_le hA T E J' (2 * L) hη'0 hlate' hone
        have hs2 := sum_powers_le hA.transpose T E J' (2 * L) hη'0
          (fun j hj u v => by
            rw [← Matrix.transpose_pow, Matrix.transpose_apply]; exact hlate' j hj v u) hone'
        have hlow : (E.card : ℝ) * (1 / 100) ≤
            ∑ j ∈ Icc 1 (2 * L), ∑ u ∈ E, ∑ v ∈ T, (A ^ j) u v +
              ∑ j ∈ Icc 1 (2 * L), ∑ u ∈ E, ∑ v ∈ T, (Aᵀ ^ j) u v := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine (sum_le_sum fun u hu => (hEq u hu).le).trans_eq ?_
          rw [← sum_add_distrib]
          simp only [← sum_add_distrib, hq]
          rw [sum_congr rfl fun u (_ : u ∈ E) => sum_comm (s := T) (t := Icc 1 (2 * L))
            (f := fun v j => (A ^ j) u v + (A ^ j) v u), sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          rw [← Matrix.transpose_pow, Matrix.transpose_apply]
        have htail : 4 * (L : ℝ) * (T.card * η') ≤ 1 / 200 := by
          have h3 : 4 * (L : ℝ) * (T.card * η') ≤
              4 * (2 * (n : ℝ) ^ (B + 4)) * (2 * (n : ℝ) ^ e * η') := by
            gcongr
          have h4 : 4 * (2 * (n : ℝ) ^ (B + 4)) * (2 * (n : ℝ) ^ e * η') =
              16 * (n : ℝ) ^ (-(6 : ℝ)) := by
            have : (n : ℝ) ^ (B + 4) * (n : ℝ) ^ e * η' = (n : ℝ) ^ (-(6 : ℝ)) := by
              rw [hη', ← Real.rpow_add hn0, ← Real.rpow_add hn0]
              congr 1; ring
            rw [← this]; ring
          have h5 : (n : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 3200 := by
            rw [Real.rpow_neg hn0.le, one_div, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            exact inv_anti₀ (by norm_num)
              (le_trans (by linarith) (le_self_pow₀ hn1' (by norm_num : (6 : ℕ) ≠ 0)))
          linarith
        set x : ℝ := (E.card : ℝ) with hx
        set t : ℝ := θ n * T.card with ht
        have hx0 : 0 ≤ x := Nat.cast_nonneg _
        have hθ0 : 0 ≤ θ n := by
          have h3 : 0 ≤ Real.logb 2 (16 * c₀ * (n : ℝ) ^ (e + 2)) := by
            refine Real.logb_nonneg (by norm_num) ?_
            exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hn1' (by linarith))
          simp only [hθ]
          positivity
        have ht0 : 0 ≤ t := mul_nonneg hθ0 (Nat.cast_nonneg _)
        have h3 : x * (1 / 200) ≤ 2 * J' * Real.sqrt (x * t) := by
          have h4 := mul_le_mul_of_nonneg_left htail hx0
          have h5 : ((2 * L : ℕ) : ℝ) * (x * (T.card * η')) +
              ((2 * L : ℕ) : ℝ) * (x * (T.card * η')) = x * (4 * (L : ℝ) * (T.card * η')) := by
            push_cast; ring
          linarith
        have h6 : x ≤ (400 * J') ^ 2 * t := by
          rcases hx0.eq_or_lt with h7 | h7
          · rw [← h7]; positivity
          have h8 : x ≤ 400 * J' * Real.sqrt (x * t) := by linarith
          have h9 := pow_le_pow_left₀ hx0 h8 2
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hx0 ht0), sq x] at h9
          exact le_of_mul_le_mul_left (h9.trans_eq (by ring)) h7
        refine h6.trans ?_
        have h10 : t ≤ θ n * (2 * S.card) := mul_le_mul_of_nonneg_left hTc hθ0
        refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq ?_
        simp only [hε]; ring
      obtain ⟨E, hEc, hEq⟩ := exists_exceptional q hq0 S (by norm_num : (0 : ℝ) ≤ 1 / 100) hεn0
        hε1 hb
      -- from `q` to the walks
      have hQS : ∀ v, v ∉ E → ∀ (B' : Matrix ρ ρ ℝ), (B' = A ∨ B' = Aᵀ) →
          ∑ j ∈ Icc 1 (2 * L), ∑ w ∈ S, (B' ^ j) v w ≤ 1 / 100 := by
        intro v hv B' hB'
        refine le_trans ?_ (hEq v hv)
        rw [sum_comm]
        refine (sum_le_sum fun w _ => sum_le_sum fun j _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg subset_union_left fun w _ _ => hq0 v w)
        rcases hB' with rfl | rfl
        · exact le_add_of_nonneg_right ((hA.pow j).nonneg _ _)
        · rw [← Matrix.transpose_pow, Matrix.transpose_apply]
          exact le_add_of_nonneg_left ((hA.pow j).nonneg _ _)
      refine ⟨E, hEc, fun u hu r hr => ?_, fun u hu => ?_⟩
      · show 1 / 4000 * A u r ≤ _
        by_cases hur : r = u
        · subst hur
          have hmem : loopC r ∈ univ.filter (fun c : Circuit ρ => r ∈ c.rows ∧ c.σ r = r ∧
              ∀ v ∈ c.rows, v ∈ S → v = r ∨ v = r) :=
            mem_filter.2 ⟨mem_univ _, mem_singleton_self r, rfl, fun v hv _ =>
              Or.inl (mem_singleton.1 hv)⟩
          have h3 := single_le_sum (f := fun c => Kw W J L z h c) (fun c _ => hK0 c) hmem
          rw [hKloop] at h3
          refine le_trans ?_ (h3.trans_eq (by congr))
          have := hA.nonneg r r
          linarith
        · refine (lower_pair (Kw W J L z h) D hK0 hKlong (S := S) hur
            (fun v hv B' hB' => hQS v ?_ B' hB')).trans_eq (by congr)
          rcases mem_insert.1 hv with rfl | hv
          · exact hr
          · rw [mem_singleton.1 hv]; exact hu
      · show ∑ v ∈ S ∪ E, A u v ≤ 1 / 2
        refine le_trans ?_ ((hEq u hu).trans (by norm_num : (1 : ℝ) / 100 ≤ 1 / 2))
        refine sum_le_sum fun v _ => ?_
        refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg ((hA.pow j).nonneg u v)
          ((hA.pow j).nonneg v u)) (mem_Icc.2 ⟨le_rfl, hL1⟩))
        rw [pow_one]
        exact le_add_of_nonneg_right (hA.nonneg _ _)

end Combined
