module

public import LatinSeq.Inclusion.Repeated
public import LatinSeq.Common

@[expose] public section

/-!
# The norm tail of a uniform regular bipartite graph, by the trace method

`stepNormRegular : CentredMoments → NormTailRegular`. The trace is that of the powers of the dilation
`(0 V; Vᵀ 0)`, `V = A_G - p J`, of size `2 n`.
-/

namespace LatinSeq.Moments

open Finset Equiv Filter
open scoped Classical Topology

noncomputable section

variable {n j : ℕ}

/-- The two sides are different. -/
def Opp : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | _, _ => False

/-- The edge between two vertices of different sides (junk values otherwise). -/
def ed : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin n × Fin n
  | .inl c, .inr s => (c, s)
  | .inr s, .inl c => (c, s)
  | .inl c, .inl s => (c, s)
  | .inr c, .inr s => (c, s)

/-- The dilation of the centred matrix. -/
def Dm (j : ℕ) (G : Bip n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun a b => if Opp a b then cen j G (ed a b) else 0

lemma Dm_lr (G : Bip n) (u v : Fin n) : Dm j G (.inl u) (.inr v) = cen j G (u, v) := if_pos trivial

lemma Dm_ll (G : Bip n) (u v : Fin n) : Dm j G (.inl u) (.inl v) = 0 := if_neg id

lemma Dm_symm (G : Bip n) : (Dm j G).transpose = Dm j G := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [Dm, Opp, ed]

lemma sym2_ed {a b : Fin n ⊕ Fin n} (h : Opp a b) : s(a, b) = s(Sum.inl (ed a b).1, Sum.inr (ed a b).2) := by
  rcases a with a | a <;> rcases b with b | b
  · exact absurd h id
  · rfl
  · exact Sym2.eq_swap
  · exact absurd h id

/-- `∑_z n^{-|image z|}` is bounded, for the walks on the `2 n` vertices. -/
lemma sum_image_weight (hn : 0 < n) (m : ℕ) :
    ∑ z : Fin m → Fin n ⊕ Fin n, ((n : ℝ) ^ (univ.image z).card)⁻¹ ≤ 2 ^ m * m.factorial := by
  have h := OneFactorizations.MeanBound.sum_image_weight (N := n + n) (by omega) m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin m)) (finSumFinEquiv (m := n) (n := n))).sum_comp] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ m))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have e : (univ.image ((Equiv.arrowCongr (Equiv.refl (Fin m)) (finSumFinEquiv (m := n) (n := n))) z)).card =
      (univ.image z).card := by
    have : (Equiv.arrowCongr (Equiv.refl (Fin m)) (finSumFinEquiv (m := n) (n := n))) z = finSumFinEquiv ∘ z := rfl
    rw [this, ← image_image, card_image_of_injective _ finSumFinEquiv.injective]
  rw [e]
  have hc : (univ.image z).card ≤ m := card_image_le.trans (by simp)
  have e2 : (((n + n : ℕ) : ℝ)) = 2 * n := by push_cast; ring
  rw [e2, mul_pow, mul_inv, ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ one_le_two hc

/-- The expected trace. -/
lemma trace_le {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hk : 1 ≤ k) (h : Mm C (k + k) n j) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    EL n j (fun G => (Dm j G ^ (k + k)).trace) ≤ 4 ^ (k + k) * C * ((k + k).factorial : ℝ) * n * (j : ℝ) ^ k := by
  obtain ⟨m, hm⟩ : ∃ m, k + k = m + 1 := ⟨k + k - 1, by omega⟩
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have walk : ∀ G : Bip n, (Dm j G ^ (k + k)).trace = ∑ z : Fin (m + 1) → Fin n ⊕ Fin n, ∏ t : Fin (m + 1),
        Dm j G (z t) (Fin.snoc (α := fun _ => Fin n ⊕ Fin n) (Fin.tail z) (z 0) t) := by
    intro G
    rw [hm, Matrix.trace, ← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n ⊕ Fin n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, OneFactorizations.MeanBound.pow_apply_walk]
    refine sum_congr rfl fun w _ => ?_
    have e : (Fin.consEquiv fun _ : Fin (m + 1) => Fin n ⊕ Fin n) (u, w) = Fin.cons u w := rfl
    rw [e, Fin.tail_cons, Fin.cons_zero]
  set X : ℝ := 2 ^ (k + k) * C * n * (j : ℝ) ^ k with hX
  have X0 : 0 ≤ X := by positivity
  have each : ∀ z : Fin (m + 1) → Fin n ⊕ Fin n,
      EL n j (fun G => ∏ t : Fin (m + 1),
          Dm j G (z t) (Fin.snoc (α := fun _ => Fin n ⊕ Fin n) (Fin.tail z) (z 0) t)) ≤
        X * ((n : ℝ) ^ (univ.image z).card)⁻¹ := by
    intro z
    set y : Fin (m + 1) → Fin n ⊕ Fin n := Fin.snoc (α := fun _ => Fin n ⊕ Fin n) (Fin.tail z) (z 0) with hy
    by_cases hl : ∃ t, ¬Opp (z t) (y t)
    · obtain ⟨t, ht⟩ := hl
      have : (fun G : Bip n => ∏ t : Fin (m + 1), Dm j G (z t) (y t)) = fun _ => 0 := by
        ext G
        exact prod_eq_zero (mem_univ t) (by simp [Dm, ht])
      rw [this, P_zero]
      positivity
    push Not at hl
    set g : Fin (m + 1) → Fin n × Fin n := fun t => ed (z t) (y t) with hg
    set H := univ.image g with hH
    set μ : Fin n × Fin n → ℕ := fun e => (univ.filter fun t => g t = e).card with hμ
    have eprod : (fun G : Bip n => ∏ t : Fin (m + 1), Dm j G (z t) (y t)) =
        fun G => ∏ e ∈ H, cen j G e ^ μ e := by
      ext G
      have : ∀ t, Dm j G (z t) (y t) = cen j G (g t) := fun t => by simp [Dm, hl t, hg]
      rw [prod_congr rfl fun t _ => this t]
      exact prod_comp (fun e => cen j G e) g
    have hcard : H.card ≤ k + k := card_image_le.trans (by rw [card_univ, Fintype.card_fin, hm])
    have mpos : ∀ e ∈ H, 1 ≤ μ e := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have total : ∑ e ∈ H, μ e = k + k := by
      have := card_eq_sum_card_image g univ
      rw [card_univ, Fintype.card_fin] at this
      rw [hm]; exact this.symm
    set s := H.card with hs
    set s1 := (H.filter fun e => μ e = 1).card with hs1
    have half : s ≤ k + (s1 + 1) / 2 := by
      have h : 2 * s ≤ (∑ e ∈ H, μ e) + s1 := by
        rw [hs1, card_filter, ← sum_add_distrib, hs, card_eq_sum_ones, mul_sum]
        refine sum_le_sum fun e he => ?_
        have := mpos e he
        split_ifs <;> omega
      omega
    have vs : (univ.image z).card ≤ s + 1 := by
      have h := OneFactorizations.MeanBound.card_walk_le m z
      have sub : (univ.image fun t : Fin m => s(z t.castSucc, z t.succ)) ⊆
          H.image fun e => s(Sum.inl e.1, Sum.inr e.2) := by
        intro e he
        obtain ⟨t, _, rfl⟩ := mem_image.1 he
        refine mem_image.2 ⟨g t.castSucc, mem_image_of_mem _ (mem_univ _), ?_⟩
        have hyt : y t.castSucc = z t.succ := by simp only [hy, Fin.snoc_castSucc, Fin.tail]
        rw [← hyt]
        exact (sym2_ed (hl _)).symm
      exact h.trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) 1)
    rw [eprod]
    refine (le_abs_self _).trans ((h.prod_pow hC hj1 hjn H hcard μ mpos).trans ?_)
    rw [← hs, ← hs1]
    have w1 : pdens n j ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) ≤ (j : ℝ) ^ k * ((n : ℝ) ^ s)⁻¹ := by
      rw [pdens, div_pow, inv_pow, div_mul_eq_mul_div, ← div_eq_mul_inv, div_eq_mul_inv _ ((n : ℝ) ^ s)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hj1r half
    have w2 : ((n : ℝ) ^ s)⁻¹ ≤ n * ((n : ℝ) ^ (univ.image z).card)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_succ]
      exact pow_le_pow_right₀ hn1 vs
    calc 2 ^ s * (C * (pdens n j ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2)))
        ≤ 2 ^ (k + k) * (C * ((j : ℝ) ^ k * (n * ((n : ℝ) ^ (univ.image z).card)⁻¹))) := by
          refine mul_le_mul (pow_le_pow_right₀ one_le_two hcard) (mul_le_mul_of_nonneg_left (w1.trans ?_) hC) ?_
            (by positivity)
          · exact mul_le_mul_of_nonneg_left w2 (by positivity)
          · have := pdens_nonneg (n := n) (j := j)
            positivity
      _ = _ := by rw [hX]; ring
  simp only [walk]
  rw [P_sum _ _ fun (z : Fin (m + 1) → Fin n ⊕ Fin n) G => ∏ t : Fin (m + 1),
        Dm j G (z t) (Fin.snoc (α := fun _ => Fin n ⊕ Fin n) (Fin.tail z) (z 0) t)]
  refine (sum_le_sum fun z _ => each z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_image_weight hn (m + 1)) X0).trans_eq ?_
  rw [hX, ← hm, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

lemma trace_nonneg (k : ℕ) (G : Bip n) : 0 ≤ (Dm j G ^ (k + k)).trace := by
  have s2 : (Dm j G ^ k).transpose = Dm j G ^ k := by rw [Matrix.transpose_pow, Dm_symm]
  rw [pow_add, Matrix.trace]
  refine sum_nonneg fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_nonneg fun v _ => ?_
  have : (Dm j G ^ k) v u = (Dm j G ^ k) u v := congrFun (congrFun s2 u) v
  rw [this]
  exact mul_self_nonneg _

/-- If the norm bound fails, the trace is large. -/
lemma trace_ge {c : ℝ} (hc : 0 < c) (hj1 : 1 ≤ j) (hjn : j ≤ n) (m : ℕ) (G : Bip n) (h : ¬NormBound c n j G) :
    (c * (j : ℝ) ^ (2 / 3 : ℝ)) ^ (2 ^ m + 2 ^ m) ≤ (Dm j G ^ (2 ^ m + 2 ^ m)).trace := by
  set T := (Dm j G ^ (2 ^ m + 2 ^ m)).trace with hT
  set t := c * (j : ℝ) ^ (2 / 3 : ℝ) with ht
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have t0 : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  by_contra hlt
  push Not at hlt
  apply h
  intro x
  set S := ∑ u, x u ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have row : ∀ u, ∑ v, Ymat G (pdens n j) u v / n * x v = (∑ v, cen j G (u, v) * x v) / j := by
    intro u
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    unfold Ymat cen pdens
    split_ifs <;> field_simp
    ring
  have key : ∑ u, (∑ v, cen j G (u, v) * x v) ^ 2 ≤ t ^ 2 * S := by
    rcases S0.eq_or_lt with h0 | h0
    · have : ∀ u, x u = 0 := fun u => by
        have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm u (mem_univ u)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [← h0]
      simp [this]
    set r := Real.sqrt S with hr
    have r0 : 0 < r := Real.sqrt_pos.2 h0
    have r2 : r ^ 2 = S := Real.sq_sqrt S0
    set y : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) fun u => x u / r with hy
    have hy1 : ∑ u, y u ^ 2 = 1 := by
      simp only [hy, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_pow]
      rw [← sum_div, ← hS, r2, div_self h0.ne']; simp
    have h1 := OneFactorizations.MeanBound.norm_pow_le_frob (Dm j G) (Dm_symm G) y hy1 m
    rw [← hT] at h1
    have h2 : (∑ u, ((Dm j G).mulVec y) u ^ 2) ^ 2 ^ m < (t ^ 2) ^ 2 ^ m := by
      rw [← pow_mul, two_mul]
      exact h1.trans_lt hlt
    have h3 := lt_of_pow_lt_pow_left₀ _ (sq_nonneg t) h2
    have e : ∑ u, ((Dm j G).mulVec y) u ^ 2 = (∑ u, (∑ v, cen j G (u, v) * x v) ^ 2) / r ^ 2 := by
      rw [Fintype.sum_sum_type, sum_div]
      have z : ∀ u : Fin n, ((Dm j G).mulVec y) (Sum.inr u) = 0 := by
        intro u
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy, Dm, Opp]
      simp only [z]
      rw [sum_congr rfl fun u _ => zero_pow two_ne_zero, sum_const_zero, add_zero]
      refine sum_congr rfl fun u _ => ?_
      rw [← div_pow]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy, Dm_lr, Dm_ll, Sum.elim_inl,
        Sum.elim_inr, mul_zero, sum_const_zero, zero_add]
      rw [sum_div]
      exact sum_congr rfl fun v _ => by ring
    rw [e, r2, div_lt_iff₀ h0] at h3
    exact h3.le
  rw [sum_congr rfl fun u _ => by rw [row u, div_pow], ← sum_div, div_le_iff₀ (pow_pos hj0 2)]
  refine key.trans_eq ?_
  have e : t = c * (j : ℝ) ^ (-(1 / 3 : ℝ)) * j := by
    rw [ht, mul_assoc]
    congr 1
    nth_rewrite 3 [← Real.rpow_one (j : ℝ)]
    rw [← Real.rpow_add hj0]
    norm_num
  rw [e]; ring

/-- `j ≥ n^{1/200} / 2` when `bsize ≤ j + 1`. -/
lemma rpow_le_of_bsize : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j ∧ 1 ≤ j := by
  filter_upwards [tendsto_bsize.eventually_ge_atTop 4] with n hn j hj
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := Nat.lt_floor_add_one _
  have h2 : (bsize n : ℝ) ≤ j + 1 := by exact_mod_cast hj
  have h3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
  exact ⟨by linarith, by omega⟩

set_option linter.constructorNameAsVariable false in
/-- **The norm tail of uniform regular bipartite graphs.** -/
theorem stepNormRegular : StepNormRegular := by
  intro cm c hc K
  obtain ⟨m, hm⟩ : ∃ m, 600 * (K + 1) ≤ 2 ^ m := ⟨_, Nat.lt_two_pow_self.le⟩
  set k := 2 ^ m with hk
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  obtain ⟨C, A, hC, hmom⟩ := mom_all cm (k + k)
  set C1 : ℝ := 4 ^ (k + k) * C * ((k + k).factorial : ℝ) with hC1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have C10 : 0 ≤ C1 := by positivity
  refine ⟨C1 * 2 ^ (200 * (K + 1)) / c ^ (k + k), ?_⟩
  filter_upwards [eventually_ge_atTop A, rpow_le_of_bsize] with n hnA hb j hbj hjn
  obtain ⟨hNj, hj1⟩ := hb j hbj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have tr := trace_le hC0 hk1 (hmom n j hnA hj1 hjn) hj1 hjn
  rw [← hC1] at tr
  set t := c * (j : ℝ) ^ (2 / 3 : ℝ) with ht
  have t0 : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  rw [← EL_apply]
  set S := EL n j (fun G => if NormBound c n j G then (0 : ℝ) else 1) with hS
  have markov : S * t ^ (k + k) ≤ C1 * n * (j : ℝ) ^ k := by
    refine le_trans ?_ tr
    rw [mul_comm, hS, ← P_mul]
    refine EL_mono fun G _ => ?_
    split_ifs with h
    · rw [mul_zero]; exact trace_nonneg k G
    · rw [mul_one]; exact trace_ge hc hj1 hjn m G h
  have S0 : 0 ≤ S := by
    have := EL_mono (n := n) (j := j) (f := fun _ => 0) (g := fun G => if NormBound c n j G then (0 : ℝ) else 1)
      fun G _ => by split_ifs <;> norm_num
    rwa [P_zero] at this
  have low : c ^ (k + k) * ((j : ℝ) ^ k * (j : ℝ) ^ (200 * (K + 1))) ≤ t ^ (k + k) := by
    rw [ht, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← pow_add, ← Real.rpow_natCast ((j : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hj0.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hj1r ?_
    have : (600 * ((K : ℝ) + 1)) ≤ k := by exact_mod_cast hm
    push_cast
    linarith
  have big : (n : ℝ) ^ (K + 1) ≤ 2 ^ (200 * (K + 1)) * (j : ℝ) ^ (200 * (K + 1)) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hNj (200 * (K + 1))
    rw [mul_pow] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 200)), ← Real.rpow_mul hn0.le]
    congr 1
    push_cast; ring
  have h1 := (mul_le_mul_of_nonneg_left low S0).trans markov
  have J0 : 0 < (j : ℝ) ^ (200 * (K + 1)) := by positivity
  generalize (j : ℝ) ^ (200 * (K + 1)) = J at h1 J0 big
  have h2 : S * c ^ (k + k) * J ≤ C1 * n := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hj0 k)
    exact le_trans (le_of_eq (by ring)) h1
  have h3 : S * c ^ (k + k) * (n : ℝ) ^ K ≤ C1 * 2 ^ (200 * (K + 1)) := by
    refine le_of_mul_le_mul_right ?_ hn0
    have a := mul_le_mul_of_nonneg_left big (mul_nonneg S0 (pow_nonneg hc.le (k + k)))
    have b := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (200 * (K + 1)) by positivity)
    rw [pow_succ] at a
    exact le_trans (le_of_eq (by ring)) (a.trans (le_trans (le_of_eq (by ring)) (b.trans_eq (by ring))))
  rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) h3

end

end LatinSeq.Moments
