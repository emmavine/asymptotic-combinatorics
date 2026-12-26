module

public import Schedules.T2D
public import Schedules.LotFTransfer

/-!
# Theorem 2: the change of law
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix Sequential

variable {N a k : ℕ} {h : List (Perm (Fin N))} {θ : ℝ}

theorem exp_le_quad (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have E1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with c | c
  · have q := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le c)).2
    have m := mul_le_mul_of_nonneg_left E1 (sq_nonneg x)
    linarith
  have x2 : |x| ≤ x ^ 2 := by
    rw [← sq_abs x, sq]; exact le_mul_of_one_le_left (abs_nonneg x) c.le
  rcases le_or_gt 0 x with s | s
  · rw [abs_of_nonneg s] at c x2 ⊢
    have m := mul_le_mul_of_nonneg_right (show 1 ≤ x ^ 2 by linarith) (Real.exp_pos x).le
    linarith
  · have e1 : Real.exp x ≤ 1 := by rw [Real.exp_le_one_iff]; exact s.le
    have e2 : -x ≤ x ^ 2 := by rwa [abs_of_neg s] at x2
    have m := mul_le_mul_of_nonneg_left E1 (sq_nonneg x)
    linarith

theorem YA_le_tN (w : Short N a h) (σ : Perm (Fin N)) : YA (range a) h σ ≤ (h.length : ℝ) * N := by
  have c : ∀ x : Fin N, (Dxy h σ x (σ x) : ℝ) ≤ h.length := by
    intro x
    unfold Dxy
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  rw [YA_eq w]
  refine (sum_le_sum fun x _ => c x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **The moment generating function of one step.** -/
theorem ex_mgf (w : Short N a h) (tail : (N : ℝ) ^ 8 ≤ 10 ^ kk N) (hθ : |θ| ≤ 1 / 4) :
    ex (hostGraph h) (fun σ => Real.exp (θ / N * (YA (range a) h σ - Bst (range a) h))) ≤
      1 + 10 ^ 18 * θ ^ 2 / N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  have ne := w.ne
  set G := hostGraph h with hG
  set B := Bst (range a) h with hB
  obtain ⟨B0, BN⟩ := Bst_le_N w
  rw [← hB] at B0 BN
  set k := kk N with hk
  have tN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast w.sizes.small
  have pow10 : (0 : ℝ) < (10 * N) ^ k := pow_pos (by positivity) _
  -- pointwise
  have pt : ∀ σ : Perm (Fin N), Real.exp (θ / N * (YA (range a) h σ - B)) ≤
      1 + θ / N * (YA (range a) h σ - B) + θ ^ 2 / (N : ℝ) ^ 2 *
        (27 * (YA (range a) h σ - B) ^ 2 + Real.exp (YA (range a) h σ / N)
          + (N : ℝ) ^ 8 / (10 * N) ^ k * YA (range a) h σ ^ k) := by
    intro σ
    set Y := YA (range a) h σ with hY
    have Y0 : 0 ≤ Y := by
      rw [hY, YA_eq w]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    have YtN : Y ≤ (h.length : ℝ) * N := hY ▸ YA_le_tN w σ
    refine (exp_le_quad _).trans (add_le_add le_rfl ?_)
    have e : (θ / N * (Y - B)) ^ 2 = θ ^ 2 / (N : ℝ) ^ 2 * (Y - B) ^ 2 := by ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set x := |θ / N * (Y - B)| with hx
    have xle : x ≤ |Y - B| / (4 * N) := by
      rw [hx, abs_mul, abs_div, abs_of_pos hN0]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ hN0.le) (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    have eY0 : 0 ≤ Real.exp (Y / N) := (Real.exp_pos _).le
    have last0 : 0 ≤ (N : ℝ) ^ 8 / (10 * N) ^ k * Y ^ k := by positivity
    rcases le_or_gt Y (10 * N) with c | c
    · have d : |Y - B| ≤ 10 * N := by rw [abs_le]; constructor <;> linarith
      have x3 : x ≤ 3 := by
        refine xle.trans ?_
        rw [div_le_iff₀ (by positivity)]; linarith
      have e3 : Real.exp x ≤ 27 := by
        refine (Real.exp_le_exp.2 x3).trans ?_
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by
          have := Real.exp_one_lt_d9; linarith) 3).trans (by norm_num)
      have m := mul_le_mul_of_nonneg_left e3 (sq_nonneg (Y - B))
      linarith
    · have tle : (h.length : ℝ) * N ≤ (N : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
      have z2 : (Y - B) ^ 2 ≤ (N : ℝ) ^ 4 := by
        have d : |Y - B| ≤ (N : ℝ) ^ 2 := by
          rw [abs_le]
          have : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
          constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) d 2
        rw [sq_abs] at this
        exact this.trans (le_of_eq (by ring))
      have xu : x ≤ Y / N / 2 := by
        refine xle.trans ?_
        have d : |Y - B| ≤ 2 * Y := by rw [abs_le]; constructor <;> linarith
        refine (div_le_div_of_nonneg_right d (by positivity)).trans (le_of_eq ?_)
        ring
      have one : 1 ≤ Y ^ k / (10 * N) ^ k := by
        rw [le_div_iff₀ pow10, one_mul]
        exact pow_le_pow_left₀ (by positivity) c.le _
      set E := Real.exp (Y / N / 2) with hE
      have E2 : E ^ 2 = Real.exp (Y / N) := by
        rw [hE, ← Real.exp_nat_mul]; push_cast; ring_nf
      have N4 : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN0 4
      -- AM-GM
      have amgm : (N : ℝ) ^ 4 * E ≤ (E ^ 2 + (N : ℝ) ^ 8) / 2 := by
        have := sq_nonneg (E - (N : ℝ) ^ 4)
        have e8 : ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
        nlinarith
      have s1 : (Y - B) ^ 2 * Real.exp x ≤ (N : ℝ) ^ 4 * E :=
        mul_le_mul z2 (Real.exp_le_exp.2 xu) (Real.exp_pos _).le N4.le
      have s2 : (N : ℝ) ^ 8 ≤ (N : ℝ) ^ 8 / (10 * N) ^ k * Y ^ k := by
        have := mul_le_mul_of_nonneg_left one (pow_nonneg hN0.le 8)
        rw [mul_one] at this
        exact this.trans (le_of_eq (by ring))
      have q := sq_nonneg (Y - B)
      have N8 : (0 : ℝ) ≤ (N : ℝ) ^ 8 := pow_nonneg hN0.le _
      rw [E2] at amgm
      linarith
  have m := ex_mono (G := G) (f := fun σ => Real.exp (θ / N * (YA (range a) h σ - B)))
    (g := fun σ => 1 + θ / N * (YA (range a) h σ - B) + θ ^ 2 / (N : ℝ) ^ 2 *
        (27 * (YA (range a) h σ - B) ^ 2 + Real.exp (YA (range a) h σ / N)
          + (N : ℝ) ^ 8 / (10 * N) ^ k * YA (range a) h σ ^ k)) fun σ _ => pt σ
  have centre : ex G (fun σ => YA (range a) h σ - B) = 0 := by
    have : (fun σ => YA (range a) h σ - B) = fun σ => YA (range a) h σ + -B := by
      funext σ; ring
    rw [this, ex_add, ex_const ne, ← Bst_eq, ← hB]; ring
  rw [ex_add, ex_add, ex_const ne, ex_const_mul (G := G) (θ / N), centre, mul_zero, add_zero,
    ex_const_mul (G := G) (θ ^ 2 / (N : ℝ) ^ 2), ex_add, ex_add, ex_const_mul (G := G) 27,
    ex_const_mul (G := G) ((N : ℝ) ^ 8 / (10 * N) ^ k)] at m
  refine m.trans (add_le_add le_rfl ?_)
  have v : ex G (fun σ => (YA (range a) h σ - B) ^ 2) ≤ 10000000000000000 * N := ex_var_le_N w
  have ee : ex G (fun σ => Real.exp (YA (range a) h σ / N)) ≤ 2 := ex_exp_le w
  have mo : ex G (fun σ => YA (range a) h σ ^ k) ≤ (N : ℝ) ^ k := moment_le w
  have tl : (N : ℝ) ^ 8 / (10 * N) ^ k * ex G (fun σ => YA (range a) h σ ^ k) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left mo (by positivity)).trans ?_
    rw [mul_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right tail (by positivity)
  have tot : 27 * ex G (fun σ => (YA (range a) h σ - B) ^ 2) + ex G (fun σ => Real.exp (YA (range a) h σ / N))
      + (N : ℝ) ^ 8 / (10 * N) ^ k * ex G (fun σ => YA (range a) h σ ^ k) ≤ 10 ^ 18 * N := by
    linarith
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The increment of the martingale. -/
noncomputable def xiT (θ : ℝ) (a : ℕ) (h : List (Perm (Fin N))) (σ : Perm (Fin N)) : ℝ :=
  θ / N * (YA (range a) h σ - Bst (range a) h)

theorem E_exp_path (b : Big N) (ha : 1000 * a ≤ N) (tail : (N : ℝ) ^ 8 ≤ 10 ^ kk N) (hθ : |θ| ≤ 1 / 4) :
    ∀ n ≤ a, (qKern N).E n (fun l => Real.exp (pathSum (xiT θ a) l)) [] ≤ (1 + 10 ^ 18 * θ ^ 2 / N) ^ n := by
  have c0 : (0 : ℝ) ≤ 1 + 10 ^ 18 * θ ^ 2 / N := by positivity
  intro n
  induction n with
  | zero =>
    intro _
    have : pathSum (xiT (N := N) θ a) [] = 0 := by simp [pathSum]
    simp [Kern.E, this]
  | succ n ih =>
    intro hn
    rw [Kern.E_succ_real, pow_succ']
    have s : Sizes N n := ⟨b.large, by omega⟩
    refine (E_mono_sched' (N := N) (g := fun l => (1 + 10 ^ 18 * θ ^ 2 / N) * Real.exp (pathSum (xiT θ a) l))
      s b.even fun l hl sl => ?_).trans ?_
    · have w : Short N a l := ⟨sl, by omega, b, ha⟩
      rw [mean_qKern w.ne]
      have e : ∀ x, Real.exp (pathSum (xiT θ a) (l ++ [x])) =
          Real.exp (pathSum (xiT θ a) l) * Real.exp (xiT θ a l x) := by
        intro x; rw [pathSum_append, Real.exp_add]
      have r : (∑ x ∈ nextSet l, Real.exp (pathSum (xiT θ a) (l ++ [x]))) / ((nextSet l).card : ℝ) =
          Real.exp (pathSum (xiT θ a) l) * ex (hostGraph l) (fun x => Real.exp (xiT θ a l x)) := by
        rw [sum_congr rfl fun x _ => e x, ← mul_sum]
        unfold ex nextSet
        rw [mul_div_assoc]
      rw [r, mul_comm]
      exact mul_le_mul_of_nonneg_right (ex_mgf w tail hθ) (Real.exp_pos _).le
    · have e : (qKern N).E n (fun l => (1 + 10 ^ 18 * θ ^ 2 / N) * Real.exp (pathSum (xiT θ a) l)) [] =
          (1 + 10 ^ 18 * θ ^ 2 / N) * (qKern N).E n (fun l => Real.exp (pathSum (xiT θ a) l)) [] := by
        rw [E_qKern_eq, E_qKern_eq, mul_sum]
        exact sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) c0

/-- Where the uniform law charges a path, the sequential law is the product of the weights. -/
theorem seq_eq_of_pos {t : ℕ} (ht : t ≤ N - 1) (σ : Fin t → Perm (Fin N)) (hu : 0 < uniformLaw N t σ) :
    seqLaw N t σ = pathWeight σ ∧ 0 < pathWeight σ := by
  classical
  rw [uniformLaw_eq_card ht] at hu
  have ne : ((factorizations N).filter fun F => (fun i : Fin t => ext F i) = σ).Nonempty := by
    by_contra c
    rw [not_nonempty_iff_eq_empty] at c
    rw [c] at hu
    simp at hu
  obtain ⟨F, hF⟩ := ne
  obtain ⟨mF, e⟩ := mem_filter.1 hF
  have Fo := mem_factorizations.1 mF
  have lt : ∀ i : Fin t, (i : ℕ) < N - 1 := fun i => lt_of_lt_of_le i.2 ht
  have sig : ∀ i : Fin t, σ i = F ⟨i, lt i⟩ := by
    intro i; rw [← e]; exact ext_of_lt F (lt i)
  have sch : IsSchedule σ := by
    refine ⟨fun i => ?_, fun i j ij v q => ?_⟩
    · rw [sig]; exact Fo.1 _
    · rw [sig, sig] at q
      have m1 := Fo.1 ⟨i, lt i⟩
      obtain ⟨c, -, un⟩ := Fo.2 v (F ⟨i, lt i⟩ v) (m1.1 v).symm
      have a1 := un ⟨i, lt i⟩ rfl
      have a2 := un ⟨j, lt j⟩ q.symm
      have := congrArg Fin.val (a1.trans a2.symm)
      exact ij (Fin.ext this)
  have le := seqLaw_le_pathWeight σ
  have pos : 0 < seqLaw N t σ := by
    unfold seqLaw
    rw [if_pos sch]
    refine prod_pos fun i _ => inv_pos.2 ?_
    have : Nonempty {τ : Perm (Fin N) // IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v} :=
      ⟨⟨σ i, sch.1 i, fun j hj v => sch.2 i j hj.ne' v⟩⟩
    have c : 0 < available σ i := by
      unfold available
      exact Nat.card_pos
    exact_mod_cast c
  have eq : seqLaw N t σ = pathWeight σ := by
    unfold seqLaw pathWeight
    rw [if_pos sch]
    refine prod_congr rfl fun i _ => ?_
    have hl : ∀ τ, τ ∈ (List.ofFn σ).take i ↔ ∃ j < i, σ j = τ := by
      intro τ
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨j, hj, e⟩
        have hj' : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        exact ⟨⟨j, hj'.trans i.2⟩, hj', by rw [← e]; simp⟩
      · rintro ⟨j, hj, e⟩
        have hj' : (j : ℕ) < i := hj
        exact ⟨j, by simp [hj'], by rw [← e]; simp⟩
    have hm : ∀ τ ∈ (List.ofFn σ).take i, IsMatching τ := by
      intro τ hτ
      obtain ⟨j, -, rfl⟩ := (hl τ).1 hτ
      exact sch.1 j
    have hmem : ∀ τ, τ ∈ nextSet ((List.ofFn σ).take i) ↔ IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v := by
      intro τ
      rw [mem_nextSet_matching hm]
      refine and_congr_right fun _ => ⟨fun h j hj => h _ ((hl _).2 ⟨j, hj, rfl⟩), fun h τ' hτ' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hl τ').1 hτ'
      exact h j hj
    have hin : σ i ∈ nextSet ((List.ofFn σ).take i) := (hmem _).2 ⟨sch.1 i, fun j hj v => sch.2 i j hj.ne' v⟩
    have hc : available σ i = (nextSet ((List.ofFn σ).take i)).card := by
      unfold available
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext τ; simp [hmem]
    simp only [qKern]
    rw [if_pos ⟨_, hin⟩, if_pos hin, hc]
  exact ⟨eq, eq ▸ pos⟩

/-- **The entropy inequality.** -/
theorem dv {t : ℕ} (ht : t ≤ N - 1) (ne : (factorizations N).Nonempty) (f : (Fin t → Perm (Fin N)) → ℝ) :
    ∑ σ, uniformLaw N t σ * f σ ≤ relEnt N t + Real.log (∑ σ, pathWeight σ * Real.exp (f σ)) := by
  set Z := ∑ σ : Fin t → Perm (Fin N), pathWeight σ * Real.exp (f σ) with hZ
  have term0 : ∀ σ : Fin t → Perm (Fin N), 0 ≤ pathWeight σ * Real.exp (f σ) :=
    fun σ => mul_nonneg (pathWeight_nonneg σ) (Real.exp_pos _).le
  have Z0 : 0 < Z := by
    have s1 := sum_pathWeight N t
    have ex1 : ∃ σ : Fin t → Perm (Fin N), 0 < pathWeight σ := by
      by_contra c
      push Not at c
      have : ∑ σ : Fin t → Perm (Fin N), pathWeight σ ≤ 0 := sum_nonpos fun σ _ => c σ
      linarith
    obtain ⟨σ, hσ⟩ := ex1
    exact sum_pos' (fun σ _ => term0 σ) ⟨σ, mem_univ _, mul_pos hσ (Real.exp_pos _)⟩
  have pt : ∀ σ : Fin t → Perm (Fin N), uniformLaw N t σ * f σ ≤
      uniformLaw N t σ * Real.log (uniformLaw N t σ / seqLaw N t σ)
        + (pathWeight σ * Real.exp (f σ) / Z - uniformLaw N t σ) + uniformLaw N t σ * Real.log Z := by
    intro σ
    rcases (uniformLaw_nonneg N t σ).lt_or_eq with u | u
    swap
    · rw [← u]
      simp only [zero_mul, zero_add, sub_zero, add_zero]
      exact div_nonneg (term0 σ) Z0.le
    obtain ⟨e, p⟩ := seq_eq_of_pos ht σ u
    set U := uniformLaw N t σ
    rw [e]
    set P := pathWeight σ
    have y0 : 0 < P * Real.exp (f σ) / (Z * U) := div_pos (mul_pos p (Real.exp_pos _)) (mul_pos Z0 u)
    have l := Real.log_le_sub_one_of_pos y0
    rw [Real.log_div (mul_pos p (Real.exp_pos _)).ne' (mul_pos Z0 u).ne', Real.log_mul p.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_mul Z0.ne' u.ne'] at l
    rw [Real.log_div u.ne' p.ne']
    have m := mul_le_mul_of_nonneg_left l u.le
    have c : U * (P * Real.exp (f σ) / (Z * U) - 1) = P * Real.exp (f σ) / Z - U := by
      field_simp
    rw [c] at m
    linarith
  refine (sum_le_sum fun σ _ => pt σ).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← hZ, ← sum_mul,
    sum_uniformLaw_one ht ne, div_self Z0.ne']
  unfold relEnt
  ring

theorem rounds_take {t s : ℕ} (ts : t ≤ s) (F : Fin (N - 1) → Perm (Fin N)) :
    (rounds s F).take t = rounds t F := by
  refine List.ext_getElem (by simp [rounds, ts]) fun i h1 h2 => ?_
  simp [rounds]

theorem pathSum_rounds (ξ : List (Perm (Fin N)) → Perm (Fin N) → ℝ) (s : ℕ) (F : Fin (N - 1) → Perm (Fin N)) :
    pathSum ξ (rounds s F) = ∑ t ∈ range s, ξ (rounds t F) (ext F t) := by
  induction s with
  | zero =>
    rw [sum_range_zero, show rounds 0 F = [] by simp [rounds]]
    exact sum_eq_zero fun t _ => absurd t.2 (by simp)
  | succ s ih =>
    have e : rounds (s + 1) F = rounds s F ++ [ext F s] := by
      unfold rounds
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [e, pathSum_append, ih, sum_range_succ]

/-- `|E_U Σ_{t<a} (Y_t − B_t)|` in terms of the relative entropy. -/
theorem EU_martingale (b : Big N) (ha : 1000 * a ≤ N) (ak : a ≤ k) (hk : k ≤ N - 1)
    (ne : (factorizations N).Nonempty) (tail : (N : ℝ) ^ 8 ≤ 10 ^ kk N) (hθ : |θ| ≤ 1 / 4) :
    θ / N * EU N (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - Bst (range a) (rounds t F))) ≤
      relEnt N k + a * (10 ^ 18 * θ ^ 2 / N) := by
  set f : (Fin k → Perm (Fin N)) → ℝ := fun σ => pathSum (xiT θ a) ((List.ofFn σ).take a) with hf
  have d := dv hk ne f
  have lhs : ∑ σ, uniformLaw N k σ * f σ =
      θ / N * EU N (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - Bst (range a) (rounds t F))) := by
    have s := sum_uniformLaw (N := N) hk f
    simp only [smul_eq_mul] at s
    rw [s]
    have e : ∀ F : Fin (N - 1) → Perm (Fin N), f (fun i : Fin k => ext F i) =
        θ / N * ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - Bst (range a) (rounds t F)) := by
      intro F
      rw [hf]
      dsimp only
      rw [show List.ofFn (fun i : Fin k => ext F i) = rounds k F from rfl, rounds_take ak, pathSum_rounds, mul_sum]
      rfl
    simp only [e]
    unfold EU
    rw [smul_eq_mul, smul_eq_mul, ← mul_sum]
    ring
  have Zle : ∑ σ, pathWeight σ * Real.exp (f σ) ≤ (1 + 10 ^ 18 * θ ^ 2 / N) ^ a := by
    have e1 : ∑ σ, pathWeight σ * Real.exp (f σ) =
        (qKern N).E k (fun l => Real.exp (pathSum (xiT θ a) (l.take a))) [] := by
      rw [E_qKern_eq]
      exact sum_congr rfl fun σ _ => (smul_eq_mul _ _).symm
    rw [e1, Kern.E_take (qKern N) ak (fun l => Real.exp (pathSum (xiT θ a) l))]
    exact E_exp_path b ha tail hθ a le_rfl
  have Z0 : 0 < ∑ σ : Fin k → Perm (Fin N), pathWeight σ * Real.exp (f σ) := by
    have s1 := sum_pathWeight N k
    have ex1 : ∃ σ : Fin k → Perm (Fin N), 0 < pathWeight σ := by
      by_contra c
      push Not at c
      have : ∑ σ : Fin k → Perm (Fin N), pathWeight σ ≤ 0 := sum_nonpos fun σ _ => c σ
      linarith
    obtain ⟨σ, hσ⟩ := ex1
    exact sum_pos' (fun σ _ => mul_nonneg (pathWeight_nonneg σ) (Real.exp_pos _).le)
      ⟨σ, mem_univ _, mul_pos hσ (Real.exp_pos _)⟩
  have lg : Real.log (∑ σ, pathWeight σ * Real.exp (f σ)) ≤ a * (10 ^ 18 * θ ^ 2 / N) := by
    refine (Real.log_le_log Z0 Zle).trans ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have p : (0 : ℝ) < 1 + 10 ^ 18 * θ ^ 2 / N := by positivity
    have := Real.log_le_sub_one_of_pos p
    linarith
  rw [lhs] at d
  linarith

end Schedules
