module

public import OneFactorizations.CentredMoments.Bound
public import OneFactorizations.ColourNorm.ZeroReduction

@[expose] public section

/-!
# The norm tail of uniform regular graphs, by the trace method

`E tr (A - p (J - I))^{2k} ≤ C N j^k` follows from the centred moments (`CentredMoments.moment_count`). Hence
`NormTailRegular` holds, with any constant in front of `j^{-1/3}`, one degree below `bsize` included.
-/

namespace OneFactorizations.MeanBound

open Finset Filter OneFactorizations.Inclusion OneFactorizations.CentredMoments
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-- `A - p (J - I)`. -/
def Bm (N j : ℕ) (G : SimpleGraph (Fin N)) (u v : Fin N) : ℝ :=
  if u = v then 0 else cen j G s(u, v)

/-- The norm bound with a constant `c`. -/
def NormBoundC (c : ℝ) (n j : ℕ) (G : SimpleGraph (Fin (2 * n))) : Prop :=
  ∀ x : Fin (2 * n) → ℝ,
    ∑ u, (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * x v) ^ 2 ≤
      (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2

/-! ## Powers of a symmetric matrix -/

/-- `‖B x‖^{2·2^m} ≤ ‖x‖^{2(2^m - 1)} ‖B^{2^m} x‖^2` for symmetric `B`. -/
lemma norm_pow_le {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ)
    (hB : B.transpose = B) (x : α → ℝ) (hx : ∑ u, x u ^ 2 = 1) (m : ℕ) :
    (∑ u, (B.mulVec x) u ^ 2) ^ 2 ^ m ≤ ∑ u, ((B ^ 2 ^ m).mulVec x) u ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set C := B ^ 2 ^ m with hC
    have hCs : C.transpose = C := by rw [hC, Matrix.transpose_pow, hB]
    have e : B ^ 2 ^ (m + 1) = C * C := by rw [hC, ← pow_add, pow_succ, mul_two]
    have h1 : ∑ u, (C.mulVec x) u ^ 2 = ∑ u, x u * ((C * C).mulVec x) u := by
      have : dotProduct (C.mulVec x) (C.mulVec x) = dotProduct x ((C * C).mulVec x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x C, ← Matrix.mulVec_transpose, hCs]
      simpa [dotProduct, sq] using this
    have h2 := sum_mul_sq_le_sq_mul_sq univ x ((C * C).mulVec x)
    rw [← h1, hx, one_mul] at h2
    rw [e, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _) ih 2).trans h2

/-- `‖B x‖^{2k} ≤ tr B^{2k} ‖x‖^{2k}`, `k = 2^m`. -/
lemma norm_pow_le_frob {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ)
    (hB : B.transpose = B) (x : α → ℝ) (hx : ∑ u, x u ^ 2 = 1) (m : ℕ) :
    (∑ u, (B.mulVec x) u ^ 2) ^ 2 ^ m ≤ (B ^ (2 ^ m + 2 ^ m)).trace := by
  refine (norm_pow_le B hB x hx m).trans ?_
  set C := B ^ 2 ^ m with hC
  have hCs : C.transpose = C := by rw [hC, Matrix.transpose_pow, hB]
  have h : ∀ u, (C.mulVec x) u ^ 2 ≤ ∑ v, C u v ^ 2 := by
    intro u
    have := sum_mul_sq_le_sq_mul_sq univ (fun v => C u v) x
    rw [hx, mul_one] at this
    exact this
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  rw [pow_add, ← hC, Matrix.trace]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun v _ => ?_
  have : C v u = C u v := by
    have := congrFun (congrFun hCs u) v
    exact this
  rw [this, sq]

/-- Powers as sums over walks. -/
lemma pow_apply_walk {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (m : ℕ) :
    ∀ u v : α, (B ^ (m + 1)) u v =
      ∑ w : Fin m → α, ∏ t : Fin (m + 1),
        B (Fin.cons (α := fun _ => α) u w t) (Fin.snoc (α := fun _ => α) w v t) := by
  induction m with
  | zero =>
    intro u v
    rw [show B ^ (0 + 1) = B from pow_one B, Fintype.sum_unique, Fin.prod_univ_one]
    rfl
  | succ m ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [ih x v, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fin.prod_univ_succ (n := m + 1)]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    have e : (Fin.consEquiv fun _ : Fin (m + 1) => α) (x, w) = Fin.cons x w := rfl
    rw [e, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, Fin.cons_succ]

/-! ## Walks -/

/-- A walk visits at most one more vertex than it uses edges. -/
lemma card_walk_le {α : Type*} [DecidableEq α] (m : ℕ) (z : Fin (m + 1) → α) :
    (univ.image z).card ≤ (univ.image fun t : Fin m => s(z t.castSucc, z t.succ)).card + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih fun t : Fin (m + 1) => z t.castSucc
    have ev : univ.image z = insert (z (Fin.last _)) (univ.image fun t : Fin (m + 1) => z t.castSucc) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨t, rfl⟩
        induction t using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast t => exact Or.inr ⟨t, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
    have ee : (univ.image fun t : Fin (m + 1) => s(z t.castSucc, z t.succ)) =
        insert s(z (Fin.last m).castSucc, z (Fin.last _))
          (univ.image fun t : Fin m => s(z t.castSucc.castSucc, z t.succ.castSucc)) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨t, rfl⟩
        induction t using Fin.lastCases with
        | last => exact Or.inl (by rw [Fin.succ_last])
        | cast t => exact Or.inr ⟨t, by rw [Fin.succ_castSucc]⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨Fin.last m, by rw [Fin.succ_last]⟩
        · exact ⟨t.castSucc, by rw [Fin.succ_castSucc]⟩
    rw [ev, ee]
    by_cases hz : z (Fin.last _) ∈ univ.image fun t : Fin (m + 1) => z t.castSucc
    · rw [insert_eq_of_mem hz]
      exact h.trans (Nat.add_le_add_right (card_le_card (subset_insert _ _)) 1)
    · have hne : s(z (Fin.last m).castSucc, z (Fin.last _)) ∉
          univ.image fun t : Fin m => s(z t.castSucc.castSucc, z t.succ.castSucc) := by
        intro hm
        obtain ⟨t, _, ht⟩ := mem_image.1 hm
        have : z (Fin.last _) ∈ s(z t.castSucc.castSucc, z t.succ.castSucc) := by
          rw [ht]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.1 this with h' | h' <;>
          exact hz (mem_image.2 ⟨_, mem_univ _, h'.symm⟩)
      rw [card_insert_of_notMem hz, card_insert_of_notMem hne]
      exact Nat.add_le_add_right h 1

/-- `∑_z N^{-|image z|}` is bounded. -/
lemma sum_image_weight (hN : 0 < N) (m : ℕ) :
    ∑ z : Fin m → Fin N, ((N : ℝ) ^ (univ.image z).card)⁻¹ ≤ (m.factorial : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin N).sum_comp, Fintype.sum_prod_type_right]
    have key : ∀ z : Fin m → Fin N,
        ∑ x : Fin N, ((N : ℝ) ^ (univ.image (Fin.cons (α := fun _ => Fin N) x z)).card)⁻¹ ≤
          (m + 1) * ((N : ℝ) ^ (univ.image z).card)⁻¹ := by
      intro z
      set S := univ.image z with hS
      have im : ∀ x : Fin N, univ.image (Fin.cons (α := fun _ => Fin N) x z) = insert x S := by
        intro x
        ext y
        simp only [mem_image, mem_univ, true_and, mem_insert, hS]
        constructor
        · rintro ⟨t, rfl⟩
          cases t using Fin.cases with
          | zero => exact Or.inl rfl
          | succ t => exact Or.inr ⟨t, by rw [Fin.cons_succ]⟩
        · rintro (rfl | ⟨t, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t.succ, by rw [Fin.cons_succ]⟩
      simp only [im]
      have hSm : S.card ≤ m := card_image_le.trans (by simp)
      rw [← sum_add_sum_compl S]
      have a : ∑ x ∈ S, ((N : ℝ) ^ (insert x S).card)⁻¹ = S.card * ((N : ℝ) ^ S.card)⁻¹ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => by rw [insert_eq_of_mem hx]
      have b : ∑ x ∈ Sᶜ, ((N : ℝ) ^ (insert x S).card)⁻¹ ≤ ((N : ℝ) ^ S.card)⁻¹ := by
        have e : ∀ x ∈ Sᶜ, ((N : ℝ) ^ (insert x S).card)⁻¹ =
            ((N : ℝ) ^ S.card)⁻¹ * (N : ℝ)⁻¹ := fun x hx => by
          rw [card_insert_of_notMem (mem_compl.1 hx), pow_succ, mul_inv]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
        have hc : ((Sᶜ.card : ℕ) : ℝ) ≤ N := by
          have h := card_le_univ Sᶜ
          rw [Fintype.card_fin] at h
          exact_mod_cast h
        refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
        rw [mul_left_comm, mul_inv_cancel₀ hN0.ne', mul_one]
      rw [a]
      refine (add_le_add le_rfl b).trans ?_
      rw [add_one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hSm) (by positivity)) le_rfl
    refine (sum_le_sum fun z _ => key z).trans ?_
    rw [← mul_sum, Nat.factorial_succ]
    push_cast
    exact mul_le_mul_of_nonneg_left ih (by positivity)

/-! ## One walk -/

/-- `a^m = α a + β` with `|α| ≤ 1`, `|β| ≤ p`, for `m ≥ 2`. -/
lemma cen_pow (hp0 : 0 ≤ pr N j) (hp1 : pr N j ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    ∃ α β : ℝ, |α| ≤ 1 ∧ |β| ≤ pr N j ∧
      ∀ (G : SimpleGraph (Fin N)) (e), cen j G e ^ m = α * cen j G e + β := by
  set p := pr N j with hp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have q0 : 0 ≤ 1 - p := by linarith
  have pw : ∀ i, 1 ≤ i → (1 - p) ^ i + p ^ i ≤ 1 := by
    intro i hi
    have a := pow_le_of_le_one q0 (by linarith : 1 - p ≤ 1) (show i ≠ 0 by omega)
    have b := pow_le_of_le_one hp0 hp1 (show i ≠ 0 by omega)
    linarith
  have ab : ∀ i, |(1 - p) ^ i - (-p) ^ i| ≤ (1 - p) ^ i + p ^ i := by
    intro i
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg hp0]
  refine ⟨(1 - p) ^ (k + 2) - (-p) ^ (k + 2),
    p * (1 - p) * ((1 - p) ^ (k + 1) - (-p) ^ (k + 1)),
    (ab _).trans (pw _ (by omega)), ?_, fun G e => ?_⟩
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hp0 q0)]
    refine (mul_le_of_le_one_right (mul_nonneg hp0 q0)
      ((ab _).trans (pw _ (by omega)))).trans ?_
    exact mul_le_of_le_one_right hp0 (by linarith)
  · unfold cen ind
    rw [← hp]
    split_ifs
    · ring
    · rw [zero_sub]; ring

/-- The expectation of a product of powers of centred edge indicators. -/
lemma sum_prod_pow {C : ℝ} {E : ℕ} (hC : 0 ≤ C) (hj : 1 ≤ j) (hp0 : 0 ≤ pr N j)
    (hp1 : pr N j ≤ 1)
    (mom : ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ E →
      |Mo j H| ≤ C * pr N j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) * (regs N j).card)
    (H : Finset (Sym2 (Fin N))) (hH : NonLoop H) (hE : H.card ≤ E) (μ : Sym2 (Fin N) → ℕ)
    (hμ : ∀ e ∈ H, 1 ≤ μ e) :
    |∑ G ∈ regs N j, ∏ e ∈ H, cen j G e ^ μ e| ≤
      2 ^ H.card * C * pr N j ^ H.card *
        ((j : ℝ)⁻¹) ^ (((H.filter fun e => μ e = 1).card + 1) / 2) * (regs N j).card := by
  set p := pr N j with hp
  set H1 := H.filter fun e => μ e = 1 with hH1
  set H2 := H.filter fun e => ¬ μ e = 1 with hH2
  have h2 : ∀ e ∈ H2, ∃ c : ℝ × ℝ, |c.1| ≤ 1 ∧ |c.2| ≤ p ∧
      ∀ G : SimpleGraph (Fin N), cen j G e ^ μ e = c.1 * cen j G e + c.2 := by
    intro e he
    rw [hH2, mem_filter] at he
    have := hμ e he.1
    obtain ⟨α, β, a, b, h⟩ := cen_pow (N := N) (j := j) hp0 hp1 (m := μ e) (by omega)
    exact ⟨(α, β), a, b, fun G => h G e⟩
  choose! c hc1 hc2 hc3 using h2
  have dis : ∀ T ⊆ H2, Disjoint T H1 := by
    intro T hT
    refine disjoint_left.2 fun x hx hy => ?_
    have := (mem_filter.1 (hT hx)).2
    exact this (mem_filter.1 hy).2
  have card : H1.card + H2.card = H.card := by
    rw [hH1, hH2]; exact card_filter_add_card_filter_not _
  have expand : ∀ G : SimpleGraph (Fin N), ∏ e ∈ H, cen j G e ^ μ e =
      ∑ T ∈ H2.powerset, ((∏ e ∈ T, (c e).1) * ∏ e ∈ H2 \ T, (c e).2) *
        ∏ e ∈ T ∪ H1, cen j G e := by
    intro G
    rw [← prod_filter_mul_prod_filter_not H (fun e => μ e = 1), ← hH1, ← hH2]
    have a : ∏ e ∈ H1, cen j G e ^ μ e = ∏ e ∈ H1, cen j G e := by
      refine prod_congr rfl fun e he => ?_
      rw [(mem_filter.1 he).2, pow_one]
    have b : ∏ e ∈ H2, cen j G e ^ μ e = ∏ e ∈ H2, ((c e).1 * cen j G e + (c e).2) :=
      prod_congr rfl fun e he => hc3 e he G
    rw [a, b, prod_add, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [prod_mul_distrib, prod_union (dis T (mem_powerset.1 hT))]
    ring
  rw [sum_congr rfl fun G _ => expand G, sum_comm]
  set X : ℝ := C * p ^ H.card * ((j : ℝ)⁻¹) ^ ((H1.card + 1) / 2) * (regs N j).card with hX
  have each : ∀ T ∈ H2.powerset,
      |∑ G ∈ regs N j, ((∏ e ∈ T, (c e).1) * ∏ e ∈ H2 \ T, (c e).2) *
        ∏ e ∈ T ∪ H1, cen j G e| ≤ X := by
    intro T hT
    have hsub := mem_powerset.1 hT
    have subH : T ∪ H1 ⊆ H :=
      union_subset (hsub.trans (filter_subset _ _)) (filter_subset _ _)
    have cu : (T ∪ H1).card = T.card + H1.card := card_union_of_disjoint (dis T hsub)
    have m := mom (T ∪ H1) (fun e he => hH e (subH he)) ((card_le_card subH).trans hE)
    have eM : Mo j (T ∪ H1) = ∑ G ∈ regs N j, ∏ e ∈ T ∪ H1, cen j G e :=
      sum_congr rfl fun G _ => by rw [F_nil]
    rw [← mul_sum, abs_mul, ← eM]
    have co : |(∏ e ∈ T, (c e).1) * ∏ e ∈ H2 \ T, (c e).2| ≤ p ^ (H2.card - T.card) := by
      rw [abs_mul, abs_prod, abs_prod, ← card_sdiff_of_subset hsub]
      refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
        (prod_le_one₀ (fun _ _ => abs_nonneg _) fun e he => hc1 e (hsub he))).trans ?_
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        fun e he => hc2 e (mem_sdiff.1 he).1
    refine (mul_le_mul co m (abs_nonneg _) (pow_nonneg hp0 _)).trans ?_
    have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
    have hs1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
    have mono : ((j : ℝ)⁻¹) ^ (((T ∪ H1).card + 1) / 2) ≤ ((j : ℝ)⁻¹) ^ ((H1.card + 1) / 2) :=
      pow_le_pow_of_le_one hs hs1 (Nat.div_le_div_right (by omega))
    have pe : p ^ (H2.card - T.card) * p ^ (T ∪ H1).card = p ^ H.card := by
      rw [← pow_add, cu]
      congr 1
      have := card_le_card hsub
      omega
    have : p ^ (H2.card - T.card) * (C * p ^ (T ∪ H1).card *
        ((j : ℝ)⁻¹) ^ (((T ∪ H1).card + 1) / 2) * (regs N j).card) =
        C * p ^ H.card * ((j : ℝ)⁻¹) ^ (((T ∪ H1).card + 1) / 2) * (regs N j).card := by
      rw [← pe]; ring
    rw [this, hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono
      (mul_nonneg hC (pow_nonneg hp0 _))) (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have X0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
    rw [hX]; positivity
  have h2c : (2 : ℝ) ^ H2.card ≤ 2 ^ H.card := pow_le_pow_right₀ one_le_two (by omega)
  refine (mul_le_mul_of_nonneg_right h2c X0).trans_eq ?_
  rw [hX]; ring

/-! ## The trace -/

/-- `E tr B^{2k} ≤ C N j^k`, unnormalised. -/
lemma sum_trace_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → j + 2 ≤ 2 * n →
      ∑ G ∈ regs (2 * n) j, (Matrix.of (Bm (2 * n) j G) ^ (k + k)).trace ≤
        C * (2 * n : ℕ) * (j : ℝ) ^ k * (regs (2 * n) j).card := by
  obtain ⟨C, A, hC, hm⟩ := moment_count (k + k)
  obtain ⟨m, hm'⟩ : ∃ m, k + k = m + 1 := ⟨k + k - 1, by omega⟩
  refine ⟨4 ^ (k + k) * C * ((m + 1).factorial : ℝ), max A 1, by positivity,
    fun n j hn hj1 hj2 => ?_⟩
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  set N := 2 * n with hN
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  set p := pr N j with hp
  have hp0 : 0 ≤ p := div_nonneg hj0.le hd.le
  have hp1 : p ≤ 1 := by
    have : (j : ℝ) + 2 ≤ N := by exact_mod_cast hj2
    rw [hp, pr, div_le_one hd]; linarith
  have hNp : (N : ℝ) * p ≤ 2 * j := by
    rw [hp, pr, ← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  have walk : ∀ G : SimpleGraph (Fin N), (Matrix.of (Bm N j G) ^ (k + k)).trace =
      ∑ z : Fin (m + 1) → Fin N, ∏ t : Fin (m + 1),
        Bm N j G (z t) (Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) t) := by
    intro G
    rw [hm', Matrix.trace, ← (Fin.consEquiv fun _ : Fin (m + 1) => Fin N).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, pow_apply_walk]
    refine sum_congr rfl fun w _ => ?_
    have e : (Fin.consEquiv fun _ : Fin (m + 1) => Fin N) (u, w) = Fin.cons u w := rfl
    rw [e, Fin.tail_cons, Fin.cons_zero]
    rfl
  set X : ℝ := 4 ^ (k + k) * C * N * (j : ℝ) ^ k * (regs N j).card with hX
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have each : ∀ z : Fin (m + 1) → Fin N,
      ∑ G ∈ regs N j, ∏ t : Fin (m + 1),
          Bm N j G (z t) (Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) t) ≤
        X * ((N : ℝ) ^ (univ.image z).card)⁻¹ := by
    intro z
    set y : Fin (m + 1) → Fin N := Fin.snoc (α := fun _ => Fin N) (Fin.tail z) (z 0) with hy
    by_cases hl : ∃ t, z t = y t
    · obtain ⟨t, ht⟩ := hl
      have : ∀ G : SimpleGraph (Fin N), ∏ t : Fin (m + 1), Bm N j G (z t) (y t) = 0 :=
        fun G => prod_eq_zero (mem_univ t) (by simp [Bm, ht])
      rw [sum_congr rfl fun G _ => this G, sum_const_zero]
      exact mul_nonneg X0 (by positivity)
    push Not at hl
    set g : Fin (m + 1) → Sym2 (Fin N) := fun t => s(z t, y t) with hg
    set H := univ.image g with hH
    set μ : Sym2 (Fin N) → ℕ := fun e => (univ.filter fun t => g t = e).card with hμ
    have eprod : ∀ G : SimpleGraph (Fin N),
        ∏ t : Fin (m + 1), Bm N j G (z t) (y t) = ∏ e ∈ H, cen j G e ^ μ e := by
      intro G
      have : ∀ t, Bm N j G (z t) (y t) = cen j G (g t) := fun t => by
        simp only [Bm, if_neg (hl t), hg]
      rw [prod_congr rfl fun t _ => this t]
      exact prod_comp (fun e => cen j G e) g
    have nl : NonLoop H := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      simpa [hg] using hl t
    have hcard : H.card ≤ k + k := by
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_fin, hm']
    have mpos : ∀ e ∈ H, 1 ≤ μ e := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have total : ∑ e ∈ H, μ e = k + k := by
      rw [hm']
      have := card_eq_sum_card_image g univ
      rw [card_univ, Fintype.card_fin] at this
      exact this.symm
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
      have h := card_walk_le m z
      have sub : (univ.image fun t : Fin m => s(z t.castSucc, z t.succ)) ⊆ H := by
        intro e he
        obtain ⟨t, _, rfl⟩ := mem_image.1 he
        refine mem_image.2 ⟨t.castSucc, mem_univ _, ?_⟩
        simp only [hg, hy, Fin.snoc_castSucc, Fin.tail]
      exact h.trans (Nat.add_le_add_right (card_le_card sub) 1)
    have vpos : 1 ≤ (univ.image z).card := card_pos.2 ⟨z 0, mem_image_of_mem _ (mem_univ _)⟩
    set v := (univ.image z).card with hv
    have main := sum_prod_pow (N := N) (j := j) (E := k + k) hC hj1 hp0 hp1
      (fun H' h1 h2 => hm n j hnA hj1 hj2 H' h1 h2) H nl hcard μ mpos
    rw [sum_congr rfl fun G _ => eprod G]
    refine (le_abs_self _).trans (main.trans ?_)
    rw [← hs, ← hs1, ← hp]
    -- `N^v p^s ≤ N (2 j)^s`
    have weight : (N : ℝ) ^ v * p ^ s ≤ N * (2 * j) ^ s := by
      obtain ⟨a, ha⟩ : ∃ a, v = a + 1 := ⟨v - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, s = a + b := ⟨s - a, by omega⟩
      have e : (N : ℝ) ^ v * p ^ s = N * ((N : ℝ) * p) ^ a * p ^ b := by
        rw [ha, hb, pow_succ, pow_add, mul_pow]; ring
      rw [e, hb, pow_add, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hNr.le hp0) hNp _) hNr.le)
        (pow_le_pow_left₀ hp0 (by linarith) _) (pow_nonneg hp0 _) (by positivity)
    have jj : (j : ℝ) ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) ≤ (j : ℝ) ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hj0 _), ← pow_add]
      exact pow_le_pow_right₀ hj1r half
    have two : (2 : ℝ) ^ s * 2 ^ s ≤ 4 ^ (k + k) := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) hcard
    rw [le_mul_inv_iff₀ (pow_pos hNr _)]
    calc 2 ^ s * C * p ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card * (N : ℝ) ^ v
        = 2 ^ s * C * ((N : ℝ) ^ v * p ^ s) * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card := by
          ring
      _ ≤ 2 ^ s * C * (N * (2 * j) ^ s) * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2) * (regs N j).card := by
          gcongr
      _ = (2 ^ s * 2 ^ s) * C * N * ((j : ℝ) ^ s * ((j : ℝ)⁻¹) ^ ((s1 + 1) / 2)) *
            (regs N j).card := by rw [mul_pow]; ring
      _ ≤ X := by
          rw [hX]
          gcongr
  rw [sum_congr rfl fun G _ => walk G, sum_comm]
  refine (sum_le_sum fun z _ => each z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_image_weight hN0 (m + 1)) X0).trans_eq ?_
  rw [hX]; ring

/-! ## The tail -/

/-- If the norm bound fails, the trace is large. -/
lemma trace_ge {c : ℝ} (hc : 0 < c) (hN2 : 2 ≤ N) (hj : 1 ≤ j) (hjN : (j : ℝ) ≤ (N : ℝ) - 1)
    (m : ℕ) (G : SimpleGraph (Fin N))
    (h : ¬∀ x : Fin N → ℝ, ∑ u, (∑ v, Ymat G (pr N j) u v / (N : ℕ) * x v) ^ 2 ≤
      (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2) :
    (c * (j : ℝ) ^ (2 / 3 : ℝ)) ^ (2 ^ m + 2 ^ m) ≤
      (Matrix.of (Bm N j G) ^ (2 ^ m + 2 ^ m)).trace := by
  set B := Matrix.of (Bm N j G) with hB
  set T := (B ^ (2 ^ m + 2 ^ m)).trace with hT
  set t := c * (j : ℝ) ^ (2 / 3 : ℝ) with ht
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have t0 : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  have sym : B.transpose = B := by
    ext u v
    simp only [Matrix.transpose_apply, hB, Matrix.of_apply, Bm]
    rw [Sym2.eq_swap]
    exact if_congr eq_comm rfl rfl
  by_contra hlt
  push Not at hlt
  apply h
  intro x
  set S := ∑ u, x u ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have N0 : (0 : ℝ) < N := by linarith
  set p : ℝ := pr N j with hp
  have hpv : p = j / ((N : ℝ) - 1) := by rw [hp, pr]
  have hp0 : 0 < p := by rw [hpv]; exact div_pos hj0 hd
  have row : ∀ u, ∑ v, Ymat G p u v / (N : ℕ) * x v = (B.mulVec x) u / (p * N) := by
    intro u
    rw [Matrix.mulVec, dotProduct, sum_div]
    refine sum_congr rfl fun v _ => ?_
    have e : Ymat G p u v = B u v / p := by
      simp only [Ymat, hB, Matrix.of_apply, Bm, cen, ind, SimpleGraph.mem_edgeSet]
      rw [← hp]
      by_cases huv : u = v
      · simp [huv]
      rw [if_neg huv, if_neg huv]
      have := hp0.ne'
      split_ifs <;> field_simp
      · ring
    rw [e, div_mul_eq_div_div]
    ring
  have key : ∑ u, (B.mulVec x) u ^ 2 ≤ t ^ 2 * S := by
    rcases S0.eq_or_lt with h0 | h0
    · have : ∀ u, x u = 0 := fun u => by
        have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm u (mem_univ u)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have z : x = 0 := funext this
      rw [z, Matrix.mulVec_zero, ← h0]
      simp
    set r := Real.sqrt S with hr
    have r0 : 0 < r := Real.sqrt_pos.2 h0
    have r2 : r ^ 2 = S := Real.sq_sqrt S0
    set y : Fin N → ℝ := fun u => x u / r with hy
    have hy1 : ∑ u, y u ^ 2 = 1 := by
      simp only [hy, div_pow]
      rw [← sum_div, ← hS, r2, div_self h0.ne']
    have h1 := norm_pow_le_frob B sym y hy1 m
    rw [← hT] at h1
    have h2 : (∑ u, (B.mulVec y) u ^ 2) ^ 2 ^ m < (t ^ 2) ^ 2 ^ m := by
      rw [← pow_mul, two_mul]
      exact h1.trans_lt hlt
    have h3 := lt_of_pow_lt_pow_left₀ _ (sq_nonneg t) h2
    have e : ∀ u, (B.mulVec y) u = (B.mulVec x) u / r := by
      intro u
      simp only [Matrix.mulVec, dotProduct, hy]
      rw [sum_div]
      exact sum_congr rfl fun v _ => by ring
    simp only [e, div_pow] at h3
    rw [← sum_div, r2, div_lt_iff₀ h0] at h3
    exact h3.le
  rw [sum_congr rfl fun u _ => by rw [row u, div_pow]]
  rw [← sum_div, div_le_iff₀ (pow_pos (mul_pos hp0 N0) 2)]
  refine key.trans ?_
  have pN : (j : ℝ) ≤ p * N := by
    rw [hpv, div_mul_eq_mul_div, le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hj0.le
  have e : t = c * (j : ℝ) ^ (-(1 / 3 : ℝ)) * j := by
    rw [ht, mul_assoc]
    congr 1
    nth_rewrite 3 [← Real.rpow_one (j : ℝ)]
    rw [← Real.rpow_add hj0]
    norm_num
  have le : t ≤ c * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (p * N) := by
    rw [e]
    exact mul_le_mul_of_nonneg_left pN
      (mul_nonneg hc.le (Real.rpow_nonneg hj0.le _))
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0.le le 2) S0
  refine this.trans_eq ?_
  ring

lemma pdens_eq_pr {n j : ℕ} (hn : 1 ≤ n) : pdens n j = pr (2 * n) j := by
  have h : dg n + 1 = 2 * n := by unfold dg; omega
  have : (dg n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) := by exact_mod_cast h
  unfold pdens pr
  rw [← this, add_sub_cancel_right]

lemma trace_of_not_normBoundC {c : ℝ} (hc : 0 < c) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hjd : j ≤ dg n) (m : ℕ) (G : SimpleGraph (Fin (2 * n))) (h : ¬NormBoundC c n j G) :
    (c * (j : ℝ) ^ (2 / 3 : ℝ)) ^ (2 ^ m + 2 ^ m) ≤
      (Matrix.of (Bm (2 * n) j G) ^ (2 ^ m + 2 ^ m)).trace := by
  refine trace_ge hc (by omega) hj ?_ m G (by rwa [NormBoundC, pdens_eq_pr hn] at h)
  have h1 : dg n + 1 = 2 * n := by unfold dg; omega
  have h2 : (dg n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
  linarith

/-- `j ≥ N^{1/200} / 2` when `bsize ≤ j + 1`. -/
lemma rpow_le_of_bsize : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 →
    ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j ∧ 1 ≤ j := by
  filter_upwards [tendsto_bsize.eventually_ge_atTop 4] with n hn j hj
  have h1 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := Nat.lt_floor_add_one _
  have h2 : (bsize n : ℝ) ≤ j + 1 := by exact_mod_cast hj
  have h3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
  exact ⟨by linarith, by omega⟩

set_option linter.constructorNameAsVariable false in
/-- **The norm tail**, with any constant, down to `bsize - 1`. -/
theorem normTail (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 → j ≤ dg n →
      Emu (2 * n) j (fun G => if NormBoundC c n j G then 0 else 1) ≤
        C * (((2 * n : ℕ) : ℝ) ^ K)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m, 600 * (K + 1) ≤ 2 ^ m := ⟨_, Nat.lt_two_pow_self.le⟩
  set k := 2 ^ m with hk
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  obtain ⟨C, A, hC, htr⟩ := sum_trace_le k hk1
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c 1 := ⟨_, rfl⟩
  have c'0 : 0 < c' := hc' ▸ lt_min hc one_pos
  refine ⟨C * 2 ^ (200 * (K + 1)) / c' ^ (k + k), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max A 2), rpow_le_of_bsize] with n hn hb j hbj hjd
  obtain ⟨hNj, hj1⟩ := hb j hbj
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  set N := 2 * n with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have pos : 0 ≤ C * 2 ^ (200 * (K + 1)) / c' ^ (k + k) * ((N : ℝ) ^ K)⁻¹ := by positivity
  set R := regs N j with hR
  have eind : ∀ G : SimpleGraph (Fin N), (if NormBoundC c n j G then (0 : ℝ) else 1) =
      if ¬NormBoundC c n j G then 1 else 0 := fun G => by split_ifs <;> rfl
  -- the complete graph
  rcases (show j = N - 1 ∨ j + 2 ≤ N by unfold dg at hjd; omega) with htop | hj2
  · have all : ∀ G ∈ R, NormBoundC c n j G := by
      intro G hG
      by_contra h
      have h1 := trace_of_not_normBoundC hc (by omega) hj1 hjd m G h
      have z : Matrix.of (Bm N j G) = 0 := by
        ext u v
        simp only [Matrix.of_apply, Bm, Matrix.zero_apply]
        split_ifs with huv
        · rfl
        have deg := (mem_filter.1 hG).2 u
        have full : univ.filter (G.Adj u) = univ.erase u := by
          refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · exact mem_erase.2 ⟨(mem_filter.1 hx).2.ne', mem_univ _⟩
          · rw [deg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, htop]
        have adj : G.Adj u v := by
          have : v ∈ univ.filter (G.Adj u) := by
            rw [full]; exact mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩
          exact (mem_filter.1 this).2
        have p1 : pr N j = 1 := by
          have : (j : ℝ) = (N : ℝ) - 1 := by
            rw [htop, Nat.cast_sub (by omega), Nat.cast_one]
          rw [pr, ← this, div_self hj0.ne']
        unfold cen ind
        rw [if_pos (by simpa using adj), p1, sub_self]
      rw [← hk, z, zero_pow (by omega), Matrix.trace_zero] at h1
      exact (not_lt.2 h1) (pow_pos (mul_pos hc (Real.rpow_pos_of_pos hj0 _)) _)
    unfold Emu
    rw [← hR, sum_congr rfl fun G hG => if_pos (all G hG), sum_const_zero, zero_div]
    exact pos
  set t := c * (j : ℝ) ^ (2 / 3 : ℝ) with ht
  have t0 : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hj0 _)
  have even : Even (k + k) := ⟨k, rfl⟩
  have trace0 : ∀ G : SimpleGraph (Fin N), 0 ≤ (Matrix.of (Bm N j G) ^ (k + k)).trace := by
    intro G
    set B := Matrix.of (Bm N j G) with hB
    have sym : B.transpose = B := by
      ext u v
      simp only [Matrix.transpose_apply, hB, Matrix.of_apply, Bm]
      rw [Sym2.eq_swap]
      exact if_congr eq_comm rfl rfl
    have s2 : (B ^ k).transpose = B ^ k := by rw [Matrix.transpose_pow, sym]
    rw [pow_add, Matrix.trace]
    refine sum_nonneg fun u _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_nonneg fun v _ => ?_
    have : (B ^ k) v u = (B ^ k) u v := congrFun (congrFun s2 u) v
    rw [this]
    exact mul_self_nonneg _
  have markov : (∑ G ∈ R, if NormBoundC c n j G then (0 : ℝ) else 1) * t ^ (k + k) ≤
      C * N * (j : ℝ) ^ k * R.card := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun G _ => ?_) (htr n j hnA hj1 hj2)
    split_ifs with h
    · rw [zero_mul]; exact trace0 G
    · rw [one_mul]
      exact trace_of_not_normBoundC hc (by omega) hj1 hjd m G h
  have low : c' ^ (k + k) * ((j : ℝ) ^ k * (j : ℝ) ^ (200 * (K + 1))) ≤ t ^ (k + k) := by
    rw [ht, mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ c'0.le (hc' ▸ min_le_left _ _) _) ?_
      (by positivity) (by positivity)
    rw [← pow_add, ← Real.rpow_natCast ((j : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hj0.le,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hj1r ?_
    have : (600 * ((K : ℝ) + 1)) ≤ k := by exact_mod_cast hm
    push_cast
    linarith
  have big : (N : ℝ) ^ (K + 1) ≤ 2 ^ (200 * (K + 1)) * (j : ℝ) ^ (200 * (K + 1)) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hNj (200 * (K + 1))
    rw [mul_pow] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 200)),
      ← Real.rpow_mul hN0.le]
    congr 1
    push_cast; ring
  unfold Emu
  rw [← hR]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) pos ?_
  set S := ∑ G ∈ R, if NormBoundC c n j G then (0 : ℝ) else 1 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h1 := (mul_le_mul_of_nonneg_left low S0).trans markov
  have J0 : 0 < (j : ℝ) ^ (200 * (K + 1)) := by positivity
  generalize (j : ℝ) ^ (200 * (K + 1)) = J at h1 J0 big
  have h2 : S * c' ^ (k + k) * J ≤ C * N * R.card := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hj0 k)
    exact le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
  have h3 : S * c' ^ (k + k) * (N : ℝ) ^ K ≤ C * 2 ^ (200 * (K + 1)) * R.card := by
    refine le_of_mul_le_mul_right ?_ hN0
    have a := mul_le_mul_of_nonneg_left big (mul_nonneg S0 (pow_nonneg c'0.le (k + k)))
    have b := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (200 * (K + 1)) by positivity)
    rw [pow_succ] at a
    exact le_trans (le_of_eq (by ring)) (a.trans (le_trans (le_of_eq (by ring))
      (b.trans_eq (by ring))))
  have e : C * 2 ^ (200 * (K + 1)) / c' ^ (k + k) * ((N : ℝ) ^ K)⁻¹ * R.card =
      C * 2 ^ (200 * (K + 1)) * R.card / (c' ^ (k + k) * (N : ℝ) ^ K) := by
    rw [div_mul_eq_div_div]; ring
  rw [e, le_div_iff₀ (mul_pos (pow_pos c'0 _) (pow_pos hN0 _))]
  exact le_trans (le_of_eq (by ring)) h3

lemma normBoundC_one {n j : ℕ} (G : SimpleGraph (Fin (2 * n))) :
    NormBoundC 1 n j G ↔ NormBound n j G := by
  unfold NormBoundC NormBound
  rw [one_mul]

/-- **The norm tail of uniform regular graphs.** -/
theorem normTailRegular : NormTailRegular := by
  intro K
  obtain ⟨C, _, h⟩ := normTail 1 one_pos K
  refine ⟨C, h.mono fun n hn j hbj hjd => ?_⟩
  have := hn j (by omega) hjd
  simp only [normBoundC_one] at this
  exact this

end

end OneFactorizations.MeanBound
