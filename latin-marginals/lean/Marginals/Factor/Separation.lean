module

public import Marginals.Factor.Common
public import Marginals.Checks

@[expose] public section

/-! # Separation; choice of the last colours by blocks -/

namespace Marginals.Factor
open Finset Marginals.Full

/-! ## Duality -/

/-- Marginals of a law on one-factorizations. -/
noncomputable def marg {N : ℕ} (p : OneFactorization N → ℝ) (e : Edge N) (c : Fin (N - 1)) : ℝ := ∑ C, p C * if C.1 e = c then 1 else 0

theorem marg_admissible {N : ℕ} {p : OneFactorization N → ℝ} (h1 : ∑ C, p C = 1) : Admissible (marg p) := by
  obtain ⟨h2, h3⟩ := factorization_necessary p h1 (marg p) fun e c => by
    rw [sum_filter]; exact sum_congr rfl fun C _ => by simp
  exact ⟨h2, h3⟩

/-- A linear form on the marginals. -/
theorem form_marg {N : ℕ} (p : OneFactorization N → ℝ) (l : Edge N → Fin (N - 1) → ℝ) :
    ∑ e, ∑ c, l e c * marg p e c = ∑ C, p C * ∑ e, l e (C.1 e) := by
  have h : ∀ C : OneFactorization N, p C * ∑ e, l e (C.1 e) = ∑ e, ∑ c, l e c * (p C * if C.1 e = c then 1 else 0) := by
    intro C
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by simp [mul_comm]
  simp_rw [h, marg, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [sum_comm]

theorem exists_near {N : ℕ} (Y : Edge N → Fin (N - 1) → ℝ) (hY : ∀ e c, 0 ≤ Y e c)
    (h : ∀ l : Edge N → Fin (N - 1) → ℝ, ∃ C : OneFactorization N,
      ∑ e, ∑ c, l e c * Y e c - 1 / 3 * ∑ e, ∑ c, |l e c| * Y e c ≤ ∑ e, l e (C.1 e)) :
    ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ ∀ e c, |marg p e c - Y e c| ≤ 1 / 3 * Y e c := by
  classical
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  obtain ⟨q, hq0, hq1, hq⟩ := exists_weights (ι := OneFactorization N × (Edge N × Fin (N - 1) → Bool))
    (E := Edge N × Fin (N - 1))
    (fun z e => (if z.1.1 e.1 = e.2 then 1 else 0) + sg (z.2 e) * (1 / 3 * Y e.1 e.2)) (fun e => Y e.1 e.2) (by
      intro l
      obtain ⟨C, hC⟩ := h fun e c => l (e, c)
      refine ⟨(C, fun e => decide (0 ≤ l e)), ?_⟩
      have e1 : ∀ e : Edge N × Fin (N - 1), l e * ((if C.1 e.1 = e.2 then 1 else 0) +
          sg (decide (0 ≤ l e)) * (1 / 3 * Y e.1 e.2)) =
          l e * (if C.1 e.1 = e.2 then 1 else 0) + 1 / 3 * (|l e| * Y e.1 e.2) := by
        intro e
        have : l e * sg (decide (0 ≤ l e)) = |l e| := by
          by_cases h0 : 0 ≤ l e
          · simp [sg, h0, abs_of_nonneg h0]
          · simp [sg, h0, abs_of_neg (not_le.1 h0)]
        rw [mul_add, ← mul_assoc, this]; ring
      simp only [e1, sum_add_distrib, ← mul_sum]
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      linarith)
  refine ⟨fun C => ∑ η, q (C, η), fun C => sum_nonneg fun η _ => hq0 _, ?_, fun e c => ?_⟩
  · rw [← hq1, Fintype.sum_prod_type]
  · have h1 := hq (e, c)
    simp only [mul_add, sum_add_distrib] at h1
    have h2 : marg (fun C => ∑ η, q (C, η)) e c = ∑ z, q z * if z.1.1 e = c then 1 else 0 := by
      simp only [marg, sum_mul, Fintype.sum_prod_type]
    have h3 : |∑ z, q z * (sg (z.2 (e, c)) * (1 / 3 * Y e c))| ≤ 1 / 3 * Y e c := by
      calc _ ≤ ∑ z, |q z * (sg (z.2 (e, c)) * (1 / 3 * Y e c))| := abs_sum_le_sum_abs _ _
        _ = ∑ z, q z * (1 / 3 * Y e c) := by
            refine sum_congr rfl fun z _ => ?_
            have h4 : |sg (z.2 (e, c))| = 1 := by simp only [sg]; split_ifs <;> simp
            rw [abs_mul, abs_mul, h4, one_mul, abs_of_nonneg (hq0 z),
              abs_of_nonneg (mul_nonneg (by norm_num) (hY e c))]
        _ = _ := by rw [← sum_mul, hq1, one_mul]
    rw [h2, ← abs_neg]
    convert h3 using 2
    linarith

theorem duality : Duality := by
  intro N w hw hwA happ
  classical
  let Z : Set (Edge N × Fin (N - 1) → ℝ) := {F | (∀ e, ∑ c, F (e, c) = 0) ∧ ∀ v c, ∑ e with v ∈ e.1, F (e, c) = 0}
  let W : Edge N × Fin (N - 1) → ℝ := fun e => w e.1 e.2 / 2
  have c1 : IsClosed {F : Edge N × Fin (N - 1) → ℝ | ∀ e, ∑ c, F (e, c) = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_eq (by fun_prop) continuous_const
  have c2 : IsClosed {F : Edge N × Fin (N - 1) → ℝ | ∀ v c, ∑ e with v ∈ e.1, F (e, c) = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun c => isClosed_eq (by fun_prop) continuous_const
  have hZc : IsClosed Z := c1.inter c2
  have hK : IsCompact (Set.Icc (-W) W ∩ Z) := isCompact_Icc.inter_right hZc
  have hW0 : ∀ e, 0 ≤ W e := fun e => by have := hw e.1 e.2; simp only [W]; linarith
  have hne : (Set.Icc (-W) W ∩ Z).Nonempty := by
    refine ⟨0, ⟨fun e => ?_, fun e => hW0 e⟩, by simp [Z]⟩
    have := hW0 e
    simp only [Pi.neg_apply, Pi.zero_apply]; linarith
  have key : ∀ l : Edge N × Fin (N - 1) → ℝ, ∃ C : OneFactorization N,
      ∑ e, l e * w e.1 e.2 ≤ ∑ e, l e * if C.1 e.1 = e.2 then 1 else 0 := by
    intro l
    obtain ⟨F, ⟨⟨hF1, hF2⟩, hF3, hF4⟩, hmax⟩ := hK.exists_isMaxOn hne (f := fun F => ∑ e, l e * F e) (by fun_prop)
    let Y : Edge N → Fin (N - 1) → ℝ := fun e c => w e c + F (e, c)
    have hYw : ∀ e c, w e c / 2 ≤ Y e c ∧ Y e c ≤ 3 / 2 * w e c := by
      intro e c
      have h1 := hF1 (e, c)
      have h2 := hF2 (e, c)
      simp only [W, Pi.neg_apply] at h1 h2
      constructor <;> simp only [Y] <;> linarith
    have hYA : Admissible Y := by
      constructor
      · intro e; simp only [Y, sum_add_distrib, hF3, hwA.edge, add_zero]
      · intro v c; simp only [Y, sum_add_distrib, hF4, hwA.vertex, add_zero]
    obtain ⟨p, hp0, hp1, hp⟩ := exists_near Y
      (fun e c => by have := (hYw e c).1; have := hw e c; linarith) (happ Y hYA hYw)
    have hpA := marg_admissible hp1
    have hG : (fun e : Edge N × Fin (N - 1) => Y e.1 e.2 - marg p e.1 e.2) ∈ Set.Icc (-W) W ∩ Z := by
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_, fun v c => ?_⟩
      · have h1 := abs_le.1 (hp e.1 e.2)
        have h2 := (hYw e.1 e.2).2
        simp only [W, Pi.neg_apply]; linarith [h1.2]
      · have h1 := abs_le.1 (hp e.1 e.2)
        have h2 := (hYw e.1 e.2).2
        simp only [W]; linarith [h1.1]
      · simp only [sum_sub_distrib, hYA.edge, hpA.edge, sub_self]
      · simp only [sum_sub_distrib, hYA.vertex, hpA.vertex, sub_self]
    have h1 : ∑ e, l e * (Y e.1 e.2 - marg p e.1 e.2) ≤ ∑ e, l e * F e := hmax hG
    have h2 : ∑ e : Edge N × Fin (N - 1), l e * w e.1 e.2 ≤ ∑ e, l e * marg p e.1 e.2 := by
      simp only [Y, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h1
      linarith
    have h3 : ∑ e, l e * marg p e.1 e.2 = ∑ C, p C * ∑ e, l (e, C.1 e) := by
      rw [← form_marg p fun e c => l (e, c)]
      simp only [Fintype.sum_prod_type]
    rw [h3] at h2
    obtain ⟨C, -, hC⟩ := exists_of_weighted hp0 hp1 h2
    refine ⟨C, hC.trans (le_of_eq ?_)⟩
    simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  obtain ⟨p, hp0, hp1, hp⟩ := exists_weights (ι := OneFactorization N) _ _ key
  refine ⟨p, hp0, hp1, fun e c => ?_⟩
  rw [← hp (e, c), sum_filter]
  exact sum_congr rfl fun C _ => by simp

/-! ## Blocks -/

theorem exp_le_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg h0]))).2
  nlinarith

theorem blocks : Blocks := by
  classical
  intro n m q b hmq hqb hb ι _ Y G ω t ht htω hcard hY0 hYω hY1 hG0
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  -- colour number `a` of the block `B`
  have hlt : ∀ (B : Fin q) (a : Fin b), B.1 * b + a.1 < n := by
    intro B a
    have h1 : (B.1 + 1) * b ≤ q * b := Nat.mul_le_mul_right b B.2
    have h2 : (B.1 + 1) * b = B.1 * b + b := by ring
    have := a.2
    omega
  let c : Fin q → Fin b → Fin n := fun B a => ⟨B.1 * b + a.1, hlt B a⟩
  have hc : Function.Injective fun z : Fin q × Fin b => c z.1 z.2 := by
    rintro ⟨B, a⟩ ⟨B', a'⟩ e
    have e : B.1 * b + a.1 = B'.1 * b + a'.1 := congrArg Fin.val e
    have h1 : B.1 = B'.1 := by
      have h2 := congrArg (· / b) e
      simpa [Nat.add_div_of_dvd_right, Nat.mul_div_cancel _ hb, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt a'.2,
        Nat.mul_add_div hb, mul_comm _ b] using h2
    rw [h1] at e
    exact Prod.ext (Fin.ext h1) (Fin.ext (by simpa using e))
  -- a sum over the blocks is a partial sum
  have hpart : ∀ F : Fin n → ℝ, (∀ i, 0 ≤ F i) → ∑ B, ∑ a, F (c B a) ≤ ∑ i, F i := by
    intro F hF
    rw [← Fintype.sum_prod_type', ← sum_image (f := F) (g := fun z : Fin q × Fin b => c z.1 z.2) fun x _ y _ e => hc e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hF i
  set T : ℝ := (b : ℝ) ^ q with hT
  have hT0 : 0 < T := by positivity
  -- exponential moment
  have hexp : ∀ i, ∑ f : Fin q → Fin b, Real.exp (t * ∑ B, Y i (c B (f B))) ≤ T * Real.exp (2 * t / b) := by
    intro i
    have h1 := Finset.prod_univ_sum (fun _ : Fin q => (univ : Finset (Fin b))) (fun B a => Real.exp (t * Y i (c B a)))
    rw [Fintype.piFinset_univ] at h1
    simp only [mul_sum, Real.exp_sum, ← h1]
    have h2 : ∀ B : Fin q, ∑ a, Real.exp (t * Y i (c B a)) ≤ b * Real.exp (2 * t / b * ∑ a, Y i (c B a)) := by
      intro B
      calc _ ≤ ∑ a, (1 + 2 * (t * Y i (c B a))) := by
            refine sum_le_sum fun a _ => exp_le_one_add (mul_nonneg ht.le (hY0 _ _)) ?_
            calc t * Y i (c B a) ≤ t * ω := by gcongr; exact hYω _ _
              _ ≤ 1 := htω
        _ = b * (2 * t / b * ∑ a, Y i (c B a) + 1) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp; ring
        _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
    calc _ ≤ ∏ B : Fin q, (b * Real.exp (2 * t / b * ∑ a, Y i (c B a)) : ℝ) := by
          gcongr with B _; exact h2 B
      _ = T * Real.exp (2 * t / b * ∑ B, ∑ a, Y i (c B a)) := by
          rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]; simp [hT]
      _ ≤ T * Real.exp (2 * t / b * 1) := by
          gcongr; exact (hpart _ (hY0 i)).trans (hY1 i)
      _ = _ := by rw [mul_one]
  -- first moment
  have hmom : ∀ i, ∑ f : Fin q → Fin b, ∑ B, G i (c B (f B)) ≤ T / b * ∑ j, G i j := by
    intro i
    rw [sum_comm]
    have h1 : ∀ B : Fin q, ∑ f : Fin q → Fin b, G i (c B (f B)) = T / b * ∑ a, G i (c B a) := by
      intro B
      have h2 := Finset.prod_univ_sum (fun _ : Fin q => (univ : Finset (Fin b)))
        (fun B' a => if B' = B then G i (c B a) else 1)
      rw [Fintype.piFinset_univ] at h2
      have h3 : ∀ f : Fin q → Fin b, ∏ B', (if B' = B then G i (c B (f B')) else 1) = G i (c B (f B)) := fun f => by
        rw [prod_ite_eq' univ B fun B' => G i (c B (f B'))]; simp
      rw [sum_congr rfl fun f _ => h3 f] at h2
      rw [← h2, ← mul_prod_erase _ _ (mem_univ B)]
      have h4 : ∏ B' ∈ univ.erase B, ∑ a : Fin b, (if B' = B then G i (c B a) else 1) = (b : ℝ) ^ (q - 1) := by
        rw [prod_congr rfl fun B' hB' => by simp only [if_neg (ne_of_mem_erase hB')]; exact rfl]
        simp
      have h5 : T / b = (b : ℝ) ^ (q - 1) := by
        rw [hT, div_eq_iff hb'.ne', ← pow_succ]; congr 1; have := B.2; omega
      rw [h4, h5]; simp [mul_comm]
    simp only [h1, ← mul_sum]
    gcongr
    exact hpart _ (hG0 i)
  set tot : ℝ := ∑ i, ∑ j, G i j with htot
  have htot0 : 0 ≤ tot := sum_nonneg fun i _ => sum_nonneg fun j _ => hG0 i j
  -- a good choice in each block
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin q → Fin b, (∀ i, ∑ B, Y i (c B (f B)) ≤ 3 / b) ∧
      ∑ i, ∑ B, G i (c B (f B)) ≤ 2 / b * tot := by
    by_contra hcon
    push Not at hcon
    -- failure costs
    let Ψ : (Fin q → Fin b) → ℝ := fun f => ∑ i, Real.exp (t * ∑ B, Y i (c B (f B))) * Real.exp (-(3 * t / b)) +
      (∑ i, ∑ B, G i (c B (f B))) * (b / (2 * tot))
    have h1 : ∀ f, 1 ≤ Ψ f := by
      intro f
      have p1 : ∀ i, 0 ≤ Real.exp (t * ∑ B, Y i (c B (f B))) * Real.exp (-(3 * t / b)) := fun i => by positivity
      have p2 : 0 ≤ (∑ i, ∑ B, G i (c B (f B))) * (b / (2 * tot)) :=
        mul_nonneg (sum_nonneg fun i _ => sum_nonneg fun B _ => hG0 _ _) (by positivity)
      by_cases hA : ∀ i, ∑ B, Y i (c B (f B)) ≤ 3 / b
      · have h2 := hcon f hA
        rcases htot0.eq_or_lt with h0 | h0
        · -- no mass at all
          exfalso
          rw [← h0, mul_zero] at h2
          have h3 : ∑ i, ∑ B, G i (c B (f B)) ≤ tot := by
            refine sum_le_sum fun i _ => ?_
            refine le_trans (sum_le_sum fun B _ => ?_) (hpart _ (hG0 i))
            exact single_le_sum (f := fun a => G i (c B a)) (fun a _ => hG0 _ _) (mem_univ (f B))
          linarith
        · have h3 : 1 ≤ (∑ i, ∑ B, G i (c B (f B))) * (b / (2 * tot)) := by
            have e : (1 : ℝ) = 2 / b * tot * (b / (2 * tot)) := by field_simp
            rw [e]; gcongr
          have h4 : 0 ≤ ∑ i, Real.exp (t * ∑ B, Y i (c B (f B))) * Real.exp (-(3 * t / b)) := sum_nonneg fun i _ => p1 i
          simp only [Ψ]; linarith
      · push Not at hA
        obtain ⟨i, hi⟩ := hA
        have h3 : 1 ≤ Real.exp (t * ∑ B, Y i (c B (f B))) * Real.exp (-(3 * t / b)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have h4 : t * (3 / b) ≤ t * ∑ B, Y i (c B (f B)) := by gcongr
          have e : 3 * t / b = t * (3 / b) := by ring
          linarith
        have h4 := single_le_sum (f := fun i => Real.exp (t * ∑ B, Y i (c B (f B))) * Real.exp (-(3 * t / b)))
          (fun i _ => p1 i) (mem_univ i)
        simp only [Ψ]; linarith
    have h2 : T ≤ ∑ f, Ψ f := by
      calc T = ∑ _f : Fin q → Fin b, (1 : ℝ) := by simp [hT]
        _ ≤ _ := sum_le_sum fun f _ => h1 f
    have h3 : ∑ f, Ψ f ≤ (Fintype.card ι : ℝ) * (T * Real.exp (-(t / b))) + T / 2 := by
      simp only [Ψ, sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [sum_comm]
        calc _ ≤ ∑ _i : ι, T * Real.exp (-(t / b)) := by
              refine sum_le_sum fun i _ => ?_
              rw [← sum_mul]
              calc _ ≤ T * Real.exp (2 * t / b) * Real.exp (-(3 * t / b)) := by gcongr; exact hexp i
                _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ = _ := by simp
      · rw [← sum_mul, sum_comm]
        have h4 : ∑ i, ∑ f : Fin q → Fin b, ∑ B, G i (c B (f B)) ≤ T / b * tot := by
          rw [htot, mul_sum]; exact sum_le_sum fun i _ => hmom i
        rcases htot0.eq_or_lt with h0 | h0
        · rw [← h0]; simp; positivity
        · calc _ ≤ T / b * tot * (b / (2 * tot)) := by gcongr
            _ = _ := by field_simp
    have h4 : (Fintype.card ι : ℝ) * (T * Real.exp (-(t / b))) < T / 2 := by
      calc _ = T * ((Fintype.card ι : ℝ) * Real.exp (-(t / b))) := by ring
        _ < T * (1 / 2) := by gcongr
        _ = _ := by ring
    linarith
  -- the order
  let e₁ : Fin q ↪ Fin n := ⟨fun B => ⟨m + B.1, by have := B.2; omega⟩, fun B B' e => by
    have : m + B.1 = m + B'.1 := congrArg Fin.val e
    exact Fin.ext (by omega)⟩
  let e₂ : Fin q ↪ Fin n := ⟨fun B => c B (f B), fun B B' e =>
    (Prod.mk.inj (hc (a₁ := (B, f B)) (a₂ := (B', f B')) e)).1⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_comp e₁ e₂
  have hsum : ∀ F : Fin n → ℝ, ∑ j with m ≤ j.1, F (ρ j) = ∑ B, F (c B (f B)) := by
    intro F
    have himg : (univ.filter fun j : Fin n => m ≤ j.1) = univ.map e₁ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hj
        refine ⟨⟨j.1 - m, by have := j.2; omega⟩, Fin.ext ?_⟩
        change m + (j.1 - m) = j.1
        omega
      · rintro ⟨B, rfl⟩
        exact Nat.le_add_right m B.1
    rw [himg, sum_map]
    exact sum_congr rfl fun B _ => by rw [hρ]; rfl
  exact ⟨ρ, fun i => by rw [hsum]; exact hf1 i, by simp only [hsum]; exact hf2⟩

end Marginals.Factor
