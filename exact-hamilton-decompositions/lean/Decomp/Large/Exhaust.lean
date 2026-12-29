module

public import Decomp.Large.Tier

@[expose] public section

/-!
# Exhaustion of a graph of large degree

`tier`: one stage (splitting, removal of half of the cycles in each group, choice of the rests by `matrix_choice`).
`exhaustion : Exhaustion`: at most `2 w` stages, with total error `≤ w ^ (-(b+1))`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Matrix Realization Decomp.Thin Decomp.Extract Decomp.Sector ArcMarginals

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The conclusion of `half_peel`. -/
def HalfPeel (S : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (R : Ω → SimpleGraph V) (σ : Ω → Fin (t - t / 2) → Equiv.Perm V) (p : Ω → ℝ),
    (∀ ω, Peeled S (t - t / 2) (t / 2) (σ ω) (R ω)) ∧ (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ ∑ ω, p ω • (adjM (R ω) - ((t / 2 : ℕ) / t : ℝ) • adjM S) = 0

lemma qf_one (f : V → ℝ) : qf (1 : Matrix V V ℝ) f = ∑ x, f x ^ 2 := by simp [qf, dotProduct, pow_two]

set_option maxHeartbeats 800000 in
theorem tier {G L : SimpleGraph V} {d h D w : ℕ} {e : ℝ} (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hD : 2 ≤ D) (hDh : D ^ 2 ≤ h)
    (hL : IsRegular L (2 * h)) (he : IsNear G d L (2 * h) e)
    (hP : ∀ (S : SimpleGraph V) (t : ℕ), S ≤ L → IsRegular S (2 * t) → D ≤ t → t < 2 * D → IsNear G d S (2 * t) (e + 70 * √(w / D)) → HalfPeel S t) :
    ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Equiv.Perm V) (L' : SimpleGraph V) (h' : ℕ), Exhausted L h σ L' h' ∧ 2 * h' ≤ h ∧
      IsNear G d L' (2 * h') (e + 88 * √(w / D)) := by
  obtain ⟨ι, _, _, S, t, s1, s2, s3, s4⟩ := splitting hL hw hN (D := D) (by omega) (by nlinarith)
  have hSL : ∀ i, S i ≤ L := fun i x y hxy => by rw [← s2]; exact ⟨i, mem_univ _, hxy⟩
  choose Ω fΩ dΩ R σ p r1 r2 r3 r4 using fun i => hP (S i) (t i) (hSL i) (s4 i).1 (s4 i).2.1 (s4 i).2.2.1 (he.trans (s4 i).2.2.2)
  let P : FinProd := { ι := ι, Ω := Ω, p := p, p_nonneg := r2, p_sum := r3 }
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have w0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  set q : ι → ℕ := fun i => t i / 2 with hq
  let X : ∀ i : P.ι, P.Ω i → Matrix V V ℝ := fun i ω => adjM (R i ω) - ((q i : ℕ) / (t i) : ℝ) • adjM (S i)
  have qD : ∀ i, (q i : ℝ) ≤ D := fun i => by
    have := (s4 i).2.2.1; exact_mod_cast (by simp only [hq]; omega : q i ≤ D)
  obtain ⟨ω, -, hω⟩ := matrix_choice P (X := X) (fun i a => by simp only [X]; rw [transpose_sub, transpose_smul, adjM_symm, adjM_symm]) (fun i => r4 i)
    (fun _ => (4 * D : ℝ) ^ 2 • (1 : Matrix V V ℝ)) (fun i a a' f => by
      have e1 : X i a - X i a' = adjM (R i a) - adjM (R i a') := by simp only [X]; abel
      rw [e1, qf_smul, qf_one]
      refine schur (by rw [transpose_sub, adjM_symm, adjM_symm]) (fun x => ?_) f
      refine (sum_le_sum fun y _ => abs_sub _ _).trans ?_
      rw [sum_add_distrib, adjM_row (r1 i a).regular, adjM_row (r1 i a').regular]
      have := qD i
      push_cast; simp only [hq] at this; linarith)
    (v := (4 * D : ℝ) ^ 2 * Fintype.card ι) (by positivity) (fun f => by
      rw [qf_sum]
      simp only [qf_smul, qf_one]
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by change (Fintype.card ι : ℝ) * _ = _; ring)) hw hN
  let R' : ι → SimpleGraph V := fun i => R i (ω i)
  have hRS : ∀ i, R' i ≤ S i := fun i x y hxy => ((r1 i (ω i)).cover x y).2 (.inr hxy)
  have dR : Disj R' := fun i j x y h1 h2 => s1 i j x y (hRS i h1) (hRS j h2)
  have hσS : ∀ i j x y, (σ i (ω i) j x = y ∨ σ i (ω i) j y = x) → (S i).Adj x y := fun i j x y hh => ((r1 i (ω i)).cover x y).2 (.inl ⟨j, hh⟩)
  set h' := ∑ i, q i with hh'
  have h'3 : h ≤ 3 * h' := by
    rw [← s3, hh', mul_sum]
    exact sum_le_sum fun i _ => by have := (s4 i).2.1; simp only [hq]; omega
  have hreg : IsRegular (un R' univ) (2 * h') := by
    have := un_regular dR (r := fun i => 2 * q i) (fun i => (r1 i (ω i)).regular) univ
    rwa [← mul_sum] at this
  refine ⟨(i : ι) × Fin (t i - t i / 2), inferInstance, fun z => σ z.1 (ω z.1) z.2, un R' univ, h', ⟨fun z => (r1 z.1 (ω z.1)).circuit z.2, hreg, ?_, fun x y => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_sigma, hh', ← sum_add_distrib, ← s3]
    exact sum_congr rfl fun i _ => by rw [Fintype.card_fin]; simp only [hq]; omega
  · rw [← s2]
    constructor
    · rintro ⟨i, -, hi⟩
      rcases ((r1 i (ω i)).cover x y).1 hi with ⟨j, hj⟩ | hj
      · exact .inl ⟨⟨i, j⟩, hj⟩
      · exact .inr ⟨i, mem_univ _, hj⟩
    · rintro (⟨⟨i, j⟩, hj⟩ | ⟨i, -, hi⟩)
      · exact ⟨i, mem_univ _, hσS i j x y hj⟩
      · exact ⟨i, mem_univ _, hRS i hi⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ x y h1 h2
    have := s1 i i' x y (hσS i j x y h1) (hσS i' j' x y h2)
    subst this
    rw [(r1 i (ω i)).inj j j' x y h1 h2]
  · rintro ⟨i, j⟩ x y h1 ⟨i', -, h2⟩
    have := s1 i i' x y (hσS i j x y h1) (hRS i' h2)
    subst this
    exact (r1 i (ω i)).rest j x y h1 h2
  · rw [hh', mul_sum, ← s3]
    exact sum_le_sum fun i _ => by simp only [hq]; omega
  · -- the rest is close to `L`
    have near : IsNear L (2 * h) (un R' univ) (2 * h') (88 * √(w / D)) := by
      intro f
      set n2 := ∑ x, f x ^ 2 with hn2
      have n0 : 0 ≤ n2 := sum_nonneg fun _ _ => sq_nonneg _
      set α := qf (adjM L) f / (2 * h : ℕ) with hα
      have hh0 : 0 < h' := by have : 0 < h := by nlinarith
                              omega
      have h'0 : (0 : ℝ) < h' := by exact_mod_cast hh0
      set Z := qf (total P X ω) f with hZ
      have eZ : qf (adjM (un R' univ)) f = Z + ∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ)) := by
        have e1 : Z = ∑ i, qf (X i (ω i)) f := by rw [hZ]; unfold total; exact qf_sum _ _ f
        rw [e1, adjM_un dR, qf_sum]
        refine Eq.trans ?_ sum_add_distrib
        refine sum_congr rfl fun i _ => ?_
        have ti : (t i : ℝ) ≠ 0 := by have := (s4 i).2.1; exact_mod_cast (by omega : t i ≠ 0)
        simp only [X, qf_sub, qf_smul, R']
        push_cast; field_simp; ring
      have sq2 : ∑ i, 2 * (q i : ℝ) = 2 * h' := by rw [← mul_sum, hh']; push_cast; ring
      have e2 : qf (adjM (un R' univ)) f / (2 * h' : ℕ) - α = (Z + ∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ) - α)) / (2 * h') := by
        rw [eZ]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq2]
        push_cast; field_simp; ring
      rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h'), div_le_iff₀ (by positivity)]
      have b1 : |∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ) - α)| ≤ 2 * h' * (70 * √(w / D) * n2) := by
        rw [← sq2, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * q i)]
        exact mul_le_mul_of_nonneg_left ((s4 i).2.2.2 f) (by positivity)
      have b2 : |Z| ≤ 2 * h' * (18 * √(w / D) * n2) := by
        refine (hω f).trans ?_
        rw [← hn2, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ n0
        have m1 : (Fintype.card ι : ℝ) * D ≤ h := by
          have : Fintype.card ι * D ≤ h := by
            rw [← s3, ← card_univ, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun i _ => (s4 i).2.1
          exact_mod_cast this
        have m2 : (D : ℝ) ^ 2 ≤ h := by exact_mod_cast hDh
        have m3 : (h : ℝ) ≤ 3 * h' := by exact_mod_cast h'3
        have m4 : √((4 * D : ℝ) ^ 2 * Fintype.card ι * w) ≤ 4 * (h * √(w / D)) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow (4 : ℝ) (D : ℝ), mul_pow (4 : ℝ), mul_pow (h : ℝ), Real.sq_sqrt (by positivity)]
          have m5 : (D : ℝ) ^ 2 * Fintype.card ι * w * D ≤ h ^ 2 * w := by
            have : (D : ℝ) ^ 2 * (Fintype.card ι * D) ≤ h * h := mul_le_mul m2 m1 (by positivity) (by positivity)
            nlinarith
          have : (D : ℝ) ^ 2 * Fintype.card ι * w ≤ h ^ 2 * (w / D) := by rw [← mul_div_assoc, le_div_iff₀ D0]; exact m5
          linarith
        have m6 := Real.sqrt_nonneg ((w : ℝ) / D)
        have m7 := mul_le_mul_of_nonneg_right m3 m6
        calc 3 * √((4 * D : ℝ) ^ 2 * Fintype.card ι * w) ≤ 3 * (4 * (h * √(w / D))) := by linarith
          _ ≤ _ := by linarith
      refine (abs_add_le _ _).trans ((add_le_add b2 b1).trans (le_of_eq ?_))
      ring
    exact he.trans near

/-- Composition of two exhaustions. -/
lemma Exhausted.comp {L L₁ L₂ : SimpleGraph V} {h h₁ h₂ : ℕ} {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : κ → Equiv.Perm V} {σ' : κ' → Equiv.Perm V}
    (E : Exhausted L h σ L₁ h₁) (E' : Exhausted L₁ h₁ σ' L₂ h₂) : Exhausted L h (Sum.elim σ σ') L₂ h₂ := by
  have sub : ∀ j x y, (σ' j x = y ∨ σ' j y = x) → L₁.Adj x y := fun j x y hh => (E'.cover x y).2 (.inl ⟨j, hh⟩)
  refine ⟨?_, E'.regular, ?_, fun x y => ?_, ?_, ?_⟩
  · rintro (i | i); exacts [E.circuit i, E'.circuit i]
  · have := E.number; have := E'.number; rw [Fintype.card_sum]; omega
  · rw [E.cover, E'.cover]
    simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, or_assoc]
  · rintro (i | i) (j | j) x y h1 h2
    · exact congrArg _ (E.inj i j x y h1 h2)
    · exact absurd (sub j x y h2) (E.rest i x y h1)
    · exact absurd (sub i x y h1) (E.rest j x y h2)
    · exact congrArg _ (E'.inj i j x y h1 h2)
  · rintro (i | i) x y h1
    · exact fun h2 => E.rest i x y h1 ((E'.cover x y).2 (.inr h2))
    · exact E'.rest i x y h1

lemma Exhausted.refl {L : SimpleGraph V} {h : ℕ} (hL : IsRegular L (2 * h)) : Exhausted L h (Empty.elim : Empty → Equiv.Perm V) L h :=
  ⟨fun i => i.elim, hL, by simp, fun x y => ⟨.inr, fun hh => hh.elim (fun ⟨i, _⟩ => i.elim) id⟩, fun i => i.elim, fun i => i.elim⟩

lemma ev_const (c : ℝ) {x : ℝ} (hx : 0 < x) : ∀ᶠ w : ℕ in Filter.atTop, c ≤ (w : ℝ) ^ x :=
  ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- **Exhaustion.** -/
theorem exhaustion : Exhaustion := by
  intro a b ha ha1 hb
  set D₁ := 2 * b + 10 with hD₁
  refine ⟨2 * D₁, fun nn => ?_⟩
  obtain ⟨w₁, hH⟩ := half_peel (a / 2) (b + 1) (D₁ + 2) (by linarith) (by positivity) (by push_cast; linarith [(Nat.cast_nonneg D₁ : (0 : ℝ) ≤ D₁)]) nn
  obtain ⟨w₂, h2⟩ := Filter.eventually_atTop.1 (ev_const 2 (show 0 < a / 2 by linarith))
  refine ⟨max (max w₁ w₂) 1000, fun V _ _ G d I J hw hG L h hLG hL hnear => ?_⟩
  set w := scale V with hwd
  have w3 : 1000 ≤ w := (le_max_right _ _).trans hw
  have w3' : (1000 : ℝ) ≤ w := by exact_mod_cast w3
  have w0 : (0 : ℝ) < w := by linarith
  have hw1 : w₁ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hw2 := h2 w ((le_max_right _ _).trans ((le_max_left _ _).trans hw))
  have hN2 : (2 * Fintype.card V : ℝ) ≤ Real.exp w := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with c | c
    · rw [c]; simp [Real.exp_nonneg]
    · have : (0 : ℝ) < 2 * Fintype.card V := by positivity
      exact (Real.log_le_iff_le_exp this).1 (Nat.le_ceil _)
  have hN : (Fintype.card V : ℝ) ≤ Real.exp w := by have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
                                                    linarith
  set D := w ^ D₁ with hD
  have Dr : (D : ℝ) = (w : ℝ) ^ D₁ := by rw [hD]; push_cast; rfl
  have D2 : 2 ≤ D := by
    calc 2 ≤ w := by omega
      _ = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ D₁ := Nat.pow_le_pow_right (by omega) (by omega)
  -- the error of one stage
  have sq : √(w / D : ℝ) ≤ ((w : ℝ) ^ (b + 4))⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [Dr, inv_pow, ← pow_mul, div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have p1 : (w : ℝ) ^ (b + 4) = (w : ℝ) ^ (b + 1) * w ^ 3 := by rw [← pow_add]
  have p2 : (w : ℝ) ^ (b + 2) = (w : ℝ) ^ (b + 1) * w := by rw [← pow_succ]
  set u := ((w : ℝ) ^ (b + 1))⁻¹ with hu
  have u0 : 0 < u := by positivity
  have sq' : √(w / D : ℝ) ≤ u * ((w : ℝ) ^ 3)⁻¹ := by rw [hu, ← mul_inv, ← p1]; exact sq
  have near' : ((w : ℝ) ^ (b + 2))⁻¹ = u * (w : ℝ)⁻¹ := by rw [p2, mul_inv]
  have sn := Real.sqrt_nonneg ((w : ℝ) / D)
  have wi : (w : ℝ)⁻¹ ≤ 1 / 1000 := by rw [one_div]; exact inv_anti₀ (by norm_num) w3'
  have total_err : (2 * w + 1 : ℝ) * (88 * √(w / D)) + ((w : ℝ) ^ (b + 2))⁻¹ ≤ u := by
    rw [near']
    have h3 : (2 * w + 1 : ℝ) * (88 * √(w / D)) ≤ u * (1 / 2) := by
      calc (2 * w + 1 : ℝ) * (88 * √(w / D)) ≤ (2 * w + 1 : ℝ) * (88 * (u * ((w : ℝ) ^ 3)⁻¹)) := by gcongr
        _ = u * ((2 * w + 1) * 88 * ((w : ℝ) ^ 3)⁻¹) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ u0.le
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith [mul_pos w0 w0]
    nlinarith
  -- half of the cycles of a group
  have hP : ∀ (S : SimpleGraph V) (t : ℕ), S ≤ G → IsRegular S (2 * t) → D ≤ t → t < 2 * D → ∀ e : ℝ, 0 ≤ e → e ≤ u → IsNear G d S (2 * t) e → HalfPeel S t := by
    intro S t hS hSr t1 t2 e e0 e1 he
    have ht : 0 < 2 * t := by omega
    have d0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with c | c
      · exfalso
        -- a vertex of `S` has a neighbour in `G`
        have ne : Nonempty V := by
          by_contra c'
          rw [not_nonempty_iff] at c'
          have : scale V = 0 := by rw [scale, Fintype.card_eq_zero]; simp
          omega
        obtain ⟨x⟩ := ne
        have h4 : (S.neighborSet x).ncard ≤ (G.neighborSet x).ncard := Set.ncard_le_ncard (fun y hy => hS hy) (Set.toFinite _)
        rw [hSr x, hG.regular x] at h4
        omega
      · exact c
    refine hH V S t I J hw1 (host_of_near hG d0 hS hSr ht e0 he (by omega) hb e1 ha ha1 hw2 ?_) (by omega)
    have h5 : ((2 * t : ℕ) : ℝ) ≤ 4 * D := by exact_mod_cast (by omega : 2 * t ≤ 4 * D)
    refine h5.trans ?_
    rw [Dr, Real.rpow_add w0, Real.rpow_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_two]; nlinarith
  -- the induction
  have key : ∀ r ≤ 2 * w, ∀ (L : SimpleGraph V) (h : ℕ), L ≤ G → IsRegular L (2 * h) → h ≤ 2 ^ r →
      IsNear G d L (2 * h) (((w : ℝ) ^ (b + 2))⁻¹ + ((2 * w : ℕ) - r) * (88 * √(w / D))) →
      ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Equiv.Perm V) (L' : SimpleGraph V) (h' : ℕ), h' ≤ w ^ (2 * D₁) ∧ Exhausted L h σ L' h' := by
    intro r
    induction r with
    | zero =>
      intro _ L h _ hL hh _
      exact ⟨Empty, inferInstance, _, L, h, hh.trans (Nat.one_le_pow _ _ (by omega)), Exhausted.refl hL⟩
    | succ r ih =>
      intro hr L h hLG hL hh hnear
      by_cases c : h ≤ w ^ (2 * D₁)
      · exact ⟨Empty, inferInstance, _, L, h, c, Exhausted.refl hL⟩
      have hDh : D ^ 2 ≤ h := by rw [hD, ← pow_mul, mul_comm D₁ 2]; omega
      have r1 : (0 : ℝ) ≤ (2 * w : ℕ) - (r + 1 : ℕ) := sub_nonneg.2 (by exact_mod_cast hr)
      have r2 : ((2 * w : ℕ) - (r + 1 : ℕ) : ℝ) ≤ 2 * w := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      obtain ⟨κ, _, σ, L₁, h₁, t1, t2, t3⟩ := tier (by omega) hN D2 hDh hL hnear fun S t s1 s2 s3 s4 s5 => by
        refine hP S t (s1.trans hLG) s2 s3 s4 _ (by positivity) ?_ s5
        refine le_trans ?_ total_err
        have := mul_le_mul_of_nonneg_right r2 (by positivity : 0 ≤ 88 * √((w : ℝ) / D))
        linarith
      have hL₁ : L₁ ≤ G := fun x y hxy => hLG ((t1.cover x y).2 (.inr hxy))
      obtain ⟨κ', _, σ', L', h', u1, u2⟩ := ih (by omega) L₁ h₁ hL₁ t1.regular (by rw [pow_succ] at hh; omega) (by
        intro f
        refine (t3 f).trans (le_of_eq ?_)
        push_cast; ring)
      exact ⟨κ ⊕ κ', inferInstance, Sum.elim σ σ', L', h', u1, t1.comp u2⟩
  refine key (2 * w) le_rfl L h hLG hL ?_ ?_
  · -- the degree is at most the number of vertices
    rcases isEmpty_or_nonempty V with c | ⟨⟨x⟩⟩
    · have : scale V = 0 := by rw [scale, Fintype.card_eq_zero]; simp
      omega
    have h3 : 2 * h ≤ Fintype.card V := by
      rw [← hL x, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have h4 : (h : ℝ) ≤ (2 : ℝ) ^ (2 * w) := by
      have h5 : (h : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : h ≤ Fintype.card V)
      refine h5.trans (hN.trans ?_)
      rw [pow_mul, ← mul_one (w : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith) _
    exact_mod_cast h4
  · rw [sub_self, zero_mul, add_zero]; exact hnear

end Decomp.Large
