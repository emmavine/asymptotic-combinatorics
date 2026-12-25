module

public import IndepPos.Five.Influence

/-!
# From bounded total influence to a polynomial Poincaré inequality

If `∑ v, |influence of u on v| ≤ L` for every `S`, then the down-energy `En` controls the variance on the independent
subsets of `S`, with constant `L * 2 ^ L * choose (max |S| L) L`. Induction on `|S|`, conditioning on one vertex.
-/

@[expose] public section


namespace IndepPos.Five

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Energy of the single removals. -/
noncomputable def En (S : Finset V) (f : Finset V → ℝ) : ℝ := ∑ X ∈ F G S, ∑ u ∈ X, (f X - f (X.erase u)) ^ 2

variable {G}

lemma En_nonneg (S : Finset V) (f : Finset V → ℝ) : 0 ≤ En G S f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-! ## Small sets -/

lemma path_bound (X : Finset V) (f : Finset V → ℝ) :
    (f X - f ∅) ^ 2 ≤ X.card * ∑ Y ∈ X.powerset, ∑ u ∈ Y, (f Y - f (Y.erase u)) ^ 2 := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    set d : Finset V → ℝ := fun Y => ∑ u ∈ Y, (f Y - f (Y.erase u)) ^ 2 with hd
    have d0 : ∀ Y, 0 ≤ d Y := fun Y => sum_nonneg fun _ _ => sq_nonneg _
    set W := ∑ Y ∈ (X.erase u).powerset, d Y with hW
    have h1 : (f (X.erase u) - f ∅) ^ 2 ≤ (X.erase u).card * W := ih _ (erase_ssubset hu)
    have h2 : (f X - f (X.erase u)) ^ 2 + W ≤ ∑ Y ∈ X.powerset, d Y := by
      have a : (f X - f (X.erase u)) ^ 2 ≤ d X :=
        single_le_sum (f := fun w => (f X - f (X.erase w)) ^ 2) (fun _ _ => sq_nonneg _) hu
      have b : d X + W ≤ ∑ Y ∈ X.powerset, d Y := by
        have hn : X ∉ (X.erase u).powerset := fun h => notMem_erase u X (mem_powerset.1 h hu)
        rw [hW, ← sum_insert hn]
        refine sum_le_sum_of_subset_of_nonneg (insert_subset (mem_powerset_self X)
          (powerset_mono.2 (erase_subset _ _))) fun Y _ _ => d0 Y
      linarith
    have hk : ((X.erase u).card : ℝ) + 1 = X.card := by exact_mod_cast card_erase_add_one hu
    have hk0 : (0 : ℝ) ≤ (X.erase u).card := Nat.cast_nonneg _
    have hW0 : 0 ≤ W := sum_nonneg fun Y _ => d0 Y
    set k : ℝ := ((X.erase u).card : ℝ)
    set a := f X - f (X.erase u) with ha
    set b := f (X.erase u) - f ∅ with hb
    have e : f X - f ∅ = a + b := by rw [ha, hb]; ring
    have key : (a + b) ^ 2 ≤ (k + 1) * (a ^ 2 + W) := by
      rcases hk0.eq_or_lt with h | h
      · have hb0 : b = 0 := by
          have : b ^ 2 ≤ 0 := by rw [← h, zero_mul] at h1; exact h1
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
        rw [← h, hb0, add_zero, zero_add, one_mul]; linarith
      · have : k * (a + b) ^ 2 ≤ k * ((k + 1) * (a ^ 2 + W)) := by
          nlinarith [sq_nonneg (k * a - b), mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ k + 1)]
        exact le_of_mul_le_mul_left this h
    rw [e, ← hk]
    exact key.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

lemma card_F_le (S : Finset V) : (F G S).card ≤ 2 ^ S.card :=
  (card_filter_le _ _).trans_eq (card_powerset S)

lemma crude {L : ℕ} {S : Finset V} (hS : S.card ≤ L) (f : Finset V → ℝ) :
    ∑ X ∈ F G S, (f X - f ∅) ^ 2 ≤ L * 2 ^ L * En G S f := by
  have h : ∀ X ∈ F G S, (f X - f ∅) ^ 2 ≤ L * En G S f := by
    intro X hX
    obtain ⟨h1, h2⟩ := mem_F.1 hX
    have hsub : X.powerset ⊆ F G S := fun Y hY => by
      rw [mem_powerset] at hY
      exact mem_F.2 ⟨hY.trans h1, fun a ha b hb => h2 a (hY ha) b (hY hb)⟩
    refine (path_bound X f).trans (mul_le_mul (by exact_mod_cast (card_le_card h1).trans hS)
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine (sum_le_sum h).trans ?_
  have hc : ((F G S).card : ℝ) ≤ 2 ^ L := by
    exact_mod_cast (card_F_le S).trans (Nat.pow_le_pow_right two_pos hS)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) (En_nonneg S f))).trans_eq ?_
  ring

/-! ## The spectral step -/

/-- The mean minimises the sum of squares. -/
lemma sum_sq_mean_le {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) :
    ∑ x ∈ s, (g x - (∑ y ∈ s, g y) / s.card) ^ 2 ≤ ∑ x ∈ s, (g x - c) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hs).ne'
  set m := (∑ y ∈ s, g y) / s.card with hm
  have h0 : ∑ x ∈ s, (g x - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm, mul_div_cancel₀ _ hn, sub_self]
  have e : ∑ x ∈ s, (g x - c) ^ 2 = ∑ x ∈ s, (g x - m) ^ 2 + s.card * (m - c) ^ 2 := by
    have : ∀ x ∈ s, (g x - c) ^ 2 = (g x - m) ^ 2 + (2 * (m - c)) * (g x - m) + (m - c) ^ 2 := fun x _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero, sum_const,
      nsmul_eq_mul]
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Spectral independence in variational form. -/
lemma spectral {S : Finset V} {L : ℝ} (hL : 0 ≤ L) (hrow : ∀ u ∈ S, row G S u ≤ L) (h : Finset V → ℝ)
    (h0 : ∑ X ∈ F G S, h X = 0) :
    ∑ v ∈ S, ((∑ X ∈ F G S, if v ∈ X then h X else 0) / (F G S).card) ^ 2 / (occ G S v * (1 - occ G S v))
      ≤ L * ((∑ X ∈ F G S, h X ^ 2) / (F G S).card) := by
  set Z : ℝ := ((F G S).card : ℝ) with hZ
  have hZ0 : 0 < Z := card_F_pos S
  set c : V → ℝ := fun v => (∑ X ∈ F G S, if v ∈ X then h X else 0) / Z with hc
  set w : V → ℝ := fun v => occ G S v * (1 - occ G S v) with hw
  have w0 : ∀ v ∈ S, 0 < w v := fun v hv => by
    have := occ_le_half (G := G) hv
    exact mul_pos (occ_pos hv) (by linarith)
  set a : V → ℝ := fun v => c v / w v with ha
  set Q := ∑ v ∈ S, c v ^ 2 / w v with hQ
  change Q ≤ _
  have Q0 : 0 ≤ Q := sum_nonneg fun v hv => div_nonneg (sq_nonneg _) (w0 v hv).le
  have Qa : Q = ∑ v ∈ S, a v * c v := sum_congr rfl fun v hv => by rw [ha]; ring
  have Qw : ∑ v ∈ S, a v ^ 2 * w v = Q := sum_congr rfl fun v hv => by
    have := (w0 v hv).ne'
    simp only [ha]; field_simp
  -- indicators
  set χ : V → Finset V → ℝ := fun v X => (if v ∈ X then 1 else 0) - occ G S v with hχ
  have ind : ∀ v, ∑ X ∈ F G S, (if v ∈ X then (1 : ℝ) else 0) = occ G S v * Z := by
    intro v
    rw [sum_boole, occ, ← hZ, div_mul_cancel₀ _ hZ0.ne']
  set g : Finset V → ℝ := fun X => ∑ v ∈ S, a v * χ v X with hg
  have hgh : ∑ X ∈ F G S, h X * g X = Z * Q := by
    have : ∀ v ∈ S, ∑ X ∈ F G S, h X * (a v * χ v X) = Z * (a v * c v) := by
      intro v _
      have e : ∀ X, h X * (a v * χ v X) = a v * (if v ∈ X then h X else 0) - a v * occ G S v * h X := fun X => by
        simp only [hχ]; split_ifs <;> ring
      simp only [e]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h0, mul_zero, sub_zero]
      simp only [hc]; field_simp
    simp only [hg, mul_sum]
    rw [sum_comm, sum_congr rfl this, ← mul_sum, Qa]
  -- covariances
  have cov : ∀ u ∈ S, ∀ v, ∑ X ∈ F G S, χ u X * χ v X = Z * (w u * dlt G S u v) := by
    intro u hu v
    have two : ∑ X ∈ F G S, (if u ∈ X then (1 : ℝ) else 0) * (if v ∈ X then 1 else 0)
        = Z * (occ G S u * (occ G (Sd G S u) v + if v = u then 1 else 0)) := by
      have z1 : (0 : ℝ) < (F G (Sd G S u)).card := card_F_pos _
      have e : ∑ X ∈ F G S, (if u ∈ X then (1 : ℝ) else 0) * (if v ∈ X then 1 else 0)
          = ∑ Y ∈ F G (Sd G S u), if v ∈ insert u Y then (1 : ℝ) else 0 := by
        rw [sum_F_split hu]
        have b : ∑ X ∈ F G (S.erase u), (if u ∈ X then (1 : ℝ) else 0) * (if v ∈ X then 1 else 0) = 0 :=
          sum_eq_zero fun X hX => by
            rw [if_neg (fun k => notMem_erase u S ((mem_F.1 hX).1 k)), zero_mul]
        rw [b, add_zero]
        exact sum_congr rfl fun Y _ => by rw [if_pos (mem_insert_self _ _), one_mul]
      have e2 : ∑ Y ∈ F G (Sd G S u), (if v ∈ insert u Y then (1 : ℝ) else 0)
          = (F G (Sd G S u)).card * (occ G (Sd G S u) v + if v = u then 1 else 0) := by
        by_cases hvu : v = u
        · subst hvu
          have n : v ∉ Sd G S v := fun k => notMem_erase v S (Sd_sub S v k)
          rw [occ_notMem n, if_pos rfl, zero_add, mul_one]
          simp
        · rw [if_neg hvu, add_zero]
          have : ∀ Y ∈ F G (Sd G S u), (if v ∈ insert u Y then (1 : ℝ) else 0) = if v ∈ Y then 1 else 0 :=
            fun Y _ => by simp [hvu]
          rw [sum_congr rfl this, sum_boole, occ, mul_div_cancel₀ _ z1.ne']
      rw [e, e2, occ_self hu, ← hZ]
      field_simp
    have htot : occ G S v = occ G S u * (occ G (Sd G S u) v + if v = u then 1 else 0)
        + (1 - occ G S u) * occ G (S.erase u) v := by
      have s := occ_step (G := G) hu v
      unfold dlt at s
      linear_combination -s
    have e : ∀ X, χ u X * χ v X = (if u ∈ X then (1 : ℝ) else 0) * (if v ∈ X then 1 else 0)
        - occ G S v * (if u ∈ X then 1 else 0) - occ G S u * (if v ∈ X then 1 else 0) + occ G S u * occ G S v :=
      fun X => by simp only [hχ]; ring
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, two, ind, ind, sum_const,
      nsmul_eq_mul, ← hZ]
    simp only [hw, dlt]
    linear_combination (-(Z * occ G S u)) * htot
  have hg2 : ∑ X ∈ F G S, g X ^ 2 ≤ Z * (L * Q) := by
    have e1 : ∑ X ∈ F G S, g X ^ 2 = ∑ u ∈ S, ∑ v ∈ S, a u * a v * ∑ X ∈ F G S, χ u X * χ v X := by
      simp only [hg, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun X _ => by ring
    set C : V → V → ℝ := fun u v => ∑ X ∈ F G S, χ u X * χ v X with hC
    have Csymm : ∀ u v, C u v = C v u := fun u v => sum_congr rfl fun X _ => mul_comm _ _
    have Cabs : ∀ u ∈ S, ∑ v ∈ S, |C u v| ≤ Z * (w u * L) := by
      intro u hu
      have e : ∀ v ∈ S, |C u v| = Z * w u * |dlt G S u v| := fun v _ => by
        rw [hC]; simp only [cov u hu v]
        rw [abs_mul, abs_mul, abs_of_nonneg hZ0.le, abs_of_nonneg (w0 u hu).le]
        ring
      have e3 : Z * (w u * L) = Z * w u * L := by ring
      rw [sum_congr rfl e, ← mul_sum, e3]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hZ0.le (w0 u hu).le)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => abs_nonneg _).trans (hrow u hu)
    have schur : ∑ u ∈ S, ∑ v ∈ S, a u * a v * C u v ≤ ∑ u ∈ S, a u ^ 2 * ∑ v ∈ S, |C u v| := by
      have k : ∀ u v, a u * a v * C u v ≤ a u ^ 2 * |C u v| / 2 + a v ^ 2 * |C v u| / 2 := by
        intro u v
        rw [Csymm v u]
        have h1 : a u * a v * C u v ≤ |a u * a v| * |C u v| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |a u * a v| ≤ (a u ^ 2 + a v ^ 2) / 2 := by
          rw [abs_mul, ← sq_abs (a u), ← sq_abs (a v)]
          nlinarith [sq_nonneg (|a u| - |a v|)]
        have := h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        linarith
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => k u v).trans_eq ?_
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun u v => a v ^ 2 * |C v u| / 2), ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [e1]
    refine schur.trans ((sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (Cabs u hu) (sq_nonneg _)).trans_eq ?_)
    rw [← Qw, mul_sum, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq (F G S) h g
  rw [hgh] at cs
  have h2 : (Z * Q) ^ 2 ≤ (∑ X ∈ F G S, h X ^ 2) * (Z * (L * Q)) :=
    cs.trans (mul_le_mul_of_nonneg_left hg2 (sum_nonneg fun _ _ => sq_nonneg _))
  set E := ∑ X ∈ F G S, h X ^ 2 with hE
  have E0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  rcases Q0.eq_or_lt with q | q
  · rw [← q]; exact mul_nonneg hL (div_nonneg E0 hZ0.le)
  have h3 : Z * Q ≤ L * E := by
    have : (Z * Q) * (Z * Q) ≤ (Z * Q) * (L * E) := by
      calc (Z * Q) * (Z * Q) = (Z * Q) ^ 2 := by ring
        _ ≤ E * (Z * (L * Q)) := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (mul_pos hZ0 q)
  rw [← mul_div_assoc, le_div_iff₀ hZ0, mul_comm]
  exact h3

/-! ## The induction -/

lemma choose_step {n L : ℕ} (h : L ≤ n) :
    ((n + 1).choose L : ℝ) * ((n : ℝ) + 1 - L) = n.choose L * ((n : ℝ) + 1) := by
  have := Nat.choose_mul_succ_eq n L
  have e : ((n.choose L * (n + 1) : ℕ) : ℝ) = (((n + 1).choose L * (n + 1 - L) : ℕ) : ℝ) := by rw [this]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : L ≤ n + 1)] at e
  push_cast at e
  linarith

/-- **Poincaré inequality** on the independent subsets of `S`. -/
theorem gap {L : ℕ} (hrow : ∀ S : Finset V, ∀ u ∈ S, row G S u ≤ L) (S : Finset V) (f : Finset V → ℝ) :
    ∃ c : ℝ, ∑ X ∈ F G S, (f X - c) ^ 2 ≤ (L * 2 ^ L * (max S.card L).choose L : ℕ) * En G S f := by
  induction hn : S.card using Nat.strong_induction_on generalizing S f with
  | _ n ih =>
    rcases Nat.lt_or_ge L n with hLn | hLn
    swap
    · refine ⟨f ∅, ?_⟩
      rw [max_eq_right hLn, Nat.choose_self, mul_one]
      push_cast
      exact crude (hn ▸ hLn) f
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hLm : L ≤ m := by omega
    set K : ℕ := L * 2 ^ L * m.choose L with hK
    set Z : ℝ := ((F G S).card : ℝ) with hZ
    have hZ0 : 0 < Z := card_F_pos S
    set μ := (∑ X ∈ F G S, f X) / Z with hμ
    set h : Finset V → ℝ := fun X => f X - μ with hh
    have h0 : ∑ X ∈ F G S, h X = 0 := by
      rw [hh]; simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [← hZ, hμ, mul_div_cancel₀ _ hZ0.ne', sub_self]
    set Var := ∑ X ∈ F G S, h X ^ 2 with hVar
    have hind : ∀ T : Finset V, T.card ≤ m → ∀ g : Finset V → ℝ, ∃ c : ℝ,
        ∑ X ∈ F G T, (g X - c) ^ 2 ≤ K * En G T g := by
      intro T hT g
      obtain ⟨c, hc⟩ := ih T.card (by omega) T g rfl
      refine ⟨c, hc.trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg T g))⟩
      have : (max T.card L).choose L ≤ m.choose L := Nat.choose_le_choose L (max_le hT hLm)
      exact_mod_cast Nat.mul_le_mul_left _ this
    have step : ∀ v ∈ S, Var ≤ K * ∑ X ∈ F G S, ∑ u ∈ X.erase v, (f X - f (X.erase u)) ^ 2 +
        Z * (((∑ X ∈ F G S, if v ∈ X then h X else 0) / Z) ^ 2 / (occ G S v * (1 - occ G S v))) := by
      intro v hv
      set A := F G (Sd G S v) with hA
      set B := F G (S.erase v) with hB
      set a : ℝ := (A.card : ℝ) with ha
      set b : ℝ := (B.card : ℝ) with hb
      have a0 : 0 < a := card_F_pos _
      have b0 : 0 < b := card_F_pos _
      have hab : Z = a + b := card_F_split hv
      set D := ∑ Y ∈ A, h (insert v Y) with hD
      have hDc : (∑ X ∈ F G S, if v ∈ X then h X else 0) = D := by
        rw [sum_F_split hv]
        have z : ∑ X ∈ F G (S.erase v), (if v ∈ X then h X else 0) = 0 :=
          sum_eq_zero fun X hX => if_neg fun k => notMem_erase v S ((mem_F.1 hX).1 k)
        rw [z, add_zero]
        exact sum_congr rfl fun Y _ => if_pos (mem_insert_self _ _)
      have hDb : ∑ X ∈ B, h X = -D := by
        have := sum_F_split (G := G) hv h
        rw [h0] at this; linarith
      have dec : ∀ (s : Finset (Finset V)) (g : Finset V → ℝ) (t : ℝ), (s.card : ℝ) = t → t ≠ 0 →
          ∑ x ∈ s, g x ^ 2 = ∑ x ∈ s, (g x - (∑ y ∈ s, g y) / t) ^ 2 + (∑ y ∈ s, g y) ^ 2 / t := by
        intro s g t ht t0
        set M := ∑ y ∈ s, g y with hM
        have e : ∀ x ∈ s, (g x - M / t) ^ 2 = g x ^ 2 - (2 * (M / t)) * g x + (M / t) ^ 2 := fun x _ => by ring
        rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hM, sum_const, nsmul_eq_mul, ht]
        field_simp; ring
      have split : Var = ∑ Y ∈ A, h (insert v Y) ^ 2 + ∑ X ∈ B, h X ^ 2 := sum_F_split hv _
      have dA := dec A (fun Y => h (insert v Y)) a rfl a0.ne'
      have dB := dec B h b rfl b0.ne'
      rw [← hD] at dA
      rw [hDb, neg_sq] at dB
      have card1 : (Sd G S v).card ≤ m := by
        have := (card_le_card (Sd_sub (G := G) S v)).trans_eq (card_erase_of_mem hv)
        omega
      have card2 : (S.erase v).card ≤ m := by rw [card_erase_of_mem hv]; omega
      -- the part with `v` occupied
      have bA : ∑ Y ∈ A, (h (insert v Y) - D / a) ^ 2 ≤
          K * ∑ Y ∈ A, ∑ u ∈ (insert v Y).erase v, (f (insert v Y) - f ((insert v Y).erase u)) ^ 2 := by
        obtain ⟨c, hc⟩ := hind _ card1 fun Y => f (insert v Y)
        have m1 := sum_sq_mean_le A (fun Y => h (insert v Y)) (c - μ)
        rw [← hD, ← ha] at m1
        have e1 : ∑ Y ∈ A, (h (insert v Y) - (c - μ)) ^ 2 = ∑ Y ∈ A, (f (insert v Y) - c) ^ 2 :=
          sum_congr rfl fun Y _ => by simp only [hh]; ring
        refine (m1.trans (e1.le.trans hc)).trans_eq ?_
        congr 1
        refine sum_congr rfl fun Y hY => ?_
        have hvY := notMem_of_F_Sd hY
        rw [erase_insert hvY]
        refine sum_congr rfl fun u hu => ?_
        rw [erase_insert_of_ne (fun k => hvY (by rw [k]; exact hu))]
      have bB : ∑ X ∈ B, (h X - (-D) / b) ^ 2 ≤ K * ∑ X ∈ B, ∑ u ∈ X.erase v, (f X - f (X.erase u)) ^ 2 := by
        obtain ⟨c, hc⟩ := hind _ card2 f
        have m1 := sum_sq_mean_le B h (c - μ)
        rw [hDb, ← hb] at m1
        have e1 : ∑ X ∈ B, (h X - (c - μ)) ^ 2 = ∑ X ∈ B, (f X - c) ^ 2 :=
          sum_congr rfl fun X _ => by simp only [hh]; ring
        refine (m1.trans (e1.le.trans hc)).trans_eq ?_
        congr 1
        refine sum_congr rfl fun X hX => ?_
        rw [erase_eq_of_notMem fun k => notMem_erase v S ((mem_F.1 hX).1 k)]
      have between : D ^ 2 / a + D ^ 2 / b = Z * ((D / Z) ^ 2 / (occ G S v * (1 - occ G S v))) := by
        have e1 : occ G S v = a / Z := occ_self hv
        have e2 : 1 - occ G S v = b / Z := by
          rw [e1, hab]; field_simp; ring
        rw [e2, e1]
        field_simp
        rw [hab]; ring
      have esum : ∑ X ∈ F G S, ∑ u ∈ X.erase v, (f X - f (X.erase u)) ^ 2 =
          ∑ Y ∈ A, ∑ u ∈ (insert v Y).erase v, (f (insert v Y) - f ((insert v Y).erase u)) ^ 2 +
            ∑ X ∈ B, ∑ u ∈ X.erase v, (f X - f (X.erase u)) ^ 2 := sum_F_split hv _
      rw [hDc, esum, mul_add, ← between, split, dA, dB]
      linarith
    have hsum := sum_le_sum step
    rw [sum_const, nsmul_eq_mul, hn, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have en : ∑ v ∈ S, ∑ X ∈ F G S, ∑ u ∈ X.erase v, (f X - f (X.erase u)) ^ 2 ≤ ((m : ℝ) + 1) * En G S f := by
      have : ((m : ℝ) + 1) * En G S f = ∑ v ∈ S, En G S f := by
        rw [sum_const, nsmul_eq_mul, hn]; push_cast; ring
      rw [this]
      exact sum_le_sum fun v _ => sum_le_sum fun X _ =>
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
    have sp := spectral (G := G) (S := S) (Nat.cast_nonneg L) (hrow S) h h0
    rw [← hZ, ← hVar] at sp
    have sp' := mul_le_mul_of_nonneg_left sp hZ0.le
    have e : Z * ((L : ℝ) * (Var / Z)) = L * Var := by field_simp
    rw [e] at sp'
    have main : ((m : ℝ) + 1 - L) * Var ≤ K * (((m : ℝ) + 1) * En G S f) := by
      have := mul_le_mul_of_nonneg_left en (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
      push_cast at hsum
      linarith
    refine ⟨μ, ?_⟩
    change Var ≤ _
    rw [max_eq_left (by omega : L ≤ m + 1)]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 - L := by
      have : (L : ℝ) ≤ m := by exact_mod_cast hLm
      linarith
    refine le_of_mul_le_mul_left (main.trans_eq ?_) hpos
    have cs := choose_step hLm
    simp only [hK, Nat.cast_mul, Nat.cast_pow]
    linear_combination (-((L : ℝ) * ((2 : ℕ) : ℝ) ^ L * En G S f)) * cs

end IndepPos.Five
