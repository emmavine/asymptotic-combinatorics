module

public import Variance.Fourth.Main

@[expose] public section

/-!
# Proposition 8, tails of a block count under `Q` (`StepTail`)

`blockStat = Σ Y`, `Y` of a row is a subgaussian `Ŷ` up to the entries with many petals (`RowTrunc`): so
`blockStat - (sum of the B)` is a martingale `N` up to `ℓ_b` and to the excesses (`StarTail`); the sum of the `B` is
concentrated (`MeanMgf`) around the main term up to `O(n)`.
-/

namespace Variance.Tail

open Finset Equiv Intercalates Variance.Fourth
open Schedules (Kern)

variable {n : ℕ} {A S : Finset ℕ}

theorem row_next {h : List (Perm (Fin n))} (hh : Rect h) {t : ℕ} (ht : t < h.length) :
    row h t ∈ nextSet (h.take t) ∧ h.take t ++ [row h t] = h.take (t + 1) := by
  have e : h.take t ++ [row h t] = h.take (t + 1) := by
    rw [List.take_succ, List.getElem?_eq_getElem ht]
    unfold row
    rw [List.getD_eq_getElem _ _ ht]
    rfl
  refine ⟨mem_nextSet.2 fun c σ hσ => ?_, e⟩
  have p : Rect (h.take t ++ [row h t]) := by
    rw [e]; exact List.Pairwise.sublist (List.take_sublist _ _) hh
  exact (List.pairwise_append.1 p).2.2 σ hσ _ (List.mem_singleton_self _) c

/-- Petals only increase with the history. -/
theorem excRow_take (w : ℝ) (D : Finset (Fin n)) (h : List (Perm (Fin n))) {t : ℕ} (ht : t < h.length) :
    excRow w D (h.take (t + 1)) t ≤ excRow w D h t := by
  refine sum_le_sum fun c _ => ?_
  have le : petals D (h.take (t + 1)) t c ≤ petals D h t c := by
    unfold petals
    refine card_le_card fun p hp => ?_
    obtain ⟨m, ne1, ne2, e1, e2⟩ := mem_filter.1 hp
    obtain ⟨m1, m2⟩ := mem_product.1 m
    have p1 : p.1 < t + 1 := lt_of_lt_of_le (mem_range.1 m1) (List.length_take_le _ _)
    rw [row_take (Nat.lt_succ_self t), row_take p1] at e1 e2
    have p2 : p.1 < h.length := by omega
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 p2, m2⟩, ne1, ne2, e1, e2⟩
  have le' : (petals D (h.take (t + 1)) t c : ℝ) ≤ petals D h t c := by exact_mod_cast le
  by_cases q : w < (petals D (h.take (t + 1)) t c : ℝ)
  · rw [if_pos q, if_pos (q.trans_le le')]; exact le'
  · rw [if_neg q]
    split_ifs
    exacts [Nat.cast_nonneg _, le_rfl]

theorem excRow_nonneg (w : ℝ) (D : Finset (Fin n)) (h : List (Perm (Fin n))) (k : ℕ) : 0 ≤ excRow w D h k :=
  sum_nonneg fun _ _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

/-! ## The martingale of the truncated counts -/

variable (Y : List (Perm (Fin n)) → Perm (Fin n) → ℝ)

noncomputable def Nm (S : Finset ℕ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ t ∈ (range h.length).filter (· ∈ S), (Y (h.take t) (row h t) - ex (hostG (h.take t)) (Y (h.take t)))

theorem Nm_snoc (h : List (Perm (Fin n))) (a : Perm (Fin n)) :
    Nm Y S (h ++ [a]) = Nm Y S h + if h.length ∈ S then Y h a - ex (hostG h) (Y h) else 0 := by
  unfold Nm
  rw [List.length_append, List.length_singleton, sum_filter, sum_filter, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have tl := mem_range.1 ht
    rw [List.take_append_of_le_length tl.le, row_append _ tl]
  · rw [List.take_left, row_last]

theorem Nm_mgf {T : ℕ} (hT : 2 * T < n) {v : ℝ} (v0 : 0 ≤ v)
    (sg : ∀ h : List (Perm (Fin n)), Rect h → h.length < T → ∀ lam : ℝ,
      ex (hostG h) (fun σ => Real.exp (lam * (Y h σ - ex (hostG h) (Y h)))) ≤ Real.exp (v * lam ^ 2)) (lam : ℝ) :
    (qKern n).E T (fun h => Real.exp (lam * Nm Y S h)) [] ≤ Real.exp (T * (v * lam ^ 2)) := by
  have induct : ∀ k ≤ T, (qKern n).E k (fun h => Real.exp (lam * Nm Y S h)) [] ≤ Real.exp (k * (v * lam ^ 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have z : Nm (n := n) Y S [] = 0 := by simp [Nm]
      rw [Schedules.Kern.E_zero, z]; simp
    | succ k ih =>
      intro hk
      have IH := ih (by omega)
      have st : (qKern n).E (k + 1) (fun h => Real.exp (lam * Nm Y S h)) [] ≤
          (qKern n).E k (fun h => Real.exp (v * lam ^ 2) * Real.exp (lam * Nm Y S h)) [] := by
        rw [Schedules.Kern.E_succ']
        refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
        have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
        have m : ∑ a, (qKern n).p h a • Real.exp (lam * Nm Y S (h ++ [a])) =
            (qKern n).mean (fun a => Real.exp (lam * Nm Y S (h ++ [a]))) h := rfl
        have e : (fun a => Real.exp (lam * Nm Y S (h ++ [a]))) = fun a => Real.exp (lam * Nm Y S h) *
            Real.exp (lam * (if h.length ∈ S then Y h a - ex (hostG h) (Y h) else 0)) := by
          funext a; rw [Nm_snoc, mul_add, Real.exp_add]
        rw [m, mean_ex ne, e, ex_const_mul, mul_comm (Real.exp (v * lam ^ 2))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        by_cases q : h.length ∈ S
        · simp only [if_pos q]
          exact sg h rect (by omega) lam
        · simp only [if_neg q, mul_zero, Real.exp_zero]
          rw [ex_const ne]
          exact Real.one_le_exp (mul_nonneg v0 (sq_nonneg _))
      refine st.trans ?_
      rw [Schedules.Kern.E_mul]
      refine (mul_le_mul_of_nonneg_left IH (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1; push_cast; ring
  exact induct T le_rfl

/-- Chernoff. -/
theorem pr_le_of_mgf {T : ℕ} (hT : 2 * T ≤ n) (f : List (Perm (Fin n)) → ℝ) (u B : ℝ) {lam : ℝ} (l0 : 0 ≤ lam)
    (mgf : (qKern n).E T (fun h => Real.exp (lam * f h)) [] ≤ Real.exp B) :
    (qKern n).pr T (fun h => u ≤ f h) ≤ Real.exp (B - lam * u) := by
  classical
  have le : (qKern n).pr T (fun h => u ≤ f h) ≤
      (qKern n).E T (fun h => Real.exp (-(lam * u)) * Real.exp (lam * f h)) [] := by
    unfold Schedules.Kern.pr
    refine E_mono_rect (T := T) hT fun h _ _ => ?_
    rw [← Real.exp_add]
    split_ifs with q
    · refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left q l0
      linarith
    · exact (Real.exp_pos _).le
  refine le.trans ?_
  rw [Schedules.Kern.E_mul]
  refine (mul_le_mul_of_nonneg_left mgf (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1; ring

theorem pr_mono_rect {T : ℕ} (hT : 2 * T ≤ n) {ι : Type*} (I : Finset ι) (P : List (Perm (Fin n)) → Prop)
    (Q : ι → List (Perm (Fin n)) → Prop) (H : ∀ h : List (Perm (Fin n)), h.length = T → Rect h → P h → ∃ i ∈ I, Q i h) :
    (qKern n).pr T P ≤ ∑ i ∈ I, (qKern n).pr T (Q i) := by
  classical
  unfold Schedules.Kern.pr
  rw [← Schedules.Kern.E_sum]
  refine E_mono_rect (T := T) hT fun h len rect => ?_
  have pos : ∀ i ∈ I, (0 : ℝ) ≤ if Q i h then (1 : ℝ) else 0 := fun i _ => by split_ifs <;> norm_num
  by_cases p : P h
  · rw [if_pos p]
    obtain ⟨i, hi, q⟩ := H h len rect p
    refine le_trans (le_of_eq ?_) (single_le_sum pos hi)
    rw [if_pos q]
  · rw [if_neg p]; exact sum_nonneg pos

theorem stepTail : StepTail := by
  intro trunc star mean η η0 η1
  obtain ⟨Cs₀, nt, tr⟩ := trunc η η0 η1
  obtain ⟨c0, c00, ns, st⟩ := star η η0 η1
  obtain ⟨Cm₀, nm, mgf⟩ := mean
  have R := Intercalates.results
  have mom := R.moments R.expansion
  have var := R.variance mom
  have reg := R.regular R.edge
  have mot := R.motif (R.coloured R.expansion)
  have cod := R.codegree mot
  have any := R.varianceAny mom var
  have opp := R.opposite R.expansion var reg mot cod (R.collision mom var) (R.squares R.expansion var reg) any
  obtain ⟨Cc₀, nc, conc⟩ := R.meanConc R.expansion reg opp (R.meanRow R.expansion)
  set Cs := max Cs₀ 1 with hCs
  set Cm := max Cm₀ 1 with hCm
  set Cc := max Cc₀ 0 with hCc
  have Cs1 : 1 ≤ Cs := le_max_right _ _
  have Cm1 : 1 ≤ Cm := le_max_right _ _
  have Cc0 : 0 ≤ Cc := le_max_right _ _
  set K := Real.exp (2 * Cm) with hK
  have K0 : 0 < K := Real.exp_pos _
  set C := 100 + 16 * Cm + 4 * (2 * K + 3 * Cc + 1) with hC
  set c := min (min (1 / (64 * Cs)) (1 / (128 * Cm))) (c0 * (1 / 100) ^ (2 / 3 : ℝ)) with hc
  have c_pos : 0 < c := by
    refine lt_min (lt_min (by positivity) (by positivity)) (mul_pos c00 (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨c, c_pos, C, max (max nt ns) (max (max nm nc) 2000), fun n hn l ℓ hℓ a b ab u uC => ?_⟩
  have h1 : nt ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have h2 : ns ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have h3 : nm ≤ n := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hn
  have h4 : nc ≤ n := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hn
  have h5 : 2000 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set T := ∑ x, ℓ x with hTdef
  have T2 : 2 * T ≤ n := by omega
  have T2' : 2 * T < n := by omega
  set A := blk (Schedules.blockStart ℓ a) (ℓ a) with hA
  set S := blk (Schedules.blockStart ℓ b) (ℓ b) with hS
  have St : ∀ t ∈ S, t < T := lt_total ℓ b
  have lbT : ℓ b ≤ T := by
    have := start_add_le ℓ b
    omega
  have cardS : S.card = ℓ b := by
    rw [hS]; unfold blk
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have Tn : (T : ℝ) ≤ n := by exact_mod_cast (show T ≤ n by omega)
  have u0 : 0 ≤ u := by
    have : 0 ≤ C := by positivity
    linarith
  -- the truncated counts
  obtain ⟨𝒟, card𝒟, half, trA⟩ := tr n h1
  set w : ℝ := (n : ℝ) ^ η with hw
  have pick : ∀ h : List (Perm (Fin n)), ∃ Yt : Perm (Fin n) → ℝ, Rect h → 1000 * h.length ≤ n →
      (∀ σ, Yt σ ≤ YA A h σ) ∧
      (∀ σ ∈ nextSet h, YA A h σ - Yt σ ≤ ∑ D ∈ 𝒟, excRow w D (h ++ [σ]) h.length) ∧
      BA A h - ex (hostG h) Yt ≤ 1 ∧
      ∀ lam : ℝ, ex (hostG h) (fun σ => Real.exp (lam * (Yt σ - ex (hostG h) Yt))) ≤
        Real.exp (Cs₀ * (lam ^ 2 * (n : ℝ) ^ (1 + 2 * η))) := by
    intro h
    by_cases q : Rect h ∧ 1000 * h.length ≤ n
    · obtain ⟨Yt, hY⟩ := trA A h q.1 q.2
      exact ⟨Yt, fun _ _ => hY⟩
    · exact ⟨fun _ => 0, fun r s => absurd ⟨r, s⟩ q⟩
  choose Y hY using pick
  set p : ℝ := (n : ℝ) ^ (1 + 2 * η) with hp
  have p0 : 0 < p := Real.rpow_pos_of_pos n0 _
  set q : ℝ := (n : ℝ) ^ (2 * η) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos n0 _
  have q1 : 1 ≤ q := Real.one_le_rpow n1 (by linarith)
  have pq : p = n * q := by
    rw [hp, hq, Real.rpow_add n0, Real.rpow_one]
  have nq : (n : ℝ) ^ (-(2 * η)) = q⁻¹ := by rw [hq, Real.rpow_neg n0.le]
  have v0 : 0 ≤ Cs * p := mul_nonneg (by linarith) p0.le
  have sg : ∀ h : List (Perm (Fin n)), Rect h → h.length < T → ∀ lam : ℝ,
      ex (hostG h) (fun σ => Real.exp (lam * (Y h σ - ex (hostG h) (Y h)))) ≤ Real.exp (Cs * p * lam ^ 2) := by
    intro h rect len lam
    refine ((hY h rect (by omega)).2.2.2 lam).trans (Real.exp_le_exp.2 ?_)
    refine (mul_le_mul_of_nonneg_right (le_max_left Cs₀ 1) (mul_nonneg (sq_nonneg lam) p0.le)).trans
      (le_of_eq ?_)
    rw [← hCs]; ring
  -- the martingale
  have tailN : ∀ Z : List (Perm (Fin n)) → Perm (Fin n) → ℝ,
      (∀ h : List (Perm (Fin n)), Rect h → h.length < T → ∀ lam : ℝ,
        ex (hostG h) (fun σ => Real.exp (lam * (Z h σ - ex (hostG h) (Z h)))) ≤ Real.exp (Cs * p * lam ^ 2)) →
      (qKern n).pr T (fun h => u * n / 4 ≤ Nm Z S h) ≤ Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) := by
    intro Z sgZ
    set lam : ℝ := u / (8 * Cs * p) with hlam
    have l0 : 0 ≤ lam := div_nonneg u0 (by positivity)
    have m := Nm_mgf (n := n) (S := S) Z T2' v0 sgZ lam
    refine (pr_le_of_mgf T2 (fun h => Nm Z S h) _ _ l0 m).trans (Real.exp_le_exp.2 ?_)
    have a1 : (T : ℝ) * (Cs * p * lam ^ 2) ≤ n * (Cs * p * lam ^ 2) :=
      mul_le_mul_of_nonneg_right Tn (mul_nonneg v0 (sq_nonneg _))
    have e : (n : ℝ) * (Cs * p * lam ^ 2) - lam * (u * n / 4) = -(1 / (64 * Cs) * (u ^ 2 * q⁻¹)) := by
      rw [hlam, pq]
      have := n0.ne'
      have := q0.ne'
      have : Cs ≠ 0 := by positivity
      field_simp
      ring
    have le : c * (u ^ 2 * q⁻¹) ≤ 1 / (64 * Cs) * (u ^ 2 * q⁻¹) :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 q0.le))
    rw [nq]
    linarith
  have Nplus := tailN Y sg
  have Nminus := tailN (fun h σ => -Y h σ) (fun h rect len lam => by
    have e : (fun σ => Real.exp (lam * (-Y h σ - ex (hostG h) (fun σ => -Y h σ)))) =
        fun σ => Real.exp (-lam * (Y h σ - ex (hostG h) (Y h))) := by
      have m : ex (hostG h) (fun σ => -Y h σ) = -ex (hostG h) (Y h) := by
        have := ex_const_mul (G := hostG h) (-1) (Y h)
        simpa using this
      funext σ; rw [m]; congr 1; ring
    rw [e, ← neg_sq lam]
    exact sg h rect len (-lam))
  have Nneg : ∀ h : List (Perm (Fin n)), Nm (fun h σ => -Y h σ) S h = -Nm Y S h := by
    intro h
    unfold Nm
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    have m : ex (hostG (h.take t)) (fun σ => -Y (h.take t) σ) = -ex (hostG (h.take t)) (Y (h.take t)) := by
      have := ex_const_mul (G := hostG (h.take t)) (-1) (Y (h.take t))
      simpa using this
    rw [m]; ring
  -- the conditional means
  obtain ⟨β, hβ⟩ := mgf n h3 A S T hℓ
  have expb : ∀ lam : ℝ, (qKern n).E T (fun h => Real.exp (lam * (sumB A S h - β))) [] ≤
      Real.exp (Cm * (lam ^ 2 * (n : ℝ) ^ 2 + |lam| * n)) := fun lam =>
    (hβ lam).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have tailB : ∀ s : ℝ, |s| = 1 → (qKern n).pr T (fun h => u * n / 4 ≤ s * (sumB A S h - β)) ≤
      Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) := by
    intro s s1
    set lam : ℝ := u / (8 * Cm * n) with hlam
    have l0 : 0 ≤ lam := div_nonneg u0 (by positivity)
    have m : (qKern n).E T (fun h => Real.exp (lam * (s * (sumB A S h - β)))) [] ≤
        Real.exp (Cm * (lam ^ 2 * (n : ℝ) ^ 2 + lam * n)) := by
      have e : (fun h : List (Perm (Fin n)) => Real.exp (lam * (s * (sumB A S h - β)))) =
          fun h => Real.exp (lam * s * (sumB A S h - β)) := by
        funext h; rw [mul_assoc]
      rw [e]
      have al : |lam * s| = lam := by rw [abs_mul, s1, mul_one, abs_of_nonneg l0]
      have sq : (lam * s) ^ 2 = lam ^ 2 := by rw [← sq_abs, al]
      have := expb (lam * s)
      rwa [al, sq] at this
    refine (pr_le_of_mgf T2 (fun h => s * (sumB A S h - β)) _ _ l0 m).trans (Real.exp_le_exp.2 ?_)
    have e : Cm * (lam ^ 2 * (n : ℝ) ^ 2 + lam * n) - lam * (u * n / 4) = -(u ^ 2 / (64 * Cm)) + u / 8 := by
      rw [hlam]
      have := n0.ne'
      have : Cm ≠ 0 := by positivity
      field_simp
      ring
    have big : u / 8 ≤ u ^ 2 / (128 * Cm) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), sq]
      have : 16 * Cm ≤ u := by
        have : 0 ≤ Cc := Cc0
        linarith
      have := mul_le_mul_of_nonneg_left this u0
      linarith
    have le : c * (u ^ 2 * q⁻¹) ≤ u ^ 2 / (128 * Cm) := by
      have a1 : u ^ 2 * q⁻¹ ≤ u ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ q1)
      have a2 : c ≤ 1 / (128 * Cm) := (min_le_left _ _).trans (min_le_right _ _)
      refine (mul_le_mul a2 a1 (mul_nonneg (sq_nonneg _) (inv_nonneg.2 q0.le)) (by positivity)).trans
        (le_of_eq (by ring))
    have two : u ^ 2 / (64 * Cm) = u ^ 2 / (128 * Cm) + u ^ 2 / (128 * Cm) := by ring
    rw [nq]
    linarith
  -- the excesses
  have tailE : ∀ D ∈ 𝒟, (qKern n).pr T (fun h => u * n / 100 ≤ ∑ k ∈ range T, excRow w D h k) ≤
      Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ))) := by
    intro D hD
    have pos : 0 < u * n / 100 := by
      have : 0 < u := by
        have : (100 : ℝ) ≤ C := by
          have : 0 ≤ Cc := Cc0
          linarith
        linarith
      positivity
    refine (st n h2 T hℓ D (half D hD) _ pos).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have un : 0 ≤ u * n := mul_nonneg u0 n0.le
    have e : (u * n / 100) ^ (2 / 3 : ℝ) = (1 / 100) ^ (2 / 3 : ℝ) * (u * n) ^ (2 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) un]
      congr 1; ring
    have a1 : c * (u * n) ^ (2 / 3 : ℝ) ≤ c0 * (1 / 100) ^ (2 / 3 : ℝ) * (u * n) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg un _)
    refine a1.trans ?_
    rw [mul_assoc, ← e]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) c00.le
  -- the centre
  have centre : |β - blockMain ℓ a b| ≤ (2 * K + 3 * Cc) * n := by
    have Ed := Ed_le (n := n) hℓ a b ab Cc0 (le_max_left _ _) (conc n h4 A) h5
    rw [← hTdef, ← hA, ← hS] at Ed
    have expn : ∀ lam : ℝ, |lam| = 1 / n →
        (qKern n).E T (fun h => Real.exp (lam * (sumB A S h - β))) [] ≤ K := by
      intro lam al
      refine (expb lam).trans (le_of_eq ?_)
      have e : lam ^ 2 * (n : ℝ) ^ 2 + |lam| * n = 2 := by
        rw [← sq_abs lam, al]
        have := n0.ne'
        field_simp
        ring
      rw [e, hK, mul_comm]
    have Ey1 : (qKern n).E T (fun h => |sumB A S h - β|) [] ≤ 2 * K * n := by
      have le : (qKern n).E T (fun h => |sumB A S h - β|) [] ≤ (qKern n).E T (fun h => (n : ℝ) *
          (Real.exp (1 / n * (sumB A S h - β)) + Real.exp (-(1 / n) * (sumB A S h - β)))) [] := by
        refine E_mono_rect (T := T) T2 fun h _ _ => ?_
        have q' := mul_le_mul_of_nonneg_left (abs_le_exp (1 / n * (sumB A S h - β))) n0.le
        have e : (n : ℝ) * |1 / n * (sumB A S h - β)| = |sumB A S h - β| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / n by positivity)]
          have := n0.ne'
          field_simp
        rw [e, ← neg_mul] at q'
        exact q'
      refine le.trans ?_
      rw [Schedules.Kern.E_mul, Schedules.Kern.E_add]
      have p1 := expn (1 / n) (abs_of_pos (by positivity))
      have p2 := expn (-(1 / n)) (by rw [abs_neg, abs_of_pos (by positivity)])
      refine (mul_le_mul_of_nonneg_left (add_le_add p1 p2) n0.le).trans (le_of_eq (by ring))
    have le : (qKern n).E T (fun _ => |β - blockMain ℓ a b|) [] ≤ (qKern n).E T (fun h =>
        |sumB A S h - β| + |sumB A S h - blockMain ℓ a b|) [] := by
      refine E_mono_rect (T := T) T2 fun h _ _ => ?_
      rw [abs_sub_comm (sumB A S h) β]
      exact abs_sub_le _ _ _
    rw [Schedules.Kern.E_const, Schedules.Kern.E_add] at le
    linarith
  -- the union
  set I : Finset (Fin 4 ⊕ Finset (Fin n)) := univ.disjSum 𝒟 with hI
  set Q : Fin 4 ⊕ Finset (Fin n) → List (Perm (Fin n)) → Prop := Sum.elim
    ![fun h => u * n / 4 ≤ Nm Y S h, fun h => u * n / 4 ≤ Nm (fun h σ => -Y h σ) S h,
      fun h => u * n / 4 ≤ 1 * (sumB A S h - β), fun h => u * n / 4 ≤ (-1) * (sumB A S h - β)]
    (fun D h => u * n / 100 ≤ ∑ k ∈ range T, excRow w D h k) with hQ
  have cover : ∀ h : List (Perm (Fin n)), h.length = T → Rect h → u ≤ |zst h ℓ a b| → ∃ i ∈ I, Q i h := by
    intro h len rect big
    by_contra none
    push Not at none
    have g1 : Nm Y S h < u * n / 4 := not_le.1 (none (Sum.inl 0) (by simp [hI]))
    have g2 : Nm (fun h σ => -Y h σ) S h < u * n / 4 := not_le.1 (none (Sum.inl 1) (by simp [hI]))
    have g3 : 1 * (sumB A S h - β) < u * n / 4 := not_le.1 (none (Sum.inl 2) (by simp [hI]))
    have g4 : (-1) * (sumB A S h - β) < u * n / 4 := not_le.1 (none (Sum.inl 3) (by simp [hI]))
    have g5 : ∀ D ∈ 𝒟, ∑ k ∈ range T, excRow w D h k < u * n / 100 := fun D hD =>
      not_le.1 (none (Sum.inr D) (by simp [hI, hD]))
    rw [Nneg] at g2
    have un : 0 ≤ u * n := mul_nonneg u0 n0.le
    set E := ∑ D ∈ 𝒟, ∑ k ∈ range T, excRow w D h k with hE
    have E0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => excRow_nonneg _ _ _ _
    have Eu : E ≤ u * n / 4 := by
      refine (sum_le_sum fun D hD => (g5 D hD).le).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : (𝒟.card : ℝ) ≤ 25 := by exact_mod_cast card𝒟
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
    -- the block count
    have bs : (blockStat h ℓ a b : ℝ) = ∑ t ∈ S, (YA A (h.take t) (row h t) : ℝ) := by
      rw [blockStat_eq ℓ a b ab h (by rw [← hTdef, len])]
    have sB : sumB A S h = ∑ t ∈ S, BA A (h.take t) := sumB_blk ℓ b A h len
    have sN : Nm Y S h = ∑ t ∈ S, (Y (h.take t) (row h t) - ex (hostG (h.take t)) (Y (h.take t))) := by
      unfold Nm
      refine sum_congr ?_ fun _ _ => rfl
      ext t
      rw [mem_filter, mem_range, len]
      exact ⟨fun q => q.2, fun q => ⟨St t q, q⟩⟩
    have each : ∀ t ∈ S,
        Y (h.take t) (row h t) - ex (hostG (h.take t)) (Y (h.take t)) + BA A (h.take t) - 1 ≤
          (YA A (h.take t) (row h t) : ℝ) ∧
        (YA A (h.take t) (row h t) : ℝ) ≤
          Y (h.take t) (row h t) - ex (hostG (h.take t)) (Y (h.take t)) + BA A (h.take t) +
            ∑ D ∈ 𝒟, excRow w D h t := by
      intro t ht
      have tT := St t ht
      have tl : t < h.length := by omega
      have lt : (h.take t).length = t := by rw [List.length_take]; omega
      have rt : Rect (h.take t) := List.Pairwise.sublist (List.take_sublist _ _) rect
      obtain ⟨y1, y2, y3, -⟩ := hY (h.take t) rt (by omega)
      obtain ⟨nx, app⟩ := row_next rect tl
      have mono : ex (hostG (h.take t)) (Y (h.take t)) ≤ BA A (h.take t) := ex_mono fun σ _ => y1 σ
      have x := y2 _ nx
      rw [app, lt] at x
      have x' := x.trans (sum_le_sum fun D _ => excRow_take w D h tl)
      have z := y1 (row h t)
      exact ⟨by linarith, by linarith⟩
    have low : Nm Y S h + sumB A S h - (ℓ b : ℝ) ≤ blockStat h ℓ a b := by
      rw [bs, sN, sB, ← cardS]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun t ht => (each t ht).1)
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have high : (blockStat h ℓ a b : ℝ) ≤ Nm Y S h + sumB A S h + E := by
      rw [bs, sN, sB]
      refine (sum_le_sum fun t ht => (each t ht).2).trans ?_
      rw [sum_add_distrib, sum_add_distrib, hE, sum_comm (s := 𝒟)]
      refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (fun t ht => mem_range.2 (St t ht))
        fun _ _ _ => sum_nonneg fun _ _ => excRow_nonneg _ _ _ _)
    have lbn : (ℓ b : ℝ) ≤ n := (Nat.cast_le.2 lbT).trans Tn
    obtain ⟨cl, cu⟩ := abs_le.1 centre
    have room : (2 * K + 3 * Cc) * n + n ≤ u * n / 4 := by
      have : 4 * (2 * K + 3 * Cc + 1) ≤ u := by linarith
      have := mul_le_mul_of_nonneg_right this n0.le
      linarith
    have z : |(blockStat h ℓ a b : ℝ) - blockMain ℓ a b| < u * n := by
      rw [abs_lt]
      constructor <;> linarith
    have : |zst h ℓ a b| < u := by
      unfold zst
      rw [abs_div, abs_of_pos n0, div_lt_iff₀ n0]
      exact z
    linarith
  refine (pr_mono_rect T2 I _ Q cover).trans ?_
  rw [hI, sum_disjSum, Fin.sum_univ_four]
  simp only [hQ, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  set X := Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) with hX
  set Z := Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ))) with hZ
  have X0 : 0 ≤ X := (Real.exp_pos _).le
  have Z0 : 0 ≤ Z := (Real.exp_pos _).le
  have C100 : 100 ≤ C := by
    have : 0 ≤ Cc := Cc0
    linarith
  have sE : ∑ D ∈ 𝒟, (qKern n).pr T (fun h => u * n / 100 ≤ ∑ k ∈ range T, excRow w D h k) ≤ 25 * Z := by
    refine (sum_le_sum tailE).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card𝒟) Z0
  have t1 := tailB 1 abs_one
  have t2 := tailB (-1) (by rw [abs_neg, abs_one])
  have a1 := mul_le_mul_of_nonneg_right C100 X0
  have a2 := mul_le_mul_of_nonneg_right C100 Z0
  linarith

end Variance.Tail
