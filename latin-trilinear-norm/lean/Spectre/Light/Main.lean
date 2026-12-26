module

public import Spectre.Steps
public import Intercalates.EdgeProbability
public import Intercalates.Process

/-!
# The light triples (`LightStep : Bernstein → LightTail`)

`dev F = ∑_l a_l(Φ_l)` with `Φ_l` deterministic and `a_l(G) = G(row l) - (sum of G on the free cells)/(n-l)`;
`a_l = ξ_l + ε_l`, `ξ_l` the martingale increment (Bernstein), `ε_l` small (edge probability).
-/

@[expose] public section


namespace Spectre.Light

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

variable {n : ℕ}

noncomputable def total (G : Fin n → Fin n → ℝ) : ℝ := ∑ c, ∑ s, G c s

noncomputable def free (G : Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ c, ∑ s, if hostG h c s then G c s else 0

theorem swap3 (I : Finset ℕ) (f : ℕ → Fin n → Fin n → ℝ) :
    ∑ c, ∑ s, ∑ r ∈ I, f r c s = ∑ r ∈ I, ∑ c, ∑ s, f r c s :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-- The sum on the free cells. -/
theorem free_eq (G : Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) (rect : Rect h) : ∀ t ≤ h.length,
    free G (h.take t) = total G - ∑ i ∈ range t, along G (row h i) := by
  intro t
  induction t with
  | zero =>
    intro _
    have z : ∀ c s : Fin n, hostG ([] : List (Perm (Fin n))) c s := fun c s σ hσ => absurd hσ List.not_mem_nil
    simp [free, total, z]
  | succ t ih =>
    intro ht
    have tl : t < h.length := ht
    have app : h.take t ++ [row h t] = h.take (t + 1) := by
      rw [List.take_succ, List.getElem?_eq_getElem tl]
      unfold row
      rw [List.getD_eq_getElem _ _ tl]
      rfl
    have p : Rect (h.take t ++ [row h t]) := by
      rw [app]; exact List.Pairwise.sublist (List.take_sublist _ _) rect
    have fr : ∀ c, hostG (h.take t) c (row h t c) := fun c σ hσ =>
      (List.pairwise_append.1 p).2.2 σ hσ _ (List.mem_singleton_self _) c
    rw [sum_range_succ, ← sub_sub, ← ih (by omega), ← app]
    unfold free along
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    have one : G c (row h t c) = ∑ s, if row h t c = s then G c s else 0 := by
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [one, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [hostG_snoc]
    by_cases q : row h t c = s
    · have f : hostG (h.take t) c s := q ▸ fr c
      simp [q, f]
    · simp [q]

/-- The mean of a row, from the edge probability. -/
theorem mean_row : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (H : Fin n → Fin n → Prop) [DecidableRel H] (t : ℕ),
    IsHost H n t → 1000 * t ≤ n → ∀ G : Fin n → Fin n → ℝ,
      |ex H (along G) - (∑ c, ∑ s, if H c s then G c s else 0) / ((n : ℝ) - t)| ≤
        C * (∑ c, ∑ s, |G c s|) / (n : ℝ) ^ 2 := by
  obtain ⟨C, n₀, E⟩ := edgeProbability
  refine ⟨2 * |C|, by positivity, max n₀ 1000, fun n hn H _ t host ht G => ?_⟩
  have n1 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have half : (n : ℝ) / 2 ≤ (n : ℝ) - t := by
    have : (2 : ℝ) * t ≤ n := by exact_mod_cast (show 2 * t ≤ n by omega)
    linarith
  have d0 : (0 : ℝ) < (n : ℝ) - t := by linarith
  have split : ex H (along G) = ∑ e ∈ edges H, G e.1 e.2 * PrS H {e} := ex_linear fun e => G e.1 e.2
  have cells : (∑ c, ∑ s, if H c s then G c s else 0) = ∑ e ∈ edges H, G e.1 e.2 := by
    unfold edges
    rw [sum_filter, Fintype.sum_prod_type]
  have each : ∀ e ∈ edges H, |PrS H {e} - 1 / ((n : ℝ) - t)| ≤ 2 * |C| / (n : ℝ) ^ 2 := by
    intro e he
    have h := (E n (le_trans (le_max_left _ _) hn) H t host ht e he).trans
      (div_le_div_of_nonneg_right (le_abs_self C) n0.le)
    have e1 : PrS H {e} - 1 / ((n : ℝ) - t) = (((n : ℝ) - t) * PrS H {e} - 1) / ((n : ℝ) - t) := by
      field_simp
    rw [e1, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left half (show 0 ≤ 2 * |C| / (n : ℝ) ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have diff : ex H (along G) - (∑ c, ∑ s, if H c s then G c s else 0) / ((n : ℝ) - t) =
      ∑ e ∈ edges H, G e.1 e.2 * (PrS H {e} - 1 / ((n : ℝ) - t)) := by
    rw [split, cells, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [diff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have le : ∀ e ∈ edges H, |G e.1 e.2 * (PrS H {e} - 1 / ((n : ℝ) - t))| ≤ |G e.1 e.2| * (2 * |C| / (n : ℝ) ^ 2) := by
    intro e he
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (each e he) (abs_nonneg _)
  refine (sum_le_sum le).trans ?_
  have all : ∑ e ∈ edges H, |G e.1 e.2| ≤ ∑ c, ∑ s, |G c s| := by
    rw [← Fintype.sum_prod_type' (f := fun c s => |G c s|)]
    exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right all (by positivity)).trans (le_of_eq ?_)
  ring

/-- Deterministic identity: a partial sum written with the increments `a l`. -/
theorem drift (v a : ℕ → ℝ) (T : ℕ) (hT : T < n) (ha : ∀ l < T, a l = v l + (∑ i ∈ range l, v i) / ((n : ℝ) - l)) :
    ∀ t ≤ T, (∑ i ∈ range t, v i) / ((n : ℝ) - t) = ∑ l ∈ range t, a l / ((n : ℝ) - l - 1) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have h1 : (0 : ℝ) < (n : ℝ) - t - 1 := by
      have : (t : ℝ) + 1 < n := by exact_mod_cast (show t + 1 < n by omega)
      linarith
    have h2 : (n : ℝ) - t ≠ 0 := by linarith
    rw [sum_range_succ _ t, sum_range_succ (fun l => a l / ((n : ℝ) - l - 1)), ← ih (by omega), ha t (by omega),
      Nat.cast_succ, ← sub_sub]
    have h3 := h1.ne'
    field_simp
    ring

/-- The deterministic functions. -/
noncomputable def Phi (F : ℕ → Fin n → Fin n → ℝ) (T l : ℕ) : Fin n → Fin n → ℝ :=
  fun c s => F l c s - (∑ r ∈ Ico (l + 1) T, F r c s) / ((n : ℝ) - l - 1)

noncomputable def inc (G : Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) (l : ℕ) : ℝ :=
  along G (row h l) - free G (h.take l) / ((n : ℝ) - l)

theorem dev_eq (F : ℕ → Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) (rect : Rect h) (T : ℕ) (hT : T < n)
    (len : T ≤ h.length) :
    ∑ r ∈ range T, (along (F r) (row h r) - total (F r) / n) = ∑ l ∈ range T, inc (Phi F T l) h l := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- each function separately
  have one : ∀ r ∈ range T, along (F r) (row h r) - total (F r) / n =
      inc (F r) h r - ∑ l ∈ range r, inc (F r) h l / ((n : ℝ) - l - 1) := by
    intro r hr
    have rT := mem_range.1 hr
    set v : ℕ → ℝ := fun i => along (F r) (row h i) - total (F r) / n with hv
    have ha : ∀ l < T, inc (F r) h l = v l + (∑ i ∈ range l, v i) / ((n : ℝ) - l) := by
      intro l hl
      have d0 : (n : ℝ) - l ≠ 0 := by
        have : (l : ℝ) < n := by exact_mod_cast (show l < n by omega)
        linarith
      unfold inc
      rw [free_eq (F r) h rect l (by omega)]
      simp only [hv]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have := n0.ne'
      field_simp
      ring
    rw [← drift v (inc (F r) h) T hT ha r rT.le, ha r rT]
    simp only [hv]; ring
  rw [sum_congr rfl one, sum_sub_distrib]
  -- exchange of the sums
  have swap : ∑ r ∈ range T, ∑ l ∈ range r, inc (F r) h l / ((n : ℝ) - l - 1) =
      ∑ l ∈ range T, ∑ r ∈ Ico (l + 1) T, inc (F r) h l / ((n : ℝ) - l - 1) := by
    refine sum_comm' fun r l => ?_
    simp only [mem_range, mem_Ico]
    omega
  rw [swap, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have lin : inc (Phi F T l) h l =
      inc (F l) h l - (∑ r ∈ Ico (l + 1) T, inc (F r) h l) / ((n : ℝ) - l - 1) := by
    have al : along (Phi F T l) (row h l) =
        along (F l) (row h l) - (∑ r ∈ Ico (l + 1) T, along (F r) (row h l)) / ((n : ℝ) - l - 1) := by
      unfold along Phi
      rw [sum_sub_distrib, ← sum_div, sum_comm]
    have fr : free (Phi F T l) (h.take l) =
        free (F l) (h.take l) - (∑ r ∈ Ico (l + 1) T, free (F r) (h.take l)) / ((n : ℝ) - l - 1) := by
      have e : ∀ c s : Fin n, (if hostG (h.take l) c s then Phi F T l c s else 0) =
          (if hostG (h.take l) c s then F l c s else 0) -
            (∑ r ∈ Ico (l + 1) T, if hostG (h.take l) c s then F r c s else 0) / ((n : ℝ) - l - 1) := by
        intro c s
        unfold Phi
        split_ifs
        · rfl
        · simp
      unfold free
      rw [sum_congr rfl fun c _ => sum_congr rfl fun s _ => e c s]
      simp only [sum_sub_distrib, ← sum_div]
      rw [swap3 (Ico (l + 1) T) fun r c s => if hostG (h.take l) c s then F r c s else 0]
    unfold inc
    rw [al, fr, sum_sub_distrib, ← sum_div]
    ring
  rw [lin, sum_div]

theorem lightStep : LightStep := by
  intro bern A
  obtain ⟨lam0, l0, Cb, Cb0, nb, B⟩ := bern
  obtain ⟨Ce, Ce0, ne', mr⟩ := mean_row
  set K := 3 * Cb * lam0 ^ 2 / 1024 with hK
  have K0 : 0 ≤ K := by positivity
  set u := 32 * (|A| + K) / lam0 with hu
  have u0 : 0 ≤ u := div_nonneg (by have := abs_nonneg A; positivity) l0.le
  refine ⟨u + 32 * Ce + 1, max (max nb ne') 2000, fun n hn F hF hsq => ?_⟩
  have h1 : nb ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have h2 : ne' ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have h3 : 2000 ≤ n := le_trans (le_max_right _ _) hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set T := n / 1000 with hT
  have T1000 : 1000 * T ≤ n := Nat.mul_div_le n 1000
  have TR : (1000 : ℝ) * T ≤ n := by exact_mod_cast T1000
  have T2 : 2 * T ≤ n := by omega
  have Tn : T < n := by omega
  have n2000 : (2000 : ℝ) ≤ n := by exact_mod_cast h3
  -- the functions
  have den : ∀ l < T, (n : ℝ) / 2 ≤ (n : ℝ) - l - 1 := by
    intro l hl
    have : (l : ℝ) + 1 ≤ T := by exact_mod_cast hl
    linarith
  have small : ∀ l < T, ∀ c s, |Phi F T l c s| ≤ 32 / n := by
    intro l hl c s
    have d := den l hl
    have d0 : (0 : ℝ) < (n : ℝ) - l - 1 := by linarith
    have a : |∑ r ∈ Ico (l + 1) T, F r c s| ≤ T * (16 / n) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hF r c s).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _) (by positivity)
    have b : |(∑ r ∈ Ico (l + 1) T, F r c s) / ((n : ℝ) - l - 1)| ≤ 16 / n := by
      rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]
      refine a.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    unfold Phi
    refine (abs_sub _ _).trans ((add_le_add (hF l c s) b).trans (le_of_eq (by ring)))
  have energy : ∑ l ∈ range T, ∑ c, ∑ s, Phi F T l c s ^ 2 ≤ 3 := by
    set E := ∑ r ∈ range T, ∑ c, ∑ s, F r c s ^ 2 with hE
    have point : ∀ l ∈ range T, ∑ c, ∑ s, Phi F T l c s ^ 2 ≤
        2 * (∑ c, ∑ s, F l c s ^ 2) + 8 * T / (n : ℝ) ^ 2 * E := by
      intro l hl
      have lT := mem_range.1 hl
      have d := den l lT
      have d0 : (0 : ℝ) < (n : ℝ) - l - 1 := by linarith
      have cell : ∀ c s, Phi F T l c s ^ 2 ≤
          2 * F l c s ^ 2 + 8 * T / (n : ℝ) ^ 2 * ∑ r ∈ range T, F r c s ^ 2 := by
        intro c s
        set W := ∑ r ∈ Ico (l + 1) T, F r c s with hW
        set Q := ∑ r ∈ range T, F r c s ^ 2 with hQ
        have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
        have cs : W ^ 2 ≤ T * Q := by
          refine (sq_sum_le_card_mul_sum_sq).trans ?_
          refine mul_le_mul (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _) ?_
            (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg
            (fun r hr => mem_range.2 (mem_Ico.1 hr).2) fun _ _ _ => sq_nonneg _
        have q : (W / ((n : ℝ) - l - 1)) ^ 2 ≤ 4 * T * Q / (n : ℝ) ^ 2 := by
          rw [div_pow]
          have d2 : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - l - 1) ^ 2 := by
            have := pow_le_pow_left₀ (show (0 : ℝ) ≤ n / 2 by positivity) d 2
            linarith
          refine (div_le_div₀ (by positivity) cs (by positivity) d2).trans (le_of_eq ?_)
          have := n0.ne'
          field_simp
        unfold Phi
        rw [← hW]
        have two : (F l c s - W / ((n : ℝ) - l - 1)) ^ 2 ≤
            2 * F l c s ^ 2 + 2 * (W / ((n : ℝ) - l - 1)) ^ 2 := by
          nlinarith [sq_nonneg (F l c s + W / ((n : ℝ) - l - 1))]
        refine two.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left q (by norm_num)).trans (le_of_eq (by ring))))
      refine (sum_le_sum fun c _ => sum_le_sum fun s _ => cell c s).trans (le_of_eq ?_)
      simp only [sum_add_distrib, ← mul_sum]
      rw [swap3 (range T) fun r c s => F r c s ^ 2, ← hE]
    refine (sum_le_sum point).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← hE]
    have E0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have E1 : E ≤ 1 := hsq
    have c : (T : ℝ) * (8 * T / (n : ℝ) ^ 2) ≤ 1 := by
      have e : (T : ℝ) * (8 * T / (n : ℝ) ^ 2) = 8 * (T : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
      rw [e, div_le_one (pow_pos n0 2)]
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 * T by positivity) TR 2
      nlinarith [sq_nonneg (T : ℝ)]
    have := mul_le_mul c E1 E0 zero_le_one
    rw [← mul_assoc]
    linarith
  -- the martingale
  set xi : List (Perm (Fin n)) → ℕ → ℝ := fun h l =>
    along (Phi F T l) (row h l) - ex (hostG (h.take l)) (along (Phi F T l)) with hxi
  have mgf : ∀ sg : ℝ, |sg| = 1 → (qKern n).E T (fun h => Real.exp (lam0 * n / 32 * sg * ∑ l ∈ range T, xi h l)) [] ≤
      Real.exp (K * n) := by
    intro sg s1
    set lam := lam0 * n / 32 * sg with hlam
    set V : ℕ → ℝ := fun l => Cb * lam0 ^ 2 * n / 1024 * ∑ c, ∑ s, Phi F T l c s ^ 2 with hV
    have induct : ∀ k ≤ T, (qKern n).E k (fun h => Real.exp (lam * ∑ l ∈ range k, xi h l)) [] ≤
        Real.exp (∑ l ∈ range k, V l) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Schedules.Kern.E_zero]; simp
      | succ k ih =>
        intro hk
        have IH := ih (by omega)
        have st : (qKern n).E (k + 1) (fun h => Real.exp (lam * ∑ l ∈ range (k + 1), xi h l)) [] ≤
            (qKern n).E k (fun h => Real.exp (V k) * Real.exp (lam * ∑ l ∈ range k, xi h l)) [] := by
          rw [Schedules.Kern.E_succ']
          refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
          have host := isHost_of_rect rect
          have nem : (nextSet h).Nonempty := matchings_nonempty host (by omega)
          have m : ∑ a, (qKern n).p h a • Real.exp (lam * ∑ l ∈ range (k + 1), xi (h ++ [a]) l) =
              (qKern n).mean (fun a => Real.exp (lam * ∑ l ∈ range (k + 1), xi (h ++ [a]) l)) h := rfl
          have e : (fun a => Real.exp (lam * ∑ l ∈ range (k + 1), xi (h ++ [a]) l)) = fun a =>
              Real.exp (lam * ∑ l ∈ range k, xi h l) *
                Real.exp (lam * (along (Phi F T k) a - ex (hostG h) (along (Phi F T k)))) := by
            funext a
            have old : ∑ l ∈ range k, xi (h ++ [a]) l = ∑ l ∈ range k, xi h l := by
              refine sum_congr rfl fun l hl => ?_
              have ll : l < h.length := by rw [len]; exact mem_range.1 hl
              simp only [hxi]
              rw [row_append [a] ll, List.take_append_of_le_length ll.le]
            have new : xi (h ++ [a]) k = along (Phi F T k) a - ex (hostG h) (along (Phi F T k)) := by
              simp only [hxi]
              rw [← len, row_last, List.take_left]
            rw [sum_range_succ, old, new, mul_add, Real.exp_add]
          rw [m, mean_ex nem, e, ex_const_mul, mul_comm (Real.exp (V k))]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have kT : k < T := by omega
          set G : Fin n → Fin n → ℝ := fun c s => (n : ℝ) / 32 * Phi F T k c s with hG
          have G1 : ∀ c s, |G c s| ≤ 1 := by
            intro c s
            simp only [hG]
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < n / 32 by positivity)]
            refine (mul_le_mul_of_nonneg_left (small k kT c s) (by positivity)).trans (le_of_eq ?_)
            have := n0.ne'
            field_simp
          have al : |lam0 * sg| ≤ lam0 := by rw [abs_mul, s1, mul_one, abs_of_pos l0]
          have b := B n h1 (hostG h) h.length host (by omega) G G1 (lam0 * sg) al
          have along_G : ∀ σ : Perm (Fin n), along G σ = (n : ℝ) / 32 * along (Phi F T k) σ := by
            intro σ; unfold along; rw [mul_sum]
          have exG : ex (hostG h) (along G) = (n : ℝ) / 32 * ex (hostG h) (along (Phi F T k)) := by
            rw [← ex_const_mul]; exact ex_congr fun σ _ => along_G σ
          have lhs : (fun σ => Real.exp (lam0 * sg * (along G σ - ex (hostG h) (along G)))) =
              fun σ => Real.exp (lam * (along (Phi F T k) σ - ex (hostG h) (along (Phi F T k)))) := by
            funext σ
            rw [along_G, exG, hlam]
            congr 1; ring
          rw [lhs] at b
          refine b.trans (Real.exp_le_exp.2 (le_of_eq ?_))
          have sq : (lam0 * sg) ^ 2 = lam0 ^ 2 := by
            rw [mul_pow, ← sq_abs sg, s1]; ring
          have en : ∑ c, ∑ s, G c s ^ 2 = ((n : ℝ) / 32) ^ 2 * ∑ c, ∑ s, Phi F T k c s ^ 2 := by
            simp only [hG, mul_pow, ← mul_sum]
          rw [sq, en]
          simp only [hV]
          have := n0.ne'
          field_simp
          ring
        refine st.trans ?_
        rw [Schedules.Kern.E_mul]
        refine (mul_le_mul_of_nonneg_left IH (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add, sum_range_succ (fun l => V l), add_comm]
    refine (induct T le_rfl).trans (Real.exp_le_exp.2 ?_)
    simp only [hV]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left energy (by positivity)).trans (le_of_eq ?_)
    rw [hK]; ring
  -- the event
  have cover : ∀ h : List (Perm (Fin n)), h.length = T → Rect h → u + 32 * Ce + 1 < |dev F h| →
      u ≤ 1 * (∑ l ∈ range T, xi h l) ∨ u ≤ (-1) * ∑ l ∈ range T, xi h l := by
    intro h len rect big
    have id : dev F h = ∑ l ∈ range T, inc (Phi F T l) h l := by
      unfold dev
      rw [← hT]
      exact dev_eq F h rect T Tn len.ge
    have err : |∑ l ∈ range T, inc (Phi F T l) h l - ∑ l ∈ range T, xi h l| ≤ 32 * Ce := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have each : ∀ l ∈ range T, |inc (Phi F T l) h l - xi h l| ≤ 32 * Ce / n := by
        intro l hl
        have lT := mem_range.1 hl
        have tl : (h.take l).length = l := by rw [List.length_take]; omega
        have rt : Rect (h.take l) := List.Pairwise.sublist (List.take_sublist _ _) rect
        have host := isHost_of_rect rt
        rw [tl] at host
        have m := mr n h2 (hostG (h.take l)) l host (by omega) (Phi F T l)
        have e : inc (Phi F T l) h l - xi h l =
            ex (hostG (h.take l)) (along (Phi F T l)) - free (Phi F T l) (h.take l) / ((n : ℝ) - l) := by
          simp only [hxi, inc]; ring
        rw [e]
        unfold free
        refine m.trans ?_
        have s : ∑ c, ∑ s, |Phi F T l c s| ≤ (n : ℝ) ^ 2 * (32 / n) := by
          refine (sum_le_sum fun c _ => sum_le_sum fun s _ => small l lT c s).trans (le_of_eq ?_)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s Ce0) (by positivity)).trans (le_of_eq ?_)
        have := n0.ne'
        field_simp
      refine (sum_le_sum each).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have Tle : (T : ℝ) ≤ n := by exact_mod_cast Tn.le
      refine (mul_le_mul_of_nonneg_right Tle (by positivity)).trans (le_of_eq ?_)
      have := n0.ne'
      field_simp
    rw [id] at big
    have big' : u ≤ |∑ l ∈ range T, xi h l| := by
      have := abs_sub_abs_le_abs_sub (∑ l ∈ range T, inc (Phi F T l) h l) (∑ l ∈ range T, xi h l)
      linarith
    rcases abs_cases (∑ l ∈ range T, xi h l) with ⟨q, _⟩ | ⟨q, _⟩
    · left; linarith
    · right; linarith
  have lam_pos : 0 ≤ lam0 * n / 32 := by positivity
  have le : (qKern n).E T (fun h => if u + 32 * Ce + 1 < |dev F h| then (1 : ℝ) else 0) [] ≤
      (qKern n).E T (fun h => Real.exp (-(lam0 * n / 32 * u)) *
        (Real.exp (lam0 * n / 32 * 1 * ∑ l ∈ range T, xi h l) +
          Real.exp (lam0 * n / 32 * (-1) * ∑ l ∈ range T, xi h l))) [] := by
    refine E_mono_rect (T := T) T2 fun h len rect => ?_
    split_ifs with q
    swap
    · positivity
    have one : ∀ sg : ℝ, u ≤ sg * (∑ l ∈ range T, xi h l) →
        1 ≤ Real.exp (-(lam0 * n / 32 * u)) * Real.exp (lam0 * n / 32 * sg * ∑ l ∈ range T, xi h l) := by
      intro sg q'
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left q' lam_pos
      rw [mul_assoc (lam0 * n / 32) sg]
      linarith
    rw [mul_add]
    rcases cover h len rect q with c | c
    · exact (one 1 c).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    · exact (one (-1) c).trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  refine le.trans ?_
  rw [Schedules.Kern.E_mul, Schedules.Kern.E_add]
  have p := mgf 1 abs_one
  have m := mgf (-1) (by rw [abs_neg, abs_one])
  refine (mul_le_mul_of_nonneg_left (add_le_add p m) (Real.exp_pos _).le).trans ?_
  rw [← two_mul, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have e : lam0 * n / 32 * u = |A| * n + K * n := by
    rw [hu]
    have := l0.ne'
    field_simp
  have := mul_le_mul_of_nonneg_right (le_abs_self A) n0.le
  linarith

end Spectre.Light
