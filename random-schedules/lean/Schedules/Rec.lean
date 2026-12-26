module

public import Schedules.Stats
public import Schedules.Lemma6
public import Schedules.Lemma5B

/-!
# Tools for the recursions of section 3: expectations over the next round, and the wrapper of lemma 7
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N : ℕ}

noncomputable def Rn (N : ℕ) : ℝ := (N : ℝ) ^ ((3 : ℝ) / 5)

/-- A valid regular history. -/
def Good (N : ℕ) (h : List (Perm (Fin N))) : Prop := Sched h ∧ Reg (hostGraph h) N h.length (Rn N)

structure Big (N : ℕ) : Prop where
  even : Even N
  large : 10000000000 ≤ N
  reg : (qKern N).pr (N / 1000) (fun h => ∃ t ≤ N / 1000, ¬Reg (hostGraph (h.take t)) N t (Rn N)) ≤
    Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20))
  tiny : (N : ℝ) ^ 10 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1

theorem eventually_big : ∀ᶠ N : ℕ in atTop, Even N → Big N := by
  have cast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 10 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 20) (by norm_num)).def (show (0 : ℝ) < 1 / 10 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  filter_upwards [eventually_ge_atTop 10000000000, lemma5, small] with N h1 h2 h3 hev
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨hev, h1, h2 hev, ?_⟩
  have e : (N : ℝ) ^ 10 = Real.exp (10 * Real.log N) := by
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
  rw [e, ← Real.exp_add]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem Rn_bounds (b : Big N) : 1 ≤ Rn N ∧ Rn N ≤ N ∧ (N : ℝ) ≤ Rn N ^ 2 := by
  have h1 : (1 : ℝ) ≤ N := by
    have := b.large
    exact_mod_cast (show 1 ≤ N by omega)
  have h0 : (0 : ℝ) < N := by linarith
  refine ⟨Real.one_le_rpow h1 (by norm_num), ?_, ?_⟩
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le h1 (show (3 : ℝ) / 5 ≤ 1 by norm_num)) ?_
    rw [Real.rpow_one]
  · unfold Rn
    rw [sq, ← Real.rpow_add h0]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ 3 / 5 + 3 / 5 by norm_num))
    rw [Real.rpow_one]

theorem sizes_of (b : Big N) {k : ℕ} (hk : k ≤ N / 1000) : Sizes N k := ⟨b.large, by omega⟩

/-! ## The next round -/

theorem mean_ex {h : List (Perm (Fin N))} (hne : (nextSet h).Nonempty) (f : Perm (Fin N) → ℝ) :
    (qKern N).mean f h = ex (hostGraph h) f := by
  rw [mean_qKern hne]; rfl

variable {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ}

/-- Indicator of an edge of the host. -/
noncomputable def gi (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x y : Fin N) : ℝ := if G.Adj x y then 1 else 0

theorem gi_nonneg (x y : Fin N) : 0 ≤ gi G x y := by unfold gi; split_ifs <;> norm_num

theorem gi_le_one (x y : Fin N) : gi G x y ≤ 1 := by unfold gi; split_ifs <;> norm_num

/-- The pair `{x, y}` as an element of `edges`. -/
def nrm (x y : Fin N) : Fin N × Fin N := if x < y then (x, y) else (y, x)

theorem nrm_mem {x y : Fin N} (h : G.Adj x y) : nrm x y ∈ edges G := by
  unfold nrm edges
  split_ifs with q
  · exact mem_filter.2 ⟨mem_univ _, q, h⟩
  · exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 q) h.ne', h.symm⟩

theorem nrm_holds {σ : Perm (Fin N)} (inv : ∀ v, σ (σ v) = v) (x y : Fin N) :
    σ (nrm x y).1 = (nrm x y).2 ↔ σ x = y := by
  unfold nrm
  split_ifs
  · exact Iff.rfl
  · show σ y = x ↔ σ x = y
    exact ⟨fun q => by rw [← q, inv], fun q => by rw [← q, inv]⟩

theorem ex_edge_zero {x y : Fin N} (h : ¬G.Adj x y) : ex G (fun σ => if σ x = y then 1 else 0) = 0 := by
  unfold ex
  rw [sum_eq_zero, zero_div]
  intro σ hσ
  rw [if_neg]
  intro q
  exact h (q ▸ (mem_pm.1 hσ).2.2 x (mem_univ _))

/-- `j π(xy) = 1 + O(R / N^2)`. -/
theorem abs_ex_edge_sub {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (hR0 : 0 ≤ R)
    (hRN : R ≤ N) {x y : Fin N} (a : G.Adj x y) :
    |((N : ℝ) - 1 - t) * ex G (fun σ => if σ x = y then 1 else 0) - 1| ≤ 3000000 * ((R + 1) / (N : ℝ) ^ 2) := by
  have c1 : ({nrm x y} : Finset (Fin N × Fin N)).card = 1 := card_singleton _
  have m : Matched ({nrm x y} : Finset (Fin N × Fin N)) := by
    intro e he f hf ne
    rw [mem_singleton] at he hf
    exact absurd (he.trans hf.symm) ne
  have r := (abs_PrS_sub_le h s hev (singleton_subset_iff.2 (nrm_mem a)) m (by rw [c1]; norm_num)).2 R hR hR0 hRN
  have z : coef G ((t : ℝ) / N) {nrm x y} = 0 := by
    unfold coef
    rw [sum_singleton, show ({nrm x y} : Finset (Fin N × Fin N)).erase (nrm x y) = ∅ by simp, sum_empty]
  have pr : PrS G {nrm x y} = ex G (fun σ => if σ x = y then 1 else 0) := by
    unfold PrS
    refine ex_congr fun σ hσ => if_congr ?_ rfl rfl
    simp only [mem_singleton, forall_eq]
    exact nrm_holds (mem_pm.1 hσ).1 x y
  rw [c1, pow_one, z, zero_div, sub_zero, pr] at r
  exact r

/-- Two disjoint edges. -/
theorem abs_ex_two_sub {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (hR0 : 0 ≤ R)
    (hRN : R ≤ N) {x y a b : Fin N} (e1 : G.Adj x y) (e2 : G.Adj a b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a)
    (yb : y ≠ b) :
    |((N : ℝ) - 1 - t) ^ 2 * ex G (fun σ => if σ x = y ∧ σ a = b then 1 else 0) - 1 -
        (2 * (1 + (t : ℝ) / N) - cross G (x, y) (a, b)) / ((N : ℝ) - 1 - t)| ≤
      3000000 * ((R + 1) / (N : ℝ) ^ 2) := by
  have ap : Apart2 (nrm x y) (nrm a b) := by
    unfold nrm Apart2
    split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  have ne : nrm x y ≠ nrm a b := fun q => ap.1 (by rw [q])
  have c2 : ({nrm x y, nrm a b} : Finset (Fin N × Fin N)).card = 2 := card_pair ne
  have m : Matched ({nrm x y, nrm a b} : Finset (Fin N × Fin N)) := by
    intro e he f hf nef
    rw [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    exacts [absurd rfl nef, ap, apart2_symm ap, absurd rfl nef]
  have sub : ({nrm x y, nrm a b} : Finset (Fin N × Fin N)) ⊆ edges G :=
    insert_subset (nrm_mem e1) (singleton_subset_iff.2 (nrm_mem e2))
  have r := (abs_PrS_sub_le h s hev sub m (by rw [c2]; norm_num)).2 R hR hR0 hRN
  have cr : cross G (nrm x y) (nrm a b) = cross G (x, y) (a, b) := by
    unfold nrm cross
    split_ifs <;> simp only [] <;> omega
  have z : coef G ((t : ℝ) / N) {nrm x y, nrm a b} = 2 * (1 + (t : ℝ) / N) - cross G (x, y) (a, b) := by
    unfold coef
    have a1 : ({nrm x y, nrm a b} : Finset (Fin N × Fin N)).erase (nrm x y) = {nrm a b} := by
      rw [erase_insert (by simpa using ne)]
    have a2 : ({nrm x y, nrm a b} : Finset (Fin N × Fin N)).erase (nrm a b) = {nrm x y} := by
      rw [pair_comm, erase_insert (by simpa using ne.symm)]
    rw [sum_pair ne, a1, a2, sum_singleton, sum_singleton, cross_comm (nrm a b), cr]
    ring
  have pr : PrS G {nrm x y, nrm a b} = ex G (fun σ => if σ x = y ∧ σ a = b then 1 else 0) := by
    unfold PrS
    refine ex_congr fun σ hσ => if_congr ?_ rfl rfl
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    rw [nrm_holds (mem_pm.1 hσ).1, nrm_holds (mem_pm.1 hσ).1]
  rw [c2, z, pr] at r
  exact r

/-! ## Linear statistics -/

theorem ex_linear (w : Fin N → Fin N → ℝ) :
    ex G (fun σ => ∑ x, w x (σ x)) = ∑ x, ∑ y, w x y * ex G (fun σ => if σ x = y then 1 else 0) := by
  have e : ∀ σ : Perm (Fin N), ∑ x, w x (σ x) = ∑ x, ∑ y, w x y * (if σ x = y then 1 else 0) := by
    intro σ
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq univ (σ x) (fun y => w x y), if_pos (mem_univ _)]
  rw [ex_congr (fun σ _ => e σ), ex_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [ex_sum]
  exact sum_congr rfl fun y _ => ex_const_mul _ _

theorem abs_ex_linear_sub {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (hR0 : 0 ≤ R)
    (hRN : R ≤ N) (w : Fin N → Fin N → ℝ) (w0 : ∀ x y, 0 ≤ w x y) :
    |ex G (fun σ => ∑ x, w x (σ x)) - (∑ x, ∑ y, gi G x y * w x y) / ((N : ℝ) - 1 - t)| ≤
      3000000 * ((R + 1) / (N : ℝ) ^ 2) * (∑ x, ∑ y, w x y) / ((N : ℝ) - 1 - t) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    rw [hj]; linarith
  set E := 3000000 * ((R + 1) / (N : ℝ) ^ 2) with hE
  have E0 : 0 ≤ E := by positivity
  have each : ∀ x y, |w x y * ex G (fun σ => if σ x = y then 1 else 0) - gi G x y * w x y / j| ≤ E * w x y / j := by
    intro x y
    by_cases a : G.Adj x y
    · have r := abs_ex_edge_sub h s hev hR hR0 hRN a
      rw [← hj, ← hE] at r
      have e : w x y * ex G (fun σ => if σ x = y then 1 else 0) - gi G x y * w x y / j =
          w x y * (j * ex G (fun σ => if σ x = y then 1 else 0) - 1) / j := by
        unfold gi; rw [if_pos a]; field_simp
      rw [e, abs_div, abs_mul, abs_of_nonneg (w0 x y), abs_of_pos j0, mul_comm E]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left r (w0 x y)) j0.le
    · rw [ex_edge_zero a]
      unfold gi
      rw [if_neg a, mul_zero, zero_mul, zero_div, sub_zero, abs_zero]
      exact div_nonneg (mul_nonneg E0 (w0 x y)) j0.le
  have e : ex G (fun σ => ∑ x, w x (σ x)) - (∑ x, ∑ y, gi G x y * w x y) / j =
      ∑ x, ∑ y, (w x y * ex G (fun σ => if σ x = y then 1 else 0) - gi G x y * w x y / j) := by
    rw [ex_linear, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [sum_div, ← sum_sub_distrib]
  have e' : E * (∑ x, ∑ y, w x y) / j = ∑ x, ∑ y, E * w x y / j := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun x _ => by rw [mul_sum, sum_div]
  rw [e, e']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => each x y)

theorem sum_eq_edges {σ : Perm (Fin N)} (hσ : σ ∈ pm G univ) (w : Fin N → Fin N → ℝ) :
    ∑ x, w x (σ x) = ∑ e ∈ edges G, (w e.1 e.2 + w e.2 e.1) * if σ e.1 = e.2 then 1 else 0 := by
  obtain ⟨inv, -, adj⟩ := mem_pm.1 hσ
  set I : Fin N → Fin N → ℝ := fun x y => if G.Adj x y then w x y * (if σ x = y then 1 else 0) else 0 with hI
  have a : ∑ x, w x (σ x) = ∑ x, ∑ y, I x y := by
    refine sum_congr rfl fun x _ => ?_
    have : ∀ y, I x y = if σ x = y then w x y else 0 := by
      intro y
      simp only [hI]
      by_cases q : σ x = y
      · rw [if_pos q, if_pos (q ▸ adj x (mem_univ _)), if_pos q, mul_one]
      · rw [if_neg q, if_neg q, mul_zero, ite_self]
    simp only [this]
    rw [sum_ite_eq univ (σ x) (fun y => w x y), if_pos (mem_univ _)]
  have b : ∑ x, ∑ y, I x y = (∑ x, ∑ y, if x < y then I x y else 0) + ∑ x, ∑ y, if y < x then I x y else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with q | q | q
    · rw [if_pos q, if_neg (lt_asymm q), add_zero]
    · subst q
      simp [hI]
    · rw [if_neg (lt_asymm q), if_pos q, zero_add]
  have c : (∑ x, ∑ y, if y < x then I x y else 0) = ∑ x, ∑ y, if x < y then I y x else 0 := sum_comm
  rw [a, b, c, ← sum_add_distrib]
  unfold edges
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have s : σ y = x ↔ σ x = y := ⟨fun q => by rw [← q, inv], fun q => by rw [← q, inv]⟩
  by_cases q : x < y
  · simp only [q, if_true, true_and, hI, G.adj_comm y x]
    by_cases a : G.Adj x y
    · simp only [a, if_true, if_congr s rfl rfl]; ring
    · simp [a]
  · simp [q]

/-- Variance of a linear statistic. -/
theorem ex_var_linear_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (w : Fin N → Fin N → ℝ) (c D : ℝ)
    (hD : ∀ x y, G.Adj x y → |w x y + w y x - c| ≤ D) :
    ex G (fun σ => (∑ x, w x (σ x) - ex G (fun σ => ∑ x, w x (σ x))) ^ 2) ≤ 20000000 * N * D ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have l := lemma4 h s hev (fun e => w e.1 e.2 + w e.2 e.1) c
  have m : ex G (fun σ => ∑ x, w x (σ x)) =
      ex G (fun σ => ∑ e ∈ edges G, (w e.1 e.2 + w e.2 e.1) * if σ e.1 = e.2 then 1 else 0) :=
    ex_congr fun σ hσ => sum_eq_edges hσ w
  rw [ex_congr (g := fun σ => ((∑ e ∈ edges G, (w e.1 e.2 + w e.2 e.1) * if σ e.1 = e.2 then 1 else 0) -
    ex G (fun σ => ∑ e ∈ edges G, (w e.1 e.2 + w e.2 e.1) * if σ e.1 = e.2 then 1 else 0)) ^ 2)
    (fun σ hσ => by rw [m, sum_eq_edges hσ w])]
  refine l.trans ?_
  have b : ∑ e ∈ edges G, (w e.1 e.2 + w e.2 e.1 - c) ^ 2 ≤ (N : ℝ) ^ 2 * D ^ 2 := by
    refine (sum_le_card_nsmul _ _ (D ^ 2) fun e he => ?_).trans ?_
    · have a := (mem_filter.1 he).2.2
      have := hD e.1 e.2 a
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : (edges G).card ≤ N * N := (card_le_univ _).trans (by simp)
      rw [sq]; exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
  field_simp

/-! ## The wrapper of lemma 7 -/

noncomputable def zrec (z0 : ℝ) (lam d : ℕ → ℝ) : ℕ → ℝ
  | 0 => z0
  | n + 1 => (1 - lam n) * zrec z0 lam d n + d n

theorem recursion (b : Big N) (Z : List (Perm (Fin N)) → ℝ) (lam d : ℕ → ℝ) (ε : List (Perm (Fin N)) → ℝ)
    (v : List (Perm (Fin N)) → ℝ) (eps var : ℝ) (lb : ∀ k < N / 1000, 0 ≤ lam k ∧ lam k ≤ 5 / N) (db : ∀ k < N / 1000, |d k| ≤ (N : ℝ) ^ 4)
    (Zb : ∀ h, h.length ≤ N / 1000 → Sched h → |Z h| ≤ (N : ℝ) ^ 4) (ε0 : ∀ h, 0 ≤ ε h) (v0 : ∀ h, 0 ≤ v h)
    (vsmall : ∀ k < N / 1000, (qKern N).E k v [] ≤ var)
    (drift : ∀ h, h.length < N / 1000 → Good N h →
      |(qKern N).mean (fun a => Z (h ++ [a])) h - ((1 - lam h.length) * Z h + d h.length)| ≤ ε h)
    (small : ∀ k < N / 1000, (qKern N).E k ε [] ≤ eps)
    (vb : ∀ h, h.length < N / 1000 → Good N h →
      (qKern N).mean (fun a => (Z (h ++ [a]) - (qKern N).mean (fun b => Z (h ++ [b])) h) ^ 2) h ≤ v h) :
    ∀ k ≤ N / 1000, (qKern N).E k (fun h => |Z h - zrec (Z []) lam d k|) [] ≤
      2 * (k * eps + Real.sqrt (k * var)) + 1 := by
  classical
  intro k0 hk0
  set T := N / 1000 with hT
  have s : Sizes N T := sizes_of b le_rfl
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  set Z' : List (Perm (Fin N)) → ℝ := fun h => if Sched h then Z h else 0 with hZ'
  have Zn : Z' [] = Z [] := if_pos sched_nil
  have N4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have N6 : (N : ℝ) ^ 4 + T * (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := by
    have a : 1 + (T : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (N : ℝ) * 10000000000 ≤ (N : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hN hN0.le
      linarith
    have := mul_le_mul_of_nonneg_right a (pow_nonneg hN0.le 4)
    rw [show (N : ℝ) ^ 6 = (N : ℝ) ^ 2 * (N : ℝ) ^ 4 by ring]
    linarith
  have zb : ∀ k ≤ T, |zrec (Z []) lam d k| ≤ (N : ℝ) ^ 4 + k * (N : ℝ) ^ 4 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact Zb [] (Nat.zero_le _) sched_nil
    | succ k ih =>
      intro hk
      have l := lb k (by omega)
      have l1 : lam k ≤ 1 := l.2.trans (by rw [div_le_one hN0]; linarith)
      have a : |(1 - lam k) * zrec (Z []) lam d k| ≤ |zrec (Z []) lam d k| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam k)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l.1])
      refine (abs_add_le _ _).trans ((add_le_add (a.trans (ih (by omega))) (db k (by omega))).trans (le_of_eq ?_))
      push_cast; ring
  have good_next : ∀ h, h.length < T → Good N h → ∀ a ∈ nextSet h, Z' (h ++ [a]) = Z (h ++ [a]) :=
    fun h _ g a ha => if_pos (sched_snoc g.1 ha)
  have ne_of : ∀ h, h.length < T → Good N h → (nextSet h).Nonempty := fun h hl g =>
    nextSet_nonempty g.1 (sizes_of b hl.le) b.even
  have meq : ∀ h, h.length < T → Good N h →
      (qKern N).mean (fun a => Z' (h ++ [a])) h = (qKern N).mean (fun a => Z (h ++ [a])) h :=
    fun h hl g => mean_congr_next (ne_of h hl g) (good_next h hl g)
  have h1 : ∀ k < T, 0 ≤ lam k ∧ lam k ≤ 1 / 2 := fun k hk =>
    ⟨(lb k hk).1, (lb k hk).2.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)⟩
  have h2 : ∑ k ∈ range T, lam k ≤ 1 / 200 := by
    refine (sum_le_card_nsmul _ _ (5 / (N : ℝ)) fun k hk => (lb k (mem_range.1 hk)).2).trans ?_
    rw [card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  have h3 : ∀ h : List (Perm (Fin N)), h.length ≤ T → |Z' h| ≤ (N : ℝ) ^ 6 := by
    intro h hl
    have e : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [hZ']
    split_ifs with q
    · exact (Zb h hl q).trans e
    · rw [abs_zero]; positivity
  have h4 : ∀ k ≤ T, |zrec (Z []) lam d k| ≤ (N : ℝ) ^ 6 := fun k hk =>
    (zb k hk).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))).trans N6)
  set ε' : List (Perm (Fin N)) → ℝ :=
    fun h => (qKern N).mean (fun a => Z' (h ++ [a])) h - ((1 - lam h.length) * Z' h + d h.length) with hε'
  have h8 : ∀ k < T, (qKern N).E k (fun h => if Good N h then |ε' h| else 0) [] ≤ eps := by
    intro k hk
    refine le_trans ?_ (small k hk)
    refine (qKern N).E_mono fun h hl => ?_
    have hl' : h.length = k := by simpa using hl
    split_ifs with g
    · have lt : h.length < T := hl' ▸ hk
      have ez : Z' h = Z h := if_pos g.1
      simp only [hε']
      rw [meq h lt g, ez]
      exact drift h lt g
    · exact ε0 h
  have h9 : ∀ k < T, (qKern N).E k (fun h => if Good N h then
      (qKern N).mean (fun a => (Z' (h ++ [a]) - (qKern N).mean (fun b => Z' (h ++ [b])) h) ^ 2) h else 0) [] ≤
      var := by
    intro k hk
    refine le_trans ?_ (vsmall k hk)
    refine (qKern N).E_mono fun h hl => ?_
    have hl' : h.length = k := by simpa using hl
    split_ifs with g
    · have lt : h.length < T := hl' ▸ hk
      rw [meq h lt g, mean_congr_next (ne_of h lt g)
        (g := fun a => (Z (h ++ [a]) - (qKern N).mean (fun b => Z (h ++ [b])) h) ^ 2)
        (fun a ha => by rw [good_next h lt g a ha])]
      exact vb h lt g
    · exact v0 h
  have main := linearRecursion (Perm (Fin N)) (qKern N) T Z' lam d (zrec (Z []) lam d) ε' (Good N)
    ((N : ℝ) ^ 6) (1 / 200) eps var h1 h2 h3 h4 Zn.symm (fun k _ => rfl)
    (fun h _ _ => by simp only [hε']; ring) h8 h9 k0 hk0
  -- the bad event
  have bad : (qKern N).pr k0 (fun h => ∃ r < k0, ¬Good N (h.take r)) ≤
      Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) := by
    refine le_trans ?_ b.reg
    have e : (qKern N).pr k0 (fun h => ∃ r < k0, ¬Good N (h.take r)) =
        (qKern N).pr T (fun h => ∃ r < k0, ¬Good N ((h.take k0).take r)) :=
      (pr_take (qKern N) hk0 _).symm
    rw [e]
    unfold Kern.pr
    refine E_mono_sched' s b.even fun h hl sh => ?_
    by_cases q : ∃ r < k0, ¬Good N ((h.take k0).take r)
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    obtain ⟨r, hr, ng⟩ := q
    rw [List.take_take, min_eq_left hr.le] at ng
    have len : (h.take r).length = r := by rw [List.length_take]; omega
    refine ⟨r, by omega, fun reg => ng ⟨sched_take sh r, ?_⟩⟩
    rw [len]; exact reg
  have ez : (qKern N).E k0 (fun h => |Z h - zrec (Z []) lam d k0|) [] =
      (qKern N).E k0 (fun h => |Z' h - zrec (Z []) lam d k0|) [] := by
    refine E_congr_sched s b.even k0 [] sched_nil (by simpa using hk0) fun l _ sl => ?_
    simp only [hZ', if_pos sl]
  rw [ez]
  refine main.trans ?_
  have eps0 : 0 ≤ eps ∨ k0 = 0 := by
    rcases Nat.eq_zero_or_pos k0 with q | q
    · exact Or.inr q
    · refine Or.inl (le_trans ?_ (small 0 (by omega)))
      exact (qKern N).E_nonneg fun h => ε0 h
  have X0 : 0 ≤ (k0 : ℝ) * eps + Real.sqrt (k0 * var) := by
    refine add_nonneg ?_ (Real.sqrt_nonneg _)
    rcases eps0 with q | q
    · exact mul_nonneg (Nat.cast_nonneg _) q
    · simp [q]
  have ex2 : Real.exp (2 * (1 / 200)) ≤ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * (1 / 200)) (by norm_num))).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 / 200))] at this
    linarith
  have t2 : 2 * (N : ℝ) ^ 6 * (qKern N).pr k0 (fun h => ∃ r < k0, ¬Good N (h.take r)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left bad (by positivity)).trans (le_trans ?_ b.tiny)
    have : 2 * (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 10 := by
      have a : (2 : ℝ) ≤ (N : ℝ) ^ 4 := by
        refine le_trans ?_ (le_self_pow₀ (by linarith : (1 : ℝ) ≤ N) (by norm_num : (4 : ℕ) ≠ 0))
        linarith
      rw [show (N : ℝ) ^ 10 = (N : ℝ) ^ 4 * (N : ℝ) ^ 6 by ring]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  exact add_le_add (mul_le_mul_of_nonneg_right ex2 X0) t2

end Schedules
