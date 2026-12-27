module

public import Intercalates.Steps
public import Intercalates.Host
public import Schedules.Tools

@[expose] public section

/-!
# Common tools: averages over the next row, valid histories, the recursion of lemma 7

* `ex_*`: calculus of `ex G`; `ex_linear`, `prob_edge` for the linear statistics;
* `rect_*`, `isHost_of_rect`, `nextSet_nonempty`, `mean_ex`: valid histories and the process `qKern`;
* `E_congr_rect`, `E_mono_rect`: only the valid histories count;
* `Big n`, `bigOf`: "`n` is large and lemma 5 holds"; `E_good_le`: only the regular histories count;
* `recursion`: lemma 7 for the process.
-/

namespace Intercalates

open Finset Equiv Filter
open Schedules (Kern pathSum pr_take linearRecursion)

/-! ## Averages over the perfect matchings of a host -/

section Ex

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]

theorem mem_matchings {σ : Perm V} : σ ∈ matchings G ↔ ∀ c, G c (σ c) := by simp [matchings]

theorem mem_edges {e : V × V} : e ∈ edges G ↔ G e.1 e.2 := by simp [edges]

theorem mem_fC {c s : V} : s ∈ fC G c ↔ ¬G c s := by simp [fC]

theorem mem_fS {c s : V} : c ∈ fS G s ↔ ¬G c s := by simp [fS]

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → Perm V → ℝ) :
    ex G (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, ex G (f i) := by
  unfold ex; rw [sum_comm, sum_div]

theorem ex_const_mul (c : ℝ) (f : Perm V → ℝ) : ex G (fun σ => c * f σ) = c * ex G f := by
  unfold ex; rw [← mul_sum, mul_div_assoc]

theorem ex_add (f g : Perm V → ℝ) : ex G (fun σ => f σ + g σ) = ex G f + ex G g := by
  unfold ex; rw [sum_add_distrib, add_div]

theorem ex_sub (f g : Perm V → ℝ) : ex G (fun σ => f σ - g σ) = ex G f - ex G g := by
  unfold ex; rw [sum_sub_distrib, sub_div]

theorem ex_const (ne : (matchings G).Nonempty) (c : ℝ) : ex G (fun _ => c) = c := by
  unfold ex
  rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact_mod_cast (card_pos.2 ne).ne'

theorem ex_congr {f g : Perm V → ℝ} (h : ∀ σ ∈ matchings G, f σ = g σ) : ex G f = ex G g := by
  unfold ex; rw [sum_congr rfl h]

theorem ex_nonneg {f : Perm V → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ ex G f :=
  div_nonneg (sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

theorem ex_mono {f g : Perm V → ℝ} (h : ∀ σ ∈ matchings G, f σ ≤ g σ) : ex G f ≤ ex G g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem ex_le_of_le (ne : (matchings G).Nonempty) {f : Perm V → ℝ} {c : ℝ} (h : ∀ σ ∈ matchings G, f σ ≤ c) :
    ex G f ≤ c := (ex_mono h).trans (ex_const ne c).le

theorem abs_ex_le (f : Perm V → ℝ) : |ex G f| ≤ ex G fun σ => |f σ| := by
  unfold ex
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Cauchy-Schwarz. -/
theorem ex_mul_sq_le (f g : Perm V → ℝ) :
    ex G (fun σ => f σ * g σ) ^ 2 ≤ ex G (fun σ => f σ ^ 2) * ex G (fun σ => g σ ^ 2) := by
  unfold ex
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- The variance is at most the second moment about any point. -/
theorem ex_var_le (ne : (matchings G).Nonempty) (f : Perm V → ℝ) (a : ℝ) :
    ex G (fun σ => (f σ - ex G f) ^ 2) ≤ ex G (fun σ => (f σ - a) ^ 2) := by
  set μ := ex G f with hμ
  have e : ∀ σ : Perm V, (f σ - a) ^ 2 = (f σ - μ) ^ 2 + ((2 * (μ - a)) * f σ + (a ^ 2 - μ ^ 2)) :=
    fun σ => by ring
  rw [ex_congr (g := fun σ => (f σ - μ) ^ 2 + ((2 * (μ - a)) * f σ + (a ^ 2 - μ ^ 2))) (fun σ _ => e σ),
    ex_add, ex_add, ex_const_mul, ex_const ne, ← hμ]
  have : (0 : ℝ) ≤ (μ - a) ^ 2 := sq_nonneg _
  nlinarith

/-- The probability of one edge. -/
theorem prob_edge (e : V × V) : PrS G {e} = ex G fun σ => if σ e.1 = e.2 then 1 else 0 := by
  unfold PrS; exact ex_congr fun σ _ => by simp

theorem PrS_nonneg (S : Finset (V × V)) : 0 ≤ PrS G S := ex_nonneg fun σ => by split_ifs <;> norm_num

theorem PrS_of_notMem {S : Finset (V × V)} {e : V × V} (he : e ∈ S) (h : ¬G e.1 e.2) : PrS G S = 0 := by
  unfold PrS ex
  rw [sum_eq_zero, zero_div]
  intro σ hσ
  refine if_neg fun q => h ?_
  have := mem_matchings.1 hσ e.1
  rwa [q e he] at this

/-- The mean of a linear statistic. -/
theorem ex_linear (w : V × V → ℝ) : ex G (fun σ => ∑ x, w (x, σ x)) = ∑ e ∈ edges G, w e * PrS G {e} := by
  have h : ∀ σ ∈ matchings G, ∑ x, w (x, σ x) = ∑ e ∈ edges G, w e * if σ e.1 = e.2 then 1 else 0 := by
    intro σ hσ
    unfold edges
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (σ x)]
    · simp [mem_matchings.1 hσ x]
    · intro y _ hy
      simp [Ne.symm hy]
    · exact fun q => absurd (mem_univ _) q
  rw [ex_congr h, ex_sum]
  exact sum_congr rfl fun e _ => by rw [ex_const_mul, prob_edge]

theorem matchings_nonempty {n t : ℕ} (h : IsHost G n t) (ht : 2 * t < n) : (matchings G).Nonempty := by
  rw [← pm_univ (G := G) 1]
  refine pm_nonempty (d := t) (fun c _ => ?_) (fun s _ => ?_) (by rw [card_univ, h.card]; exact ht)
  · unfold mC; rw [syms_univ]; exact (h.col c).le
  · exact (h.sym s).le

end Ex

/-! ## Valid histories -/

variable {n : ℕ}

theorem rect_nil : Rect ([] : List (Perm (Fin n))) := List.Pairwise.nil

theorem rect_take {h : List (Perm (Fin n))} (hh : Rect h) (s : ℕ) : Rect (h.take s) :=
  List.Pairwise.sublist (List.take_sublist s h) hh

theorem mem_nextSet {h : List (Perm (Fin n))} {a : Perm (Fin n)} : a ∈ nextSet h ↔ ∀ c, ∀ σ ∈ h, σ c ≠ a c :=
  mem_matchings

theorem rect_snoc {h : List (Perm (Fin n))} {a : Perm (Fin n)} (hh : Rect h) (ha : a ∈ nextSet h) :
    Rect (h ++ [a]) := by
  refine List.pairwise_append.2 ⟨hh, List.pairwise_singleton _ _, fun σ hσ τ hτ c => ?_⟩
  rw [List.mem_singleton] at hτ
  subst hτ
  exact mem_nextSet.1 ha c σ hσ

theorem not_hostG {h : List (Perm (Fin n))} {c s : Fin n} : ¬hostG h c s ↔ ∃ σ ∈ h, σ c = s := by
  simp [hostG]

theorem hostG_snoc (h : List (Perm (Fin n))) (a : Perm (Fin n)) (c s : Fin n) :
    hostG (h ++ [a]) c s ↔ hostG h c s ∧ a c ≠ s := by
  simp only [hostG, List.mem_append, List.mem_singleton]
  exact ⟨fun q => ⟨fun σ hσ => q σ (Or.inl hσ), q a (Or.inr rfl)⟩,
    fun q σ hσ => hσ.elim (q.1 σ) fun e => e ▸ q.2⟩

theorem fC_snoc (h : List (Perm (Fin n))) (a : Perm (Fin n)) (c : Fin n) :
    fC (hostG (h ++ [a])) c = insert (a c) (fC (hostG h) c) := by
  ext s
  rw [mem_insert, mem_fC, mem_fC, hostG_snoc]
  tauto

theorem fS_snoc (h : List (Perm (Fin n))) (a : Perm (Fin n)) (s : Fin n) :
    fS (hostG (h ++ [a])) s = insert (a.symm s) (fS (hostG h) s) := by
  ext c
  rw [mem_insert, mem_fS, mem_fS, hostG_snoc, eq_symm_apply]
  tauto

/-- `F` is `t`-regular after `t` rows. -/
theorem isHost_of_rect {h : List (Perm (Fin n))} (hh : Rect h) : IsHost (hostG h) n h.length := by
  refine ⟨Fintype.card_fin n, fun c => ?_, fun s => ?_⟩
  · have e : fC (hostG h) c = (h.map fun σ => σ c).toFinset := by
      ext s
      rw [mem_fC, not_hostG, List.mem_toFinset, List.mem_map]
    rw [e, List.toFinset_card_of_nodup (List.pairwise_map.2 (hh.imp fun {σ τ} q => q c)), List.length_map]
  · have e : fS (hostG h) s = (h.map fun σ => σ.symm s).toFinset := by
      ext c
      rw [mem_fS, not_hostG, List.mem_toFinset, List.mem_map]
      exact exists_congr fun σ => and_congr_right fun _ => ⟨fun q => by rw [← q, symm_apply_apply],
        fun q => by rw [← q, apply_symm_apply]⟩
    rw [e, List.toFinset_card_of_nodup, List.length_map]
    refine List.pairwise_map.2 (hh.imp fun {σ τ} q e => q (σ.symm s) ?_)
    rw [apply_symm_apply, e, apply_symm_apply]

theorem nextSet_nonempty {h : List (Perm (Fin n))} (hh : Rect h) (hl : 2 * h.length < n) : (nextSet h).Nonempty :=
  matchings_nonempty (isHost_of_rect hh) hl

theorem qKern_p_ne_zero {h : List (Perm (Fin n))} {a : Perm (Fin n)} (hne : (nextSet h).Nonempty)
    (hp : (qKern n).p h a ≠ 0) : a ∈ nextSet h := by
  by_contra ha
  apply hp
  change (if (nextSet h).Nonempty then (if a ∈ nextSet h then ((nextSet h).card : ℝ)⁻¹ else 0)
    else (if a = 1 then 1 else 0)) = 0
  rw [if_pos hne, if_neg ha]

/-- The conditional mean of a function of the next row. -/
theorem mean_ex {h : List (Perm (Fin n))} (hne : (nextSet h).Nonempty) (f : Perm (Fin n) → ℝ) :
    (qKern n).mean f h = ex (hostG h) f := by
  unfold Kern.mean qKern ex
  simp only [if_pos hne, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, inv_mul_eq_div]
  rfl

theorem mean_congr_next {h : List (Perm (Fin n))} (hne : (nextSet h).Nonempty) {f g : Perm (Fin n) → ℝ}
    (H : ∀ a ∈ nextSet h, f a = g a) : (qKern n).mean f h = (qKern n).mean g h := by
  rw [mean_ex hne, mean_ex hne]; exact ex_congr H

/-! ## Rows of a history -/

theorem row_mem {h : List (Perm (Fin n))} {i : ℕ} (hi : i < h.length) : row h i ∈ h := by
  unfold row
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem row_used {h : List (Perm (Fin n))} {i : ℕ} (hi : i < h.length) (c : Fin n) : ¬hostG h c (row h i c) :=
  not_hostG.2 ⟨_, row_mem hi, rfl⟩

theorem exists_row {h : List (Perm (Fin n))} {c s : Fin n} (q : ¬hostG h c s) : ∃ i < h.length, row h i c = s := by
  obtain ⟨σ, hσ, e⟩ := not_hostG.1 q
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
  exact ⟨i, hi, by unfold row; rw [List.getD_eq_getElem _ _ hi]; exact e⟩

theorem row_ne {h : List (Perm (Fin n))} (hh : Rect h) {i k : ℕ} (hi : i < h.length) (hk : k < h.length) (ik : i ≠ k)
    (c : Fin n) : row h i c ≠ row h k c := by
  have key : ∀ i k, i < k → k < h.length → row h i c ≠ row h k c := by
    intro i k ik hk
    unfold row
    rw [List.getD_eq_getElem _ _ (ik.trans hk), List.getD_eq_getElem _ _ hk]
    exact List.pairwise_iff_getElem.1 hh i k (ik.trans hk) hk ik c
  rcases lt_or_gt_of_ne ik with q | q
  · exact key i k q hk
  · exact (key k i q hi).symm

theorem row_append {h : List (Perm (Fin n))} (l : List (Perm (Fin n))) {i : ℕ} (hi : i < h.length) :
    row (h ++ l) i = row h i := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

theorem row_last (h : List (Perm (Fin n))) (a : Perm (Fin n)) : row (h ++ [a]) h.length = a := by
  unfold row; simp

theorem row_take {h : List (Perm (Fin n))} {i t : ℕ} (it : i < t) : row (h.take t) i = row h i := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt it]

theorem aA_nonneg (A : Finset ℕ) (t : ℕ) : 0 ≤ aA A t := Nat.cast_nonneg _

theorem aA_le (A : Finset ℕ) (t : ℕ) : aA A t ≤ t := by
  unfold aA At
  exact_mod_cast (card_filter_le _ _).trans (card_range t).le

theorem mem_At {A : Finset ℕ} {t i : ℕ} : i ∈ At A t ↔ i < t ∧ i ∈ A := by simp [At]

/-! ## Only the valid histories count -/

theorem E_congr_rect {T : ℕ} (hT : 2 * T ≤ n) {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {f g : List (Perm (Fin n)) → F} :
    ∀ (k : ℕ) (h : List (Perm (Fin n))), Rect h → h.length + k ≤ T →
      (∀ l : List (Perm (Fin n)), l.length = k → Rect (h ++ l) → f (h ++ l) = g (h ++ l)) →
      (qKern n).E k f h = (qKern n).E k g h := by
  intro k
  induction k with
  | zero =>
    intro h hh _ H
    have := H [] rfl (by simpa using hh)
    simp only [List.append_nil] at this
    exact this
  | succ k ih =>
    intro h hh hl H
    change ∑ a, (qKern n).p h a • (qKern n).E k f (h ++ [a]) = ∑ a, (qKern n).p h a • (qKern n).E k g (h ++ [a])
    refine sum_congr rfl fun a _ => ?_
    by_cases pa : (qKern n).p h a = 0
    · rw [pa, zero_smul, zero_smul]
    have ha := qKern_p_ne_zero (nextSet_nonempty hh (by omega)) pa
    congr 1
    refine ih (h ++ [a]) (rect_snoc hh ha) (by simp; omega) fun l hl' sl => ?_
    have := H (a :: l) (by simp [hl']) (by simpa using sl)
    simpa using this

theorem E_mono_rect {T : ℕ} (hT : 2 * T ≤ n) {f g : List (Perm (Fin n)) → ℝ}
    (H : ∀ h : List (Perm (Fin n)), h.length = T → Rect h → f h ≤ g h) : (qKern n).E T f [] ≤ (qKern n).E T g [] := by
  classical
  have e1 : (qKern n).E T f [] = (qKern n).E T (fun h => if Rect h then f h else 0) [] :=
    E_congr_rect hT T [] rect_nil (by simp) fun l _ sl => (if_pos sl).symm
  have e2 : (qKern n).E T g [] = (qKern n).E T (fun h => if Rect h then g h else 0) [] :=
    E_congr_rect hT T [] rect_nil (by simp) fun l _ sl => (if_pos sl).symm
  rw [e1, e2]
  refine (qKern n).E_mono fun h hl => ?_
  split_ifs with q
  · exact H h (by simpa using hl) q
  · exact le_rfl

/-! ## Only the regular histories count -/

/-- A valid regular history. -/
def Good (n : ℕ) (h : List (Perm (Fin n))) : Prop := Rect h ∧ Reg (hostG h) n h.length (Rn n)

/-- `n` is large and lemma 5 holds. -/
structure Big (n : ℕ) : Prop where
  large : 10000000000 ≤ n
  reg : (qKern n).pr (n / 1000) (fun h => ∃ t ≤ n / 1000, ¬Reg (hostG (h.take t)) n t (Rn n)) ≤
    Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20))
  tiny : (n : ℝ) ^ 10 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1

theorem bigOf (h5 : RegularWhp) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Big n := by
  obtain ⟨n₁, h5⟩ := h5
  have cast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 10 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 20) (by norm_num)).def (show (0 : ℝ) < 1 / 10 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 10000000000, eventually_ge_atTop n₁, small] with N h1 h2 h3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨h1, h5 N h2, ?_⟩
  have e : (N : ℝ) ^ 10 = Real.exp (10 * Real.log N) := by
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
  rw [e, ← Real.exp_add]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem Rn_bounds (b : Big n) : 1 ≤ Rn n ∧ Rn n ≤ n ∧ (n : ℝ) ≤ Rn n ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by
    have := b.large
    exact_mod_cast (show 1 ≤ n by omega)
  have h0 : (0 : ℝ) < n := by linarith
  refine ⟨Real.one_le_rpow h1 (by norm_num), ?_, ?_⟩
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le h1 (show (3 : ℝ) / 5 ≤ 1 by norm_num)) ?_
    rw [Real.rpow_one]
  · unfold Rn
    rw [sq, ← Real.rpow_add h0]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ 3 / 5 + 3 / 5 by norm_num))
    rw [Real.rpow_one]

theorem Big.two_mul_le (b : Big n) {k : ℕ} (hk : k ≤ n / 1000) : 2 * k < n := by
  have := b.large
  omega

theorem Big.next (b : Big n) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ n / 1000) :
    (nextSet h).Nonempty := nextSet_nonempty hh (b.two_mul_le hl)

/-- Bad histories cost `K e^{-n^{1/20}}`. -/
theorem E_good_le (b : Big n) {k : ℕ} (hk : k ≤ n / 1000) (f g : List (Perm (Fin n)) → ℝ) (K : ℝ) (K0 : 0 ≤ K)
    (g0 : ∀ h, 0 ≤ g h) (good : ∀ h, h.length = k → Good n h → f h ≤ g h)
    (bad : ∀ h, h.length = k → Rect h → f h ≤ K) :
    (qKern n).E k f [] ≤ (qKern n).E k g [] + K * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) := by
  classical
  set P : List (Perm (Fin n)) → Prop := fun h => ∃ t ≤ k, ¬Reg (hostG (h.take t)) n t (Rn n) with hP
  have le : (qKern n).E k f [] ≤ (qKern n).E k (fun h => g h + K * (if P h then 1 else 0)) [] := by
    refine E_mono_rect (b.two_mul_le hk).le fun h hl hh => ?_
    by_cases r : Reg (hostG h) n h.length (Rn n)
    · refine (good h hl ⟨hh, r⟩).trans (le_add_of_nonneg_right (mul_nonneg K0 (by split_ifs <;> norm_num)))
    · have : P h := ⟨h.length, hl.le, by rwa [List.take_length]⟩
      rw [if_pos this, mul_one]
      exact (bad h hl hh).trans (le_add_of_nonneg_left (g0 h))
  have pr : (qKern n).E k (fun h => if P h then (1 : ℝ) else 0) [] ≤
      (qKern n).pr (n / 1000) (fun h => ∃ t ≤ n / 1000, ¬Reg (hostG (h.take t)) n t (Rn n)) := by
    have take := pr_take (qKern n) hk P
    have e : (qKern n).E k (fun h => if P h then (1 : ℝ) else 0) [] = (qKern n).pr k P := by
      unfold Kern.pr
      congr 1
      funext h
      split_ifs <;> rfl
    rw [e, ← take]
    unfold Kern.pr
    refine (qKern n).E_mono fun h _ => ?_
    split_ifs with a c
    · exact le_rfl
    · obtain ⟨t, ht, q⟩ := a
      refine absurd ⟨t, ht.trans hk, ?_⟩ c
      rwa [List.take_take, min_eq_left ht] at q
    · norm_num
    · exact le_rfl
  rw [(qKern n).E_add, (qKern n).E_mul] at le
  exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pr.trans b.reg) K0))

/-! ## Lemma 7 for the process -/

/-- The deterministic solution of the recursion. -/
noncomputable def zrec (z0 : ℝ) (lam d : ℕ → ℝ) : ℕ → ℝ
  | 0 => z0
  | n + 1 => (1 - lam n) * zrec z0 lam d n + d n

/-- **Lemma 7.** A statistic `Z` with a linear drift up to `ε` and conditional variance at most `v` on the regular
histories follows the deterministic recursion. -/
theorem recursion (b : Big n) (Z : List (Perm (Fin n)) → ℝ) (lam d : ℕ → ℝ) (ε v : List (Perm (Fin n)) → ℝ)
    (eps var : ℝ) (lb : ∀ k < n / 1000, 0 ≤ lam k ∧ lam k ≤ 5 / n) (db : ∀ k < n / 1000, |d k| ≤ (n : ℝ) ^ 4)
    (Zb : ∀ h, h.length ≤ n / 1000 → Rect h → |Z h| ≤ (n : ℝ) ^ 4) (ε0 : ∀ h, 0 ≤ ε h) (v0 : ∀ h, 0 ≤ v h)
    (vsmall : ∀ k < n / 1000, (qKern n).E k v [] ≤ var)
    (drift : ∀ h, h.length < n / 1000 → Good n h →
      |ex (hostG h) (fun a => Z (h ++ [a])) - ((1 - lam h.length) * Z h + d h.length)| ≤ ε h)
    (small : ∀ k < n / 1000, (qKern n).E k ε [] ≤ eps)
    (vb : ∀ h, h.length < n / 1000 → Good n h →
      ex (hostG h) (fun a => (Z (h ++ [a]) - ex (hostG h) (fun b => Z (h ++ [b]))) ^ 2) ≤ v h) :
    ∀ k ≤ n / 1000, (qKern n).E k (fun h => |Z h - zrec (Z []) lam d k|) [] ≤
      2 * (k * eps + Real.sqrt (k * var)) + 1 := by
  classical
  intro k0 hk0
  have hT2 := (b.two_mul_le hk0).le
  have hTT := (b.two_mul_le (le_refl (n / 1000))).le
  have htN' : 1000 * (n / 1000) ≤ n := Nat.mul_div_le n 1000
  set T := n / 1000 with hT
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < n := by linarith
  have htN : 1000 * (T : ℝ) ≤ n := by exact_mod_cast htN'
  set Z' : List (Perm (Fin n)) → ℝ := fun h => if Rect h then Z h else 0 with hZ'
  have Zn : Z' [] = Z [] := if_pos rect_nil
  have N4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have N6 : (n : ℝ) ^ 4 + T * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
    have a : 1 + (T : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (n : ℝ) * 10000000000 ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hN hN0.le
      linarith
    have := mul_le_mul_of_nonneg_right a (pow_nonneg hN0.le 4)
    rw [show (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 by ring]
    linarith
  have zb : ∀ k ≤ T, |zrec (Z []) lam d k| ≤ (n : ℝ) ^ 4 + k * (n : ℝ) ^ 4 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact Zb [] (Nat.zero_le _) rect_nil
    | succ k ih =>
      intro hk
      have l := lb k (by omega)
      have l1 : lam k ≤ 1 := l.2.trans (by rw [div_le_one hN0]; linarith)
      have a : |(1 - lam k) * zrec (Z []) lam d k| ≤ |zrec (Z []) lam d k| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam k)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l.1])
      refine (abs_add_le _ _).trans ((add_le_add (a.trans (ih (by omega))) (db k (by omega))).trans (le_of_eq ?_))
      push_cast; ring
  have good_next : ∀ h, h.length < T → Good n h → ∀ a ∈ nextSet h, Z' (h ++ [a]) = Z (h ++ [a]) :=
    fun h _ g a ha => if_pos (rect_snoc g.1 ha)
  have ne_of : ∀ h, h.length < T → Good n h → (nextSet h).Nonempty := fun h hl g => b.next g.1 hl.le
  have meq : ∀ h, h.length < T → Good n h →
      (qKern n).mean (fun a => Z' (h ++ [a])) h = ex (hostG h) (fun a => Z (h ++ [a])) :=
    fun h hl g => (mean_congr_next (ne_of h hl g) (good_next h hl g)).trans (mean_ex (ne_of h hl g) _)
  have h1 : ∀ k < T, 0 ≤ lam k ∧ lam k ≤ 1 / 2 := fun k hk =>
    ⟨(lb k hk).1, (lb k hk).2.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)⟩
  have h2 : ∑ k ∈ range T, lam k ≤ 1 / 200 := by
    refine (sum_le_card_nsmul _ _ (5 / (n : ℝ)) fun k hk => (lb k (mem_range.1 hk)).2).trans ?_
    rw [card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  have h3 : ∀ h : List (Perm (Fin n)), h.length ≤ T → |Z' h| ≤ (n : ℝ) ^ 6 := by
    intro h hl
    have e : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [hZ']
    split_ifs with q
    · exact (Zb h hl q).trans e
    · rw [abs_zero]; positivity
  have h4 : ∀ k ≤ T, |zrec (Z []) lam d k| ≤ (n : ℝ) ^ 6 := fun k hk =>
    (zb k hk).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))).trans N6)
  set ε' : List (Perm (Fin n)) → ℝ :=
    fun h => (qKern n).mean (fun a => Z' (h ++ [a])) h - ((1 - lam h.length) * Z' h + d h.length) with hε'
  have h8 : ∀ k < T, (qKern n).E k (fun h => if Good n h then |ε' h| else 0) [] ≤ eps := by
    intro k hk
    refine le_trans ?_ (small k hk)
    refine (qKern n).E_mono fun h hl => ?_
    have hl' : h.length = k := by simpa using hl
    split_ifs with g
    · have lt : h.length < T := hl' ▸ hk
      have ez : Z' h = Z h := if_pos g.1
      simp only [hε']
      rw [meq h lt g, ez]
      exact drift h lt g
    · exact ε0 h
  have h9 : ∀ k < T, (qKern n).E k (fun h => if Good n h then
      (qKern n).mean (fun a => (Z' (h ++ [a]) - (qKern n).mean (fun b => Z' (h ++ [b])) h) ^ 2) h else 0) [] ≤
      var := by
    intro k hk
    refine le_trans ?_ (vsmall k hk)
    refine (qKern n).E_mono fun h hl => ?_
    have hl' : h.length = k := by simpa using hl
    split_ifs with g
    · have lt : h.length < T := hl' ▸ hk
      rw [meq h lt g, mean_congr_next (ne_of h lt g)
        (g := fun a => (Z (h ++ [a]) - ex (hostG h) (fun b => Z (h ++ [b]))) ^ 2)
        (fun a ha => by rw [good_next h lt g a ha]), mean_ex (ne_of h lt g)]
      exact vb h lt g
    · exact v0 h
  have main := linearRecursion (Perm (Fin n)) (qKern n) T Z' lam d (zrec (Z []) lam d) ε' (Good n)
    ((n : ℝ) ^ 6) (1 / 200) eps var h1 h2 h3 h4 Zn.symm (fun k _ => rfl)
    (fun h _ _ => by simp only [hε']; ring) h8 h9 k0 hk0
  have bad : (qKern n).pr k0 (fun h => ∃ r < k0, ¬Good n (h.take r)) ≤
      Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) := by
    refine le_trans ?_ b.reg
    have e : (qKern n).pr k0 (fun h => ∃ r < k0, ¬Good n (h.take r)) =
        (qKern n).pr T (fun h => ∃ r < k0, ¬Good n ((h.take k0).take r)) :=
      (pr_take (qKern n) hk0 _).symm
    rw [e]
    unfold Kern.pr
    refine E_mono_rect hTT fun h hl sh => ?_
    by_cases q : ∃ r < k0, ¬Good n ((h.take k0).take r)
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    obtain ⟨r, hr, ng⟩ := q
    rw [List.take_take, min_eq_left hr.le] at ng
    have len : (h.take r).length = r := by rw [List.length_take]; omega
    refine ⟨r, by omega, fun reg => ng ⟨rect_take sh r, ?_⟩⟩
    rw [len]; exact reg
  have ez : (qKern n).E k0 (fun h => |Z h - zrec (Z []) lam d k0|) [] =
      (qKern n).E k0 (fun h => |Z' h - zrec (Z []) lam d k0|) [] := by
    refine E_congr_rect hT2 k0 [] rect_nil (by simp) fun l _ sl => ?_
    simp only [hZ']
    rw [if_pos sl]
  rw [ez]
  refine main.trans ?_
  have eps0 : 0 ≤ eps ∨ k0 = 0 := by
    rcases Nat.eq_zero_or_pos k0 with q | q
    · exact Or.inr q
    · refine Or.inl (le_trans ?_ (small 0 (by omega)))
      exact (qKern n).E_nonneg fun h => ε0 h
  have X0 : 0 ≤ (k0 : ℝ) * eps + Real.sqrt (k0 * var) := by
    refine add_nonneg ?_ (Real.sqrt_nonneg _)
    rcases eps0 with q | q
    · exact mul_nonneg (Nat.cast_nonneg _) q
    · simp [q]
  have ex2 : Real.exp (2 * (1 / 200)) ≤ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * (1 / 200)) (by norm_num))).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 / 200))] at this
    linarith
  have t2 : 2 * (n : ℝ) ^ 6 * (qKern n).pr k0 (fun h => ∃ r < k0, ¬Good n (h.take r)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left bad (by positivity)).trans (le_trans ?_ b.tiny)
    have : 2 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 10 := by
      have a : (2 : ℝ) ≤ (n : ℝ) ^ 4 := by
        refine le_trans ?_ (le_self_pow₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num : (4 : ℕ) ≠ 0))
        linarith
      rw [show (n : ℝ) ^ 10 = (n : ℝ) ^ 4 * (n : ℝ) ^ 6 by ring]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  exact add_le_add (mul_le_mul_of_nonneg_right ex2 X0) t2

end Intercalates
