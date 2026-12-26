module

public import Intercalates.Process
public import Schedules.Tools

@[expose] public section

/-!
# Exponential moments of one row, for every history (`StepExpMoment`)

`Y` is the number of intercalates which the new row `σ` makes with the `t` previous ones, `B` its mean.

* `ex_exp_le`: `E exp (Y/n) ≤ 2`, by convexity and `CrudeContaining`;
* `moment_le`: `E Y^k ≤ n^k` for `k = ⌊√n⌋/10`, one motif after the other;
* `ex_mgf`: `E exp (θ (Y - B)/n) ≤ 1 + C θ²/n` for `|θ| ≤ 1/4`.

The variance is the hypothesis `VarianceAny`.
-/

namespace Intercalates.ExpMoment

open Finset Equiv Filter
open Schedules (kk exp_le_quad eventually_tail)

variable {n : ℕ} {h : List (Perm (Fin n))}

/-- The number of available rows which contain `W`. -/
def cnt (h : List (Perm (Fin n))) (W : Finset (Fin n × Fin n)) : ℕ :=
  ((matchings (hostG h)).filter fun σ => ∀ e ∈ W, σ e.1 = e.2).card

/-- What is used about the history. -/
structure Ok (h : List (Perm (Fin n))) : Prop where
  rect : Rect h
  len : 1000 * h.length ≤ n
  large : 1000 ≤ n
  crude : ∀ W W' : Finset (Fin n × Fin n), W ⊆ W' → 10 * W'.card ≤ n →
    (cnt h W' : ℝ) ≤ (2 / (n : ℝ)) ^ (W' \ W).card * cnt h W

theorem Ok.ne (w : Ok h) : (matchings (hostG h)).Nonempty :=
  nextSet_nonempty w.rect (by have := w.len; have := w.large; omega)

theorem Ok.pos (w : Ok h) : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := w.large; omega)

/-- `Y`. -/
noncomputable def Y (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ := YA (range h.length) h σ

/-- `B`. -/
noncomputable def B (h : List (Perm (Fin n))) : ℝ := BA (range h.length) h

theorem B_eq : B h = ex (hostG h) (Y h) := rfl

theorem Y_eq (σ : Perm (Fin n)) : Y h σ = ∑ i ∈ range h.length, (rowX (row h i) σ : ℝ) := by
  unfold Y YA
  have : At (range h.length) h.length = range h.length := by ext i; simp [mem_At]
  rw [this]

theorem Y_nonneg (σ : Perm (Fin n)) : 0 ≤ Y h σ := by
  rw [Y_eq]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _

/-! ## `2 Y` as a sum over the columns -/

theorem two_mul_rowX (τ σ : Perm (Fin n)) (ne : ∀ c, τ c ≠ σ c) :
    2 * rowX τ σ = (univ.filter fun c => σ (τ.symm (σ c)) = τ c).card := by
  set P := univ.filter fun c => σ (τ.symm (σ c)) = τ c with hP
  set φ : Fin n → Fin n := fun c => τ.symm (σ c) with hφ
  have memP : ∀ c, c ∈ P ↔ σ (φ c) = τ c := fun c => by simp [hP, hφ]
  have inv : ∀ c ∈ P, φ (φ c) = c := fun c hc => by
    change τ.symm (σ (φ c)) = c
    rw [(memP c).1 hc, symm_apply_apply]
  have maps : ∀ c ∈ P, φ c ∈ P := fun c hc => by
    rw [memP, inv c hc]
    change σ c = τ (τ.symm (σ c))
    rw [apply_symm_apply]
  have fix : ∀ c, φ c ≠ c := fun c e => ne c (by
    have : τ (φ c) = σ c := apply_symm_apply _ _
    rw [e] at this; exact this)
  have h1 : rowX τ σ = (P.filter fun c => c < φ c).card := by
    unfold rowX
    refine card_bij' (fun p _ => p.1) (fun c _ => (c, φ c)) (fun p hp => ?_) (fun c hc => ?_) (fun p hp => ?_)
      (fun _ _ => rfl)
    · obtain ⟨l, a, b⟩ := (mem_filter.1 hp).2
      have e : φ p.1 = p.2 := by change τ.symm (σ p.1) = p.2; rw [← b, symm_apply_apply]
      exact mem_filter.2 ⟨(memP _).2 (by rw [e, a]), by rw [e]; exact l⟩
    · obtain ⟨hc, l⟩ := mem_filter.1 hc
      refine mem_filter.2 ⟨mem_univ _, l, ((memP c).1 hc).symm, ?_⟩
      exact apply_symm_apply _ _
    · obtain ⟨l, a, b⟩ := (mem_filter.1 hp).2
      refine Prod.ext rfl ?_
      change τ.symm (σ p.1) = p.2
      rw [← b, symm_apply_apply]
  have h2 : (P.filter fun c => ¬c < φ c).card = (P.filter fun c => c < φ c).card := by
    refine card_nbij' φ φ (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
    · obtain ⟨hc, l⟩ := mem_filter.1 (mem_coe.1 hc)
      refine mem_coe.2 (mem_filter.2 ⟨maps c hc, ?_⟩)
      rw [inv c hc]
      exact lt_of_le_of_ne (not_lt.1 l) (fix c)
    · obtain ⟨hc, l⟩ := mem_filter.1 (mem_coe.1 hc)
      refine mem_coe.2 (mem_filter.2 ⟨maps c hc, ?_⟩)
      rw [inv c hc]
      exact not_lt.2 l.le
    · exact inv c (mem_filter.1 (mem_coe.1 hc)).1
    · exact inv c (mem_filter.1 (mem_coe.1 hc)).1
  have := card_filter_add_card_filter_not (s := P) (fun c => c < φ c)
  omega

/-- The rows `i` for which the edge opposite to `(c, s)` is in `σ`. -/
def Dc (h : List (Perm (Fin n))) (σ : Perm (Fin n)) (c s : Fin n) : ℕ :=
  ((range h.length).filter fun i => σ ((row h i).symm s) = row h i c).card

theorem two_mul_Y {σ : Perm (Fin n)} (hσ : σ ∈ matchings (hostG h)) : 2 * Y h σ = ∑ c, (Dc h σ c (σ c) : ℝ) := by
  rw [Y_eq, mul_sum]
  have e : ∀ i ∈ range h.length, 2 * (rowX (row h i) σ : ℝ) =
      ∑ c, if σ ((row h i).symm (σ c)) = row h i c then (1 : ℝ) else 0 := by
    intro i hi
    have q := two_mul_rowX (row h i) σ fun c e =>
      row_used (mem_range.1 hi) c (by rw [e]; exact mem_matchings.1 hσ c)
    rw [sum_boole]
    exact_mod_cast q
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_boole]
  rfl

theorem Y_le (σ : Perm (Fin n)) (hσ : σ ∈ matchings (hostG h)) : Y h σ ≤ (h.length : ℝ) * n := by
  have c : ∀ c : Fin n, (Dc h σ c (σ c) : ℝ) ≤ h.length := fun c => by
    unfold Dc
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  have s := sum_le_sum fun x (_ : x ∈ univ) => c x
  rw [← two_mul_Y hσ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have := Y_nonneg (h := h) σ
  linarith

/-! ## The exponential moment -/

/-- One edge of the exponential moment. -/
theorem exp_row (w : Ok h) {c s : Fin n} (cs : hostG h c s) :
    ∑ σ ∈ (matchings (hostG h)).filter (fun σ => σ c = s), Real.exp (Dc h σ c s) ≤
      2 * ((matchings (hostG h)).filter (fun σ => σ c = s)).card := by
  classical
  have hN0 := w.pos
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast w.large
  set t := h.length with ht
  have tN := w.len
  set E : Finset (Fin n × Fin n) := (range t).image fun i => ((row h i).symm s, row h i c) with hE
  have Ec : E.card ≤ t := card_image_le.trans (card_range _).le
  set a : ℝ := Real.exp 1 - 1 with ha
  have a0 : 0 ≤ a := by have := Real.add_one_le_exp (1 : ℝ); rw [ha]; linarith
  have a2 : a ≤ 2 := by have := Real.exp_one_lt_d9; rw [ha]; linarith
  have not : (c, s) ∉ E := by
    intro m
    obtain ⟨i, hi, e⟩ := mem_image.1 m
    have q : row h i c = s := (Prod.mk.inj e).2
    exact row_used (mem_range.1 hi) c (by rw [q]; exact cs)
  have pt : ∀ σ : Perm (Fin n), Real.exp (Dc h σ c s) =
      ∑ S ∈ E.powerset, a ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0) := by
    intro σ
    set H := E.filter (fun e => σ e.1 = e.2) with hH
    have D : Dc h σ c s = H.card := by
      unfold Dc
      rw [hH, hE, filter_image, card_image_of_injOn]
      intro i hi k hk e
      have il := mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1
      have kl := mem_range.1 (mem_filter.1 (mem_coe.1 hk)).1
      by_contra ne
      exact row_ne w.rect il kl ne c (Prod.mk.inj e).2
    have prodv : ∏ e ∈ E, (1 + a * (if σ e.1 = e.2 then 1 else 0)) = Real.exp 1 ^ H.card := by
      have : ∀ e ∈ E, (1 + a * (if σ e.1 = e.2 then (1 : ℝ) else 0)) = if σ e.1 = e.2 then Real.exp 1 else 1 := by
        intro e _
        split_ifs
        · rw [ha]; ring
        · ring
      rw [prod_congr rfl this, prod_ite, prod_const, prod_const_one, mul_one]
    have expand : ∏ e ∈ E, (1 + a * (if σ e.1 = e.2 then 1 else 0)) =
        ∑ S ∈ E.powerset, a ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0) := by
      rw [prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_mul_distrib, prod_const, prod_boole]
      congr
    rw [← expand, prodv, ← Real.exp_nat_mul, D, mul_one]
  rw [sum_congr rfl fun σ _ => pt σ, sum_comm]
  have one : cnt h {(c, s)} = ((matchings (hostG h)).filter (fun σ => σ c = s)).card := by
    unfold cnt
    exact congrArg card (filter_congr fun σ _ => by simp)
  have each : ∀ S ∈ E.powerset, ∑ σ ∈ (matchings (hostG h)).filter (fun σ => σ c = s),
      a ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then (1 : ℝ) else 0) ≤
      (2 * a / n) ^ S.card * ((matchings (hostG h)).filter (fun σ => σ c = s)).card := by
    intro S hS
    have SE := mem_powerset.1 hS
    have nS : (c, s) ∉ S := fun m => not (SE m)
    rw [← mul_sum, sum_boole, filter_filter]
    have e1 : ((matchings (hostG h)).filter fun σ => σ c = s ∧ ∀ e ∈ S, σ e.1 = e.2).card =
        cnt h (insert (c, s) S) := by
      unfold cnt
      exact congrArg card (filter_congr fun σ _ => by rw [forall_mem_insert])
    have sz : 10 * (insert (c, s) S).card ≤ n := by
      have := (card_insert_le (c, s) S).trans (Nat.succ_le_succ ((card_le_card SE).trans Ec))
      have := w.large
      omega
    have r := w.crude {(c, s)} (insert (c, s) S) (singleton_subset_iff.2 (mem_insert_self _ _)) sz
    have sd : insert (c, s) S \ {(c, s)} = S := by
      rw [insert_sdiff_of_mem _ (mem_singleton_self _), sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 nS)]
    rw [sd, one] at r
    rw [e1]
    refine (mul_le_mul_of_nonneg_left r (pow_nonneg a0 _)).trans (le_of_eq ?_)
    rw [show 2 * a / (n : ℝ) = a * (2 / n) by ring, mul_pow]; ring
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have e : ∑ S ∈ E.powerset, (2 * a / (n : ℝ)) ^ S.card = (1 + 2 * a / n) ^ E.card := by
    rw [← prod_const, prod_one_add]
    exact sum_congr rfl fun S _ => (prod_const _).symm
  rw [e]
  have z : 0 ≤ 2 * a / (n : ℝ) := by positivity
  have p1 : (1 + 2 * a / (n : ℝ)) ^ E.card ≤ Real.exp (2 * a / n) ^ E.card := by
    refine pow_le_pow_left₀ (by linarith) ?_ _
    rw [add_comm]; exact Real.add_one_le_exp _
  refine p1.trans ?_
  rw [← Real.exp_nat_mul]
  have small : (E.card : ℝ) * (2 * a / n) ≤ 1 / 2 := by
    have a1 : (E.card : ℝ) ≤ n / 1000 := by
      have : 1000 * (E.card : ℝ) ≤ n := by exact_mod_cast (show 1000 * E.card ≤ n by omega)
      linarith
    have a3 : 2 * a / (n : ℝ) ≤ 4 / n := div_le_div_of_nonneg_right (by linarith) hN0.le
    refine (mul_le_mul a1 a3 z (by positivity)).trans ?_
    have e3 : (n : ℝ) / 1000 * (4 / n) = 4 / 1000 := by field_simp
    rw [e3]; norm_num
  refine (Real.exp_le_exp.2 small).trans ?_
  have sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Exponential moment.** -/
theorem ex_exp_le (w : Ok h) : ex (hostG h) (fun σ => Real.exp (Y h σ / n)) ≤ 2 := by
  classical
  have hN0 := w.pos
  set G := hostG h with hG
  have cp : (0 : ℝ) < (matchings G).card := by exact_mod_cast w.ne.card_pos
  have jen : ∀ σ ∈ matchings G, Real.exp (Y h σ / n) ≤ ∑ c, (1 / (n : ℝ)) * Real.exp (Dc h σ c (σ c)) := by
    intro σ hσ
    have j := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Fin n => 1 / (n : ℝ))
      (p := fun c => (Dc h σ c (σ c) : ℝ)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at j
    refine le_trans (Real.exp_le_exp.2 ?_) j
    rw [← mul_sum, ← two_mul_Y hσ, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have := Y_nonneg (h := h) σ
    linarith
  have rowb : ∀ c : Fin n, ∑ σ ∈ matchings G, Real.exp (Dc h σ c (σ c)) ≤ 2 * (matchings G).card := by
    intro c
    have maps : ∀ σ ∈ matchings G, σ c ∈ univ.filter (G c) := fun σ hσ =>
      mem_filter.2 ⟨mem_univ _, mem_matchings.1 hσ c⟩
    rw [← sum_fiberwise_of_maps_to maps]
    have each : ∀ s ∈ univ.filter (G c), ∑ σ ∈ (matchings G).filter (fun σ => σ c = s), Real.exp (Dc h σ c (σ c)) ≤
        2 * ((matchings G).filter (fun σ => σ c = s)).card := by
      intro s hs
      rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]]
      exact exp_row w (mem_filter.1 hs).2
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise maps]
  unfold ex
  rw [div_le_iff₀ cp]
  refine (sum_le_sum jen).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun c _ => (mul_sum (matchings G) (fun σ => Real.exp (Dc h σ c (σ c))) (1 / (n : ℝ))).symm.le.trans
    (mul_le_mul_of_nonneg_left (rowb c) (by positivity))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `0 ≤ B ≤ n`. -/
theorem B_bounds (w : Ok h) : 0 ≤ B h ∧ B h ≤ n := by
  have hN0 := w.pos
  refine ⟨ex_nonneg fun σ => Y_nonneg σ, ?_⟩
  have pt : ∀ σ : Perm (Fin n), Y h σ ≤ (n : ℝ) * Real.exp (Y h σ / n) + -(n : ℝ) := by
    intro σ
    have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Y h σ / n)) hN0.le
    have c : (n : ℝ) * (Y h σ / n + 1) = Y h σ + n := by field_simp
    linarith
  have m : ex (hostG h) (Y h) ≤ ex (hostG h) (fun σ => (n : ℝ) * Real.exp (Y h σ / n) + -(n : ℝ)) :=
    ex_mono fun σ _ => pt σ
  rw [ex_add, ex_const_mul, ex_const w.ne, ← B_eq] at m
  have := mul_le_mul_of_nonneg_left (ex_exp_le w) hN0.le
  linarith

/-! ## High moments -/

/-- A motif: a row and two columns. -/
abbrev Mot (n : ℕ) := ℕ × Fin n × Fin n

def motifs (h : List (Perm (Fin n))) : Finset (Mot n) := range h.length ×ˢ univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- The two edges which the new row must contain. -/
def f1 (h : List (Perm (Fin n))) (m : Mot n) : Fin n × Fin n := (m.2.1, row h m.1 m.2.2)

def f2 (h : List (Perm (Fin n))) (m : Mot n) : Fin n × Fin n := (m.2.2, row h m.1 m.2.1)

def Sm (h : List (Perm (Fin n))) (m : Mot n) : Finset (Fin n × Fin n) := {f1 h m, f2 h m}

theorem mem_motifs {m : Mot n} : m ∈ motifs h ↔ m.1 < h.length ∧ m.2.1 < m.2.2 := by simp [motifs]

theorem Y_motifs (σ : Perm (Fin n)) :
    Y h σ = ∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0) := by
  rw [Y_eq]
  unfold motifs
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, filter_filter]
  unfold rowX
  congr 1
  refine congrArg card (filter_congr fun p _ => ?_)
  simp only [Sm, f1, f2, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun q => ⟨q.1, q.2.2.symm, q.2.1.symm⟩, fun q => ⟨q.1, q.2.2.symm, q.2.1.symm⟩⟩

/-- One more motif costs at most a factor `n`. -/
theorem motif_step (w : Ok h) (W : Finset (Fin n × Fin n)) (Ws : 100 * W.card ^ 2 ≤ 4 * n) :
    ∑ m ∈ motifs h, (cnt h (W ∪ Sm h m) : ℝ) ≤ n * cnt h W := by
  classical
  have hN0 := w.pos
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast w.large
  set t := h.length with ht
  have tN := w.len
  have WW : W.card ≤ W.card ^ 2 := Nat.le_self_pow two_ne_zero _
  have d12 : ∀ m ∈ motifs h, f1 h m ≠ f2 h m := fun m hm e =>
    (mem_motifs.1 hm).2.ne (Prod.mk.inj e).1
  -- the weight of a motif
  set wt : Mot n → ℝ := fun m =>
    (if f1 h m ∈ W ∧ f2 h m ∈ W then 1 else 0) + (if f1 h m ∈ W then 2 / (n : ℝ) else 0)
      + (if f2 h m ∈ W then 2 / (n : ℝ) else 0) + 4 / (n : ℝ) ^ 2 with hwt
  have each : ∀ m ∈ motifs h, (cnt h (W ∪ Sm h m) : ℝ) ≤ wt m * cnt h W := by
    intro m hm
    have size : 10 * (W ∪ Sm h m).card ≤ n := by
      have := (card_union_le W (Sm h m)).trans (add_le_add le_rfl (card_le_two (a := f1 h m) (b := f2 h m)))
      have := w.large
      omega
    have r := w.crude W (W ∪ Sm h m) subset_union_left size
    rw [union_sdiff_left] at r
    refine r.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have z5 : (0 : ℝ) ≤ 2 / n := by positivity
    have z25 : (0 : ℝ) ≤ 4 / (n : ℝ) ^ 2 := by positivity
    have sq5 : (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) ^ 2 := by rw [div_pow]; norm_num
    rw [hwt]
    dsimp only
    by_cases q1 : f1 h m ∈ W <;> by_cases q2 : f2 h m ∈ W
    · have s : Sm h m \ W = ∅ := by
        rw [sdiff_eq_empty_iff_subset, Sm]
        exact insert_subset q1 (singleton_subset_iff.2 q2)
      rw [s, card_empty, pow_zero, if_pos ⟨q1, q2⟩, if_pos q1, if_pos q2]
      linarith
    · have s : Sm h m \ W = {f2 h m} := by
        rw [Sm, insert_sdiff_of_mem _ q1, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 q2)]
      rw [s, card_singleton, pow_one, if_neg fun c => q2 c.2, if_pos q1, if_neg q2]
      linarith
    · have s : Sm h m \ W = {f1 h m} := by
        rw [Sm, insert_sdiff_of_notMem _ q1, sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 q2)]
        rfl
      rw [s, card_singleton, pow_one, if_neg fun c => q1 c.1, if_neg q1, if_pos q2]
      linarith
    · have s : Sm h m \ W = {f1 h m, f2 h m} := by
        rw [Sm, sdiff_eq_self_of_disjoint]
        rw [disjoint_insert_left, disjoint_singleton_left]
        exact ⟨q1, q2⟩
      rw [s, card_pair (d12 m hm), sq5, if_neg fun c => q1 c.1, if_neg q1, if_neg q2]
      linarith
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- counting
  have both : ((motifs h).filter fun m => f1 h m ∈ W ∧ f2 h m ∈ W).card ≤ W.card ^ 2 := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun m => (f1 h m, f2 h m)) (fun m hm => ?_) (fun m hm m' hm' q => ?_)
    · exact mem_coe.2 (mem_product.2 (mem_filter.1 (mem_coe.1 hm)).2)
    · have il := (mem_motifs.1 (mem_filter.1 (mem_coe.1 hm)).1).1
      have kl := (mem_motifs.1 (mem_filter.1 (mem_coe.1 hm')).1).1
      obtain ⟨i, x, y⟩ := m
      obtain ⟨k, x', y'⟩ := m'
      simp only [f1, f2, Prod.mk.injEq] at q
      obtain ⟨⟨q1, q2⟩, q3, -⟩ := q
      subst q1 q3
      have : i = k := by
        by_contra ne
        exact row_ne w.rect il kl ne y q2
      rw [this]
  have fst : ((motifs h).filter fun m => f1 h m ∈ W).card ≤ W.card * t := by
    rw [← card_range t, ← card_product]
    refine card_le_card_of_injOn (fun m => (f1 h m, m.1)) (fun m hm => ?_) (fun m _ m' _ q => ?_)
    · obtain ⟨mm, q1⟩ := mem_filter.1 (mem_coe.1 hm)
      exact mem_coe.2 (mem_product.2 ⟨q1, mem_range.2 (mem_motifs.1 mm).1⟩)
    · obtain ⟨i, x, y⟩ := m
      obtain ⟨k, x', y'⟩ := m'
      simp only [f1, Prod.mk.injEq] at q
      obtain ⟨⟨q1, q2⟩, q3⟩ := q
      subst q1 q3
      rw [(row h i).injective q2]
  have snd : ((motifs h).filter fun m => f2 h m ∈ W).card ≤ W.card * t := by
    rw [← card_range t, ← card_product]
    refine card_le_card_of_injOn (fun m => (f2 h m, m.1)) (fun m hm => ?_) (fun m _ m' _ q => ?_)
    · obtain ⟨mm, q1⟩ := mem_filter.1 (mem_coe.1 hm)
      exact mem_coe.2 (mem_product.2 ⟨q1, mem_range.2 (mem_motifs.1 mm).1⟩)
    · obtain ⟨i, x, y⟩ := m
      obtain ⟨k, x', y'⟩ := m'
      simp only [f2, Prod.mk.injEq] at q
      obtain ⟨⟨q1, q2⟩, q3⟩ := q
      subst q1 q3
      rw [(row h i).injective q2]
  have all : (motifs h).card ≤ t * (n * n) := by
    unfold motifs
    rw [card_product, card_range]
    refine Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  have bsum : ∀ (P : Mot n → Prop) [DecidablePred P] (c : ℝ),
      ∑ m ∈ motifs h, (if P m then c else 0) = c * ((motifs h).filter P).card := by
    intro P _ c
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hwt]
  simp only [sum_add_distrib, bsum, sum_const, nsmul_eq_mul, one_mul]
  have tr : (1000 : ℝ) * t ≤ n := by exact_mod_cast tN
  have w2 : (100 : ℝ) * (W.card : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast Ws
  have w1 : (W.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast WW
  have w0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have b1 : (((motifs h).filter fun m => f1 h m ∈ W ∧ f2 h m ∈ W).card : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast both
  have b2 : (((motifs h).filter fun m => f1 h m ∈ W).card : ℝ) ≤ W.card * t := by exact_mod_cast fst
  have b3 : (((motifs h).filter fun m => f2 h m ∈ W).card : ℝ) ≤ W.card * t := by exact_mod_cast snd
  have b4 : ((motifs h).card : ℝ) ≤ t * (n * n) := by exact_mod_cast all
  have mid : 2 / (n : ℝ) * (W.card * t) ≤ W.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left tr w0
    nlinarith
  have last : ((motifs h).card : ℝ) * (4 / (n : ℝ) ^ 2) ≤ n / 40 := by
    refine (mul_le_mul_of_nonneg_right b4 (by positivity)).trans ?_
    have e : (t : ℝ) * (n * n) * (4 / (n : ℝ) ^ 2) = 4 * t := by field_simp
    rw [e]; linarith
  have z5 : (0 : ℝ) ≤ 2 / n := by positivity
  have m2 := (mul_le_mul_of_nonneg_left b2 z5).trans mid
  have m3 := (mul_le_mul_of_nonneg_left b3 z5).trans mid
  linarith

theorem moment_le (w : Ok h) : ex (hostG h) (fun σ => Y h σ ^ kk n) ≤ (n : ℝ) ^ kk n := by
  classical
  have cp : (0 : ℝ) < (matchings (hostG h)).card := by exact_mod_cast w.ne.card_pos
  have sq10 : 100 * kk n ^ 2 ≤ n := by
    have a1 : 10 * kk n ≤ Nat.sqrt n := by unfold kk; omega
    have a2 := Nat.pow_le_pow_left a1 2
    have a3 := Nat.sqrt_le' n
    have e : (10 * kk n) ^ 2 = 100 * kk n ^ 2 := by ring
    omega
  have key : ∀ (k : ℕ) (W : Finset (Fin n × Fin n)), W.card + 2 * k ≤ 2 * kk n →
      ∑ σ ∈ matchings (hostG h), (if ∀ e ∈ W, σ e.1 = e.2 then (1 : ℝ) else 0) *
        (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ k ≤ (n : ℝ) ^ k * cnt h W := by
    intro k
    induction k with
    | zero =>
      intro W _
      simp only [pow_zero, mul_one, one_mul]
      rw [sum_boole]
      exact le_of_eq rfl
    | succ k ih =>
      intro W size
      have e : ∀ σ : Perm (Fin n), (if ∀ e ∈ W, σ e.1 = e.2 then (1 : ℝ) else 0) *
          (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ (k + 1) =
          ∑ m ∈ motifs h, (if ∀ e ∈ W ∪ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0) *
            (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ k := by
        intro σ
        rw [pow_succ', ← mul_assoc, mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        have c : (∀ e ∈ W ∪ Sm h m, σ e.1 = e.2) ↔ (∀ e ∈ W, σ e.1 = e.2) ∧ (∀ e ∈ Sm h m, σ e.1 = e.2) := by
          simp only [mem_union, or_imp, forall_and]
        simp only [c, ite_and]
        split_ifs <;> ring
      rw [sum_congr rfl fun σ _ => e σ, sum_comm]
      have sz : ∀ m : Mot n, (W ∪ Sm h m).card + 2 * k ≤ 2 * kk n := by
        intro m
        have := (card_union_le W (Sm h m)).trans (add_le_add le_rfl (card_le_two (a := f1 h m) (b := f2 h m)))
        omega
      refine (sum_le_sum fun m _ => ih (W ∪ Sm h m) (sz m)).trans ?_
      rw [← mul_sum, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left (motif_step w W ?_) (pow_nonneg (Nat.cast_nonneg _) _)
      have a1 : W.card ≤ 2 * kk n := by omega
      have a2 := Nat.pow_le_pow_left a1 2
      have e2' : (2 * kk n) ^ 2 = 4 * kk n ^ 2 := by ring
      omega
  have r := key (kk n) ∅ (by simp)
  have c : cnt h ∅ = (matchings (hostG h)).card := by
    unfold cnt
    rw [filter_true_of_mem fun _ _ => by simp]
  rw [c] at r
  unfold ex
  rw [div_le_iff₀ cp]
  refine le_of_eq_of_le (sum_congr rfl fun σ _ => ?_) r
  beta_reduce
  rw [if_pos (by simp), one_mul, Y_motifs σ]

/-! ## The moment generating function of one row -/

theorem ex_mgf (w : Ok h) (tail : (n : ℝ) ^ 8 ≤ 10 ^ kk n) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) {V : ℝ}
    (hV : ex (hostG h) (fun σ => (Y h σ - B h) ^ 2) ≤ V * n) :
    ex (hostG h) (fun σ => Real.exp (θ / n * (Y h σ - B h))) ≤ 1 + (27 * V + 3) * θ ^ 2 / n := by
  have hN0 := w.pos
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast w.large
  have ne := w.ne
  set G := hostG h with hG
  obtain ⟨B0, BN⟩ := B_bounds w
  set k := kk n with hk
  have tN : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast w.len
  have pow10 : (0 : ℝ) < (10 * n) ^ k := pow_pos (by positivity) _
  -- pointwise
  have pt : ∀ σ ∈ matchings G, Real.exp (θ / n * (Y h σ - B h)) ≤
      1 + θ / n * (Y h σ - B h) + θ ^ 2 / (n : ℝ) ^ 2 *
        (27 * (Y h σ - B h) ^ 2 + Real.exp (Y h σ / n) + (n : ℝ) ^ 8 / (10 * n) ^ k * Y h σ ^ k) := by
    intro σ hσ
    have Y0 := Y_nonneg (h := h) σ
    have YtN := Y_le σ hσ
    set y := Y h σ with hy
    set b := B h with hb
    refine (exp_le_quad _).trans (add_le_add le_rfl ?_)
    have e : (θ / n * (y - b)) ^ 2 = θ ^ 2 / (n : ℝ) ^ 2 * (y - b) ^ 2 := by ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set x := |θ / n * (y - b)| with hx
    have xle : x ≤ |y - b| / (4 * n) := by
      rw [hx, abs_mul, abs_div, abs_of_pos hN0]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ hN0.le) (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    have eY0 : 0 ≤ Real.exp (y / n) := (Real.exp_pos _).le
    have last0 : 0 ≤ (n : ℝ) ^ 8 / (10 * n) ^ k * y ^ k := by positivity
    rcases le_or_gt y (10 * n) with c | c
    · have d : |y - b| ≤ 10 * n := by rw [abs_le]; constructor <;> linarith
      have x3 : x ≤ 3 := by
        refine xle.trans ?_
        rw [div_le_iff₀ (by positivity)]; linarith
      have e3 : Real.exp x ≤ 27 := by
        refine (Real.exp_le_exp.2 x3).trans ?_
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by
          have := Real.exp_one_lt_d9; linarith) 3).trans (by norm_num)
      have m := mul_le_mul_of_nonneg_left e3 (sq_nonneg (y - b))
      linarith
    · have tle : (h.length : ℝ) * n ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
      have z2 : (y - b) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have d : |y - b| ≤ (n : ℝ) ^ 2 := by
          rw [abs_le]
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
          constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) d 2
        rw [sq_abs] at this
        exact this.trans (le_of_eq (by ring))
      have xu : x ≤ y / n / 2 := by
        refine xle.trans ?_
        have d : |y - b| ≤ 2 * y := by rw [abs_le]; constructor <;> linarith
        refine (div_le_div_of_nonneg_right d (by positivity)).trans (le_of_eq ?_)
        ring
      have one : 1 ≤ y ^ k / (10 * n) ^ k := by
        rw [le_div_iff₀ pow10, one_mul]
        exact pow_le_pow_left₀ (by positivity) c.le _
      set E := Real.exp (y / n / 2) with hE
      have E2 : E ^ 2 = Real.exp (y / n) := by
        rw [hE, ← Real.exp_nat_mul]; push_cast; ring_nf
      have N4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hN0 4
      have amgm : (n : ℝ) ^ 4 * E ≤ (E ^ 2 + (n : ℝ) ^ 8) / 2 := by
        have := sq_nonneg (E - (n : ℝ) ^ 4)
        have e8 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ 8 := by ring
        nlinarith
      have s1 : (y - b) ^ 2 * Real.exp x ≤ (n : ℝ) ^ 4 * E :=
        mul_le_mul z2 (Real.exp_le_exp.2 xu) (Real.exp_pos _).le N4.le
      have s2 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 8 / (10 * n) ^ k * y ^ k := by
        have := mul_le_mul_of_nonneg_left one (pow_nonneg hN0.le 8)
        rw [mul_one] at this
        exact this.trans (le_of_eq (by ring))
      have q := sq_nonneg (y - b)
      have N8 : (0 : ℝ) ≤ (n : ℝ) ^ 8 := pow_nonneg hN0.le _
      rw [E2] at amgm
      linarith
  have m := ex_mono pt
  have centre : ex G (fun σ => Y h σ - B h) = 0 := by rw [ex_sub, ex_const ne, ← B_eq, sub_self]
  rw [ex_add, ex_add, ex_const ne, ex_const_mul (G := G) (θ / n), centre, mul_zero, add_zero,
    ex_const_mul (G := G) (θ ^ 2 / (n : ℝ) ^ 2), ex_add, ex_add, ex_const_mul (G := G) 27,
    ex_const_mul (G := G) ((n : ℝ) ^ 8 / (10 * n) ^ k)] at m
  refine m.trans (add_le_add le_rfl ?_)
  have ee := ex_exp_le w
  have mo := moment_le w
  have tl : (n : ℝ) ^ 8 / (10 * n) ^ k * ex G (fun σ => Y h σ ^ k) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left mo (by positivity)).trans ?_
    rw [mul_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right tail (by positivity)
  have tot : 27 * ex G (fun σ => (Y h σ - B h) ^ 2) + ex G (fun σ => Real.exp (Y h σ / n))
      + (n : ℝ) ^ 8 / (10 * n) ^ k * ex G (fun σ => Y h σ ^ k) ≤ (27 * V + 3) * n := by linarith
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Proof of `StepExpMoment`. -/
theorem stepExpMoment : StepExpMoment := by
  rintro ⟨n₁, crude⟩ ⟨V, n₂, var⟩
  obtain ⟨n₃, tail⟩ := eventually_atTop.1 eventually_tail
  refine ⟨27 * V + 3, 1 / 4, by norm_num, max (max n₁ n₂) (max n₃ 1000), fun n hn h hh hl θ hθ => ?_⟩
  have w : Ok h := ⟨hh, hl, (le_max_right _ _).trans ((le_max_right _ _).trans hn),
    crude n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) (hostG h) h.length (isHost_of_rect hh) hl⟩
  have v := var n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) (range h.length) h hh hl
  refine (ex_mgf w (tail n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)) hθ v).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

end Intercalates.ExpMoment
