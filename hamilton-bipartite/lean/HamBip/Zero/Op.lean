module

public import HamBip.Zero.Flip

/-!
# The number of the paths from a column to a column

`Lp B t₁ t₂ = ∑ t₁^k₁ t₂^k₂ ∏ B` over the sets of arcs without cycle (it is `Lac (Om B t₁ t₂)`), `AL` is the same sum with the factor
`a(E)`, the number of the paths from a column to a column.

* `op_identity`: `(t₁ - t₂) AL = (t₁ - t₂) n L - (t₁ K₁ - t₂ K₂)`, `K_i = t_i ∂_i L`;
* `logder`, `exists_log`: a polynomial of degree at most `n` without zero in a disc;
* `AL_ne_zero`: `AL ≠ 0` on a smaller disc, by the maximum principle.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Polynomial
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt Ad side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

/-! ## Polynomials without zeros -/

/-- The logarithmic derivative. -/
theorem logder {p : ℂ[X]} {n : ℕ} (hd : p.natDegree ≤ n) {R : ℝ} (h0 : ∀ z : ℂ, ‖z‖ ≤ R → p.eval z ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    ‖z * p.derivative.eval z‖ ≤ n * ‖z‖ / (R - ‖z‖) * ‖p.eval z‖ := by
  have hz0 := h0 z hz.le
  have h1 := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz0
  have R0 : 0 < R - ‖z‖ := by linarith
  have h2 : ‖p.derivative.eval z / p.eval z‖ ≤ n / (R - ‖z‖) := by
    rw [h1]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have h3 : ∀ x ∈ (p.roots.map (norm ∘ fun w => 1 / (z - w))), x ≤ 1 / (R - ‖z‖) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      have hw0 : p.eval w = 0 := (mem_roots'.1 hw).2
      have hwR : R < ‖w‖ := by
        by_contra q; exact h0 w (not_lt.1 q) hw0
      rw [Function.comp_apply, norm_div, norm_one]
      refine one_div_le_one_div_of_le R0 ?_
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this; linarith
    refine (Multiset.sum_le_card_nsmul _ _ h3).trans ?_
    rw [Multiset.card_map, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ R0.le
    exact_mod_cast (card_roots' p).trans hd
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)] at h2
  rw [norm_mul]
  calc ‖z‖ * ‖p.derivative.eval z‖ ≤ ‖z‖ * (n / (R - ‖z‖) * ‖p.eval z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- The logarithm on a small disc. -/
theorem exists_log {p : ℂ[X]} {n : ℕ} (hd : p.natDegree ≤ n) {R K : ℝ} (hK : 2 ≤ K) (hR : 0 < R)
    (h0 : ∀ z : ℂ, ‖z‖ ≤ K * R → p.eval z ≠ 0) : ∃ F : ℂ → ℂ, ∀ z : ℂ, ‖z‖ ≤ R →
      DifferentiableAt ℂ F z ∧ p.eval z = p.eval 0 * Complex.exp (F z) ∧ ‖F z‖ ≤ 2 / K * n := by
  have K0 : 0 < K := by linarith
  have big : ∀ w ∈ p.roots, K * R < ‖w‖ := fun w hw => by
    by_contra q; exact h0 w (not_lt.1 q) (mem_roots'.1 hw).2
  have gen : ∀ s : Multiset ℂ, (∀ w ∈ s, K * R < ‖w‖) → ∃ F : ℂ → ℂ, ∀ z : ℂ, ‖z‖ ≤ R →
      DifferentiableAt ℂ F z ∧ (s.map fun w => z - w).prod = (s.map fun w => 0 - w).prod * Complex.exp (F z) ∧ ‖F z‖ ≤ 2 / K * Multiset.card s := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; exact ⟨fun _ => 0, fun z _ => ⟨differentiableAt_const _, by simp, by simp⟩⟩
    | cons w s ih =>
      intro hs
      obtain ⟨F, hF⟩ := ih fun u hu => hs u (Multiset.mem_cons_of_mem hu)
      have hw := hs w (Multiset.mem_cons_self w s)
      have wpos : 0 < ‖w‖ := lt_trans (by positivity) hw
      have w0 : w ≠ 0 := norm_pos_iff.1 wpos
      refine ⟨fun z => Complex.log (1 + -(z / w)) + F z, fun z hz => ?_⟩
      obtain ⟨f1, f2, f3⟩ := hF z hz
      have hu : ‖-(z / w)‖ ≤ 1 / K := by
        rw [norm_neg, norm_div, div_le_div_iff₀ wpos K0]; nlinarith
      have hK2 : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
      have sl : 1 + -(z / w) ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · refine DifferentiableAt.add ?_ f1
        exact DifferentiableAt.clog ((differentiableAt_const _).add ((differentiableAt_id.div_const w).neg)) sl
      · rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, f2, Complex.exp_add,
          Complex.exp_log (Complex.slitPlane_ne_zero sl)]
        field_simp
        ring
      · have h1 : ‖Complex.log (1 + -(z / w))‖ ≤ 2 / K := by
          refine (Complex.norm_log_one_add_half_le_self (hu.trans hK2)).trans ?_
          have : 2 / K = 2 * (1 / K) := by ring
          rw [this]; linarith [norm_nonneg (-(z / w)), show (0 : ℝ) < 1 / K by positivity]
        refine (norm_add_le _ _).trans ((add_le_add h1 f3).trans (le_of_eq ?_))
        rw [Multiset.card_cons]; push_cast; ring
  obtain ⟨F, hF⟩ := gen p.roots big
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hF z hz
  have ev := (IsAlgClosed.splits p).eval_eq_prod_roots
  refine ⟨f1, ?_, f3.trans ?_⟩
  · rw [ev z, ev 0, f2]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (card_roots' p).trans hd

/-! ## The sums over the arcs -/

section sums
variable {n : ℕ}

/-- The sets of arcs without cycle between the two sides. -/
def Ac (n : ℕ) : Finset (Finset (Fin (n + n) × Fin (n + n))) := acArcs.filter Bi

theorem mem_Ac {E : Finset (Fin (n + n) × Fin (n + n))} : E ∈ Ac n ↔ E ∈ acArcs ∧ Bi E := mem_filter

/-- The product of the entries. -/
def pB (B : Fin n → Fin n → ℝ) (E : Finset (Fin (n + n) × Fin (n + n))) : ℂ := ∏ q ∈ E, ((Ad B q.1 q.2 : ℝ) : ℂ)

def k1 (E : Finset (Fin (n + n) × Fin (n + n))) : ℕ := (E1 E).card
def k2 (E : Finset (Fin (n + n) × Fin (n + n))) : ℕ := (E2 E).card

/-- The number of the paths from a column to a column. -/
def aa (E : Finset (Fin (n + n) × Fin (n + n))) : ℂ := (o1 E).card - (sc E).card

def Lp (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ) : ℂ := ∑ E ∈ Ac n, t₁ ^ k1 E * t₂ ^ k2 E * pB B E
def AL (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ) : ℂ := ∑ E ∈ Ac n, aa E * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E)
def K1 (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ) : ℂ := ∑ E ∈ Ac n, (k1 E : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E)
def K2 (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ) : ℂ := ∑ E ∈ Ac n, (k2 E : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E)

variable (B : Fin n → Fin n → ℝ) (t₁ t₂ : ℂ)

theorem Ad_same (u v : Fin (n + n)) (h : ¬((∃ c s, (u, v) = (lft c, rgt s)) ∨ ∃ s c, (u, v) = (rgt s, lft c))) : Ad B u v = 0 := by
  rcases side u with ⟨c, rfl⟩ | ⟨s, rfl⟩ <;> rcases side v with ⟨c', rfl⟩ | ⟨s', rfl⟩
  · simp
  · exact absurd (.inl ⟨c, s', rfl⟩) h
  · exact absurd (.inr ⟨s, c', rfl⟩) h
  · simp

theorem pB_zero {E : Finset (Fin (n + n) × Fin (n + n))} (h : ¬Bi E) : pB B E = 0 := by
  unfold Bi at h
  push Not at h
  obtain ⟨q, hq, h1, h2⟩ := h
  refine prod_eq_zero hq ?_
  rw [Ad_same B q.1 q.2 fun z => ?_, Complex.ofReal_zero]
  rcases z with ⟨c, s, e⟩ | ⟨s, c, e⟩
  exacts [h1 c s e, h2 s c e]

theorem prod_col {E : Finset (Fin (n + n) × Fin (n + n))} : ∏ q ∈ E, col t₁ t₂ q.1 = t₁ ^ k1 E * t₂ ^ k2 E := by
  have e : ∀ q : Fin (n + n) × Fin (n + n), col t₁ t₂ q.1 = if ∃ c, q.1 = lft c then t₁ else t₂ := by
    intro q
    rcases side q.1 with ⟨c, h⟩ | ⟨s, h⟩
    · rw [if_pos ⟨c, h⟩, h, col_l]
    · rw [if_neg fun ⟨c, h'⟩ => lft_ne_rgt c s (h'.symm.trans h), h, col_r]
  have e2 : (E.filter fun q => ¬∃ c, q.1 = lft c) = E2 E := by
    unfold E2
    refine filter_congr fun q _ => ⟨fun h => (side q.1).resolve_left h, fun ⟨s, h⟩ ⟨c, h'⟩ => lft_ne_rgt c s (h'.symm.trans h)⟩
  rw [prod_congr rfl fun q _ => e q, prod_ite, prod_const, prod_const, e2]
  rfl

theorem wt_eq (E : Finset (Fin (n + n) × Fin (n + n))) :
    ∏ q ∈ E, col t₁ t₂ q.1 * ((Ad B q.1 q.2 : ℝ) : ℂ) = t₁ ^ k1 E * t₂ ^ k2 E * pB B E := by
  rw [prod_mul_distrib, prod_col]; rfl

/-- `Lp` is the two-coloured polynomial of lot D1. -/
theorem Lp_eq : Lac (Om B t₁ t₂) = Lp B t₁ t₂ := by
  unfold Lac Lp Ac
  rw [sum_filter]
  refine sum_congr rfl fun E _ => ?_
  have e : ∏ q ∈ E, Om B t₁ t₂ q.1 q.2 = ∏ q ∈ E, col t₁ t₂ q.1 * ((Ad B q.1 q.2 : ℝ) : ℂ) := rfl
  rw [e, wt_eq]
  split_ifs with h
  · rfl
  · rw [pB_zero B h, mul_zero]

/-- From a symbol to a column. -/
def Psc (b a : Fin (n + n)) : Prop := (∃ s, b = rgt s) ∧ ∃ c, a = lft c

/-- **One path reversed.** -/
theorem flip_eq : t₁ * ∑ E ∈ Ac n, ((sc E).card : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) =
    t₂ * ∑ E ∈ Ac n, ((cs E).card : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
  have h := flip (col t₁ t₂) (fun u v => ((Ad B u v : ℝ) : ℂ)) (fun u v => by rw [LatinSeq.ZeroFree.Ad_symm]) Psc
  have toAc : ∀ f : Finset (Fin (n + n) × Fin (n + n)) → ℂ, (∑ E ∈ (acArcs : Finset (Finset (Fin (n + n) × Fin (n + n)))),
      f E * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E)) = ∑ E ∈ Ac n, f E * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
    intro f
    unfold Ac; rw [sum_filter]
    refine sum_congr rfl fun E _ => ?_
    split_ifs with q
    · rfl
    · rw [pB_zero B q]; ring
  have s1 : ∀ E : Finset (Fin (n + n) × Fin (n + n)), ∑ b ∈ (starts E).filter (fun b => Psc b (en E b)),
      col t₁ t₂ (en E b) * ∏ q ∈ E, col t₁ t₂ q.1 * ((Ad B q.1 q.2 : ℝ) : ℂ) = (t₁ * (sc E).card) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
    intro E
    rw [wt_eq, ← sum_mul]
    congr 1
    rw [sum_congr rfl fun b hb => by obtain ⟨c, hc⟩ := (mem_filter.1 hb).2.2; rw [hc, col_l], sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    symm
    refine card_bij (fun s _ => rgt s) (fun s hs => ?_) (fun _ _ _ _ e => rgt_inj e) fun b hb => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_starts.2 (mem_i1.1 h1), ⟨s, rfl⟩, h2⟩
    · obtain ⟨h1, ⟨s, rfl⟩, h2⟩ := mem_filter.1 hb
      exact ⟨s, mem_filter.2 ⟨mem_i1.2 (mem_starts.1 h1), h2⟩, rfl⟩
  have s2 : ∀ E : Finset (Fin (n + n) × Fin (n + n)), ∑ b ∈ (starts E).filter (fun b => Psc (en E b) b),
      col t₁ t₂ (en E b) * ∏ q ∈ E, col t₁ t₂ q.1 * ((Ad B q.1 q.2 : ℝ) : ℂ) = (t₂ * (cs E).card) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
    intro E
    rw [wt_eq, ← sum_mul]
    congr 1
    rw [sum_congr rfl fun b hb => by obtain ⟨c, hc⟩ := (mem_filter.1 hb).2.1; rw [hc, col_r], sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    symm
    refine card_bij (fun s _ => lft s) (fun s hs => ?_) (fun _ _ _ _ e => lft_inj e) fun b hb => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_starts.2 (mem_i2.1 h1), h2, ⟨s, rfl⟩⟩
    · obtain ⟨h1, h2, ⟨s, rfl⟩⟩ := mem_filter.1 hb
      exact ⟨s, mem_filter.2 ⟨mem_i2.2 (mem_starts.1 h1), h2⟩, rfl⟩
  rw [sum_congr rfl fun E _ => s1 E, sum_congr rfl fun E _ => s2 E, toAc fun E => t₁ * (sc E).card, toAc fun E => t₂ * (cs E).card] at h
  rw [mul_sum, mul_sum]
  refine Eq.trans (sum_congr rfl fun E _ => by ring) (h.trans (sum_congr rfl fun E _ => by ring))

/-- **The identity for the factor `a`.** -/
theorem op_identity : (t₁ - t₂) * AL B t₁ t₂ = (t₁ - t₂) * n * Lp B t₁ t₂ - (t₁ * K1 B t₁ t₂ - t₂ * K2 B t₁ t₂) := by
  have h := flip_eq B t₁ t₂
  have e1 : ∀ E ∈ Ac n, aa E = n - k1 E - (sc E).card ∧ aa E = n - k2 E - (cs E).card := by
    intro E hE
    obtain ⟨h1, h2⟩ := mem_Ac.1 hE
    have p := (mem_acArcs.1 h1).1
    have c1 : ((o1 E).card : ℂ) + k1 E = n := by exact_mod_cast card_o1 h2 p
    have c2 : ((o2 E).card : ℂ) + k2 E = n := by exact_mod_cast card_o2 h2 p
    have c3 : ((o1 E).card : ℂ) + (cs E).card = (o2 E).card + (sc E).card := by exact_mod_cast balance h1 h2
    unfold aa
    exact ⟨by linear_combination c1, by linear_combination c2 + c3⟩
  have f1 : t₁ * AL B t₁ t₂ = t₁ * n * Lp B t₁ t₂ - t₁ * K1 B t₁ t₂ - t₁ * ∑ E ∈ Ac n, ((sc E).card : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
    unfold AL Lp K1
    rw [mul_assoc, mul_sum (s := Ac n) (a := (n : ℂ)), ← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun E hE => by rw [(e1 E hE).1]; ring
  have f2 : t₂ * AL B t₁ t₂ = t₂ * n * Lp B t₁ t₂ - t₂ * K2 B t₁ t₂ - t₂ * ∑ E ∈ Ac n, ((cs E).card : ℂ) * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
    unfold AL Lp K2
    rw [mul_assoc, mul_sum (s := Ac n) (a := (n : ℂ)), ← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun E hE => by rw [(e1 E hE).2]; ring
  linear_combination f1 - f2 - h

/-! ## No zero -/

theorem k1_le {E : Finset (Fin (n + n) × Fin (n + n))} (hE : E ∈ Ac n) : k1 E ≤ n := by
  obtain ⟨h1, h2⟩ := mem_Ac.1 hE
  have := card_o1 h2 (mem_acArcs.1 h1).1
  unfold k1; omega

theorem k2_le {E : Finset (Fin (n + n) × Fin (n + n))} (hE : E ∈ Ac n) : k2 E ≤ n := by
  obtain ⟨h1, h2⟩ := mem_Ac.1 hE
  have := card_o2 h2 (mem_acArcs.1 h1).1
  unfold k2; omega

/-- A sum of monomials. -/
theorem mono_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ) (hk : ∀ i ∈ s, k i ≤ n) : ∃ p : ℂ[X], p.natDegree ≤ n ∧
    (∀ z, p.eval z = ∑ i ∈ s, c i * z ^ k i) ∧ ∀ z, z * p.derivative.eval z = ∑ i ∈ s, (k i : ℂ) * (c i * z ^ k i) := by
  refine ⟨∑ i ∈ s, C (c i) * X ^ k i, natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (hk i hi), fun z => ?_, fun z => ?_⟩
  · simp [eval_finsetSum]
  · rw [derivative_sum, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [derivative_C_mul_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rcases Nat.eq_zero_or_pos (k i) with h | h
    · rw [h]; simp
    · have : z ^ k i = z ^ (k i - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel h]
      rw [this]; ring

theorem K1_le {R : ℝ} (h0 : ∀ z : ℂ, ‖z‖ ≤ R → Lp B z t₂ ≠ 0) (h : ‖t₁‖ < R) :
    ‖K1 B t₁ t₂‖ ≤ n * ‖t₁‖ / (R - ‖t₁‖) * ‖Lp B t₁ t₂‖ := by
  obtain ⟨p, hd, h1, h2⟩ := mono_sum (n := n) (Ac n) (fun E => t₂ ^ k2 E * pB B E) k1 fun E hE => k1_le hE
  have e1 : ∀ z, p.eval z = Lp B z t₂ := fun z => by rw [h1]; exact sum_congr rfl fun E _ => by ring
  have e2 : t₁ * p.derivative.eval t₁ = K1 B t₁ t₂ := by rw [h2]; exact sum_congr rfl fun E _ => by ring
  have := logder hd (fun z hz => by rw [e1]; exact h0 z hz) h
  rwa [e1, e2] at this

theorem K2_le {R : ℝ} (h0 : ∀ z : ℂ, ‖z‖ ≤ R → Lp B t₁ z ≠ 0) (h : ‖t₂‖ < R) :
    ‖K2 B t₁ t₂‖ ≤ n * ‖t₂‖ / (R - ‖t₂‖) * ‖Lp B t₁ t₂‖ := by
  obtain ⟨p, hd, h1, h2⟩ := mono_sum (n := n) (Ac n) (fun E => t₁ ^ k1 E * pB B E) k2 fun E hE => k2_le hE
  have e1 : ∀ z, p.eval z = Lp B t₁ z := fun z => by rw [h1]; exact sum_congr rfl fun E _ => by ring
  have e2 : t₂ * p.derivative.eval t₂ = K2 B t₁ t₂ := by rw [h2]; exact sum_congr rfl fun E _ => by ring
  have := logder hd (fun z hz => by rw [e1]; exact h0 z hz) h
  rwa [e1, e2] at this

/-- **`AL` has no zero.** -/
theorem AL_ne_zero (hn : 0 < n) {r : ℝ} (hr : 0 < r) (h0 : ∀ z w : ℂ, ‖z‖ ≤ 100 * r → ‖w‖ ≤ 100 * r → Lp B z w ≠ 0)
    (h1 : ‖t₁‖ ≤ r) (h2 : ‖t₂‖ ≤ r) : AL B t₁ t₂ ≠ 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have nC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set g : ℂ → ℂ := fun z => AL B z t₂ / (n * Lp B z t₂) - 1 with hg
  have nz : ∀ z : ℂ, ‖z‖ ≤ 2 * r → (n : ℂ) * Lp B z t₂ ≠ 0 := fun z hz => mul_ne_zero nC (h0 z t₂ (by linarith) (by linarith))
  have dif : ∀ z : ℂ, ‖z‖ ≤ 2 * r → DifferentiableAt ℂ g z := by
    intro z hz
    have d1 : DifferentiableAt ℂ (fun z => AL B z t₂) z := by unfold AL; fun_prop
    have d2 : DifferentiableAt ℂ (fun z => (n : ℂ) * Lp B z t₂) z := by unfold Lp; fun_prop
    exact (d1.div d2 (nz z hz)).sub_const 1
  -- on the circle of radius `2 r`
  have bd : ∀ z : ℂ, ‖z‖ = 2 * r → ‖g z‖ ≤ 1 / 2 := by
    intro z hz
    have z2 : r ≤ ‖z - t₂‖ := by have := norm_sub_norm_le z t₂; linarith
    have ne : z - t₂ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hL := norm_pos_iff.2 (h0 z t₂ (by linarith) (by linarith))
    set l := ‖Lp B z t₂‖ with hl
    have a1 := K1_le B z t₂ (R := 100 * r) (fun w hw => h0 w t₂ hw (by linarith)) (by linarith)
    have a2 := K2_le B z t₂ (R := 100 * r) (fun w hw => h0 z w (by linarith) hw) (by linarith)
    rw [← hl] at a1 a2
    have b1 : ‖K1 B z t₂‖ ≤ n * l / 49 := by
      refine a1.trans (le_of_eq ?_)
      rw [hz]; field_simp; ring
    have b2 : ‖K2 B z t₂‖ ≤ n * l / 99 := by
      refine a2.trans ?_
      have : (n : ℝ) * ‖t₂‖ / (100 * r - ‖t₂‖) ≤ n / 99 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      calc (n : ℝ) * ‖t₂‖ / (100 * r - ‖t₂‖) * l ≤ n / 99 * l := mul_le_mul_of_nonneg_right this hL.le
        _ = _ := by ring
    have e : g z = -(z * K1 B z t₂ - t₂ * K2 B z t₂) / ((z - t₂) * (n * Lp B z t₂)) := by
      have := op_identity B z t₂
      rw [hg]
      dsimp only
      rw [div_sub_one (nz z (by linarith)), div_eq_div_iff (nz z (by linarith)) (mul_ne_zero ne (nz z (by linarith)))]
      linear_combination (n * Lp B z t₂) * this
    rw [e, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_natCast, ← hl, div_le_iff₀ (by positivity)]
    have c1 : ‖z * K1 B z t₂ - t₂ * K2 B z t₂‖ ≤ 2 * r * (n * l / 49) + r * (n * l / 99) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hz]
      exact add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) (mul_le_mul h2 b2 (norm_nonneg _) hr.le)
    have c2 : r * (n * l) ≤ ‖z - t₂‖ * (n * l) := mul_le_mul_of_nonneg_right z2 (by positivity)
    have c3 : 0 ≤ r * (n * l) := by positivity
    linarith
  have r2 : (2 * r) ≠ 0 := by positivity
  have small : ‖g t₁‖ ≤ 1 / 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) (2 * r)) Metric.isBounded_ball ?_ (fun z hz => ?_) ?_
    · refine DifferentiableOn.diffContOnCl fun z hz => (dif z ?_).differentiableWithinAt
      rw [closure_ball _ r2, Metric.mem_closedBall, dist_zero_right] at hz; exact hz
    · rw [frontier_ball _ r2, mem_sphere_zero_iff_norm] at hz; exact bd z hz
    · exact subset_closure (by rw [mem_ball_zero_iff]; linarith)
  intro h
  rw [hg] at small
  dsimp only at small
  rw [h, zero_div, zero_sub, norm_neg, norm_one] at small
  norm_num at small

end sums

end

end HamBip.Zero
