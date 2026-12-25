module

public import BoundedDegree.Local.Motifs.Count
public import BoundedDegree.Local.Cleaning.Main

@[expose] public section

/-!
# Operator norm of the centred adjacency matrix (Lemma II.8(b)) and the long-path term of Lemma II.4
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- The centred adjacency matrix, with zero diagonal. -/
def Ym (p : ℝ) (A : SimpleGraph (Fin N)) (u w : Fin N) : ℝ := if u = w then 0 else adjI A u w - p

/-- The bilinear form of `Ym` is bounded by `θ`. -/
def GoodN (p θ : ℝ) (A : SimpleGraph (Fin N)) : Prop :=
  ∀ x y : Fin N → ℝ, |∑ u, ∑ w, x u * Ym p A u w * y w| ≤ θ * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ w, y w ^ 2)

lemma abs_Ym_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : SimpleGraph (Fin N)) (u w : Fin N) : |Ym p A u w| ≤ 1 := by
  unfold Ym
  have := adjI_nonneg A u w
  have := adjI_le A u w
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith

lemma sqrt_le_of_abs_le (x : Fin N → ℝ) (hx : ∀ i, |x i| ≤ 1) : Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt N := by
  refine Real.sqrt_le_sqrt ?_
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hx i)

lemma GoodN.bounded {p θ : ℝ} {A : SimpleGraph (Fin N)} (h : GoodN p θ A) (hθ : 0 ≤ θ) (x y : Fin N → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) : |∑ u, ∑ w, x u * Ym p A u w * y w| ≤ θ * N := by
  refine (h x y).trans ?_
  have e : θ * (N : ℝ) = θ * Real.sqrt N * Real.sqrt N := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_of_abs_le x hx) hθ) (sqrt_le_of_abs_le y hy)
    (Real.sqrt_nonneg _) (mul_nonneg hθ (Real.sqrt_nonneg _))

/-- The deviation of an edge count from its value in the binomial graph. -/
def DevUV (p θ : ℝ) (A : SimpleGraph (Fin N)) : Prop :=
  ∀ U V : Finset (Fin N), |(eUV A U V : ℝ) - p * (U.card * V.card - (U ∩ V).card)| ≤ θ * Real.sqrt (U.card * V.card)

/-- From edge counts to the norm. -/
lemma good_of_dev (hN : 2 ≤ N) (hk : 1 ≤ k) (hk2 : 2 * k ≤ N - 1) {θ : ℝ} (hθ : 0 ≤ θ) {A : SimpleGraph (Fin N)}
    (h : DevUV ((k : ℝ) / ((N - 1 : ℕ) : ℝ)) θ A) :
    GoodN ((k : ℝ) / ((N - 1 : ℕ) : ℝ)) (4 * (θ + 2) * (1 + Real.log N) + 2) A := by
  set p : ℝ := (k : ℝ) / ((N - 1 : ℕ) : ℝ) with hp
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have N1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have N10 : (0 : ℝ) < N - 1 := by linarith
  have N0 : (0 : ℝ) < N := by linarith
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have p2 : p ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ (by rw [N1]; exact N10)]
    have : (2 : ℝ) * k ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hk2
    linarith
  set δ : ℝ := (k : ℝ) / N - p with hδ
  have δb : |δ| ≤ 1 / N := by
    have kN : (k : ℝ) ≤ N - 1 := by rw [← N1]; exact_mod_cast (by omega : k ≤ N - 1)
    have e : δ = -(k / (N * (N - 1))) := by
      rw [hδ, hp, N1]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) N0, one_mul]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right kN N0.le) (by ring)
  have pairs : ∀ U ⊆ (univ : Finset (Fin N)), ∀ V ⊆ (univ : Finset (Fin N)),
      |BUV A k U V| ≤ (θ + 2) / k * Real.sqrt (U.card * V.card) := by
    intro U _ V _
    set s : ℝ := Real.sqrt (U.card * V.card) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have uv0 : (0 : ℝ) ≤ U.card * V.card := by positivity
    have ss : s * s = U.card * V.card := Real.mul_self_sqrt uv0
    have uN : (U.card : ℝ) ≤ N := by
      exact_mod_cast (card_le_univ U).trans (le_of_eq (Fintype.card_fin N))
    have vN : (V.card : ℝ) ≤ N := by
      exact_mod_cast (card_le_univ V).trans (le_of_eq (Fintype.card_fin N))
    have sN : s ≤ N := by
      rw [hs, Real.sqrt_le_left N0.le, sq]
      exact mul_le_mul uN vN (Nat.cast_nonneg _) N0.le
    have cap : ((U ∩ V).card : ℝ) ≤ s := by
      rw [hs]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul (by exact_mod_cast card_le_card inter_subset_left)
        (by exact_mod_cast card_le_card inter_subset_right) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have eB : (k : ℝ) * BUV A k U V = eUV A U V - k * (U.card * V.card) / N := by
      have : ∀ u ∈ U, ∑ v ∈ V, Bm A k u v = (rS A V u : ℝ) / k - V.card / N := by
        intro u _
        simp only [Bm, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, sum_boole, rS]
        ring
      rw [BUV, sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, eUV]
      push_cast
      field_simp
    have key : |(k : ℝ) * BUV A k U V| ≤ (θ + 2) * s := by
      have e : (k : ℝ) * BUV A k U V = ((eUV A U V : ℝ) - p * (U.card * V.card - (U ∩ V).card))
          + (-(δ * (U.card * V.card)) - p * (U ∩ V).card) := by
        rw [eB, hδ]; ring
      have t1 : |δ * (U.card * V.card)| ≤ s := by
        rw [abs_mul, abs_of_nonneg uv0]
        refine (mul_le_mul_of_nonneg_right δb uv0).trans ?_
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ N0, ← ss]
        exact mul_le_mul_of_nonneg_left sN s0
      have t2 : |p * ((U ∩ V).card : ℝ)| ≤ s := by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans cap
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := h U V
      rw [← hs] at this
      have := (abs_sub (-(δ * (U.card * V.card))) (p * (U ∩ V).card)).trans
        (add_le_add (le_of_eq (abs_neg _)) le_rfl)
      linarith
    rw [abs_mul, abs_of_pos k0] at key
    rw [div_mul_eq_mul_div, le_div_iff₀ k0]
    linarith
  have nl := normLe_of_pairs A (j := k) univ (by omega) (θ := (θ + 2) / k) (by positivity) pairs
  intro x y
  have split : ∀ u w, x u * Ym p A u w * y w
      = k * (x u * Bm A k u w * y w) + δ * (x u * y w) + p * (if u = w then x u * y w else 0) := by
    intro u w
    by_cases c : u = w
    · subst c
      simp only [Ym, if_true, Bm, SimpleGraph.irrefl, if_false, zero_div, zero_sub, hδ]
      field_simp
      ring
    · simp only [Ym, if_neg c, Bm, adjI, hδ]
      split_ifs <;> (field_simp; ring)
  have e : ∑ u, ∑ w, x u * Ym p A u w * y w
      = k * (∑ u, ∑ w, x u * Bm A k u w * y w) + δ * ((∑ u, x u) * ∑ w, y w) + p * ∑ u, x u * y u := by
    simp only [split, sum_add_distrib]
    simp only [← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, if_true]
  set nx := Real.sqrt (∑ u, x u ^ 2) with hnx
  set ny := Real.sqrt (∑ w, y w ^ 2) with hny
  have nx0 : 0 ≤ nx := Real.sqrt_nonneg _
  have ny0 : 0 ≤ ny := Real.sqrt_nonneg _
  have L1 : ∀ f : Fin N → ℝ, |∑ u, f u| ≤ Real.sqrt N * Real.sqrt (∑ u, f u ^ 2) := by
    intro f
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.abs_le_sqrt ?_
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
    simpa using this
  have t2 : |δ * ((∑ u, x u) * ∑ w, y w)| ≤ nx * ny := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul (L1 x) (L1 y) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) nx0)
    refine (mul_le_mul δb this (by positivity) (by positivity)).trans (le_of_eq ?_)
    have s : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc 1 / (N : ℝ) * (Real.sqrt N * nx * (Real.sqrt N * ny))
        = 1 / (N : ℝ) * (Real.sqrt N * Real.sqrt N) * (nx * ny) := by ring
      _ = nx * ny := by rw [s, one_div_mul_cancel N0.ne', one_mul]
  have t3 : |p * ∑ u, x u * y u| ≤ nx * ny := by
    rw [abs_mul, abs_of_nonneg p0]
    have cs : |∑ u, x u * y u| ≤ nx * ny := by
      rw [hnx, hny, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq univ x y)
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans cs
  have t1 : |(k : ℝ) * ∑ u, ∑ w, x u * Bm A k u w * y w| ≤ 4 * (θ + 2) * (1 + Real.log N) * (nx * ny) := by
    rw [abs_mul, abs_of_pos k0]
    refine (mul_le_mul_of_nonneg_left (nl x y) k0.le).trans (le_of_eq ?_)
    rw [← hnx, ← hny]
    field_simp
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have : (4 * (θ + 2) * (1 + Real.log N) + 2) * nx * ny
      = 4 * (θ + 2) * (1 + Real.log N) * (nx * ny) + nx * ny + nx * ny := by ring
  rw [this]
  linarith

/-- The binomial graph violates `DevUV` with exponentially small probability. -/
lemma dev_tail (hN : 2 ≤ N) {p θ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hθ : 0 ≤ θ) :
    Gnp N p (fun E => ¬DevUV p θ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))))
      ≤ 4 ^ N * (2 * Real.exp (-(θ ^ 2 / 8))) := by
  set w : Finset (Sym2 (Fin N)) → ℝ := fun E => p ^ E.card * (1 - p) ^ ((Ed N).card - E.card) with hw
  have w0 : ∀ E, 0 ≤ w E := fun E => mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)
  set bad : Finset (Fin N) × Finset (Fin N) → Finset (Sym2 (Fin N)) → Prop := fun q E =>
    θ * Real.sqrt (q.1.card * q.2.card) < |(eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) q.1 q.2 : ℝ)
      - p * (q.1.card * q.2.card - (q.1 ∩ q.2).card)| with hbad
  have one : ∀ q : Finset (Fin N) × Finset (Fin N),
      ∑ E ∈ (Ed N).powerset.filter (bad q), w E ≤ 2 * Real.exp (-(θ ^ 2 / 8)) := by
    intro q
    obtain ⟨U, V⟩ := q
    set s : ℝ := Real.sqrt (U.card * V.card) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have uv0 : (0 : ℝ) ≤ U.card * V.card := by positivity
    have ss : s * s = U.card * V.card := Real.mul_self_sqrt uv0
    have sc := sum_cUV (N := N) U V
    push_cast at sc
    have capuv : ((U ∩ V).card : ℝ) ≤ U.card * V.card := by
      have h1 : (0 : ℝ) ≤ ∑ e ∈ Ed N, (cUV U V e : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    by_cases small : s ≤ θ
    · rw [sum_eq_zero fun E hE => ?_]
      · positivity
      exfalso
      rw [mem_filter, mem_powerset] at hE
      have h2 := hE.2
      rw [hbad] at h2
      dsimp only at h2
      have e1 : (eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V : ℝ) = ∑ e ∈ E, (cUV U V e : ℝ) := by
        exact_mod_cast eUV_fromEdgeSet hE.1 U V
      have le1 : (∑ e ∈ E, (cUV U V e : ℝ)) ≤ ∑ e ∈ Ed N, (cUV U V e : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hE.1 fun _ _ _ => Nat.cast_nonneg _
      have e0 : (0 : ℝ) ≤ ∑ e ∈ E, (cUV U V e : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have m0 : (0 : ℝ) ≤ U.card * V.card - (U ∩ V).card := by linarith
      have pm : p * (U.card * V.card - (U ∩ V).card) ≤ U.card * V.card - (U ∩ V).card :=
        mul_le_of_le_one_left m0 (by linarith)
      have pm0 := mul_nonneg hp m0
      have : |(∑ e ∈ E, (cUV U V e : ℝ)) - p * (U.card * V.card - (U ∩ V).card)| ≤ U.card * V.card := by
        rw [abs_le]
        have : (0 : ℝ) ≤ (U ∩ V).card := Nat.cast_nonneg _
        constructor <;> linarith
      rw [e1] at h2
      have h3 : θ * s < s * s := by rw [ss]; exact h2.trans_le this
      exact absurd (mul_le_mul_of_nonneg_right small s0) (not_le.2 (by linarith))
    · have sθ : θ < s := not_le.1 small
      have s1 : 0 < s := hθ.trans_lt sθ
      set t : ℝ := θ / (4 * s) with ht
      have t0 : 0 ≤ t := by rw [ht]; positivity
      have t2 : t ≤ 1 / 2 := by
        rw [ht, div_le_iff₀ (by positivity)]; linarith
      have h := binom_tail (Ed N) (p := p) (t := t) (lam := θ * s) hp (by linarith)
        (fun e => (cUV U V e : ℝ)) (fun _ => Nat.cast_nonneg _) (fun e => by exact_mod_cast cUV_le U V e) t0 t2
      have sub : (Ed N).powerset.filter (bad (U, V)) ⊆ (Ed N).powerset.filter (fun E : Finset (Sym2 (Fin N)) =>
          θ * s ≤ |∑ e ∈ E, (cUV U V e : ℝ) - p * ∑ e ∈ Ed N, (cUV U V e : ℝ)|) := by
        intro E hE
        rw [mem_filter, mem_powerset] at hE ⊢
        refine ⟨hE.1, ?_⟩
        have h2 := hE.2
        rw [hbad] at h2
        dsimp only at h2
        have e1 : (eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V : ℝ) = ∑ e ∈ E, (cUV U V e : ℝ) := by
          exact_mod_cast eUV_fromEdgeSet hE.1 U V
        rw [e1, ← sc] at h2
        exact h2.le
      refine (sum_le_sum_of_subset_of_nonneg sub fun E _ _ => w0 E).trans (h.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      have sq2 : ∑ e ∈ Ed N, (cUV U V e : ℝ) ^ 2 ≤ 2 * (s * s) := by
        have h1 : ∑ e ∈ Ed N, (cUV U V e : ℝ) ^ 2 ≤ ∑ e ∈ Ed N, 2 * (cUV U V e : ℝ) := by
          refine sum_le_sum fun e _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cUV_le U V e) (Nat.cast_nonneg _)
        rw [← mul_sum, sc] at h1
        have : (0 : ℝ) ≤ (U ∩ V).card := Nat.cast_nonneg _
        linarith
      have a1 : t * (θ * s) = θ ^ 2 / 4 := by
        rw [ht]; field_simp
      have a2 : t ^ 2 * p * ∑ e ∈ Ed N, (cUV U V e : ℝ) ^ 2 ≤ θ ^ 2 / 16 := by
        refine (mul_le_mul_of_nonneg_left sq2 (mul_nonneg (sq_nonneg _) hp)).trans ?_
        have e : t ^ 2 * p * (2 * (s * s)) = θ ^ 2 * p / 8 := by
          rw [ht]; field_simp; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hp1 (sq_nonneg θ)
        linarith
      have := sq_nonneg θ
      rw [a1]
      linarith
  have union : (Ed N).powerset.filter (fun E : Finset (Sym2 (Fin N)) => ¬DevUV p θ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))))
      ⊆ (univ : Finset (Finset (Fin N) × Finset (Fin N))).biUnion fun q => (Ed N).powerset.filter (bad q) := by
    intro E hE
    rw [mem_filter] at hE
    have h := hE.2
    simp only [DevUV, not_forall, not_le] at h
    obtain ⟨U, V, h⟩ := h
    exact mem_biUnion.2 ⟨(U, V), mem_univ _, mem_filter.2 ⟨hE.1, h⟩⟩
  have sb : ∀ (I : Finset (Finset (Fin N) × Finset (Fin N))),
      ∑ E ∈ I.biUnion (fun q => (Ed N).powerset.filter (bad q)), w E
        ≤ ∑ q ∈ I, ∑ E ∈ (Ed N).powerset.filter (bad q), w E := by
    intro I
    induction I using Finset.induction with
    | empty => simp
    | insert q I hq ih =>
      rw [biUnion_insert, sum_insert hq]
      have := sum_union_inter (s₁ := (Ed N).powerset.filter (bad q))
        (s₂ := I.biUnion fun q => (Ed N).powerset.filter (bad q)) (f := w)
      have n0 : 0 ≤ ∑ E ∈ (Ed N).powerset.filter (bad q) ∩ I.biUnion (fun q => (Ed N).powerset.filter (bad q)), w E :=
        sum_nonneg fun E _ => w0 E
      linarith
  unfold Gnp
  change ∑ E ∈ _, w E ≤ _
  refine le_trans (le_trans (sum_le_sum_of_subset_of_nonneg
    (t := (univ : Finset (Finset (Fin N) × Finset (Fin N))).biUnion fun q => (Ed N).powerset.filter (bad q))
    (fun E hE => union (by convert hE)) fun E _ _ => w0 E) (sb univ)) ?_
  refine (sum_le_card_nsmul _ _ _ fun q _ => one q).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  push_cast
  ring

/-- **Lemma II.8(b)** for a law with weights within `exp (±c)`. -/
lemma Ex_bad (W : Law N k) (he : Even (N * k)) {c θ : ℝ} (hθ : 0 ≤ θ)
    (hw : ∀ A ∈ regs N k, Real.exp (-c) ≤ W.w A ∧ W.w A ≤ Real.exp c) :
    W.Ex (fun A => if DevUV W.p θ A then 0 else 1)
      ≤ Real.exp (2 * c) * ((N : ℝ) ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(θ ^ 2 / 8))))) := by
  have hN := W.hN
  have hk2 := W.hk2
  obtain ⟨n, hn, hratio⟩ : ∃ n : ℕ, (∑ A ∈ regs N k, W.w A * (if DevUV W.p θ A then 0 else 1) ≤ Real.exp c * n)
      ∧ (n : ℝ) ≤ (N : ℝ) ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(θ ^ 2 / 8)))) * (regs N k).card := by
    have key : ∀ q : ℝ, q = (k : ℝ) / ((N - 1 : ℕ) : ℝ) → 0 ≤ q → q ≤ 1 / 2 →
        (((regs N k).filter fun A => ¬DevUV q θ A).card : ℝ)
          ≤ (N : ℝ) ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(θ ^ 2 / 8)))) * (regs N k).card := by
      intro q hq q0 q2
      have h := regs_le_Gnp (N := N) (j := k) (by omega) (by omega) he (fun A => ¬DevUV q θ A)
      rw [← hq] at h
      have t := dev_tail (N := N) (p := q) (by omega) q0 q2 hθ
      refine le_trans (by convert h) ?_
      refine le_trans (mul_le_mul_of_nonneg_left t (by positivity)) (le_of_eq ?_)
      ring
    refine ⟨((regs N k).filter fun A => ¬DevUV W.p θ A).card, ?_, key W.p rfl W.p_pos.le W.p_le⟩
    have e : ∑ A ∈ regs N k, W.w A * (if DevUV W.p θ A then 0 else 1)
        = ∑ A ∈ (regs N k).filter fun A => ¬DevUV W.p θ A, W.w A := by
      rw [sum_filter]
      refine sum_congr rfl fun A _ => ?_
      by_cases h : DevUV W.p θ A
      · rw [if_pos h, if_neg (not_not_intro h), mul_zero]
      · rw [if_neg h, if_pos h, mul_one]
    rw [e, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun A hA => (hw A (mem_filter.1 hA).1).2
  have den : Real.exp (-c) * (regs N k).card ≤ W.Z := by
    rw [Law.Z, mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun A hA => (hw A hA).1
  unfold Law.Ex
  rw [div_le_iff₀ W.Z_pos]
  set T := (N : ℝ) ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(θ ^ 2 / 8)))) with hT
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine hn.trans ?_
  refine (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left den (mul_nonneg (Real.exp_pos _).le T0))
  have : Real.exp c = Real.exp (2 * c) * Real.exp (-c) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-! ## The long path -/

def chain (g : Fin N → Fin N → ℝ) : List (Fin N) → ℝ
  | a :: b :: l => g a b * chain g (b :: l)
  | _ => 1

lemma prod_pathE (W : Law N k) (A : SimpleGraph (Fin N)) :
    ∀ l : List (Fin N), l.Nodup → ∏ e ∈ Law.pathE l, W.Y A e = chain (Ym W.p A) l := by
  intro l
  induction l with
  | nil => intro _; simp [Law.pathE, chain]
  | cons a l ih =>
    intro h
    cases l with
    | nil => simp [Law.pathE, chain]
    | cons b l =>
      rw [List.nodup_cons] at h
      have nm : s(a, b) ∉ Law.pathE (b :: l) := fun c => h.1 (Law.mem_of_pathE (Sym2.mem_mk_left _ _) _ c)
      have ab : a ≠ b := fun e => h.1 (by simp [e])
      rw [Law.pathE_cons, prod_insert nm, ih h.2, chain]
      congr 1
      rw [Law.Y, Ym, if_neg ab, Law.ind_mk, adjI]

lemma pathE_map (σ : Equiv.Perm (Fin N)) : ∀ l : List (Fin N),
    (Law.pathE l).image (Sym2.map σ) = Law.pathE (l.map σ) := by
  intro l
  induction l with
  | nil => simp [Law.pathE]
  | cons a l ih =>
    cases l with
    | nil => simp [Law.pathE]
    | cons b l =>
      rw [Law.pathE_cons, image_insert, ih]
      simp [Law.pathE_cons]

/-- Iterated matrix products along sets. -/
def walk (g : Fin N → Fin N → ℝ) (y : Fin N) : List (Finset (Fin N)) → Fin N → ℝ
  | [], a => g a y
  | P :: Ps, a => ∑ z ∈ P, g a z * walk g y Ps z

lemma walk_bound (g : Fin N → Fin N → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hg : ∀ x y : Fin N → ℝ, |∑ u, ∑ w, x u * g u w * y w|
      ≤ θ * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ w, y w ^ 2)) (y : Fin N) :
    ∀ (Ps : List (Finset (Fin N))) (h : Fin N → ℝ),
      |∑ a, h a * walk g y Ps a| ≤ θ ^ (Ps.length + 1) * Real.sqrt (∑ a, h a ^ 2) := by
  intro Ps
  induction Ps with
  | nil =>
    intro h
    have e : ∑ a, h a * walk g y [] a = ∑ u, ∑ w, h u * g u w * (if w = y then 1 else 0) := by
      simp [walk]
    have n1 : Real.sqrt (∑ w : Fin N, (if w = y then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp [ite_pow]
    rw [e]
    refine (hg h _).trans (le_of_eq ?_)
    rw [n1, List.length_nil, zero_add, pow_one, mul_one]
  | cons P Ps ih =>
    intro h
    set h' : Fin N → ℝ := fun z => if z ∈ P then ∑ a, h a * g a z else 0 with hh'
    have e : ∑ a, h a * walk g y (P :: Ps) a = ∑ z, h' z * walk g y Ps z := by
      simp only [walk, mul_sum]
      rw [sum_comm, hh']
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
      exact sum_congr rfl fun z _ => by rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
    have nh : Real.sqrt (∑ z, h' z ^ 2) ≤ θ * Real.sqrt (∑ a, h a ^ 2) := by
      set S := ∑ z, h' z ^ 2 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
      have eS : S = ∑ u, ∑ w, h u * g u w * h' w := by
        rw [hS, sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_mul, sq, hh']
        dsimp only
        split_ifs <;> simp
      have b := (le_abs_self _).trans (hg h h')
      rw [← eS, ← hS] at b
      set r := Real.sqrt S with hr
      have r0 : 0 ≤ r := Real.sqrt_nonneg _
      have rr : r * r = S := Real.mul_self_sqrt S0
      rcases r0.lt_or_eq with c | c
      · exact le_of_mul_le_mul_right (rr ▸ b) c
      · rw [← c]; positivity
    rw [e]
    refine (ih h').trans ?_
    refine (mul_le_mul_of_nonneg_left nh (pow_nonneg hθ _)).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ θ (Ps.length + 1)]; ring

lemma sum_chain_eq_walk (g : Fin N → Fin N → ℝ) (y : Fin N) : ∀ (n : ℕ) (P : Fin n → Finset (Fin N)) (a : Fin N),
    ∑ w ∈ Fintype.piFinset P, chain g (a :: (List.ofFn w ++ [y])) = walk g y (List.ofFn P) a := by
  intro n
  induction n with
  | zero =>
    intro P a
    rw [Fintype.piFinset_of_isEmpty]
    simp [chain, walk]
  | succ n ih =>
    intro P a
    rw [List.ofFn_succ, walk]
    have : ∑ w ∈ Fintype.piFinset P, chain g (a :: (List.ofFn w ++ [y]))
        = ∑ q ∈ P 0 ×ˢ Fintype.piFinset (fun i => P i.succ),
            chain g (a :: (List.ofFn (Fin.cons q.1 q.2 : Fin (n + 1) → Fin N) ++ [y])) := by
      refine sum_bij' (fun w _ => (w 0, Fin.tail w)) (fun q _ => Fin.cons q.1 q.2) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        rw [Fintype.mem_piFinset] at hw
        rw [mem_product, Fintype.mem_piFinset]
        exact ⟨hw 0, fun i => hw i.succ⟩
      · intro q hq
        rw [mem_product, Fintype.mem_piFinset] at hq
        rw [Fintype.mem_piFinset]
        intro i
        induction i using Fin.cases with
        | zero => simpa using hq.1
        | succ i => simpa using hq.2 i
      · intro w _; exact Fin.cons_self_tail w
      · intro q _; simp
      · intro w _; simp [Fin.cons_self_tail]
    rw [this, sum_product]
    refine sum_congr rfl fun z _ => ?_
    rw [← ih (fun i => P i.succ) z, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp [List.ofFn_succ, chain]

/-- The colouring trick: the sum over injective tuples. -/
lemma inj_sum_le {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (U : Finset (Fin N)) (f : (Fin n → Fin N) → ℝ) {B : ℝ}
    (hB : ∀ P : Fin n → Finset (Fin N), |∑ w ∈ Fintype.piFinset P, f w| ≤ B) :
    |∑ w ∈ (Fintype.piFinset fun _ : Fin n => U).filter Function.Injective, f w| ≤ (n : ℝ) ^ n * B := by
  set I := (Fintype.piFinset fun _ : Fin n => U).filter Function.Injective with hI
  set P : (Fin N → Fin n) → Fin n → Finset (Fin N) := fun col i => U.filter fun z => col z = i with hP
  have mem : ∀ (col : Fin N → Fin n) (w : Fin n → Fin N),
      w ∈ Fintype.piFinset (P col) ↔ w ∈ I ∧ ∀ i, col (w i) = i := by
    intro col w
    rw [Fintype.mem_piFinset, hI, mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h
      have h1 : ∀ i, w i ∈ U ∧ col (w i) = i := fun i => by
        have := h i
        rwa [hP, mem_filter] at this
      refine ⟨⟨fun i => (h1 i).1, fun i i' e => ?_⟩, fun i => (h1 i).2⟩
      rw [← (h1 i).2, ← (h1 i').2, e]
    · intro h i
      rw [hP, mem_filter]
      exact ⟨h.1.1 i, h.2 i⟩
  -- the number of colourings compatible with an injective tuple
  have count : ∀ w ∈ I, (univ.filter fun col : Fin N → Fin n => ∀ i, col (w i) = i).card = n ^ (N - n) := by
    intro w hw
    have inj := (mem_filter.1 hw).2
    set R : Finset (Fin N) := univ.image w with hR
    have cR : R.card = n := by rw [hR, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    have e : (univ.filter fun col : Fin N → Fin n => ∀ i, col (w i) = i)
        = Fintype.piFinset fun z => if h : ∃ i, w i = z then {h.choose} else univ := by
      ext col
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · intro h z
        split_ifs with c
        · rw [mem_singleton]
          conv_lhs => rw [← c.choose_spec]
          exact h.2 _
        · exact mem_univ _
      · intro h
        refine ⟨mem_univ _, fun i => ?_⟩
        have c : ∃ i', w i' = w i := ⟨i, rfl⟩
        have := h (w i)
        rw [dif_pos c, mem_singleton] at this
        rw [this]
        exact inj c.choose_spec
    rw [e, Fintype.card_piFinset]
    have : ∀ z : Fin N, (if h : ∃ i, w i = z then ({h.choose} : Finset (Fin n)) else univ).card
        = if z ∈ R then 1 else n := by
      intro z
      have iff : (∃ i, w i = z) ↔ z ∈ R := by simp [hR]
      by_cases c : ∃ i, w i = z
      · rw [dif_pos c, if_pos (iff.1 c), card_singleton]
      · rw [dif_neg c, if_neg (fun h => c (iff.2 h)), card_univ, Fintype.card_fin]
    simp only [this]
    have h1 : (univ.filter fun z : Fin N => z ∉ R).card = N - n := by
      rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin, cR]
    rw [prod_ite, prod_const_one, one_mul, prod_const, h1]
  have total : ∑ col : Fin N → Fin n, ∑ w ∈ Fintype.piFinset (P col), f w = (n : ℝ) ^ (N - n) * ∑ w ∈ I, f w := by
    have e : ∀ col : Fin N → Fin n, ∑ w ∈ Fintype.piFinset (P col), f w
        = ∑ w ∈ I, if ∀ i, col (w i) = i then f w else 0 := by
      intro col
      rw [← sum_filter]
      refine sum_congr (ext fun w => ?_) fun _ _ => rfl
      rw [mem col w]
      constructor
      · intro h
        exact mem_filter.2 h
      · intro h
        exact mem_filter.1 h
    simp only [e]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [← sum_filter, sum_const, count w hw, nsmul_eq_mul]
    push_cast; ring
  have bnd : |∑ col : Fin N → Fin n, ∑ w ∈ Fintype.piFinset (P col), f w| ≤ (n : ℝ) ^ N * B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun col _ => hB (P col)).trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [total, abs_mul, abs_of_nonneg (pow_nonneg n0.le _)] at bnd
  have e : (n : ℝ) ^ N * B = (n : ℝ) ^ (N - n) * ((n : ℝ) ^ n * B) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnN]
  rw [e] at bnd
  exact le_of_mul_le_mul_left bnd (pow_pos n0 _)

/-- The raw moment along a path of twelve fresh vertices. -/
lemma long_path (W : Law N k) {E0 : Finset (Sym2 (Fin N))} {x y : Fin N} {L : List (Fin N)}
    (h : Law.Valid E0 x y L) (hL : L.length = 12) (hN : 4 * (E0.card + 1) + 48 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    |W.Ex (fun A => W.Yp A (Law.EL E0 x y L))| * (N : ℝ) ^ 12
      ≤ 2 ^ 12 * (12 ^ 12 * (θ ^ 12 * Real.sqrt N)
        + (N : ℝ) ^ 12 * W.Ex (fun A => if GoodN W.p θ A then 0 else 1)) := by
  have hp := W.p_pos
  have hp2 := W.p_le
  set V := Law.Vs (insert s(x, y) E0) with hV
  have xV : x ∈ V := Law.mem_Vs.2 ⟨_, mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
  have yV : y ∈ V := Law.mem_Vs.2 ⟨_, mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
  have cV : V.card ≤ 2 * (E0.card + 1) := by
    have := Law.card_Vs_le (insert s(x, y) E0)
    rwa [card_insert_of_notMem h.n0] at this
  set U := univ \ V with hU
  have cU : U.card = N - V.card := by
    rw [hU, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  set I := (Fintype.piFinset fun _ : Fin 12 => U).filter Function.Injective with hI
  have memI : ∀ w ∈ I, (∀ i, w i ∉ V) ∧ Function.Injective w := by
    intro w hw
    rw [hI, mem_filter, Fintype.mem_piFinset] at hw
    exact ⟨fun i => (mem_sdiff.1 (hw.1 i)).2, hw.2⟩
  have valid : ∀ w ∈ I, Law.Valid E0 x y (List.ofFn w) := by
    intro w hw
    refine ⟨h.nd, h.n0, h.xy, List.nodup_ofFn.2 (memI w hw).2, fun z hz => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact (memI w hw).1 i
  -- all paths have the same moment
  have same : ∀ w ∈ I, W.Ex (fun A => W.Yp A (Law.EL E0 x y (List.ofFn w)))
      = W.Ex (fun A => W.Yp A (Law.EL E0 x y L)) := by
    intro w hw
    have getinj : Function.Injective fun i : Fin 12 => L.get (i.cast hL.symm) := fun a b e => by
      have := (List.nodup_iff_injective_get.1 h.nodup) e
      exact Fin.cast_injective _ this
    have getV : ∀ i : Fin 12, L.get (i.cast hL.symm) ∉ V := fun i => h.fresh _ (List.get_mem _ _)
    set f : {z // z ∈ V} ⊕ Fin 12 → Fin N := Sum.elim (fun z => z.1) (fun i => L.get (i.cast hL.symm)) with hf
    set g : {z // z ∈ V} ⊕ Fin 12 → Fin N := Sum.elim (fun z => z.1) w with hg
    have fi : Function.Injective f := by
      refine Function.Injective.sumElim Subtype.val_injective getinj fun a i e => ?_
      exact getV i (e ▸ a.2)
    have gi : Function.Injective g := by
      refine Function.Injective.sumElim Subtype.val_injective (memI w hw).2 fun a i e => ?_
      exact (memI w hw).1 i (e ▸ a.2)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g fi gi
    have fixV : ∀ z ∈ V, σ z = z := fun z hz => hσ (Sum.inl ⟨z, hz⟩)
    have movL : ∀ i : Fin 12, σ (L.get (i.cast hL.symm)) = w i := fun i => hσ (Sum.inr i)
    have mapL : L.map σ = List.ofFn w := by
      refine List.ext_get (by simp [hL]) fun i h1 h2 => ?_
      have i12 : i < 12 := by simpa using h2
      have := movL ⟨i, i12⟩
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      simpa using this
    have fixE : E0.image (Sym2.map σ) = E0 := by
      have : ∀ e ∈ E0, Sym2.map σ e = e := by
        intro e he
        refine (Sym2.map_congr (g := id) fun a ha => ?_).trans (congrFun Sym2.map_id e)
        exact fixV a (Law.mem_Vs.2 ⟨e, mem_insert_of_mem he, ha⟩)
      exact (image_congr fun e he => this e he).trans image_id
    have img : (Law.EL E0 x y L).image (Sym2.map σ) = Law.EL E0 x y (List.ofFn w) := by
      rw [Law.EL, Law.EL, image_union, fixE, pathE_map, List.map_cons, List.map_append, List.map_singleton,
        fixV x xV, fixV y yV, mapL]
    conv_rhs => rw [W.Ex_comap σ]
    simp only [Law.Yp_comap, img]
  set X := W.Ex (fun A => W.Yp A (Law.EL E0 x y L)) with hX
  set good : SimpleGraph (Fin N) → ℝ := fun A => if GoodN W.p θ A then 0 else 1 with hgood
  set B : ℝ := θ ^ 12 * Real.sqrt N with hB
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have card_I : (I.card : ℝ) * X = W.Ex (fun A => W.Yp A E0 * ∑ w ∈ I, chain (Ym W.p A) (x :: (List.ofFn w ++ [y]))) := by
    have e : (I.card : ℝ) * X = ∑ w ∈ I, W.Ex (fun A => W.Yp A (Law.EL E0 x y (List.ofFn w))) := by
      rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
    rw [e, ← W.Ex_sum]
    refine W.Ex_congr fun A _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have v := valid w hw
    rw [← prod_pathE W A _ v.full]
    exact prod_union v.disj
  have pt : ∀ A ∈ regs N k, |W.Yp A E0 * ∑ w ∈ I, chain (Ym W.p A) (x :: (List.ofFn w ++ [y]))|
      ≤ 12 ^ 12 * B + (N : ℝ) ^ 12 * good A := by
    intro A _
    have y1 : |W.Yp A E0| ≤ 1 := by
      rw [Law.Yp, abs_prod]
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun e _ => ?_
      have := Law.ind_nonneg A e
      have := Law.ind_le_one A e
      rw [Law.Y, abs_le]; constructor <;> linarith
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) y1).trans ?_
    by_cases c : GoodN W.p θ A
    · have g0 : good A = 0 := by rw [hgood]; exact if_pos c
      rw [g0, mul_zero, add_zero]
      refine inj_sum_le (n := 12) (by norm_num) (by omega) U _ (fun P => ?_)
      rw [sum_chain_eq_walk (Ym W.p A) y 12 P x, List.ofFn_succ, walk]
      set h0 : Fin N → ℝ := fun z => if z ∈ P 0 then Ym W.p A x z else 0 with hh0
      have e : ∑ z ∈ P 0, Ym W.p A x z * walk (Ym W.p A) y (List.ofFn fun i => P i.succ) z
          = ∑ z, h0 z * walk (Ym W.p A) y (List.ofFn fun i => P i.succ) z := by
        rw [hh0]
        simp only [ite_mul, zero_mul]
        rw [sum_ite_mem, univ_inter]
      rw [e]
      refine (walk_bound (Ym W.p A) hθ c y _ h0).trans ?_
      rw [List.length_ofFn, hB]
      refine mul_le_mul_of_nonneg_left (sqrt_le_of_abs_le h0 fun z => ?_) (pow_nonneg hθ _)
      rw [hh0]; dsimp only
      split_ifs
      · exact abs_Ym_le hp.le (by linarith) A _ _
      · simp
    · have g1 : good A = 1 := by rw [hgood]; exact if_neg c
      rw [g1, mul_one]
      have le : |∑ w ∈ I, chain (Ym W.p A) (x :: (List.ofFn w ++ [y]))| ≤ (N : ℝ) ^ 12 := by
        have one : ∀ l : List (Fin N), |chain (Ym W.p A) l| ≤ 1 := by
          intro l
          induction l with
          | nil => simp [chain]
          | cons a l ih =>
            cases l with
            | nil => simp [chain]
            | cons b l =>
              rw [chain, abs_mul]
              exact mul_le_one₀ (abs_Ym_le hp.le (by linarith) A _ _) (abs_nonneg _) ih
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun w _ => one _).trans ?_)
        rw [nsmul_eq_mul, mul_one]
        have : I.card ≤ N ^ 12 := by
          refine (card_le_univ _).trans (le_of_eq ?_)
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact_mod_cast this
      refine le.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) B0))
  have main : (I.card : ℝ) * |X| ≤ 12 ^ 12 * B + (N : ℝ) ^ 12 * W.Ex good := by
    have e : (I.card : ℝ) * |X| = |(I.card : ℝ) * X| := by rw [abs_mul, Nat.abs_cast]
    rw [e, card_I]
    refine (W.abs_Ex_le _).trans ((W.Ex_mono pt).trans (le_of_eq ?_))
    rw [W.Ex_add, W.Ex_const, W.Ex_const_mul]
  have Ic : (N : ℝ) ^ 12 ≤ 2 ^ 12 * I.card := by
    have e : I.card = U.card.descFactorial 12 := by
      have : I.card = Fintype.card (Fin 12 ↪ {z // z ∈ U}) := by
        rw [← card_univ]
        refine card_bij' (fun w hw => ⟨fun i => ⟨w i, ?_⟩, ?_⟩) (fun e _ => fun i => (e i).1) ?_ ?_ ?_ ?_
        · rw [hI, mem_filter, Fintype.mem_piFinset] at hw; exact hw.1 i
        · intro a b c
          exact (memI w hw).2 (Subtype.mk.inj c)
        · intro w _; exact mem_univ _
        · intro e _
          rw [hI, mem_filter, Fintype.mem_piFinset]
          exact ⟨fun i => (e i).2, fun a b c => e.injective (Subtype.ext c)⟩
        · intro w _; rfl
        · intro e _; rfl
      rw [this, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    have half : N ≤ 2 * (U.card + 1 - 12) := by omega
    have := Nat.pow_sub_le_descFactorial U.card 12
    rw [← e] at this
    have h2 : N ^ 12 ≤ 2 ^ 12 * I.card := by
      refine (Nat.pow_le_pow_left half 12).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ this
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_right Ic (abs_nonneg X)
  rw [mul_comm |X|]
  refine this.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end

end BoundedDegree.Local
