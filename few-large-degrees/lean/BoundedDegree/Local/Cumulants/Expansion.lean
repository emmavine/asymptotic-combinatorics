module

public import BoundedDegree.Local.Cumulants.Shapes

@[expose] public section

/-!
# `Ŵ(t; Λ_x)` as an exponential generating function, and the formula for `Strunc`
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory BoundedDegree.Cum
open scoped Real Classical

noncomputable section

variable {N : ℕ}

/-- The weight of a link. -/
def wt (G : SimpleGraph (Fin N)) (j : ℕ) (l : Bool × Fin N × Fin N) : ℂ :=
  if l.1 then (if G.Adj l.2.1 l.2.2 then 1 / (2 * (j : ℂ)) else 0) else -(1 / (2 * (N : ℂ)))

/-- The moment of a multiset of links under `Λ_x`. -/
def Ml (j a : ℕ) (x : ℂ) (S : Multiset (Bool × Fin N × Fin N)) : ℂ :=
  momS (mu j a x) (S.map Sum.inl)

lemma Ml_zero {j a : ℕ} {x : ℂ} (h : psi j a x ≠ 0) : Ml (N := N) j a x 0 = 1 := by
  rw [Ml, Multiset.map_zero]
  exact momS_zero (mu_zero h)

/-- The adjacency condition on a sequence of links. -/
def OK {ι : Type*} [Fintype ι] (f : ι → Bool × Fin N × Fin N) : Prop :=
  Valid (V := Fin N) (Multiset.map Sum.inl (univ.val.map f)) 

variable (G : SimpleGraph (Fin N)) (j : ℕ) (X : Fin N → ℂ)

/-- The weight of a link with its two variables. -/
def wx (l : Bool × Fin N × Fin N) : ℂ := wt G j l * (X l.2.1 * X l.2.2)

/-- The `n`-th coefficient of the integrand. -/
def Pn (n : ℕ) : ℂ :=
  ∑ f : Fin n → Bool × Fin N × Fin N, if OK f then ∏ i, wx G j X (f i) else 0

/-- Condition on the adjacency links alone. -/
lemma OK_iff {n : ℕ} (T : Finset (Fin n)) (g : Fin n → Fin N × Fin N) {k : ℕ} (hk : T.card = k) :
    OK (fun i => (decide (i ∈ T), g i)) ↔
      (Function.Injective fun i => s(((g ∘ T.orderEmbOfFin hk) i).1, ((g ∘ T.orderEmbOfFin hk) i).2))
      ∧ ∀ i, ((g ∘ T.orderEmbOfFin hk) i).1 ≠ ((g ∘ T.orderEmbOfFin hk) i).2 := by
  have h : (Multiset.map Sum.inl (univ.val.map fun i => (decide (i ∈ T), g i))).bind apair
      = univ.val.map fun i => s(((g ∘ T.orderEmbOfFin hk) i).1, ((g ∘ T.orderEmbOfFin hk) i).2) := by
    have h1 : (Multiset.map Sum.inl (univ.val.map fun i => (decide (i ∈ T), g i))).bind apair
        = T.val.map fun i => s((g i).1, (g i).2) := by
      rw [Multiset.map_map, Multiset.bind_map]
      have h2 : ∀ i : Fin n, apair (Sum.inl (decide (i ∈ T), g i) : Item (Fin N))
          = if i ∈ T then {s((g i).1, (g i).2)} else 0 := by
        intro i
        by_cases hi : i ∈ T <;> simp [apair, hi]
      simp only [Function.comp, h2]
      have h3 : ∀ U : Multiset (Fin n), (U.bind fun i => if i ∈ T then {s((g i).1, (g i).2)} else 0)
          = (U.filter (· ∈ T)).map fun i => s((g i).1, (g i).2) := by
        intro U
        induction U using Multiset.induction_on with
        | empty => simp
        | cons i U ih =>
          rw [Multiset.cons_bind, ih, Multiset.filter_cons]
          split_ifs <;> simp
      rw [h3]
      congr 1
      rw [← filter_val, filter_univ_mem]
    rw [h1]
    conv_lhs => rw [← T.map_orderEmbOfFin_univ hk]
    rw [map_val, Multiset.map_map]
    rfl
  unfold OK Valid
  rw [h]
  refine and_congr ?_ ?_
  · rw [Multiset.nodup_map_iff_inj_on univ.nodup]
    simp [Function.Injective]
  · simp

lemma Pn_eq (n : ℕ) :
    Pn G j X n = ∑ k ∈ range (n + 1), (n.choose k : ℂ)
      * ((k.factorial : ℂ) * ∑ T ∈ G.edgeFinset.powersetCard k, ∏ e ∈ T, edgeW X e / j)
      * (-(∑ v, X v) ^ 2 / (2 * N)) ^ (n - k) := by
  set a : Fin N × Fin N → ℂ := fun p => wx G j X (true, p) with ha
  set b : Fin N × Fin N → ℂ := fun p => wx G j X (false, p) with hb
  have hB : ∑ p, b p = -(∑ v, X v) ^ 2 / (2 * N) := by
    have : ∀ p : Fin N × Fin N, b p = -(1 / (2 * (N : ℂ))) * (X p.1 * X p.2) := by
      intro p; simp [hb, wx, wt]
    rw [sum_congr rfl fun p _ => this p, ← mul_sum, Fintype.sum_prod_type, ← Fintype.sum_mul_sum]
    ring
  have hA : ∀ k, (∑ g : Fin k → Fin N × Fin N,
        if (Function.Injective fun i => s((g i).1, (g i).2)) ∧ ∀ i, (g i).1 ≠ (g i).2 then
          ∏ i, a (g i) else 0)
      = (k.factorial : ℂ) * ∑ T ∈ G.edgeFinset.powersetCard k, ∏ e ∈ T, edgeW X e / j := by
    intro k
    have h := sum_darts G (fun e => edgeW X e / j) k (fun _ => 1)
    simp only [mul_one] at h
    rw [← h]
    refine sum_congr rfl fun g _ => ?_
    have h1 : ∀ i, a (g i) = if G.Adj (g i).1 (g i).2 then edgeW X s((g i).1, (g i).2) / j / 2 else 0 := by
      intro i
      simp only [ha, wx, wt]
      by_cases hg : G.Adj (g i).1 (g i).2
      · rw [if_pos hg, edgeW_mk X hg.ne]
        simp only [if_true, if_pos hg]
        ring
      · simp [hg]
    simp only [h1]
    by_cases hi : Function.Injective fun i => s((g i).1, (g i).2)
    · by_cases hd : ∀ i, (g i).1 ≠ (g i).2
      · rw [if_pos ⟨hi, hd⟩, if_pos hi]
      · rw [if_neg (fun h => hd h.2), if_pos hi]
        push Not at hd
        obtain ⟨i, hi'⟩ := hd
        symm
        refine prod_eq_zero (mem_univ i) (if_neg fun h => h.ne hi')
    · rw [if_neg (fun h => hi h.1), if_neg hi]
  have hsum : Pn G j X n = ∑ T : Finset (Fin n), ∑ g : Fin n → Fin N × Fin N,
      if OK (fun i => (decide (i ∈ T), g i)) then ∏ i, wx G j X (decide (i ∈ T), g i) else 0 := by
    rw [Pn, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv
      (Equiv.ofBijective (β := Fin n → Bool × Fin N × Fin N) (fun p : Finset (Fin n) × (Fin n → Fin N × Fin N) =>
        fun i => (decide (i ∈ p.1), p.2 i)) ?_) _ _ fun p => rfl
    constructor
    · rintro ⟨T, g⟩ ⟨T', g'⟩ h
      have h1 : ∀ i, decide (i ∈ T) = decide (i ∈ T') ∧ g i = g' i := fun i =>
        Prod.ext_iff.1 (congrFun h i)
      refine Prod.ext ?_ (funext fun i => (h1 i).2)
      ext i
      simpa using (h1 i).1
    · intro f
      refine ⟨(univ.filter fun i => (f i).1 = true, fun i => (f i).2), funext fun i => ?_⟩
      refine Prod.ext ?_ rfl
      simp
  have hT : ∀ T : Finset (Fin n), (∑ g : Fin n → Fin N × Fin N,
        if OK (fun i => (decide (i ∈ T), g i)) then ∏ i, wx G j X (decide (i ∈ T), g i) else 0)
      = ((T.card.factorial : ℂ) * ∑ U ∈ G.edgeFinset.powersetCard T.card, ∏ e ∈ U, edgeW X e / j)
        * (∑ p, b p) ^ (n - T.card) := by
    intro T
    have hk' : Tᶜ.card = n - T.card := by rw [card_compl, Fintype.card_fin]
    rw [← hA, Fintype.sum_pow, ← sum_split (α := Fin N × Fin N) T rfl hk']
    refine sum_congr rfl fun g _ => ?_
    rw [if_congr (OK_iff T g rfl) rfl rfl, ite_mul, zero_mul]
    refine if_congr Iff.rfl ?_ rfl
    rw [prod_split T rfl hk' fun i => wx G j X (decide (i ∈ T), g i)]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      simp [ha, orderEmbOfFin_mem]
    · refine prod_congr rfl fun i _ => ?_
      have := mem_compl.1 (orderEmbOfFin_mem Tᶜ hk' i)
      simp [hb, this]
  rw [hsum, sum_congr rfl fun T _ => hT T, ← powerset_univ,
    sum_powerset_apply_card (fun k => ((k.factorial : ℂ)
      * ∑ U ∈ G.edgeFinset.powersetCard k, ∏ e ∈ U, edgeW X e / j) * (∑ p, b p) ^ (n - k)),
    card_univ, Fintype.card_fin, hB]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

lemma hasSum_Pn (t : ℂ) :
    HasSum (fun n => t ^ n / n.factorial * Pn G j X n)
      (exp (-(t / (2 * N)) * (∑ v, X v) ^ 2) * ∏ e ∈ G.edgeFinset, (1 + t * edgeW X e / j)) := by
  set f : ℕ → ℂ := fun k => t ^ k * ∑ T ∈ G.edgeFinset.powersetCard k, ∏ e ∈ T, edgeW X e / j with hf
  set B : ℂ := -(∑ v, X v) ^ 2 / (2 * N) with hB
  set g : ℕ → ℂ := fun m => (t * B) ^ m / m.factorial with hg
  have hf0 : ∀ k ∉ range (G.edgeFinset.card + 1), f k = 0 := by
    intro k hk
    rw [mem_range] at hk
    simp only [hf]
    rw [powersetCard_eq_empty.2 (by omega), sum_empty, mul_zero]
  have hfs : Summable fun k => ‖f k‖ :=
    summable_of_ne_finset_zero (s := range (G.edgeFinset.card + 1)) fun k hk => by
      rw [hf0 k hk, norm_zero]
  have hgs : Summable fun m => ‖g m‖ := NormedSpace.norm_expSeries_div_summable (t * B)
  have hfv : ∑' k, f k = ∏ e ∈ G.edgeFinset, (1 + t * edgeW X e / j) := by
    rw [tsum_eq_sum hf0, prod_one_add, sum_powerset]
    refine sum_congr rfl fun k _ => ?_
    simp only [hf]
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [← (mem_powersetCard.1 hT).2, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ => (mul_div_assoc _ _ _).symm
  have hgv : ∑' m, g m = exp (t * B) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h := hasSum_sum_range_mul_of_summable_norm hfs hgs
  rw [hfv, hgv] at h
  have e1 : exp (-(t / (2 * N)) * (∑ v, X v) ^ 2) = exp (t * B) := by
    congr 1; rw [hB]; ring
  rw [e1, mul_comm]
  refine h.congr_fun fun n => ?_
  rw [Pn_eq, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by rw [mem_range] at hk; omega
  have hc : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_pos.ne'
  have hnk : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_pos.ne'
  have hch : (n.choose k : ℂ) = n.factorial / (k.factorial * (n - k).factorial) := by
    rw [eq_div_iff (mul_ne_zero hk0 hnk), ← mul_assoc, hc]
  have hp : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  simp only [hf, hg, ← hB]
  rw [hch, hp, mul_pow]
  field_simp

end

end BoundedDegree.Local
