module

public import BoundedDegree.Local.Cleaning.Dense

@[expose] public section

/-!
# Cleaning: probabilities (Lemmas XV.4, XV.5) and `CleaningStep`
-/

namespace BoundedDegree.Local

open Finset BoundedDegree Filter
open scoped Classical

noncomputable section

variable {N j : ℕ} {ρ : ℝ}

/-! ## The data -/

/-- The removed set: empty if `G` needs no cleaning. -/
def goodSet (ρ : ℝ) (N j : ℕ) (G : SimpleGraph (Fin N)) : Finset (Fin N) :=
  if s21 G j ρ ∅ then ∅ else if h : ∃ S, GoodS G j ρ S then h.choose else ∅

/-- No admissible set can be removed. -/
def cfail (ρ : ℝ) (N j : ℕ) (G : SimpleGraph (Fin N)) : Prop := ¬∃ S, GoodS G j ρ S

/-- Something has to be removed. -/
def cremoved (ρ : ℝ) (N j : ℕ) (G : SimpleGraph (Fin N)) : Prop := (goodSet ρ N j G).Nonempty

/-- `W`, the vertices with many neighbours in `S`. -/
def Wset (ρ : ℝ) (j : ℕ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  Sᶜ.filter fun v => (j : ℝ) ^ (1 - 12 * ρ) ≤ rS G S v

/-- `L_S = n_S j^(1-6ρ) + R`. -/
def cL (ρ : ℝ) (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ :=
  (goodSet ρ N j G).card * (j : ℝ) ^ (1 - 6 * ρ) + eUV G (Wset ρ j G (goodSet ρ N j G)) (goodSet ρ N j G)

def cleanData (Dev : (N j a : ℕ) → SimpleGraph (Fin N) → ℝ) (ρ : ℝ) : Data :=
  ⟨Dev, cfail ρ, goodSet ρ, cL ρ⟩

lemma goodSet_spec (h : Big N j ρ) {G : SimpleGraph (Fin N)} (hf : ¬cfail ρ N j G) :
    GoodS G j ρ (goodSet ρ N j G) := by
  rw [cfail, not_not] at hf
  unfold goodSet
  split_ifs with h1
  · refine ⟨?_, h1, by simp⟩
    have := h.M1
    simp only [card_empty, Nat.cast_zero]; linarith
  · exact hf.choose_spec

/-- **(s24).** -/
lemma sum_rS_sq {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (h : Big N j ρ) {S : Finset (Fin N)}
    (hS : s21 G j ρ S) :
    ∑ v ∈ Sᶜ, ((rS G S v : ℝ) / j) ^ 2
      ≤ S.card * (j : ℝ) ^ (-(12 * ρ)) + (eUV G (Wset ρ j G S) S : ℝ) * (j : ℝ) ^ (-1 - 6 * ρ) := by
  have hj0 := h.j0
  have htot : ∑ v ∈ Sᶜ, rS G S v ≤ S.card * j := by
    have e : ∀ v, rS G S v = ∑ u ∈ S, if G.Adj v u then 1 else 0 := fun v => card_filter _ _
    simp only [e]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ j fun u _ => ?_).trans_eq (smul_eq_mul _ _)
    rw [sum_boole, Nat.cast_id]
    rw [isRegular_iff_nb] at hG
    rw [← hG u]
    refine card_le_card fun v hv => mem_nb.2 ?_
    exact ((mem_filter.1 hv).2).symm
  have key : ∀ v ∈ Sᶜ, ((rS G S v : ℝ) / j) ^ 2 ≤ (rS G S v : ℝ) * (j : ℝ) ^ (-1 - 12 * ρ)
      + (if v ∈ Wset ρ j G S then (rS G S v : ℝ) * (j : ℝ) ^ (-1 - 6 * ρ) else 0) := by
    intro v hv
    have r0 : (0 : ℝ) ≤ rS G S v := Nat.cast_nonneg _
    have sq : ∀ b : ℝ, (rS G S v : ℝ) ≤ (j : ℝ) ^ b → ((rS G S v : ℝ) / j) ^ 2 ≤ rS G S v * (j : ℝ) ^ (b - 2) := by
      intro b hb
      have e : (j : ℝ) ^ (b - 2) = (j : ℝ) ^ b / (j : ℝ) ^ 2 := by
        rw [Real.rpow_sub hj0, Real.rpow_two]
      rw [e, div_pow, sq (rS G S v : ℝ), mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb r0) (sq_nonneg _)
    by_cases hw : v ∈ Wset ρ j G S
    · rw [if_pos hw]
      have := sq (1 - 6 * ρ) (hS.1 v (mem_compl.1 hv))
      rw [show (1 - 6 * ρ) - 2 = -1 - 6 * ρ by ring] at this
      refine this.trans (le_add_of_nonneg_left (mul_nonneg r0 (Real.rpow_nonneg hj0.le _)))
    · rw [if_neg hw, add_zero]
      have : (rS G S v : ℝ) ≤ (j : ℝ) ^ (1 - 12 * ρ) := by
        by_contra c
        exact hw (mem_filter.2 ⟨hv, (not_le.1 c).le⟩)
      have := sq _ this
      rwa [show (1 - 12 * ρ) - 2 = -1 - 12 * ρ by ring] at this
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_ite_mem,
    inter_eq_right.2 (show Wset ρ j G S ⊆ Sᶜ from filter_subset _ _), ← sum_mul]
  refine add_le_add ?_ (le_of_eq ?_)
  · have h1 : (∑ v ∈ Sᶜ, (rS G S v : ℝ)) ≤ S.card * j := by exact_mod_cast htot
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hj0.le _)).trans (le_of_eq ?_)
    have e : (j : ℝ) * (j : ℝ) ^ (-1 - 12 * ρ) = (j : ℝ) ^ (-(12 * ρ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one j]
      rw [← Real.rpow_add hj0]; ring_nf
    rw [mul_assoc, e]
  · rw [eUV, Nat.cast_sum]

/-! ## The binomial tail -/

lemma binom_tail {α : Type*} [DecidableEq α] (S : Finset α) {p t lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : α → ℝ) (hc0 : ∀ e, 0 ≤ c e) (hc2 : ∀ e, c e ≤ 2) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    ∑ E ∈ S.powerset.filter (fun E => lam ≤ |∑ e ∈ E, c e - p * ∑ e ∈ S, c e|),
        p ^ E.card * (1 - p) ^ (S.card - E.card)
      ≤ 2 * Real.exp (-(t * lam) + t ^ 2 * p * ∑ e ∈ S, c e ^ 2) := by
  set w : Finset α → ℝ := fun E => p ^ E.card * (1 - p) ^ (S.card - E.card) with hw
  have w0 : ∀ E, 0 ≤ w E := fun E => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have mgf : ∀ u : ℝ, |u| ≤ 1 / 2 → ∑ E ∈ S.powerset, w E * Real.exp (u * ∑ e ∈ E, c e)
      ≤ Real.exp (u * (p * ∑ e ∈ S, c e) + u ^ 2 * p * ∑ e ∈ S, c e ^ 2) := by
    intro u hu
    have e1 : ∑ E ∈ S.powerset, w E * Real.exp (u * ∑ e ∈ E, c e)
        = ∏ e ∈ S, (p * Real.exp (u * c e) + (1 - p)) := by
      rw [prod_add]
      refine sum_congr rfl fun E hE => ?_
      rw [mem_powerset] at hE
      rw [hw, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset hE, mul_sum, Real.exp_sum]
      ring
    have e2 : Real.exp (u * (p * ∑ e ∈ S, c e) + u ^ 2 * p * ∑ e ∈ S, c e ^ 2)
        = ∏ e ∈ S, Real.exp (p * (u * c e + (u * c e) ^ 2)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
    · have := mul_nonneg hp0 (Real.exp_nonneg (u * c e))
      linarith
    · have h1 : |u * c e| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hc0 e)]
        have := mul_le_mul hu (hc2 e) (hc0 e) (by norm_num)
        linarith
      have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
      have h3 := mul_le_mul_of_nonneg_left h2 hp0
      have h4 := Real.add_one_le_exp (p * (u * c e + (u * c e) ^ 2))
      linarith only [h3, h4]
  have side : ∀ u : ℝ, |u| = t → ∑ E ∈ S.powerset, w E * Real.exp (u * (∑ e ∈ E, c e - p * ∑ e ∈ S, c e))
      ≤ Real.exp (t ^ 2 * p * ∑ e ∈ S, c e ^ 2) := by
    intro u hu
    have h := mgf u (hu ▸ ht)
    have e : ∑ E ∈ S.powerset, w E * Real.exp (u * (∑ e ∈ E, c e - p * ∑ e ∈ S, c e))
        = (∑ E ∈ S.powerset, w E * Real.exp (u * ∑ e ∈ E, c e)) * Real.exp (-(u * (p * ∑ e ∈ S, c e))) := by
      rw [sum_mul]
      refine sum_congr rfl fun E _ => ?_
      rw [mul_assoc (w E), ← Real.exp_add]; ring_nf
    rw [e]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← hu, sq_abs]; ring_nf
  have pt : ∀ E ∈ S.powerset.filter (fun E => lam ≤ |∑ e ∈ E, c e - p * ∑ e ∈ S, c e|),
      w E ≤ Real.exp (-(t * lam)) * (w E * Real.exp (t * (∑ e ∈ E, c e - p * ∑ e ∈ S, c e))
        + w E * Real.exp (-t * (∑ e ∈ E, c e - p * ∑ e ∈ S, c e))) := by
    intro E hE
    set X := ∑ e ∈ E, c e - p * ∑ e ∈ S, c e with hX
    have h := (mem_filter.1 hE).2
    rw [← hX] at h
    have h1 : 1 ≤ Real.exp (-(t * lam)) * (Real.exp (t * X) + Real.exp (-t * X)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases le_abs.1 h with h | h
      · have := Real.one_le_exp (x := -(t * lam) + t * X) (by
          have := mul_le_mul_of_nonneg_left h ht0
          linarith)
        exact this.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · have := Real.one_le_exp (x := -(t * lam) + -t * X) (by
          have := mul_le_mul_of_nonneg_left h ht0
          linarith)
        exact this.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
    have := mul_le_mul_of_nonneg_left h1 (w0 E)
    linear_combination this
  refine (sum_le_sum pt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ =>
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (mul_nonneg (w0 E) (Real.exp_nonneg _))
      (mul_nonneg (w0 E) (Real.exp_nonneg _)))).trans ?_
  rw [← mul_sum, sum_add_distrib, Real.exp_add]
  have a := side t (abs_of_nonneg ht0)
  have b := side (-t) (by rw [abs_neg, abs_of_nonneg ht0])
  refine (mul_le_mul_of_nonneg_left (add_le_add a b) (Real.exp_nonneg _)).trans (le_of_eq ?_)
  ring

/-! ## Lemma XV.4 -/

/-- The multiplicity of a pair in `e(U,V)`. -/
def cUV (U V : Finset (Fin N)) (e : Sym2 (Fin N)) : ℕ := ((U ×ˢ V).filter fun p => s(p.1, p.2) = e).card

lemma cUV_le (U V : Finset (Fin N)) (e : Sym2 (Fin N)) : cUV U V e ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
    rintro ⟨c, d⟩ hc
    simp only [mem_filter, Sym2.eq_iff] at hc
    simpa [Prod.ext_iff] using hc.2

lemma ne_of_mem_Ed {u v : Fin N} (h : s(u, v) ∈ Ed N) : u ≠ v := by
  rw [Ed, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
  exact h.ne

lemma mem_Ed {u v : Fin N} (h : u ≠ v) : s(u, v) ∈ Ed N := by
  rw [Ed, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h

lemma eUV_fromEdgeSet {E : Finset (Sym2 (Fin N))} (hE : E ⊆ Ed N) (U V : Finset (Fin N)) :
    eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V = ∑ e ∈ E, cUV U V e := by
  set P := (U ×ˢ V).filter fun p => s(p.1, p.2) ∈ E with hP
  have h1 : eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V = P.card := by
    have e : ∀ u : Fin N, rS (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) V u
        = (V.filter fun v => s(u, v) ∈ E).card := by
      intro u
      unfold rS
      congr 1
      ext v
      simp only [mem_filter, SimpleGraph.fromEdgeSet_adj, mem_coe]
      exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, ne_of_mem_Ed (hE h)⟩⟩
    unfold eUV
    rw [hP, card_filter, sum_product]
    exact sum_congr rfl fun u _ => (e u).trans (card_filter _ _)
  rw [h1]
  refine (card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => s(p.1, p.2)) (t := E)
    (fun p hp => (mem_filter.1 (mem_coe.1 hp)).2)).trans ?_
  refine sum_congr rfl fun e he => ?_
  rw [cUV, filter_filter]
  congr 1
  refine filter_congr fun p _ => ?_
  exact ⟨fun h => h.2, fun h => ⟨mem_coe.2 (show s(p.1, p.2) ∈ E by rw [h]; exact he), h⟩⟩

lemma sum_cUV (U V : Finset (Fin N)) :
    ((∑ e ∈ Ed N, cUV U V e : ℕ) : ℝ) = U.card * V.card - (U ∩ V).card := by
  have h1 : ∑ e ∈ Ed N, cUV U V e = ((U ×ˢ V).filter fun p => p.1 ≠ p.2).card := by
    symm
    refine (card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => s(p.1, p.2)) (t := Ed N)
      (fun p hp => mem_Ed (mem_filter.1 (mem_coe.1 hp)).2)).trans ?_
    refine sum_congr rfl fun e he => ?_
    rw [cUV, filter_filter]
    congr 1
    refine filter_congr fun p _ => ?_
    exact ⟨fun h => h.2, fun h => ⟨ne_of_mem_Ed (h ▸ he), h⟩⟩
  have h2 : ((U ×ˢ V).filter fun p => p.1 = p.2).card = (U ∩ V).card := by
    refine card_bij' (fun p _ => p.1) (fun a _ => (a, a)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      rw [mem_filter, mem_product] at h
      obtain ⟨⟨ha, hb⟩, e⟩ := h
      dsimp only at e ⊢
      subst e
      exact mem_inter.2 ⟨ha, hb⟩
    · intro a ha
      rw [mem_inter] at ha
      exact mem_filter.2 ⟨mem_product.2 ha, rfl⟩
    · rintro ⟨a, b⟩ h
      exact Prod.ext rfl (mem_filter.1 h).2
  have h3 := card_filter_add_card_filter_not (s := U ×ˢ V) (p := fun p => p.1 = p.2)
  rw [h2, card_product] at h3
  rw [h1, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h3

/-- The tail for one pair `(U,V)` in the binomial model. -/
lemma pair_tail (h : Big N j ρ) (U V : Finset (Fin N)) (hs : Mc N j ρ ≤ (U ∪ V).card) :
    Gnp N ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) (fun E => (j : ℝ) ^ (1 - 4 * ρ) * (U ∪ V).card / 4 ≤
        |(eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V : ℝ) - j * (U.card * V.card) / N|)
      ≤ 2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048)) := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hr0 := h.r0
  have hr1 := h.r1
  have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have := h.N100
    exact_mod_cast (by omega : 0 < N - 1)
  have hN1' : ((N - 1 : ℕ) : ℝ) = N - 1 := by
    have := h.N100
    rw [Nat.cast_sub (by omega)]; simp
  set p : ℝ := (j : ℝ) / ((N - 1 : ℕ) : ℝ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hN1]; exact_mod_cast h.jN
  set s : ℝ := ((U ∪ V).card : ℝ) with hs'
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have sN : s ≤ N := by
    rw [hs']; exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)
  have aU : (U.card : ℝ) ≤ s := by
    rw [hs']; exact_mod_cast card_le_card (subset_union_left (s₁ := U) (s₂ := V))
  have bV : (V.card : ℝ) ≤ s := by
    rw [hs']; exact_mod_cast card_le_card (subset_union_right (s₁ := U) (s₂ := V))
  have iU : ((U ∩ V).card : ℝ) ≤ s := by
    refine le_trans ?_ aU
    exact_mod_cast card_le_card inter_subset_left
  set c : Sym2 (Fin N) → ℝ := fun e => (cUV U V e : ℝ) with hc
  have c0 : ∀ e, 0 ≤ c e := fun e => Nat.cast_nonneg _
  have c2 : ∀ e, c e ≤ 2 := fun e => by
    simp only [hc]; exact_mod_cast cUV_le U V e
  have hsum : ∑ e ∈ Ed N, c e = U.card * V.card - (U ∩ V).card := by
    rw [← sum_cUV, Nat.cast_sum]
  have ab : (U.card : ℝ) * V.card ≤ s * s := mul_le_mul aU bV (Nat.cast_nonneg _) s0
  have hsq : ∑ e ∈ Ed N, c e ^ 2 ≤ 2 * (s * s) := by
    have : ∑ e ∈ Ed N, c e ^ 2 ≤ 2 * ∑ e ∈ Ed N, c e := by
      rw [mul_sum]
      exact sum_le_sum fun e _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (c2 e) (c0 e)
    rw [hsum] at this
    have : (0 : ℝ) ≤ (U ∩ V).card := Nat.cast_nonneg _
    linarith
  set t : ℝ := (j : ℝ) ^ (-(4 * ρ)) / 128 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    have : (j : ℝ) ^ (-(4 * ρ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.j1 (by linarith)
    rw [ht]; linarith
  set lam : ℝ := (j : ℝ) ^ (1 - 4 * ρ) * s / 8 with hlam
  -- the mean
  have hbig : (100000 : ℝ) ≤ j := by
    refine h.pw.trans ?_
    conv_rhs => rw [← Real.rpow_one j]
    exact h.pow_le (by linarith)
  have hmean : |p * (∑ e ∈ Ed N, c e) - j * (U.card * V.card) / N| ≤ 2 * j * s / (N - 1) := by
    have hN1'' : (0 : ℝ) < N - 1 := hN1' ▸ hN1
    have e : p * (∑ e ∈ Ed N, c e) - j * (U.card * V.card) / N
        = j / (N - 1) * ((U.card * V.card : ℝ) / N - (U ∩ V).card) := by
      rw [hsum, hp, hN1']; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j / (N - 1))]
    have h1 : |(U.card * V.card : ℝ) / N - (U ∩ V).card| ≤ 2 * s := by
      have q : (U.card * V.card : ℝ) / N ≤ s := by
        rw [div_le_iff₀ hN0]
        exact ab.trans (mul_le_mul_of_nonneg_left sN s0)
      have q0 : (0 : ℝ) ≤ (U.card * V.card : ℝ) / N := by positivity
      have i0 : (0 : ℝ) ≤ (U ∩ V).card := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith only [q, q0, i0, iU, s0]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    ring
  have hmean2 : 2 * (j : ℝ) * s / (N - 1) ≤ lam := by
    have hN1'' : (0 : ℝ) < N - 1 := hN1' ▸ hN1
    have h1 : (j : ℝ) ^ (4 * ρ) ≤ (j : ℝ) ^ (1 / 2 : ℝ) := h.pow_le (by linarith)
    have h2 : (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ) = j := by
      rw [← Real.rpow_add hj0]; norm_num
    have h3 : 100 ≤ (j : ℝ) ^ (1 / 2 : ℝ) := by
      by_contra cc
      rw [not_le] at cc
      have q0 := Real.rpow_nonneg hj0.le (1 / 2 : ℝ)
      nlinarith only [cc, q0, h2, hbig]
    have h4 : 32 * (j : ℝ) ^ (4 * ρ) ≤ N - 1 := by
      have : (j : ℝ) ≤ N - 1 := hN1' ▸ (by exact_mod_cast h.jN)
      nlinarith only [h1, h2, h3, this]
    have e : (j : ℝ) ^ (1 - 4 * ρ) * (j : ℝ) ^ (4 * ρ) = j := by
      rw [← Real.rpow_add hj0]; norm_num
    rw [hlam, div_le_iff₀ hN1'']
    have m := mul_le_mul_of_nonneg_left h4 (mul_nonneg (Real.rpow_nonneg hj0.le (1 - 4 * ρ)) s0)
    have e' : (j : ℝ) ^ (1 - 4 * ρ) * s * (32 * (j : ℝ) ^ (4 * ρ)) = 32 * j * s := by
      conv_rhs => rw [← e]
      ring
    have : 0 ≤ (j : ℝ) * s := mul_nonneg hj0.le s0
    linarith only [m, e', this]
  have tail := binom_tail (Ed N) (lam := lam) hp0 hp1 c c0 c2 ht0 ht2
  have sub : (Ed N).powerset.filter (fun E : Finset (Sym2 (Fin N)) => (j : ℝ) ^ (1 - 4 * ρ) * s / 4 ≤
        |(eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) U V : ℝ) - j * (U.card * V.card) / N|)
      ⊆ (Ed N).powerset.filter (fun E : Finset (Sym2 (Fin N)) => lam ≤ |∑ e ∈ E, c e - p * ∑ e ∈ Ed N, c e|) := by
    intro E hE
    rw [mem_filter] at hE ⊢
    refine ⟨hE.1, ?_⟩
    have h1 := hE.2
    rw [eUV_fromEdgeSet (mem_powerset.1 hE.1), Nat.cast_sum] at h1
    change _ ≤ |∑ e ∈ E, c e - _| at h1
    have h2 := abs_sub_le (∑ e ∈ E, c e) (p * ∑ e ∈ Ed N, c e) (j * (U.card * V.card) / N)
    have : (j : ℝ) ^ (1 - 4 * ρ) * s / 4 = 2 * lam := by rw [hlam]; ring
    linarith only [h1, h2, this, hmean, hmean2]
  unfold Gnp
  refine (sum_le_sum_of_subset_of_nonneg sub fun E _ _ =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)).trans (tail.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  have h1 : t ^ 2 * p * ∑ e ∈ Ed N, c e ^ 2 ≤ t ^ 2 * (4 * j * s) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsq hp0).trans ?_
    have hps : p * s ≤ 2 * j := by
      rw [hp, div_mul_eq_mul_div, div_le_iff₀ hN1, hN1']
      have h100 : (2 : ℝ) ≤ N := by
        have := h.N100
        exact_mod_cast (by omega : 2 ≤ N)
      have m1 := mul_le_mul_of_nonneg_left sN hj0.le
      have m2 := mul_le_mul_of_nonneg_left h100 hj0.le
      linarith only [m1, m2]
    have := mul_le_mul_of_nonneg_left hps (mul_nonneg zero_le_two s0)
    linarith only [this]
  have e8 : (j : ℝ) ^ (-(4 * ρ)) * (j : ℝ) ^ (1 - 4 * ρ) = (j : ℝ) ^ (1 - 8 * ρ) := by
    rw [← Real.rpow_add hj0]; ring_nf
  have e8' : (j : ℝ) ^ (-(4 * ρ)) * (j : ℝ) ^ (-(4 * ρ)) * j = (j : ℝ) ^ (1 - 8 * ρ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one j]
    rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; ring_nf
  have h2 : -(t * lam) + t ^ 2 * (4 * j * s) ≤ -((j : ℝ) ^ (1 - 8 * ρ) * s / 2048) := by
    have a : t * lam = (j : ℝ) ^ (1 - 8 * ρ) * s / 1024 := by
      rw [← e8, ht, hlam]; ring
    have b : t ^ 2 * (4 * j * s) = (j : ℝ) ^ (1 - 8 * ρ) * s / 4096 := by
      rw [← e8', ht]; ring
    have : 0 ≤ (j : ℝ) ^ (1 - 8 * ρ) * s := mul_nonneg (Real.rpow_nonneg hj0.le _) s0
    rw [a, b]; linarith only [this]
  have h3 : (N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) ≤ (j : ℝ) ^ (1 - 8 * ρ) * s := by
    have e : (j : ℝ) ^ (1 - 68 * ρ) = (j : ℝ) ^ (1 - 8 * ρ) * (j : ℝ) ^ (-(60 * ρ)) := by
      rw [← Real.rpow_add hj0]; ring_nf
    have := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hj0.le (1 - 8 * ρ))
    refine le_trans (le_of_eq ?_) this
    rw [e, Mc]; ring
  linarith only [h1, h2, h3]

/-- A pair violating (s23) deviates from its mean. -/
lemma dev_of_pair {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (h : Big N j ρ) {U V : Finset (Fin N)}
    (hUV : (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V|) :
    (j : ℝ) ^ (1 - 4 * ρ) * (U ∪ V).card / 4 ≤ |(eUV G U V : ℝ) - j * (U.card * V.card) / N| := by
  have hj0 := h.j0
  have hN0 := h.N0
  have h1 := mul_le_mul_of_nonneg_left (pair_sizes hG h hUV) (Real.rpow_nonneg hj0.le (-(2 * ρ)))
  have h2 := (h1.trans hUV.le)
  have e : (eUV G U V : ℝ) - j * (U.card * V.card) / N = j * BUV G j U V := by
    rw [BUV_eq]; field_simp
  rw [e, abs_mul, abs_of_pos hj0]
  have h3 := mul_le_mul_of_nonneg_left h2 hj0.le
  refine le_trans (le_of_eq ?_) h3
  have e4 : (j : ℝ) ^ (1 - 4 * ρ) = j * ((j : ℝ) ^ (-(2 * ρ)) * (j : ℝ) ^ (-(2 * ρ))) := by
    conv_rhs => arg 1; rw [← Real.rpow_one j]
    rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; ring_nf
  rw [e4]; ring

set_option maxHeartbeats 1000000 in
/-- **Lemma XV.4.** -/
lemma count_pairs (h : Big N j ρ) (he : Even (N * j)) :
    (((regs N j).filter fun G => ∃ U V : Finset (Fin N), Mc N j ρ ≤ (U ∪ V).card ∧
        (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V|).card : ℝ)
      ≤ Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 69 * ρ))) * (regs N j).card := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hr1 := h.r1
  set Q : SimpleGraph (Fin N) → Prop := fun G => ∃ U V : Finset (Fin N), Mc N j ρ ≤ (U ∪ V).card ∧
    (j : ℝ) ^ (1 - 4 * ρ) * (U ∪ V).card / 4 ≤ |(eUV G U V : ℝ) - j * (U.card * V.card) / N| with hQ
  have sub : (((regs N j).filter fun G => ∃ U V : Finset (Fin N), Mc N j ρ ≤ (U ∪ V).card ∧
        (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V|).card : ℝ)
      ≤ ((regs N j).filter Q).card := by
    refine Nat.cast_le.2 (card_le_card fun G hG => ?_)
    rw [mem_filter] at hG ⊢
    obtain ⟨U, V, h1, h2⟩ := hG.2
    exact ⟨hG.1, U, V, h1, dev_of_pair (mem_regs.1 hG.1) h h2⟩
  have hN2 : 2 ≤ N := by have := h.N100; omega
  have main := regs_le_Gnp hN2 h.jN he Q
  set p : ℝ := (j : ℝ) / ((N - 1 : ℕ) : ℝ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    rw [hp, div_le_one hN1]; exact_mod_cast h.jN
  have union : Gnp N p (fun E => Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))))
      ≤ (4 : ℝ) ^ N * (2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048))) := by
    set I : Finset (Finset (Fin N) × Finset (Fin N)) := univ.filter fun q => Mc N j ρ ≤ (q.1 ∪ q.2).card with hI
    set w : Finset (Sym2 (Fin N)) → ℝ := fun E => p ^ E.card * (1 - p) ^ ((Ed N).card - E.card) with hw
    have w0 : ∀ E, 0 ≤ w E := fun E => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    set P : (Finset (Fin N) × Finset (Fin N)) → Finset (Sym2 (Fin N)) → Prop := fun q E =>
      (j : ℝ) ^ (1 - 4 * ρ) * (q.1 ∪ q.2).card / 4 ≤
        |(eUV (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) q.1 q.2 : ℝ) - j * (q.1.card * q.2.card) / N| with hP
    have h1 : Gnp N p (fun E => Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))))
        ≤ ∑ q ∈ I, Gnp N p (P q) := by
      unfold Gnp
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun E _ => ?_
      have nn : ∀ q ∈ I, (0 : ℝ) ≤ if P q E then w E else 0 := fun q _ => by
        split_ifs; exacts [w0 E, le_rfl]
      by_cases c : Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))
      · rw [if_pos c]
        obtain ⟨U, V, a, b⟩ := c
        have hm : (U, V) ∈ I := mem_filter.2 ⟨mem_univ _, a⟩
        refine le_trans (le_of_eq ?_) (single_le_sum nn hm)
        rw [if_pos (show P (U, V) E from b)]
      · rw [if_neg c]
        exact sum_nonneg nn
    refine h1.trans ?_
    refine (sum_le_card_nsmul _ _ (2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048)))
      fun q hq => pair_tail h q.1 q.2 (mem_filter.1 hq).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : I.card ≤ 4 ^ N := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
      norm_num
    exact_mod_cast this
  refine sub.trans (le_trans (by convert main using 4) ?_)
  have key : (N : ℝ) ^ (N + 2) * ((4 : ℝ) ^ N * (2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048))))
      ≤ Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 69 * ρ))) := by
    have e1 : (N : ℝ) ^ (N + 2) = Real.exp (((N : ℝ) + 2) * Real.log N) := by
      rw [show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hN0]
    have e2 : (4 : ℝ) ^ N * 2 = Real.exp ((N : ℝ) * Real.log 4 + Real.log 2) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log four_pos, Real.exp_log two_pos]
    have e3 : (N : ℝ) ^ (N + 2) * ((4 : ℝ) ^ N * (2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048))))
        = Real.exp (((N : ℝ) + 2) * Real.log N + ((N : ℝ) * Real.log 4 + Real.log 2)
          + -((N : ℝ) * (j : ℝ) ^ (1 - 68 * ρ) / 2048)) := by
      rw [Real.exp_add, Real.exp_add, ← e1, ← e2]; ring
    rw [e3, Real.exp_le_exp]
    set a : ℝ := (j : ℝ) ^ (1 - 69 * ρ) with ha
    set l : ℝ := Real.log j with hl
    have a0 : 0 ≤ a := Real.rpow_nonneg hj0.le _
    have l0 : 0 ≤ l := Real.log_nonneg h.j1
    have big : 100000 * a ≤ (j : ℝ) ^ (1 - 68 * ρ) := by
      have e : (j : ℝ) ^ (1 - 68 * ρ) = (j : ℝ) ^ ρ * a := by
        rw [ha, ← Real.rpow_add hj0]; ring_nf
      rw [e]; exact mul_le_mul_of_nonneg_right h.pw a0
    have half : 1000000 * l ≤ a := h.lj2.trans (h.pow_le (by linarith))
    have l1 : 1 ≤ l := by
      have := h.lr
      rw [← hl] at this
      have m := mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith) l0
      linarith only [this, m]
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have q1 : ((N : ℝ) + 2) * Real.log N ≤ 2 * N * (201 * l) :=
      mul_le_mul (by linarith) h.lg (Real.log_nonneg (by linarith)) (by linarith)
    have l4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have q2 : (N : ℝ) * Real.log 4 + Real.log 2 ≤ 4 * N := by
      have := mul_le_mul_of_nonneg_left l4 hN0.le
      linarith
    have q3 : 402 * l + 4 + a ≤ (j : ℝ) ^ (1 - 68 * ρ) / 2048 := by
      linarith only [big, half, l1]
    have q4 := mul_le_mul_of_nonneg_left q3 hN0.le
    linarith only [q1, q2, q4]
  have := mul_le_mul_of_nonneg_left union
    (show (0 : ℝ) ≤ (N : ℝ) ^ (N + 2) * (regs N j).card by positivity)
  refine this.trans ?_
  have := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg (α := ℝ) (regs N j).card)
  linarith only [this]

/-! ## Lemma XV.5 -/

lemma choose_le_exp (a k : ℕ) (hk : 0 < k) : (a.choose k : ℝ) ≤ (Real.exp 1 * a / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (Nat.choose_le_pow_div k a).trans ?_
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have e : (a : ℝ) ^ k / k.factorial = (a / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
    rw [div_pow]; field_simp
  rw [e, show Real.exp 1 * a / k = (a / k : ℝ) * Real.exp 1 by ring, mul_pow, ← Real.exp_nat_mul, mul_one]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The graphs with many edges inside `S` and between `W` and `S`. -/
lemma count_fixed (hN : 32 ≤ N) (hj : 0 < j) (hj8 : 8 * j ≤ N) (S W : Finset (Fin N)) (hd : Disjoint W S)
    (m R : ℕ) (hmR : 32 * (m + R) ≤ N * j) :
    (((regs N j).filter fun G => m ≤ (inE G S).card ∧ R ≤ eUV G W S).card : ℝ)
      ≤ (S.card ^ 2).choose m * (S.card * W.card).choose R * (2 * j / N) ^ (m + R) * (regs N j).card := by
  set P1 : Finset (Sym2 (Fin N)) := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => s(p.1, p.2) with hP1
  set P2 : Finset (Sym2 (Fin N)) := (W ×ˢ S).image fun p => s(p.1, p.2) with hP2
  have c1 : P1.card ≤ S.card ^ 2 := by
    refine card_image_le.trans ((card_filter_le _ _).trans (le_of_eq ?_))
    rw [card_product, sq]
  have c2 : P2.card ≤ S.card * W.card := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_product, mul_comm]
  have disj : ∀ F1 ⊆ P1, ∀ F2 ⊆ P2, Disjoint F1 F2 := by
    intro F1 h1 F2 h2
    rw [disjoint_left]
    intro e e1 e2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (h1 e1)
    obtain ⟨q, hq, hqe⟩ := mem_image.1 (h2 e2)
    rw [mem_filter, mem_product] at hp
    rw [mem_product] at hq
    rcases Sym2.eq_iff.1 hqe with ⟨a, _⟩ | ⟨a, _⟩
    · exact disjoint_left.1 hd hq.1 (a ▸ hp.1.1)
    · exact disjoint_left.1 hd hq.1 (a ▸ hp.1.2)
  have nd : ∀ F1 ⊆ P1, ∀ F2 ⊆ P2, ∀ e ∈ F1 ∪ F2, ¬e.IsDiag := by
    intro F1 h1 F2 h2 e he
    rcases mem_union.1 he with he | he
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (h1 he)
      exact fun c => (mem_filter.1 hp).2 (Sym2.mk_isDiag_iff.1 c)
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 (h2 he)
      rw [mem_product] at hq
      exact fun c => disjoint_left.1 hd hq.1 (Sym2.mk_isDiag_iff.1 c ▸ hq.2)
  set I := (P1.powersetCard m) ×ˢ (P2.powersetCard R) with hI
  have sub : ((regs N j).filter fun G => m ≤ (inE G S).card ∧ R ≤ eUV G W S)
      ⊆ I.biUnion fun F => withE N j (F.1 ∪ F.2) := by
    intro G hG
    rw [mem_filter] at hG
    obtain ⟨hGr, h1, h2⟩ := hG
    have i1 : inE G S ⊆ P1 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_inE] at he
        exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 he.2, he.1.ne⟩, rfl⟩
    set Q := ((W ×ˢ S).filter fun p => G.Adj p.1 p.2) with hQ
    set E2 := Q.image fun p => s(p.1, p.2) with hE2
    have i2 : E2 ⊆ P2 := image_subset_image (filter_subset _ _)
    have cE2 : E2.card = eUV G W S := by
      rw [hE2, card_image_of_injOn]
      · rw [hQ, card_filter, sum_product]
        exact sum_congr rfl fun u _ => (card_filter _ _).symm
      · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
        rw [hQ, mem_coe, mem_filter, mem_product] at h h'
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, _⟩
        · exact Prod.ext e1 e2
        · dsimp only at e1
          exact absurd (e1 ▸ h.1.1) fun c => disjoint_left.1 hd c h'.1.2
    obtain ⟨F1, f1, f1c⟩ := exists_subset_card_eq h1
    obtain ⟨F2, f2, f2c⟩ := exists_subset_card_eq (cE2 ▸ h2 : R ≤ E2.card)
    rw [mem_biUnion]
    refine ⟨(F1, F2), mem_product.2 ⟨mem_powersetCard.2 ⟨f1.trans i1, f1c⟩,
      mem_powersetCard.2 ⟨f2.trans i2, f2c⟩⟩, mem_filter.2 ⟨hGr, fun e he => ?_⟩⟩
    rcases mem_union.1 he with he | he
    · exact SimpleGraph.mem_edgeFinset.1 (mem_filter.1 (f1 he)).1
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (f2 he)
      exact (mem_filter.1 hp).2
  have each : ∀ F ∈ I, ((withE N j (F.1 ∪ F.2)).card : ℝ) ≤ (2 * j / N) ^ (m + R) * (regs N j).card := by
    intro F hF
    rw [hI, mem_product, mem_powersetCard, mem_powersetCard] at hF
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hF
    have cF : (F.1 ∪ F.2).card = m + R := by
      rw [card_union_of_disjoint (disj _ a1 _ b1), a2, b2]
    have := incl_uniform (N := N) (k := j) hN hj hj8 (F.1 ∪ F.2) (nd _ a1 _ b1) (by rw [cF]; exact hmR)
    rwa [cF] at this
  have h1 : (((regs N j).filter fun G => m ≤ (inE G S).card ∧ R ≤ eUV G W S).card : ℝ)
      ≤ ∑ F ∈ I, ((withE N j (F.1 ∪ F.2)).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine h1.trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : I.card ≤ (S.card ^ 2).choose m * (S.card * W.card).choose R := by
    rw [hI, card_product, card_powersetCard, card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_le_choose _ c1) (Nat.choose_le_choose _ c2)
  exact_mod_cast this

/-- Sum over all `S`, `W` of given sizes. -/
lemma count_block (h : Big N j ρ) (hj8 : 8 * j ≤ N) (n w m R : ℕ) (hn : (n : ℝ) ≤ 2 * Mc N j ρ)
    (hm1 : (n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ m) (hm2 : (m : ℝ) ≤ n * (j : ℝ) ^ (1 - 6 * ρ) + 1)
    (hR1 : (w : ℝ) * (j : ℝ) ^ (1 - 12 * ρ) ≤ R) (hR2 : R ≤ n * j) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard n, ∑ W ∈ Sᶜ.powersetCard w,
        (((regs N j).filter fun G => m ≤ (inE G S).card ∧ R ≤ eUV G W S).card : ℝ)
      ≤ Real.exp (-(46 * (ρ * Real.log j) * ((m : ℝ) + R))) * (regs N j).card := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hr0 := h.r0
  have hr1 := h.r1
  set L : ℝ := ρ * Real.log j with hL
  have L1 : 1 ≤ L := h.lr
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have J : ∀ a : ℝ, (j : ℝ) ^ (a * ρ) = Real.exp (a * L) := by
    intro a
    rw [Real.rpow_def_of_pos hj0, hL]; ring_nf
  have hmR : 32 * (m + R) ≤ N * j := by
    have hm' : (32 : ℝ) * (m + R) ≤ N * j := by
      have i1 : (j : ℝ) ^ (1 - 6 * ρ) ≤ j := by
        conv_rhs => rw [← Real.rpow_one j]
        exact h.pow_le (by linarith)
      have i2 : (100000 : ℝ) * ((j : ℝ) ^ (-(60 * ρ))) ≤ 1 := by
        have q := h.pw_le (a := 60 * ρ) (by linarith)
        rw [Real.rpow_neg hj0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hj0 _)]
        exact q
      have i3 : (n : ℝ) * j ≤ 2 * Mc N j ρ * j := mul_le_mul_of_nonneg_right hn hj0.le
      have i4 : (n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ n * j := mul_le_mul_of_nonneg_left i1 n0
      have i5 : (R : ℝ) ≤ n * j := by exact_mod_cast hR2
      have i6 := mul_le_mul_of_nonneg_left i2 (mul_nonneg hN0.le hj0.le)
      have i7 : (100 : ℝ) * 100 ≤ N * j := by
        have a : (100 : ℝ) ≤ N := by exact_mod_cast h.N100
        have b : (100 : ℝ) ≤ j := by exact_mod_cast h.j100
        exact mul_le_mul a b (by norm_num) hN0.le
      unfold Mc at i3
      linarith only [hm2, i3, i4, i5, i6, i7]
    exact_mod_cast hm'
  have hj' : 0 < j := by have := h.j100; omega
  have hN32 : 32 ≤ N := by have := h.N100; omega
  have nM : (n : ℝ) ≤ 2 * N * Real.exp (-60 * L) := by
    have : Mc N j ρ = N * Real.exp (-60 * L) := by
      rw [Mc, ← J]; ring_nf
    linarith only [hn, this]
  -- one factor `choose a k * (2j/N)^k`
  have factor : ∀ (a k : ℕ) (b : ℝ), (Real.exp 1 * a * (2 * j / N) ≤ k * Real.exp (-47 * L)) →
      (a.choose k : ℝ) * (2 * j / N) ^ k ≤ Real.exp (-(47 * L * k)) := by
    intro a k _ hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have h1 := choose_le_exp a k hk0
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← mul_pow, show -(47 * L * (k : ℝ)) = (k : ℝ) * (-47 * L) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']
    linarith only [hk]
  have e4 : 4 * Real.exp 1 ≤ Real.exp L := by
    have h1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h2 : (100000 : ℝ) ≤ Real.exp L := by
      have := h.pw
      rwa [show ρ = 1 * ρ by ring, J, one_mul] at this
    linarith
  -- the common inequality
  have common : ∀ (x y c : ℝ), 0 ≤ x → 0 ≤ y → 48 ≤ c → x * (j : ℝ) ≤ y * Real.exp ((60 - c) * L) * n →
      Real.exp 1 * x * (2 * j / N) ≤ y * Real.exp (-47 * L) := by
    intro x y c x0 y0 hc hxy
    have h1 : x * j ≤ y * (2 * N * Real.exp (-c * L)) := by
      refine hxy.trans ?_
      have := mul_le_mul_of_nonneg_left nM (mul_nonneg y0 (Real.exp_nonneg ((60 - c) * L)))
      refine this.trans (le_of_eq ?_)
      have : Real.exp ((60 - c) * L) * Real.exp (-60 * L) = Real.exp (-c * L) := by
        rw [← Real.exp_add]; ring_nf
      rw [← this]; ring
    have h2 : Real.exp (-c * L) ≤ Real.exp (-48 * L) :=
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right hc (zero_le_one.trans L1)
        linarith)
    have h3 : x * j ≤ y * (2 * N * Real.exp (-48 * L)) :=
      h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) y0)
    rw [show Real.exp 1 * x * (2 * j / N) = (2 * Real.exp 1 * (x * j)) / N by ring, div_le_iff₀ hN0]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    have h4 : 4 * Real.exp 1 * Real.exp (-48 * L) ≤ Real.exp (-47 * L) := by
      refine (mul_le_mul_of_nonneg_right e4 (Real.exp_nonneg _)).trans (le_of_eq ?_)
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg y0 hN0.le)
    linarith only [this]
  have E1 : ((n ^ 2).choose m : ℝ) * (2 * j / N) ^ m ≤ Real.exp (-(47 * L * m)) := by
    refine factor _ _ 0 (common _ _ 54 (Nat.cast_nonneg _) m0 (by norm_num) ?_)
    have e : (j : ℝ) = (j : ℝ) ^ (1 - 6 * ρ) * Real.exp ((60 - 54) * L) := by
      rw [← J, ← Real.rpow_add hj0, show (1 - 6 * ρ + (60 - 54) * ρ) = 1 by ring, Real.rpow_one]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 n0)
      (Real.exp_nonneg ((60 - 54) * L))
    push_cast
    conv_lhs => arg 2; rw [e]
    linarith only [this]
  have E2 : ((n * w).choose R : ℝ) * (2 * j / N) ^ R ≤ Real.exp (-(47 * L * R)) := by
    refine factor _ _ 0 (common _ _ 48 (Nat.cast_nonneg _) R0 le_rfl ?_)
    have e : (j : ℝ) = (j : ℝ) ^ (1 - 12 * ρ) * Real.exp ((60 - 48) * L) := by
      rw [← J, ← Real.rpow_add hj0, show (1 - 12 * ρ + (60 - 48) * ρ) = 1 by ring, Real.rpow_one]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 n0)
      (Real.exp_nonneg ((60 - 48) * L))
    push_cast
    conv_lhs => arg 2; rw [e]
    linarith only [this]
  set B : ℝ := Real.exp (-(47 * L * m)) * Real.exp (-(47 * L * R)) * (regs N j).card with hB
  have B0 : 0 ≤ B := by positivity
  have each : ∀ S ∈ (univ : Finset (Fin N)).powersetCard n,
      ∑ W ∈ Sᶜ.powersetCard w, (((regs N j).filter fun G => m ≤ (inE G S).card ∧ R ≤ eUV G W S).card : ℝ)
        ≤ (N : ℝ) ^ w * B := by
    intro S hS
    have hSc := (mem_powersetCard.1 hS).2
    refine (sum_le_card_nsmul _ _ B fun W hW => ?_).trans ?_
    · obtain ⟨hWS, hWc⟩ := mem_powersetCard.1 hW
      have hd : Disjoint W S := disjoint_left.2 fun a ha hb => mem_compl.1 (hWS ha) hb
      refine (count_fixed hN32 hj' hj8 S W hd m R hmR).trans ?_
      rw [hSc, hWc, pow_add, hB]
      have := mul_le_mul E1 E2 (by positivity) (Real.exp_nonneg _)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
      ring
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ B0
      have : (Sᶜ.powersetCard w).card ≤ N ^ w := by
        rw [card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
        exact (card_le_univ _).trans_eq (Fintype.card_fin N)
      exact_mod_cast this
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hNw : (N : ℝ) ^ w ≤ Real.exp (L * R) := by
    have e : (N : ℝ) ^ w = Real.exp (w * Real.log N) := by rw [Real.exp_nat_mul, Real.exp_log hN0]
    rw [e, Real.exp_le_exp]
    have l0 : 0 ≤ Real.log j := Real.log_nonneg h.j1
    have h1 : 201 ≤ ρ * (j : ℝ) ^ (1 - 12 * ρ) :=
      h.lj.trans (mul_le_mul_of_nonneg_left (h.pow_le (by linarith)) hr0.le)
    have h2 := mul_le_mul_of_nonneg_left h.lg w0
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg w0 l0)
    have h4 := mul_le_mul_of_nonneg_left hR1 (zero_le_one.trans L1)
    rw [hL] at h4 ⊢
    linarith only [h2, h3, h4]
  have hNn : (n.succ : ℕ) = n + 1 := rfl
  have hNn' : ((N.choose n : ℕ) : ℝ) ≤ Real.exp (L * m) := by
    have c : ((N.choose n : ℕ) : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast Nat.choose_le_pow N n
    have e : (N : ℝ) ^ n = Real.exp (n * Real.log N) := by rw [Real.exp_nat_mul, Real.exp_log hN0]
    refine c.trans ?_
    rw [e, Real.exp_le_exp]
    have l0 : 0 ≤ Real.log j := Real.log_nonneg h.j1
    have h1 : 201 ≤ ρ * (j : ℝ) ^ (1 - 6 * ρ) :=
      h.lj.trans (mul_le_mul_of_nonneg_left (h.pow_le (by linarith)) hr0.le)
    have h2 := mul_le_mul_of_nonneg_left h.lg n0
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg n0 l0)
    have h4 := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans L1)
    rw [hL] at h4 ⊢
    linarith only [h2, h3, h4]
  refine (mul_le_mul hNn' (mul_le_mul_of_nonneg_right hNw B0) (by positivity) (Real.exp_nonneg _)).trans
    (le_of_eq ?_)
  have e : Real.exp (-(46 * L * ((m : ℝ) + R)))
      = Real.exp (L * m) * Real.exp (L * R) * Real.exp (-(47 * L * m)) * Real.exp (-(47 * L * R)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e, hB]; ring

/-- Small sets cannot be dense when `j > N/8`. -/
lemma sparse_of_large (h : Big N j ρ) (hj8 : N < 8 * j) (G : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : (S.card : ℝ) < 2 * Mc N j ρ) (hne : S.Nonempty) :
    ((inE G S).card : ℝ) < S.card * (j : ℝ) ^ (1 - 6 * ρ) := by
  have hj0 := h.j0
  have hr0 := h.r0
  have h1 : (inE G S).card ≤ S.card * S.card := by
    have : inE G S ⊆ (S ×ˢ S).image fun p => s(p.1, p.2) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_inE] at he
        exact mem_image.2 ⟨(a, b), mem_product.2 he.2, rfl⟩
    exact (card_le_card this).trans (card_image_le.trans (card_product _ _).le)
  have h2 : (S.card : ℝ) < (j : ℝ) ^ (1 - 6 * ρ) := by
    have a : (N : ℝ) ≤ 8 * j := by exact_mod_cast hj8.le
    have b : 2 * Mc N j ρ ≤ 16 * ((j : ℝ) * (j : ℝ) ^ (-(60 * ρ))) := by
      have := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg hj0.le (-(60 * ρ)))
      unfold Mc; linarith only [this]
    have c : (j : ℝ) * (j : ℝ) ^ (-(60 * ρ)) * (j : ℝ) ^ (54 * ρ) = (j : ℝ) ^ (1 - 6 * ρ) := by
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one j]
      rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; ring_nf
    have d := h.pw_le (a := 54 * ρ) (by linarith)
    have e := mul_le_mul_of_nonneg_left d
      (mul_nonneg hj0.le (Real.rpow_nonneg hj0.le (-(60 * ρ))))
    have f : 0 ≤ (j : ℝ) * (j : ℝ) ^ (-(60 * ρ)) := mul_nonneg hj0.le (Real.rpow_nonneg hj0.le _)
    linarith only [hS, b, c, e, f]
  have h3 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hne
  have h4 : ((inE G S).card : ℝ) ≤ S.card * S.card := by exact_mod_cast h1
  exact h4.trans_lt (mul_lt_mul_of_pos_left h2 h3)

/-- Failures of type 2. -/
lemma count_dense (h : Big N j ρ) :
    (((regs N j).filter fun G => ∃ S : Finset (Fin N), Mc N j ρ ≤ S.card ∧ (S.card : ℝ) < 2 * Mc N j ρ ∧
        (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card).card : ℝ)
      ≤ Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 69 * ρ))) * (regs N j).card := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hr0 := h.r0
  have hr1 := h.r1
  by_cases hj8 : N < 8 * j
  · have : ((regs N j).filter fun G => ∃ S : Finset (Fin N), Mc N j ρ ≤ S.card ∧ (S.card : ℝ) < 2 * Mc N j ρ ∧
        (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro G _ ⟨S, h1, h2, h3⟩
      have hne : S.Nonempty := by
        rw [← card_pos]
        have : (0 : ℝ) < S.card := lt_of_lt_of_le (zero_lt_one.trans_le h.M1) h1
        exact_mod_cast this
      exact absurd h3 (not_le.2 (sparse_of_large h hj8 G S h2 hne))
    rw [this, card_empty, Nat.cast_zero]
    positivity
  rw [not_lt] at hj8
  set m : ℕ → ℕ := fun n => ⌈(n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ)⌉₊ with hm
  set I := (range (N + 1)).filter fun n : ℕ => Mc N j ρ ≤ n ∧ (n : ℝ) < 2 * Mc N j ρ with hI
  have sub : ((regs N j).filter fun G => ∃ S : Finset (Fin N), Mc N j ρ ≤ S.card ∧ (S.card : ℝ) < 2 * Mc N j ρ ∧
        (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card)
      ⊆ I.biUnion fun n => ((univ : Finset (Fin N)).powersetCard n).biUnion fun S =>
        ((∅ : Finset (Fin N)).powersetCard 0 |>.biUnion fun W =>
          (regs N j).filter fun G => m n ≤ (inE G S).card ∧ 0 ≤ eUV G W S) := by
    intro G hG
    rw [mem_filter] at hG
    obtain ⟨hGr, S, h1, h2, h3⟩ := hG
    simp only [mem_biUnion]
    refine ⟨S.card, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))),
      h1, h2⟩, S, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, ∅, by simp,
      mem_filter.2 ⟨hGr, Nat.ceil_le.2 h3, Nat.zero_le _⟩⟩
  have each : ∀ n ∈ I, ((((univ : Finset (Fin N)).powersetCard n).biUnion fun S =>
        ((∅ : Finset (Fin N)).powersetCard 0 |>.biUnion fun W =>
          (regs N j).filter fun G => m n ≤ (inE G S).card ∧ 0 ≤ eUV G W S)).card : ℝ)
      ≤ Real.exp (-(46 * ((N : ℝ) * (j : ℝ) ^ (1 - 66 * ρ)))) * (regs N j).card := by
    intro n hn
    obtain ⟨_, n1, n2⟩ := mem_filter.1 hn
    have x0 : 0 ≤ (n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hj0.le _)
    have blk := count_block h hj8 n 0 (m n) 0 n2.le (Nat.le_ceil _) (Nat.ceil_lt_add_one x0).le
      (by simp) (Nat.zero_le _)
    have b1 : (((((univ : Finset (Fin N)).powersetCard n).biUnion fun S =>
        ((∅ : Finset (Fin N)).powersetCard 0 |>.biUnion fun W =>
          (regs N j).filter fun G => m n ≤ (inE G S).card ∧ 0 ≤ eUV G W S)).card : ℕ) : ℝ)
        ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard n, ∑ W ∈ Sᶜ.powersetCard 0,
          (((regs N j).filter fun G => m n ≤ (inE G S).card ∧ 0 ≤ eUV G W S).card : ℝ) := by
      refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun S _ => ?_
      refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
      rw [Nat.cast_sum]
      simp only [powersetCard_zero]
      exact le_rfl
    refine b1.trans (blk.trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
    have e : (j : ℝ) ^ (1 - 66 * ρ) = (j : ℝ) ^ (-(60 * ρ)) * (j : ℝ) ^ (1 - 6 * ρ) := by
      rw [← Real.rpow_add hj0]; ring_nf
    have q : (N : ℝ) * (j : ℝ) ^ (1 - 66 * ρ) ≤ m n := by
      have := mul_le_mul_of_nonneg_right n1 (Real.rpow_nonneg hj0.le (1 - 6 * ρ))
      refine le_trans (le_of_eq ?_) (this.trans (Nat.le_ceil _))
      rw [e, Mc]; ring
    have L1 := h.lr
    have m0 : (0 : ℝ) ≤ m n := Nat.cast_nonneg _
    rw [Nat.cast_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left q (by norm_num : (0 : ℝ) ≤ 46)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) m0
  have tot : (((regs N j).filter fun G => ∃ S : Finset (Fin N), Mc N j ρ ≤ S.card ∧ (S.card : ℝ) < 2 * Mc N j ρ ∧
        (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card).card : ℝ)
      ≤ (I.card : ℝ) * (Real.exp (-(46 * ((N : ℝ) * (j : ℝ) ^ (1 - 66 * ρ)))) * (regs N j).card) := by
    refine le_trans (Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)) ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ each
  refine tot.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hI' : (I.card : ℝ) ≤ Real.exp N := by
    have : I.card ≤ N + 1 := (card_filter_le _ _).trans (card_range _).le
    refine (Nat.cast_le.2 this).trans ?_
    push_cast
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right hI' (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have a1 : (j : ℝ) ^ (1 - 69 * ρ) ≤ (j : ℝ) ^ (1 - 66 * ρ) := h.pow_le (by linarith)
  have a2 : 1 ≤ (j : ℝ) ^ (1 - 66 * ρ) := Real.one_le_rpow h.j1 (by linarith)
  have b1 := mul_le_mul_of_nonneg_left a1 hN0.le
  have b2 := mul_le_mul_of_nonneg_left a2 hN0.le
  have b3 : 0 ≤ (N : ℝ) * (j : ℝ) ^ (1 - 66 * ρ) := mul_nonneg hN0.le (Real.rpow_nonneg hj0.le _)
  linarith only [b1, b2, b3]

/-- **(s22).** -/
lemma sum_removed (h : Big N j ρ) :
    ∑ G ∈ (regs N j).filter (fun G => ¬cfail ρ N j G ∧ cremoved ρ N j G), Real.exp (cL ρ N j G)
      ≤ Real.exp (-((j : ℝ) ^ (1 - 7 * ρ))) * (regs N j).card := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hr0 := h.r0
  have hr1 := h.r1
  -- facts on the removed set
  have facts : ∀ G ∈ (regs N j).filter (fun G => ¬cfail ρ N j G ∧ cremoved ρ N j G),
      GoodS G j ρ (goodSet ρ N j G) ∧ (goodSet ρ N j G).Nonempty := by
    intro G hG
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hG
    exact ⟨goodSet_spec h h1, h2⟩
  by_cases hj8 : N < 8 * j
  · have : (regs N j).filter (fun G => ¬cfail ρ N j G ∧ cremoved ρ N j G) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro G hG
      obtain ⟨⟨h1, _, h3⟩, hne⟩ := facts G hG
      have h2 : ((goodSet ρ N j G).card : ℝ) < 2 * Mc N j ρ := by
        have := h.M1
        linarith
      exact absurd h3 (not_le.2 (sparse_of_large h hj8 G _ h2 hne))
    rw [this, sum_empty]
    positivity
  rw [not_lt] at hj8
  set m : ℕ → ℕ := fun n => ⌈(n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ)⌉₊ with hm
  set A : ℕ → ℕ → Finset (Fin N) → Finset (Fin N) → Finset (SimpleGraph (Fin N)) := fun n R S W =>
    (regs N j).filter fun G => m n ≤ (inE G S).card ∧ R ≤ eUV G W S with hA
  set I1 := (range (N + 1)).filter fun n : ℕ => 1 ≤ n ∧ (n : ℝ) < Mc N j ρ with hI1
  set I3 : ℕ → ℕ → Finset ℕ := fun n w => (range (N * N + 1)).filter fun R : ℕ =>
    (w : ℝ) * (j : ℝ) ^ (1 - 12 * ρ) ≤ R ∧ R ≤ n * j with hI3
  set T : SimpleGraph (Fin N) → ℕ → ℕ → ℕ → ℝ := fun G n w R =>
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard n, ∑ W ∈ Sᶜ.powersetCard w,
      if G ∈ A n R S W then Real.exp ((m n : ℝ) + R) else 0 with hT
  have T0 : ∀ G n w R, 0 ≤ T G n w R := fun G n w R => sum_nonneg fun S _ => sum_nonneg fun W _ => by
    split_ifs; exacts [Real.exp_nonneg _, le_rfl]
  have pt : ∀ G ∈ (regs N j).filter (fun G => ¬cfail ρ N j G ∧ cremoved ρ N j G),
      Real.exp (cL ρ N j G) ≤ ∑ n ∈ I1, ∑ w ∈ range (N + 1), ∑ R ∈ I3 n w, T G n w R := by
    intro G hG
    obtain ⟨⟨h1, _, h3⟩, hne⟩ := facts G hG
    have hGr := (mem_filter.1 hG).1
    set S := goodSet ρ N j G with hS
    set W := Wset ρ j G S with hW
    set R := eUV G W S with hR
    have hSN : S.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
    have hWN : W.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
    have hWS : W ⊆ Sᶜ := filter_subset _ _
    have hRj : R ≤ S.card * j := by
      have e : ∀ v, rS G S v = ∑ u ∈ S, if G.Adj v u then 1 else 0 := fun v => card_filter _ _
      rw [hR, eUV]
      simp only [e]
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ j fun u _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [sum_boole, Nat.cast_id]
      have hGn := isRegular_iff_nb.1 (mem_regs.1 hGr)
      rw [← hGn u]
      refine card_le_card fun v hv => mem_nb.2 ?_
      exact ((mem_filter.1 hv).2).symm
    have hRw : (W.card : ℝ) * (j : ℝ) ^ (1 - 12 * ρ) ≤ R := by
      rw [hR, eUV, Nat.cast_sum, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2
    have hn : S.card ∈ I1 := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hSN), card_pos.2 hne, h1⟩
    have hw : W.card ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_of_le hWN)
    have hRm : R ∈ I3 S.card W.card := by
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hRj.trans ?_)), hRw, hRj⟩
      exact Nat.mul_le_mul hSN (h.jN.trans (Nat.sub_le _ _))
    have v1 : Real.exp (cL ρ N j G) ≤ T G S.card W.card R := by
      have hA' : G ∈ A S.card R S W := mem_filter.2 ⟨hGr, Nat.ceil_le.2 h3, le_rfl⟩
      have nn : ∀ S' ∈ (univ : Finset (Fin N)).powersetCard S.card,
          (0 : ℝ) ≤ ∑ W' ∈ S'ᶜ.powersetCard W.card,
            if G ∈ A S.card R S' W' then Real.exp ((m S.card : ℝ) + R) else 0 := fun S' _ =>
        sum_nonneg fun W' _ => by split_ifs; exacts [Real.exp_nonneg _, le_rfl]
      refine le_trans ?_ (single_le_sum nn (mem_powersetCard.2 ⟨subset_univ S, rfl⟩))
      refine le_trans ?_ (single_le_sum (fun W' _ => ?_) (mem_powersetCard.2 ⟨hWS, rfl⟩))
      · rw [if_pos hA', Real.exp_le_exp]
        show (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) + (R : ℝ) ≤ (m S.card : ℝ) + R
        exact add_le_add (Nat.le_ceil _) le_rfl
      · split_ifs; exacts [Real.exp_nonneg _, le_rfl]
    refine v1.trans ?_
    refine le_trans ?_ (single_le_sum (fun n _ => sum_nonneg fun w _ => sum_nonneg fun R _ => T0 G n w R) hn)
    refine le_trans ?_ (single_le_sum (fun w _ => sum_nonneg fun R _ => T0 G S.card w R) hw)
    exact single_le_sum (fun R _ => T0 G S.card W.card R) hRm
  set E : ℝ := Real.exp (-(45 * (j : ℝ) ^ (1 - 6 * ρ))) * (regs N j).card with hE
  have E0 : 0 ≤ E := by positivity
  have term : ∀ n ∈ I1, ∀ w, ∀ R ∈ I3 n w, ∑ G ∈ regs N j, T G n w R ≤ E := by
    intro n hn w R hR
    obtain ⟨_, n1, n2⟩ := mem_filter.1 hn
    obtain ⟨_, r1, r2⟩ := mem_filter.1 hR
    have x0 : 0 ≤ (n : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hj0.le _)
    have n3 : (n : ℝ) ≤ 2 * Mc N j ρ := by
      have := h.M1
      linarith
    have blk := count_block h hj8 n w (m n) R n3 (Nat.le_ceil _) (Nat.ceil_lt_add_one x0).le r1 r2
    have e : ∑ G ∈ regs N j, T G n w R
        = Real.exp ((m n : ℝ) + R) * ∑ S ∈ (univ : Finset (Fin N)).powersetCard n, ∑ W ∈ Sᶜ.powersetCard w,
          ((A n R S W).card : ℝ) := by
      simp only [hT]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun W _ => ?_
      rw [sum_ite_mem, inter_eq_right.2 (show A n R S W ⊆ regs N j from filter_subset _ _), sum_const,
        nsmul_eq_mul, mul_comm]
    rw [e]
    refine (mul_le_mul_of_nonneg_left blk (Real.exp_nonneg _)).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    have q : (j : ℝ) ^ (1 - 6 * ρ) ≤ m n := by
      refine le_trans ?_ (Nat.le_ceil _)
      exact le_mul_of_one_le_left (Real.rpow_nonneg hj0.le _) (by exact_mod_cast n1)
    have L1 := h.lr
    have s0 : (0 : ℝ) ≤ (m n : ℝ) + R := by positivity
    have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (show (46 : ℝ) ≤ 46 * (ρ * Real.log j) by linarith) s0
    linarith only [this, q, R0]
  have tot : ∑ G ∈ (regs N j).filter (fun G => ¬cfail ρ N j G ∧ cremoved ρ N j G), Real.exp (cL ρ N j G)
      ≤ (N : ℝ) ^ 6 * E := by
    refine (sum_le_sum pt).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ =>
      sum_nonneg fun n _ => sum_nonneg fun w _ => sum_nonneg fun R _ => T0 G n w R).trans ?_
    rw [sum_comm]
    have s1 : ∀ n ∈ I1, ∑ G ∈ regs N j, ∑ w ∈ range (N + 1), ∑ R ∈ I3 n w, T G n w R
        ≤ ((N + 1 : ℕ) : ℝ) * (((N * N + 1 : ℕ) : ℝ) * E) := by
      intro n hn
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ (((N * N + 1 : ℕ) : ℝ) * E) fun w _ => ?_).trans
        (le_of_eq (by rw [card_range, nsmul_eq_mul]))
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ E fun R hR => term n hn w R hR).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) E0
      exact (card_filter_le _ _).trans (card_range _).le
    refine (sum_le_card_nsmul _ _ _ s1).trans ?_
    rw [nsmul_eq_mul]
    have c1 : I1.card ≤ N := by
      have : I1 ⊆ Icc 1 N := fun n hn => by
        obtain ⟨h1, h2, _⟩ := mem_filter.1 hn
        exact mem_Icc.2 ⟨h2, Nat.lt_succ_iff.1 (mem_range.1 h1)⟩
      exact (card_le_card this).trans (by simp)
    have c2 : N * ((N + 1) * (N * N + 1)) ≤ N ^ 6 := by
      have h100 := h.N100
      have a : N + 1 ≤ N * N := by nlinarith
      have b : N * N + 1 ≤ N * N * N := by nlinarith
      calc N * ((N + 1) * (N * N + 1)) ≤ N * ((N * N) * (N * N * N)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)
        _ = N ^ 6 := by ring
    have c3 : (I1.card : ℝ) * (((N + 1 : ℕ) : ℝ) * ((N * N + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ 6 := by
      exact_mod_cast (Nat.mul_le_mul_right _ c1).trans c2
    have := mul_le_mul_of_nonneg_right c3 E0
    linarith only [this]
  refine tot.trans ?_
  rw [hE, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have e : (N : ℝ) ^ 6 = Real.exp (6 * Real.log N) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
  rw [e, ← Real.exp_add, Real.exp_le_exp]
  have a1 : (j : ℝ) ^ (1 - 7 * ρ) ≤ (j : ℝ) ^ (1 - 6 * ρ) := h.pow_le (by linarith)
  have a2 : 1000000 * Real.log j ≤ (j : ℝ) ^ (1 - 6 * ρ) := h.lj2.trans (h.pow_le (by linarith))
  have l0 : 0 ≤ Real.log j := Real.log_nonneg h.j1
  have a3 := h.lg
  linarith only [a1, a2, a3, l0]

/-! ## `CleaningStep` -/

lemma big_eventually (hr0 : 0 < ρ) (hr1 : ρ < 1 / 500) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j, bN N ≤ j → j ≤ N - 1 → Big N j ρ := by
  have cast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have rp : ∀ a : ℝ, 0 < a → Tendsto (fun j : ℕ => (j : ℝ) ^ a) atTop atTop := fun a ha =>
    (tendsto_rpow_atTop ha).comp cast
  have lg : Tendsto (fun j : ℕ => Real.log j) atTop atTop := Real.tendsto_log_atTop.comp cast
  have small : ∀ a c : ℝ, 0 < a → 0 < c → ∀ᶠ j : ℕ in atTop, c * Real.log j ≤ (j : ℝ) ^ a := by
    intro a c ha hc
    have := ((isLittleO_log_rpow_atTop ha).def (inv_pos.2 hc))
    filter_upwards [cast.eventually this, eventually_ge_atTop 1] with j hj h1
    have l0 : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast h1)
    rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hj
    rwa [le_inv_mul_iff₀ hc] at hj
  have ev : ∀ᶠ j : ℕ in atTop, 100 ≤ j ∧ (100000 : ℝ) ≤ (j : ℝ) ^ ρ ∧ 201 ≤ ρ * (j : ℝ) ^ (1 / 2 : ℝ) ∧
      1000000 * Real.log j ≤ (j : ℝ) ^ (1 / 2 : ℝ) ∧ 1 ≤ ρ * Real.log j ∧
      4 * (1 + 201 * Real.log j) ≤ (j : ℝ) ^ ρ ∧ 200 * Real.log 2 ≤ Real.log j := by
    filter_upwards [eventually_ge_atTop 100, (rp ρ hr0).eventually_ge_atTop 100000,
      (rp (1 / 2) (by norm_num)).eventually_ge_atTop (201 / ρ), small (1 / 2) 1000000 (by norm_num) (by norm_num),
      lg.eventually_ge_atTop (1 / ρ), small ρ 808 hr0 (by norm_num), lg.eventually_ge_atTop 4,
      lg.eventually_ge_atTop (200 * Real.log 2)] with j h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, h2, ?_, h4, ?_, by linarith, h8⟩
    · rw [div_le_iff₀ hr0] at h3; linarith
    · rw [div_le_iff₀ hr0] at h5; linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ev
  have hb : ∀ᶠ N : ℕ in atTop, (J : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) :=
    (rp (1 / 200) (by norm_num)).eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hb
  refine ⟨max N₁ 100, fun N hN j hbj hj => ?_⟩
  have hN100 : 100 ≤ N := (le_max_right _ _).trans hN
  have hbJ : J ≤ bN N := Nat.le_floor (hN₁ N ((le_max_left _ _).trans hN))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hJ j (hbJ.trans hbj)
  refine ⟨hr0, hr1, hj, hN100, h1, h2, ?_, h3, h4, h5, h6⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by
    have a : (N : ℝ) ^ ((1 : ℝ) / 200) < bN N + 1 := Nat.lt_floor_add_one _
    have b : (bN N : ℝ) + 1 ≤ 2 * j := by
      exact_mod_cast (by omega : bN N + 1 ≤ 2 * j)
    exact (a.trans_le b).le
  have := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hroot
  rw [Real.log_rpow hN0, Real.log_mul two_ne_zero hj0.ne'] at this
  linarith

/-- **`CleaningStep` holds** with the removed set, the failure event and `L_S` defined above. -/
theorem cleaningStep (Dev : (N j a : ℕ) → SimpleGraph (Fin N) → ℝ) (hr0 : 0 < ρ) (hr1 : ρ < 1 / 500) :
    CleaningStep (cleanData Dev ρ) ρ := by
  obtain ⟨N₀, hN₀⟩ := big_eventually hr0 hr1
  refine ⟨N₀, fun N hN j hbj hj he => ?_⟩
  have h := hN₀ N hN j hbj hj
  have hj0 := h.j0
  have hN0 := h.N0
  have div_le : ∀ (a c : ℝ), 0 ≤ c → a ≤ c * (regs N j).card → a / (regs N j).card ≤ c := by
    intro a c hc hac
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hc hac
  refine ⟨fun G _ => ?_, fun G _ hf => ?_, ?_, ?_⟩
  · show 0 ≤ cL ρ N j G
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hj0.le _)) (Nat.cast_nonneg _)
  · have g := goodSet_spec h (show ¬cfail ρ N j G from hf)
    have er : ∀ S v, rdeg G S v = rS G S v := fun S v => by
      unfold rdeg rS
      refine congrArg card (Finset.ext fun w => ?_)
      rw [mem_filter, mem_filter, SimpleGraph.mem_neighborSet]
    refine ⟨⟨g.1.le, ?_, fun v hv => ?_⟩, ?_⟩
    · intro x y
      have e : ∀ u v : Fin N, G.adjMatrix ℝ u v / (j : ℝ) - 1 / (N : ℝ) = Bm G j u v := fun u v => by
        rw [Bm, SimpleGraph.adjMatrix_apply]
      simp only [e]
      exact g.2.1.2 x y
    · show (rdeg G (goodSet ρ N j G) v : ℝ) ≤ _
      rw [er]
      exact g.2.1.1 v hv
    · show cL ρ N j G = Ls j ρ G (goodSet ρ N j G)
      unfold cL Ls Wset eUV
      simp only [er, Nat.cast_sum]
  · unfold avg
    refine div_le _ _ (Real.exp_nonneg _) ?_
    show ∑ G ∈ regs N j, (if cfail ρ N j G then (1 : ℝ) else 0) ≤ _
    rw [sum_boole]
    set F1 := (regs N j).filter fun G => ∃ U V : Finset (Fin N), Mc N j ρ ≤ (U ∪ V).card ∧
      (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V| with hF1
    set F2 := (regs N j).filter fun G => ∃ S : Finset (Fin N), Mc N j ρ ≤ S.card ∧
      (S.card : ℝ) < 2 * Mc N j ρ ∧ (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card with hF2
    have sub : (regs N j).filter (cfail ρ N j) ⊆ F1 ∪ F2 := by
      intro G hG
      obtain ⟨hGr, hf⟩ := mem_filter.1 hG
      rw [mem_union, hF1, hF2, mem_filter, mem_filter]
      by_contra c
      rw [not_or] at c
      apply hf
      refine exists_goodS (mem_regs.1 hGr) h (fun U V hs => ?_) (fun S a b => ?_)
      · by_contra d
        exact c.1 ⟨hGr, U, V, hs, not_le.1 d⟩
      · by_contra d
        exact c.2 ⟨hGr, S, a, b, not_lt.1 d⟩
    have c1 := count_pairs h he
    have c2 := count_dense h
    rw [← hF1] at c1
    rw [← hF2] at c2
    have s : (((regs N j).filter (cfail ρ N j)).card : ℝ) ≤ F1.card + F2.card := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    have two : 2 * Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 69 * ρ)))
        ≤ Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 70 * ρ))) := by
      have e : (j : ℝ) ^ (1 - 69 * ρ) = (j : ℝ) ^ ρ * (j : ℝ) ^ (1 - 70 * ρ) := by
        rw [← Real.rpow_add hj0]; ring_nf
      have a1 : 1 ≤ (j : ℝ) ^ (1 - 70 * ρ) := Real.one_le_rpow h.j1 (by linarith)
      have a2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      refine (mul_le_mul_of_nonneg_right a2 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, e]
      have N1 : (1 : ℝ) ≤ N := by
        have := h.N100
        exact_mod_cast (by omega : 1 ≤ N)
      have m1 := mul_le_mul_of_nonneg_right h.pw (zero_le_one.trans a1)
      have m2 := mul_le_mul_of_nonneg_left m1 hN0.le
      have m3 := mul_le_mul N1 a1 zero_le_one hN0.le
      linarith only [m2, m3]
    have := mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) (regs N j).card)
    linarith only [s, c1, c2, this]
  · unfold avg
    refine div_le _ _ (Real.exp_nonneg _) ?_
    show ∑ G ∈ regs N j, (if ¬cfail ρ N j G ∧ cremoved ρ N j G then Real.exp (cL ρ N j G) else 0) ≤ _
    rw [← sum_filter]
    exact sum_removed h

end

end BoundedDegree.Local
