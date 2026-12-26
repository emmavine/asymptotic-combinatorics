module

public import LatinSeq.Inclusion.Expansion
public import LatinSeq.Variance.Excess

@[expose] public section

/-!
# The variance of the number of copies of a pattern

`stepCountVariance : CentredMoments → CountVariance`. The count is a combination of the sums `ST T` of the centred
monomials of the sets of edges `T ⊆ H`. For `|T| ≤ 2`, `ST T` is constant on the `j`-regular graphs (`ST_const`); for
`|T| ≥ 3` its second moment is small (`ST_sq`).
-/

namespace LatinSeq.Moments

open Finset Equiv Filter
open OneFactorizations.Variance (ov)
open scoped Classical Topology

noncomputable section

variable {n j v w : ℕ}

/-- The pairs of embeddings of the two sides of a pattern. -/
abbrev Emb (v w n : ℕ) := (Fin v ↪ Fin n) × (Fin w ↪ Fin n)

/-- The sum over the injective maps of the centred monomials of `T`. -/
def ST (j : ℕ) (T : Pat v w) (G : Bip n) : ℝ := ∑ Φ : Emb v w n, aH j (T.map (em Φ.1 Φ.2)) G

/-! ## At most two edges -/

/-- The average over the relabellings of a graph. -/
def OL (G : Bip n) : (Bip n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ στ : Perm (Fin n) × Perm (Fin n), f (rl στ.1 στ.2 G)) / Fintype.card (Perm (Fin n) × Perm (Fin n))
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc, RingHom.id_apply]

lemma OL_const (G : Bip n) (c : ℝ) : OL G (fun _ => c) = c := by
  have : (Fintype.card (Perm (Fin n) × Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ στ : Perm (Fin n) × Perm (Fin n), c) / _ = c
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma exch_OL {G : Bip n} (hG : G ∈ regs n j) : Exch n j (OL G) := by
  refine ⟨fun f g h => ?_, fun σ τ f => ?_⟩
  · exact congrArg (fun x : ℝ => x / (Fintype.card (Perm (Fin n) × Perm (Fin n)) : ℝ)) (sum_congr rfl fun στ _ => h _ (rl_mem hG _ _))
  · refine congrArg (fun x : ℝ => x / (Fintype.card (Perm (Fin n) × Perm (Fin n)) : ℝ)) ?_
    exact _root_.Equiv.sum_comp (Equiv.mulRight (σ, τ)) fun στ : Perm (Fin n) × Perm (Fin n) => f (rl στ.1 στ.2 G)

/-- At most two edges: every invariant functional gives the same moment. -/
lemma Exch.eq_EL {P : (Bip n → ℝ) →ₗ[ℝ] ℝ} (hP : Exch n j P) (one : P (fun _ => 1) = 1) (hjn : j ≤ n) (hn : 2 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : S.card ≤ 2) : P (aH j S) = EL n j (aH j S) := by
  have one' : EL n j (fun _ => 1) = 1 := EL_const hjn 1
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
  · obtain rfl := card_eq_zero.1 h
    have e : aH j (∅ : Finset (Fin n × Fin n)) = fun _ => 1 := funext fun G => aH_empty G
    rw [e, one, one']
  · obtain ⟨e, rfl⟩ := card_eq_one.1 h
    have e' : aH j {e} = fun G => cen j G e := funext fun G => prod_singleton _ _
    rw [e', hP.one, exch_EL.one]
  · by_cases hc : (∃ x, ∀ e ∈ S, e.1 = x) ∨ ∃ y, ∀ e ∈ S, e.2 = y
    · rw [(hP.pair one hn h).1 hc, (exch_EL.pair one' hn h).1 hc]
    · rw [(hP.pair one hn h).2 hc, (exch_EL.pair one' hn h).2 hc]

lemma ST_rl (T : Pat v w) (σ τ : Perm (Fin n)) (G : Bip n) : ST j T (rl σ τ G) = ST j T G := by
  unfold ST
  refine Eq.trans ?_ ((Equiv.prodCongr (Equiv.embeddingCongr (Equiv.refl (Fin v)) σ)
    (Equiv.embeddingCongr (Equiv.refl (Fin w)) τ)).sum_comp fun Φ : Emb v w n => aH j (T.map (em Φ.1 Φ.2)) G)
  refine sum_congr rfl fun Φ _ => ?_
  rw [aH, aH, prod_map, prod_map]
  rfl

/-- `ST T` is constant on the regular graphs if `T` has at most two edges. -/
lemma ST_const (hjn : j ≤ n) (hn : 2 ≤ n) {T : Pat v w} (hT : T.card ≤ 2) {G : Bip n} (hG : G ∈ regs n j) :
    ST j T G = EL n j (ST j T) := by
  have h1 : OL G (ST j T) = ST j T G := by
    rw [← OL_const G (ST j T G)]
    exact congrArg (fun x : ℝ => x / (Fintype.card (Perm (Fin n) × Perm (Fin n)) : ℝ))
      (sum_congr rfl fun στ _ => ST_rl T _ _ G)
  have h2 : ∀ P : (Bip n → ℝ) →ₗ[ℝ] ℝ, P (ST j T) = ∑ Φ : Emb v w n, P (aH j (T.map (em Φ.1 Φ.2))) := fun P =>
    P_sum P univ fun (Φ : Emb v w n) => aH j (T.map (em Φ.1 Φ.2))
  rw [← h1, h2, h2]
  exact sum_congr rfl fun Φ _ => (exch_OL hG).eq_EL (OL_const G 1) hjn hn (by rwa [card_map])

/-! ## At least three edges -/

/-- The moment of two copies. -/
lemma two_copies {C : ℝ} {E : ℕ} (h : Mm C E n j) (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {A B : Finset (Fin n × Fin n)} {t : ℕ} (hA : A.card = t) (hB : B.card = t) (hE : 2 * t ≤ E) :
    |EL n j fun G => aH j A G * aH j B G| ≤
      4 ^ t * C * (pdens n j ^ (2 * t) * ((j : ℝ)⁻¹) ^ t * (n : ℝ) ^ (A ∩ B).card) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp := pdens_pos hj1 hjn
  set σ := (A ∩ B).card with hσ
  have c1 : (A ∪ B).card + σ = 2 * t := by rw [card_union_add_card_inter, hA, hB]; ring
  have hσt : σ ≤ t := hA ▸ card_le_card inter_subset_left
  set μ : Fin n × Fin n → ℕ := fun e => (if e ∈ A then 1 else 0) + if e ∈ B then 1 else 0 with hμ
  have e1 : (fun G : Bip n => aH j A G * aH j B G) = fun G => ∏ e ∈ A ∪ B, cen j G e ^ μ e := by
    ext G
    have q : ∀ D : Finset (Fin n × Fin n), D ⊆ A ∪ B →
        aH j D G = ∏ e ∈ A ∪ B, cen j G e ^ (if e ∈ D then 1 else 0) := by
      intro D hD
      rw [aH, ← prod_subset hD]
      · exact prod_congr rfl fun e he => by rw [if_pos he, pow_one]
      · exact fun e _ he => by rw [if_neg he, pow_zero]
    rw [q A subset_union_left, q B subset_union_right, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ => (pow_add _ _ _).symm
  have hμ1 : ∀ e ∈ A ∪ B, 1 ≤ μ e := by
    intro e he
    simp only [hμ]
    rcases mem_union.1 he with h | h
    · rw [if_pos h]; omega
    · rw [if_pos h]; omega
  have sing : ((A ∪ B).filter fun e => μ e = 1) = (A ∪ B) \ (A ∩ B) := by
    ext e
    simp only [mem_filter, mem_sdiff, mem_inter, mem_union, hμ]
    by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ B <;> simp [h1, h2]
  have csing : ((A ∪ B).filter fun e => μ e = 1).card = 2 * (t - σ) := by
    rw [sing, card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]; omega
  have key := h.prod_pow hC hj1 hjn (A ∪ B) (by omega) μ hμ1
  rw [← e1, csing] at key
  refine key.trans ?_
  have pw : pdens n j ^ (A ∪ B).card * ((j : ℝ)⁻¹) ^ ((2 * (t - σ) + 1) / 2) =
      pdens n j ^ (2 * t) * ((j : ℝ)⁻¹) ^ t * (n : ℝ) ^ σ := by
    have a1 : (2 * (t - σ) + 1) / 2 = t - σ := by omega
    have a2 : pdens n j ^ (2 * t) = pdens n j ^ (A ∪ B).card * pdens n j ^ σ := by rw [← pow_add, c1]
    have a3 : ((j : ℝ)⁻¹) ^ t = ((j : ℝ)⁻¹) ^ (t - σ) * ((j : ℝ)⁻¹) ^ σ := by
      rw [← pow_add]; congr 1; omega
    have a4 : pdens n j ^ σ * ((j : ℝ)⁻¹) ^ σ * (n : ℝ) ^ σ = 1 := by
      rw [← mul_pow, ← mul_pow]
      have : pdens n j * (j : ℝ)⁻¹ * n = 1 := by unfold pdens; field_simp
      rw [this, one_pow]
    rw [a1, a2, a3]
    linear_combination (-(pdens n j ^ (A ∪ B).card * ((j : ℝ)⁻¹) ^ (t - σ))) * a4
  rw [pw, mul_assoc (4 ^ t : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- The constant of the sum over the overlaps. -/
def ovC (v : ℕ) : ℝ := ∑ k ∈ range (v + 1), (v.choose k : ℝ) * (v : ℝ) ^ k

lemma ovC_nonneg (v : ℕ) : 0 ≤ ovC v := sum_nonneg fun _ _ => by positivity

lemma sum_ov (hn : 0 < n) (v : ℕ) :
    ∑ φ : Fin v ↪ Fin n, ∑ ψ : Fin v ↪ Fin n, (n : ℝ) ^ ov φ ψ ≤ ovC v * (n : ℝ) ^ (2 * v) := by
  refine (sum_le_card_nsmul _ _ _ fun φ _ =>
    OneFactorizations.CentredMoments.sum_pow_ov v n hn φ).trans ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h : ((n.descFactorial v : ℕ) : ℝ) ≤ (n : ℝ) ^ v := by exact_mod_cast Nat.descFactorial_le_pow n v
  have := ovC_nonneg v
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [two_mul, pow_add]; unfold ovC; ring

/-- The common edges of two copies. -/
lemma inter_le {T : Pat v w} {κ : ℕ}
    (hκ : ∀ S ⊆ T, S.card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card + κ) (Φ Ψ : Emb v w n) :
    (T.map (em Φ.1 Φ.2) ∩ T.map (em Ψ.1 Ψ.2)).card ≤ ov Φ.1 Ψ.1 + ov Φ.2 Ψ.2 + κ := by
  set S := T.filter fun e => em Ψ.1 Ψ.2 e ∈ T.map (em Φ.1 Φ.2) with hS
  have h1 : T.map (em Φ.1 Φ.2) ∩ T.map (em Ψ.1 Ψ.2) ⊆ S.map (em Ψ.1 Ψ.2) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    obtain ⟨e, he, rfl⟩ := mem_map.1 hx2
    exact mem_map_of_mem _ (mem_filter.2 ⟨he, hx1⟩)
  have h2 := (card_le_card h1).trans_eq (card_map _)
  have h3 := hκ S (filter_subset _ _)
  have h4 : (S.image Prod.fst).card ≤ ov Φ.1 Ψ.1 := by
    refine card_le_card fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    obtain ⟨e', _, h'⟩ := mem_map.1 (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, e'.1, congrArg Prod.fst h'⟩
  have h5 : (S.image Prod.snd).card ≤ ov Φ.2 Ψ.2 := by
    refine card_le_card fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    obtain ⟨e', _, h'⟩ := mem_map.1 (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, e'.2, congrArg Prod.snd h'⟩
  omega

/-- The second moment of `ST T`. -/
lemma ST_sq {C : ℝ} {E : ℕ} (h : Mm C E n j) (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hjn : j ≤ n) {T : Pat v w}
    (hE : 2 * T.card ≤ E) {κ : ℕ}
    (hκ : ∀ S ⊆ T, S.card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card + κ) :
    EL n j (fun G => ST j T G ^ 2) ≤ 4 ^ T.card * C * (ovC v * ovC w) *
      (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w))) := by
  have hn : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 := pdens_nonneg (n := n) (j := j)
  set X : ℝ := 4 ^ T.card * C * (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card) with hX
  have X0 : 0 ≤ X := by positivity
  have e1 : (fun G : Bip n => ST j T G ^ 2) = fun G => ∑ Φ : Emb v w n, ∑ Ψ : Emb v w n,
      aH j (T.map (em Φ.1 Φ.2)) G * aH j (T.map (em Ψ.1 Ψ.2)) G := by
    ext G; rw [ST, sq, sum_mul_sum]
  rw [e1, P_sum _ _ fun (Φ : Emb v w n) G => ∑ Ψ : Emb v w n,
      aH j (T.map (em Φ.1 Φ.2)) G * aH j (T.map (em Ψ.1 Ψ.2)) G]
  have each : ∀ Φ Ψ : Emb v w n, EL n j (fun G => aH j (T.map (em Φ.1 Φ.2)) G * aH j (T.map (em Ψ.1 Ψ.2)) G) ≤
      X * (n : ℝ) ^ κ * ((n : ℝ) ^ ov Φ.1 Ψ.1 * (n : ℝ) ^ ov Φ.2 Ψ.2) := by
    intro Φ Ψ
    refine (le_abs_self _).trans ((two_copies h hC hj1 hjn (t := T.card) (card_map _) (card_map _) hE).trans ?_)
    rw [← mul_assoc, mul_assoc X, ← pow_add, ← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 ?_) X0
    have := inter_le hκ Φ Ψ
    omega
  have step : ∀ Φ : Emb v w n, EL n j (fun G => ∑ Ψ : Emb v w n,
      aH j (T.map (em Φ.1 Φ.2)) G * aH j (T.map (em Ψ.1 Ψ.2)) G) ≤
      ∑ Ψ : Emb v w n, X * (n : ℝ) ^ κ * ((n : ℝ) ^ ov Φ.1 Ψ.1 * (n : ℝ) ^ ov Φ.2 Ψ.2) := by
    intro Φ
    rw [P_sum _ _ fun (Ψ : Emb v w n) G => aH j (T.map (em Φ.1 Φ.2)) G * aH j (T.map (em Ψ.1 Ψ.2)) G]
    exact sum_le_sum fun Ψ _ => each Φ Ψ
  refine (sum_le_sum fun Φ _ => step Φ).trans ?_
  have fac : ∑ Φ : Emb v w n, ∑ Ψ : Emb v w n, X * (n : ℝ) ^ κ * ((n : ℝ) ^ ov Φ.1 Ψ.1 * (n : ℝ) ^ ov Φ.2 Ψ.2) =
      X * (n : ℝ) ^ κ * ((∑ φ : Fin v ↪ Fin n, ∑ ψ : Fin v ↪ Fin n, (n : ℝ) ^ ov φ ψ) *
        ∑ φ : Fin w ↪ Fin n, ∑ ψ : Fin w ↪ Fin n, (n : ℝ) ^ ov φ ψ) := by
    simp only [← mul_sum]
    congr 1
    rw [sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun φ _ => sum_congr rfl fun φ' _ => ?_
    rw [sum_mul_sum, Fintype.sum_prod_type]
  rw [fac]
  have s0 : 0 ≤ ∑ φ : Fin w ↪ Fin n, ∑ ψ : Fin w ↪ Fin n, (n : ℝ) ^ ov φ ψ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have o0 := ovC_nonneg v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (sum_ov hn v) (sum_ov hn w) s0 (by positivity))
    (by positivity)).trans_eq ?_
  rw [hX, pow_add _ κ, mul_add 2 v w, pow_add _ (2 * v)]; ring

/-! ## The variance -/

/-- The variance is at most the second moment about any constant. -/
lemma var_le (hjn : j ≤ n) (f : Bip n → ℝ) (c : ℝ) :
    EL n j (fun G => (f G - EL n j f) ^ 2) ≤ EL n j fun G => (f G - c) ^ 2 := by
  set m := EL n j f with hm
  have e : (fun G => (f G - c) ^ 2) = fun G => (f G - m) ^ 2 + (2 * (m - c) * f G + (c ^ 2 - m ^ 2)) := by
    ext G; ring
  rw [e, P_add _ (fun G => (f G - m) ^ 2), P_add _ (fun G => 2 * (m - c) * f G), P_mul _ _ f, EL_const hjn, ← hm]
  nlinarith [sq_nonneg (m - c)]

lemma inj_expand (H : Pat v w) (G : Bip n) :
    inj H G = ∑ T ∈ H.powerset, pdens n j ^ (H.card - T.card) * ST j T G := by
  unfold inj ST
  rw [← sum_boole]
  simp only [copy_expand (j := j)]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => (mul_sum _ _ _).symm

theorem stepCountVariance : StepCountVariance := by
  intro cm v w H hH
  obtain ⟨C, A, hC, hm⟩ := mom_all cm (2 * H.card)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set D : ℝ := 4 ^ H.card * C * (ovC v * ovC w) with hD
  have oo : 0 ≤ ovC v * ovC w := mul_nonneg (ovC_nonneg v) (ovC_nonneg w)
  have D0 : 0 ≤ D := by positivity
  refine ⟨2 ^ H.card * (2 ^ H.card * D), by positivity, ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 2, eventually_ge_atTop (max A 2)] with n hb hn j hbj hjn
  have hj1 : 1 ≤ j := by omega
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have mom := hm n j hnA hj1 hjn
  have hp := pdens_pos hj1 hjn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hi1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set κ := H.card + comps H - (v + w + 1) with hκ
  set R : ℝ := ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3 with hR
  have R0 : 0 ≤ R := by positivity
  set a : Pat v w → ℝ := fun T => pdens n j ^ (H.card - T.card) with ha
  set c : Pat v w → ℝ := fun T => if T.card ≤ 2 then EL n j (ST j T) else 0 with hc
  -- one term
  have each : ∀ T ∈ H.powerset, EL n j (fun G => (a T * (ST j T G - c T)) ^ 2) ≤ D * R := by
    intro T hT
    have hsub := mem_powerset.1 hT
    have hTc := card_le_card hsub
    by_cases h2 : T.card ≤ 2
    · have z : EL n j (fun G => (a T * (ST j T G - c T)) ^ 2) = EL n j fun _ => 0 := by
        refine EL_congr fun G hG => ?_
        simp only [hc, if_pos h2, ST_const hjn hn2 h2 hG, sub_self, mul_zero]
        norm_num
      rw [z, P_zero]
      positivity
    · have e : (fun G : Bip n => (a T * (ST j T G - c T)) ^ 2) = fun G => a T ^ 2 * ST j T G ^ 2 := by
        ext G; simp only [hc, if_neg h2, sub_zero]; ring
      rw [e, P_mul _ _ fun G => ST j T G ^ 2]
      have sq := ST_sq mom hC0 hj1 hjn (T := T) (by omega) (κ := κ) fun S hS => by
        have := excess hH (hS.trans hsub); omega
      refine (mul_le_mul_of_nonneg_left sq (sq_nonneg _)).trans ?_
      have q1 : (4 : ℝ) ^ T.card * C * (ovC v * ovC w) ≤ D := by
        rw [hD]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hTc) hC0) oo
      have q2 : a T ^ 2 * (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w))) ≤ R := by
        have p1 : a T ^ 2 * pdens n j ^ (2 * T.card) = pdens n j ^ (2 * H.card) := by
          simp only [ha]
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have p2 : ((j : ℝ)⁻¹) ^ T.card ≤ ((j : ℝ)⁻¹) ^ 3 := pow_le_pow_of_le_one (by positivity) hi1 (by omega)
        have p3 : pdens n j ^ (2 * H.card) * (n : ℝ) ^ (κ + 2 * (v + w)) ≤
            ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n) ^ 2 := by
          rw [pdens, div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow,
            ← pow_mul, ← pow_mul]
          have : (n : ℝ) ^ (κ + 2 * (v + w)) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (comps H * 2) * (n : ℝ) ^ (2 * H.card) := by
            rw [← pow_add, ← pow_add]
            exact pow_le_pow_right₀ hn1 (by omega)
          calc (j : ℝ) ^ (2 * H.card) * (n : ℝ) ^ (κ + 2 * (v + w)) * (n : ℝ) ^ 2
              = (j : ℝ) ^ (2 * H.card) * ((n : ℝ) ^ (κ + 2 * (v + w)) * (n : ℝ) ^ 2) := by ring
            _ ≤ (j : ℝ) ^ (2 * H.card) * ((n : ℝ) ^ (comps H * 2) * (n : ℝ) ^ (2 * H.card)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by rw [mul_comm H.card 2]; ring
        calc a T ^ 2 * (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w)))
            = (pdens n j ^ (2 * H.card) * (n : ℝ) ^ (κ + 2 * (v + w))) * ((j : ℝ)⁻¹) ^ T.card := by
              rw [← p1]; ring
          _ ≤ _ := mul_le_mul p3 p2 (by positivity) (by positivity)
      have q3 : 0 ≤ a T ^ 2 * (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w))) := by
        positivity
      calc a T ^ 2 * (4 ^ T.card * C * (ovC v * ovC w) *
            (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w))))
          = (4 ^ T.card * C * (ovC v * ovC w)) *
            (a T ^ 2 * (pdens n j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ T.card * (n : ℝ) ^ (κ + 2 * (v + w)))) := by ring
        _ ≤ D * R := mul_le_mul q1 q2 q3 D0
  -- the sum
  change EL n j (fun G => (inj H G - EL n j (inj H)) ^ 2) ≤ _
  refine (var_le hjn (inj H) (∑ T ∈ H.powerset, a T * c T)).trans ?_
  have cs : ∀ G : Bip n, (inj H G - ∑ T ∈ H.powerset, a T * c T) ^ 2 ≤
      2 ^ H.card * ∑ T ∈ H.powerset, (a T * (ST j T G - c T)) ^ 2 := by
    intro G
    have e : inj H G - ∑ T ∈ H.powerset, a T * c T = ∑ T ∈ H.powerset, a T * (ST j T G - c T) := by
      rw [inj_expand (j := j), ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by simp only [ha]; ring
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [card_powerset]; push_cast; rfl
  refine (EL_mono fun G _ => cs G).trans ?_
  rw [P_mul _ _ fun G => ∑ T ∈ H.powerset, (a T * (ST j T G - c T)) ^ 2,
    P_sum _ _ fun T G => (a T * (ST j T G - c T)) ^ 2]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ each) (by positivity)).trans_eq ?_
  rw [card_powerset, nsmul_eq_mul, hR]; push_cast; ring

/-- The variance of the Taylor polynomial. -/
theorem stepTaylorVariance : StepTaylorVariance := by
  intro cv tpl L
  obtain ⟨K, v, w, H, -, hex, C, hT⟩ := tpl L
  choose D hD0 hD using fun i => cv (v i) (w i) (H i) (hex i)
  refine ⟨K * ∑ i, |C| ^ 2 * D i, mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => mul_nonneg (by positivity) (hD0 i)),
    ?_⟩
  filter_upwards [hT, eventually_all.2 hD, eventually_ge_atTop 1] with n hT hD hn j hbj hjn
  obtain ⟨κ, c, hc, hP⟩ := hT j hbj hjn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change EL n j (fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) ≤ _
  refine (var_le hjn _ (κ + ∑ i, c i * EL n j (inj (H i)))).trans ?_
  have cs : ∀ G ∈ regs n j, (Ptaylor L n j G - (κ + ∑ i, c i * EL n j (inj (H i)))) ^ 2 ≤
      K * ∑ i, c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2 := by
    intro G hG
    have e : Ptaylor L n j G - (κ + ∑ i, c i * EL n j (inj (H i))) =
        ∑ i, c i * (inj (H i) G - EL n j (inj (H i))) := by
      rw [hP G hG, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [card_univ, Fintype.card_fin]
    simp only [mul_pow]
  refine (EL_mono cs).trans ?_
  rw [P_mul _ _ fun G => ∑ i, c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2,
    P_sum _ _ fun i G => c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [P_mul _ _ fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2]
  have h1 : EL n j (fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2) ≤
      D i * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3 := hD i j (by omega) hjn
  have h2 : (|c i| * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n)) ^ 2 ≤ |C| ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← mul_div_assoc, div_le_iff₀ hn0, ← mul_assoc]
    exact (hc i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hn0.le)
  have hDi := hD0 i
  calc c i ^ 2 * EL n j (fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2)
      ≤ c i ^ 2 * (D i * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (|c i| * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n)) ^ 2 * (D i * ((j : ℝ)⁻¹) ^ 3) := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ |C| ^ 2 * (D i * ((j : ℝ)⁻¹) ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end

end LatinSeq.Moments
