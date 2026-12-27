module

public import LatinSeq.MeanUpper.Pairs
public import LatinSeq.Variance.Count

@[expose] public section

/-!
# The copies of a pattern created by a perfect matching

* `new_moment`: the fourth moment of the number of new copies;
* `mean_shift`: the mean number of copies at the degrees `j - 1` and `j`.
-/

namespace LatinSeq.MeanUpper

open Finset Equiv Filter LatinSeq.Moments
open LatinSeq.Counting (mg)
open scoped Classical Topology

noncomputable section

variable {n j v w : ℕ}

/-- The edges of a copy. -/
def Eg (H : Pat v w) (Φ : Emb v w n) : Finset (Fin n × Fin n) := H.map (em Φ.1 Φ.2)

lemma card_Eg (H : Pat v w) (Φ : Emb v w n) : (Eg H Φ).card = H.card := card_map _

/-! ## Weighted sums over the copies -/

lemma sum_ovA (hn : 0 < n) {A : Finset (Fin n)} {a : ℕ} (hA : A.card ≤ a) (v : ℕ) :
    ∑ φ : Fin v ↪ Fin n, (n : ℝ) ^ (univ.filter fun x => φ x ∈ A).card ≤ ((a + 1) * n) ^ v := by
  have h1 : ∑ φ : Fin v ↪ Fin n, (n : ℝ) ^ (univ.filter fun x => φ x ∈ A).card ≤
      ∑ g : Fin v → Fin n, (n : ℝ) ^ (univ.filter fun x => g x ∈ A).card := by
    have e := sum_map (univ : Finset (Fin v ↪ Fin n)) ⟨fun φ => (φ : Fin v → Fin n), DFunLike.coe_injective⟩
      fun g : Fin v → Fin n => (n : ℝ) ^ (univ.filter fun x => g x ∈ A).card
    refine (le_of_eq e.symm).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h2 : ∀ g : Fin v → Fin n, (n : ℝ) ^ (univ.filter fun x => g x ∈ A).card =
      ∏ x, if g x ∈ A then (n : ℝ) else 1 := by
    intro g
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  refine h1.trans ?_
  simp only [h2]
  rw [← Fintype.sum_pow (fun c : Fin n => if c ∈ A then (n : ℝ) else 1) v]
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => by split_ifs <;> positivity) ?_ v
  have h3 : ∀ c : Fin n, (if c ∈ A then (n : ℝ) else 1) ≤ (if c ∈ A then (n : ℝ) else 0) + 1 := fun c => by
    split_ifs <;> linarith
  refine (sum_le_sum fun c _ => h3 c).trans ?_
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, add_mul, one_mul]
  have : (A.card : ℝ) ≤ a := by exact_mod_cast hA
  exact add_le_add (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) le_rfl

/-- One copy, given the edges `R`. -/
lemma sum_new_weight (hn : 0 < n) {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) {R : Finset (Fin n × Fin n)}
    {a : ℕ} (hR : R.card ≤ a) :
    ∑ Φ : Emb v w n, ((n : ℝ) ^ (Eg H Φ \ R).card)⁻¹ ≤ ((a : ℝ) + 1) ^ (v + w) * ((n : ℝ) ^ comps H / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A := R.image Prod.fst with hA
  set B := R.image Prod.snd with hB
  have cA : A.card ≤ a := card_image_le.trans hR
  have cB : B.card ≤ a := card_image_le.trans hR
  have each : ∀ Φ : Emb v w n, ((n : ℝ) ^ (Eg H Φ \ R).card)⁻¹ ≤ (n : ℝ) ^ comps H / (n : ℝ) ^ (v + w + 1) *
      ((n : ℝ) ^ (univ.filter fun x => Φ.1 x ∈ A).card * (n : ℝ) ^ (univ.filter fun x => Φ.2 x ∈ B).card) := by
    intro Φ
    set S := H.filter fun e => em Φ.1 Φ.2 e ∈ R with hS
    have h1 : Eg H Φ \ R = (H.filter fun e => ¬em Φ.1 Φ.2 e ∈ R).map (em Φ.1 Φ.2) := by
      ext x
      rw [Finset.mem_sdiff, Eg, Finset.mem_map, Finset.mem_map]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hx⟩; exact ⟨e, ⟨he, hx⟩, rfl⟩
      · rintro ⟨e, ⟨he, hx⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, hx⟩
    have h2 := card_filter_add_card_filter_not (s := H) fun e => em Φ.1 Φ.2 e ∈ R
    rw [← hS] at h2
    have h3 : (Eg H Φ \ R).card = H.card - S.card := by rw [h1, card_map]; omega
    have h4 := excess hH (filter_subset (fun e => em Φ.1 Φ.2 e ∈ R) H)
    rw [← hS] at h4
    have h5 : (S.image Prod.fst).card ≤ (univ.filter fun x => Φ.1 x ∈ A).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, mem_image_of_mem Prod.fst (mem_filter.1 he).2⟩
    have h6 : (S.image Prod.snd).card ≤ (univ.filter fun x => Φ.2 x ∈ B).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, mem_image_of_mem Prod.snd (mem_filter.1 he).2⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_add, ← pow_add,
      ← pow_add]
    exact pow_le_pow_right₀ hn1 (by omega)
  refine (sum_le_sum fun Φ _ => each Φ).trans ?_
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  have s0 : 0 ≤ ∑ φ : Fin w ↪ Fin n, (n : ℝ) ^ (univ.filter fun x => φ x ∈ B).card :=
    sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (sum_ovA hn cA v) (sum_ovA hn cB w) s0 (by positivity))
    (by positivity)).trans_eq ?_
  rw [← pow_add, mul_pow, pow_succ (n : ℝ) (v + w)]
  field_simp

/-- The edges of several copies. -/
def Un (H : Pat v w) {q : ℕ} (Ψ : Fin q → Emb v w n) : Finset (Fin n × Fin n) := univ.biUnion fun i => Eg H (Ψ i)

lemma card_Un (H : Pat v w) {q : ℕ} (Ψ : Fin q → Emb v w n) : (Un H Ψ).card ≤ q * H.card :=
  card_biUnion_le.trans (by simp [card_Eg])

lemma sum_union_weight (hn : 0 < n) {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) (Q : ℕ) : ∀ q ≤ Q,
    ∑ Ψ : Fin q → Emb v w n, ((n : ℝ) ^ (Un H Ψ).card)⁻¹ ≤
      (((Q * H.card : ℕ) + 1 : ℝ) ^ (v + w) * ((n : ℝ) ^ comps H / n)) ^ q := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro q
  induction q with
  | zero => intro _; simp [Un]
  | succ q ih =>
    intro hq
    rw [← (Fin.consEquiv fun _ : Fin (q + 1) => Emb v w n).sum_comp, Fintype.sum_prod_type_right]
    have step : ∀ Ψ : Fin q → Emb v w n,
        ∑ Φ : Emb v w n, ((n : ℝ) ^ (Un H ((Fin.consEquiv fun _ : Fin (q + 1) => Emb v w n) (Φ, Ψ))).card)⁻¹ ≤
          ((n : ℝ) ^ (Un H Ψ).card)⁻¹ * (((Q * H.card : ℕ) + 1 : ℝ) ^ (v + w) * ((n : ℝ) ^ comps H / n)) := by
      intro Ψ
      have e : ∀ Φ : Emb v w n, ((n : ℝ) ^ (Un H ((Fin.consEquiv fun _ : Fin (q + 1) => Emb v w n) (Φ, Ψ))).card)⁻¹ =
          ((n : ℝ) ^ (Un H Ψ).card)⁻¹ * ((n : ℝ) ^ (Eg H Φ \ Un H Ψ).card)⁻¹ := by
        intro Φ
        have e1 : Un H ((Fin.consEquiv fun _ : Fin (q + 1) => Emb v w n) (Φ, Ψ)) = Eg H Φ ∪ Un H Ψ := by
          have : (Fin.consEquiv fun _ : Fin (q + 1) => Emb v w n) (Φ, Ψ) = Fin.cons Φ Ψ := rfl
          rw [this]
          ext x
          simp only [Un, mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
        rw [e1, ← card_sdiff_add_card, pow_add, mul_inv, mul_comm]
      rw [sum_congr rfl fun Φ _ => e Φ, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_new_weight hn hH ((card_Un H Ψ).trans
        (Nat.mul_le_mul_right _ (by omega)))) (by positivity)
    refine (sum_le_sum fun Ψ _ => step Ψ).trans ?_
    rw [← sum_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)

/-! ## The new copies -/

/-- The number of copies created by the matching. -/
def newc (H : Pat v w) (G : Bip n) (σ : Perm (Fin n)) : ℝ := inj H (G ⊔ mg σ) - inj H G

lemma inj_eq_sum (H : Pat v w) (G : Bip n) : inj H G = ∑ Φ : Emb v w n, if IsCopy H Φ.1 Φ.2 G then (1 : ℝ) else 0 := by
  unfold inj; rw [sum_boole]

lemma copy_mono {H : Pat v w} {G G₂ : Bip n} (h : G ≤ G₂) {Φ : Emb v w n} (hc : IsCopy H Φ.1 Φ.2 G) :
    IsCopy H Φ.1 Φ.2 G₂ := fun e he => h _ _ (hc e he)

lemma newc_nonneg (H : Pat v w) (G : Bip n) (σ : Perm (Fin n)) : 0 ≤ newc H G σ := by
  unfold newc
  rw [inj_eq_sum, inj_eq_sum, sub_nonneg]
  refine sum_le_sum fun Φ _ => ?_
  by_cases h : IsCopy H Φ.1 Φ.2 G
  · rw [if_pos h, if_pos (copy_mono le_sup_left h)]
  · rw [if_neg h]; split_ifs <;> norm_num

/-- `Φ` is a new copy. -/
def NewC (H : Pat v w) (G : Bip n) (σ : Perm (Fin n)) (Φ : Emb v w n) : Prop :=
  (∀ e ∈ Eg H Φ, G e.1 e.2 ∨ σ e.1 = e.2) ∧ ∃ e ∈ Eg H Φ, σ e.1 = e.2

lemma newc_le (H : Pat v w) (G : Bip n) (σ : Perm (Fin n)) :
    newc H G σ ≤ ∑ Φ : Emb v w n, if NewC H G σ Φ then (1 : ℝ) else 0 := by
  unfold newc
  rw [inj_eq_sum, inj_eq_sum, ← sum_sub_distrib]
  refine sum_le_sum fun Φ _ => ?_
  by_cases h2 : IsCopy H Φ.1 Φ.2 G
  · rw [if_pos h2, if_pos (copy_mono le_sup_left h2), sub_self]; split_ifs <;> norm_num
  by_cases h1 : IsCopy H Φ.1 Φ.2 (G ⊔ mg σ)
  · have hn : NewC H G σ Φ := by
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
        exact h1 e' he'
      · by_contra hc
        push Not at hc
        exact h2 fun e he => (h1 e he).resolve_right fun h => hc _ (mem_map_of_mem _ he) h
    rw [if_pos h1, if_neg h2, if_pos hn, sub_zero]
  · rw [if_neg h1, if_neg h2, sub_zero]; split_ifs <;> norm_num

/-- The admissible traces of the matching on the union of four copies. -/
def Tr (H : Pat v w) (Ψ : Fin 4 → Emb v w n) : Finset (Finset (Fin n × Fin n)) :=
  (Un H Ψ).powerset.filter fun S => (Un H Ψ \ S).card ≤ 4 * (H.card - 1)

lemma newc_four (H : Pat v w) (G : Bip n) (σ : Perm (Fin n)) :
    newc H G σ ^ 4 ≤ ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ, hs (Un H Ψ \ S) G * if Uses σ S then 1 else 0 := by
  refine (pow_le_pow_left₀ (newc_nonneg H G σ) (newc_le H G σ) 4).trans ?_
  rw [Fintype.sum_pow (fun Φ : Emb v w n => if NewC H G σ Φ then (1 : ℝ) else 0) 4]
  refine sum_le_sum fun Ψ _ => ?_
  have nn : ∀ S ∈ Tr H Ψ, 0 ≤ hs (Un H Ψ \ S) G * if Uses σ S then (1 : ℝ) else 0 := fun S _ =>
    mul_nonneg (hs_nonneg _ _) (by split_ifs <;> norm_num)
  by_cases h : ∀ i, NewC H G σ (Ψ i)
  · rw [prod_congr rfl fun i _ => if_pos (h i), prod_const_one]
    set S := (Un H Ψ).filter fun e => σ e.1 = e.2 with hS
    have hmem : S ∈ Tr H Ψ := by
      refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
      have cov : Un H Ψ \ S ⊆ univ.biUnion fun i => Eg H (Ψ i) \ S := by
        intro e he
        obtain ⟨h1, h2⟩ := mem_sdiff.1 he
        obtain ⟨i, hi, h3⟩ := mem_biUnion.1 h1
        exact mem_biUnion.2 ⟨i, hi, mem_sdiff.2 ⟨h3, h2⟩⟩
      refine (card_le_card cov).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (H.card - 1) fun i _ => ?_).trans_eq
        (by simp)))
      obtain ⟨e, he, hσ⟩ := (h i).2
      have heS : e ∈ S := mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, he⟩, hσ⟩
      rw [← card_Eg H (Ψ i), ← card_erase_of_mem he]
      refine card_le_card fun x hx => mem_erase.2 ⟨fun h => (mem_sdiff.1 hx).2 (h ▸ heS), (mem_sdiff.1 hx).1⟩
    refine le_trans (le_of_eq ?_) (single_le_sum nn hmem)
    have u : Uses σ S := fun e he => (mem_filter.1 he).2
    have o : hs (Un H Ψ \ S) G = 1 := by
      refine prod_eq_one fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 he
      obtain ⟨i, _, h3⟩ := mem_biUnion.1 h1
      have := ((h i).1 e h3).resolve_right fun h => h2 (mem_filter.2 ⟨h1, h⟩)
      unfold ix; rw [if_pos this]
    rw [if_pos u, o, mul_one]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (if_neg hi)]
    exact sum_nonneg nn

/-- **The fourth moment of the number of new copies.** -/
lemma new_moment {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) (hH1 : 1 ≤ H.card) (hj : 2 ≤ j) (hjn : 4 * j ≤ n)
    (hn : 32 * H.card ≤ n) :
    EL n (n + 1 - j) (fun K => PA K fun σ => newc H Kᶜ σ ^ 4) ≤
      16 ^ H.card * 8 ^ (4 * H.card) * (((4 * H.card : ℕ) + 1 : ℝ) ^ (v + w)) ^ 4 *
        ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n / j) ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  set e := H.card with he
  -- one matching
  have one : ∀ K ∈ regs n (n + 1 - j), PA K (fun σ => newc H Kᶜ σ ^ 4) ≤
      ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ, (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) Kᶜ := by
    intro K hK
    refine (PA_mono fun σ _ => newc_four H Kᶜ σ).trans ?_
    rw [PA_sum K univ fun (Ψ : Fin 4 → Emb v w n) σ =>
      ∑ S ∈ Tr H Ψ, hs (Un H Ψ \ S) Kᶜ * if Uses σ S then (1 : ℝ) else 0]
    refine sum_le_sum fun Ψ _ => ?_
    rw [PA_sum K (Tr H Ψ) fun S σ => hs (Un H Ψ \ S) Kᶜ * if Uses σ S then (1 : ℝ) else 0]
    refine sum_le_sum fun S hS => ?_
    rw [PA_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (match_prob hK (by omega) S ?_) (hs_nonneg _ _)
    have h1 := card_le_card (mem_powerset.1 (mem_filter.1 hS).1)
    have h2 := card_Un H Ψ
    omega
  refine (EL_mono one).trans ?_
  rw [EL_compl' (by omega) (by omega) fun G => ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ,
    (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
  rw [P_sum _ _ fun (Ψ : Fin 4 → Emb v w n) G => ∑ S ∈ Tr H Ψ, (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
  set Y : ℝ := 8 ^ (4 * e) * ((j : ℝ) ^ e / j) ^ 4 with hY
  have Y0 : 0 ≤ Y := by positivity
  have each : ∀ Ψ : Fin 4 → Emb v w n,
      EL n (j - 1) (fun G => ∑ S ∈ Tr H Ψ, (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G) ≤
        16 ^ e * Y * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
    intro Ψ
    have cU : (Un H Ψ).card ≤ 4 * e := card_Un H Ψ
    rw [P_sum _ _ fun S G => (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
    have t : ∀ S ∈ Tr H Ψ, EL n (j - 1) (fun G => (4 / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G) ≤
        Y * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
      intro S hS
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      have hsub := mem_powerset.1 h1
      have hc : S.card + (Un H Ψ \ S).card = (Un H Ψ).card := by
        rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
      rw [P_mul _ _ (hs (Un H Ψ \ S))]
      have m := hs_moment (n := n) (j := j - 1) (by omega) (by omega) (Un H Ψ \ S) (by omega)
      have pj : 8 * pdens n (j - 1) ≤ 8 / n * j := by
        have : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le _ _
        rw [pdens, mul_div_assoc', div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hn0.le
      have p0 : 0 ≤ 8 * pdens n (j - 1) := mul_nonneg (by norm_num) pdens_nonneg
      calc (4 / (n : ℝ)) ^ S.card * EL n (j - 1) (hs (Un H Ψ \ S))
          ≤ (8 / (n : ℝ)) ^ S.card * (8 / n * j) ^ (Un H Ψ \ S).card := by
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (m.trans (pow_le_pow_left₀ p0 pj _)) ?_
              (by positivity)
            · exact div_le_div_of_nonneg_right (by norm_num) hn0.le
            · have := EL_mono (n := n) (j := j - 1) (f := fun _ => 0) (g := hs (Un H Ψ \ S)) fun G _ => hs_nonneg _ _
              rwa [P_zero] at this
        _ = 8 ^ (Un H Ψ).card * (j : ℝ) ^ (Un H Ψ \ S).card * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
            rw [mul_pow, ← mul_assoc, ← pow_add, hc, div_pow, div_eq_mul_inv]; ring
        _ ≤ 8 ^ (4 * e) * (j : ℝ) ^ (4 * (e - 1)) * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) cU)
              (pow_le_pow_right₀ hj1 h2) (by positivity) (by positivity)) (by positivity)
        _ = _ := by
            have : (j : ℝ) ^ e / j = (j : ℝ) ^ (e - 1) := by
              rw [div_eq_iff hj0.ne', ← pow_succ]; congr 1; omega
            rw [hY, this, ← pow_mul, mul_comm (e - 1) 4]
    refine (sum_le_card_nsmul _ _ _ t).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Y0) (by positivity)
    have h1 : (Tr H Ψ).card ≤ 2 ^ (4 * e) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) cU
    calc ((Tr H Ψ).card : ℝ) ≤ 2 ^ (4 * e) := by exact_mod_cast h1
      _ = 16 ^ e := by rw [pow_mul]; norm_num
  refine (sum_le_sum fun Ψ _ => each Ψ).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_union_weight (by omega) hH 4 4 le_rfl) (by positivity)).trans_eq ?_
  rw [hY, ← he]
  ring

/-! ## The mean at two consecutive degrees -/

lemma mean_near (ie : InclusionExpansion) (H : Pat v w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j + 1 →
    j ≤ n → |EL n j (inj H) - (Fintype.card (Emb v w n) : ℝ) * pdens n j ^ H.card| ≤
      C * ((Fintype.card (Emb v w n) : ℝ) * pdens n j ^ H.card / j) := by
  obtain ⟨C, hC⟩ := ie v w H
  refine ⟨cherries H + |C|, by positivity, ?_⟩
  filter_upwards [hC, tendsto_bsize.eventually_ge_atTop 2] with n h hb j hbj hjn
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hp := pdens_pos hj1 hjn
  have each : ∀ Φ : Emb v w n, |EL n j (fun G => if IsCopy H Φ.1 Φ.2 G then 1 else 0) - pdens n j ^ H.card| ≤
      (cherries H + |C|) * (pdens n j ^ H.card / j) := by
    intro Φ
    have h1 := h j hbj hjn Φ.1 Φ.2
    rw [← EL_apply] at h1
    set X := EL n j (fun G => if IsCopy H Φ.1 Φ.2 G then 1 else 0) with hX
    have hq : 0 < pdens n j ^ H.card := by positivity
    have δ0 : 0 ≤ 1 / (j : ℝ) - 1 / n := sub_nonneg.2 (one_div_le_one_div_of_le hj0 (by exact_mod_cast hjn))
    have δ1 : 1 / (j : ℝ) - 1 / n ≤ 1 / j := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have h2 : |X / pdens n j ^ H.card - 1| ≤ (cherries H + |C|) * (1 / j) := by
      have e : X / pdens n j ^ H.card - 1 = (X / pdens n j ^ H.card - (1 - cherries H * (1 / j - 1 / n))) +
          -(cherries H * (1 / j - 1 / n)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) δ0), add_mul, add_comm]
      refine add_le_add (mul_le_mul_of_nonneg_left δ1 (Nat.cast_nonneg _)) (h1.trans ?_)
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      rw [one_div]
      exact inv_anti₀ hj0 (by nlinarith)
    have e2 : X - pdens n j ^ H.card = (X / pdens n j ^ H.card - 1) * pdens n j ^ H.card := by
      field_simp
    rw [e2, abs_mul, abs_of_pos hq]
    refine (mul_le_mul_of_nonneg_right h2 hq.le).trans_eq ?_
    ring
  have e : EL n j (inj H) - (Fintype.card (Emb v w n) : ℝ) * pdens n j ^ H.card =
      ∑ Φ : Emb v w n, (EL n j (fun G => if IsCopy H Φ.1 Φ.2 G then 1 else 0) - pdens n j ^ H.card) := by
    have : inj H = fun G : Bip n => ∑ Φ : Emb v w n, if IsCopy H Φ.1 Φ.2 G then (1 : ℝ) else 0 :=
      funext fun G => inj_eq_sum H G
    rw [this, P_sum _ _ fun (Φ : Emb v w n) G => if IsCopy H Φ.1 Φ.2 G then (1 : ℝ) else 0, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun Φ _ => each Φ).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul]; ring

lemma mean_shift (ie : InclusionExpansion) {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
      |EL n (j - 1) (inj H) - EL n j (inj H)| ≤ C * ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n / j) := by
  obtain ⟨C, hC0, hC⟩ := mean_near ie H
  refine ⟨3 * C + H.card, by positivity, ?_⟩
  filter_upwards [hC, tendsto_bsize.eventually_ge_atTop 3] with n h hb j hbj hjn
  have hj3 : 3 ≤ j := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj3r : (3 : ℝ) ≤ j := by exact_mod_cast hj3
  have hi : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hi0 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  set N : ℝ := (Fintype.card (Emb v w n) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  set e := H.card with he
  set P := pdens n j ^ e with hP
  set P' := pdens n (j - 1) ^ e with hP'
  have pp0 := pdens_nonneg (n := n) (j := j)
  have P0 : 0 ≤ P := pow_nonneg pp0 _
  have ratio : pdens n (j - 1) = pdens n j * (1 + -(1 / (j : ℝ))) := by
    rw [pdens, pdens, hi]; field_simp; ring
  have oj : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; linarith
  have oj0 : 0 ≤ 1 / (j : ℝ) := by positivity
  have PP1 : P' ≤ P := by
    rw [hP, hP', ratio]
    refine pow_le_pow_left₀ (mul_nonneg pp0 (by linarith)) (mul_le_of_le_one_right pp0 (by linarith)) _
  have PP2 : P - P' ≤ e * (P / j) := by
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (j : ℝ)) by linarith) e
    have c := mul_le_mul_of_nonneg_left b P0
    rw [hP', ratio, mul_pow, ← hP]
    have : P * (1 + (e : ℝ) * -(1 / (j : ℝ))) = P - e * (P / j) := by ring
    linarith
  have a1 := h j (by omega) hjn
  have a2 := h (j - 1) (by omega) (by omega)
  rw [← hP] at a1
  rw [← hP', hi] at a2
  have a3 : N * P' / ((j : ℝ) - 1) ≤ 2 * (N * P / j) := by
    rw [div_le_iff₀ hi0]
    have q1 : N * P' ≤ N * P := mul_le_mul_of_nonneg_left PP1 N0
    have q2 : N * P ≤ 2 * (N * P / j) * (j - 1) := by
      have : 2 * (N * P / j) * (j - 1) - N * P = N * P * ((j - 2) / j) := by field_simp; ring
      have : 0 ≤ N * P * (((j : ℝ) - 2) / j) := mul_nonneg (mul_nonneg N0 P0) (div_nonneg (by linarith) hj0.le)
      linarith
    exact q1.trans q2
  have tot : |EL n (j - 1) (inj H) - EL n j (inj H)| ≤ (3 * C + e) * (N * P / j) := by
    have e1 : EL n (j - 1) (inj H) - EL n j (inj H) = (EL n (j - 1) (inj H) - N * P') +
        (-(EL n j (inj H) - N * P) + -(N * (P - P'))) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (a2.trans (mul_le_mul_of_nonneg_left a3 hC0))
      ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le a1) ?_))).trans_eq
        (show C * (2 * (N * P / j)) + (C * (N * P / j) + e * (N * P / j)) = _ by ring))
    rw [abs_neg, abs_of_nonneg (mul_nonneg N0 (by linarith))]
    exact (mul_le_mul_of_nonneg_left PP2 N0).trans_eq (by ring)
  refine tot.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hj0.le) (by positivity))
  have cN : N ≤ (n : ℝ) ^ (v + w) := by
    rw [hN, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    rw [pow_add]
    push_cast
    exact mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow n v) (by exact_mod_cast Nat.descFactorial_le_pow n w)
      (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right cN P0).trans ?_
  rw [hP, pdens, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hn0]
  calc (n : ℝ) ^ (v + w) * (j : ℝ) ^ e * n = (j : ℝ) ^ e * (n : ℝ) ^ (v + w + 1) := by rw [pow_succ]; ring
    _ ≤ (j : ℝ) ^ e * (n : ℝ) ^ (e + comps H) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hH) (by positivity)
    _ = _ := by rw [pow_add]; ring

end

end LatinSeq.MeanUpper
