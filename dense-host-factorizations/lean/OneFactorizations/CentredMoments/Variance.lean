module

public import OneFactorizations.CentredMoments.Bound
public import OneFactorizations.Cumulants.Templates
public import OneFactorizations.Variance.CountVariance

@[expose] public section

/-!
# The variance of the Taylor polynomial of `log W` is `O(j^-3)`
-/

namespace OneFactorizations.CentredMoments

open Finset Filter Equiv OneFactorizations.Inclusion OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-! ## Bounded dispersion -/

/-- `f` is within `B` of a constant in the `L^2` sense over the `j`-regular graphs. -/
def Disp (N j : ℕ) (f : SimpleGraph (Fin N) → ℝ) (B : ℝ) : Prop :=
  ∃ c : ℝ, ∑ G ∈ regs N j, (f G - c) ^ 2 ≤ B

lemma Disp.mono {f} {B B' : ℝ} (h : Disp N j f B) (hB : B ≤ B') : Disp N j f B' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.trans hB⟩

lemma Disp.congr {f g} {B : ℝ} (h : Disp N j f B) (e : ∀ G ∈ regs N j, g G = f G) :
    Disp N j g B := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (sum_congr rfl fun G hG => by rw [e G hG]).trans_le hc⟩

lemma Disp.sum {ι : Type*} (I : Finset ι) {f : ι → SimpleGraph (Fin N) → ℝ} (a : ι → ℝ)
    {B : ι → ℝ} (h : ∀ i ∈ I, Disp N j (f i) (B i)) :
    Disp N j (fun G => ∑ i ∈ I, a i * f i G) (I.card * ∑ i ∈ I, a i ^ 2 * B i) := by
  have h' : ∀ i : ι, ∃ c : ℝ, i ∈ I → ∑ G ∈ regs N j, (f i G - c) ^ 2 ≤ B i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨c, hc⟩ := h i hi; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using h'
  refine ⟨∑ i ∈ I, a i * c i, ?_⟩
  have pt : ∀ G : SimpleGraph (Fin N), (∑ i ∈ I, a i * f i G - ∑ i ∈ I, a i * c i) ^ 2 ≤
      I.card * ∑ i ∈ I, a i ^ 2 * (f i G - c i) ^ 2 := by
    intro G
    have e : ∑ i ∈ I, a i * f i G - ∑ i ∈ I, a i * c i = ∑ i ∈ I, a i * (f i G - c i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  refine (sum_le_sum fun G _ => pt G).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hc i hi) (sq_nonneg _)

/-! ## Centred counts -/

/-- The sum over the injective maps of the products of centred factors. -/
def Yc {v : ℕ} (N j : ℕ) (T : Finset (Sym2 (Fin v))) (G : SimpleGraph (Fin N)) : ℝ :=
  ∑ φ : Fin v ↪ Fin N, ∏ e ∈ T, cen j G (e.map φ)

/-- At most `k` edges more than vertices, in every sub-edge-set. -/
def Exc {v : ℕ} (T : Finset (Sym2 (Fin v))) (k : ℕ) : Prop :=
  ∀ S ⊆ T, S.card ≤ (S.biUnion Sym2.toFinset).card + k

lemma Exc.mono {v k} {T T' : Finset (Sym2 (Fin v))} (h : Exc T k) (hT : T' ⊆ T) : Exc T' k :=
  fun S hS => h S (hS.trans hT)

lemma Exc.insert {v k} {T : Finset (Sym2 (Fin v))} (h : Exc T k) (e : Sym2 (Fin v)) :
    Exc (insert e T) (k + 1) := by
  intro S hS
  have h1 := h (S.erase e) fun x hx => by
    obtain ⟨hne, hxS⟩ := mem_erase.1 hx
    exact (mem_insert.1 (hS hxS)).resolve_left hne
  have h2 := card_le_card (biUnion_subset_biUnion_of_subset_left Sym2.toFinset (erase_subset e S))
  have h3 : S.card ≤ (S.erase e).card + 1 := by
    have := pred_card_le_card_erase (s := S) (a := e)
    omega
  omega

/-- The bound of the centred moments on `N`, `j`. -/
def Mom (N j K : ℕ) (C : ℝ) : Prop :=
  ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ K →
    |Mo j H| ≤ C * pr N j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) * (regs N j).card

/-- Standing hypotheses. -/
structure Std (N j E : ℕ) (C : ℝ) : Prop where
  j1 : 1 ≤ j
  jN : j + 2 ≤ N
  C0 : 0 ≤ C
  mom : Mom N j (2 * E) C

lemma Std.d_pos {E C} (h : Std N j E C) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h1 := h.j1
  have h2 := h.jN
  have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  linarith

lemma Std.p_pos {E C} (h : Std N j E C) : 0 < pr N j :=
  div_pos (by exact_mod_cast h.j1) h.d_pos

lemma Std.p_le_one {E C} (h : Std N j E C) : pr N j ≤ 1 := by
  have h2 := h.jN
  have : (j : ℝ) + 2 ≤ N := by exact_mod_cast h2
  rw [pr, div_le_one h.d_pos]
  linarith

/-- `1/p ≤ N/j`. -/
lemma Std.p_inv {E C} (h : Std N j E C) : (pr N j)⁻¹ ≤ (N : ℝ) * (j : ℝ)⁻¹ := by
  have hj : (0 : ℝ) < j := by exact_mod_cast h.j1
  rw [pr, inv_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The product of two monomials with common edges. -/
lemma pair_bound {E C} (h : Std N j E C) (A B : Finset (Sym2 (Fin N))) (hA : NonLoop A)
    (hB : NonLoop B) {t : ℕ} (hAc : A.card = t) (hBc : B.card = t) (ht : t ≤ E) :
    |∑ G ∈ regs N j, (∏ e ∈ A, cen j G e) * ∏ e ∈ B, cen j G e| ≤
      C * 2 ^ t * pr N j ^ (2 * t - (A ∩ B).card) * ((j : ℝ)⁻¹) ^ (t - (A ∩ B).card) *
        (regs N j).card := by
  set p := pr N j with hpdef
  have hp := h.p_pos
  have hp1 := h.p_le_one
  rw [← hpdef] at hp hp1
  set s : ℝ := (j : ℝ)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.j1)
  have hC := h.C0
  set O := A ∩ B with hO
  set D := (A \ B) ∪ (B \ A) with hD
  have hoA : O.card ≤ t := hAc ▸ card_le_card inter_subset_left
  have dis : Disjoint (A \ B) (B \ A) :=
    disjoint_left.2 fun x hx hy => (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).1
  have cA : (A \ B).card + O.card = t := by rw [hO, card_sdiff_add_card_inter, hAc]
  have cB : (B \ A).card + O.card = t := by
    rw [hO, inter_comm, card_sdiff_add_card_inter, hBc]
  have cD : D.card + 2 * O.card = 2 * t := by
    rw [hD, card_union_of_disjoint dis]; omega
  -- expansion of the product
  have expand : ∀ G : SimpleGraph (Fin N),
      (∏ e ∈ A, cen j G e) * ∏ e ∈ B, cen j G e =
        ∑ K ∈ O.powerset, ((1 - 2 * p) ^ K.card * (p * (1 - p)) ^ (O \ K).card) *
          ∏ e ∈ D ∪ K, cen j G e := by
    intro G
    have eA : ∏ e ∈ A, cen j G e = (∏ e ∈ A \ B, cen j G e) * ∏ e ∈ O, cen j G e := by
      rw [hO, mul_comm, prod_inter_mul_prod_sdiff]
    have eB : ∏ e ∈ B, cen j G e = (∏ e ∈ B \ A, cen j G e) * ∏ e ∈ O, cen j G e := by
      rw [hO, inter_comm, mul_comm, prod_inter_mul_prod_sdiff]
    have sq : (∏ e ∈ O, cen j G e) * ∏ e ∈ O, cen j G e =
        ∏ e ∈ O, ((1 - 2 * p) * cen j G e + p * (1 - p)) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun e _ => cen_sq G e
    have eD : ∏ e ∈ D, cen j G e = (∏ e ∈ A \ B, cen j G e) * ∏ e ∈ B \ A, cen j G e := by
      rw [hD, prod_union dis]
    have e1 : (∏ e ∈ A, cen j G e) * ∏ e ∈ B, cen j G e =
        (∏ e ∈ D, cen j G e) * ∏ e ∈ O, ((1 - 2 * p) * cen j G e + p * (1 - p)) := by
      rw [eA, eB, eD, ← sq]; ring
    rw [e1, prod_add, mul_sum]
    refine sum_congr rfl fun K hK => ?_
    have dK : Disjoint D K := by
      refine disjoint_left.2 fun x hx hy => ?_
      have hxO := mem_powerset.1 hK hy
      rw [hO, mem_inter] at hxO
      rcases mem_union.1 hx with hx | hx
      exacts [(mem_sdiff.1 hx).2 hxO.2, (mem_sdiff.1 hx).2 hxO.1]
    rw [prod_union dK, prod_mul_distrib, prod_const, prod_const]
    ring
  have term : ∀ K ∈ O.powerset,
      |((1 - 2 * p) ^ K.card * (p * (1 - p)) ^ (O \ K).card) *
          ∑ G ∈ regs N j, ∏ e ∈ D ∪ K, cen j G e| ≤
        C * p ^ (2 * t - O.card) * s ^ (t - O.card) * (regs N j).card := by
    intro K hK
    have hKO := mem_powerset.1 hK
    have dK : Disjoint D K := by
      refine disjoint_left.2 fun x hx hy => ?_
      have hxO := hKO hy
      rw [hO, mem_inter] at hxO
      rcases mem_union.1 hx with hx | hx
      exacts [(mem_sdiff.1 hx).2 hxO.2, (mem_sdiff.1 hx).2 hxO.1]
    have cDK : (D ∪ K).card = D.card + K.card := card_union_of_disjoint dK
    have cKO : K.card ≤ O.card := card_le_card hKO
    have nl : NonLoop (D ∪ K) := by
      intro e he
      rcases mem_union.1 he with he | he
      · rcases mem_union.1 he with he | he
        exacts [hA e (mem_sdiff.1 he).1, hB e (mem_sdiff.1 he).1]
      · exact hA e (mem_inter.1 (hKO he)).1
    have m := h.mom (D ∪ K) nl (by omega)
    have em : Mo j (D ∪ K) = ∑ G ∈ regs N j, ∏ e ∈ D ∪ K, cen j G e :=
      sum_congr rfl fun G _ => F_nil _ _
    rw [em, ← hpdef, ← hs] at m
    have c1 : |(1 - 2 * p) ^ K.card| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
    have c2 : |(p * (1 - p)) ^ (O \ K).card| ≤ p ^ (O \ K).card := by
      have c0 : 0 ≤ p * (1 - p) := mul_nonneg hp.le (by linarith)
      rw [abs_pow, abs_of_nonneg c0]
      exact pow_le_pow_left₀ c0 (mul_le_of_le_one_right hp.le (by linarith)) _
    have c12 := mul_le_mul c1 c2 (abs_nonneg _) zero_le_one
    rw [one_mul] at c12
    rw [abs_mul, abs_mul]
    refine (mul_le_mul c12 m (abs_nonneg _) (pow_nonneg hp.le _)).trans ?_
    have eq : p ^ (O \ K).card * (C * p ^ (D ∪ K).card * s ^ (((D ∪ K).card + 1) / 2) *
        (regs N j).card) =
        C * p ^ (2 * t - O.card) * s ^ (((D ∪ K).card + 1) / 2) * (regs N j).card := by
      have e : (O \ K).card + (D ∪ K).card = 2 * t - O.card := by
        rw [card_sdiff_of_subset hKO, cDK]; omega
      rw [← e, pow_add]; ring
    rw [eq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hC (pow_nonneg hp.le _))) (Nat.cast_nonneg _)
    exact pow_le_pow_of_le_one hs0 hs1 (by omega)
  have total : ∑ G ∈ regs N j, (∏ e ∈ A, cen j G e) * ∏ e ∈ B, cen j G e =
      ∑ K ∈ O.powerset, ((1 - 2 * p) ^ K.card * (p * (1 - p)) ^ (O \ K).card) *
        ∑ G ∈ regs N j, ∏ e ∈ D ∪ K, cen j G e := by
    simp only [expand, mul_sum]
    exact sum_comm
  rw [total]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ term).trans ?_)
  rw [card_powerset, nsmul_eq_mul]
  have hX : 0 ≤ C * p ^ (2 * t - O.card) * s ^ (t - O.card) * ((regs N j).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg hp.le _)) (pow_nonneg hs0 _))
      (Nat.cast_nonneg _)
  have h2 : ((2 ^ O.card : ℕ) : ℝ) ≤ 2 ^ t := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hoA
  exact (mul_le_mul_of_nonneg_right h2 hX).trans_eq (by ring)

/-- The sum over the pairs of embeddings of `N^(number of common vertices)`. -/
lemma sum_pow_ov (v M : ℕ) (hM : 0 < M) (ψ : Fin v ↪ Fin M) :
    ∑ φ : Fin v ↪ Fin M, (M : ℝ) ^ Variance.ov ψ φ ≤
      (∑ k ∈ range (v + 1), (v.choose k : ℝ) * (v : ℝ) ^ k) * (M : ℝ) ^ v := by
  have hle : ∀ φ : Fin v ↪ Fin M, Variance.ov ψ φ ≤ v :=
    fun φ => (card_filter_le _ _).trans_eq (by simp)
  have e : ∀ φ : Fin v ↪ Fin M, (M : ℝ) ^ Variance.ov ψ φ ≤
      ∑ k ∈ range (v + 1), if k ≤ Variance.ov ψ φ then (M : ℝ) ^ k else 0 := by
    intro φ
    refine le_trans (by rw [if_pos le_rfl])
      (single_le_sum (f := fun k => if k ≤ Variance.ov ψ φ then (M : ℝ) ^ k else 0)
        (fun k _ => ?_) (mem_range.2 (Nat.lt_succ_of_le (hle φ))))
    split
    exacts [by positivity, le_rfl]
  refine (sum_le_sum fun φ _ => e φ).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Variance.card_ov ψ k hM) (by positivity)).trans_eq ?_
  have : (M : ℝ) ^ (v - k) * (M : ℝ) ^ k = (M : ℝ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← this]; ring

/-- The case without leaves: the second moment. -/
lemma core {E C} (h : Std N j E C) (v : ℕ) (T : Finset (Sym2 (Fin v))) (hT : ∀ e ∈ T, ¬e.IsDiag)
    (hTE : T.card ≤ E) (h3 : 3 ≤ T.card) {k : ℕ} (hk : Exc T k) :
    ∑ G ∈ regs N j, Yc N j T G ^ 2 ≤
      (C * 2 ^ E * ∑ i ∈ range (v + 1), (v.choose i : ℝ) * (v : ℝ) ^ i) *
        (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card := by
  set p := pr N j with hpdef
  have hp := h.p_pos
  have hp1 := h.p_le_one
  rw [← hpdef] at hp hp1
  set s : ℝ := (j : ℝ)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.j1)
  have hC := h.C0
  set R : ℝ := ((regs N j).card : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set t := T.card with ht
  have hN1 : (1 : ℝ) ≤ N := by
    have := h.jN
    exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : 0 < N := by have := h.jN; omega
  have img : ∀ φ : Fin v ↪ Fin N, NonLoop (T.image (Sym2.map φ)) ∧
      (T.image (Sym2.map φ)).card = t := by
    intro φ
    refine ⟨fun e he => ?_, card_image_of_injective _ (Sym2.map.injective φ.injective)⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    rw [Sym2.isDiag_map φ.injective]
    exact hT x hx
  have mono : ∀ (φ : Fin v ↪ Fin N) (G : SimpleGraph (Fin N)),
      ∏ e ∈ T, cen j G (e.map φ) = ∏ e ∈ T.image (Sym2.map φ), cen j G e := by
    intro φ G
    rw [prod_image (fun a _ b _ e => Sym2.map.injective φ.injective e)]
  have pair : ∀ φ ψ : Fin v ↪ Fin N,
      |∑ G ∈ regs N j, (∏ e ∈ T, cen j G (e.map φ)) * ∏ e ∈ T, cen j G (e.map ψ)| ≤
        C * 2 ^ E * (N : ℝ) ^ k * p ^ (2 * t) * s ^ 3 * R * (N : ℝ) ^ Variance.ov ψ φ := by
    intro φ ψ
    simp only [mono]
    have pb := pair_bound h _ _ (img φ).1 (img ψ).1 (img φ).2 (img ψ).2 hTE
    rw [← hpdef, ← hs, ← hR] at pb
    set o := (T.image (Sym2.map φ) ∩ T.image (Sym2.map ψ)).card with ho
    have hot : o ≤ t := (img φ).2 ▸ card_le_card inter_subset_left
    -- the common edges come from a sub-edge-set of `T`
    have ovk : o ≤ Variance.ov ψ φ + k := by
      set S := T.filter fun e => e.map φ ∈ T.image (Sym2.map ψ) with hS
      have oS : o = S.card := by
        have : T.image (Sym2.map φ) ∩ T.image (Sym2.map ψ) = S.image (Sym2.map φ) := by
          rw [hS]
          ext x
          simp only [mem_inter, mem_image, mem_filter]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, h2⟩
            exact ⟨a, ⟨ha, h2⟩, rfl⟩
          · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, h2⟩
        rw [ho, this, card_image_of_injective _ (Sym2.map.injective φ.injective)]
      have vs : (S.biUnion Sym2.toFinset).card ≤ Variance.ov ψ φ := by
        refine card_le_card fun x hx => ?_
        obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
        obtain ⟨_, h2⟩ := mem_filter.1 he
        obtain ⟨b, _, hb⟩ := mem_image.1 h2
        have : φ x ∈ e.map φ := Sym2.mem_map.2 ⟨x, Sym2.mem_toFinset.1 hxe, rfl⟩
        rw [← hb] at this
        obtain ⟨y, _, hy⟩ := Sym2.mem_map.1 this
        exact mem_filter.2 ⟨mem_univ _, ⟨y, hy⟩⟩
      have := hk S (filter_subset _ _)
      omega
    refine pb.trans ?_
    have e1 : p ^ (2 * t - o) = p ^ (2 * t) * (p⁻¹) ^ o := by
      rw [inv_pow, pow_sub₀ p hp.ne' (by omega)]
    have e2 : (p⁻¹) ^ o ≤ (N : ℝ) ^ o * s ^ o := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hp.le) (by rw [hpdef, hs]; exact h.p_inv) _
    have e3 : (N : ℝ) ^ o ≤ (N : ℝ) ^ k * (N : ℝ) ^ Variance.ov ψ φ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have e4 : s ^ o * s ^ (t - o) ≤ s ^ 3 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hs0 hs1 (by omega)
    have main : p ^ (2 * t - o) * s ^ (t - o) ≤
        p ^ (2 * t) * ((N : ℝ) ^ k * (N : ℝ) ^ Variance.ov ψ φ) * s ^ 3 := by
      rw [e1]
      calc p ^ (2 * t) * p⁻¹ ^ o * s ^ (t - o)
          ≤ p ^ (2 * t) * ((N : ℝ) ^ o * s ^ o) * s ^ (t - o) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (pow_nonneg hp.le _))
              (pow_nonneg hs0 _)
        _ = p ^ (2 * t) * (N : ℝ) ^ o * (s ^ o * s ^ (t - o)) := by ring
        _ ≤ p ^ (2 * t) * ((N : ℝ) ^ k * (N : ℝ) ^ Variance.ov ψ φ) * s ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left e3 (pow_nonneg hp.le _)) e4
              (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg hs0 _))
              (mul_nonneg (pow_nonneg hp.le _) (by positivity))
    have c2 : C * 2 ^ t ≤ C * 2 ^ E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hTE) hC
    have := mul_le_mul c2 main (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hs0 _))
      (mul_nonneg hC (by positivity))
    have := mul_le_mul_of_nonneg_right this hR0
    exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
  have expand : ∑ G ∈ regs N j, Yc N j T G ^ 2 = ∑ ψ : Fin v ↪ Fin N, ∑ φ : Fin v ↪ Fin N,
      ∑ G ∈ regs N j, (∏ e ∈ T, cen j G (e.map φ)) * ∏ e ∈ T, cen j G (e.map ψ) := by
    unfold Yc
    simp only [sq, sum_mul_sum]
    rw [sum_comm, sum_congr rfl fun φ _ => sum_comm, sum_comm]
  rw [expand]
  set c := ∑ i ∈ range (v + 1), (v.choose i : ℝ) * (v : ℝ) ^ i with hc
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => by positivity
  have pre : 0 ≤ C * 2 ^ E * (N : ℝ) ^ k * p ^ (2 * t) * s ^ 3 * R :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (by positivity))
      (by positivity)) (pow_nonneg hp.le _)) (pow_nonneg hs0 _)) hR0
  have inner : ∀ ψ : Fin v ↪ Fin N, ∑ φ : Fin v ↪ Fin N,
      ∑ G ∈ regs N j, (∏ e ∈ T, cen j G (e.map φ)) * ∏ e ∈ T, cen j G (e.map ψ) ≤
        C * 2 ^ E * (N : ℝ) ^ k * p ^ (2 * t) * s ^ 3 * R * (c * (N : ℝ) ^ v) := by
    intro ψ
    refine (sum_le_sum fun φ _ => (le_abs_self _).trans (pair φ ψ)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow_ov v N hN0 ψ) pre
  refine (sum_le_sum fun ψ _ => inner ψ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have card : (Fintype.card (Fin v ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ v := by
    have : Fintype.card (Fin v ↪ Fin N) ≤ N ^ v := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right card (mul_nonneg pre (mul_nonneg hc0 (by positivity)))).trans_eq
    ?_
  rw [show 2 * v + k = v + v + k by ring, pow_add, pow_add]
  ring

/-! ## Removing a leaf -/

lemma sum_embedding_succ {v : ℕ} (ℓ : Fin (v + 1)) (g : (Fin (v + 1) → Fin N) → ℝ) :
    ∑ φ : Fin (v + 1) ↪ Fin N, g φ =
      ∑ ψ : Fin v ↪ Fin N, ∑ x ∈ (univ.image ψ)ᶜ, g (ℓ.insertNth x ψ) := by
  rw [sum_sigma']
  have inj : ∀ (ψ : Fin v ↪ Fin N) (x : Fin N), x ∈ (univ.image ψ)ᶜ →
      Function.Injective (ℓ.insertNth x ψ : Fin (v + 1) → Fin N) := by
    intro ψ x hx
    have hx' : ∀ i, ψ i ≠ x := fun i e => (mem_compl.1 hx) (mem_image.2 ⟨i, mem_univ _, e⟩)
    intro a b hab
    cases a using Fin.succAboveCases ℓ with
    | x =>
      cases b using Fin.succAboveCases ℓ with
      | x => rfl
      | p b =>
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact absurd hab.symm (hx' b)
    | p a =>
      cases b using Fin.succAboveCases ℓ with
      | x =>
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact absurd hab (hx' a)
      | p b =>
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
        rw [ψ.injective hab]
  refine sum_bij' (fun φ _ => ⟨ℓ.succAboveEmb.trans φ, φ ℓ⟩)
    (fun z hz => ⟨ℓ.insertNth z.2 z.1, inj z.1 z.2 (mem_sigma.1 hz).2⟩)
    (fun φ _ => ?_) (fun _ _ => mem_univ _) (fun φ _ => ?_) (fun z hz => ?_) (fun φ _ => ?_)
  · refine mem_sigma.2 ⟨mem_univ _, mem_compl.2 fun h => ?_⟩
    obtain ⟨i, _, hi⟩ := mem_image.1 h
    exact Fin.succAbove_ne ℓ i (φ.injective hi)
  · refine DFunLike.coe_injective ?_
    exact Fin.insertNth_self_removeNth ℓ (φ : Fin (v + 1) → Fin N)
  · obtain ⟨ψ, x⟩ := z
    have e : ℓ.succAboveEmb.trans ⟨ℓ.insertNth x ψ, inj ψ x (mem_sigma.1 hz).2⟩ = ψ := by
      refine DFunLike.coe_injective (funext fun i => ?_)
      exact Fin.insertNth_apply_succAbove (α := fun _ => Fin N) ℓ x ψ i
    refine Sigma.ext e (heq_of_eq ?_)
    exact Fin.insertNth_apply_same (α := fun _ => Fin N) ℓ x ψ
  · refine congrArg g ?_
    exact (Fin.insertNth_self_removeNth ℓ (φ : Fin (v + 1) → Fin N)).symm

/-- A leaf of a monomial is removed exactly: its row sum vanishes. -/
lemma leaf_identity (hN : 2 ≤ N) {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) {v : ℕ}
    (ℓ : Fin (v + 1)) (u : Fin v) (T0 : Finset (Sym2 (Fin v))) :
    Yc N j (insert s(ℓ, ℓ.succAbove u) (T0.image (Sym2.map ℓ.succAbove))) G
      = -∑ z ∈ univ.erase u,
          ∑ ψ : Fin v ↪ Fin N, (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z) := by
  have new : s(ℓ, ℓ.succAbove u) ∉ T0.image (Sym2.map ℓ.succAbove) := by
    intro h
    obtain ⟨e, _, he⟩ := mem_image.1 h
    have : ℓ ∈ e.map ℓ.succAbove := by rw [he]; exact Sym2.mem_mk_left _ _
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.1 this
    exact Fin.succAbove_ne ℓ y hy
  unfold Yc
  have e1 : ∀ φ : Fin (v + 1) ↪ Fin N,
      ∏ e ∈ insert s(ℓ, ℓ.succAbove u) (T0.image (Sym2.map ℓ.succAbove)), cen j G (e.map φ) =
        cen j G s(φ ℓ, φ (ℓ.succAbove u)) *
          ∏ e ∈ T0, cen j G (e.map fun i => φ (ℓ.succAbove i)) := by
    intro φ
    rw [prod_insert new, prod_image (fun a _ b _ h =>
      Sym2.map.injective (Fin.succAbove_right_injective (p := ℓ)) h)]
    congr 1
    refine prod_congr rfl fun e _ => ?_
    rw [Sym2.map_map]
    rfl
  rw [sum_congr rfl fun φ _ => e1 φ,
    sum_embedding_succ ℓ (fun φ => cen j G s(φ ℓ, φ (ℓ.succAbove u)) *
      ∏ e ∈ T0, cen j G (e.map fun i => φ (ℓ.succAbove i))),
    sum_comm (s := univ.erase u), ← sum_neg_distrib]
  refine sum_congr rfl fun ψ _ => ?_
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← sum_mul]
  have row : ∑ x ∈ (univ.image ψ)ᶜ, cen j G s(x, ψ u) =
      -∑ z ∈ univ.erase u, cen j G s(ψ u, ψ z) := by
    have total := sum_cen hN hG (ψ u)
    have split : univ.erase (ψ u) = (univ.image ψ)ᶜ ∪ (univ.erase u).image ψ := by
      ext y
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl, mem_image, true_and]
      constructor
      · intro hy
        by_cases h : ∃ a, ψ a = y
        · obtain ⟨a, rfl⟩ := h
          exact Or.inr ⟨a, fun e => hy (e ▸ rfl), rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨a, ha, rfl⟩)
        · exact fun e => h ⟨u, e.symm⟩
        · exact fun e => ha (ψ.injective e)
    have dis : Disjoint (univ.image ψ)ᶜ ((univ.erase u).image ψ) := by
      refine disjoint_left.2 fun y hy hm => ?_
      obtain ⟨a, _, ha⟩ := mem_image.1 hm
      exact (mem_compl.1 hy) (mem_image.2 ⟨a, mem_univ _, ha⟩)
    rw [split, sum_union dis, sum_image (fun a _ b _ e => ψ.injective e)] at total
    simp only [Sym2.eq_swap (b := ψ u)]
    linarith
  rw [row, neg_mul, sum_mul]
  exact congrArg _ (sum_congr rfl fun z _ => mul_comm _ _)

/-- A leaf of the edge set `T`. -/
def Leaf {v : ℕ} (T : Finset (Sym2 (Fin v))) (ℓ w : Fin v) : Prop :=
  s(ℓ, w) ∈ T ∧ ∀ e ∈ T, ℓ ∈ e → e = s(ℓ, w)

lemma three_of_no_leaf {v : ℕ} {T : Finset (Sym2 (Fin v))} (hT : ∀ e ∈ T, ¬e.IsDiag)
    (hne : T.Nonempty) (hl : ¬∃ ℓ w, Leaf T ℓ w) : 3 ≤ T.card := by
  have other : ∀ x y : Fin v, s(x, y) ∈ T → ∃ z, z ≠ y ∧ s(x, z) ∈ T := by
    intro x y h
    by_contra hc
    refine hl ⟨x, y, h, fun e he hx => ?_⟩
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx
    by_contra hz
    exact hc ⟨z, fun e => hz (e ▸ rfl), he⟩
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := by simpa using hT _ he
    obtain ⟨c, hcb, hc⟩ := other a b he
    obtain ⟨d, hda, hd⟩ := other b a (by rwa [Sym2.eq_swap])
    have hac : a ≠ c := by simpa using hT _ hc
    have n1 : s(a, b) ≠ s(a, c) := fun h => hcb (Sym2.congr_right.1 h).symm
    have n2 : s(a, b) ≠ s(b, d) := by
      rw [Sym2.eq_swap]
      exact fun h => hda (Sym2.congr_right.1 h).symm
    have n3 : s(a, c) ≠ s(b, d) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      exacts [hab h1, hcb h2]
    have : ({s(a, b), s(a, c), s(b, d)} : Finset (Sym2 (Fin v))) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have c3 : ({s(a, b), s(a, c), s(b, d)} : Finset (Sym2 (Fin v))).card = 3 :=
      card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩
    exact c3 ▸ card_le_card this

/-- A factor `p^-2 N^-2` is at most one. -/
lemma Std.absorb {E C} (h : Std N j E C) {v k t : ℕ} (ht : 1 ≤ t) :
    (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * (t - 1)) ≤
      (N : ℝ) ^ (2 * (v + 1) + k) * pr N j ^ (2 * t) := by
  have hp := h.p_pos
  have hN1 : (1 : ℝ) ≤ N := by
    have := h.jN
    exact_mod_cast (by omega : 1 ≤ N)
  have key : 1 ≤ (N : ℝ) ^ 2 * pr N j ^ 2 := by
    have h1 : 1 ≤ (N : ℝ) * pr N j := by
      have hd := h.d_pos
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast h.j1
      rw [pr, mul_div_assoc', le_div_iff₀ hd]
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ h1
  have e : (N : ℝ) ^ (2 * (v + 1) + k) * pr N j ^ (2 * t) =
      (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * (t - 1)) * ((N : ℝ) ^ 2 * pr N j ^ 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (v + 1) + k = 2 * v + k + 2 by ring, show 2 * (m + 1) = 2 * m + 2 by ring,
      Nat.add_sub_cancel, pow_add, pow_add]
    ring
  rw [e]
  exact le_mul_of_one_le_right (by have := hp.le; positivity) key

/-- **Dispersion of the centred counts**, for all edge sets on `v` vertices. -/
lemma disp_Yc (E v : ℕ) : ∀ C : ℝ, 0 ≤ C → ∃ D : ℝ, 0 ≤ D ∧ ∀ N j : ℕ, Std N j E C →
    ∀ T : Finset (Sym2 (Fin v)), (∀ e ∈ T, ¬e.IsDiag) → T.card ≤ E → ∀ k, Exc T k →
      Disp N j (Yc N j T) (D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T.card) *
        ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) := by
  intro C hC
  set c1 : ℕ → ℝ := fun v => C * 2 ^ E * ∑ i ∈ range (v + 1), (v.choose i : ℝ) * (v : ℝ) ^ i
    with hc1
  have hc10 : ∀ v, 0 ≤ c1 v := fun v =>
    mul_nonneg (mul_nonneg hC (by positivity)) (sum_nonneg fun _ _ => by positivity)
  have nonneg : ∀ (N j v k t : ℕ) (D : ℝ), Std N j E C → 0 ≤ D →
      0 ≤ D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * t) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card := by
    intro N j v k t D h hD
    have := h.p_pos.le
    positivity
  have empty : ∀ (N j v : ℕ) (B : ℝ), 0 ≤ B → Disp N j (Yc (v := v) N j ∅) B := by
    intro N j v B hB
    refine ⟨∑ _φ : Fin v ↪ Fin N, (1 : ℝ), ?_⟩
    have : ∀ G : SimpleGraph (Fin N), Yc N j (∅ : Finset (Sym2 (Fin v))) G =
        ∑ _φ : Fin v ↪ Fin N, (1 : ℝ) := fun G => by simp [Yc]
    simpa [this] using hB
  have noleaf : ∀ (v : ℕ) (N j : ℕ), Std N j E C → ∀ T : Finset (Sym2 (Fin v)),
      (∀ e ∈ T, ¬e.IsDiag) → T.card ≤ E → T.Nonempty → (¬∃ ℓ w, Leaf T ℓ w) → ∀ k, Exc T k →
      Disp N j (Yc N j T) (c1 v * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T.card) *
        ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) := by
    intro v N j h T hT hTE hne hl k hk
    refine ⟨0, ?_⟩
    simp only [sub_zero]
    exact core h v T hT hTE (three_of_no_leaf hT hne hl) hk
  induction v with
  | zero =>
    refine ⟨0, le_rfl, fun N j h T hT _ k _ => ?_⟩
    have : T = ∅ := eq_empty_of_forall_notMem fun e _ => by
      induction e using Sym2.inductionOn with
      | hf a _ => exact a.elim0
    subst this
    exact empty _ _ _ _ (nonneg _ _ _ _ _ _ h le_rfl)
  | succ v ih =>
    obtain ⟨D, hD, ih⟩ := ih
    set Dn : ℝ := c1 (v + 1) + 4 * ((v : ℝ) + 1) ^ 2 * D with hDn
    have hDn0 : 0 ≤ Dn := add_nonneg (hc10 _) (by positivity)
    refine ⟨Dn, hDn0, fun N j h T hT hTE k hk => ?_⟩
    have hp := h.p_pos
    have hp1 := h.p_le_one
    have hN1 : (1 : ℝ) ≤ N := by
      have := h.jN
      exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : 2 ≤ N := by have := h.j1; have := h.jN; omega
    have weaken : ∀ D' : ℝ, D' ≤ Dn → Disp N j (Yc N j T) (D' * (N : ℝ) ^ (2 * (v + 1) + k) *
        pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) →
        Disp N j (Yc N j T) (Dn * (N : ℝ) ^ (2 * (v + 1) + k) * pr N j ^ (2 * T.card) *
          ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) := by
      intro D' hD' hx
      refine hx.mono ?_
      have := hp.le
      gcongr
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact empty _ _ _ _ (nonneg _ _ _ _ _ _ h hDn0)
    by_cases hl : ∃ ℓ w, Leaf T ℓ w
    swap
    · exact weaken _ (le_add_of_nonneg_right (by positivity))
        (noleaf (v + 1) N j h T hT hTE hne hl k hk)
    obtain ⟨ℓ, w, hmem, huniq⟩ := hl
    have hwl : w ≠ ℓ := fun e => hT _ hmem (by simp [e])
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hwl
    subst hu
    set ι : Sym2 (Fin v) → Sym2 (Fin (v + 1)) := Sym2.map ℓ.succAbove with hι
    have ιinj : Function.Injective ι := Sym2.map.injective (Fin.succAbove_right_injective (p := ℓ))
    set T0 : Finset (Sym2 (Fin v)) := univ.filter fun e => ι e ∈ T.erase s(ℓ, ℓ.succAbove u)
      with hT0
    have img : T0.image ι = T.erase s(ℓ, ℓ.succAbove u) := by
      ext x
      simp only [hT0, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩; exact he
      · intro hx
        obtain ⟨hne', hxT⟩ := mem_erase.1 hx
        have hlx : ℓ ∉ x := fun h' => hne' (huniq x hxT h')
        have : ∃ e, ι e = x := by
          induction x using Sym2.inductionOn with
          | hf a b =>
            obtain ⟨a', ha⟩ := Fin.exists_succAbove_eq (x := a) (y := ℓ)
              (fun e => hlx (e ▸ Sym2.mem_mk_left _ _))
            obtain ⟨b', hb⟩ := Fin.exists_succAbove_eq (x := b) (y := ℓ)
              (fun e => hlx (e ▸ Sym2.mem_mk_right _ _))
            exact ⟨s(a', b'), by simp [hι, ha, hb]⟩
        obtain ⟨e, he⟩ := this
        exact ⟨e, he ▸ hx, he⟩
    have eT : T = insert s(ℓ, ℓ.succAbove u) (T0.image ι) := by rw [img, insert_erase hmem]
    have c0 : T0.card + 1 = T.card := by
      rw [← card_image_of_injective T0 ιinj, img, card_erase_add_one hmem]
    have nl0 : ∀ e ∈ T0, ¬e.IsDiag := by
      intro e he hd
      have : ι e ∈ T := mem_of_mem_erase (mem_filter.1 he).2
      exact hT _ this ((Sym2.isDiag_map (Fin.succAbove_right_injective (p := ℓ))).2 hd)
    have vmap : ∀ S : Finset (Sym2 (Fin v)),
        (S.image ι).biUnion Sym2.toFinset = (S.biUnion Sym2.toFinset).image ℓ.succAbove := by
      intro S
      ext x
      simp only [mem_biUnion, mem_image, Sym2.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
        obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
        exact ⟨y, ⟨e, he, hy⟩, rfl⟩
      · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
        exact ⟨ι e, ⟨e, he, rfl⟩, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
    have exc0 : Exc T0 k := by
      intro S hS
      have sub : S.image ι ⊆ T := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        exact mem_of_mem_erase (mem_filter.1 (hS he)).2
      have := hk _ sub
      rwa [card_image_of_injective _ ιinj, vmap,
        card_image_of_injective _ (Fin.succAbove_right_injective (p := ℓ))] at this
    set X : ℝ := D * (N : ℝ) ^ (2 * (v + 1) + k) * pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 *
      (regs N j).card with hX
    have hX0 : 0 ≤ X := nonneg _ _ _ _ _ _ h hD
    have term : ∀ z ∈ univ.erase u, Disp N j (fun G => ∑ ψ : Fin v ↪ Fin N,
        (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z)) (4 * X) := by
      intro z hz
      have huz : u ≠ z := (ne_of_mem_erase hz).symm
      by_cases hin : s(u, z) ∈ T0
      swap
      · -- a new edge
        have nl : ∀ e ∈ insert s(u, z) T0, ¬e.IsDiag := by
          intro e he
          rcases mem_insert.1 he with rfl | he
          exacts [by simpa using huz, nl0 e he]
        have cc : (insert s(u, z) T0).card = T.card := by rw [card_insert_of_notMem hin, c0]
        have d := ih N j h _ nl (by omega) (k + 1) (exc0.insert _)
        rw [cc] at d
        have eY : ∀ G : SimpleGraph (Fin N), ∑ ψ : Fin v ↪ Fin N,
            (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z) =
              Yc N j (insert s(u, z) T0) G := by
          intro G
          unfold Yc
          refine sum_congr rfl fun ψ _ => ?_
          rw [prod_insert hin, mul_comm]
          rfl
        refine (d.congr fun G _ => eY G).mono ?_
        have le : D * (N : ℝ) ^ (2 * v + (k + 1)) * pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 *
            (regs N j).card ≤ X := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hN1 (by omega)) hD) (pow_nonneg hp.le _))
            (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)) (Nat.cast_nonneg _)
        linarith
      · -- an edge already present
        have c1' : (T0.erase s(u, z)).card + 2 = T.card := by
          have := card_erase_add_one hin
          omega
        have da := ih N j h T0 nl0 (by omega) k exc0
        have db := ih N j h (T0.erase s(u, z)) (fun e he => nl0 e (mem_of_mem_erase he))
          (by omega) k (exc0.mono (erase_subset _ _))
        have eY : ∀ G : SimpleGraph (Fin N), ∑ ψ : Fin v ↪ Fin N,
            (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z) =
              (1 - 2 * pr N j) * Yc N j T0 G +
                (pr N j * (1 - pr N j)) * Yc N j (T0.erase s(u, z)) G := by
          intro G
          unfold Yc
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ψ _ => ?_
          have e : ∏ e ∈ T0, cen j G (e.map ψ) =
              cen j G s(ψ u, ψ z) * ∏ e ∈ T0.erase s(u, z), cen j G (e.map ψ) :=
            (mul_prod_erase T0 (fun e => cen j G (e.map ψ)) hin).symm
          rw [e]
          linear_combination (∏ e ∈ T0.erase s(u, z), cen j G (e.map ψ)) *
            cen_sq (j := j) G s(ψ u, ψ z)
        have two := Disp.sum (N := N) (j := j) (univ : Finset (Fin 2))
          (f := ![Yc N j T0, Yc N j (T0.erase s(u, z))])
          (![1 - 2 * pr N j, pr N j * (1 - pr N j)])
          (B := ![D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T0.card) * ((j : ℝ)⁻¹) ^ 3 *
              (regs N j).card,
            D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * (T0.erase s(u, z)).card) *
              ((j : ℝ)⁻¹) ^ 3 * (regs N j).card])
          (fun i _ => by
            fin_cases i
            exacts [da, db])
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, card_univ,
          Fintype.card_fin] at two
        refine (two.congr fun G _ => eY G).mono ?_
        have t1 : 1 ≤ T.card := by omega
        have absorb : D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * (T.card - 1)) * ((j : ℝ)⁻¹) ^ 3 *
            (regs N j).card ≤ X := by
          have a := h.absorb (v := v) (k := k) t1
          have b := mul_le_mul_of_nonneg_left a
            (show 0 ≤ D * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card from
              mul_nonneg (mul_nonneg hD (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _))
                (Nat.cast_nonneg _))
          rw [hX]
          refine le_trans (le_of_eq (by ring)) (b.trans_eq (by ring))
        have e0 : T0.card = T.card - 1 := by omega
        have first : (1 - 2 * pr N j) ^ 2 * (D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T0.card) *
            ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) ≤ X := by
          have c : (1 - 2 * pr N j) ^ 2 ≤ 1 := by nlinarith [hp.le]
          rw [e0]
          exact (mul_le_of_le_one_left (nonneg _ _ _ _ _ _ h hD) c).trans absorb
        have second : (pr N j * (1 - pr N j)) ^ 2 * (D * (N : ℝ) ^ (2 * v + k) *
            pr N j ^ (2 * (T0.erase s(u, z)).card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) ≤ X := by
          have c : (pr N j * (1 - pr N j)) ^ 2 ≤ pr N j ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hp.le (by linarith))
              (mul_le_of_le_one_right hp.le (by linarith [hp.le])) 2
          have e1 : T.card - 1 = (T0.erase s(u, z)).card + 1 := by omega
          refine le_trans (mul_le_mul_of_nonneg_right c ?_) (le_trans (le_of_eq ?_) absorb)
          · exact nonneg _ _ _ _ _ _ h hD
          · rw [e1, show 2 * ((T0.erase s(u, z)).card + 1) = 2 * (T0.erase s(u, z)).card + 2 by ring,
              pow_add]
            ring
        push_cast
        linarith
    have all := Disp.sum (N := N) (j := j) (univ.erase u)
      (f := fun z G => ∑ ψ : Fin v ↪ Fin N,
        (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z))
      (fun _ => (-1 : ℝ)) (B := fun _ => 4 * X) term
    have eY : ∀ G ∈ regs N j, Yc N j T G = ∑ z ∈ univ.erase u, (-1 : ℝ) *
        ∑ ψ : Fin v ↪ Fin N, (∏ e ∈ T0, cen j G (e.map ψ)) * cen j G s(ψ u, ψ z) := by
      intro G hG
      rw [eT, leaf_identity hN2 hG ℓ u T0, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => (neg_one_mul _).symm
    have res := all.congr eY
    refine weaken (4 * ((v : ℝ) + 1) ^ 2 * D) (le_add_of_nonneg_left (hc10 _)) (res.mono ?_)
    have cu : ((univ.erase u).card : ℝ) ≤ (v : ℝ) + 1 := by
      have : (univ.erase u).card ≤ v + 1 :=
        (card_erase_le.trans (by simp)).trans (Nat.le_succ v)
      exact_mod_cast this
    simp only [neg_one_sq, one_mul, sum_const, nsmul_eq_mul]
    have x0 : 0 ≤ 4 * X := by linarith
    have := mul_le_mul cu (mul_le_mul_of_nonneg_right cu x0)
      (mul_nonneg (Nat.cast_nonneg _) x0) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    refine this.trans_eq ?_
    rw [hX]; ring

/-! ## The counts and the Taylor polynomial -/

lemma inj_expand {v : ℕ} (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) :
    inj F G = ∑ T ∈ F.edgeFinset.powerset,
      pr N j ^ (F.edgeFinset \ T).card * Yc N j T G := by
  have one : ∀ φ : Fin v ↪ Fin N, (if F.map φ ≤ G then (1 : ℝ) else 0) =
      ∏ e ∈ F.edgeFinset, (cen j G (e.map φ) + pr N j) := by
    intro φ
    have e : ∀ e ∈ F.edgeFinset, cen j G (e.map φ) + pr N j = ind G (e.map φ) := by
      intro e _; unfold cen; ring
    rw [prod_congr rfl e]
    have iff : F.map φ ≤ G ↔ ∀ e ∈ F.edgeFinset, e.map φ ∈ G.edgeSet := by
      constructor
      · intro h e he
        induction e using Sym2.inductionOn with
        | hf a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          exact h ((SimpleGraph.map_adj _ _ _ _).2 ⟨a, b, he, rfl, rfl⟩)
      · intro h x y hxy
        obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hxy
        exact h s(a, b) (by simpa using hab)
    by_cases h : F.map φ ≤ G
    · rw [if_pos h]
      exact (prod_eq_one fun e he => by unfold ind; rw [if_pos (iff.1 h e he)]).symm
    · rw [if_neg h]
      rw [iff] at h
      push Not at h
      obtain ⟨e, he, hn⟩ := h
      exact (prod_eq_zero he (by unfold ind; rw [if_neg hn])).symm
  unfold inj Yc
  rw [← sum_boole]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  rw [one φ, prod_add]
  exact sum_congr rfl fun T _ => by rw [prod_const, mul_comm]

/-- Dispersion of the injective count of a graph with a cycle. -/
lemma disp_inj (v : ℕ) (F : SimpleGraph (Fin v)) (hF : v + 1 ≤ F.edgeFinset.card + Cumulants.chiG F)
    (C : ℝ) (hC : 0 ≤ C) : ∃ D : ℝ, 0 ≤ D ∧ ∀ N j : ℕ, Std N j F.edgeFinset.card C →
      Disp N j (inj F) (D * (N : ℝ) ^ (2 * v + (F.edgeFinset.card + Cumulants.chiG F - 1 - v)) *
        pr N j ^ (2 * F.edgeFinset.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) := by
  set E := F.edgeFinset with hE
  set e := E.card with he
  set k := e + Cumulants.chiG F - 1 - v with hk
  obtain ⟨D, hD, hd⟩ := disp_Yc e v C hC
  refine ⟨E.powerset.card * (E.powerset.card * D), by positivity, fun N j h => ?_⟩
  have hp := h.p_pos
  have nlE : ∀ x ∈ E, ¬x.IsDiag := fun x hx =>
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 hx)
  -- the excess of the sub-edge-sets
  have exc : Exc E k := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    set GS := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin v))) with hGS
    set VS := S.biUnion Sym2.toFinset with hVS
    have up : Cumulants.chiG GS ≤ Cumulants.chiG F + (E \ S).card := by
      have a := Cumulants.chiG_le_add (S : Set (Sym2 (Fin v))) (E \ S)
      have eq : (S : Set (Sym2 (Fin v))) ∪ ((E \ S : Finset _) : Set (Sym2 (Fin v))) =
          F.edgeSet := by
        rw [← coe_union, union_sdiff_of_subset hS, hE, SimpleGraph.coe_edgeFinset]
      rw [eq, SimpleGraph.fromEdgeSet_edgeSet] at a
      exact a
    have low : v - VS.card + 1 ≤ Cumulants.chiG GS := by
      have iso : ∀ x ∉ VS, ∀ y, GS.Reachable x y → y = x := by
        intro x hx y hr
        rw [SimpleGraph.reachable_iff_reflTransGen] at hr
        induction hr with
        | refl => rfl
        | tail _ hyz ih =>
          subst ih
          rw [hGS, SimpleGraph.fromEdgeSet_adj] at hyz
          exact absurd (mem_biUnion.2 ⟨_, hyz.1, Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)⟩) hx
      obtain ⟨z, hz⟩ := hne
      obtain ⟨w, hw⟩ : ∃ w, w ∈ VS := by
        induction z using Sym2.inductionOn with
        | hf a b =>
          exact ⟨a, mem_biUnion.2 ⟨_, hz, Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)⟩⟩
      let f : Option {x : Fin v // x ∉ VS} → GS.ConnectedComponent := fun o =>
        GS.connectedComponentMk (o.elim w Subtype.val)
      have finj : Function.Injective f := by
        rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) hab
        · rfl
        · have r := (SimpleGraph.ConnectedComponent.exact hab).symm
          exact absurd (iso b hb w r ▸ hw) hb
        · have r := SimpleGraph.ConnectedComponent.exact hab
          exact absurd (iso a ha w r ▸ hw) ha
        · have r := SimpleGraph.ConnectedComponent.exact hab
          have := iso a ha b r
          subst this; rfl
      have := Nat.card_le_card_of_injective f finj
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_coe] at this
      exact this
    have cs : (E \ S).card + S.card = e := card_sdiff_add_card_eq_card hS
    have vs : VS.card ≤ v := (card_le_univ _).trans_eq (Fintype.card_fin v)
    have se := card_le_card hS
    omega
  have each : ∀ T ∈ E.powerset, Disp N j (Yc N j T)
      (D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 *
        (regs N j).card) := by
    intro T hT
    have hT' := mem_powerset.1 hT
    exact hd N j h T (fun x hx => nlE x (hT' hx)) (card_le_card hT') k (exc.mono hT')
  have all := Disp.sum (N := N) (j := j) E.powerset (fun T => pr N j ^ (E \ T).card) each
  have eq : ∀ G ∈ regs N j, inj F G =
      ∑ T ∈ E.powerset, pr N j ^ (E \ T).card * Yc N j T G := fun G _ => inj_expand F G
  refine (all.congr eq).mono ?_
  have term : ∀ T ∈ E.powerset, (pr N j ^ (E \ T).card) ^ 2 *
      (D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * T.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) =
      D * (N : ℝ) ^ (2 * v + k) * pr N j ^ (2 * e) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card := by
    intro T hT
    have hT' := mem_powerset.1 hT
    have : (E \ T).card + T.card = e := card_sdiff_add_card_eq_card hT'
    rw [show 2 * e = (E \ T).card * 2 + 2 * T.card by omega, pow_add, pow_mul]
    ring
  rw [sum_congr rfl term, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The Taylor polynomial of `log W` has dispersion `O(j^-3)`. -/
theorem taylor_dispersion (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j →
    j ≤ dg n → j + 2 ≤ 2 * n →
      Disp (2 * n) j (Ptaylor L n j) (C * ((j : ℝ)⁻¹) ^ 3 * (regs (2 * n) j).card) := by
  obtain ⟨K, v, F, _, hF, C0, hC⟩ := Cumulants.templates L
  set Em := univ.sup fun i => (F i).edgeFinset.card with hEm
  obtain ⟨CA, A, hCA, hA⟩ := moment_count (2 * Em)
  have each : ∀ i : Fin K, ∃ D : ℝ, 0 ≤ D ∧ ∀ N j : ℕ, Std N j (F i).edgeFinset.card CA →
      Disp N j (inj (F i)) (D *
        (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
        pr N j ^ (2 * (F i).edgeFinset.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) :=
    fun i => disp_inj (v i) (F i) (hF i) CA hCA
  choose D hD0 hD using each
  set C1 := max C0 0 with hC1
  refine ⟨(univ : Finset (Fin K)).card * ∑ i : Fin K, C1 ^ 2 * 4 ^ (F i).edgeFinset.card * D i,
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => by
      have := hD0 i
      positivity), ?_⟩
  filter_upwards [hC, eventually_ge_atTop A, tendsto_bsize.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hn hnA hb hn1
  intro j hj hjd hj2
  obtain ⟨κ, c, hc, heq⟩ := hn j hj hjd
  have hj1 : 1 ≤ j := hb.trans hj
  set N := 2 * n with hN
  have hstd : ∀ i : Fin K, Std N j (F i).edgeFinset.card CA := by
    intro i
    have le : (F i).edgeFinset.card ≤ Em := le_sup (f := fun i => (F i).edgeFinset.card)
      (mem_univ i)
    exact ⟨hj1, hj2, hCA, fun H hH hK => hA n j hnA hj1 hj2 H hH (by omega)⟩
  have hR0 : (0 : ℝ) ≤ (regs N j).card := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have all := Disp.sum (N := N) (j := j) (univ : Finset (Fin K)) c
    (fun i _ => hD i N j (hstd i))
  have shift : Disp N j (Ptaylor L n j) ((univ : Finset (Fin K)).card *
      ∑ i, c i ^ 2 * (D i *
        (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
        pr N j ^ (2 * (F i).edgeFinset.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card)) := by
    obtain ⟨c0, h0⟩ := all
    refine ⟨κ + c0, (sum_congr rfl fun G hG => ?_).trans_le h0⟩
    rw [heq G hG]; ring
  refine shift.mono ?_
  have term : ∀ i : Fin K, c i ^ 2 * (D i *
      (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
      pr N j ^ (2 * (F i).edgeFinset.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) ≤
      (C1 ^ 2 * 4 ^ (F i).edgeFinset.card * D i) * (((j : ℝ)⁻¹) ^ 3 * (regs N j).card) := by
    intro i
    set e := (F i).edgeFinset.card with he
    set χ := Cumulants.chiG (F i) with hχ
    have hch : Nat.card (F i).ConnectedComponent = χ := rfl
    have h1 := hc i
    rw [hch, ← he] at h1
    have h1' : |c i| * (N : ℝ) ^ χ * (j : ℝ) ^ e ≤ C1 * N :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : (0 : ℝ) < N := by linarith
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hp := (hstd i).p_pos
    have hpj : pr N j * N ≤ 2 * j := by
      have hd := (hstd i).d_pos
      have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
      rw [pr, div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
    -- the square of `|c| p^e N^(v+k)` is small
    have v1 := hF i
    rw [hch, ← he] at v1
    set k := e + χ - 1 - v i with hk
    have key : (|c i| * pr N j ^ e) ^ 2 * (N : ℝ) ^ (2 * v i + k) ≤ C1 ^ 2 * 4 ^ e := by
      have a : |c i| * pr N j ^ e * ((N : ℝ) ^ χ * (N : ℝ) ^ e) ≤ C1 * N * 2 ^ e := by
        have b : (pr N j * N) ^ e ≤ (2 * j) ^ e :=
          pow_le_pow_left₀ (mul_nonneg hp.le hN0.le) hpj _
        calc |c i| * pr N j ^ e * ((N : ℝ) ^ χ * (N : ℝ) ^ e)
            = |c i| * (N : ℝ) ^ χ * (pr N j * N) ^ e := by rw [mul_pow]; ring
          _ ≤ |c i| * (N : ℝ) ^ χ * (2 * j) ^ e := mul_le_mul_of_nonneg_left b (by positivity)
          _ = |c i| * (N : ℝ) ^ χ * (j : ℝ) ^ e * 2 ^ e := by rw [mul_pow]; ring
          _ ≤ C1 * N * 2 ^ e := mul_le_mul_of_nonneg_right h1' (by positivity)
      have a2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hp.le _))
        (by positivity)) a 2
      have pw : (N : ℝ) ^ (2 * v i + k) * (N : ℝ) ^ 2 ≤ ((N : ℝ) ^ χ * (N : ℝ) ^ e) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (by omega)
      have a3 := (mul_le_mul_of_nonneg_left pw
        (sq_nonneg (|c i| * pr N j ^ e))).trans (le_of_eq (mul_pow _ _ 2).symm)
      have a4 := a3.trans a2
      have e4 : (C1 * N * 2 ^ e) ^ 2 = C1 ^ 2 * 4 ^ e * (N : ℝ) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 e, pow_mul]; ring
      rw [e4, ← mul_assoc] at a4
      exact le_of_mul_le_mul_right a4 (by positivity)
    have := mul_le_mul_of_nonneg_right key
      (show 0 ≤ D i * (((j : ℝ)⁻¹) ^ 3 * (regs N j).card) by
        have := hD0 i
        positivity)
    have esq : (|c i| * pr N j ^ e) ^ 2 = c i ^ 2 * pr N j ^ (2 * e) := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm e]
    rw [esq] at this
    exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => term i) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← sum_mul]
  ring

/-- The same, as a variance bound under `mu_j`. -/
theorem taylor_variance (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j →
    j ≤ dg n → j + 2 ≤ 2 * n →
      Emu (2 * n) j (fun G => (Ptaylor L n j G - Emu (2 * n) j (Ptaylor L n j)) ^ 2) ≤
        C * ((j : ℝ)⁻¹) ^ 3 := by
  obtain ⟨C, hC, h⟩ := taylor_dispersion L
  refine ⟨C, hC, h.mono fun n hn j hj hjd hj2 => ?_⟩
  obtain ⟨c, hc⟩ := hn j hj hjd hj2
  set f := Ptaylor L n j with hf
  have pos : 0 ≤ C * ((j : ℝ)⁻¹) ^ 3 := by positivity
  unfold Emu
  set s := regs (2 * n) j with hs
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) pos (le_trans ?_ hc)
  rcases s.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast h0.card_pos
  set m := (∑ G ∈ s, f G) / s.card with hm
  have e : ∑ G ∈ s, (f G - c) ^ 2 = ∑ G ∈ s, (f G - m) ^ 2 + s.card * (m - c) ^ 2 := by
    have z : ∑ G ∈ s, (f G - m) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm, mul_div_cancel₀ _ hcard.ne', sub_self]
    have : ∀ G ∈ s, (f G - c) ^ 2 = (f G - m) ^ 2 + 2 * (m - c) * (f G - m) + (m - c) ^ 2 :=
      fun G _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, z, mul_zero, add_zero,
      sum_const, nsmul_eq_mul]
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

end

end OneFactorizations.CentredMoments
