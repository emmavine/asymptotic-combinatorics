module

public import OneFactorizations.Sequential.Colour
public import OneFactorizations.Variance.Targets
public import OneFactorizations.Inclusion.Basic

@[expose] public section

/-!
# Variance of an injective count at dense degrees

For `n ≤ j ≤ d` the variance of `inj F` under `μ_j` is `O(N^(2v - 3/2))`. Only the first order
prescribed-edge expansion (`InclusionExpansion`) is used.
-/

namespace OneFactorizations.Variance

open Finset Filter OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {v M : ℕ}

/-- The number of edges (instance free). -/
def ne' {V : Type*} (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

/-- The number of cherries (instance free). -/
def alpha {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := ∑ x, (G.neighborSet x).ncard.choose 2

lemma ne'_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : ne' G = G.edgeFinset.card := by
  unfold ne'
  rw [Set.ncard_eq_toFinset_card']
  rfl

lemma ncard_eq_degree {V : Type*} (G : SimpleGraph V) (x : V) [Fintype (G.neighborSet x)] :
    (G.neighborSet x).ncard = G.degree x := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

/-- The probability that `μ_j` contains `U`. -/
def Pr (M j : ℕ) (U : SimpleGraph (Fin M)) : ℝ := Emu M j fun G => if U ≤ G then 1 else 0

lemma Pr_nonneg (j : ℕ) (U : SimpleGraph (Fin M)) : 0 ≤ Pr M j U := by
  unfold Pr Emu
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

lemma Pr_le_one (j : ℕ) (U : SimpleGraph (Fin M)) : Pr M j U ≤ 1 := by
  unfold Pr Emu
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_card_nsmul _ _ (1 : ℝ) fun _ _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  dsimp only
  split <;> norm_num

lemma map_comap_eq {a b : Type*} (χ : a ↪ b) (U : SimpleGraph b)
    (h : ∀ x y, U.Adj x y → x ∈ Set.range χ) : (U.comap χ).map χ = U := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x', y', h', rfl, rfl⟩
    exact h'
  · intro hxy
    obtain ⟨x', rfl⟩ := h x y hxy
    obtain ⟨y', rfl⟩ := h y _ hxy.symm
    exact ⟨x', y', hxy, rfl, rfl⟩

lemma nbr_map {a b : Type*} (χ : a ↪ b) (H : SimpleGraph a) (x : a) :
    (H.map χ).neighborSet (χ x) = χ '' H.neighborSet x := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image, SimpleGraph.map_adj]
  constructor
  · rintro ⟨x', y', h, hx, rfl⟩
    rw [χ.injective hx] at h
    exact ⟨y', h, rfl⟩
  · rintro ⟨y', h, rfl⟩
    exact ⟨x, y', h, rfl, rfl⟩

lemma nbr_map_out {a b : Type*} (χ : a ↪ b) (H : SimpleGraph a) (y : b) (hy : y ∉ Set.range χ) :
    (H.map χ).neighborSet y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hz
  obtain ⟨x', _, _, hx, _⟩ := hz
  exact hy ⟨x', hx⟩

lemma alpha_map {a b : Type*} [Fintype a] [Fintype b] (χ : a ↪ b) (H : SimpleGraph a) :
    alpha (H.map χ) = alpha H := by
  unfold alpha
  have h1 : ∑ x, (H.neighborSet x).ncard.choose 2 =
      ∑ y ∈ univ.map χ, ((H.map χ).neighborSet y).ncard.choose 2 := by
    rw [sum_map]
    exact sum_congr rfl fun x _ => by rw [nbr_map, Set.ncard_image_of_injective _ χ.injective]
  rw [h1]
  symm
  refine sum_subset (subset_univ _) fun y _ hy => ?_
  rw [nbr_map_out χ H y (fun ⟨x, hx⟩ => hy (mem_map.2 ⟨x, mem_univ _, hx⟩)), Set.ncard_empty,
    Nat.choose_zero_succ]

lemma ne'_map {a b : Type*} (χ : a ↪ b) (H : SimpleGraph a) : ne' (H.map χ) = ne' H := by
  unfold ne'
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ χ.sym2Map.injective]

/-- The first order expansion, for every graph spanned by at most `k` vertices. -/
lemma expansion_small (ie : InclusionExpansion) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
      ∀ U : SimpleGraph (Fin (2 * n)), (∃ χ : Fin k ↪ Fin (2 * n), ∀ x y, U.Adj x y → x ∈ Set.range χ) →
        |Pr (2 * n) j U / pdens n j ^ ne' U - (1 - (alpha U : ℝ) * (1 / j - 1 / dg n))| ≤
          C * (((j : ℝ) ^ 2)⁻¹ + ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  choose C hC using ie k
  refine ⟨∑ H : SimpleGraph (Fin k), |C H|, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have h : ∀ᶠ n in atTop, ∀ H : SimpleGraph (Fin k), ∀ j, bsize n ≤ j → j ≤ dg n →
      ∀ φ : Fin k ↪ Fin (2 * n),
        |Emu (2 * n) j (fun G => if H.map φ ≤ G then 1 else 0) / pdens n j ^ H.edgeFinset.card -
            (1 - (∑ x, ((H.degree x).choose 2 : ℝ)) * (1 / j - 1 / dg n))| ≤
          C H * (((j : ℝ) ^ 2)⁻¹ + ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    eventually_all.2 hC
  filter_upwards [h] with n hn
  rintro j hj hjd U ⟨χ, hχ⟩
  obtain ⟨H, hU⟩ : ∃ H : SimpleGraph (Fin k), H.map χ = U := ⟨_, map_comap_eq χ U hχ⟩
  have h1 := hn H j hj hjd χ
  have e1 : ne' U = H.edgeFinset.card := by rw [← hU, ne'_map, ne'_eq]
  have e2 : (alpha U : ℝ) = ∑ x, ((H.degree x).choose 2 : ℝ) := by
    rw [← hU, alpha_map]
    unfold alpha
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x _ => by rw [ncard_eq_degree]
  rw [e1, e2]
  unfold Pr
  rw [← hU]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (le_abs_self _).trans (single_le_sum (f := fun H => |C H|) (fun _ _ => abs_nonneg _)
      (mem_univ H))
  · exact add_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ## Pairs of embeddings -/

/-- The number of vertices of `ψ` which lie in the image of `φ`. -/
def ov (φ ψ : Fin v ↪ Fin M) : ℕ := (univ.filter fun x => ψ x ∈ Set.range φ).card

lemma card_fixed (φ : Fin v ↪ Fin M) (S : Finset (Fin v)) (hM : 0 < M) :
    ((univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ).card : ℝ) ≤
      (v : ℝ) ^ S.card * (M : ℝ) ^ (v - S.card) := by
  let A : Fin v → Finset (Fin M) := fun x => if x ∈ S then univ.image φ else univ
  have h : (univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ).card ≤
      (Fintype.piFinset A).card := by
    refine card_le_card_of_injOn (fun ψ => (ψ : Fin v → Fin M)) (fun ψ hψ => ?_)
      (fun a _ b _ h => DFunLike.coe_injective h)
    rw [mem_coe, Fintype.mem_piFinset]
    intro x
    simp only [A]
    split
    · rename_i hx
      obtain ⟨y, hy⟩ := (mem_filter.1 hψ).2 x hx
      exact mem_image.2 ⟨y, mem_univ _, hy⟩
    · exact mem_univ _
  rw [Fintype.card_piFinset] at h
  have h2 : ∏ x, (A x).card ≤ v ^ S.card * M ^ (v - S.card) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun x => x ∈ S)]
    refine Nat.mul_le_mul ?_ ?_
    · rw [filter_univ_mem]
      refine prod_le_pow_card _ _ _ fun x hx => ?_
      simp only [A, if_pos hx]
      exact card_image_le.trans_eq (card_fin v)
    · refine (prod_le_pow_card _ _ M fun x hx => ?_).trans_eq ?_
      · simp only [A, if_neg (mem_filter.1 hx).2, card_univ, Fintype.card_fin, le_refl]
      · congr 1
        rw [filter_not, filter_univ_mem, card_sdiff_of_subset (subset_univ S), card_univ,
          Fintype.card_fin]
  exact_mod_cast h.trans h2

lemma card_ov (φ : Fin v ↪ Fin M) (k : ℕ) (hM : 0 < M) :
    ((univ.filter fun ψ : Fin v ↪ Fin M => k ≤ ov φ ψ).card : ℝ) ≤
      (v.choose k : ℝ) * ((v : ℝ) ^ k * (M : ℝ) ^ (v - k)) := by
  have h : (univ.filter fun ψ : Fin v ↪ Fin M => k ≤ ov φ ψ) ⊆
      (powersetCard k (univ : Finset (Fin v))).biUnion fun S =>
        univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ := by
    intro ψ hψ
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (mem_filter.1 hψ).2
    exact mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hc⟩,
      mem_filter.2 ⟨mem_univ _, fun x hx => (mem_filter.1 (hS hx)).2⟩⟩
  refine (Nat.cast_le.2 ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ ((v : ℝ) ^ k * (M : ℝ) ^ (v - k)) fun S hS => ?_).trans_eq ?_
  · have := card_fixed φ S hM
    rwa [(mem_powersetCard.1 hS).2] at this
  · rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The covariance of two copies -/

lemma sup_support (F : SimpleGraph (Fin v)) (φ ψ : Fin v ↪ Fin M) (hM : v + v ≤ M) :
    ∃ χ : Fin (v + v) ↪ Fin M, ∀ x y, (F.map φ ⊔ F.map ψ).Adj x y → x ∈ Set.range χ := by
  have h1 : (univ.image φ ∪ univ.image ψ).card ≤ v + v :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (card_fin v))
      (card_image_le.trans_eq (card_fin v)))
  obtain ⟨T, hT, hTc⟩ := exists_superset_card_eq h1 (by rwa [Fintype.card_fin])
  refine ⟨⟨fun i => (T.equivFinOfCardEq hTc).symm i, fun a b h =>
    (T.equivFinOfCardEq hTc).symm.injective (Subtype.ext h)⟩, fun x y h => ?_⟩
  have hx : x ∈ T := by
    refine hT (mem_union.2 ?_)
    rcases h with h | h <;> rw [SimpleGraph.map_adj] at h <;> obtain ⟨a, _, _, rfl, _⟩ := h
    · exact Or.inl (mem_image_of_mem _ (mem_univ _))
    · exact Or.inr (mem_image_of_mem _ (mem_univ _))
  exact ⟨T.equivFinOfCardEq hTc ⟨x, hx⟩,
    congrArg Subtype.val ((T.equivFinOfCardEq hTc).symm_apply_apply ⟨x, hx⟩)⟩

/-- Two copies with at most one common vertex share no edge. -/
lemma ne'_sup (F : SimpleGraph (Fin v)) (φ ψ : Fin v ↪ Fin M) (h : ov φ ψ ≤ 1) :
    ne' (F.map φ ⊔ F.map ψ) = ne' F + ne' F := by
  have hd : Disjoint (F.map φ).edgeSet (F.map ψ).edgeSet := by
    rw [Set.disjoint_left]
    intro z
    induction z using Sym2.ind with
    | h x y =>
      intro h1 h2
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at h1 h2
      obtain ⟨a, b, hab, rfl, rfl⟩ := h1
      obtain ⟨c, e, hce, hc, he⟩ := h2
      have mc : c ∈ univ.filter (fun x => ψ x ∈ Set.range φ) :=
        mem_filter.2 ⟨mem_univ _, a, hc.symm⟩
      have me : e ∈ univ.filter (fun x => ψ x ∈ Set.range φ) :=
        mem_filter.2 ⟨mem_univ _, b, he.symm⟩
      exact hce.ne (card_le_one.1 h c mc e me)
  have e : (F.map φ ⊔ F.map ψ).edgeSet = (F.map φ).edgeSet ∪ (F.map ψ).edgeSet :=
    SimpleGraph.edgeSet_sup _ _
  have h1 := ne'_map φ F
  have h2 := ne'_map ψ F
  unfold ne' at h1 h2 ⊢
  rw [e, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), h1, h2]

lemma alpha_sup_disjoint (F : SimpleGraph (Fin v)) (φ ψ : Fin v ↪ Fin M) (h : ov φ ψ = 0) :
    alpha (F.map φ ⊔ F.map ψ) = alpha F + alpha F := by
  have hr : ∀ x, x ∈ Set.range φ → x ∉ Set.range ψ := by
    rintro x h1 ⟨b, rfl⟩
    rw [ov, card_eq_zero] at h
    exact notMem_empty b (h ▸ mem_filter.2 ⟨mem_univ _, h1⟩)
  have key : ∀ x, ((F.map φ ⊔ F.map ψ).neighborSet x).ncard.choose 2 =
      ((F.map φ).neighborSet x).ncard.choose 2 + ((F.map ψ).neighborSet x).ncard.choose 2 := by
    intro x
    have e : (F.map φ ⊔ F.map ψ).neighborSet x =
        (F.map φ).neighborSet x ∪ (F.map ψ).neighborSet x := rfl
    by_cases hx : x ∈ Set.range φ
    · rw [e, nbr_map_out ψ F x (hr x hx), Set.union_empty, Set.ncard_empty, Nat.choose_zero_succ,
        add_zero]
    · rw [e, nbr_map_out φ F x hx, Set.empty_union, Set.ncard_empty, Nat.choose_zero_succ, zero_add]
  have h1 := alpha_map φ F
  have h2 := alpha_map ψ F
  unfold alpha at h1 h2 ⊢
  rw [sum_congr rfl fun x _ => key x, sum_add_distrib, h1, h2]

lemma alpha_le {a : Type*} [Fintype a] (G : SimpleGraph a) : alpha G ≤ Fintype.card a ^ 3 := by
  unfold alpha
  refine (sum_le_card_nsmul _ _ (Fintype.card a ^ 2) fun x _ => ?_).trans_eq ?_
  · refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
    exact (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  · rw [card_univ, smul_eq_mul]; ring

/-! ## The variance -/

/-- The variance of a random variable on the regular graphs. -/
def Var (M j : ℕ) (g : SimpleGraph (Fin M) → ℝ) : ℝ := Emu M j fun G => (g G - Emu M j g) ^ 2

lemma var_eq (M j : ℕ) (hne : (regs M j).Nonempty) (g : SimpleGraph (Fin M) → ℝ) :
    Var M j g = Emu M j (fun G => g G ^ 2) - Emu M j g ^ 2 := by
  have h0 : ((regs M j).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  unfold Var Emu
  set m := (∑ G ∈ regs M j, g G) / ((regs M j).card : ℝ) with hm
  have hs : ∑ G ∈ regs M j, g G = m * (regs M j).card := by rw [hm, div_mul_cancel₀ _ h0]
  have : ∑ G ∈ regs M j, (g G - m) ^ 2 =
      ∑ G ∈ regs M j, g G ^ 2 - m ^ 2 * (regs M j).card := by
    have e : ∀ G ∈ regs M j, (g G - m) ^ 2 = g G ^ 2 - 2 * m * g G + m ^ 2 := fun _ _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul]
    ring
  rw [this, sub_div, mul_div_cancel_right₀ _ h0]

lemma var_inj_eq (F : SimpleGraph (Fin v)) (j : ℕ) (hne : (regs M j).Nonempty) :
    Var M j (inj F) = ∑ φ : Fin v ↪ Fin M, ∑ ψ : Fin v ↪ Fin M,
      (Pr M j (F.map φ ⊔ F.map ψ) - Pr M j (F.map φ) * Pr M j (F.map ψ)) := by
  rw [var_eq M j hne]
  have h1 : Emu M j (inj F) = ∑ φ : Fin v ↪ Fin M, Pr M j (F.map φ) := Emu_inj F j
  have h2 : Emu M j (fun G => inj F G ^ 2) =
      ∑ φ : Fin v ↪ Fin M, ∑ ψ : Fin v ↪ Fin M, Pr M j (F.map φ ⊔ F.map ψ) := by
    have e : ∀ G : SimpleGraph (Fin M), inj F G ^ 2 =
        ∑ φ : Fin v ↪ Fin M, ∑ ψ : Fin v ↪ Fin M,
          if F.map φ ⊔ F.map ψ ≤ G then (1 : ℝ) else 0 := by
      intro G
      have : inj F G = ∑ φ : Fin v ↪ Fin M, if F.map φ ≤ G then (1 : ℝ) else 0 := by
        unfold inj
        rw [sum_boole]
      rw [this, sq, sum_mul_sum]
      refine sum_congr rfl fun φ _ => sum_congr rfl fun ψ _ => ?_
      rw [ite_zero_mul_ite_zero, one_mul]
      simp only [sup_le_iff]
    unfold Pr Emu
    rw [sum_congr rfl fun G _ => e G, sum_comm]
    rw [sum_div]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_comm, sum_div]
  rw [h1, h2, sq, sum_mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun φ _ => by rw [sum_sub_distrib]

/-- The elementary comparison of the main terms. -/
lemma cov_one {PU PA q a b δ η Cb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : |PU - q * q * (1 - b * δ)| ≤ η) (hA : |PA - q * (1 - a * δ)| ≤ η) (hPA : |PA| ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haC : a ≤ Cb) (hbC : b ≤ Cb) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) :
    |PU - PA * PA| ≤ (3 * Cb + Cb ^ 2) * δ + (2 + Cb) * η + η := by
  have hC : 0 ≤ Cb := ha.trans haC
  set m := q * (1 - a * δ) with hm
  have hm1 : |m| ≤ 1 + Cb := by
    have had : a * δ ≤ Cb := (mul_le_of_le_one_right ha hδ1).trans haC
    have h0 : 0 ≤ a * δ := mul_nonneg ha hδ
    rw [hm, abs_mul, abs_of_nonneg hq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans ?_
    rw [abs_le]; constructor <;> linarith
  have h1 : |m * m - PA * PA| ≤ (2 + Cb) * η := by
    have e : m * m - PA * PA = (m - PA) * (m + PA) := by ring
    rw [e, abs_mul, mul_comm (2 + Cb)]
    refine mul_le_mul (by rwa [abs_sub_comm]) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hη
  have h2 : |q * q * (1 - b * δ) - m * m| ≤ (3 * Cb + Cb ^ 2) * δ := by
    have e : q * q * (1 - b * δ) - m * m = q * q * (δ * (2 * a - b - a ^ 2 * δ)) := by
      rw [hm]; ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg hq0 hq0)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hq1 hq0 hq1)).trans ?_
    rw [abs_mul, abs_of_nonneg hδ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hδ
    have haa : a ^ 2 * δ ≤ Cb ^ 2 :=
      (mul_le_of_le_one_right (sq_nonneg a) hδ1).trans (pow_le_pow_left₀ ha haC 2)
    have h0 : 0 ≤ a ^ 2 * δ := mul_nonneg (sq_nonneg a) hδ
    rw [abs_le]; constructor <;> linarith
  have e : PU - PA * PA = (PU - q * q * (1 - b * δ)) + (q * q * (1 - b * δ) - m * m)
      + (m * m - PA * PA) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hU h2)) h1).trans_eq ?_
  ring

lemma cov_disjoint {PU PA q a δ η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : |PU - q * q * (1 - (a + a) * δ)| ≤ η) (hA : |PA - q * (1 - a * δ)| ≤ η) (hPA : |PA| ≤ 1)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) :
    |PU - PA * PA| ≤ a ^ 2 * δ ^ 2 + (2 + a) * η + η := by
  set m := q * (1 - a * δ) with hm
  have hm1 : |m| ≤ 1 + a := by
    have had : a * δ ≤ a := mul_le_of_le_one_right ha hδ1
    have h0 : 0 ≤ a * δ := mul_nonneg ha hδ
    rw [hm, abs_mul, abs_of_nonneg hq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans ?_
    rw [abs_le]; constructor <;> linarith
  have h1 : |m * m - PA * PA| ≤ (2 + a) * η := by
    have e : m * m - PA * PA = (m - PA) * (m + PA) := by ring
    rw [e, abs_mul, mul_comm (2 + a)]
    refine mul_le_mul (by rwa [abs_sub_comm]) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hη
  have h2 : |q * q * (1 - (a + a) * δ) - m * m| ≤ a ^ 2 * δ ^ 2 := by
    have e : q * q * (1 - (a + a) * δ) - m * m = -(q * q * (a ^ 2 * δ ^ 2)) := by
      rw [hm]; ring
    have h0 : 0 ≤ a ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hq0 hq0) h0)]
    exact mul_le_of_le_one_left h0 (mul_le_one₀ hq1 hq0 hq1)
  have e : PU - PA * PA = (PU - q * q * (1 - (a + a) * δ)) + (q * q * (1 - (a + a) * δ) - m * m)
      + (m * m - PA * PA) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hU h2)) h1).trans_eq ?_
  ring

/-- **Variance of injective counts at dense degrees.** -/
theorem var_inj_dense (ie : InclusionExpansion) (F : SimpleGraph (Fin v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
      Var (2 * n) j (inj F) ≤
        C * (((2 * n : ℕ) : ℝ) ^ (2 * v) * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C0, hC0, he⟩ := expansion_small ie (v + v)
  set Cb : ℝ := ((2 * v + 1 : ℕ) : ℝ) ^ 3 + (alpha F : ℝ) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set a1 : ℝ := 4 * (alpha F : ℝ) ^ 2 + (2 + (alpha F : ℝ)) * (9 * C0) + 9 * C0 with ha1
  set a2 : ℝ := 2 * (3 * Cb + Cb ^ 2) + (2 + Cb) * (9 * C0) + 9 * C0 with ha2
  set b1 : ℝ := (v.choose 1 : ℝ) * (v : ℝ) ^ 1 with hb1
  set b2 : ℝ := (v.choose 2 : ℝ) * (v : ℝ) ^ 2 with hb2
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have hb10 : 0 ≤ b1 := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  refine ⟨a1 + a2 * b1 + 2 * b2, by positivity, ?_⟩
  -- graphs on many vertices
  have hbig : ∀ᶠ n : ℕ in atTop, (2 * v + 2) ≤ n := eventually_ge_atTop _
  filter_upwards [he, hbig, tendsto_bsize.eventually_ge_atTop 1,
    (eventually_gt_atTop 0)] with n hn hnv _ hn0 j hj hjd
  have hbn : bsize n ≤ n := by
    have h2 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
    have h : bsize n < n + 1 := by
      unfold bsize
      refine (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 ?_
      have h3 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
      refine h3.trans_lt ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
      have h4 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      push_cast
      nlinarith
    omega
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : N = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hj1 : (n : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjdr : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < dg n := by linarith
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 hd0
  have hp1 : p ≤ 1 := by rw [hp]; unfold pdens; rw [div_le_one hd0]; exact hjdr
  set δ : ℝ := 1 / j - 1 / dg n with hδd
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le hj0 hjdr)
  have hδ2 : δ ≤ 2 / N := by
    have h1 : 1 / (j : ℝ) ≤ 1 / n := one_div_le_one_div_of_le (by linarith) hj1
    have h2 : (0 : ℝ) ≤ 1 / dg n := by positivity
    have h3 : (2 : ℝ) / N = 1 / n := by rw [hNn]; field_simp
    rw [hδd, h3]; linarith
  have hδ1 : δ ≤ 1 := by
    refine hδ2.trans ?_
    rw [div_le_one hN0, hNn]; linarith
  set r : ℝ := N ^ (-(3 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hN0.le _
  have h32 : N ^ (-(2 : ℝ)) ≤ r := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN2 : (N ^ 2)⁻¹ = N ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hN0.le, Real.rpow_two]
  have hj2 : ((j : ℝ) ^ 2)⁻¹ ≤ 4 * r := by
    have h1 : ((j : ℝ) ^ 2)⁻¹ ≤ 4 * (N ^ 2)⁻¹ := by
      have h2 : ((j : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
        have := pow_le_pow_left₀ (by positivity) hj1 2
        exact inv_anti₀ (by positivity) this
      refine h2.trans_eq ?_
      rw [hNn]; field_simp; ring
    rw [hN2] at h1
    linarith
  set η : ℝ := 9 * C0 * r with hη
  have hη0 : 0 ≤ η := by positivity
  have hne : (regs (2 * n) j).Nonempty := by
    have h := zbar_pos hn0 (j := j) (by omega) hjd
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold zbar Emu at h
    rw [h0] at h
    simp at h
  -- the expansion for a graph on at most `2v` vertices
  have hexp : ∀ U : SimpleGraph (Fin (2 * n)),
      (∃ χ : Fin (v + v) ↪ Fin (2 * n), ∀ x y, U.Adj x y → x ∈ Set.range χ) →
      |Pr (2 * n) j U - p ^ ne' U * (1 - (alpha U : ℝ) * δ)| ≤ η := by
    intro U hU
    have h := hn j (hbn.trans hj) hjd U hU
    have hpe := pow_pos hp0 (ne' U)
    have h' : ((j : ℝ) ^ 2)⁻¹ + r ≤ 9 * r := by linarith
    have h2 := h.trans (mul_le_mul_of_nonneg_left h' hC0)
    have e : Pr (2 * n) j U - p ^ ne' U * (1 - (alpha U : ℝ) * δ) =
        (Pr (2 * n) j U / p ^ ne' U - (1 - (alpha U : ℝ) * δ)) * p ^ ne' U := by
      rw [sub_mul, div_mul_cancel₀ _ hpe.ne', mul_comm (p ^ ne' U)]
    rw [e, abs_mul, abs_of_pos hpe]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hp0.le hp1)).trans ?_
    exact h2.trans_eq (by rw [hη]; ring)
  have hvv : v + v ≤ 2 * n := by omega
  have hsingle : ∀ φ : Fin v ↪ Fin (2 * n),
      |Pr (2 * n) j (F.map φ) - p ^ ne' F * (1 - (alpha F : ℝ) * δ)| ≤ η := by
    intro φ
    have h := hexp (F.map φ) (by simpa using sup_support F φ φ hvv)
    rwa [ne'_map, alpha_map] at h
  -- equal probabilities by symmetry
  have hsym : ∀ φ ψ : Fin v ↪ Fin (2 * n), Pr (2 * n) j (F.map φ) = Pr (2 * n) j (F.map ψ) := by
    intro φ ψ
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (2 * n)), ∀ x, σ (φ x) = ψ x := by
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair φ ψ φ.injective ψ.injective
      exact ⟨σ, hσ⟩
    unfold Pr Emu
    congr 1
    have e : F.map ψ = (F.map φ).map σ.toEmbedding := by
      rw [SimpleGraph.map_map]
      congr 1
      funext x
      exact (hσ x).symm
    rw [← Inclusion.sum_regs_comap σ (fun G => if F.map φ ≤ G then (1 : ℝ) else 0)]
    refine sum_congr rfl fun G _ => ?_
    rw [e]
    exact if_congr (SimpleGraph.map_le_iff_le_comap (f := σ.toEmbedding)).symm rfl rfl
  -- the three kinds of pairs
  set cov : (Fin v ↪ Fin (2 * n)) → (Fin v ↪ Fin (2 * n)) → ℝ := fun φ ψ =>
    Pr (2 * n) j (F.map φ ⊔ F.map ψ) - Pr (2 * n) j (F.map φ) * Pr (2 * n) j (F.map ψ) with hcov
  have hbound : ∀ φ ψ : Fin v ↪ Fin (2 * n), cov φ ψ ≤
      a1 * r + (if 1 ≤ ov φ ψ then a2 * N⁻¹ else 0) + (if 2 ≤ ov φ ψ then 2 else 0) := by
    intro φ ψ
    have hr1 : 0 ≤ a1 * r := mul_nonneg ha10 hr0
    have hr2 : 0 ≤ a2 * N⁻¹ := mul_nonneg ha20 (inv_nonneg.2 hN0.le)
    have hPA : |Pr (2 * n) j (F.map φ)| ≤ 1 := by
      rw [abs_of_nonneg (Pr_nonneg _ _)]; exact Pr_le_one _ _
    have hq0 : 0 ≤ p ^ ne' F := pow_nonneg hp0.le _
    have hq1 : p ^ ne' F ≤ 1 := pow_le_one₀ hp0.le hp1
    have hcovd : cov φ ψ =
        Pr (2 * n) j (F.map φ ⊔ F.map ψ) - Pr (2 * n) j (F.map φ) * Pr (2 * n) j (F.map φ) := by
      simp only [hcov, hsym ψ φ]
    by_cases h2 : 2 ≤ ov φ ψ
    · rw [if_pos (by omega : 1 ≤ ov φ ψ), if_pos h2]
      have h3 : cov φ ψ ≤ 1 := by
        refine (sub_le_self _ (mul_nonneg (Pr_nonneg _ _) (Pr_nonneg _ _))).trans (Pr_le_one _ _)
      linarith
    rw [if_neg h2, add_zero]
    have hU := hexp _ (sup_support F φ ψ hvv)
    rw [ne'_sup F φ ψ (by omega), pow_add] at hU
    by_cases h1 : 1 ≤ ov φ ψ
    · rw [if_pos h1]
      have halpha : (alpha (F.map φ ⊔ F.map ψ) : ℝ) ≤ Cb := by
        -- the union has few non-isolated vertices
        obtain ⟨χ, hχ⟩ := sup_support F φ ψ hvv
        have h := alpha_le ((F.map φ ⊔ F.map ψ).comap χ)
        rw [← alpha_map χ, map_comap_eq χ _ hχ, Fintype.card_fin] at h
        have h' : (alpha (F.map φ ⊔ F.map ψ) : ℝ) ≤ ((2 * v + 1 : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega) 3)
        rw [hCb]
        exact h'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have h := cov_one (Cb := Cb) hq0 hq1 hU (hsingle φ) hPA (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (by rw [hCb]; exact le_add_of_nonneg_left (by positivity))
        halpha hδ0 hδ1 hη0
      rw [hcovd]
      refine (le_abs_self _).trans (h.trans ?_)
      have hrN : r ≤ N⁻¹ := by
        rw [hr, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hηN : η ≤ 9 * C0 * N⁻¹ := mul_le_mul_of_nonneg_left hrN (by positivity)
      have hx : (3 * Cb + Cb ^ 2) * δ ≤ 2 * (3 * Cb + Cb ^ 2) * N⁻¹ := by
        refine (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans_eq ?_
        rw [div_eq_mul_inv]; ring
      have hy := mul_le_mul_of_nonneg_left hηN (show (0:ℝ) ≤ 2 + Cb by positivity)
      have : a2 * N⁻¹ = 2 * (3 * Cb + Cb ^ 2) * N⁻¹ + (2 + Cb) * (9 * C0 * N⁻¹) +
          9 * C0 * N⁻¹ := by rw [ha2]; ring
      linarith
    · rw [if_neg h1, add_zero]
      rw [alpha_sup_disjoint F φ ψ (by omega), Nat.cast_add] at hU
      have h := cov_disjoint hq0 hq1 hU (hsingle φ) hPA (Nat.cast_nonneg _) hδ0 hδ1 hη0
      rw [hcovd]
      refine (le_abs_self _).trans (h.trans ?_)
      have hδr : δ ^ 2 ≤ 4 * r := by
        have h3 := pow_le_pow_left₀ hδ0 hδ2 2
        have e : (2 / N) ^ 2 = 4 * (N ^ 2)⁻¹ := by field_simp; ring
        rw [e, hN2] at h3
        linarith
      have hx := mul_le_mul_of_nonneg_left hδr (sq_nonneg (alpha F : ℝ))
      have : a1 * r = (alpha F : ℝ) ^ 2 * (4 * r) + (2 + (alpha F : ℝ)) * η + η := by
        rw [ha1, hη]; ring
      linarith
  -- sum over the pairs
  have hcnt : (Fintype.card (Fin v ↪ Fin (2 * n)) : ℝ) ≤ N ^ v := by
    have h : Fintype.card (Fin v ↪ Fin (2 * n)) ≤ (2 * n) ^ v := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    rw [hN]
    exact_mod_cast h
  have hinner : ∀ φ : Fin v ↪ Fin (2 * n), ∑ ψ, cov φ ψ ≤
      a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)) := by
    intro φ
    refine (sum_le_sum fun ψ _ => hbound φ ψ).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    have hc : ∀ k, ((univ.filter fun ψ : Fin v ↪ Fin (2 * n) => k ≤ ov φ ψ).card : ℝ) ≤
        (v.choose k : ℝ) * (v : ℝ) ^ k * N ^ (v - k) := by
      intro k
      have := card_ov φ k (by omega : 0 < 2 * n)
      rw [← hN, ← mul_assoc] at this
      exact this
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcnt (mul_nonneg ha10 hr0)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc 1) (mul_nonneg ha20 (inv_nonneg.2 hN0.le))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc 2) zero_le_two
  rw [var_inj_eq F j hne]
  change ∑ φ, ∑ ψ, cov φ ψ ≤ _
  refine (sum_le_sum fun φ _ => hinner φ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hX0 : 0 ≤ a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)) := by
    have : 0 ≤ N⁻¹ := inv_nonneg.2 hN0.le
    have := hN0.le
    positivity
  refine (mul_le_mul_of_nonneg_right hcnt hX0).trans ?_
  -- the three terms are all of order `N^(2v - 3/2)`
  have t2 : b1 * (N ^ v * (N⁻¹ * N ^ (v - 1))) ≤ b1 * (N ^ (2 * v) * r) := by
    rcases Nat.eq_zero_or_pos v with hv | hv
    · simp [hb1, hv]
    refine mul_le_mul_of_nonneg_left ?_ hb10
    have e : N ^ v * (N⁻¹ * N ^ (v - 1)) = N ^ (2 * v) * (N ^ 2)⁻¹ := by
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (w + 1) = w + w + 2 by ring, pow_add, pow_add, pow_succ]
      field_simp
      try ring
    rw [e, hN2]
    exact mul_le_mul_of_nonneg_left h32 (pow_nonneg hN0.le _)
  have t3 : b2 * (N ^ v * N ^ (v - 2)) ≤ b2 * (N ^ (2 * v) * r) := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · simp [hb2, Nat.choose_eq_zero_of_lt hv]
    refine mul_le_mul_of_nonneg_left ?_ hb20
    have e : N ^ v * N ^ (v - 2) = N ^ (2 * v) * (N ^ 2)⁻¹ := by
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (w + 2) = w + w + 2 + 2 by ring, pow_add, pow_add, pow_add,
        pow_add]
      field_simp
      try ring
    rw [e, hN2]
    exact mul_le_mul_of_nonneg_left h32 (pow_nonneg hN0.le _)
  have t1 : N ^ v * (a1 * r * N ^ v) = a1 * (N ^ (2 * v) * r) := by
    rw [two_mul, pow_add]; ring
  have u2 := mul_le_mul_of_nonneg_left t2 ha20
  have u3 := mul_le_mul_of_nonneg_left t3 (zero_le_two (α := ℝ))
  calc N ^ v * (a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)))
      = N ^ v * (a1 * r * N ^ v) + a2 * (b1 * (N ^ v * (N⁻¹ * N ^ (v - 1))))
          + 2 * (b2 * (N ^ v * N ^ (v - 2))) := by ring
    _ ≤ a1 * (N ^ (2 * v) * r) + a2 * (b1 * (N ^ (2 * v) * r)) + 2 * (b2 * (N ^ (2 * v) * r)) :=
        add_le_add (add_le_add t1.le u2) u3
    _ = (a1 + a2 * b1 + 2 * b2) * (N ^ (2 * v) * r) := by ring

end

end OneFactorizations.Variance
