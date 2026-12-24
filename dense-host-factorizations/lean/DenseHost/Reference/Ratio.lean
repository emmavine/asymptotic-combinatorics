module

public import DenseHost.Reference.Colours
public import DenseHost.Reference.HomCount
public import DenseHost.Steps
public import DenseHost.Existence.Section8

@[expose] public section

/-!
# Lemma 9.5 and `Step9`

`Step9` is proved from one statement on the complete graph, `Prop93` (Proposition 9.3 (ii) of the article): the
expansion of `log z_j` down to the degree `N^κ`. Lemma 9.4 is obtained from `section8` applied to `K_N`, so the
variance and expectation estimates of the library are not used here.
-/

namespace DenseHost

open Finset Filter Matrix OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-- Proposition 9.3 (ii): `log z_j = log (pm p^n) + E Λ + O(j^(-3/2) + N^(-2))` for `j ≥ N^κ`.
The library has it for `j ≥ N^(1/200)`. -/
def Prop93 : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 3 → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ ω' > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j : ℕ,
    ((2 * n : ℕ) : ℝ) ^ κ ≤ j → j ≤ dg n →
      |Real.log (zbar (2 * n) j) - Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) -
          Emu (2 * n) j (Ptaylor L n j)| ≤
        C * ((j : ℝ) ^ (-(1 + ω')) + (((2 * n : ℕ) : ℝ) ^ 2)⁻¹)

/-- `Section9` with an exponent below any given bound and an order above any given one. -/
def Section9' : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ρ0 > (0 : ℝ), ∀ l0 : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ0 ∧
    ∃ L : ℕ, l0 ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ j, blk δ n ≤ j → j ≤ g →
      ∀ H ∈ factors G j, Dev L G g j H ≤ 1 / j → opNorm (centred H j) ≤ (j : ℝ) ^ (-ρ)) ∧
    (∀ K : ℕ, ∃ C' : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      ∀ F : Fin g → Equiv.Perm (Fin (2 * n)), IsPartial F →
        colourGraph F = G → ∀ j, blk δ n ≤ j → j ≤ g →
        avgSub j F (fun H => if opNorm (centred H j) ≤ 2 * (j : ℝ) ^ (-ρ) then 0 else 1) ≤
          C' * (((2 * n : ℕ) : ℝ) ^ K)⁻¹) ∧
    (∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ Icc (blk δ n) g, e j ≤ ε ∧
        ∀ j, blk δ n ≤ j → j ≤ g → ∀ H ∈ factors G j, opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) →
          0 < Z H ∧ |Real.log (Z H / rref n g G j)| ≤ e j + C * Dev L G g j H)

namespace Reference

/-! ### Products -/

lemma abs_prod_le' {ι : Type*} (T : Finset ι) (u : ι → ℝ) {B : ℝ} (h : ∀ i, |u i| ≤ B) :
    |∏ i ∈ T, u i| ≤ B ^ T.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i

lemma prod_sub_le {ι : Type*} (T : Finset ι) {B : ℝ} (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u w : ι → ℝ) (η : ℝ), 0 ≤ η → (∀ i, |u i| ≤ B) → (∀ i, |w i| ≤ B) → (∀ i, |u i - w i| ≤ η) →
      |∏ i ∈ T, u i - ∏ i ∈ T, w i| ≤ K * η := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert a T ha ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨B ^ T.card + B * K, by positivity, fun u w η hη hu hw huw => ?_⟩
    rw [prod_insert ha, prod_insert ha]
    have e : u a * ∏ i ∈ T, u i - w a * ∏ i ∈ T, w i =
        (u a - w a) * ∏ i ∈ T, u i + w a * (∏ i ∈ T, u i - ∏ i ∈ T, w i) := by ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm (B ^ _)]
      exact mul_le_mul (huw a) (abs_prod_le' T u hu) (abs_nonneg _) hη
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul (hw a) (hK u w η hη hu hw huw) (abs_nonneg _) hB

/-- The second difference of a product. -/
lemma prod_sub2_le {ι : Type*} (T : Finset ι) {B Λ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u u' w w' : ι → ℝ) (η d : ℝ), 0 ≤ η → 0 ≤ d → (∀ i, |u i| ≤ B) → (∀ i, |u' i| ≤ B) → (∀ i, |w i| ≤ B) →
      (∀ i, |w' i| ≤ B) → (∀ i, |u i - w i| ≤ η) → (∀ i, |u' i - w' i| ≤ η) → (∀ i, |u i - u' i| ≤ Λ * d) →
      (∀ i, |w i - w' i| ≤ Λ * d) → (∀ i, |(u i - w i) - (u' i - w' i)| ≤ η * d) →
      |(∏ i ∈ T, u i - ∏ i ∈ T, w i) - (∏ i ∈ T, u' i - ∏ i ∈ T, w' i)| ≤ K * η * d := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert a T ha ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨K1, hK10, hK1⟩ := prod_sub_le T hB
    refine ⟨B ^ T.card + K1 * Λ + Λ * K1 + B * K, by positivity,
      fun u u' w w' η d hη hd hu hu' hw hw' h1 h2 h3 h4 h5 => ?_⟩
    simp only [prod_insert ha]
    set U := ∏ i ∈ T, u i with hU
    set U' := ∏ i ∈ T, u' i with hU'
    set W := ∏ i ∈ T, w i with hW
    set W' := ∏ i ∈ T, w' i with hW'
    have e : (u a * U - w a * W) - (u' a * U' - w' a * W') =
        ((u a - w a) - (u' a - w' a)) * U + (u' a - w' a) * (U - U') + (w a - w' a) * (U - W) +
          w' a * ((U - W) - (U' - W')) := by ring
    have p1 : |((u a - w a) - (u' a - w' a)) * U| ≤ B ^ T.card * η * d := by
      rw [abs_mul]
      refine (mul_le_mul (h5 a) (abs_prod_le' T u hu) (abs_nonneg _) (mul_nonneg hη hd)).trans_eq ?_
      ring
    have p2 : |(u' a - w' a) * (U - U')| ≤ K1 * Λ * η * d := by
      rw [abs_mul]
      refine (mul_le_mul (h2 a) (hK1 u u' (Λ * d) (mul_nonneg hΛ hd) hu hu' h3) (abs_nonneg _) hη).trans_eq ?_
      ring
    have p3 : |(w a - w' a) * (U - W)| ≤ Λ * K1 * η * d := by
      rw [abs_mul]
      refine (mul_le_mul (h4 a) (hK1 u w η hη hu hw h1) (abs_nonneg _) (mul_nonneg hΛ hd)).trans_eq ?_
      ring
    have p4 : |w' a * ((U - W) - (U' - W'))| ≤ B * K * η * d := by
      rw [abs_mul]
      refine (mul_le_mul (hw' a) (hK u u' w w' η d hη hd hu hu' hw hw' h1 h2 h3 h4 h5) (abs_nonneg _) hB).trans_eq ?_
      ring
    rw [e, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add p1 p2)) p3)) p4)

/-! ### Monomials -/

variable {μ : Type*} [Fintype μ]

/-- The monomial `x^(s none) ∏ y_F^(s F)`. -/
def mono (s : Option μ →₀ ℕ) (x : ℝ) (y : μ → ℝ) : ℝ := x ^ s none * ∏ F, y F ^ s (some F)

/-- The degree in the counts. -/
def mdeg (s : Option μ →₀ ℕ) : ℕ := ∑ F, s (some F)

lemma mono_eq (s : Option μ →₀ ℕ) (x : ℝ) (y : μ → ℝ) :
    mono s x y = x ^ s none * ∏ p : Σ F : μ, Fin (s (some F)), y p.1 := by
  unfold mono
  rw [Fintype.prod_sigma]
  congr 1
  refine prod_congr rfl fun F _ => ?_
  simp

lemma card_sig (s : Option μ →₀ ℕ) : (univ : Finset (Σ F : μ, Fin (s (some F)))).card = mdeg s := by
  rw [card_univ, Fintype.card_sigma]
  simp [mdeg]

lemma mono_div (s : Option μ →₀ ℕ) (x c : ℝ) (y : μ → ℝ) :
    mono s x (fun F => y F / c) = mono s x y / c ^ mdeg s := by
  rw [mono_eq, mono_eq, prod_div_distrib, prod_const, card_sig, mul_div_assoc]

lemma mono_lip (s : Option μ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : ℝ) (y y' : μ → ℝ),
    0 ≤ x → x ≤ 1 → (∀ F, |y F| ≤ B) → (∀ F, |y' F| ≤ B) →
      |mono s x y - mono s x y'| ≤ K * ∑ F, |y F - y' F| := by
  obtain ⟨K, hK0, hK⟩ := prod_sub_le (univ : Finset (Σ F : μ, Fin (s (some F)))) hB
  refine ⟨K, hK0, fun x y y' hx hx1 hy hy' => ?_⟩
  have h := hK (fun p => y p.1) (fun p => y' p.1) (∑ F, |y F - y' F|) (sum_nonneg fun _ _ => abs_nonneg _)
    (fun p => hy _) (fun p => hy' _)
    (fun p => single_le_sum (f := fun F => |y F - y' F|) (fun _ _ => abs_nonneg _) (mem_univ p.1))
  rw [mono_eq, mono_eq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hx1)).trans h

lemma abs_pow_sub_le {x x' : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hx' : 0 ≤ x') (hx'1 : x' ≤ 1) (k : ℕ) :
    |x ^ k - x' ^ k| ≤ k * |x - x'| := by
  obtain ⟨K, -⟩ : ∃ K : ℕ, K = k := ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - x' ^ (k + 1) = x ^ k * (x - x') + (x ^ k - x' ^ k) * x' := by ring
    rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((k : ℝ) * _)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hx1)
    · rw [abs_mul, abs_of_nonneg hx']
      exact (mul_le_of_le_one_right (abs_nonneg _) hx'1).trans ih

/-- The variation between two points of the difference of a monomial evaluated on two nearby families. -/
lemma mono_sub2 (s : Option μ →₀ ℕ) {B Λ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x x' : ℝ) (u u' w w' : μ → ℝ) (η : ℝ), 0 ≤ η → 0 ≤ x → x ≤ 1 → 0 ≤ x' → x' ≤ 1 → (∀ i, |u i| ≤ B) →
      (∀ i, |u' i| ≤ B) → (∀ i, |w i| ≤ B) → (∀ i, |w' i| ≤ B) → (∀ i, |u i - w i| ≤ η) →
      (∀ i, |u' i - w' i| ≤ η) → (∀ i, |u i - u' i| ≤ Λ * |x - x'|) → (∀ i, |w i - w' i| ≤ Λ * |x - x'|) →
      (∀ i, |(u i - w i) - (u' i - w' i)| ≤ η * |x - x'|) →
      |(mono s x u - mono s x w) - (mono s x' u' - mono s x' w')| ≤ K * η * |x - x'| := by
  obtain ⟨K1, hK10, hK1⟩ := prod_sub_le (univ : Finset (Σ F : μ, Fin (s (some F)))) hB
  obtain ⟨K2, hK20, hK2⟩ := prod_sub2_le (univ : Finset (Σ F : μ, Fin (s (some F)))) hB hΛ
  refine ⟨K2 + s none * K1, by positivity,
    fun x x' u u' w w' η hη hx hx1 hx' hx'1 hu hu' hw hw' h1 h2 h3 h4 h5 => ?_⟩
  have p2 := hK2 (fun p => u p.1) (fun p => u' p.1) (fun p => w p.1) (fun p => w' p.1) η |x - x'| hη
    (abs_nonneg _) (fun p => hu _) (fun p => hu' _) (fun p => hw _) (fun p => hw' _) (fun p => h1 _)
    (fun p => h2 _) (fun p => h3 _) (fun p => h4 _) (fun p => h5 _)
  have p1 := hK1 (fun p => u' p.1) (fun p => w' p.1) η hη (fun p => hu' _) (fun p => hw' _) (fun p => h2 _)
  simp only [mono_eq]
  set U := ∏ p : Σ F : μ, Fin (s (some F)), u p.1
  set U' := ∏ p : Σ F : μ, Fin (s (some F)), u' p.1
  set W := ∏ p : Σ F : μ, Fin (s (some F)), w p.1
  set W' := ∏ p : Σ F : μ, Fin (s (some F)), w' p.1
  have e : (x ^ s none * U - x ^ s none * W) - (x' ^ s none * U' - x' ^ s none * W') =
      x ^ s none * ((U - W) - (U' - W')) + (x ^ s none - x' ^ s none) * (U' - W') := by ring
  rw [e, add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hx1)).trans p2
  · rw [abs_mul]
    refine (mul_le_mul (abs_pow_sub_le hx hx1 hx' hx'1 (s none)) p1 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

/-! ### Sizes -/

variable {N : ℕ}

/-- `tref` is bounded in a host, and `tref` differs little between two nearby arguments. -/
lemma embs_div_le {v g : ℕ} {F : SimpleGraph (Fin v)} (hF : F.Connected) (hve : v ≤ F.edgeFinset.card)
    (G : SimpleGraph (Fin N)) (hG : IsRegular G g) {c1 : ℝ} (hc1 : 0 < c1) (hN : 0 < N) (hg : c1 * N ≤ g) :
    inj F G / (g : ℝ) ^ F.edgeFinset.card ≤ c1⁻¹ := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.edgeFinset.card = e := ⟨_, rfl⟩
  rw [he] at hve ⊢
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hgr : (0 : ℝ) < g := lt_of_lt_of_le (mul_pos hc1 hNr) hg
  have hg0 : 0 < g := by exact_mod_cast hgr
  have hv0 : 0 < v := Fin.pos_iff_nonempty.2 hF.nonempty
  have h1 : (Motifs.embs F G).card ≤ N * g ^ (v - 1) :=
    card_embs_le hF G hg0 fun u => le_of_eq (by convert hG u)
  have h2 : (Motifs.embs F G).card * g ≤ N * g ^ e := by
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg0 (by omega))
  have h3 : ((Motifs.embs F G).card : ℝ) * g ≤ N * (g : ℝ) ^ e := by exact_mod_cast h2
  rw [Motifs.inj_eq, div_le_iff₀ (pow_pos hgr _), inv_mul_eq_div, le_div_iff₀ hc1]
  refine le_of_mul_le_mul_right ?_ hNr
  calc ((Motifs.embs F G).card : ℝ) * c1 * N = (Motifs.embs F G).card * (c1 * N) := by ring
    _ ≤ (Motifs.embs F G).card * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
    _ ≤ N * (g : ℝ) ^ e := h3
    _ = (g : ℝ) ^ e * N := mul_comm _ _

lemma inj_top (v : ℕ) (F : SimpleGraph (Fin v)) : inj F (⊤ : SimpleGraph (Fin N)) = (N.descFactorial v : ℝ) := by
  have h : Motifs.embs F (⊤ : SimpleGraph (Fin N)) = univ := by
    refine eq_univ_of_forall fun φ => Motifs.mem_embs.2 fun a b h => ?_
    exact fun e => h.ne (φ.injective e)
  rw [Motifs.inj_eq, h, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

lemma Tm_div_mem {v j : ℕ} {F : SimpleGraph (Fin v)} (hF : F.Connected) (hve : v ≤ F.edgeFinset.card)
    (H : SimpleGraph (Fin N)) (hH : IsRegular H j) (hj : 0 < j) (hN : 0 < N) : |Tm F j H / N| ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hv0 : 0 < v := Fin.pos_iff_nonempty.2 hF.nonempty
  have h1 : (Motifs.embs F H).card ≤ N * j ^ F.edgeFinset.card :=
    (card_embs_le hF H hj fun u => le_of_eq (by convert hH u)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj (by omega)))
  have h0 : 0 ≤ Tm F j H / N := by
    unfold Tm; rw [Motifs.inj_eq]; positivity
  rw [abs_of_nonneg h0, div_le_one hNr]
  unfold Tm
  rw [Motifs.inj_eq, div_le_iff₀ (pow_pos hjr _)]
  exact_mod_cast h1

lemma tail_bound (f : ℕ → ℝ) (hf : Summable f) (h0 : ∀ k, 0 ≤ f k) (b g : ℕ) :
    ∑ j ∈ Icc b g, f j ≤ ∑' k, f (k + b) := by
  have h : ∑ j ∈ Icc b g, f j = ∑ k ∈ range (g + 1 - b), f (k + b) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun k _ => by rw [add_comm]
  rw [h]
  exact ((summable_nat_add_iff b).2 hf).sum_le_tsum _ fun k _ => h0 _

/-! ### Lemma 9.5 -/

set_option maxHeartbeats 2000000 in
/-- **`Step9`**, from Proposition 9.3 (ii). -/
theorem step9'_of_prop93 (h93 : Prop93) (h4a : Section4a) (h4b : Section4b) : Section9' := by
  intro c₀ hc δ hδ hδ' ρ0 hρ0' l0
  obtain ⟨l, hl0, hnorm⟩ := norm_small c₀ hc δ hδ hδ'
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / (4 * l)) ρ0 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact lt_min (by positivity) hρ0'
  have hρl : ρ ≤ δ / (4 * l) := hρdef ▸ min_le_left _ _
  have hρρ : ρ ≤ ρ0 := hρdef ▸ min_le_right _ _
  have hρδ : ρ ≤ δ := by
    refine hρl.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hρ3 : ρ ≤ 1 / 3 := by linarith
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hκ3 : kap δ ≤ 1 / 3 := by
    unfold kap; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  obtain ⟨La, hLa⟩ := h4a (kap δ) ρ hκ hκ3 hρ0 hρ3
  obtain ⟨Lc, hLc⟩ := h93 (kap δ) hκ hκ3
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = max (max (2 * l) l0) (max La Lc) := ⟨_, rfl⟩
  obtain ⟨C4, hC4⟩ := hLa L (by omega)
  obtain ⟨ω', hω', C9, hC9⟩ := hLc L (by omega)
  obtain ⟨S, Ca, a, ha, h4bev⟩ := h4b L
  obtain ⟨ω, hω, h8⟩ := section8 L (1 / 2) (by norm_num) δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  -- constants
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = min c₀ (1 / 2) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1def]; exact lt_min hc (by norm_num)
  have hc11 : c1 ≤ 1 := by rw [hc1def]; exact (min_le_right _ _).trans (by norm_num)
  have hF : ∀ F : Motif L, F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := fun F =>
    ⟨F.2.1, Motifs.v_le_edges F.2.1 F.2.2.1⟩
  have hio : ∀ F : Motif L, 0 ≤ iota F.1.2 := fun F => sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ F : Motif L, iota F.1.2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hIdef]; exact sum_nonneg fun F _ => hio F
  have hIF : ∀ F : Motif L, iota F.1.2 ≤ I := fun F => by
    rw [hIdef]; exact single_le_sum (f := fun F : Motif L => iota F.1.2) (fun F _ => hio F) (mem_univ F)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (1 + I) * c1⁻¹ := ⟨_, rfl⟩
  have hc1i : 1 ≤ c1⁻¹ := (one_le_inv₀ hc10).2 hc11
  have hB1 : 1 ≤ B := by rw [hBdef]; exact one_le_mul_of_one_le_of_one_le (by linarith) hc1i
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hΛ0 : 0 ≤ I * c1⁻¹ := mul_nonneg hI0 (zero_le_one.trans hc1i)
  choose K3 hK30 hK3 using fun s : Option (Motif L) →₀ ℕ => mono_lip s hB0
  choose K5 hK50 hK5 using fun s : Option (Motif L) →₀ ℕ => mono_sub2 s hB0 hΛ0
  obtain ⟨Ca', hCa'⟩ : ∃ Ca' : ℝ, Ca' = |Ca| := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca' := by rw [hCa']; exact abs_nonneg _
  have haa : ∀ n s, |a n s| ≤ Ca' := fun n s => (ha n s).trans (hCa' ▸ le_abs_self _)
  obtain ⟨C3, hC3def⟩ : ∃ C3 : ℝ, C3 = ∑ s ∈ S, Ca' * K3 s := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3def]; exact sum_nonneg fun s _ => mul_nonneg hCa0 (hK30 s)
  obtain ⟨C5, hC5def⟩ : ∃ C5 : ℝ, C5 = ∑ s ∈ S, Ca' * K5 s := ⟨_, rfl⟩
  have hC50 : 0 ≤ C5 := by rw [hC5def]; exact sum_nonneg fun s _ => mul_nonneg hCa0 (hK50 s)
  choose Cm hCm using fun F : Motif L =>
    (⟨(F.1.2.edgeFinset.card * c1⁻¹ ^ F.1.2.edgeFinset.card) +
      ((F.1.1.val : ℝ) ^ 2 * c1⁻¹ ^ 2 + (2 ^ F.1.2.edgeFinset.card * ((F.1.1.val : ℝ) ^ 2 + F.1.1.val + 1) + 1)),
      rfl⟩ : ∃ C : ℝ, C = (F.1.2.edgeFinset.card * c1⁻¹ ^ F.1.2.edgeFinset.card) +
      ((F.1.1.val : ℝ) ^ 2 * c1⁻¹ ^ 2 + (2 ^ F.1.2.edgeFinset.card * ((F.1.1.val : ℝ) ^ 2 + F.1.1.val + 1) + 1)))
  have hCm0 : ∀ F, 0 ≤ Cm F := fun F => by
    have : 0 ≤ c1⁻¹ := zero_le_one.trans hc1i
    rw [hCm]; positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ F : Motif L, Cm F := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; exact sum_nonneg fun F _ => hCm0 F
  have hMF : ∀ F : Motif L, Cm F ≤ M := fun F => by
    rw [hMdef]; exact single_le_sum (f := Cm) (fun F _ => hCm0 F) (mem_univ F)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = M * (1 + I) + 2 * I * c1⁻¹ ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hIM : I * M ≤ E := by
    rw [hEdef]
    have : 0 ≤ 2 * I * c1⁻¹ ^ 2 := by positivity
    nlinarith
  obtain ⟨CT, hCTdef⟩ : ∃ CT : ℝ, CT = C5 * E := ⟨_, rfl⟩
  have hCT0 : 0 ≤ CT := by rw [hCTdef]; exact mul_nonneg hC50 hE0
  obtain ⟨A4, hA4⟩ : ∃ A : ℝ, A = |C4| := ⟨_, rfl⟩
  obtain ⟨A9, hA9⟩ : ∃ A : ℝ, A = |C9| := ⟨_, rfl⟩
  obtain ⟨A8, hA8⟩ : ∃ A : ℝ, A = C3 * |C8| := ⟨_, rfl⟩
  have hA40 : 0 ≤ A4 := hA4 ▸ abs_nonneg _
  have hA90 : 0 ≤ A9 := hA9 ▸ abs_nonneg _
  have hA80 : 0 ≤ A8 := hA8 ▸ mul_nonneg hC30 (abs_nonneg _)
  refine ⟨ρ, hρ0, hρρ, L, by omega, C3, hC30, hnorm ρ hρ0 hρl L (by omega), fun K =>
    Reference.colours_norm c₀ hc δ hδ ρ hρ0 hρδ hρ3 K, fun ε hε => ?_⟩
  -- the error terms
  obtain ⟨f32, hf32⟩ : ∃ f : ℕ → ℝ, f = fun j : ℕ => ((j : ℝ)) ^ (-(1 + ω')) := ⟨_, rfl⟩
  obtain ⟨fω, hfω⟩ : ∃ f : ℕ → ℝ, f = fun j : ℕ => ((j : ℝ)) ^ (-(1 + ω)) := ⟨_, rfl⟩
  have s32 : Summable f32 := hf32 ▸ Real.summable_nat_rpow.2 (by linarith)
  have sω : Summable fω := hfω ▸ Real.summable_nat_rpow.2 (by linarith)
  have p32 : ∀ k, 0 ≤ f32 k := fun k => by rw [hf32]; positivity
  have pω : ∀ k, 0 ≤ fω k := fun k => by rw [hfω]; positivity
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hbt : Tendsto (fun n : ℕ => blk δ n) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hκ).comp hNt)
  have hpow : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-t)) atTop (𝓝 0) :=
    fun t ht => (tendsto_rpow_neg_atTop ht).comp hNt
  have hlog : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-δ) * (1 + Real.log (2 * n : ℕ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
    have h2 := (hpow δ hδ).add (h1.comp hNt)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    ring
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun n : ℕ =>
      2 * A4 * ((2 * n : ℕ) : ℝ) ^ (-(3 : ℝ)) + CT * (((2 * n : ℕ) : ℝ) ^ (-δ) * (1 + Real.log (2 * n : ℕ))) +
        A9 * (∑' k, f32 (k + blk δ n)) + A9 * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ)) + A8 * (∑' k, fω (k + blk δ n)) +
        (A9 * c1 ^ (-(1 + ω')) * ((2 * n : ℕ) : ℝ) ^ (-ω') + A9 * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ)) +
          A8 * c1 ^ (-(1 + ω)) * ((2 * n : ℕ) : ℝ) ^ (-ω)) := ⟨_, rfl⟩
  have hTt : Tendsto T atTop (𝓝 0) := by
    have t1 := (hpow 3 (by norm_num)).const_mul (2 * A4)
    have t2 := hlog.const_mul CT
    have t3 := ((tendsto_sum_nat_add f32).comp hbt).const_mul A9
    have t4 := (hpow 1 one_pos).const_mul A9
    have t5 := ((tendsto_sum_nat_add fω).comp hbt).const_mul A8
    have t6 := (hpow ω' hω').const_mul (A9 * c1 ^ (-(1 + ω')))
    have t7 := (hpow ω hω).const_mul (A8 * c1 ^ (-(1 + ω)))
    have := ((((t1.add t2).add t3).add t4).add t5).add ((t6.add t4).add t7)
    simp only [mul_zero, add_zero, Function.comp] at this
    rw [hT]
    exact this
  have hev : ∀ᶠ n : ℕ in atTop, T n ≤ ε ∧ (0 < n ∧ n8 ≤ n) ∧ (j8 ≤ blk δ n ∧ 2 ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ)) ∧
      (∀ j : ℕ, ((2 * n : ℕ) : ℝ) ^ (kap δ) / 2 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j,
        opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) → 0 < Z H ∧
          |Real.log (Z H) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) + Ptaylor L n j H)| ≤
            C4 * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) ∧
      (∀ j : ℕ, ((2 * n : ℕ) : ℝ) ^ (kap δ) ≤ j → j ≤ dg n →
        |Real.log (zbar (2 * n) j) - Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) -
            Emu (2 * n) j (Ptaylor L n j)| ≤
          C9 * ((j : ℝ) ^ (-(1 + ω')) + (((2 * n : ℕ) : ℝ) ^ 2)⁻¹)) ∧
      (∀ j, 1 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j, Ptaylor L n j H = (2 * n : ℕ) * ∑ s ∈ S, a n s *
        ((1 / (j : ℝ)) ^ s none * ∏ F : Motif L, (Tm F.1.2 j H / (2 * n : ℕ)) ^ s (some F))) := by
    refine (hTt.eventually_le_const hε).and (((eventually_gt_atTop 0).and (eventually_ge_atTop n8)).and
      (((hbt.eventually_ge_atTop j8).and
        (((tendsto_rpow_atTop (show 0 < 1 - δ by linarith)).comp hNt).eventually_ge_atTop 2)).and
          (hC4.and (hC9.and h4bev))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨hTn, ⟨hnpos, hn8⟩, ⟨hj8, h2N⟩, h4n, h9n, hbn⟩ := hn₀ n hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hdg : dg n = N - 1 := by unfold dg; omega
  have hGr : IsRegular G g := hNdef ▸ hG.regular
  have hgN : g ≤ N - 1 := by
    have := (host_degree hc hnpos hG).2
    omega
  have hg1 : 1 ≤ g := (host_degree hc hnpos hG).1
  have hgc : c1 * N ≤ g := by
    refine le_trans (mul_le_mul_of_nonneg_right (hc1def ▸ min_le_left _ _) hNr.le) ?_
    rw [hNdef]; exact hG.dense
  have hdc : c1 * N ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : c1 * (N : ℝ) ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right (hc1def ▸ min_le_right _ _) hNr.le
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have htophost : IsHost (1 / 2) δ (⊤ : SimpleGraph (Fin (2 * n))) (dg n) :=
    host_complete (N := 2 * n) (δ := δ) (by omega) h2N
  have hb1 : 1 ≤ blk δ n := by
    unfold blk
    exact Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (by rw [← hNdef]; exact hNr) _)
  -- `Y j` bounds `|log y_j|`
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, Y = fun j : ℕ => A9 * (f32 j + ((N : ℝ) ^ 2)⁻¹) + A8 * fω j := ⟨_, rfl⟩
  have hY0 : ∀ j, 0 ≤ Y j := fun j => by
    rw [hY]
    exact add_nonneg (mul_nonneg hA90 (add_nonneg (p32 _) (by positivity))) (mul_nonneg hA80 (pω _))
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun j : ℕ => 2 * A4 * ((N : ℝ) ^ 4)⁻¹ + CT * (N : ℝ) ^ (-δ) * (j : ℝ)⁻¹ +
      (Y j + Y g) := ⟨_, rfl⟩
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    rw [he]
    have := hY0 j
    have := hY0 g
    positivity
  refine ⟨e, he0, ?_, fun j hj hjg H hH hHn => ?_⟩
  · -- the sum of the errors
    refine le_trans ?_ hTn
    have hcard : ((Icc (blk δ n) g).card : ℝ) ≤ N := by
      rw [Nat.card_Icc]; exact_mod_cast (show g + 1 - blk δ n ≤ N by omega)
    have S1 : ∑ j ∈ Icc (blk δ n) g, 2 * A4 * ((N : ℝ) ^ 4)⁻¹ ≤ 2 * A4 * (N : ℝ) ^ (-(3 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [Real.rpow_neg hNr.le, show (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (N : ℝ) 3]
      field_simp
    have S2 : ∑ j ∈ Icc (blk δ n) g, CT * (N : ℝ) ^ (-δ) * (j : ℝ)⁻¹ ≤
        CT * ((N : ℝ) ^ (-δ) * (1 + Real.log N)) := by
      rw [← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNr.le _)) hCT0
      have h1 : ∑ j ∈ Icc (blk δ n) g, (j : ℝ)⁻¹ ≤ ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hb1 (by omega)) fun _ _ _ =>
          inv_nonneg.2 (Nat.cast_nonneg _)
      have h2 : (harmonic N : ℝ) = ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      exact h1.trans (h2 ▸ harmonic_le_one_add_log N)
    have S3 : ∑ j ∈ Icc (blk δ n) g, Y j ≤ A9 * (∑' k, f32 (k + blk δ n)) + A9 * (N : ℝ) ^ (-(1 : ℝ)) +
        A8 * (∑' k, fω (k + blk δ n)) := by
      rw [hY]
      simp only [mul_add, sum_add_distrib, ← mul_sum]
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tail_bound f32 s32 p32 _ _) hA90)
        (mul_le_mul_of_nonneg_left ?_ hA90)) (mul_le_mul_of_nonneg_left (tail_bound fω sω pω _ _) hA80)
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [Real.rpow_neg_one]
      field_simp
    have S4 : ∑ j ∈ Icc (blk δ n) g, Y g ≤ A9 * c1 ^ (-(1 + ω')) * (N : ℝ) ^ (-ω') +
        A9 * (N : ℝ) ^ (-(1 : ℝ)) + A8 * c1 ^ (-(1 + ω)) * (N : ℝ) ^ (-ω) := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (hY0 _)).trans ?_
      have hpw : ∀ t : ℝ, 0 ≤ t → (g : ℝ) ^ (-t) ≤ c1 ^ (-t) * (N : ℝ) ^ (-t) := by
        intro t ht
        rw [← Real.mul_rpow hc10.le hNr.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc10 hNr) hgc (by linarith)
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(1 + ω')) = (N : ℝ) ^ (-ω') := by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNr]; congr 1; ring
      have h2 : (N : ℝ) * (N : ℝ) ^ (-(1 + ω)) = (N : ℝ) ^ (-ω) := by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNr]; congr 1; ring
      have h3 : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp
      rw [hY, hf32, hfω]
      dsimp only
      have q1 := mul_le_mul_of_nonneg_left (hpw (1 + ω') (by linarith)) (mul_nonneg hA90 hNr.le)
      have q2 := mul_le_mul_of_nonneg_left (hpw (1 + ω) (by linarith)) (mul_nonneg hA80 hNr.le)
      rw [← h1, ← h2, ← h3]
      linear_combination q1 + q2
    have hsum : ∑ j ∈ Icc (blk δ n) g, e j = ∑ j ∈ Icc (blk δ n) g, 2 * A4 * ((N : ℝ) ^ 4)⁻¹ +
        ∑ j ∈ Icc (blk δ n) g, CT * (N : ℝ) ^ (-δ) * (j : ℝ)⁻¹ +
        (∑ j ∈ Icc (blk δ n) g, Y j + ∑ j ∈ Icc (blk δ n) g, Y g) := by
      rw [he]
      simp only [sum_add_distrib]
    rw [hsum, hT]
    dsimp only
    rw [← hNdef]
    linarith only [S1, S2, S3, S4]
  · -- the ratio
    have hHm := mem_factors.1 hH
    have hHr : IsRegular H j := isRegular_iff.2 hHm.1
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = dg n := ⟨_, rfl⟩
    have hdN : d = N - 1 := hd.trans hdg
    have htop : IsRegular (⊤ : SimpleGraph (Fin (2 * n))) d := hd ▸ htophost.regular
    have hdc' : c1 * N ≤ (d : ℝ) := hdN ▸ hdc
    have hgd : g ≤ d := by omega
    have hcast : ((2 * n : ℕ) : ℝ) = (N : ℝ) := by rw [hNdef]
    obtain ⟨u, hu⟩ : ∃ u : ℕ → Motif L → ℝ, u = fun i F => tref F.1.2 G g i := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ → Motif L → ℝ, w = fun i F => tref F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) d i :=
      ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ → (Motif L → ℝ) → ℝ,
        P = fun x t => (N : ℝ) * ∑ s ∈ S, a n s * mono s x (fun F => t F / N) := ⟨_, rfl⟩
    have hPt : ∀ i, 1 ≤ i → i ≤ dg n → ∀ K ∈ regs (2 * n) i,
        Ptaylor L n i K = P (1 / (i : ℝ)) (fun F => Tm F.1.2 i K) := by
      intro i h1 h2 K hK
      rw [hbn i h1 h2 K hK, hP]
      simp only [mono, hcast]
    -- sizes
    have hN1' : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have hdiv : ∀ t : ℝ, |t| ≤ B → |t / N| ≤ B := by
      intro t ht
      rw [abs_div, abs_of_pos hNr]
      exact (div_le_self (abs_nonneg _) hN1).trans ht
    have halpha : ∀ (F : Motif L) (K : SimpleGraph (Fin (2 * n))) (k : ℕ), IsRegular K k → c1 * N ≤ (k : ℝ) →
        0 ≤ inj F.1.2 K / (k : ℝ) ^ F.1.2.edgeFinset.card ∧
          inj F.1.2 K / (k : ℝ) ^ F.1.2.edgeFinset.card ≤ c1⁻¹ := by
      intro F K k hK hk
      refine ⟨by rw [Motifs.inj_eq]; positivity, ?_⟩
      exact embs_div_le (hF F).1 (hF F).2 K hK hc10 (by omega) (by rw [hcast]; exact hk)
    have hinv : ∀ i k : ℕ, 1 ≤ i → i ≤ k → (0 : ℝ) ≤ 1 / i - 1 / k ∧ (1 : ℝ) / i - 1 / k ≤ 1 := by
      intro i k h1 h2
      have hi : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have hik : (i : ℝ) ≤ k := by exact_mod_cast h2
      refine ⟨sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hik), ?_⟩
      have h3 : (1 : ℝ) / i ≤ 1 := (div_le_one (by linarith)).2 hi
      have h4 : (0 : ℝ) ≤ 1 / k := by positivity
      linarith
    have htref : ∀ (F : Motif L) (K : SimpleGraph (Fin (2 * n))) (k i : ℕ), IsRegular K k → c1 * N ≤ (k : ℝ) →
        1 ≤ i → i ≤ k → |tref F.1.2 K k i| ≤ B := by
      intro F K k i hK hk h1 h2
      obtain ⟨a0, a1⟩ := halpha F K k hK hk
      obtain ⟨b0, b1⟩ := hinv i k h1 h2
      have h3 : |1 - iota F.1.2 * (1 / (i : ℝ) - 1 / k)| ≤ 1 + I := by
        have h4 : iota F.1.2 * (1 / (i : ℝ) - 1 / k) ≤ I :=
          (mul_le_of_le_one_right (hio F) b1).trans (hIF F)
        have h5 : 0 ≤ iota F.1.2 * (1 / (i : ℝ) - 1 / k) := mul_nonneg (hio F) b0
        rw [abs_le]; constructor <;> linarith
      unfold tref
      rw [abs_mul, abs_of_nonneg a0, hBdef, mul_comm (1 + I)]
      exact mul_le_mul a1 h3 (abs_nonneg _) (zero_le_one.trans hc1i)
    have hTmB : ∀ (F : Motif L) (K : SimpleGraph (Fin (2 * n))) (i : ℕ), IsRegular K i → 0 < i →
        |Tm F.1.2 i K / N| ≤ B := by
      intro F K i hK hi
      have h := Tm_div_mem (N := 2 * n) (hF F).1 (hF F).2 K hK hi (by omega)
      rw [hcast] at h
      exact h.trans hB1
    -- Lipschitz dependence on the counts
    have hLip : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ T T' : Motif L → ℝ, (∀ F, |T F / N| ≤ B) → (∀ F, |T' F / N| ≤ B) →
        |P x T - P x T'| ≤ C3 * ∑ F, |T F - T' F| := by
      intro x hx hx1 T T' h1 h2
      have hsum : (N : ℝ) * ∑ F, |T F / N - T' F / N| = ∑ F, |T F - T' F| := by
        rw [mul_sum]
        refine sum_congr rfl fun F _ => ?_
        rw [← sub_div, abs_div, abs_of_pos hNr, mul_div_cancel₀ _ hNr.ne']
      rw [hP]
      dsimp only
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hNr, ← hsum]
      have h3 : |∑ s ∈ S, (a n s * mono s x (fun F => T F / N) - a n s * mono s x (fun F => T' F / N))| ≤
          C3 * ∑ F, |T F / N - T' F / N| := by
        rw [hC3def, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        rw [← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul (haa n s) (hK3 s x _ _ hx hx1 h1 h2) (abs_nonneg _) hCa0
      refine (mul_le_mul_of_nonneg_left h3 hNr.le).trans_eq ?_
      ring
    have hx01 : ∀ i : ℕ, 1 ≤ i → (0 : ℝ) ≤ 1 / i ∧ (1 : ℝ) / i ≤ 1 := by
      intro i hi
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩
    -- degrees
    have hbj : ∀ i : ℕ, blk δ n ≤ i → ((2 * n : ℕ) : ℝ) ^ (kap δ) ≤ i := by
      intro i hi
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast (show blk δ n ≤ i from hi)
    have hj1 : 1 ≤ j := hb1.trans hj
    have hjd : j ≤ d := hjg.trans hgd
    -- `|log y_i| ≤ Y i`
    have hy : ∀ i : ℕ, blk δ n ≤ i → i ≤ d →
        |Real.log (((matchings (2 * n)).card : ℝ) * pdens n i ^ n) + P (1 / (i : ℝ)) (w i) -
          Real.log (zbar (2 * n) i)| ≤ Y i := by
      intro i hbi hid
      have hi1 : 1 ≤ i := hb1.trans hbi
      have hir : (0 : ℝ) < i := by exact_mod_cast hi1
      have h9 := h9n i (hbj i hbi) (hd ▸ hid)
      have hne : (regs (2 * n) i).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h0
        have := zbar_pos hnpos hi1 (show i ≤ 2 * n - 1 by omega)
        unfold zbar Emu at this
        rw [h0] at this
        simp at this
      have hcpos : (0 : ℝ) < (regs (2 * n) i).card := by exact_mod_cast card_pos.2 hne
      have hDevE : Enu (⊤ : SimpleGraph (Fin (2 * n))) i (fun K => Dev L ⊤ d i K) ≤ |C8| * fω i := by
        have h := h8 n hn8 d ⊤ (hd ▸ htophost) i (hj8.trans hbi) hid
        have hX : (0 : ℝ) < (i : ℝ) ^ (1 + ω) := Real.rpow_pos_of_pos hir _
        have hf : fω i = ((i : ℝ) ^ (1 + ω))⁻¹ := by rw [hfω]; exact Real.rpow_neg hir.le _
        have h2 : Enu (⊤ : SimpleGraph (Fin (2 * n))) i (fun K => Dev L ⊤ d i K) ≤
            Enu (⊤ : SimpleGraph (Fin (2 * n))) i (fun K => Real.exp (1 * (i : ℝ) ^ (1 + ω) * Dev L ⊤ d i K)) *
              fω i := by
          unfold Enu
          rw [div_mul_eq_mul_div, sum_mul]
          refine div_le_div_of_nonneg_right (sum_le_sum fun K _ => ?_) (Nat.cast_nonneg _)
          rw [hf, ← div_eq_mul_inv, le_div_iff₀ hX, one_mul, mul_comm]
          linarith [Real.add_one_le_exp ((i : ℝ) ^ (1 + ω) * Dev L ⊤ d i K)]
        exact h2.trans (mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (pω _))
      rw [Enu_complete] at hDevE
      have hE1 : |Emu (2 * n) i (Ptaylor L n i) - P (1 / (i : ℝ)) (w i)| ≤ A8 * fω i := by
        have h1 : ∀ K ∈ regs (2 * n) i, |Ptaylor L n i K - P (1 / (i : ℝ)) (w i)| ≤ C3 * Dev L ⊤ d i K := by
          intro K hK
          rw [hPt i hi1 (hd ▸ hid) K hK]
          have hKr : IsRegular K i := isRegular_iff.2 hK
          have h := hLip _ (hx01 i hi1).1 (hx01 i hi1).2 (fun F => Tm F.1.2 i K) (w i)
            (fun F => hTmB F K i hKr hi1) (fun F => by
              rw [hw]; exact hdiv _ (htref F ⊤ d i htop hdc' hi1 hid))
          refine h.trans_eq ?_
          rw [hw]
          rfl
        have h2 : Emu (2 * n) i (Ptaylor L n i) - P (1 / (i : ℝ)) (w i) =
            (∑ K ∈ regs (2 * n) i, (Ptaylor L n i K - P (1 / (i : ℝ)) (w i))) / (regs (2 * n) i).card := by
          unfold Emu
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hcpos.ne']
        rw [h2, abs_div, abs_of_pos hcpos, hA8, mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hDevE hC30)
        unfold Emu
        rw [← mul_div_assoc, mul_sum]
        exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)) hcpos.le
      have h93' : |Real.log (zbar (2 * n) i) - Real.log (((matchings (2 * n)).card : ℝ) * pdens n i ^ n) -
          Emu (2 * n) i (Ptaylor L n i)| ≤ A9 * (f32 i + ((N : ℝ) ^ 2)⁻¹) := by
        refine h9.trans ?_
        rw [hcast, hf32, hA9]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      rw [hY]
      dsimp only
      rw [abs_le] at h93' hE1 ⊢
      constructor <;> linarith only [h93'.1, h93'.2, hE1.1, hE1.2]
    have hyj := hy j hj hjd
    have hyg := hy g (hj.trans hjg) hgd
    -- the variation of `Θ`
    have hΘ : |(P (1 / (j : ℝ)) (u j) - P (1 / (j : ℝ)) (w j)) - (P (1 / (g : ℝ)) (u g) - P (1 / (g : ℝ)) (w g))| ≤
        CT * (N : ℝ) ^ (-δ) * (j : ℝ)⁻¹ := by
      have hNδ : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δ) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hτ : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ) := hcast ▸ hG.norm_le
      have hcnt : ∀ F : Motif L, |inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card -
          inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (d : ℝ) ^ F.1.2.edgeFinset.card| ≤ M * (N : ℝ) ^ (-δ) := by
        intro F
        have h := motif_count (N := 2 * n) hc10 hc11 F.1.2 (hF F).1 (hF F).2 G hGr (by omega)
          (by rw [hcast]; exact hgc) (by omega) (τ := (N : ℝ) ^ (-δ)) hτ
        rw [inj_top, show d = 2 * n - 1 by omega]
        refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hMF F) (Real.rpow_nonneg hNr.le _)))
        rw [hCm, add_mul, hcast, div_eq_mul_inv]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hNδ ?_)
        have : 0 ≤ c1⁻¹ := zero_le_one.trans hc1i
        positivity
      have hxy := hinv j g hj1 hjg
      have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hgr1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
      have habs : |1 / (j : ℝ) - 1 / g| ≤ (j : ℝ)⁻¹ := by
        rw [abs_of_nonneg hxy.1, inv_eq_one_div]
        have : (0 : ℝ) ≤ 1 / g := by positivity
        linarith
      have hdiff : ∀ i : ℕ, 1 ≤ i → i ≤ g → ∀ F : Motif L, |u i F - w i F| ≤ E * (N : ℝ) ^ (-δ) := by
        intro i h1 h2 F
        obtain ⟨a0, a1⟩ := halpha F G g hGr hgc
        obtain ⟨b0, b1⟩ := halpha F ⊤ d htop hdc'
        have hc := hcnt F
        obtain ⟨x0, x1⟩ := hx01 i h1
        have hsmall : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → t ≤ c1⁻¹ → c1 * N ≤ (k : ℝ) →
            0 ≤ t / k ∧ t / k ≤ c1⁻¹ ^ 2 * (N : ℝ) ^ (-δ) := by
          intro t k t0 t1 hk
          have hkr : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hc10 hNr) hk
          refine ⟨div_nonneg t0 hkr.le, ?_⟩
          have h3 : (k : ℝ)⁻¹ ≤ c1⁻¹ * (N : ℝ)⁻¹ := by
            rw [← mul_inv]; exact inv_anti₀ (mul_pos hc10 hNr) hk
          rw [div_eq_mul_inv, sq, mul_assoc]
          exact mul_le_mul t1 (h3.trans (mul_le_mul_of_nonneg_left hNδ (zero_le_one.trans hc1i)))
            (inv_nonneg.2 hkr.le) (zero_le_one.trans hc1i)
        obtain ⟨p0, p1⟩ := hsmall _ g a0 a1 hgc
        obtain ⟨q0, q1⟩ := hsmall _ d b0 b1 hdc'
        rw [hu, hw]
        simp only [tref]
        set α := inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card with hα
        set β := inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (d : ℝ) ^ F.1.2.edgeFinset.card with hβ
        have e1 : α * (1 - iota F.1.2 * (1 / (i : ℝ) - 1 / g)) - β * (1 - iota F.1.2 * (1 / (i : ℝ) - 1 / d)) =
            (α - β) * (1 - iota F.1.2 * (1 / (i : ℝ))) + iota F.1.2 * (α / g - β / d) := by ring
        rw [e1]
        have h3 : |1 - iota F.1.2 * (1 / (i : ℝ))| ≤ 1 + I := by
          have h4 : iota F.1.2 * (1 / (i : ℝ)) ≤ I := (mul_le_of_le_one_right (hio F) x1).trans (hIF F)
          have h5 : 0 ≤ iota F.1.2 * (1 / (i : ℝ)) := mul_nonneg (hio F) x0
          rw [abs_le]; constructor <;> linarith
        have h4 : |α / g - β / d| ≤ c1⁻¹ ^ 2 * (N : ℝ) ^ (-δ) := by
          rw [abs_le]; constructor <;> linarith
        have hNd : 0 ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg hNr.le _
        have h5 : |(α - β) * (1 - iota F.1.2 * (1 / (i : ℝ)))| ≤ M * (N : ℝ) ^ (-δ) * (1 + I) := by
          rw [abs_mul]
          exact mul_le_mul hc h3 (abs_nonneg _) (mul_nonneg hM0 hNd)
        have h6 : |iota F.1.2 * (α / g - β / d)| ≤ I * (c1⁻¹ ^ 2 * (N : ℝ) ^ (-δ)) := by
          rw [abs_mul, abs_of_nonneg (hio F)]
          exact mul_le_mul (hIF F) h4 (abs_nonneg _) hI0
        refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
        have h7 : 0 ≤ I * (c1⁻¹ ^ 2 * (N : ℝ) ^ (-δ)) := by positivity
        rw [hEdef]
        linear_combination h7
      have hlipa : ∀ (F : Motif L) (K : SimpleGraph (Fin (2 * n))) (k : ℕ), IsRegular K k → c1 * N ≤ (k : ℝ) →
          |tref F.1.2 K k j - tref F.1.2 K k g| ≤ I * c1⁻¹ * |1 / (j : ℝ) - 1 / g| := by
        intro F K k hK hk
        obtain ⟨a0, a1⟩ := halpha F K k hK hk
        unfold tref
        set α := inj F.1.2 K / (k : ℝ) ^ F.1.2.edgeFinset.card
        have e1 : α * (1 - iota F.1.2 * (1 / (j : ℝ) - 1 / k)) - α * (1 - iota F.1.2 * (1 / (g : ℝ) - 1 / k)) =
            -(iota F.1.2 * α * (1 / (j : ℝ) - 1 / g)) := by ring
        rw [e1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hio F), abs_of_nonneg a0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hIF F) a1 a0 hI0) (abs_nonneg _)
      have hterm : ∀ s : Option (Motif L) →₀ ℕ,
          |(N : ℝ) * ((mono s (1 / (j : ℝ)) (fun F => u j F / N) - mono s (1 / (j : ℝ)) (fun F => w j F / N)) -
            (mono s (1 / (g : ℝ)) (fun F => u g F / N) - mono s (1 / (g : ℝ)) (fun F => w g F / N)))| ≤
          K5 s * (E * (N : ℝ) ^ (-δ)) * (j : ℝ)⁻¹ := by
        intro s
        have hη : 0 ≤ E * (N : ℝ) ^ (-δ) := mul_nonneg hE0 (Real.rpow_nonneg hNr.le _)
        have h := hK5 s (1 / (j : ℝ)) (1 / (g : ℝ)) (u j) (u g) (w j) (w g) (E * (N : ℝ) ^ (-δ)) hη
          (hx01 j hj1).1 (hx01 j hj1).2 (hx01 g hg1).1 (hx01 g hg1).2
          (fun F => by rw [hu]; exact htref F G g j hGr hgc hj1 hjg)
          (fun F => by rw [hu]; exact htref F G g g hGr hgc hg1 le_rfl)
          (fun F => by rw [hw]; exact htref F ⊤ d j htop hdc' hj1 hjd)
          (fun F => by rw [hw]; exact htref F ⊤ d g htop hdc' hg1 hgd)
          (hdiff j hj1 hjg) (hdiff g hg1 le_rfl)
          (fun F => by rw [hu]; exact hlipa F G g hGr hgc) (fun F => by rw [hw]; exact hlipa F ⊤ d htop hdc')
          (fun F => by
            have e1 : (u j F - w j F) - (u g F - w g F) =
                -(iota F.1.2 * (inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card -
                  inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (d : ℝ) ^ F.1.2.edgeFinset.card) *
                  (1 / (j : ℝ) - 1 / g)) := by
              rw [hu, hw]; simp only [tref]; ring
            rw [e1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hio F)]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine (mul_le_mul (hIF F) (hcnt F) (abs_nonneg _) hI0).trans ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hIM (Real.rpow_nonneg hNr.le _))
        have h' := h.trans (mul_le_mul_of_nonneg_left habs (mul_nonneg (hK50 s) hη))
        rcases Nat.eq_zero_or_pos (mdeg s) with hm | hm
        · have h0 : ∀ (x : ℝ) (t t' : Motif L → ℝ), mono s x t = mono s x t' := by
            intro x t t'
            have : ∀ F, s (some F) = 0 := fun F => by
              exact (sum_eq_zero_iff.1 hm) F (mem_univ _)
            simp [mono, this]
          rw [h0 _ (fun F => u j F / N) (fun F => w j F / N), h0 _ (fun F => u g F / N) (fun F => w g F / N)]
          simp only [sub_self, mul_zero, abs_zero]
          exact mul_nonneg (mul_nonneg (hK50 s) hη) (inv_nonneg.2 (Nat.cast_nonneg _))
        · simp only [mono_div]
          set X := (mono s (1 / (j : ℝ)) (u j) - mono s (1 / (j : ℝ)) (w j)) -
            (mono s (1 / (g : ℝ)) (u g) - mono s (1 / (g : ℝ)) (w g)) with hX
          have e1 : (N : ℝ) * ((mono s (1 / (j : ℝ)) (u j) / (N : ℝ) ^ mdeg s -
              mono s (1 / (j : ℝ)) (w j) / (N : ℝ) ^ mdeg s) - (mono s (1 / (g : ℝ)) (u g) / (N : ℝ) ^ mdeg s -
              mono s (1 / (g : ℝ)) (w g) / (N : ℝ) ^ mdeg s)) = (N : ℝ) / (N : ℝ) ^ mdeg s * X := by
            rw [hX]; ring
          rw [e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ mdeg s)]
          refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h'
          rw [div_le_one (pow_pos hNr _)]
          exact le_self_pow₀ hN1 hm.ne'
      have e2 : (P (1 / (j : ℝ)) (u j) - P (1 / (j : ℝ)) (w j)) - (P (1 / (g : ℝ)) (u g) - P (1 / (g : ℝ)) (w g)) =
          ∑ s ∈ S, a n s * ((N : ℝ) * ((mono s (1 / (j : ℝ)) (fun F => u j F / N) -
            mono s (1 / (j : ℝ)) (fun F => w j F / N)) - (mono s (1 / (g : ℝ)) (fun F => u g F / N) -
            mono s (1 / (g : ℝ)) (fun F => w g F / N)))) := by
        rw [hP]
        dsimp only
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun s _ => by ring
      rw [e2, hCTdef, hC5def]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul, sum_mul, sum_mul]
      refine sum_le_sum fun s _ => ?_
      rw [abs_mul]
      refine (mul_le_mul (haa n s) (hterm s) (abs_nonneg _) hCa0).trans_eq ?_
      ring
    -- the two expansions
    have hbhalf : ∀ i : ℕ, blk δ n ≤ i → ((2 * n : ℕ) : ℝ) ^ (kap δ) / 2 ≤ i := fun i hi =>
      (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hbj i hi)
    obtain ⟨hZH, hlH⟩ := h4n j (hbhalf j hj) (hd ▸ hjd) H hHm.1 hHn
    have hGreg : G ∈ regs (2 * n) g := isRegular_iff.1 hGr
    have hGn : opNorm (centred G g) ≤ 3 * (g : ℝ) ^ (-ρ) := by
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
      have h1 : (N : ℝ) ^ (-δ) ≤ (g : ℝ) ^ (-ρ) := by
        refine (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hρδ)).trans ?_
        exact Real.rpow_le_rpow_of_nonpos hgr (by exact_mod_cast (show g ≤ N by omega)) (by linarith)
      have h2 : 0 ≤ (g : ℝ) ^ (-ρ) := Real.rpow_nonneg hgr.le _
      have h3 := (hcast ▸ hG.norm_le : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ))
      linarith
    obtain ⟨hZG, hlG⟩ := h4n g (hbhalf g (hj.trans hjg)) (hd ▸ hgd) G hGreg hGn
    refine ⟨hZH, ?_⟩
    rw [hPt j hj1 (hd ▸ hjd) H hHm.1] at hlH
    rw [hPt g hg1 (hd ▸ hgd) G hGreg] at hlG
    have hG' : (fun F : Motif L => Tm F.1.2 g G) = u g := by
      rw [hu]
      funext F
      simp only [Tm, tref, sub_self, mul_zero, sub_zero, mul_one]
    rw [hG'] at hlG
    have hΛ : |P (1 / (j : ℝ)) (fun F => Tm F.1.2 j H) - P (1 / (j : ℝ)) (u j)| ≤ C3 * Dev L G g j H := by
      have h := hLip _ (hx01 j hj1).1 (hx01 j hj1).2 (fun F => Tm F.1.2 j H) (u j)
        (fun F => hTmB F H j hHr hj1) (fun F => by
          rw [hu]; exact hdiv _ (htref F G g j hGr hgc hj1 hjg))
      refine h.trans_eq ?_
      rw [hu]
      rfl
    have hz : ∀ i : ℕ, 1 ≤ i → i ≤ d → 0 < zbar (2 * n) i := fun i h1 h2 => zbar_pos hnpos h1 (by omega)
    have hlog : Real.log (Z H / rref n g G j) =
        Real.log (Z H) - Real.log (zbar (2 * n) j) - (Real.log (Z G) - Real.log (zbar (2 * n) g)) := by
      have hZHr : (0 : ℝ) < Z H := by exact_mod_cast hZH
      have hZGr : (0 : ℝ) < Z G := by exact_mod_cast hZG
      unfold rref gam
      rw [Real.log_div hZHr.ne' (mul_pos (hz j hj1 hjd) (Real.exp_pos _)).ne',
        Real.log_mul (hz j hj1 hjd).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hZGr.ne' (hz g hg1 hgd).ne']
      ring
    rw [hlog, he]
    dsimp only
    have h4 : C4 * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ ≤ A4 * ((N : ℝ) ^ 4)⁻¹ := by
      rw [hcast, hA4]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hlH' := hlH.trans h4
    have hlG' := hlG.trans h4
    rw [abs_le] at hlH' hlG' hΛ hΘ hyj hyg ⊢
    constructor <;> linarith only [hlH'.1, hlH'.2, hlG'.1, hlG'.2, hΛ.1, hΛ.2, hΘ.1, hΘ.2, hyj.1, hyj.2,
      hyg.1, hyg.2]

theorem step9_of_prop93 (h93 : Prop93) : Step9 := by
  intro h4a h4b c₀ hc δ hδ hδ'
  obtain ⟨ρ, hρ0, -, L, -, C, hC, h⟩ := step9'_of_prop93 h93 h4a h4b c₀ hc δ hδ hδ' 1 one_pos 0
  exact ⟨ρ, hρ0, L, C, hC, h⟩

end Reference

end

end DenseHost
