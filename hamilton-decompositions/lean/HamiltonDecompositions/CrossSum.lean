module

public import HamiltonDecompositions.CrossStep
public import HamiltonDecompositions.SmallBlock

/-!
# All the cells

* `chain`: the product of the factors of `step` over all the cells;
* `muT_close`: for a typical profile the exponent of each step is `8/(2k-1)²` times the number of the crossed cells;
* `nT_univ`: the tuples without collision are those of `GoodM`;
* `hc_lower`: the probability that all the lines are Hamilton cycles is at least `N^(-6k³)`.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om card_mOn)
open TwoFactorizations (mem_regs profiles degMats Atypical cellM)
open TwoFactorizations.Cell (halfs mem_halfs cellsH GoodM Good Evs mem_Evs On lpB NoDbl Two Fl mem_Fl card_cellsH)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {T : Finset (Ce k)} {τ : Ce k → Perm (Fin N × Fin 2)} {b c : Ce k}

/-! ## The number of the crossed pairs -/

/-- The number of the ordered pairs of crossed cells. -/
def cp2 (T : Finset (Ce k)) : ℕ := ((T ×ˢ T).filter fun p => Cross p.1 p.2).card

theorem Cross.symm (h : Cross c b) : Cross b c := ⟨h.1.symm, h.2.symm⟩

theorem cp2_insert (hb : b ∉ T) : cp2 (insert b T) = cp2 T + 2 * (T.filter fun c => Cross c b).card := by
  have h1 : (insert b T ×ˢ insert b T).filter (fun p => Cross p.1 p.2) = ((T ×ˢ T).filter fun p => Cross p.1 p.2) ∪
      (((T.filter fun c => Cross c b).image fun c => (c, b)) ∪ (T.filter fun c => Cross c b).image fun c => (b, c)) := by
    ext ⟨c, c'⟩
    rw [mem_filter, mem_product, mem_insert, mem_insert, mem_union, mem_union, mem_filter, mem_product, mem_image, mem_image]
    dsimp only
    constructor
    · rintro ⟨⟨h1 | h1, h2 | h2⟩, h3⟩
      · subst h1; exact absurd h2 h3.ne.symm
      · subst h1; exact Or.inr (Or.inr ⟨c', mem_filter.2 ⟨h2, h3.symm⟩, rfl⟩)
      · subst h2; exact Or.inr (Or.inl ⟨c, mem_filter.2 ⟨h1, h3⟩, rfl⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨d, hd, h⟩ | ⟨d, hd, h⟩)
      · exact ⟨⟨Or.inr h1, Or.inr h2⟩, h3⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hd
        rw [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨Or.inr h1, Or.inl rfl⟩, h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hd
        rw [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨Or.inl rfl, Or.inr h1⟩, h2.symm⟩
  unfold cp2
  rw [h1, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).2]
  · ring
  · rw [Finset.disjoint_left]
    rintro p hp hp'
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
    obtain ⟨d', _, h⟩ := mem_image.1 hp'
    rw [Prod.mk.injEq] at h
    exact hb (h.1 ▸ (mem_filter.1 hd).1)
  · rw [Finset.disjoint_left]
    rintro p hp hp'
    have h2 := mem_product.1 (mem_filter.1 hp).1
    rcases mem_union.1 hp' with h | h <;> obtain ⟨d, _, rfl⟩ := mem_image.1 h
    exacts [hb h2.2, hb h2.1]

theorem card_cross (b : Ce k) : (univ.filter fun c => Cross c b).card = (k - 1) ^ 2 := by
  have h : (univ.filter fun c => Cross c b).card = ((univ.erase (ofLex b).1) ×ˢ (univ.erase (ofLex b).2)).card := by
    refine card_bij' (fun c _ => ofLex c) (fun p _ => toLex p) (fun c hc => ?_) (fun p hp => ?_) (fun _ _ => rfl) fun _ _ => rfl
    · have := (mem_filter.1 hc).2
      exact mem_product.2 ⟨mem_erase.2 ⟨this.1, mem_univ _⟩, mem_erase.2 ⟨this.2, mem_univ _⟩⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact mem_filter.2 ⟨mem_univ _, (mem_erase.1 h1).1, (mem_erase.1 h2).1⟩
  rw [h, card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, sq]

theorem card_Ce (k : ℕ) : Fintype.card (Ce k) = k ^ 2 := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, sq]

theorem cp2_univ : cp2 (univ : Finset (Ce k)) = k ^ 2 * (k - 1) ^ 2 := by
  have h : cp2 (univ : Finset (Ce k)) = ∑ b : Ce k, (univ.filter fun c => Cross c b).card := by
    unfold cp2
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun b _ => ?_
    refine card_bij' (fun p _ => p.1) (fun c _ => (c, b)) (fun p hp => ?_) (fun c hc => ?_) (fun p hp => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, h2 ▸ (mem_filter.1 h1).2⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, (mem_filter.1 hc).2⟩, rfl⟩
    · exact Prod.ext rfl (mem_filter.1 hp).2.symm
  rw [h, sum_congr rfl fun b _ => card_cross b, sum_const, card_univ, card_Ce, smul_eq_mul]

/-! ## The product of the steps -/

theorem chain {lam θ β ω : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
    (hstep : ∀ (T : Finset (Ce k)) (b : Ce k), b ∉ T →
      |(nT A (insert b T) : ℝ) - Real.exp (-(lam * (T.filter fun c => Cross c b).card)) * nT A T| ≤ θ * nT A T + β)
    (hlt : lam * ((k : ℝ) - 1) ^ 2 ≤ 2) (hk : 1 ≤ k)
    (hβ : β ≤ ω * (Real.exp (-(lam * cp2 (univ : Finset (Ce k)) / 2)) * nT A ∅))
    (hx : 2 * (k : ℝ) ^ 2 * (Real.exp 2 * θ + ω) ≤ 1) :
    |(nT A univ : ℝ) - Real.exp (-(lam * cp2 (univ : Finset (Ce k)) / 2)) * nT A ∅| ≤
      2 * (k : ℝ) ^ 2 * (Real.exp 2 * θ + ω) * (Real.exp (-(lam * cp2 (univ : Finset (Ce k)) / 2)) * nT A ∅) := by
  set x := Real.exp 2 * θ + ω with hxd
  have hx0 : 0 ≤ x := by positivity
  set w : Finset (Ce k) → ℝ := fun T => Real.exp (-(lam * cp2 T / 2)) * nT A ∅ with hw
  have hw0 : ∀ T, 0 ≤ w T := fun T => by positivity
  have main : ∀ T : Finset (Ce k), |(nT A T : ℝ) - w T| ≤ 2 * T.card * x * w T := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have : cp2 (∅ : Finset (Ce k)) = 0 := by unfold cp2; simp
      simp only [hw, this]; simp
    | insert b T hb ih =>
      set t : ℝ := ((T.filter fun c => Cross c b).card : ℝ) with ht
      have hwT : w (insert b T) = Real.exp (-(lam * t)) * w T := by
        simp only [hw]
        rw [cp2_insert hb, ← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      have ht2 : lam * t ≤ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hlam) hlt
        have h1 : (T.filter fun c => Cross c b).card ≤ (k - 1) ^ 2 :=
          (card_le_card (filter_subset_filter _ (subset_univ T))).trans (card_cross b).le
        have h2 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
        rw [ht, ← h2]; exact_mod_cast h1
      have hTk : (T.card : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := card_le_univ T
        rw [card_Ce] at this; exact_mod_cast this
      have h1 : (nT A T : ℝ) ≤ 2 * w T := by
        have h2 := (abs_le.1 ih).2
        have h3 : 2 * (T.card : ℝ) * x ≤ 1 := le_trans (by nlinarith) hx
        nlinarith [hw0 T]
      have h2 : w T ≤ Real.exp 2 * w (insert b T) := by
        rw [hwT, ← mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_left (hw0 T) (Real.one_le_exp (by linarith))
      have h3 : β ≤ ω * w (insert b T) := by
        refine hβ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)) hω)
        have : cp2 (insert b T) ≤ cp2 (univ : Finset (Ce k)) :=
          card_le_card (filter_subset_filter _ (product_subset_product (subset_univ _) (subset_univ _)))
        have h4 : (cp2 (insert b T) : ℝ) ≤ cp2 (univ : Finset (Ce k)) := by exact_mod_cast this
        have := mul_le_mul_of_nonneg_left h4 hlam
        linarith
      have e : (nT A (insert b T) : ℝ) - w (insert b T) =
          (nT A (insert b T) - Real.exp (-(lam * t)) * nT A T) + Real.exp (-(lam * t)) * (nT A T - w T) := by rw [hwT]; ring
      have h5 : |Real.exp (-(lam * t)) * ((nT A T : ℝ) - w T)| ≤ 2 * T.card * x * w (insert b T) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), hwT]
        have := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-(lam * t))).le
        refine this.trans (le_of_eq (by ring))
      rw [e, card_insert_of_notMem hb]
      refine (abs_add_le _ _).trans ((add_le_add (hstep T b hb) h5).trans ?_)
      have h6 : θ * nT A T ≤ 2 * (Real.exp 2 * θ) * w (insert b T) := by
        have h7 : θ * nT A T ≤ θ * (2 * (Real.exp 2 * w (insert b T))) := mul_le_mul_of_nonneg_left (by linarith) hθ
        linarith
      have h8 : 0 ≤ ω * w (insert b T) := mul_nonneg hω (hw0 _)
      push_cast
      have h9 : 2 * ((T.card : ℝ) + 1) * x * w (insert b T) = 2 * (Real.exp 2 * θ) * w (insert b T) + 2 * (ω * w (insert b T)) +
          2 * T.card * x * w (insert b T) := by rw [hxd]; ring
      rw [h9]; linarith
  have h := main univ
  rw [card_univ, card_Ce] at h
  push_cast at h
  exact h

/-! ## The exponents -/

theorem lam_low {δ ζ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1) :
    (1 - 8 * δ - ζ) * (1 + δ) ^ 2 ≤ (1 - ζ) * (1 - δ) ^ 2 := by
  have h5 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ (1 - δ) ^ 2 := by
    have e : (1 - δ) ^ 2 - (1 - 4 * δ) * (1 + δ) ^ 2 = 8 * δ ^ 2 + 4 * δ ^ 3 := by ring
    have : 0 ≤ 8 * δ ^ 2 + 4 * δ ^ 3 := by positivity
    linarith
  have h6 : 1 - 8 * δ - ζ ≤ (1 - ζ) * (1 - 4 * δ) := by
    have e : (1 - ζ) * (1 - 4 * δ) - (1 - 8 * δ - ζ) = 4 * δ + 4 * (δ * ζ) := by ring
    have : 0 ≤ 4 * δ + 4 * (δ * ζ) := by positivity
    linarith
  calc (1 - 8 * δ - ζ) * (1 + δ) ^ 2 ≤ (1 - ζ) * (1 - 4 * δ) * (1 + δ) ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
    _ = (1 - ζ) * ((1 - 4 * δ) * (1 + δ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem lam_up {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) : (1 + δ) ^ 2 ≤ (1 + 8 * δ) * (1 - δ) ^ 2 := by
  have e : (1 + 8 * δ) * (1 - δ) ^ 2 - (1 + δ) ^ 2 = δ * (4 - 16 * δ + 8 * δ ^ 2) := by ring
  have : 0 ≤ δ * (4 - 16 * δ + 8 * δ ^ 2) := mul_nonneg hδ0 (by have := sq_nonneg δ; linarith)
  linarith

theorem lam_close {S K K' S0 K0 Z W δ ζ : ℝ} (hS0 : 0 < S0) (hK0 : 0 < K0) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ 1) (hS : |S - S0| ≤ δ * S0) (hK : |K - K0| ≤ δ * K0) (hK' : |K' - K0| ≤ δ * K0) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ ζ * S ^ 2) (hW : 2 * W = S ^ 2 - Z) :
    |W / K / K' - S0 ^ 2 / (2 * K0 ^ 2)| ≤ S0 ^ 2 / (2 * K0 ^ 2) * (8 * δ + ζ) := by
  rw [abs_le] at hS hK hK'
  have k1 : 0 < (1 - δ) * K0 := by nlinarith
  have hKl : (1 - δ) * K0 ≤ K := by linarith
  have hKl' : (1 - δ) * K0 ≤ K' := by linarith
  have hKu : K ≤ (1 + δ) * K0 := by linarith
  have hKu' : K' ≤ (1 + δ) * K0 := by linarith
  have hSl : (1 - δ) * S0 ≤ S := by linarith
  have hSu : S ≤ (1 + δ) * S0 := by linarith
  have hKpos : 0 < K := by linarith
  have hKpos' : 0 < K' := by linarith
  have hSpos : 0 < S := by nlinarith
  have hKK : 0 < K * K' := mul_pos hKpos hKpos'
  have p1 : K * K' ≤ (1 + δ) ^ 2 * K0 ^ 2 := by
    calc K * K' ≤ ((1 + δ) * K0) * ((1 + δ) * K0) := mul_le_mul hKu hKu' hKpos'.le (by nlinarith)
      _ = _ := by ring
  have p2 : (1 - δ) ^ 2 * K0 ^ 2 ≤ K * K' := by
    calc _ = ((1 - δ) * K0) * ((1 - δ) * K0) := by ring
      _ ≤ K * K' := mul_le_mul hKl hKl' k1.le hKpos.le
  have q1 : S ^ 2 ≤ (1 + δ) ^ 2 * S0 ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hSpos.le hSu 2
  have q2 : (1 - δ) ^ 2 * S0 ^ 2 ≤ S ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by linarith) hS0.le) hSl 2
  have hS2 : 0 < S0 ^ 2 := pow_pos hS0 2
  have hK2 : 0 < K0 ^ 2 := pow_pos hK0 2
  have e : W / K / K' = (S ^ 2 - Z) / (2 * (K * K')) := by
    rw [← hW, div_div]; field_simp
  set P := S0 ^ 2 / (2 * K0 ^ 2) with hP
  have hP0 : 0 < P := by positivity
  have eP : P * (2 * K0 ^ 2) = S0 ^ 2 := by rw [hP]; field_simp
  rw [e, abs_le]
  constructor
  · have h1 : P * (1 - 8 * δ - ζ) ≤ (S ^ 2 - Z) / (2 * (K * K')) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (1 - ζ) * ((1 - δ) ^ 2 * S0 ^ 2) ≤ S ^ 2 - Z := by
        have := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 1 - ζ)
        linarith
      refine le_trans ?_ h2
      by_cases hn : 0 ≤ 1 - 8 * δ - ζ
      · have h3 : P * (1 - 8 * δ - ζ) * (2 * (K * K')) ≤ P * (1 - 8 * δ - ζ) * (2 * ((1 + δ) ^ 2 * K0 ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        refine h3.trans ?_
        have h4 : P * (1 - 8 * δ - ζ) * (2 * ((1 + δ) ^ 2 * K0 ^ 2)) = (1 - 8 * δ - ζ) * (1 + δ) ^ 2 * S0 ^ 2 := by
          rw [← eP]; ring
        rw [h4, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hS2.le
        exact lam_low hδ0 hζ0 hζ
      · push Not at hn
        have h3 : P * (1 - 8 * δ - ζ) * (2 * (K * K')) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hP0.le hn.le) (by positivity)
        refine h3.trans (mul_nonneg (by linarith) (by positivity))
    linarith
  · have h1 : (S ^ 2 - Z) / (2 * (K * K')) ≤ P * (1 + 8 * δ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : P * (1 + 8 * δ) * (2 * ((1 - δ) ^ 2 * K0 ^ 2)) ≤ P * (1 + 8 * δ) * (2 * (K * K')) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine le_trans ?_ h2
      have h4 : P * (1 + 8 * δ) * (2 * ((1 - δ) ^ 2 * K0 ^ 2)) = (1 + 8 * δ) * (1 - δ) ^ 2 * S0 ^ 2 := by rw [← eP]; ring
      rw [h4]
      have h5 := lam_up hδ0 hδ
      have := mul_le_mul_of_nonneg_right h5 hS2.le
      linarith
    nlinarith

/-- The sum `∑_v a_c(v) a_b(v)`. -/
def Scb (A : Fin N → Fin k → Fin k → Fin 3) (c b : Ce k) : ℝ :=
  ∑ v, ((A v (ofLex c).1 (ofLex c).2).val * (A v (ofLex b).1 (ofLex b).2).val : ℝ)

/-- **The exponent of a step**, for a typical profile. -/
theorem muT_close {δ : ℝ} (hk : 3 ≤ k) (hN : 0 < N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hkN : 2 * (k : ℝ) ^ 2 ≤ N)
    (hK : ∀ c, |((cellsH A c).card : ℝ) - 2 * N / k| ≤ δ * (2 * N / k))
    (hS : ∀ c, Cross c b → |Scb A c b - 8 * N / (k * (2 * k - 1))| ≤ δ * (8 * N / (k * (2 * k - 1)))) (T : Finset (Ce k)) :
    |muT A T b - 8 / (2 * (k : ℝ) - 1) ^ 2 * (T.filter fun c => Cross c b).card| ≤
      8 / (2 * (k : ℝ) - 1) ^ 2 * (T.filter fun c => Cross c b).card * (8 * δ + 2 * k ^ 2 / N) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  set S0 : ℝ := 8 * N / (k * (2 * k - 1)) with hS0
  set K0 : ℝ := 2 * N / k with hK0
  have hS0p : 0 < S0 := by positivity
  have hK0p : 0 < K0 := by positivity
  have hP : S0 ^ 2 / (2 * K0 ^ 2) = 8 / (2 * (k : ℝ) - 1) ^ 2 := by rw [hS0, hK0]; field_simp; ring
  have hone : ∀ c, Cross c b → |(∑ ε : Fin 2 × Fin 2, ((Wc A c b ε).card : ℝ)) / (cellsH A c).card / (cellsH A b).card -
      8 / (2 * (k : ℝ) - 1) ^ 2| ≤ 8 / (2 * (k : ℝ) - 1) ^ 2 * (8 * δ + 2 * k ^ 2 / N) := by
    intro c hc
    have h1 := sum_Wc A c b
    have hSc := hS c hc
    have hS1 : S0 * (9 / 10) ≤ Scb A c b := by have := (abs_le.1 hSc).1; nlinarith
    have hZ : ∑ v, ((A v (ofLex c).1 (ofLex c).2).val * (A v (ofLex b).1 (ofLex b).2).val : ℝ) ^ 2 ≤ 4 * Scb A c b := by
      unfold Scb
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have a1 : ((A v (ofLex c).1 (ofLex c).2).val : ℝ) ≤ 2 := by exact_mod_cast (by omega : (A v (ofLex c).1 (ofLex c).2).val ≤ 2)
      have a2 : ((A v (ofLex b).1 (ofLex b).2).val : ℝ) ≤ 2 := by exact_mod_cast (by omega : (A v (ofLex b).1 (ofLex b).2).val ≤ 2)
      have a3 : (0 : ℝ) ≤ (A v (ofLex c).1 (ofLex c).2).val := Nat.cast_nonneg _
      have a4 : (0 : ℝ) ≤ (A v (ofLex b).1 (ofLex b).2).val := Nat.cast_nonneg _
      have a5 : ((A v (ofLex c).1 (ofLex c).2).val : ℝ) * (A v (ofLex b).1 (ofLex b).2).val ≤ 2 * 2 := mul_le_mul a1 a2 a4 (by norm_num)
      have a6 := mul_nonneg a3 a4
      nlinarith
    rw [← hP]
    refine lam_close hS0p hK0p hδ0 hδ (by positivity) (by rw [div_le_one hN']; exact hkN) hSc (hK c) (hK b)
      (sum_nonneg fun _ _ => sq_nonneg _) (hZ.trans ?_) h1
    -- `4 S ≤ (2k²/N) S²`
    have h2 : 4 ≤ 2 * (k : ℝ) ^ 2 / N * Scb A c b := by
      have h3 : 2 * (k : ℝ) ^ 2 / N * (S0 * (9 / 10)) ≤ 2 * (k : ℝ) ^ 2 / N * Scb A c b :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      refine le_trans ?_ h3
      have : 2 * (k : ℝ) ^ 2 / N * (S0 * (9 / 10)) = 72 / 5 * (k / (2 * k - 1)) := by rw [hS0]; field_simp; ring
      rw [this]
      have : 1 / 2 ≤ (k : ℝ) / (2 * k - 1) := by rw [div_le_div_iff₀ two_pos hm]; linarith
      linarith
    have h3 : 0 ≤ Scb A c b := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 h3
    refine this.trans (le_of_eq (by ring))
  unfold muT
  rw [show 8 / (2 * (k : ℝ) - 1) ^ 2 * ((T.filter fun c => Cross c b).card : ℝ) =
    ∑ c ∈ T.filter (fun c => Cross c b), 8 / (2 * (k : ℝ) - 1) ^ 2 by rw [sum_const, nsmul_eq_mul]; ring, ← sum_sub_distrib,
    sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => hone c (mem_filter.1 hc).2)

/-! ## The tuples without collision -/

theorem nT_empty : nT A ∅ = (Fl (Om (cellsH A)) fun τ => ERow τ ∧ ECol τ).card := by
  unfold nT
  rw [TwoFactorizations.Cell.Fl_eq]
  refine congrArg card (TwoFactorizations.Cell.Fl_congr fun τ _ => ?_)
  unfold PT NC
  exact ⟨fun h => h.1, fun h => ⟨h, fun c hc => absurd hc (notMem_empty c)⟩⟩

theorem nT_univ (hN : 3 ≤ N) (hA : A ∈ profiles N k) :
    nT A univ = (Fl (Om (cellsH A)) fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ).card := by
  unfold nT
  rw [TwoFactorizations.Cell.Fl_eq]
  refine congrArg card (TwoFactorizations.Cell.Fl_congr fun τ hτ => ?_)
  have hinv := fun c => inv_of_mem (mem_Om.1 hτ c)
  have hsimple : ERow τ → ∀ c, ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c,
      (τ c x).1 ≠ x.1 ∧ (x.1 = x'.1 → (τ c x).1 = (τ c x').1 → c = c ∧ x = x') := fun h c x hx x' hx' =>
    line_simple hN (isLine_row hA _) hτ (h _) (mem_rL.2 rfl) (mem_rL.2 rfl) hx hx'
  have hmove : ∀ c x, τ c x ≠ x → x ∈ cellsH A c := fun c x h => ((mem_mOn.1 (mem_Om.1 hτ c)).2 x).1 h
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_Fl.2 ⟨hτ, ⟨fun c x h => ?_, fun t ht h => ?_⟩, fun c v hv => ?_⟩, h1⟩
    · have hx := hmove c x (Ne.symm h.1)
      exact (hsimple h1.1 c x hx x hx).1 h.2.symm
    · obtain ⟨h3, _, ⟨e1, e2⟩, ⟨m1, _⟩, m3, _⟩ := mem_Evs.1 ht
      obtain ⟨o1, o2⟩ := h
      refine h2 _ (mem_univ _) _ (mem_univ _) h3.ne _ m1 _ m3 e1.symm ?_
      unfold On at o1 o2
      rw [o1, o2, e2]
    · have hv := (mem_filter.1 hv).2
      intro e
      have := ((hsimple h1.1 c _ hv.1 _ hv.2).2 rfl e).2
      exact absurd (congrArg Prod.snd this) (by simp)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    obtain ⟨_, ⟨_, h3⟩, _⟩ := mem_Fl.1 h1
    -- the oriented case
    have key1 : ∀ c c' : Ce k, c < c' → ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c', x.1 = x'.1 → (τ c x).1 = (τ c' x').1 →
        x.1 < (τ c x).1 → False := by
      intro c c' hcc x hx x' hx' e1 e2 hlt
      refine h3 ((c, (x, τ c x)), (c', (x', τ c' x'))) (mem_Evs.2 ⟨hcc, hlt, ⟨e1.symm, e2.symm⟩,
        ⟨hx, mOn_apply_mem (mem_Om.1 hτ c) hx⟩, hx', mOn_apply_mem (mem_Om.1 hτ c') hx'⟩) ⟨rfl, rfl⟩
    have key2 : ∀ c c' : Ce k, c < c' → ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c', x.1 = x'.1 → (τ c x).1 = (τ c' x').1 → False := by
      intro c c' hcc x hx x' hx' e1 e2
      rcases lt_or_gt_of_ne (hsimple h2.1 c x hx x hx).1 with h | h
      · exact key1 c c' hcc _ (mOn_apply_mem (mem_Om.1 hτ c) hx) _ (mOn_apply_mem (mem_Om.1 hτ c') hx') e2
          (by rw [hinv, hinv]; exact e1) (by rw [hinv]; exact h)
      · exact key1 c c' hcc x hx x' hx' e1 e2 h
    intro c _ c' _ hcc x hx x' hx' e1 e2
    rcases lt_or_gt_of_ne hcc with h | h
    · exact key2 c c' h x hx x' hx' e1 e2
    · exact key2 c' c h x' hx' x hx e1.symm e2.symm

/-! ## A lower bound for the probability of the Hamilton cycles -/

/-- The cells without cycle, crude lower bound. -/
theorem acyc_lower {δ : ℝ} (hk : 3 ≤ k) (hN : 0 < N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hne : (Om (cellsH A)).Nonempty)
    (h1 : ∀ i j, |(cellM A i j : ℝ) - 2 * N / k| ≤ δ * (2 * N / k))
    (h2 : ∀ i j, |((univ.filter fun v => A v i j = 2).card : ℝ) - N / (k * (2 * k - 1))| ≤ δ * (N / (k * (2 * k - 1)))) :
    (1 / (N : ℝ)) ^ (k ^ 2) ≤ cellPr A (Acyc A) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hprod : cellPr A (Acyc A) = ∏ c, (((mOn (cellsH A c)).filter (CellAcyc (cellsH A c))).card : ℝ) /
      (mOn (cellsH A c)).card := by
    have e : Fl (Om (cellsH A)) (Acyc A) = Fintype.piFinset fun c => (mOn (cellsH A c)).filter (CellAcyc (cellsH A c)) := by
      ext τ
      rw [mem_Fl, mem_Om, Fintype.mem_piFinset]
      simp only [mem_filter]
      exact ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩
    unfold cellPr
    rw [e]
    unfold Om
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  have hcell : ∀ c : Ce k, 1 / (N : ℝ) ≤ (((mOn (cellsH A c)).filter (CellAcyc (cellsH A c))).card : ℝ) /
      (mOn (cellsH A c)).card := by
    intro c
    obtain ⟨τ, hτ⟩ := hne
    have hmpos : (0 : ℝ) < (mOn (cellsH A c)).card := by exact_mod_cast card_pos.2 ⟨_, mem_Om.1 hτ c⟩
    set a : Fin N → ℕ := fun v => (A v (ofLex c).1 (ofLex c).2).val with ha
    have ha2 : ∀ v, a v ≤ 2 := fun v => by have := (A v (ofLex c).1 (ofLex c).2).isLt; simp only [ha]; omega
    have hS : cellsH A c = halfs a := rfl
    have hev : Even (cellsH A c).card := by
      by_contra hev
      rw [card_mOn, if_neg hev] at hmpos
      simp at hmpos
    set n₂ := (univ.filter fun v => a v = 2).card with hn₂
    set n₁ := (univ.filter fun v => a v = 1).card with hn₁
    have hsum : (cellsH A c).card = n₁ + 2 * n₂ := by
      rw [hS, TwoFactorizations.Cell.card_halfs ha2, hn₁, hn₂, card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := ha2 v
      interval_cases a v <;> simp
    obtain ⟨h, hh⟩ : ∃ h, n₁ = 2 * h := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - n₂, by omega⟩
    have key := acyclicCells N h n₂ a ha2 (by rw [← hh]) rfl
    have b1 := abs_le.1 (h1 (ofLex c).1 (ofLex c).2)
    have b2 := abs_le.1 (h2 (ofLex c).1 (ofLex c).2)
    have e2 : (univ.filter fun v => A v (ofLex c).1 (ofLex c).2 = 2) = univ.filter fun v => a v = 2 := by
      ext v; simp only [mem_filter, mem_univ, true_and, ha]
      exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
    rw [e2, ← hn₂] at b2
    have hM : (cellM A (ofLex c).1 (ofLex c).2 : ℝ) = 2 * h + 2 * n₂ := by
      rw [← card_cellsH, hsum, hh]; push_cast; ring
    rw [hM] at b1
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = N / (k * (2 * k - 1)) := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; positivity
    have hMu : 2 * (N : ℝ) / k = 2 * (2 * k - 1) * u := by rw [hu]; field_simp
    rw [hMu] at b1
    rw [← hu] at b2
    have hhpos : (0 : ℝ) < h := by
      have h3 : δ * (2 * (2 * k - 1) * u) ≤ 1 / 10 * (2 * (2 * k - 1) * u) := mul_le_mul_of_nonneg_right hδ (by positivity)
      have h4 : δ * u ≤ 1 / 10 * u := mul_le_mul_of_nonneg_right hδ hu0.le
      have h5 : 5 * u ≤ (2 * k - 1) * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
      nlinarith [b1.1, b2.2]
    have hh1 : 1 ≤ h := by exact_mod_cast hhpos
    -- the product
    have hpr : ∀ m : ℕ, (2 * h : ℝ) / (2 * h + 2 * m) ≤ ∏ t ∈ range m, ((2 * h + 2 * t : ℝ) / (2 * h + 2 * t + 1)) := by
      intro m
      induction m with
      | zero => rw [range_zero, prod_empty]; simp [hhpos.ne']
      | succ m ih =>
        rw [prod_range_succ]
        have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have h3 : (2 * h : ℝ) / (2 * h + 2 * (m + 1 : ℕ)) ≤ 2 * h / (2 * h + 2 * m) * ((2 * h + 2 * m) / (2 * h + 2 * m + 1)) := by
          rw [div_mul_div_cancel₀ (by positivity)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
        exact h3.trans (mul_le_mul_of_nonneg_right ih (by positivity))
    have hKN : (2 * h + 2 * n₂ : ℝ) ≤ 2 * N := by
      have h3 : (cellsH A c).card ≤ 2 * N := by
        refine (card_le_univ _).trans (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      rw [hsum, hh] at h3
      exact_mod_cast h3
    rw [hS] at hmpos ⊢
    rw [le_div_iff₀ hmpos, key]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hpr n₂)) hmpos.le
    rw [div_le_div_iff₀ hN' (by positivity)]
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    nlinarith
  rw [hprod]
  calc (1 / (N : ℝ)) ^ (k ^ 2) = ∏ _c : Ce k, (1 / (N : ℝ)) := by rw [prod_const, card_univ, card_Ce]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun c _ => hcell c

/-- The product over the rows, from below. -/
theorem erow_ge {y : ℝ} (hy : 0 ≤ y) (hne : (Om (cellsH A)).Nonempty) (h : ∀ i, y ≤ cellPr A (RowHC i)) :
    y ^ k ≤ cellPr A ERow := by
  have hT : ∀ i j : Fin k, i ≠ j → Disjoint (univ.filter fun c : Fin k ×ₗ Fin k => (ofLex c).1 = i)
      (univ.filter fun c => (ofLex c).1 = j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have e1 : cellPr A ERow = ∏ i, cellPr A (RowHC i) :=
    cellPr_forall hne _ hT _ fun i σ τ h => by unfold RowHC; rw [projG_congr h]
  rw [e1]
  calc y ^ k = ∏ _i : Fin k, y := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hy) fun i _ => h i

/-- **The lower bound.** -/
theorem hc_lower (hk : 3 ≤ k) (hN : 4 ≤ N) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hne : (Om (cellsH A)).Nonempty)
    (h1 : ∀ i j, |(cellM A i j : ℝ) - 2 * N / k| ≤ δ * (2 * N / k))
    (h2 : ∀ i j, |((univ.filter fun v => A v i j = 2).card : ℝ) - N / (k * (2 * k - 1))| ≤ δ * (N / (k * (2 * k - 1))))
    (hrow : ∀ i, 1 / 2 * (rowP N k * cellPr A (RowAcyc A i)) ≤ cellPr A (RowHC i))
    (hcol : ∀ i, 1 / 2 * (rowP N k * cellPr (trA A) (RowAcyc (trA A) i)) ≤ cellPr (trA A) (RowHC i))
    (hdec : |cellPr A (fun τ => ERow τ ∧ ECol τ) * cellPr A (Acyc A) - cellPr A ERow * cellPr A ECol| ≤
      1 / 2 * (cellPr A ERow * cellPr A ECol)) :
    (1 / (N : ℝ)) ^ (6 * k ^ 3) ≤ cellPr A fun τ => ERow τ ∧ ECol τ := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set z : ℝ := 1 / (N : ℝ) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hN0]; linarith
  have hz4 : z ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN'
  have hrP : 4 * z ^ 2 ≤ rowP N k := by
    unfold rowP
    have s1 : (1 : ℝ) ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have s2 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
    have s3 : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN0.le
    have s4 : 2 ≤ √(N : ℝ) := by rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                                 exact Real.sqrt_le_sqrt hN'
    have t1 : (1 : ℝ) ≤ √((2 * k - 1) / (2 * k - 2) : ℝ) := Real.one_le_sqrt.2 (by rw [le_div_iff₀ (by linarith)]; linarith)
    have t2 : (1 : ℝ) ≤ ((k : ℝ) / (k - 1)) ^ (((k : ℝ) - 1) / 2) :=
      Real.one_le_rpow (by rw [le_div_iff₀ (by linarith)]; linarith) (by linarith)
    have t3 : 4 * z ^ 2 ≤ √Real.pi / (2 * √N) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ s1
      have : 4 * z ^ 2 * (2 * √(N : ℝ)) = 8 / (N * √N) := by
        rw [hz]; field_simp; rw [show √(N : ℝ) ^ 2 = N by rw [sq, s3]]; field_simp; ring
      rw [this, div_le_one (by positivity)]
      nlinarith
    calc 4 * z ^ 2 = 4 * z ^ 2 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul t3 t1 zero_le_one (by positivity)) t2 zero_le_one (by positivity)
  -- the rows of a profile
  have rows : ∀ B : Fin N → Fin k → Fin k → Fin 3, (Om (cellsH B)).Nonempty → z ^ (k ^ 2) ≤ cellPr B (Acyc B) →
      (∀ i, 1 / 2 * (rowP N k * cellPr B (RowAcyc B i)) ≤ cellPr B (RowHC i)) → (z ^ (k ^ 2 + 2)) ^ k ≤ cellPr B ERow := by
    intro B hBne hBa hB
    refine erow_ge (by positivity) hBne fun i => le_trans ?_ (hB i)
    have h3 : cellPr B (Acyc B) ≤ cellPr B (RowAcyc B i) := cellPr_mono fun τ _ h j => h _
    have h4 : 4 * z ^ 2 * z ^ (k ^ 2) ≤ rowP N k * cellPr B (RowAcyc B i) :=
      mul_le_mul hrP (hBa.trans h3) (by positivity) (le_trans (by positivity) hrP)
    have h5 : z ^ (k ^ 2 + 2) = z ^ 2 * z ^ (k ^ 2) := by rw [pow_add]; ring
    have h6 : 0 < z ^ 2 * z ^ (k ^ 2) := by positivity
    rw [h5]; linarith
  have ha := acyc_lower hk (by omega) hδ0 hδ hne h1 h2
  have hne' : (Om (cellsH (trA A))).Nonempty := by
    obtain ⟨τ, hτ⟩ := hne
    exact ⟨fun c => τ (swC c), mem_Om.2 fun c => mem_Om.1 hτ (swC c)⟩
  have r1 := rows A hne ha hrow
  have r2 := rows (trA A) hne' (by rw [SmallBlk.acyc_tr]; exact ha) hcol
  rw [← SmallBlk.ecol_eq] at r2
  have hAc : cellPr A (Acyc A) ≤ 1 := by
    unfold cellPr
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card fun τ hτ => (mem_Fl.1 hτ).1
  have hH0 := cellPr_nonneg A fun τ => ERow τ ∧ ECol τ
  have h3 : 1 / 2 * (cellPr A ERow * cellPr A ECol) ≤ cellPr A fun τ => ERow τ ∧ ECol τ := by
    have h4 := (abs_le.1 hdec).1
    have h5 := mul_le_of_le_one_right hH0 hAc
    linarith
  refine le_trans ?_ h3
  have h6 : (z ^ (k ^ 2 + 2)) ^ k * (z ^ (k ^ 2 + 2)) ^ k ≤ cellPr A ERow * cellPr A ECol :=
    mul_le_mul r1 r2 (by positivity) (cellPr_nonneg _ _)
  have h7 : z ^ (6 * k ^ 3) ≤ z * ((z ^ (k ^ 2 + 2)) ^ k * (z ^ (k ^ 2 + 2)) ^ k) := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    refine pow_le_pow_of_le_one hz0.le hz1 ?_
    have h8 : 9 ≤ k ^ 2 := by nlinarith
    have h9 : 9 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right _ h8
    have h10 : k ^ 3 = k ^ 2 * k := by ring
    have h11 : (k ^ 2 + 2) * k = k ^ 2 * k + 2 * k := by ring
    rw [h10, h11]; omega
  have h8 : 0 < (z ^ (k ^ 2 + 2)) ^ k * (z ^ (k ^ 2 + 2)) ^ k := by positivity
  have h9 : z * ((z ^ (k ^ 2 + 2)) ^ k * (z ^ (k ^ 2 + 2)) ^ k) ≤ 1 / 4 * ((z ^ (k ^ 2 + 2)) ^ k * (z ^ (k ^ 2 + 2)) ^ k) :=
    mul_le_mul_of_nonneg_right hz4 h8.le
  linarith

end

end HamiltonDecompositions.Crs
