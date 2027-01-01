module

public import PlexMaximum.Half.Gather
public import PerfectCovers.Binary.Estimate

@[expose] public section

/-! The binary layers of PerfectCovers.Binary.Pack with arbitrary powers.
This gives the lower bound without a random construction. -/

namespace PlexMaximum.Binary

open NearTransversals Finset
open scoped Classical
open PerfectCovers

noncomputable section

open PerfectCovers.Binary Geometry

variable {n q r : ℕ}

def predictionAt (r n d : ℕ) : ℝ := (1 + (-1:ℝ)^r * (level n d ^ n)^r) / 2

def ApproximationAt (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
      4 * (S.card:ℝ) / n ≤ ε →
      |(LatinPlexes.full (square a S) r:ℝ) - predictionAt r n S.card * top n r| ≤ δ * top n r

theorem single_term (n d r : ℕ) (χ : AddChar (Layer q) ℂ) :
    ((eigen n d χ : ℂ)^n * χ (bit q))^r =
      (predictionAt r n d : ℂ) + (1 - (predictionAt r n d : ℂ)) * χ (bit q) := by
  unfold eigen predictionAt
  rcases sign χ with h | h
  · rw [if_pos h,h,Complex.ofReal_one,one_pow,mul_one,one_pow]
    ring
  · rw [if_neg (show χ (bit q) ≠ 1 by rw [h]; norm_num),h,mul_pow]
    push_cast
    ring

theorem powers [NeZero q] (a : Fin n ≃ Layer q) (d r : ℕ) :
    ∑ χ : AddChar (Layer q) ℂ, ((eigen n d χ : ℂ)^n * χ (bit q))^r =
      (n:ℂ) * (predictionAt r n d : ℂ) := by
  have hz : ∑ χ : AddChar (Layer q) ℂ, χ (bit q) = 0 :=
    AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (bit_nonzero _)
  simp only [single_term,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero,sum_const,nsmul_eq_mul,
    card_univ,AddChar.card_eq,← Fintype.card_congr a,Fintype.card_fin]

def Selection (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → 4 * (S.card:ℝ) / n ≤ ε →
      ∀ B : Finset (Point n), Representatives (graph (square a S)) ε AllBlocks B →
        ∃ D ⊆ B, D.card = n ∧
          mass r (square a S) D = (n:ℂ) * (predictionAt r n S.card : ℂ)

def Accuracy (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → 4 * (S.card:ℝ) / n ≤ ε →
      ∀ B : Finset (Point n), Representatives (graph (square a S)) ε AllBlocks B →
        (B.card : ℝ) ≤ (1+16*ε)*n →
        ‖mass r (square a S) B - (n:ℂ) * (predictionAt r n S.card : ℂ)‖ ≤ 16*ε*n



theorem selection (j : ℕ) : Selection j := by
  intro n hn q ho a S ε hε he hd B hb
  let _ : NeZero q := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  let f (χ : AddChar (Layer q) ℂ) := Groups.direction (Groups.phase a a a χ)
  have st (χ : AddChar (Layer q) ℂ) :
      Stationary (graph (square a S)) (f χ) (eigen n S.card χ) :=
    stationary_character a S χ hn ho hε he hd
  have rep (χ : AddChar (Layer q) ℂ) :=
    hb.complete (f χ) (peak_of_stationary hn (st χ) (eigen_bounds hε he hd χ).2.2) trivial
  choose r hr hr' using rep
  have hi : Function.Injective r := by
    intro χ ψ hχ
    have h := hr' χ
    rw [hχ] at h
    exact Groups.phase_distinct a a a hn (h.symm.trans (hr' ψ))
  refine ⟨univ.image r,image_subset_iff.mpr (fun χ _ => hr χ),?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,AddChar.card_eq,← Fintype.card_congr a,
      Fintype.card_fin]
  · rw [mass,sum_image hi.injOn,← powers a S.card j]
    refine sum_congr rfl ?_
    intro χ hχ
    rw [PerfectCovers.Half.weight,(hr' χ).form_eq,(hr' χ).Z_eq,stationary_value hn (st χ)]
    exact congrArg (fun z => ((eigen n S.card χ : ℂ)^n * z)^j) (phase_test hn ho a χ)

theorem accuracy (hc : Selection r) : Accuracy r := by
  intro n hn q ho a S ε hε he hd B hb hsize
  obtain ⟨D,hD,hcard,hs⟩ := hc n hn q ho a S ε hε he hd B hb
  let f (u : Point n) := (PerfectCovers.Half.weight (square a S) u)^r
  have hf (u : Point n) (h : u ∈ B) : ‖f u‖ ≤ 1 := by
    unfold f
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (PlexMaximum.Half.weight_le (hb.good _ h).1)
  rw [← hs]
  change ‖∑ u ∈ B, f u - ∑ u ∈ D, f u‖ ≤ _
  rw [← sum_sdiff hD,add_sub_cancel_right]
  calc
    _ ≤ ∑ u ∈ B \ D, ‖f u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ B \ D, (1:ℝ) :=
      sum_le_sum fun u h => hf u (mem_sdiff.mp h).1
    _ = (B.card:ℝ) - n := by
      rw [sum_const,card_sdiff_of_subset hD,nsmul_eq_mul,mul_one,Nat.cast_sub (card_le_card hD),
        hcard]
    _ ≤ _ := by linarith


theorem approximate (hr : 1 ≤ r) (hf : PowerFormula r) (hd : FineSeparation) :
    ApproximationAt r := by
  have hl := latin_law
  have hc := accuracy (selection r)
  obtain ⟨ε₁,h₁,hf⟩ := hf
  obtain ⟨ε₂,h₂,hd⟩ := hd
  intro δ hδ
  let ε := min (min ε₁ ε₂) (min (1/2) (δ/64))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : ε ≤ δ/64 := (min_le_right _ _).trans (min_le_right _ _)
  have he₄ : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨N,hN,h⟩ := hf ε he he₁ (δ/4) (by positivity)
  refine ⟨ε,he,N,hN,?_⟩
  intro n hn q ho a S hS
  have hn' : 0 < n := hN.trans hn
  obtain ⟨⟨B,hB⟩,hF⟩ := h n hn _ (hl n q a S)
  have hs := (hd ε he he₂ n hn').1 _ (graph_polystochastic (hl n q a S))
  have hh := hc n hn' q ho a S ε he he₄ hS B hB (hs.2.1 B hB)
  have hle : 16*ε*n ≤ δ/4*n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hx := (Complex.abs_re_le_norm _).trans (hh.trans hle)
  rw [Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re] at hx
  have hy : |(LatinPlexes.full (square a S) r:ℝ) / LatinPlexes.fullScale n r -
      n * predictionAt r n S.card| ≤ δ * n := by
    refine (abs_sub_le _ (mass r (square a S) B).re _).trans ((add_le_add (hF B hB) hx).trans ?_)
    linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hp := scale_pos hn' hr
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp] at hy
  unfold top
  rw [← mul_assoc, mul_comm (predictionAt r n S.card),← mul_assoc δ]
  rwa [mul_comm (LatinPlexes.fullScale n r)] at hy

theorem lower (hj : 1 ≤ r) (ho : Odd r) (ha : ApproximationAt r) : PlexMaximum.HalfLower r := by
  intro δ hδ
  obtain ⟨ε,hε,N,hN,h⟩ := ha (δ/2) (by positivity)
  obtain ⟨d,hd⟩ := small_tail hδ
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(d:ℝ)/ε)
  refine ⟨max N (max K (8*d)),by omega,?_⟩
  intro n hn hmod
  let q := n/2
  have hn' : 0 < n := by omega
  have hq : Odd q := ⟨n/4,by unfold q; omega⟩
  have hq' : 0 < q := by unfold q; omega
  let _ : NeZero q := ⟨hq'.ne'⟩
  have hc : Fintype.card (Fin n) = Fintype.card (Layer q) := by
    rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,ZMod.card]
    unfold q
    omega
  let a := Fintype.equivOfCardEq hc
  have hs : d ≤ (univ : Finset (ZMod q)).card := by
    rw [card_univ,ZMod.card]
    unfold q
    omega
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq hs
  refine ⟨square a S,latin_law n q a S,?_⟩
  have hr : 4 * (d:ℝ) / n ≤ ε := by
    refine (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hε).mp ?_)
    exact hK.le.trans (by exact_mod_cast (show K ≤ n by omega))
  have hu : 4 * (d:ℝ) / n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 4*d ≤ n by omega)
  have he := h n (by omega) q hq a S (by rwa [hS])
  rw [hS] at he
  have hx : 0 ≤ level n d := sub_nonneg.mpr hu
  have hx' : level n d ≤ 1 := by unfold level; exact sub_le_self _ (by positivity)
  have ht := ((pow_le_of_le_one (pow_nonneg hx n) (pow_le_one₀ hx hx')
    (by omega : r ≠ 0)).trans (power_bound hn' hu)).trans hd
  have hv : 1/2-δ/2 ≤ predictionAt r n d := by
    rw [predictionAt,ho.neg_one_pow]
    linarith
  linarith only [(neg_le_abs _).trans he, mul_le_mul_of_nonneg_right hv (top_pos hn' hj).le]

end

end PlexMaximum.Binary
