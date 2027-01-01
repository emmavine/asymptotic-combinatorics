module

public import ArrayPermanents.Extrema.RoundHalf

@[expose] public section

/-! Sufficiency of the two uniform stability conditions for double fibres. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights 3 n} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Labels 3 n G} {C K ε δ : ℝ} {A : Finset (Point 3 n)}

theorem exp_half_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x/2) - Real.exp (-y/2)| ≤ |x-y| := by
  have he := Real.add_one_le_exp ((-x/2)-(-y/2))
  have hf := Real.add_one_le_exp ((-y/2)-(-x/2))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at he hf
  have hu : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hv : Real.exp (-y/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hg (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : a*b ≤ |b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self b) ha).trans
      (mul_le_of_le_one_left (abs_nonneg _) hb)
  rw [abs_le]
  have hl := hg _ (x-y) (Real.exp_pos _).le hv
  have hr := hg _ (y-x) (Real.exp_pos _).le hu
  rw [abs_sub_comm y] at hr
  constructor <;> linarith [abs_nonneg (x-y)]

theorem density_close (hn : 0 < n) (hw : Polystochastic w) (ha : Regular a 2)
    (hc : cost w a ≤ δ) (he : halfError w a ≤ δ*n^2) : |density w - 1/2| ≤ δ := by
  obtain ⟨hl,hu⟩ := half_bounds hn hw ha
  have hp : 0 ≤ halfError w a := sum_nonneg fun _ _ => by split <;> positivity
  have hq : 0 ≤ halfError w a/(n:ℝ)^2 := by positivity
  have hr := div_le_self (cost_nonneg hw a) (by exact_mod_cast (show 1 ≤ n from hn) :
    (1:ℝ) ≤ n)
  have ht := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr he
  rw [abs_le]
  constructor <;> linarith

theorem reverse_value (hn : 0 < n) (hw : Polystochastic w) (ha : Regular a 2)
    (hc : cost w a ≤ δ) (he : |density w - 1/2| ≤ δ)
    (hv : |value w - multiplier w * (Fintype.card G/(n:ℝ)) * law w a ∅| ≤ ε) :
    |value w - Real.exp (-(1:ℝ)/4)/2| ≤ ε+2*δ := by
  have ht : Fintype.card G/(n:ℝ) = 1/2 := by
    have hh : (n:ℝ) = 2*Fintype.card G := by exact_mod_cast ha.order (by decide)
    apply (div_eq_iff (by positivity)).mpr
    linarith
  rw [ht] at hv
  have hh : |multiplier w - Real.exp (-(1:ℝ)/4)| ≤ δ := by
    rw [multiplier,if_pos rfl,show -(1:ℝ)/4 = -(1/2)/2 by ring]
    exact (exp_half_difference hw.density_nonneg (by norm_num)).trans he
  have hp := law_empty (by decide) hn hw a (balance_double ha)
  obtain ⟨hp',hu⟩ := multiplier_range hw (by decide) hn
  have hx : |multiplier w * (law w a ∅ - 1)| ≤ 2*δ := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ multiplier w)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hp.trans (by linarith))
  rw [abs_le] at hv hh hx ⊢
  constructor <;> linarith

def ReverseStability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights 3 n, Polystochastic w → CloseToHalf w δ →
      |value w - Real.exp (-(1:ℝ)/4)/2| ≤ ε

theorem reverse_stability (hf : StationaryFormula 3) : ReverseStability := by
  intro ε he
  let η := ε/8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hs⟩ := fine_formula (by decide) hf
  obtain ⟨K,hK,N,hN,h⟩ := hs η hη
  obtain ⟨ρ,hρ,hr⟩ := local_estimate (by decide : 3 ≤ 3) (C*2) (by linarith) η hη
  obtain ⟨B,hB,hb⟩ := hr 0
  let δ := min η (min ρ 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ η := min_le_left _ _
  have hd₂ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let R := max K 2
  obtain ⟨N₁,h₁⟩ := exists_nat_gt (4*C)
  obtain ⟨N₂,h₂⟩ := exists_nat_gt (C*(1+R)^2/η)
  refine ⟨δ,hd,N+B+N₁+N₂,by omega,?_⟩
  rintro n hn w hw ⟨G,_,a,ha,hl,heq⟩
  have hn' : 0 < n := by omega
  have hn₁ : 4*C < n := h₁.trans_le (Nat.cast_le.mpr (by omega))
  have hn₂ : C*(1+R)^2 ≤ η*n := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (h₂.le.trans (Nat.cast_le.mpr (by omega)))
  have ha' : Regular a 2 := ha
  let _ := ha'.finite (by decide) (by decide)
  let _ := Fintype.ofFinite G
  have hc : cost w a ≤ δ := by
    rw [cost,leakage_eq,show 3-2=1 by rfl,pow_one]
    exact (div_le_iff₀ (by positivity)).mpr hl
  have he' := density_close hn' hw ha' hc heq
  obtain ⟨A,hA,hv⟩ := h n (by omega) w hw
  obtain ⟨p,hp,hp',hp''⟩ := round_regular (by decide) hn' hw hA hn₁ ha' (hc.trans hd₃)
  let T := univ.image p
  have ht : T ⊆ keep w A R := image_subset_iff.mpr fun χ _ =>
    keep_mono _ _ (le_max_right _ _) (hp' χ)
  have hs : Approximation w (keep w A R) η := hv _
    (keep_mono _ _ (le_max_left _ _)) (filter_subset _ _)
  have hcard : (T.card:ℝ) = n/2 := by
    rw [show T = univ.image p from rfl,card_image_of_injective _ hp,card_univ,AddChar.card_eq]
    have hq : (n:ℝ) = 2*Fintype.card G := by exact_mod_cast ha'.order (by decide)
    linarith
  have hdiff : ((keep w A R).card:ℝ) - T.card ≤ (2*η)*n := by
    have hh := hA.count R (le_trans hK.le (le_max_left _ _))
    rw [capacity,if_pos rfl] at hh
    have hdens := mul_le_mul_of_nonneg_right ((abs_le.mp he').2.trans hd₁)
      (Nat.cast_nonneg n : (0:ℝ) ≤ _)
    linarith
  have happrox := discard_small (by decide) hn' hw hA ht (filter_subset _ _) hs hdiff
  unfold Approximation T at happrox
  rw [sum_image hp.injOn] at happrox
  have hrate (v : Coord 3 n) (_ : v ∉ (∅ : Finset _)) : rate w a v ≤ ρ := by
    have hu := single_le_sum (s:=univ) (f:=fun t => rate w a (v.1,t))
      (fun t _ => rate_nonneg hw a _) (mem_univ v.2)
    rw [rate_part (by decide) hn'] at hu
    exact hu.trans (hc.trans hd₂)
  have hx (χ : AddChar G ℂ) := hb n (by omega) w hw G a ∅
    (hc.trans (by linarith)) (by simp) hrate _ χ
    (hA.frame _ (mem_filter.mp (hp' χ)).1) (hp'' χ)
  have hy := law_transfer (by decide) hn' hw a ∅ p happrox hx
  have hq : (Fintype.card G:ℝ)/n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    have hq' : (n:ℝ) = 2*Fintype.card G := by exact_mod_cast ha'.order (by decide)
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card G)]
  refine (reverse_value hn' hw ha' hc he' hy).trans ?_
  have hε : 8*η = ε := by unfold η; ring
  linarith [mul_le_of_le_one_left hη.le hq]

end

end ArrayPermanents.Extrema
