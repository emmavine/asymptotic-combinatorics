module

public import SteinerMaxima.Profiles.Shift
public import SteinerMaxima.Geometry.Alphabet

@[expose] public section

/-! The complete character family, including the missing zero correction. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d p r : ℕ} {o : Bool} {x : Fin n → Fin r → ZMod p}

abbrev Dual (p r : ℕ) := AddChar (Fin r → ZMod p) ℂ

def offset (n : ℕ) (o : Bool) : ℝ := if o then 1/n else 0

def raw (x : Fin n → Fin r → ZMod p) (χ : Dual p r) (i : Fin n) : ℂ := χ (x i)

theorem raw_prod (x : Fin n → Fin r → ZMod p) (χ : Dual p r) (B : Finset (Fin n)) :
    ∏ i ∈ B, raw x χ i = χ (∑ i ∈ B, x i) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih => rw [prod_insert hi,sum_insert hi,χ.map_add_eq_mul,ih]; rfl

theorem raw_honest [NeZero p] (x : Fin n → Fin r → ZMod p) (χ : Dual p r) (d : ℕ) :
    Honest (blocks d x) (raw x χ) := by
  refine ⟨fun i => χ.norm_apply (x i),?_⟩
  intro B hB
  rw [raw_prod,(Geometry.block_iff.mp hB).2,χ.map_zero_eq_one]

theorem raw_all (hx : Coordinates o x) (hf : Family d p r n o) (hn : 10 ≤ n)
    (χ : Dual p r) : ∏ i, raw x χ i = 1 := by
  rw [raw_prod,hx.total hf hn,χ.map_zero_eq_one]

theorem raw_sum [NeZero p] (hx : Coordinates o x) (hn : 0 < n) {χ : Dual p r} (hχ : χ ≠ 0) :
    ∑ i, raw x χ i = -(n:ℂ)*offset n o := by
  have he : ∑ i, raw x χ i = ∑ t ∈ univ.image x, χ t := by rw [sum_image hx.1.injOn]; rfl
  have hz : ∑ t, χ t = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  rw [he]
  cases o with
  | false =>
    have hh : univ.image x = univ := by ext t; simp [hx.2]
    simp [hh,hz,offset]
  | true =>
    have hh : univ.image x = univ.erase 0 := by ext t; simp [hx.2]
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hh,sum_erase_eq_sub (mem_univ _),hz,χ.map_zero_eq_one]
    simp [offset,hne]

theorem raw_cross [NeZero p] (hx : Coordinates o x) (hn : 0 < n) {χ ψ : Dual p r}
    (hne : χ ≠ ψ) : ∑ i, conj (raw x χ i) * raw x ψ i = -(n:ℂ)*offset n o := by
  rw [← raw_sum hx hn (sub_ne_zero.mpr hne.symm)]
  apply sum_congr rfl
  intro i _
  rw [raw,raw,raw,AddChar.sub_apply,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,mul_comm]

theorem raw_pattern [NeZero p] (hf : Family d p r n o) (x : Fin n → Fin r → ZMod p)
    (χ : Dual p r) : Pattern (raw x χ) d (offset n o) := by
  have hh (i : Fin n) : raw x χ i ^ p = 1 := by
    rw [raw,← χ.map_nsmul_eq_pow,Geometry.exponent,χ.map_zero_eq_one]
  have hr (i : Fin n) : raw x χ i * conj (raw x χ i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,(raw_honest x χ d).1,one_pow,Complex.ofReal_one]
  have he (i : Fin n) : raw x χ i ≠ 0 := by
    intro hz
    have := hr i
    simp [hz] at this
  rcases hf with ⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,_,rfl⟩|⟨rfl,rfl,_,rfl⟩
  · apply Pattern.ternary
    intro i
    exact mul_left_cancel₀ (he i) (by rw [hr,← pow_succ',hh])
  · apply Pattern.projective hh
    intro i
    exact mul_left_cancel₀ (he i) (by rw [hr,← sq,hh])
  · apply Pattern.binary hh
    intro i
    exact mul_left_cancel₀ (he i) (by rw [hr,← sq,hh])

theorem dual_count [NeZero p] (hf : Family d p r n o) :
    n ≤ (univ.erase (0 : Dual p r)).card + 1 := by
  have hh : n ≤ Fintype.card (Fin r → ZMod p) := by
    rw [← Geometry.alphabet_card hf]
    exact card_le_univ _
  rw [card_erase_add_one (mem_univ _),card_univ,AddChar.card_eq]
  exact hh

end

end SteinerMaxima.Profiles
