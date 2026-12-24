module

public import DenseHost.Blocks.OneExpand

@[expose] public section

/-!
# `StepOne`, part 2: the series `c_j` and the polynomial `F(z) = ∑ c_j z^j = E_{zR} ∏ (1 + ξ_a)^k`
-/

namespace DenseHost.Blocks

open Finset Equiv OneFactorizations OneFactorizations.Common OneFactorizations.ClusterExpansion
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- The exponent vectors of degree at most `k` at every site. -/
def box (N k : ℕ) : Finset (Fin N → ℕ) := Fintype.piFinset fun _ => range (k + 1)

/-- The weight of an exponent vector in `∏ (1 + ξ_a)^k`. -/
def chs (k : ℕ) (p : Fin N → ℕ) : ℂ := ∏ a, (k.choose (p a) : ℂ)

/-- The homogeneous part of degree `2j`. -/
def cj (R : Fin N → Fin N → ℂ) (k j : ℕ) : ℂ := ∑ p ∈ (box N k).filter (fun p => sz p = 2 * j), chs k p * haf R p

lemma haf_odd (R : Fin N → Fin N → ℂ) {p : Fin N → ℕ} (h : sz p % 2 ≠ 0) : haf R p = 0 := by
  rw [haf, if_neg h]

lemma sz_le_of_box {p : Fin N → ℕ} (h : p ∈ box N k) : sz p ≤ N * k := by
  unfold sz
  refine (sum_le_sum fun a _ => Nat.le_of_lt_succ (mem_range.1 (Fintype.mem_piFinset.1 h a))).trans_eq ?_
  simp

/-- Grouping by the degree. -/
lemma sum_box_degree (R : Fin N → Fin N → ℂ) (f : ℕ → ℂ) :
    ∑ p ∈ box N k, chs k p * haf R p * f (sz p) = ∑ j ∈ range (N * k / 2 + 1), cj R k j * f (2 * j) := by
  have h : ∑ p ∈ box N k, chs k p * haf R p * f (sz p) =
      ∑ p ∈ (box N k).filter (fun p => sz p % 2 = 0), chs k p * haf R p * f (sz p) := by
    refine (sum_filter_of_ne fun p _ hp => ?_).symm
    by_contra h
    rw [haf_odd R h, mul_zero, zero_mul] at hp
    exact hp rfl
  have hm : ∀ p ∈ (box N k).filter (fun p => sz p % 2 = 0), sz p / 2 ∈ range (N * k / 2 + 1) := by
    intro p hp
    have := sz_le_of_box (mem_filter.1 hp).1
    exact mem_range.2 (by omega)
  rw [h, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j _ => ?_
  have e : ((box N k).filter fun p => sz p % 2 = 0).filter (fun p => sz p / 2 = j) =
      (box N k).filter fun p => sz p = 2 * j := by
    rw [filter_filter]
    exact filter_congr fun p _ => by omega
  rw [e, cj, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]

/-- The coefficients of `(1 + w)^k`. -/
def ck (k m : ℕ) : ℂ := (k.choose m : ℂ)

lemma E_ck (W : Fin N → Fin N → ℂ) : E W (fun _ => ck k) = ∑ p ∈ box N k, chs k p * haf W p := by
  unfold E chs ck
  refine tsum_eq_sum fun p hp => ?_
  rw [box, Fintype.mem_piFinset] at hp
  push Not at hp
  obtain ⟨a, ha⟩ := hp
  rw [mem_range, not_lt] at ha
  have h0 : (k.choose (p a) : ℂ) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [prod_eq_zero (mem_univ a) h0, zero_mul]

/-- `F(z) = ∑ c_j z^j`. -/
lemma E_ck_smul (R : Fin N → Fin N → ℂ) (z : ℂ) :
    E (fun a b => z * R a b) (fun _ => ck k) = ∑ j ∈ range (N * k / 2 + 1), cj R k j * z ^ j := by
  rw [E_ck]
  have h : ∀ p ∈ box N k, chs k p * haf (fun a b => z * R a b) p = chs k p * haf R p * z ^ (sz p / 2) := by
    intro p _
    rw [haf_smul]; ring
  rw [sum_congr rfl h, sum_box_degree R fun s => z ^ (s / 2)]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_div_cancel_left _ two_pos]

/-- The number of perfect matchings of the blow-up, when `A = g (J/N + R)`. -/
lemma card_pms_series (G : SimpleGraph (Fin N)) (hN : N ≠ 0) (R : Fin N → Fin N → ℂ)
    (hR : ∀ a b, R a b = R b a) (g : ℂ)
    (hA : ∀ a b, (if G.Adj a b then (1 : ℂ) else 0) = g / N + g * R a b) (hM : Even (N * k)) :
    ((pms (k := k) G fun _ => ()).card : ℂ) = (g / N) ^ (N * k / 2) *
      ∑ j ∈ range (N * k / 2 + 1), (N : ℂ) ^ j * ((N * k - 2 * j - 1).doubleFactorial : ℂ) * cj R k j := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hgR : ∀ a b, g * R a b = g * R b a := fun a b => by rw [hR]
  rw [card_pms_eq]
  simp only [hA]
  rw [mh_add (fun _ _ => g / N) (fun a b => g * R (site a) (site b)) (fun _ _ => rfl)
    (fun a b => hgR _ _)]
  -- the summand depends only on the numbers of points above the sites
  set φ : (Fin N → ℕ) → ℂ := fun p => (if Even (N * k - sz p) then
      (g / N) ^ ((N * k - sz p) / 2) * ((N * k - sz p - 1).doubleFactorial : ℂ) else 0) *
      haf (fun a b => g * R a b) p with hφ
  have h1 : ∀ T ∈ (univ : Finset (Fin (N * k))).powerset,
      mh (fun _ _ => g / N) (univ \ T) * mh (fun a b => g * R (site a) (site b)) T = φ (cnt site T) := by
    intro T _
    have hs : sz (cnt site T) = T.card := by
      unfold sz cnt
      exact (card_eq_sum_card_fiberwise (f := site) (s := T) (t := univ) fun _ _ => mem_univ _).symm
    rw [mh_const, mh_comp (fun a b => g * R a b) hgR site T, hφ]
    simp only [hs, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
  rw [sum_congr rfl h1, powerset_univ, sum_cnt]
  have h2 : ∀ p ∈ Fintype.piFinset (fun _ : Fin N => range (k + 1)),
      (∏ a, (k.choose (p a) : ℂ)) * φ p = chs k p * haf R p *
        ((if Even (N * k - sz p) then
          (g / N) ^ ((N * k - sz p) / 2) * ((N * k - sz p - 1).doubleFactorial : ℂ) else 0) *
          g ^ (sz p / 2)) := by
    intro p _
    rw [hφ]
    simp only [haf_smul, chs]
    ring
  rw [sum_congr rfl h2]
  change ∑ p ∈ box N k, _ = _
  rw [sum_box_degree R fun s => (if Even (N * k - s) then
    (g / N) ^ ((N * k - s) / 2) * ((N * k - s - 1).doubleFactorial : ℂ) else 0) * g ^ (s / 2), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨m, hm⟩ := hM
  have hj2 : 2 * j ≤ N * k := by omega
  have he : Even (N * k - 2 * j) := ⟨m - j, by omega⟩
  have e1 : (N * k - 2 * j) / 2 = m - j := by omega
  have e2 : N * k / 2 = m := by omega
  have hjm : j ≤ m := by omega
  rw [if_pos he, e1, Nat.mul_div_cancel_left _ two_pos, e2]
  have e3 : (g / N) ^ m = (g / N) ^ (m - j) * g ^ j / (N : ℂ) ^ j := by
    rw [eq_div_iff (pow_ne_zero _ hNc)]
    calc (g / N) ^ m * (N : ℂ) ^ j = (g / N) ^ (m - j) * ((g / N) ^ j * (N : ℂ) ^ j) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
      _ = _ := by rw [← mul_pow, div_mul_cancel₀ _ hNc]
  rw [e3]
  field_simp

end

end DenseHost.Blocks
