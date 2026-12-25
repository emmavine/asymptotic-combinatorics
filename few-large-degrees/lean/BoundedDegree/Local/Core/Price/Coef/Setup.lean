module

public import BoundedDegree.Local.Core.Price.Plan
public import BoundedDegree.Local.Core.Price.Coef.Gen2
public import BoundedDegree.Local.Core.Values.VCore

@[expose] public section

/-!
# The recentred integral as an exponential of items, and the formulas for its Taylor coefficients
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic)
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-- Adjacency bit, order in `t`, the two powers of `η`. -/
abbrev TT (L : ℕ) := Bool × Fin (L + 1) × Fin (L + 1) × Fin (L + 1)

abbrev It (N L : ℕ) := TT L × (Fin N × Fin N)

/-- The items: links, and marks. -/
abbrev Al (N L : ℕ) := It N L ⊕ Fin N

variable {L : ℕ}

def tk (τ : TT L) : ℕ := τ.2.1.val
def ta (τ : TT L) : ℕ := τ.2.2.1.val
def tb (τ : TT L) : ℕ := τ.2.2.2.val

def ex : Al N L → Fin N → ℕ :=
  Sum.elim (fun i w => (if w = i.2.1 then ta i.1 else 0) + (if w = i.2.2 then tb i.1 else 0))
    fun u w => if w = u then 1 else 0

variable (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ)

def cf (m : Fin N → ℂ) (i : It N L) : ℂ :=
  if i.2.1 ∈ S ∨ i.2.2 ∈ S then 0
  else if i.1.1 = true then
    (if G.Adj i.2.1 i.2.2 then
      (if tk i.1 = 1 then (if ta i.1 = 1 ∧ tb i.1 = 1 then 1 / (2 * (j : ℂ)) else 0)
      else if 2 ≤ tk i.1 ∧ ta i.1 ≤ tk i.1 ∧ tb i.1 ≤ tk i.1 then
        (-1) ^ (tk i.1 + 1) * ((tk i.1).choose (ta i.1) : ℂ) * ((tk i.1).choose (tb i.1) : ℂ)
          * m i.2.1 ^ (tk i.1 - ta i.1) * m i.2.2 ^ (tk i.1 - tb i.1)
          / (2 * (tk i.1 : ℂ) * (j : ℂ) ^ tk i.1)
      else 0)
    else 0)
  else (if tk i.1 = 1 ∧ ta i.1 = 1 ∧ tb i.1 = 1 then -(1 / (2 * (N : ℂ))) else 0)

/-- The weights at time `t`, with the linear term `h`. -/
def Wt (m : Fin N → ℂ) (t : ℂ) (h : Fin N → ℂ) : Al N L → ℂ :=
  Sum.elim (fun i => cf G S j m i * t ^ tk i.1) h

lemma cf_tk0 (m : Fin N → ℂ) (i : It N L) (h : tk i.1 = 0) : cf G S j m i = 0 := by
  unfold cf
  rw [h]
  simp

variable {Δ : ℕ} (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

/-- The site system of the family `d`. -/
def sys (L : ℕ) : Sys N (Al N L) where
  σ := site S j a x d
  η v φ := obs S j a v φ - mV S j a x d v
  e := ex
  cσ v := by
    unfold site
    exact ((b.dcont hd v).mul (continuous_const.mul (b.ocont v)).cexp).div_const _
  cη v := (b.ocont v).sub continuous_const
  one v := by
    unfold site
    rw [integral_div]
    exact div_self (b.psi_ne x1 hx hd v)
  cen v := by
    have cs : Continuous (site S j a x d v) := by
      unfold site
      exact ((b.dcont hd v).mul (continuous_const.mul (b.ocont v)).cexp).div_const _
    have h1 : ∫ φ, site S j a x d v φ ∂arc = 1 := by
      unfold site
      rw [integral_div]
      exact div_self (b.psi_ne x1 hx hd v)
    simp only [mul_sub]
    rw [integral_sub (b.int (fun φ => site S j a x d v φ * obs S j a v φ) (cs.mul (b.ocont v)))
      (b.int (fun φ => site S j a x d v φ * mV S j a x d v) (cs.mul continuous_const)),
      integral_mul_const, h1, one_mul, mV, sub_self]

/-- The exponent carried by the links. -/
def Xl (m : Fin N → ℂ) (s : Sys N (Al N L)) (t : ℂ) (φ : Fin N → ℝ) : ℂ :=
  ∑ i : It N L, cf G S j m i * t ^ tk i.1 * s.obs (Sum.inl i) φ

lemma obs_inl (s : Sys N (Al N L)) (he : s.e = ex) (i : It N L) (φ : Fin N → ℝ) :
    s.obs (Sum.inl i) φ = s.η i.2.1 (φ i.2.1) ^ ta i.1 * s.η i.2.2 (φ i.2.2) ^ tb i.1 := by
  unfold Sys.obs
  rw [he]
  simp only [ex, Sum.elim_inl, pow_add, prod_mul_distrib]
  congr 1
  · rw [prod_eq_single i.2.1 (fun w _ hw => by rw [if_neg hw, pow_zero]) (by simp), if_pos rfl]
  · rw [prod_eq_single i.2.2 (fun w _ hw => by rw [if_neg hw, pow_zero]) (by simp), if_pos rfl]

lemma obs_inr (s : Sys N (Al N L)) (he : s.e = ex) (u : Fin N) (φ : Fin N → ℝ) :
    s.obs (Sum.inr u) φ = s.η u (φ u) := by
  unfold Sys.obs
  rw [he]
  simp only [ex, Sum.elim_inr]
  rw [prod_eq_single u (fun w _ hw => by rw [if_neg hw, pow_zero]) (by simp), if_pos rfl, pow_one]

lemma sum_W (s : Sys N (Al N L)) (he : s.e = ex) (m : Fin N → ℂ) (t : ℂ) (h : Fin N → ℂ)
    (φ : Fin N → ℝ) :
    ∑ i, Wt G S j m t h i * s.obs i φ = Xl G S j m s t φ + ∑ u, h u * s.η u (φ u) := by
  rw [Fintype.sum_sum_type]
  congr 1
  exact sum_congr rfl fun u _ => by rw [obs_inr s he]; rfl

lemma EE_W (s : Sys N (Al N L)) (he : s.e = ex) (m : Fin N → ℂ) (t : ℂ) (h : Fin N → ℂ) :
    s.EE (Wt G S j m t h) 1
      = ∫ φ, s.P φ * cexp (Xl G S j m s t φ + ∑ u, h u * s.η u (φ u))
          ∂(Measure.pi fun _ => arc) := by
  unfold Sys.EE
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  rw [one_mul, sum_W G S j s he]

/-- The binomial expansion of the adjacency items. -/
lemma sum_binom (L : ℕ) (k : ℕ) (hk : k ≤ L) (p q m n : ℂ) :
    ∑ α : Fin (L + 1), ∑ β : Fin (L + 1), (if α.val ≤ k ∧ β.val ≤ k then
        (k.choose α.val : ℂ) * (k.choose β.val : ℂ) * m ^ (k - α.val) * n ^ (k - β.val)
          * p ^ α.val * q ^ β.val else 0)
      = ((p + m) * (q + n)) ^ k := by
  have one : ∀ p m : ℂ, ∑ α : Fin (L + 1),
      (if α.val ≤ k then (k.choose α.val : ℂ) * m ^ (k - α.val) * p ^ α.val else 0)
        = (p + m) ^ k := by
    intro p m
    rw [Fin.sum_univ_eq_sum_range
      (fun α => if α ≤ k then (k.choose α : ℂ) * m ^ (k - α) * p ^ α else 0), add_pow]
    rw [← sum_filter]
    have : (range (L + 1)).filter (fun α => α ≤ k) = range (k + 1) := by
      ext α
      simp only [mem_filter, mem_range]
      omega
    rw [this]
    exact sum_congr rfl fun α _ => by ring
  rw [mul_pow, ← one p m, ← one q n, sum_mul_sum]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  by_cases h1 : α.val ≤ k <;> by_cases h2 : β.val ≤ k <;> simp [h1, h2]
  ring

/-- All the items of one ordered pair. -/
lemma pair_sum (hL : 1 ≤ L) (m : Fin N → ℂ) (t : ℂ) (u v : Fin N) (hu : u ∉ S) (hv : v ∉ S)
    (p q : ℂ) :
    ∑ τ : TT L, cf G S j m (τ, (u, v)) * t ^ tk τ * (p ^ ta τ * q ^ tb τ)
      = (if G.Adj u v then t * p * q / (2 * j)
          + (logTaylor (L + 1) (t * (p + m u) * (q + m v) / j) - t * (p + m u) * (q + m v) / j) / 2
        else 0) - t * p * q / (2 * N) := by
  have hn : ¬(u ∈ S ∨ v ∈ S) := by tauto
  set y : ℂ := t * (p + m u) * (q + m v) / j with hy
  have h1 : (1 : ℕ) < L + 1 := by omega
  have one : ∀ (c : ℂ), ∑ k : Fin (L + 1), ∑ α : Fin (L + 1), ∑ β : Fin (L + 1),
      (if k.val = 1 ∧ α.val = 1 ∧ β.val = 1 then c * t ^ k.val * (p ^ α.val * q ^ β.val) else 0)
        = c * t * p * q := by
    intro c
    rw [sum_eq_single (⟨1, h1⟩ : Fin (L + 1)), sum_eq_single (⟨1, h1⟩ : Fin (L + 1)),
      sum_eq_single (⟨1, h1⟩ : Fin (L + 1))]
    · simp
      ring
    · exact fun k _ hk => if_neg fun h => hk (Fin.ext h.2.2)
    · simp
    · exact fun k _ hk => sum_eq_zero fun β _ => if_neg fun h => hk (Fin.ext h.2.1)
    · simp
    · exact fun k _ hk => sum_eq_zero fun α _ => sum_eq_zero fun β _ => if_neg fun h => hk (Fin.ext h.1)
    · simp
  have const : ∑ k : Fin (L + 1), ∑ α : Fin (L + 1), ∑ β : Fin (L + 1),
      cf G S j m ((false, k, α, β), (u, v)) * t ^ k.val * (p ^ α.val * q ^ β.val)
        = -(t * p * q / (2 * N)) := by
    have e : ∀ k α β : Fin (L + 1), cf G S j m ((false, k, α, β), (u, v)) * t ^ k.val
        * (p ^ α.val * q ^ β.val) = if k.val = 1 ∧ α.val = 1 ∧ β.val = 1
          then -(1 / (2 * (N : ℂ))) * t ^ k.val * (p ^ α.val * q ^ β.val) else 0 := by
      intro k α β
      unfold cf tk ta tb
      simp only [if_neg hn, Bool.false_eq_true, if_false]
      split_ifs <;> ring
    simp only [e]
    rw [one]
    ring
  have adj : ∑ k : Fin (L + 1), ∑ α : Fin (L + 1), ∑ β : Fin (L + 1),
      cf G S j m ((true, k, α, β), (u, v)) * t ^ k.val * (p ^ α.val * q ^ β.val)
        = if G.Adj u v then t * p * q / (2 * j) + (logTaylor (L + 1) y - y) / 2 else 0 := by
    split_ifs with hA
    swap
    · refine sum_eq_zero fun k _ => sum_eq_zero fun α _ => sum_eq_zero fun β _ => ?_
      unfold cf
      simp only [if_neg hn, if_true, if_neg hA, zero_mul]
    have e : ∀ k α β : Fin (L + 1), cf G S j m ((true, k, α, β), (u, v)) * t ^ k.val
        * (p ^ α.val * q ^ β.val)
        = (if k.val = 1 ∧ α.val = 1 ∧ β.val = 1
            then 1 / (2 * (j : ℂ)) * t ^ k.val * (p ^ α.val * q ^ β.val) else 0)
          + (if 2 ≤ k.val then (-1) ^ (k.val + 1) * t ^ k.val / (2 * (k.val : ℂ) * (j : ℂ) ^ k.val)
              * (if α.val ≤ k.val ∧ β.val ≤ k.val then
                (k.val.choose α.val : ℂ) * (k.val.choose β.val : ℂ) * m u ^ (k.val - α.val)
                  * m v ^ (k.val - β.val) * p ^ α.val * q ^ β.val else 0) else 0) := by
      intro k α β
      unfold cf tk ta tb
      simp only [if_neg hn, if_true, if_pos hA]
      by_cases hk1 : k.val = 1
      · have h2 : ¬2 ≤ k.val := by omega
        by_cases hab : α.val = 1 ∧ β.val = 1
        · simp only [hk1, hab.1, hab.2, and_self, if_true, if_neg (show ¬(2 ≤ 1) by omega), add_zero]
        · have e1 : ¬(k.val = 1 ∧ α.val = 1 ∧ β.val = 1) := fun h => hab h.2
          simp only [if_pos hk1, if_neg hab, if_neg e1, if_neg h2, add_zero, zero_mul]
      · have e1 : ¬(k.val = 1 ∧ α.val = 1 ∧ β.val = 1) := fun h => hk1 h.1
        simp only [if_neg hk1, if_neg e1, zero_add]
        by_cases h2 : 2 ≤ k.val
        · by_cases hab : α.val ≤ k.val ∧ β.val ≤ k.val
          · have e2 : 2 ≤ k.val ∧ α.val ≤ k.val ∧ β.val ≤ k.val := ⟨h2, hab⟩
            simp only [if_pos e2, if_pos h2, if_pos hab]; ring
          · have e2 : ¬(2 ≤ k.val ∧ α.val ≤ k.val ∧ β.val ≤ k.val) := fun h => hab h.2
            simp only [if_neg e2, if_pos h2, if_neg hab, mul_zero, zero_mul]
        · have e2 : ¬(2 ≤ k.val ∧ α.val ≤ k.val ∧ β.val ≤ k.val) := fun h => h2 h.1
          simp only [if_neg e2, if_neg h2, zero_mul]
    simp only [e, sum_add_distrib]
    rw [one]
    congr 1
    · ring
    have inner : ∀ k : Fin (L + 1), ∑ α : Fin (L + 1), ∑ β : Fin (L + 1),
        (if 2 ≤ k.val then (-1) ^ (k.val + 1) * t ^ k.val / (2 * (k.val : ℂ) * (j : ℂ) ^ k.val)
          * (if α.val ≤ k.val ∧ β.val ≤ k.val then
            (k.val.choose α.val : ℂ) * (k.val.choose β.val : ℂ) * m u ^ (k.val - α.val)
              * m v ^ (k.val - β.val) * p ^ α.val * q ^ β.val else 0) else 0)
          = if 2 ≤ k.val then ((-1) ^ (k.val + 1) * y ^ k.val / k.val) / 2 else 0 := by
      intro k
      split_ifs with h2
      swap
      · simp
      simp only [← mul_sum]
      rw [sum_binom L k.val (Nat.lt_succ_iff.1 k.isLt), hy, div_pow, mul_pow, mul_pow, mul_pow]
      ring
    rw [sum_congr rfl fun k _ => inner k, Fin.sum_univ_eq_sum_range
      (fun k => if 2 ≤ k then ((-1 : ℂ) ^ (k + 1) * y ^ k / k) / 2 else 0)]
    have split : ∀ k ∈ range (L + 1), (if 2 ≤ k then ((-1 : ℂ) ^ (k + 1) * y ^ k / k) / 2 else 0)
        = ((-1) ^ (k + 1) * y ^ k / k) / 2 - (if k = 1 then y / 2 else 0) := by
      intro k _
      match k with
      | 0 => simp
      | 1 => simp
      | (k + 2) => simp
    rw [sum_congr rfl split, sum_sub_distrib, sum_ite_eq' (range (L + 1)) 1,
      if_pos (mem_range.2 h1), logTaylor, ← sum_div]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  unfold tk ta tb
  simp only
  rw [adj, const]
  ring

end

end BoundedDegree.Local.Core.Coef
