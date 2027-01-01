module

public import PlexMaximum.Recovery.Scale
public import PerfectCovers.Groups.Incidences
public import PerfectCovers.Groups.Defects

@[expose] public section

/-! Incidence bounds and the conversion from absolute error to strict loss. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open PerfectCovers (Isotope editSet editDistance)
open scoped Classical

noncomputable section

variable {n r : ℕ}

def throughOne (L : Square n) (r : ℕ) (u : Cell n) : ℕ :=
  ((plexes L r (r*n)).filter fun S => u ∈ S).card

def throughTwo (L : Square n) (r : ℕ) (u v : Cell n) : ℕ :=
  ((plexes L r (r*n)).filter fun S => u ∈ S ∧ v ∈ S).card

def PairBound (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
    ∀ x y, x ≠ y → (throughTwo L r x y : ℝ) ≤ C / (n:ℝ)^2 * top n r

def AbsoluteCost (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n,
    IsLatin L → Admissible r A →
      |(full L r : ℝ) - (full A r : ℝ) * (1 - (r:ℝ) * editDistance L A / n)| ≤
        C * ((editDistance L A : ℝ) / n)^2 * top n r

theorem lower_estimate (h : Sharp r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible r A →
      top n r ≤ 2 * (full A r:ℝ) := by
  obtain ⟨N,hN,he⟩ := h (1/2) (by norm_num)
  refine ⟨N,hN,?_⟩
  intro n hn A ha
  have hh := (neg_le_abs _).trans (he n hn A ha)
  linarith

theorem relative_cost (hs : Sharp r) (hc : AbsoluteCost r) : EditCost r := by
  obtain ⟨K,hK,N,hN,h⟩ := hc
  obtain ⟨M,hM,h'⟩ := lower_estimate hs
  refine ⟨2*K,by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA
  have he := h n (by omega) L A hL hA
  refine he.trans ((mul_le_mul_of_nonneg_left (h' n (by omega) A hA)
    (show 0 ≤ K * ((editDistance L A:ℝ)/n)^2 by positivity)).trans_eq ?_)
  ring

theorem strict_of_cost (hr : 1 ≤ r) (hs : Sharp r) (hc : EditCost r) : StrictLoss r := by
  obtain ⟨K,hK,N,hN,h⟩ := hc
  obtain ⟨M,hM,h'⟩ := lower_estimate hs
  refine ⟨1/(2*K),by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA hp he
  have hn' : 0 < n := by omega
  have hpos : 0 < (full A r:ℝ) := by
    linarith only [top_pos hn' hr,h' n (by omega) A hA]
  let x := (editDistance L A:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1/(2*K) := (div_le_iff₀ (by positivity)).mpr he
  have hmul := (le_div_iff₀ (by positivity)).mp hu
  have hk : K * x ≤ 1/2 := by linarith
  have hq : K * x^2 * full A r ≤ x * (full A r:ℝ) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hk (mul_pos hx hpos).le]
  have hx' : (full L r:ℝ) - full A r * (1-(r:ℝ)*x) ≤ K * x^2 * full A r := by
    have hh := (le_abs_self _).trans (h n (by omega) L A hL hA)
    rw [mul_div_assoc] at hh
    exact hh
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact Nat.cast_lt.mp (show (full L r:ℝ) < full A r by
    linarith only [hx',hq,mul_pos hx hpos,
      mul_le_mul_of_nonneg_right hr' (mul_pos hx hpos).le])

theorem assemble (hr : 1 ≤ r) (hs : Sharp r) (hp : PairBound r)
    (hb : PairBound r → EditBound r) (hc : PairBound r → AbsoluteCost r) :
    EditBound r ∧ EditCost r ∧ StrictLoss r := by
  have he := relative_cost hs (hc hp)
  exact ⟨hb hp,he,strict_of_cost hr hs he⟩

end

end PlexMaximum.Edits

