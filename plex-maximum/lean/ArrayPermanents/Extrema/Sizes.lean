module

public import ArrayPermanents.Extrema.Rigidity

@[expose] public section

/-! Choice of the exceptional set and simultaneous estimates for its size. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

open Filter Topology

theorem choose_stars (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : cost w a ≤ D) {ρ : ℝ} (hρ : 0 < ρ) (hb : d*D/ρ ≤ B) :
    ∃ E : Finset (Coord d n), E.card ≤ B ∧ ∀ p ∉ E, rate w a p ≤ ρ := by
  let E := univ.filter (fun p => ρ < rate w a p)
  refine ⟨E,?_,fun p hp => le_of_not_gt fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have he : (E.card:ℝ)*ρ ≤ d*D := calc
    _ = ∑ _p ∈ E, ρ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ E, rate w a p := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
    _ ≤ ∑ p, rate w a p := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun p _ _ => rate_nonneg hw a p)
    _ ≤ _ := by
      rw [rate_total (by omega) hn]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
  exact_mod_cast ((le_div_iff₀ hρ).mpr he).trans hb

structure Sizes (n B : ℕ) (D ε : ℝ) : Prop where
  size : 100 ≤ n
  norm : D/n ≤ ε
  slope : (6*D+D^2)/n ≤ ε
  vertices : (B:ℝ) / n ≤ ε
  pairs : (B:ℝ)*((B + 3 : ℝ)/n) ≤ ε
  marks : (1+(D+2*B))*(D+2*B)/n ≤ ε
  order : 4*(D+2*B) < (n:ℝ)

theorem sizes (B : ℕ) (D : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Sizes n B D ε := by
  have small (a : ℝ) : ∀ᶠ n : ℕ in atTop, a/(n:ℝ) ≤ ε :=
    ((tendsto_const_nhds (x:=a)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds he)
  have hh : ∀ᶠ n : ℕ in atTop, Sizes n B D ε := by
    filter_upwards [eventually_ge_atTop 100,small D,small (6*D+D^2),small B,
      small (B*(B+3)),small ((1+(D+2*B))*(D+2*B)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*(D+2*B)))]
      with n hn hl hs ht hr hb hp
    exact ⟨hn,hl,hs,ht,by rw [← mul_div_assoc]; exact hr,hb,hp⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  exact ⟨max 1 N,le_max_left _ _,fun n hn => hN n (le_of_max_le_right hn)⟩

theorem Sizes.control (s : Sizes n B D ε) (hd : 3 ≤ d) (hw : Polystochastic w)
    (ha : NearlyRegular a m D) (hD : 1 ≤ D) (he : 0 < ε) (he' : ε ≤ 1/10000)
    (hE : E.card ≤ B) (ho : ∀ p ∉ E, rate w a p ≤ 1/200) :
    Control w a E m D ε := by
  have hb : (E.card:ℝ) ≤ B := by exact_mod_cast hE
  have hh : D+2*E.card ≤ D+2*B := by linarith
  refine ⟨hd,s.size,hw,ha,ho,he,he',?_,?_,?_,by linarith [s.order]⟩
  · exact (div_le_div_of_nonneg_right hb (by positivity)).trans s.vertices
  · exact (mul_le_mul hb (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (by positivity) (by positivity)).trans s.pairs
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) hh (by positivity) (by positivity)) (by positivity)).trans s.marks

end

end ArrayPermanents.Extrema
