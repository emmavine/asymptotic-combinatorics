module

public import PlexMaximum.Edits.Basic

@[expose] public section

/-! Counting visits to a set of cells and ordered pairs of such visits. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open PerfectCovers.Groups (weighted_visits ordered_pairs)
open scoped Classical

noncomputable section

variable {n r : ℕ} {L : Square n} {C : ℝ}

/-- The second cell can be any other member of the same plex. -/
theorem sum_throughTwo (L : Square n) (r : ℕ) (u : Cell n) :
    ∑ v ∈ univ.erase u, (throughTwo L r u v : ℝ) =
      (throughOne L r u : ℝ) * (((r*n:ℕ):ℝ)-1) := by
  let P := (plexes L r (r*n)).filter fun T => u ∈ T
  have hh (T) (ht : T ∈ P) :
      ∑ v ∈ univ.erase u, (if v ∈ T then (1:ℝ) else 0) = ((r*n:ℕ):ℝ)-1 := by
    obtain ⟨hs,hu⟩ := mem_filter.mp ht
    have he : univ.erase u ∩ T = T.erase u := by ext; simp
    rw [weighted_visits,he,mul_one,card_erase_of_mem hu,Nat.cast_sub (card_pos.mpr ⟨u,hu⟩),
      Nat.cast_one,(Upper.mem.mp hs).1]
  calc
    _ = ∑ v ∈ univ.erase u, ∑ T ∈ P, if v ∈ T then (1:ℝ) else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      simp [throughTwo,P,filter_filter]
    _ = _ := by
      rw [sum_comm,sum_congr rfl hh,sum_const,nsmul_eq_mul]
      rfl

theorem one_of_two (hr : 1 ≤ r) (hn : 2 ≤ n) (hC : 0 < C)
    (h : ∀ u v, u ≠ v → (throughTwo L r u v : ℝ) ≤ C / (n:ℝ)^2 * top n r)
    (u : Cell n) : (throughOne L r u : ℝ) ≤ (2*C)/n * top n r := by
  have ht := top_pos (by omega : 1 ≤ n) hr
  have ha : (throughOne L r u : ℝ) * (((r*n:ℕ):ℝ)-1) ≤ C * top n r := by
    calc
      _ = ∑ v ∈ univ.erase u, (throughTwo L r u v : ℝ) := (sum_throughTwo L r u).symm
      _ ≤ ∑ _v ∈ univ.erase u, C / (n:ℝ)^2 * top n r :=
        sum_le_sum fun v hv => h u v (mem_erase.mp hv).1.symm
      _ ≤ ∑ _v : Cell n, C / (n:ℝ)^2 * top n r :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card_univ,Cell,Fintype.card_prod,
          Fintype.card_fin,Nat.cast_mul]
        field_simp
  have hnr : (n:ℝ) + 2 ≤ 2 * ((r*n:ℕ):ℝ) := by
    have := Nat.le_mul_of_pos_left n hr
    exact_mod_cast (show n+2 ≤ 2*(r*n) by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [ha,mul_le_mul_of_nonneg_left hnr
    (show (0:ℝ) ≤ throughOne L r u by positivity)]

def hits (L : Square n) (r : ℕ) (D : Finset (Cell n)) : ℝ :=
  ∑ T ∈ plexes L r (r*n), if (D ∩ T).card = 0 then (0:ℝ) else 1

def visits (L : Square n) (r : ℕ) (D : Finset (Cell n)) : ℝ :=
  ∑ c ∈ D, (throughOne L r c : ℝ)

def pairs (L : Square n) (r : ℕ) (D : Finset (Cell n)) : ℝ :=
  ∑ c ∈ D, ∑ e ∈ D.erase c, (throughTwo L r c e : ℝ)

theorem visit_sum (L : Square n) (r : ℕ) (D : Finset (Cell n)) :
    visits L r D = ∑ T ∈ plexes L r (r*n), ((D ∩ T).card:ℝ) := by
  calc
    _ = ∑ c ∈ D, ∑ T ∈ plexes L r (r*n), if c ∈ T then (1:ℝ) else 0 := by
      exact sum_congr rfl fun c _ => by rw [← sum_filter]; simp [throughOne]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun T _ => by rw [weighted_visits,mul_one]

theorem pair_sum (L : Square n) (r : ℕ) (D : Finset (Cell n)) :
    pairs L r D = ∑ T ∈ plexes L r (r*n),
      ((D ∩ T).card:ℝ) * (((D ∩ T).card:ℝ) - 1) := by
  simp_rw [← ordered_pairs]
  rw [sum_comm (s := plexes L r (r*n))]
  unfold pairs
  refine sum_congr rfl ?_
  intro c hc
  rw [sum_comm (s := plexes L r (r*n))]
  exact sum_congr rfl fun e _ => by rw [← sum_filter]; simp [throughTwo]

theorem hits_nonneg (L : Square n) (r : ℕ) (D : Finset (Cell n)) : 0 ≤ hits L r D :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem hits_le (L : Square n) (r : ℕ) (D : Finset (Cell n)) : hits L r D ≤ visits L r D := by
  rw [visit_sum]
  refine sum_le_sum ?_
  intro T ht
  split
  · positivity
  · exact_mod_cast Nat.pos_of_ne_zero ‹_›

theorem visits_le (L : Square n) (r : ℕ) (D : Finset (Cell n)) :
    visits L r D ≤ hits L r D + pairs L r D := by
  rw [visit_sum,pair_sum,hits,← sum_add_distrib]
  refine sum_le_sum ?_
  intro T ht
  split
  · simp [‹(D ∩ T).card = 0›]
  · nlinarith [sq_nonneg (((D ∩ T).card:ℝ)-1)]

theorem hits_le_pairs (L : Square n) (r : ℕ) (D : Finset (Cell n))
    (h : ∀ T ∈ plexes L r (r*n), (D ∩ T).card ≠ 1) :
    hits L r D ≤ pairs L r D := by
  rw [pair_sum]
  refine sum_le_sum ?_
  intro T ht
  split
  · simp [‹(D ∩ T).card = 0›]
  · have hk : (2:ℝ) ≤ (D ∩ T).card := by
      exact_mod_cast (show 2 ≤ (D ∩ T).card from by have := h T ht; omega)
    nlinarith

theorem visits_bound (D : Finset (Cell n))
    (h : ∀ c, (throughOne L r c : ℝ) ≤ C / n * top n r) :
    visits L r D ≤ C * D.card / n * top n r := by
  calc
    _ ≤ ∑ _c ∈ D, C / n * top n r := sum_le_sum fun c _ => h c
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem pairs_bound (hr : 1 ≤ r) (hC : 0 < C) (hn : 0 < n) (D : Finset (Cell n))
    (h : ∀ c e, c ≠ e → (throughTwo L r c e : ℝ) ≤ C / (n:ℝ)^2 * top n r) :
    pairs L r D ≤ C * ((D.card:ℝ)/n)^2 * top n r := by
  have hp := top_pos hn hr
  calc
    _ ≤ ∑ _c ∈ D, (D.card:ℝ) * (C / (n:ℝ)^2 * top n r) := by
      refine sum_le_sum ?_
      intro c hc
      calc
        _ ≤ ∑ _e ∈ D.erase c, C / (n:ℝ)^2 * top n r :=
          sum_le_sum fun e he => h c e (mem_erase.mp he).1.symm
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end

end PlexMaximum.Edits

