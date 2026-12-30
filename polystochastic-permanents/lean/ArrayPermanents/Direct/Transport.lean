module

public import ArrayPermanents.Direct.Slots

@[expose] public section

/-! Transport for both homogeneous factors under one controller. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings

namespace Direct

variable {d n r : ℕ}

open Bundles Multi

theorem block_decomp (x : Point d n) :
    ‖writeVec x‖^2 = ∑ i, ‖writeVec (blocks x i)‖^2 := by
  simp only [norm_write_sq,energy,Fintype.sum_prod_type,blocks]

theorem block_le (x : Space (Coord d n)) (i : Fin d) :
    ‖writeVec (blocks (readVec x) i)‖ ≤ ‖x‖ := by
  have he := block_decomp (readVec x)
  rw [write_read] at he
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),he]
  exact single_le_sum (f := fun i => ‖writeVec (blocks (readVec x) i)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem linear_bound (hn : 0 < n) (v : Vec (Fin n)) :
    ‖Laws.linear v‖ ≤ ‖writeVec v‖ := by
  rw [← origin_herm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_write_sq]
  exact (NearTransversals.herm_bound _ _).trans_eq (by rw [Laws.center_energy hn,one_mul])

theorem telescope (x y : Space (Coord d n)) {R L : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (f : Bundle d n → ℂ)
    (hd : ∀ (i : Fin d) (v w : Bundle d n), (∀ j, j ≠ i → v j = w j) → (∀ j, j ≠ i → ‖writeVec (v j)‖ ≤ R) →
      v i - w i = blocks (readVec (x-y)) i → ‖f v - f w‖ ≤ L) :
    ‖f (blocks (readVec x)) - f (blocks (readVec y))‖ ≤ d*L := by
  let z := fun (s : Finset (Fin d)) j =>
    if j ∈ s then blocks (readVec x) j else blocks (readVec y) j
  have he (s : Finset (Fin d)) :
      ‖f (z s) - f (blocks (readVec y))‖ ≤ (s.card:ℝ) * L := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have h₁ : ‖f (z (insert i s)) - f (z s)‖ ≤ L := by
        apply hd i
        · intro j hj
          simp [z,hj]
        · intro j _
          simp only [z]
          split
          · exact (block_le x _).trans hx
          · exact (block_le y _).trans hy
        · simp [z,hi]
          rfl
      rw [← sub_add_sub_cancel _ (f (z s)),card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((s.card : ℝ)*_)]
      exact (norm_add_le _ _).trans (add_le_add h₁ ih)
  simpa [z] using he univ

variable {w : Weights (r+2) n}

theorem main_move (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Transport (controller w) ((r+2 : ℕ) : ℝ) (r+2) (main w) := by
  intro x y R u hx hy hu hw
  rw [show r+2-1 = r+1 by omega,mul_assoc]
  apply telescope x y hx hy (L := u*R^(r+1)) (Laws.evaluate (relative w))
  intro i v z he hz hi
  rw [Laws.difference _ i _ _ he,hi]
  refine at_slot h hn hr _ i (x-y) hu ((norm_nonneg _).trans hx) ?_ ?_ hw
  · intro j hj
    rw [Function.update_of_ne hj]
    exact hz j hj
  · rw [Function.update_self]

theorem linear_move (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r)
    (x : Space (Coord (r+2) n)) (i : Fin (r+2)) {u : ℝ} (hu : 0 ≤ u)
    (hx : ‖x‖ ≤ u ∨ ‖controller w x x‖ ≤ u^2) :
    ‖Laws.linear (blocks (readVec x) i)‖ ≤ u := by
  have hp := (origin_winner h (by omega) hn (le_refl (0:ℝ))).peak (by omega) hn
  have he := hp.stationary i (blocks (readVec x) i)
  rw [origin_value h (by omega) hn,norm_one,Complex.ofReal_one,one_mul] at he
  change slot w (origin _ _) i (blocks (readVec x) i) =
    NearTransversals.herm (Laws.center n) _ at he
  rw [← origin_herm,← he]
  have hb : ‖slot w (origin _ _) i (blocks (readVec x) i)‖ ≤ u*(1:ℝ)^(r+1) := by
    refine at_slot h hn hr _ i x hu zero_le_one ?_ ?_ hx
    · intro j hj
      rw [Function.update_of_ne hj]
      exact (Laws.center_norm hn).le
    · rw [Function.update_self]
  simpa only [one_pow,mul_one] using hb

theorem free_move (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Transport (controller w) ((r+2 : ℕ) : ℝ) (r+2)
      (free (d:=r+2) (n:=n)) := by
  intro x y R u hx hy hu hw
  have hR := (norm_nonneg _).trans hx
  rw [show r+2-1 = r+1 by omega,mul_assoc]
  apply telescope x y hx hy (L := u*R^(r+1)) (fun v => ∏ i, Laws.linear (v i))
  intro i v z he hz hi
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => Laws.linear (z j))
    (mem_univ i)]
  have he' : (∏ j ∈ univ.erase i, Laws.linear (z j)) = ∏ j ∈ univ.erase i, Laws.linear (v j) :=
    prod_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  have hh : Laws.linear (v i) - Laws.linear (z i) =
      Laws.linear (blocks (readVec (x-y)) i) := by
    rw [← hi]
    simp only [Laws.linear,← sum_sub_distrib,← sub_div,Pi.sub_apply]
  rw [he',← sub_mul,hh,norm_mul,norm_prod]
  apply mul_le_mul (linear_move h hn hr _ i hu hw) _ (by positivity) hu
  refine (prod_le_prod₀ (s := univ.erase i) (g := fun _ => R) (fun _ _ => norm_nonneg _)
      (fun j hj => (linear_bound hn (v j)).trans (hz j (mem_erase.mp hj).1))).trans_eq ?_
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  congr 1

end Direct

end

end ArrayPermanents
