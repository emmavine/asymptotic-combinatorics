module

public import PerfectCovers.Binary.Latin
public import PerfectCovers.Binary.Signs
public import PerfectCovers.Binary.Stationary

@[expose] public section

/-! Conditional means of all character phases in the three possible orientations. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n q : ℕ}

theorem neg_step (S : Finset (ZMod q)) (s : ZMod q) : -step S s = step S s := by
  rw [step]
  split <;> simp [neg_bit]

variable (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) (χ : AddChar (Layer q) ℂ)

def localPhase (i : Fin 3) (x y : Fin n) : ℂ :=
  χ (step S (shift i (a x).1 (a y).1))

theorem support_phase (i : Fin 3) (t : Box n) (ht : raw (graph (square a S)) t ≠ 0) :
    boxProd (Groups.phase a a a χ) t =
      χ (step S (shift i (a (t i)).1 (a (t (i+1))).1)) := by
  have he : square a S (t 0) (t 1) = t 2 := by
    by_contra hh
    simp [raw,graph,hh] at ht
  rw [shift_support a S i t he,boxProd,Fin.prod_univ_three]
  change χ (a (t 0)) * χ (a (t 1)) * χ (-a (t 2)) = _
  rw [← χ.map_add_eq_mul,← χ.map_add_eq_mul,← he,square_label]
  congr 1
  rw [neg_add,neg_step]
  abel

theorem local_on_graph (i : Fin 3) (x y z : Fin n)
    (ht : wheel (graph (square a S)) i x y z ≠ 0) :
    boxProd (Groups.phase a a a χ) (put i x y z) = localPhase a S χ i x y := by
  rw [support_phase a S χ i (put i x y z) ht,put_first,put_second]
  rfl

variable [NeZero q]

theorem layer_size (a : Fin n ≃ Layer q) : n = q * 2 := by
  have he := Fintype.card_congr a
  rwa [Fintype.card_fin,Fintype.card_prod,ZMod.card,ZMod.card] at he

theorem sum_shifts (ho : Odd q) (i : Fin 3) (x : Fin n) (f : ZMod q → ℂ) :
    ∑ y, f (shift i (a x).1 (a y).1) = 2 * ∑ s, f s := by
  let e := Equiv.ofBijective _ (shift_bijective ho i (a x).1)
  calc
    _ = ∑ t : Layer q, f (e t.1) := a.sum_comp (fun t => f (e t.1))
    _ = ∑ _b : ZMod 2, ∑ s, f (e s) := by rw [Fintype.sum_prod_type,sum_comm]
    _ = _ := by rw [e.sum_comp f,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat]

theorem sum_step :
    ∑ s, χ (step S s) = q + S.card * (χ (bit q) - 1) := by
  have hh (s : ZMod q) : χ (step S s) = 1 + (if s ∈ S then χ (bit q) - 1 else 0) := by
    rw [step]
    split <;> simp
  simp only [hh,sum_add_distrib,← sum_filter]
  simp [ZMod.card]
  ring

theorem mean_phase (hn : 0 < n) (ho : Odd q) (i : Fin 3) (x : Fin n) :
    ∑ y, localPhase a S χ i x y = n * (eigen n S.card χ : ℂ) := by
  have hcard : (n:ℂ) = q*2 := by exact_mod_cast layer_size a
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold localPhase
  rw [sum_shifts a ho i x (fun s => χ (step S s)),sum_step]
  rcases sign χ with h | h
  · simp [h,eigen,hcard]
    ring
  · have hh : χ (bit q) ≠ 1 := by rw [h]; norm_num
    rw [eigen,if_neg hh,h,level]
    push_cast
    rw [mul_sub (n:ℂ),mul_div_cancel₀ _ hn',hcard]
    ring

theorem stationary_character (hn : 0 < n) (ho : Odd q) {ε : ℝ} (hε : 0 < ε)
    (he : ε ≤ 1/2) (hd : 4 * (S.card:ℝ) / n ≤ ε) :
    Stationary (graph (square a S)) (Groups.direction (Groups.phase a a a χ)) (eigen n S.card χ) := by
  obtain ⟨hl,hu,_⟩ := eigen_bounds hε he hd χ
  exact stationary_of_means hn (graph_polystochastic (latin_law n q a S))
    (Groups.phase_norm a a a χ) hl hu (localPhase a S χ) (local_on_graph a S χ)
    (mean_phase a S χ hn ho)

end

end PerfectCovers.Binary
