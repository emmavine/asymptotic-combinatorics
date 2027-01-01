module

public import PlexMaximum.Inputs
public import PerfectCovers.Groups.Stationary
public import LatinPlexes.Deficits.Flat

@[expose] public section

/-! A supported line projects to the unique cell of the Latin square. -/

namespace PlexMaximum.Copies

open NearTransversals PerfectCovers Finset
open LatinPlexes (copies base flat Supported)
open scoped Classical ComplexConjugate

noncomputable section

variable {n r : ℕ} {L : Square n} {T : Array3 (r*n)}

/-- Pullback in coordinates of mean square one. -/
def repeatBlock (r : ℕ) (u : Point n) : Point (r*n) :=
  fun p => u (p.1,base p.2)

/-- Pullback on the Euclidean spheres. -/
def inflate (r : ℕ) (u : Point n) : Point (r*n) :=
  Groups.direction (repeatBlock r (scaled u))

theorem base_surjective (n : ℕ) (hr : 0 < r) :
    Function.Surjective (base (n := n) (r := r)) := by
  intro x
  exact ⟨copies n r (⟨0,hr⟩,x),by simp [base]⟩

theorem repeat_sum {K : Type*} [CommSemiring K] (r : ℕ) (f : Fin n → K) :
    ∑ y : Fin (r*n), f (base y) = (r : K) * ∑ y, f y := by
  rw [← Equiv.sum_comp (copies n r),Fintype.sum_prod_type]
  simp [base,nsmul_eq_mul]

theorem repeat_prod {K : Type*} [CommMonoid K] (r : ℕ) (f : Fin n → K) :
    ∏ y : Fin (r*n), f (base y) = (∏ y, f y)^r := by
  rw [← Equiv.prod_comp (copies n r),Fintype.prod_prod_type]
  simp [base]

theorem support_wheel (hs : Supported L r T) (i : Fin 3) (x y z : Fin (r*n))
    (h : wheel T i x y z ≠ 0) : wheel (graph L) i (base x) (base y) (base z) = 1 := by
  have he (j : Fin 3) : put i (base x) (base y) (base z) j = base (put i x y z j) := by
    simp only [put,apply_ite base]
  rw [wheel,raw,graph,he,he,he]
  exact if_pos (of_not_not fun hne => h (hs.1 _ _ _ hne))

theorem line_value {f : Fin n → ℝ} (hn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    {j : Fin n} (hj : f j = 1) (g : Fin n → ℂ) :
    ∑ i, (f i : ℂ) * g i = g j := by
  have zero : ∑ i ∈ univ.erase j, f i = 0 := by
    have hh := sum_erase_add _ f (mem_univ j)
    linarith
  rw [sum_eq_single j, hj, Complex.ofReal_one, one_mul]
  · intro i hi hne
    have hf := (sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp zero i (mem_erase.mpr ⟨hne,hi⟩)
    simp [hf]
  · exact fun h => False.elim (h (mem_univ j))

theorem push_line (hL : IsLatin L) (ht : Polystochastic T) (hs : Supported L r T)
    (i : Fin 3) (x y : Fin (r*n)) (g : Fin n → ℂ) :
    ∑ z, (wheel T i x y z : ℂ) * g (base z) =
    ∑ z, (wheel (graph L) i (base x) (base y) z : ℂ) * g z := by
  let c := ∑ z, (wheel (graph L) i (base x) (base y) z : ℂ) * g z
  have hw := (graph_polystochastic hL).wheel i
  calc
    _ = ∑ z, (wheel T i x y z : ℂ) * c := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : wheel T i x y z = 0
      · simp [hz]
      have he : c = g (base z) :=
        line_value (hw.nonneg _ _) (hw.symbol _ _) (support_wheel hs i x y z hz) g
      rw [he]
    _ = c := by rw [← sum_mul,← Complex.ofReal_sum,(ht.wheel i).symbol,Complex.ofReal_one,one_mul]

/-- Every stationary equation on a copied letter is the corresponding base equation,
multiplied by the number of copies. -/
theorem contract_repeat (hL : IsLatin L) (ht : Polystochastic T) (hs : Supported L r T)
    (a : Point n) (i : Fin 3) (x : Fin (r*n)) :
    contract T (repeatBlock r a) i x = (r:ℂ) * contract (graph L) a i (base x) := by
  let f (y : Fin n) := ∑ z, (wheel (graph L) i (base x) y z : ℂ) * a (i+1,y) * a (i+2,z)
  change _ = (r:ℂ) * ∑ y, f y
  rw [← repeat_sum]
  unfold contract
  refine sum_congr rfl fun y _ => ?_
  simpa only [repeatBlock,f,mul_assoc] using
    push_line hL ht hs i x y (fun z => a (i+1,base y) * a (i+2,z))

end

end PlexMaximum.Copies
