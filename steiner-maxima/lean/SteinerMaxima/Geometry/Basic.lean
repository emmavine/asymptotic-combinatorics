module

public import SteinerMaxima.Skeleton

@[expose] public section

/-! Divisibility and the sum of all the coordinates of a model. -/

namespace SteinerMaxima

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

theorem Family.bounds (hf : Family d p r n o) : 3 ≤ d ∧ d ≤ 4 := by
  rcases hf with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem Family.dvd (hf : Family d p r n o) (hn : 10 ≤ n) : d ∣ n := by
  rcases hf with ⟨rfl,rfl,h3,_⟩|⟨rfl,rfl,h2,hr,_⟩|⟨rfl,rfl,h4,_⟩
  · have hr : r ≠ 0 := by rintro rfl; simp at h3; omega
    rw [h3]
    exact dvd_pow_self 3 hr
  · obtain ⟨k,hk⟩ := hr
    rw [hk,← two_mul,pow_mul] at h2
    have hm (j : ℕ) : 4^j % 3 = 1 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    change n+1 = 4^k at h2
    have := hm k
    omega
  · have hr : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> norm_num at h4 <;> omega
    rw [h4]
    exact pow_dvd_pow 2 hr

theorem Geometry.exponent (z : Fin r → ZMod p) : p • z = 0 := by
  ext i
  simp [nsmul_eq_mul]

theorem Geometry.sum_ternary (r : ℕ) : ∑ x : Fin r → ZMod 3, x = 0 := by
  refine sum_ninvolution (fun x => -x) (fun _ => add_neg_cancel _) ?_ (fun _ => mem_univ _)
    (fun _ => neg_neg _)
  intro x hx he
  have hh : x + x = 0 := by simpa only [he] using neg_add_cancel x
  have hu := Geometry.exponent x
  change (2+1:ℕ) • x = 0 at hu
  rw [add_smul,two_nsmul,hh,zero_add,one_smul] at hu
  exact hx hu

theorem Geometry.sum_binary (hr : 2 ≤ r) : ∑ x : Fin r → ZMod 2, x = 0 := by
  ext i
  rw [Finset.sum_apply,Pi.zero_apply]
  obtain ⟨j,hj⟩ : ∃ j : Fin r, j ≠ i := by
    have hh : (univ.erase i).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega)
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,(mem_erase.mp hj).1⟩
  let v : Fin r → ZMod 2 := fun k => if k = j then 1 else 0
  have hv : v ≠ 0 := by
    intro he
    have hh := congrFun he j
    simp [v] at hh
  have hv' : v i = 0 := by simp [v,Ne.symm hj]
  have h2 (x : Fin r → ZMod 2) : x+x = 0 := by rw [← two_nsmul,Geometry.exponent]
  refine sum_ninvolution (fun x => x+v) ?_ ?_ (fun _ => mem_univ _) ?_
  · intro x
    rw [Pi.add_apply,hv',add_zero]
    exact congrFun (h2 x) i
  · intro x _ he
    exact hv (add_left_cancel (he.trans (add_zero x).symm))
  · intro x
    rw [add_assoc,h2,add_zero]

theorem Coordinates.sum_all [NeZero p] (hx : Coordinates o x) :
    ∑ i, x i = ∑ t : Fin r → ZMod p, t := by
  have hs : ∑ i, x i = ∑ t ∈ univ.image x, t := by rw [sum_image hx.1.injOn]
  rw [hs]
  cases o with
  | false =>
    have hh : univ.image x = univ := by ext t; simp [hx.2]
    rw [hh]
  | true =>
    have hh : univ.image x = univ.erase 0 := by ext t; simp [hx.2]
    rw [hh]
    simp

theorem Coordinates.total (hx : Coordinates o x) (hf : Family d p r n o) (hn : 10 ≤ n) :
    ∑ i, x i = 0 := by
  rcases hf with ⟨_,rfl,h3,_⟩|⟨_,rfl,h2,_⟩|⟨_,rfl,h4,_⟩
  · exact hx.sum_all.trans (Geometry.sum_ternary r)
  · refine hx.sum_all.trans (Geometry.sum_binary ?_)
    by_contra! h
    interval_cases r <;> norm_num at h2 <;> omega
  · refine hx.sum_all.trans (Geometry.sum_binary ?_)
    by_contra! h
    interval_cases r <;> norm_num at h4 <;> omega

end

end SteinerMaxima
