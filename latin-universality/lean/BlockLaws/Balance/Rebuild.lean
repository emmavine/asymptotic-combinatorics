module

public import BlockLaws.Balance.Statement
public import BlockLaws.Core

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Comparison

variable {m x r : ℕ}

theorem arithmetic (hn : n = (i+1)*m) (hx : r*n^2 = (i+1)^3*x) :
    r*m*m = (i+1)*x := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (i+1)^2 by positivity)
  rw [hn] at hx
  calc
    _ = r*((i+1)*m)^2 := by ring
    _ = (i+1)^3*x := hx
    _ = _ := by ring

theorem complete_constant (z : Colour i) (hx : r*m*m = (i+1)*x) :
    complete ((r:ℤ)*m*m) (fun _ : Fin i => (x:ℤ)) z = x := by
  have hh : (r:ℤ)*m*m = ((i:ℤ)+1)*x := by exact_mod_cast hx
  cases z with
  | none =>
    simp [complete,hh]
    ring
  | some _ => rfl

theorem rebuild_constant (hx : r*m*m = (i+1)*x) :
    rebuild (fun _ : Fin 1 => (r:ℤ)) (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m) (fun _ => (x:ℤ)) = fun _ => (x:ℤ) := by
  funext b
  rcases b with ⟨d,a,b,c⟩
  simp only [rebuild,complete_constant _ hx]

theorem balanced_iff (hx : r*m*m = (i+1)*x) (T : Block 1 i i i → ℤ) :
    (∀ b, rebuild (fun _ : Fin 1 => (r:ℤ)) (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m) T b = (x:ℤ)) ↔ T = fun _ => (x:ℤ) := by
  constructor
  · intro h
    exact funext fun b => h (inject b)
  · rintro rfl
    exact fun _ => congrFun (rebuild_constant hx) _

theorem probability_eq (A : Array3 n 1) (h : Simple A r) (hx : r*m*m = (i+1)*x) :
    probability A i m x =
      point A (fun _ : Colour i => m) (fun _ : Colour i => m) (fun _ : Colour i => m)
        (fun _ => (x:ℤ)) := by
  rw [probability,law_eq h.1,point_eq]
  unfold fibre
  congr 1
  funext w
  exact propext (balanced_iff hx _)

theorem at_mean (hn : 0 < n) (he : n = (i+1)*m) (hx : r*n^2 = (i+1)^3*x) :
    deltaVec n (fun _ : Fin 1 => (r:ℤ)) (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m) (fun _ => (x:ℤ)) = 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : (m:ℝ)/n = 1/((i:ℝ)+1) := by
    rw [div_eq_div_iff hn'.ne' (by positivity),one_mul,mul_comm]
    exact_mod_cast he.symm
  have hq : (r:ℝ)*n^2 = ((i:ℝ)+1)^3*x := by exact_mod_cast hx
  ext b
  simp only [deltaVec,mean,prob,Pi.zero_apply,hp,Int.cast_natCast,hq]
  field_simp
  ring

theorem at_origin (A : Array3 n 1) (hn : 0 < n) (he : n = (i+1)*m)
    (hx : r*n^2 = (i+1)^3*x) :
    radiusSq A (fun _ => (r:ℤ)) (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m) (fun _ => (x:ℤ)) = 0 := by
  simp [radiusSq, at_mean hn he hx]

end
end BlockLaws.Balance
