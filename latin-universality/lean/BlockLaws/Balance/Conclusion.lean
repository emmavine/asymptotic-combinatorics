module

public import BlockLaws.Balance.Halves
public import BlockLaws.Balance.Correction
public import BlockLaws.Enumeration.Conclusion

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


/-- The factor counts triples of labelled partitions of the three axes. -/
def choices (n i m : ℕ) : ℝ :=
  ((n.factorial:ℝ) / (m.factorial:ℝ) ^ (i+1)) ^ 3

def number (A : Array3 n 1) (i m x : ℕ) : ℕ :=
  (Enumeration.triples A (fun _ : Colour i => m) (fun _ : Colour i => m)
    (fun _ : Colour i => m) (fun T => ∀ b, T b = (x:ℤ))).card

def EnumerationBound : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → r*n^2 = (i+1)^3*x →
      ∀ A : Array3 n 1, Simple A r →
        let M := mainTerm n i r * choices n i m
        0 < number A i m x ∧ |(number A i m x:ℝ) - M| ≤ C / scale n ^ 21 * M

theorem number_eq (A : Array3 n 1) {m : ℕ} (he : n = (i+1)*m) (x : ℕ) :
    (number A i m x : ℝ) = probability A i m x * choices n i m :=
  Enumeration.balanced_card A he (x:ℤ)

theorem enumeration : EnumerationBound := by
  intro r hr
  obtain ⟨C,hC,N,hN,hU⟩ := balanced r hr
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i m x hi he hp hx A ha
  obtain ⟨hpos,hb⟩ := hU n hn i m x hi he hp hx A ha
  have hc : 0 < choices n i m := by
    have hn0 := Nat.factorial_pos n
    have hm0 := Nat.factorial_pos m
    unfold choices
    positivity
  dsimp only
  constructor
  · have hh : (0:ℝ) < number A i m x := by rw [number_eq A he]; exact mul_pos hpos hc
    exact_mod_cast hh
  · rw [number_eq A he,← sub_mul,abs_mul,abs_of_pos hc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hc.le

/-- A nonempty growing sequence satisfying every arithmetic and size condition. -/
theorem witnesses (i N : ℕ) (hi : 1 ≤ i) :
    ∃ n ≥ N, ∃ m x : ℕ, n = (i+1)*m ∧ (i+1)^40 ≤ n ∧ n^2 = (i+1)^3*x ∧
      ∃ L : Square n, Latin L ∧ 0 < probability (incidence L) i m x := by
  obtain ⟨_,_,N',hN',hU⟩ := latin_balanced
  let v := max N (max N' ((i+1)^40))
  let n := (i+1)^2 * v
  have hv : v ≤ n := le_mul_of_one_le_left (Nat.zero_le v) (one_le_pow₀ (by omega))
  have hn : N' ≤ n := le_trans ((le_max_left ..).trans (le_max_right ..)) hv
  have hp : (i+1)^40 ≤ n := le_trans ((le_max_right ..).trans (le_max_right ..)) hv
  let m := (i+1)*v
  let x := (i+1)*v^2
  have he : n = (i+1)*m := by unfold n m; ring
  have hx : n^2 = (i+1)^3*x := by unfold n x; ring
  let _ : NeZero n := ⟨by omega⟩
  have hL := cyclic_latin n
  exact ⟨n,(le_max_left ..).trans hv,m,x,he,hp,hx,_,hL,(hU n hn i m x hi he hp hx _ hL).1⟩

end
end BlockLaws.Balance
