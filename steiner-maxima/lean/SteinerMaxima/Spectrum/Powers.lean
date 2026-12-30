module

public import SteinerMaxima.Spectrum.Part

@[expose] public section

/-! Exact projected reading at a fixed number of active rows. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor NearTransversals.Prox Read Equations

namespace Spectrum

variable {n : ℕ}
variable {v : Vec (Fin n)} {t : Table n} {q m s d l j k : ℕ} {Q : Vec (Fin n) → ℂ}
  {M : Read.End n} {H : Site n}

lemma zero_left (m : ℕ) (P : Vec (Fin n) → ℂ) :
    bracket m (fun _ => 0) P = 0 := by
  simpa using Sectors.bracket_scale (m:=m) (fun _ => 1) P 0

theorem powered (hn : 0 < n) (hv : energy v = 1) (ht : Centered (Directions.scaled v) t)
    (hd : 3 ≤ d) (hz : d = 3 → four t = 0)
    (hm : H.card+m=n) (l : ℕ) (p : Prefix v q Q M) (he : q+s+d*j=m) :
    bracket m (part d t v Q s j) (Sectors.project H l v) =
      (j.factorial:ℂ) * M (X (Directions.scaled v) t (test n m l) j q) H ∅ := by
  induction j generalizing q s Q M with
  | zero =>
    simp only [Nat.mul_zero,add_zero] at he
    rw [show part d t v Q s 0 = fun z => Q z * herm v z^s by
      funext z; simp [part]]
    simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
      p.base t hv hm he l
  | succ j ih =>
    rw [Nat.mul_succ] at he
    rw [p.next ht hv hn _ _ _ _ _ (Sectors.project_poly H l v), pull,
      ih (s:=s+(d-2)) (p.extend2 hn hv ht) (by omega),
      ih (s:=s+(d-3)) (p.extend3 hn hv ht) (by omega)]
    by_cases h : d = 3
    · have h0 : part d t v (fun z => T4 (four t) (Directions.scaled z) * Q z) (s+(d-4)) j =
          fun _ => 0 := by
        funext z
        simp [part,zero4 (hz h)]
      rw [h0,zero_left]
      simp [zero4 (hz h)]
    rw [ih (s:=s+(d-4)) (p.extend4 hn hv ht) (by omega)]

lemma order (hn : 0 < n) (hv : energy v = 1) (ht : Centered (Directions.scaled v) t)
    (hd : 3 ≤ d) (hz : d = 3 → four t = 0)
    (hm : H.card+m=n) (l : ℕ) (he : s+d*j=m) :
    bracket m (fun z => herm v z^s * high d t v z ^ j) (Sectors.project H l v) =
      (j.factorial:ℂ) * X (Directions.scaled v) t (test n m l) j 0 H ∅ := by
  have hi : part d t v (fun _ => 1) s j =
      fun z => herm v z ^ s * high d t v z ^ j := by
    funext z; simp [part]
  simpa only [hi,one_mul,Module.End.one_apply] using
    powered hn hv ht hd hz hm l (Spectrum.start hn v) (s:=s) (j:=j) (by omega)

end Spectrum

end

end SteinerMaxima
