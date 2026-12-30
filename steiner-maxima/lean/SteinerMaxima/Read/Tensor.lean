module

public import SteinerMaxima.Read.Relation

@[expose] public section

/-! Reading products of ordered tensors by the same tensors on shifts. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor

namespace Read

variable {n : ℕ}
variable {v : Vec (Fin n)} {m q : ℕ} {P Q : Vec (Fin n) → ℂ} {H : Site n}

variable {M : End n}

lemma Rep.one (h : Rep v q Q M) (hn : 0 < n) (a : Vec1 n) :
    Rep v (q+1) (fun z => T1 a (Directions.scaled z) * Q z) (T1 a N * M) := by
  have he := Rep.sum (F:=fun x z => scaled z x * Q z) (B:=fun x => N x * M)
    (fun x => h.letter hn x) a
  simpa only [T1, sum_mul, smul_mul_assoc, smul_eq_mul, mul_assoc] using he

lemma Rep.two (h : Rep v q Q M) (hn : 0 < n) (a : Vec2 n) :
    Rep v (q+2) (fun z => T2 a (Directions.scaled z) * Q z) (T2 a N * M) := by
  have he := Rep.all (F:=fun x z => scaled z x * (T1 (a x) (Directions.scaled z) * Q z))
    (B:=fun x => N x * (T1 (a x) N * M))
    (fun x => (h.one hn (a x)).letter hn x)
  simpa only [T2, sum_mul, mul_assoc] using he

lemma Rep.three (h : Rep v q Q M) (hn : 0 < n) (a : Vec3 n) :
    Rep v (q+3) (fun z => T3 a (Directions.scaled z) * Q z) (T3 a N * M) := by
  have he := Rep.all (F:=fun x z => scaled z x * (T2 (a x) (Directions.scaled z) * Q z))
    (B:=fun x => N x * (T2 (a x) N * M))
    (fun x => (h.two hn (a x)).letter hn x)
  simpa only [T3, sum_mul, mul_assoc] using he

lemma Rep.four (h : Rep v q Q M) (hn : 0 < n) (a : Vec4 n) :
    Rep v (q+4) (fun z => T4 a (Directions.scaled z) * Q z) (T4 a N * M) := by
  have he := Rep.all (F:=fun x z => scaled z x * (T3 (a x) (Directions.scaled z) * Q z))
    (B:=fun x => N x * (T3 (a x) N * M))
    (fun x => (h.three hn (a x)).letter hn x)
  simpa only [T4, sum_mul, mul_assoc] using he

end Read

end

end SteinerMaxima
