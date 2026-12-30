module

public import SteinerMaxima.Spectrum.Degree
public import SteinerMaxima.Read.Tensor

@[expose] public section

/-! Products of tensors of known perpendicular degree. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor NearTransversals.Prox Read Equations

namespace Spectrum

variable {n : ℕ}
variable {v : Vec (Fin n)} {t : Table n} {q m s d l j k : ℕ} {Q : Vec (Fin n) → ℂ}
  {M : Read.End n} {H : Site n}

open NearTransversals.OneBlock (Degree repeatPoint)

structure Prefix (v : Vec (Fin n)) (q : ℕ) (Q : Vec (Fin n) → ℂ) (M : Read.End n) : Prop
    extends Rep v q Q M where
  degree : Degree (repeatPoint v) q Q
  commute : ∀ i, Commute M (N i)

lemma start (hn : 0 < n) (v : Vec (Fin n)) : Prefix v 0 (fun _ => 1) 1 :=
  ⟨Read.start hn v, by intro c z; simp, fun _ => Commute.one_left _⟩

lemma Prefix.extend2 (p : Prefix v q Q M) (hn : 0 < n) (hv : energy v = 1)
    (h : Centered (Directions.scaled v) t) :
    Prefix v (q+2) (fun z => T2 (two t) (Directions.scaled z) * Q z)
      (M * T2 (two t) N) := by
  refine ⟨?_, ?_, fun x => (p.commute x).mul_left (commute_two (N_comm x) _).symm⟩
  · rw [(commute_two p.commute _).eq]
    exact p.toRep.two hn _
  · intro c z
    have hd := degree2 hv h c z
    dsimp only at hd ⊢
    rw [hd,p.degree c z,pow_add]
    ring

lemma Prefix.extend3 (p : Prefix v q Q M) (hn : 0 < n) (hv : energy v = 1)
    (h : Centered (Directions.scaled v) t) :
    Prefix v (q+3) (fun z => T3 (three t) (Directions.scaled z) * Q z)
      (M * T3 (three t) N) := by
  refine ⟨?_, ?_, fun x => (p.commute x).mul_left (commute_three (N_comm x) _).symm⟩
  · rw [(commute_three p.commute _).eq]
    exact p.toRep.three hn _
  · intro c z
    have hd := degree3 hv h c z
    dsimp only at hd ⊢
    rw [hd,p.degree c z,pow_add]
    ring

lemma Prefix.extend4 (p : Prefix v q Q M) (hn : 0 < n) (hv : energy v = 1)
    (h : Centered (Directions.scaled v) t) :
    Prefix v (q+4) (fun z => T4 (four t) (Directions.scaled z) * Q z)
      (M * T4 (four t) N) := by
  refine ⟨?_, ?_, fun x => (p.commute x).mul_left (commute_four (N_comm x) _).symm⟩
  · rw [(commute_four p.commute _).eq]
    exact p.toRep.four hn _
  · intro c z
    have hd := degree4 hv h c z
    dsimp only at hd ⊢
    rw [hd,p.degree c z,pow_add]
    ring

def test (n m l q : ℕ) := if q ≤ l then Read.factor n m q else 0

lemma Prefix.base (t : Table n) (p : Prefix v q Q M) (hv : energy v = 1)
    (hm : H.card + m = n) (hs : q+s=m) (l : ℕ) :
    bracket m (fun z => Q z * herm v z^s) (Sectors.project H l v) =
      M (X (Directions.scaled v) t (test n m l) 0 q) H ∅ := by
  subst m
  have hd : Degree (repeatPoint v) q (fun z => Q z * herm v z^s) := by
    intro c z
    dsimp only
    rw [p.degree c z,axial_spin hv, mul_assoc]
  rw [Sectors.read_degree H l hv (p.plain s).poly hd, p.read s H hm, X_zero,
    map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, test]
  split <;> simp

end Spectrum

end

end SteinerMaxima
