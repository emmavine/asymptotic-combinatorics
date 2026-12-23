module

public import RuskeySavage.Selection.Lists.Certificates
public import RuskeySavage.Basic.Parameters

@[expose] public section

/-!
# The certificate families at the parameters of the proof

`certsP F` is the `CertFam F (zetaP n ^ 2)` of the certificate lemma, with `z = zetaP n`, for any rooted forest whose
double probabilities are at most `qP n` on the announced parity. This is what `TestsExist` asks for
`Ke r` and `Ko r`.
-/

namespace Combined.Draw.SForest

open Finset RuskeySavage Combined

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def certsP (F : SForest V) (n : ℕ) (small : qP n ≤ 1 / 36 ∧ zetaP n ≤ 1 / 4000)
    (hq : ∀ v, F.isP v = true → F.q v ≤ qP n) : CertFam F (zetaP n ^ 2) :=
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos (qP_pos n) _
  have z1 : zetaP n < 1 := lt_of_le_of_lt small.2 (by norm_num)
  have e : qP n / zetaP n = zetaP n ^ 2 := by
    have c : zetaP n ^ 3 = qP n := by
      unfold zetaP
      rw [← Real.rpow_natCast, ← Real.rpow_mul (qP_pos n).le]
      norm_num
    rw [div_eq_iff z0.ne', ← c]; ring
  F.certFam (zetaP n) z0 z1 (qP_pos n).le hq e.le (by
    rw [e]
    refine le_trans (pow_le_pow_left₀ z0.le small.2 2) (by norm_num))

end Combined.Draw.SForest
