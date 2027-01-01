module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.High
public import BlockLaws.Tilt.Quotient

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

def debit (ι : Type) [Fintype ι] (n : ℕ) (K C T c : ℝ) :=
  T * small n K C * cut n ^ 2 + bad n +
    (2 : ℝ) ^ Fintype.card ι * Real.exp (-(cut n ^ 2) / 4) + outer n c * cost ι (entry n K)

def density (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) := mainTerm (both A s t u) (rawTilt A l s t u x)

def marginRef (n : ℕ) (u : Sizes k) := Tilt.base (axis n u)

namespace Setup

variable (h : Setup A l s t u K C T)
include h

theorem identities (x : Block D i j k → ℤ) :
    Tilt.Identities A l s t u x :=
  Tilt.identities h.widths.hn h.matrix.block_pos h.matrix.scaled_margin_pos l x

theorem mpos : 0 < marginRef n u := Tilt.base_pos h.matrix.scaled_margin_pos

theorem dpos (x : Block D i j k → ℤ) : 0 < density A l s t u x :=
  mul_pos (Real.exp_pos _) (Tilt.base_pos h.matrix.joint_pos)

theorem density_ratio (x : Block D i j k → ℤ) :
    density A l s t u x / marginRef n u = reference A l s t u x := by
  have hh := h.identities x
  rw [density, mainTerm, both, hh.raw_q]
  exact hh.quotient

theorem single_estimate (hc : c ≤ 1 / 128) :
    |marginProb n u - marginRef n u| ≤ debit (Fin k) n K C T c * marginRef n u := by
  have hn := h.widths.hn
  have hw : q (axis n u) 0 ≤ cut n ^ 2 := by simpa [Gaussian.q] using sq_nonneg (cut n)
  have he := h.single_central.estimate (E := oneEvent n u) hw
    (y := 0) (by simp) (fun _ _ => margin_test h.hu hn)
    (outer_nonneg n c) (h.low_margin hc) h.widths.large_entry h.matrix.margin_entry
  have hm : mainTerm (axis n u) 0 = marginRef n u := by simp [mainTerm,marginRef,Gaussian.q]
  have hp : avg oneProb (fun a => mass (iid (prob n u)) (oneEvent n u a)) =
      marginProb n u := by simpa [oneEvent,oneProb,avg] using margin_mass n u
  rw [hm,hp] at he
  exact he

theorem joint_estimate (hc : c ≤ 1 / 128) (ho : Suppression A s t C c)
    {x : Block D i j k → ℤ} (hx : radiusSq A l s t u x ≤ cut n ^ 2) :
    |portion A s t u x C - density A l s t u x| ≤
      debit (Coord D i j k) n K C T c * density A l s t u x := by
  have hm := h.identities x
  have hw : q (both A s t u) (rawTilt A l s t u x) ≤ cut n ^ 2 := hm.raw_q.le.trans hx
  exact h.full_central.estimate hw hm.solve
    (reader_test h.widths.hn h.hu h.lines x) (outer_nonneg n c) (h.joint_exterior hc ho hw)
    h.widths.large_entry h.matrix.joint_entry

theorem remote (hρ : 0 < ρ) (hr : ρ ≤ 1)
    {x : Block D i j k → ℤ} (hx : (ρ * cut n) ^ 2 < radiusSq A l s t u x) :
    portion A s t u x C ≤ 2 * Real.exp (-((ρ * cut n) ^ 2) / 2) := by
  have hm := h.identities x
  have hp := zero_lt_one.trans_le h.widths.hH
  obtain ⟨v,hv,hd⟩ := Tilt.truncate hm.solve (mul_pos hρ hp).le (hx.trans_eq hm.raw_q.symm)
  have hr' : (ρ * cut n) ^ 2 ≤ cut n ^ 2 :=
    pow_le_pow_left₀ (mul_pos hρ hp).le (mul_le_of_le_one_left hp.le hr) _
  exact h.full_central.boundary hr' hv hd
    (fun p h₁ Z h₂ => sub_eq_zero.mp
      ((reader_test h.widths.hn h.hu h.lines x p h₁ Z).1 h₂))

end Setup

end
end BlockLaws.Resolution
