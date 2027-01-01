module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Low

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

namespace Setup

variable (h : Setup A l s t u K C T)
include h

theorem high_piece {p : Pairing n i j} (hp : screened A s t C p ≠ 0)
    {w : Coord D i j k → ℝ} (hw : q (both A s t u) w ≤ cut n ^ 2)
    (v : Coord D i j k → ℝ) (d : Fin k) :
    ‖kernel (both A s t u) (prob n u) (reader A s t u p) w v‖ ≤
      2 * Real.exp (-High.loss A (strand v d) (offset n l s t v d) p.1 p.2 /
        (4 * size n ^ 2)) := by
  obtain ⟨hx,hy,_⟩ := has_held hp
  have B := h.widths
  have h0 := h.full_central
  have he := h0.condition p hp
  have hh := Damping.high_kernel h0.law B.hh h.hu.2.2
    (fun z c => (he.small _ hw z c).trans B.tiny) (h0.at_origin hw p hp) v d
  have hid : contrast (reader A s t u p) v d =
      High.loss A (strand v d) (offset n l s t v d) p.1 p.2 := by
    refine sum_congr rfl fun z _ => ?_
    have heq := stitch B.hn h.lines hx hy (prob n u) v z d
    exact congrArg (fun x => 1 - Real.cos x) heq
  rwa [hid] at hh

/-- The good-event restriction can be discarded after bounding the absolute
value at a fixed frequency. The offset in the uncentred expression does
not depend on the randomly chosen first two colours. -/
theorem high_joint (ho : Suppression A s t C c) {w v : Coord D i j k → ℝ}
    (hw : q (both A s t u) w ≤ cut n ^ 2)
    (hv : v ∈ cube (Coord D i j k)) (e : Pair D i j) (d : Fin k)
    (hbig : 1 / (4 * C * Real.sqrt n * cut n) < |v (.inl (e,d))|) :
    ‖mixture (both A s t u) (prob n u) (screened A s t C) (reader A s t u) w v‖ ≤
      outer n c := by
  let f (p : Pairing n i j) :=
    Real.exp (-High.loss A (strand v d) (offset n l s t v d) p.1 p.2 / (4 * size n ^ 2))
  have hs : avg (first n s t) f ≤ Real.exp (-(c * scale n ^ 14)) := by
    rw [first_avg]
    exact ho (strand v d) (offset n l s t v d)
      (fun a => in_cube hv (.inl (a,d))) ⟨e,hbig⟩
  have hc := h.full_central
  refine (mix_le hc.nonneg).trans ?_
  calc
    _ ≤ avg (first n s t) (fun p => 2 * f p) := by
      refine sum_le_sum fun p _ => ?_
      have hb : 0 ≤ 2 * f p := mul_nonneg (by norm_num) (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (held_le h.widths.hn h.hs h.ht p (A:=A) (H:=cut n) (C:=C)).2 hb)
      by_cases hp : screened A s t C p = 0
      · change screened _ _ _ _ p * _ ≤ screened _ _ _ _ p * _
        simp [hp]
      exact mul_le_mul_of_nonneg_left (h.high_piece hp hw v d) (hc.nonneg p)
    _ ≤ outer n c := by
      rw [Exposure.mul_avg,outer]
      exact mul_le_mul (by norm_num) hs (sum_nonneg fun p _ =>
        mul_nonneg ((first_law h.widths.hn h.hs h.ht).1 p) (Real.exp_pos _).le) (by norm_num)

theorem joint_exterior (hc : c ≤ 1 / 128) (ho : Suppression A s t C c)
    {w : Coord D i j k → ℝ} (hw : q (both A s t u) w ≤ cut n ^ 2)
    (v : Coord D i j k → ℝ) (hv : v ∈ cube (Coord D i j k))
    (ht : cut n ^ 2 < q (both A s t u) v) :
    ‖mixture (both A s t u) (prob n u) (screened A s t C) (reader A s t u) w v‖ ≤
      outer n c := by
  by_cases hh : ∀ b, |v (.inl b)| ≤ 1 / (4 * C * Real.sqrt n * cut n)
  · exact h.low_joint hc hw hv ht hh
  push Not at hh
  obtain ⟨⟨e,d⟩,hd⟩ := hh
  exact h.high_joint ho hw hv e d hd

end Setup

end
end BlockLaws.Resolution
