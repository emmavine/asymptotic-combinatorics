module

public import RuskeySavage.Selection.Lists.RevealingTerms
public import RuskeySavage.Selection.TreeLaw

@[expose] public section

/-!
# Products of two decreasing functions of the degrees, for the tree law

* `var_prod`: the variation property of `reveal_terms` for a product `(mu + tu (1 - X u)) (mv + tv (X v))`.
* `treeW_mean_ell_mul`: `E (ell u * ell v) ≥ 1` for adjacent `u, v`.
* `treeW_prod_mgf`: concentration of `∑ c e * ell u * ell v` over a matching.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage Combined

section Var

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

/-- The joint law of two bits under revelation of a third one: `n b s t` are the masses, `b` being the
revealed bit. -/
lemma counts {n : Bool → Bool → Bool → ℝ} (h0 : ∀ b s t, 0 ≤ n b s t)
    {N : Bool → ℝ} (hN : ∀ b, N b = n b false false + n b false true + n b true false + n b true true)
    (N0 : 0 < N false) (N1 : 0 < N true)
    (hu : (n true true false + n true true true) / N true ≤
      (n false true false + n false true true) / N false)
    (hc : ∀ s, n true s true * n false s false ≤ n true s false * n false s true) :
    n true true true / N true ≤ n false true true / N false ∧
      n false false false / N false ≤ n true false false / N true := by
  have q : ∀ b s, 0 ≤ n b s false + n b s true := fun b s => add_nonneg (h0 _ _ _) (h0 _ _ _)
  constructor
  · rcases (q true true).eq_or_lt with z | z
    · have : n true true true = 0 := by linarith [h0 true true false, h0 true true true]
      rw [this, zero_div]; exact div_nonneg (h0 _ _ _) N0.le
    rcases (q false true).eq_or_lt with z' | z'
    · rw [← z', zero_div, div_le_iff₀ N1, zero_mul] at hu
      linarith
    have r : n true true true / (n true true false + n true true true) ≤
        n false true true / (n false true false + n false true true) := by
      rw [div_le_div_iff₀ z z']
      nlinarith [hc true]
    have m := mul_le_mul hu r (div_nonneg (h0 _ _ _) z.le) (div_nonneg z'.le N0.le)
    calc n true true true / N true
        = (n true true false + n true true true) / N true *
            (n true true true / (n true true false + n true true true)) := by
          field_simp
      _ ≤ (n false true false + n false true true) / N false *
            (n false true true / (n false true false + n false true true)) := m
      _ = n false true true / N false := by field_simp
  · have hu' : (n false false false + n false false true) / N false ≤
        (n true false false + n true false true) / N true := by
      have e : ∀ b, 0 < N b → (n b false false + n b false true) / N b =
          1 - (n b true false + n b true true) / N b := by
        intro b hb
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hb.ne', hN]
        ring
      rw [e _ N0, e _ N1]
      linarith
    rcases (q false false).eq_or_lt with z | z
    · have : n false false false = 0 := by linarith [h0 false false false, h0 false false true]
      rw [this, zero_div]; exact div_nonneg (h0 _ _ _) N1.le
    rcases (q true false).eq_or_lt with z' | z'
    · rw [← z', zero_div, div_le_iff₀ N0, zero_mul] at hu'
      linarith
    have r : n false false false / (n false false false + n false false true) ≤
        n true false false / (n true false false + n true false true) := by
      rw [div_le_div_iff₀ z z']
      nlinarith [hc false]
    have m := mul_le_mul hu' r (div_nonneg (h0 _ _ _) z.le) (div_nonneg z'.le N1.le)
    calc n false false false / N false
        = (n false false false + n false false true) / N false *
            (n false false false / (n false false false + n false false true)) := by
          field_simp
      _ ≤ (n true false false + n true false true) / N true *
            (n true false false / (n true false false + n true false true)) := m
      _ = n true false false / N true := by field_simp

variable {s : Finset Ω} {w : Ω → ℝ} {X : V → Ω → ℝ}

theorem var_prod (hw : ∀ x ∈ s, 0 ≤ w x) (hbit : ∀ u, ∀ x ∈ s, X u x = 0 ∨ X u x = 1)
    (hnc : ∀ (U : Finset V) (β : V → ℝ) (u v : V), u ≠ v → wcov s (cw w X U β) (X u) (X v) ≤ 0)
    {u v' : V} (uv : u ≠ v') {mu tu mv tv : ℝ} (mu0 : 0 ≤ mu) (tu0 : 0 ≤ tu) (mv0 : 0 ≤ mv)
    (tv0 : 0 ≤ tv) (su : mu + tu ≤ 1) (sv : mv + tv ≤ 1) :
    VarOK s w X {u, v'} (fun x => (mu + tu * (1 - X u x)) * (mv + tv * X v' x)) := by
  intro U β v hv vB z0 z1
  rw [mem_insert, mem_singleton, not_or] at vB
  obtain ⟨vu, vv⟩ := vB
  set W := cw w X U β with hW
  have W0 : ∀ x ∈ s, 0 ≤ W x := cw_nonneg hw U β
  set bv : Bool → ℝ := fun b => if b then 1 else 0 with hbv
  set ind : V → Bool → Ω → ℝ := fun a b x => if X a x = bv b then 1 else 0 with hind
  set n : Bool → Bool → Bool → ℝ := fun b c d =>
    ∑ x ∈ s, W x * (ind v b x * ind u c x * ind v' d x) with hn
  have n0 : ∀ b c d, 0 ≤ n b c d := fun b c d => sum_nonneg fun x hx => by
    refine mul_nonneg (W0 x hx) (mul_nonneg (mul_nonneg ?_ ?_) ?_) <;>
      (simp only [hind]; split_ifs <;> norm_num)
  -- expansion of a sum on the values of the two bits
  have expand : ∀ (b : Bool) (f : ℝ → ℝ → ℝ),
      ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv b)) x * f (X u x) (X v' x) =
        n b false false * f 0 0 + n b false true * f 0 1 + n b true false * f 1 0 +
          n b true true * f 1 1 := by
    intro b f
    simp only [hn, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [cw_split hv β (bv b) x, ← hW]
    have e : (if X v x = bv b then W x else 0) = W x * ind v b x := by
      simp only [hind, mul_ite, mul_one, mul_zero]
    rw [e]
    rcases hbit u x hx with a | a <;> rcases hbit v' x hx with c | c <;>
      simp [hind, hbv, a, c]
  set N : Bool → ℝ := fun b => ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv b)) x with hNdef
  have hN : ∀ b, N b = n b false false + n b false true + n b true false + n b true true := by
    intro b
    have := expand b (fun _ _ => 1)
    simpa only [mul_one] using this
  have N0 : 0 < N false := by simpa [hNdef, hbv] using z0
  have N1 : 0 < N true := by simpa [hNdef, hbv] using z1
  -- the sums under `W`
  have total : ∀ g : Ω → ℝ, ∑ x ∈ s, W x * g x =
      ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv false)) x * g x +
        ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv true)) x * g x := by
    intro g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [cw_split hv β (bv false) x, cw_split hv β (bv true) x, ← hW]
    rcases hbit v x hx with a | a <;> simp [hbv, a]
  -- the bit `u` against the revealed bit
  have huu : (n true true false + n true true true) / N true ≤
      (n false true false + n false true true) / N false := by
    have c := hnc U β v u vu
    rw [← hW] at c
    unfold wcov at c
    have a1 : ∑ x ∈ s, W x = N false + N true := by
      have := total (fun _ => 1)
      simpa only [mul_one] using this
    have a2 : ∑ x ∈ s, W x * X v x = N true := by
      have : ∑ x ∈ s, W x * X v x = ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv true)) x := by
        refine sum_congr rfl fun x hx => ?_
        rw [cw_split hv β (bv true) x, ← hW]
        rcases hbit v x hx with a | a <;> simp [hbv, a]
      exact this
    have a3 : ∑ x ∈ s, W x * X u x =
        (n false true false + n false true true) + (n true true false + n true true true) := by
      rw [total, expand false (fun a _ => a), expand true (fun a _ => a)]; ring
    have a4 : ∑ x ∈ s, W x * (X v x * X u x) = n true true false + n true true true := by
      have : ∑ x ∈ s, W x * (X v x * X u x) =
          ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv true)) x * X u x := by
        refine sum_congr rfl fun x hx => ?_
        rw [cw_split hv β (bv true) x, ← hW]
        rcases hbit v x hx with a | a <;> simp [hbv, a]
      rw [this, expand true (fun a _ => a)]; ring
    rw [a1, a2, a3, a4] at c
    rw [div_le_div_iff₀ N1 N0]
    nlinarith
  -- the two bits against each other, the bit `u` being fixed
  have hcc : ∀ c, n true c true * n false c false ≤ n true c false * n false c true := by
    intro c
    set Wc : Ω → ℝ := fun x => W x * ind u c x with hWc
    have neg : wcov s Wc (X v) (X v') ≤ 0 := by
      by_cases hu : u ∈ U
      · have e : ∀ x, Wc x = cw w X (U.erase u) (Function.update β u (bv c)) x := by
          intro x
          rw [cw_split hu β (bv c) x, ← hW]
          simp only [hWc, hind, mul_ite, mul_one, mul_zero]
        rw [show Wc = cw w X (U.erase u) (Function.update β u (bv c)) from funext e]
        exact hnc _ _ v v' vv
      · have const : ∀ x, W x ≠ 0 → X u x = β u := fun x q => (cw_ne q).2 u hu
        by_cases hb : β u = bv c
        · have e : Wc = W := by
            funext x
            simp only [hWc, hind]
            rcases eq_or_ne (W x) 0 with q | q
            · rw [q, zero_mul]
            rw [if_pos ((const x q).trans hb), mul_one]
          rw [e]
          exact hnc U β v v' vv
        · have e : ∀ x, Wc x = 0 := by
            intro x
            simp only [hWc, hind]
            rcases eq_or_ne (W x) 0 with q | q
            · rw [q, zero_mul]
            rw [if_neg (fun c' => hb ((const x q).symm.trans c')), mul_zero]
          unfold wcov
          simp [e]
    have sums : ∀ g : Ω → ℝ → ℝ, ∑ x ∈ s, Wc x * g x (X v x) =
        ∑ b : Bool, ∑ d : Bool, ∑ x ∈ s, W x * (ind v b x * ind u c x * ind v' d x) * g x (bv b) := by
      intro g
      simp only [Fintype.sum_bool, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rcases hbit v x hx with a | a <;> rcases hbit v' x hx with d | d <;>
        simp [hWc, hind, hbv, a, d]
    have m : ∀ b d, ∑ x ∈ s, W x * (ind v b x * ind u c x * ind v' d x) = n b c d := fun _ _ => rfl
    have s1 : ∑ x ∈ s, Wc x = ∑ b : Bool, ∑ d : Bool, n b c d := by
      have := sums (fun _ _ => 1)
      simpa only [mul_one, m] using this
    have sv : ∑ x ∈ s, Wc x * X v x = ∑ b : Bool, ∑ d : Bool, n b c d * bv b := by
      have := sums (fun _ a => a)
      simpa only [← sum_mul, m] using this
    have sv' : ∑ x ∈ s, Wc x * X v' x = ∑ b : Bool, ∑ d : Bool, n b c d * bv d := by
      rw [sums (fun x _ => X v' x)]
      refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      rw [← m, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases q : X v' x = bv d
      · rw [q]
      · simp [hind, q]
    have svv : ∑ x ∈ s, Wc x * (X v x * X v' x) = ∑ b : Bool, ∑ d : Bool, n b c d * (bv b * bv d) := by
      have : ∑ x ∈ s, Wc x * (X v x * X v' x) =
          ∑ b : Bool, ∑ d : Bool, ∑ x ∈ s, W x * (ind v b x * ind u c x * ind v' d x) * (bv b * X v' x) :=
        sums (fun x a => a * X v' x)
      rw [this]
      refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      rw [← m, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases q : X v' x = bv d
      · rw [q]
      · simp [hind, q]
    unfold wcov at neg
    rw [s1, sv, sv', svv] at neg
    simp only [Fintype.sum_bool, hbv, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero,
      add_zero] at neg
    nlinarith
  obtain ⟨J, P⟩ := counts n0 hN N0 N1 huu hcc
  -- the means
  have mean : ∀ (b : Bool) (f : ℝ → ℝ → ℝ),
      wmean s (cw w X (U.erase v) (Function.update β v (bv b))) (fun x => f (X u x) (X v' x)) =
        (n b false false * f 0 0 + n b false true * f 0 1 + n b true false * f 1 0 +
          n b true true * f 1 1) / N b := by
    intro b f
    unfold wmean
    rw [expand b f]
  have e0 : Function.update β v (0 : ℝ) = Function.update β v (bv false) := by simp [hbv]
  have e1 : Function.update β v (1 : ℝ) = Function.update β v (bv true) := by simp [hbv]
  rw [sum_pair uv, e0, e1, mean false (fun a c => (mu + tu * (1 - a)) * (mv + tv * c)),
    mean true (fun a c => (mu + tu * (1 - a)) * (mv + tv * c)),
    mean false (fun a _ => a), mean true (fun a _ => a),
    mean false (fun _ c => c), mean true (fun _ c => c)]
  set p : Bool → Bool → Bool → ℝ := fun b c d => n b c d / N b with hp
  have q : ∀ b, p b false false + p b false true + p b true false + p b true true = 1 := by
    intro b
    have : 0 < N b := by cases b; exacts [N0, N1]
    simp only [hp, ← add_div, ← hN]
    exact div_self this.ne'
  have r : ∀ (b : Bool) (f : ℝ → ℝ → ℝ), (n b false false * f 0 0 + n b false true * f 0 1 +
      n b true false * f 1 0 + n b true true * f 1 1) / N b =
      p b false false * f 0 0 + p b false true * f 0 1 + p b true false * f 1 0 + p b true true * f 1 1 := by
    intro b f
    simp only [hp]; ring
  rw [r false (fun a c => (mu + tu * (1 - a)) * (mv + tv * c)),
    r true (fun a c => (mu + tu * (1 - a)) * (mv + tv * c)),
    r false (fun a _ => a), r true (fun a _ => a), r false (fun _ c => c), r true (fun _ c => c)]
  simp only [mul_zero, mul_one, zero_add, add_zero, sub_zero, sub_self]
  -- the two marginals only decrease
  have vdec : p true false true + p true true true ≤ p false false true + p false true true := by
    have c := hnc U β v v' vv
    rw [← hW] at c
    unfold wcov at c
    have a1 : ∑ x ∈ s, W x = N false + N true := by
      have := total (fun _ => 1)
      simpa only [mul_one] using this
    have a2 : ∑ x ∈ s, W x * X v x = N true := by
      have : ∑ x ∈ s, W x * X v x = ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv true)) x := by
        refine sum_congr rfl fun x hx => ?_
        rw [cw_split hv β (bv true) x, ← hW]
        rcases hbit v x hx with a | a <;> simp [hbv, a]
      exact this
    have a3 : ∑ x ∈ s, W x * X v' x =
        (n false false true + n false true true) + (n true false true + n true true true) := by
      rw [total, expand false (fun _ c => c), expand true (fun _ c => c)]; ring
    have a4 : ∑ x ∈ s, W x * (X v x * X v' x) = n true false true + n true true true := by
      have : ∑ x ∈ s, W x * (X v x * X v' x) =
          ∑ x ∈ s, cw w X (U.erase v) (Function.update β v (bv true)) x * X v' x := by
        refine sum_congr rfl fun x hx => ?_
        rw [cw_split hv β (bv true) x, ← hW]
        rcases hbit v x hx with a | a <;> simp [hbv, a]
      rw [this, expand true (fun _ c => c)]; ring
    rw [a1, a2, a3, a4] at c
    have : (n true false true + n true true true) / N true ≤
        (n false false true + n false true true) / N false := by
      rw [div_le_div_iff₀ N1 N0]
      nlinarith
    simpa only [hp, ← add_div] using this
  have udec : p true true false + p true true true ≤ p false true false + p false true true := by
    simpa only [hp, ← add_div] using huu
  have J' : p true true true ≤ p false true true := J
  have P' : p false false false ≤ p true false false := P
  have q0 := q false
  have q1 := q true
  set du := (p false true false + p false true true) - (p true true false + p true true true) with hdu
  set dv := (p false false true + p false true true) - (p true false true + p true true true) with hdv
  have du0 : 0 ≤ du := by linarith
  have dv0 : 0 ≤ dv := by linarith
  set dJ := p true true true - p false true true with hdJ
  have J0 : dJ ≤ 0 := by linarith
  have J1 : -du - dv ≤ dJ := by
    simp only [hdu, hdv, hdJ]; linarith
  have key : (p true false false * ((mu + tu) * mv) + p true false true * ((mu + tu) * (mv + tv)) +
        p true true false * (mu * mv) + p true true true * (mu * (mv + tv))) -
      (p false false false * ((mu + tu) * mv) + p false false true * ((mu + tu) * (mv + tv)) +
        p false true false * (mu * mv) + p false true true * (mu * (mv + tv))) =
      -(mu * tv) * dv + tu * mv * du + tu * tv * (-dv - dJ) := by
    have a0 : p false false false = 1 - p false false true - p false true false - p false true true := by
      linarith
    have a1 : p true false false = 1 - p true false true - p true true false - p true true true := by
      linarith
    rw [a0, a1]
    simp only [hdu, hdv, hdJ]; ring
  rw [key]
  have b1 : tv * (mu + tu) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) su
  have b2 : tu * (mv + tv) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) sv
  have x1 : 0 ≤ -dv - dJ + dv := by linarith
  have x2 : 0 ≤ du - (-dv - dJ) := by linarith
  have tt : 0 ≤ tu * tv := mul_nonneg tu0 tv0
  rw [abs_le]
  constructor
  · have : -dv ≤ -(mu * tv) * dv + tu * mv * du + tu * tv * (-dv - dJ) := by
      linarith [mul_nonneg (sub_nonneg.2 b1) dv0, mul_nonneg (mul_nonneg tu0 mv0) du0, mul_nonneg tt x1]
    linarith
  · have : -(mu * tv) * dv + tu * mv * du + tu * tv * (-dv - dJ) ≤ du := by
      linarith [mul_nonneg (sub_nonneg.2 b2) du0, mul_nonneg (mul_nonneg mu0 tv0) dv0, mul_nonneg tt x2]
    linarith

end Var

end Combined.Draw
