module

public import RuskeySavage.Selection.Lists.Products

@[expose] public section

/-!
# The bits of the tree law, and the two statements of the concentration lemma for one rank for `ell = d / r`

`X v = D v - reg v` at even vertices and `1 - (D v - reg v)` at odd ones: a bit, of constant total on the
support, with non positive covariances after any vertex factors and any fixing of bits.
`ellF M Y x v S = (b v - w * deg_S v) / wdeg Y v`.

* `treeW_mean_ell_mul`: `E (ell u * ell v) ≥ 1` for a free edge `uv`.
* `treeW_prod_mgf`: concentration of `∑ c e * ell u * ell v` over a free matching.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage Combined

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {par : V n → Sym2 (V n)}

noncomputable def regv (x : Sym2 (V n) → ℝ) (v : V n) : ℝ := if 1 < wdeg x v then 1 else 0

noncomputable def bitX (x : Sym2 (V n) → ℝ) (v : V n) (S : Finset (Sym2 (V n))) : ℝ :=
  (1 - sgn v) / 2 + sgn v * (dg (wsupp x) v S - regv x v)

noncomputable def bsupp (x : Sym2 (V n) → ℝ) (par : V n → Sym2 (V n)) : Finset (Finset (Sym2 (V n))) :=
  (wsupp x).powerset.filter (fun S => treeW x par S ≠ 0)

noncomputable def ellF (M : Finset (Sym2 (V n))) (Y x : Sym2 (V n) → ℝ) (v : V n)
    (S : Finset (Sym2 (V n))) : ℝ :=
  ((bdem M v : ℝ) - wP n * dg (wsupp x) v S) / wdeg Y v

lemma sgn_cases (v : V n) : sgn v = 1 ∨ sgn v = -1 := by
  unfold sgn; split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

lemma sgn_sq (v : V n) : sgn v * sgn v = 1 := by
  rcases sgn_cases v with h | h <;> rw [h] <;> ring

variable (hD : DrawData B₀ M o k x Y BB) (hpar : ParentOK x par)
include hD

lemma sgn_supp (u v : V n) (h : s(u, v) ∈ wsupp x) : sgn v = -sgn u := by
  have := Combined.sgn_adj (mem_freeE.1 (supp_free hD h)).1
  rw [this, neg_neg]

include hpar

lemma sum_bsupp (f : Finset (Sym2 (V n)) → ℝ) :
    ∑ S ∈ bsupp x par, treeW x par S * f S = ∑ S ∈ (wsupp x).powerset, treeW x par S * f S :=
  sum_filter_of_ne fun S _ h c => h (by rw [c, zero_mul])

lemma bsupp_deg {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) (v : V n) :
    (1 < wdeg x v → dg (wsupp x) v S = 1 ∨ dg (wsupp x) v S = 2) ∧
      (¬ 1 < wdeg x v → dg (wsupp x) v S = 0 ∨ dg (wsupp x) v S = 1) := by
  obtain ⟨-, hS2⟩ := mem_filter.1 hS
  have c := (local_props hD hpar v).2.2.2.2 _ (support_local hD hpar hS2 v)
  unfold dg
  constructor
  · intro r
    obtain ⟨c1, c2⟩ := c.1 r
    have : (S ∩ inc (wsupp x) v).card = 1 ∨ (S ∩ inc (wsupp x) v).card = 2 := by omega
    rcases this with q | q <;> rw [q] <;> norm_num
  · intro r
    have c1 := c.2 r
    have : (S ∩ inc (wsupp x) v).card = 0 ∨ (S ∩ inc (wsupp x) v).card = 1 := by omega
    rcases this with q | q <;> rw [q] <;> norm_num

lemma bit_bsupp (v : V n) : ∀ S ∈ bsupp x par, bitX x v S = 0 ∨ bitX x v S = 1 := by
  intro S hS
  have c := bsupp_deg hD hpar hS v
  have two : dg (wsupp x) v S - regv x v = 0 ∨ dg (wsupp x) v S - regv x v = 1 := by
    unfold regv
    by_cases r : 1 < wdeg x v
    · rw [if_pos r]
      rcases c.1 r with q | q <;> rw [q] <;> norm_num
    · rw [if_neg r]
      rcases c.2 r with q | q <;> rw [q] <;> norm_num
  unfold bitX
  rcases sgn_cases v with h | h <;> rcases two with q | q <;> rw [h, q] <;> norm_num

lemma bit_sum : ∀ S ∈ bsupp x par,
    ∑ v, bitX x v S = ∑ v : V n, ((1 - sgn v) / 2 - sgn v * regv x v) := by
  intro S hS
  have hl := supp_loopless hD
  have signed : ∑ v, sgn v * dg (wsupp x) v S = 0 := by
    have hS1 := mem_powerset.1 (mem_filter.1 hS).1
    rw [signed_dg hS1 hl]
    refine sum_eq_zero fun e he => ?_
    have heF := hS1 he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun c => hl _ heF (Sym2.mk_isDiag_iff.2 c)
      rw [signed_edge hab univ (sgn_supp hD a b heF)]
      simp
  have e : ∀ v, bitX x v S = ((1 - sgn v) / 2 - sgn v * regv x v) + sgn v * dg (wsupp x) v S :=
    fun v => by unfold bitX; ring
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, signed, add_zero]

/-- Non positive covariances of the bits, after vertex factors `g` and any fixing of bits. -/
lemma bit_nc (g : V n → ℕ → ℝ) (g0 : ∀ v c, 0 ≤ g v c) (U : Finset (V n)) (β : V n → ℝ) (u v : V n)
    (huv : u ≠ v) :
    wcov (bsupp x par) (cw (fun S => treeW x par S * ∏ z, g z (S ∩ inc (wsupp x) z).card) (bitX x) U β)
      (bitX x u) (bitX x v) ≤ 0 := by
  classical
  set F := wsupp x with hF
  obtain ⟨φ, φ0, φg, φw⟩ := gibbs hD hpar
  have hl := supp_loopless hD
  have ha := hD.x_forest
  set g' : V n → ℕ → ℝ := fun w c => g w c *
    (if w ∉ U → (1 - sgn w) / 2 + sgn w * ((c : ℝ) - regv x w) = β w then 1 else 0) with hg'
  have g'0 : ∀ w c, 0 ≤ g' w c := fun w c => mul_nonneg (g0 w c) (by split_ifs <;> norm_num)
  set φ' : V n → Finset (Sym2 (V n)) → ℝ := fun w T => φ w T * g' w T.card with hφ'
  set W := cw (fun S => treeW x par S * ∏ z, g z (S ∩ inc F z).card) (bitX x) U β with hW
  have gw' : ∀ S, gw F φ' S = W S := by
    intro S
    have a : gw F φ' S = treeW x par S * ∏ w, g' w (S ∩ inc F w).card := by
      rw [← φw S]
      simp only [gw, hφ', prod_mul_distrib, hF]
    have b : ∏ w, g' w (S ∩ inc F w).card =
        (∏ z, g z (S ∩ inc F z).card) * if (∀ w ∉ U, bitX x w S = β w) then 1 else 0 := by
      simp only [hg', prod_mul_distrib]
      congr 1
      rw [prod_boole]
      simp only [mem_univ, forall_true_left]
      rfl
    rw [a, b]
    simp only [hW, cw]
    split_ifs <;> ring
  have vanish : ∀ S ∈ F.powerset, S ∉ bsupp x par → W S = 0 := by
    intro S hS hn
    have : treeW x par S = 0 := by
      by_contra c
      exact hn (mem_filter.2 ⟨hS, c⟩)
    simp only [hW, cw]
    rw [this, zero_mul, ite_self]
  have ext : ∀ f h : Finset (Sym2 (V n)) → ℝ,
      wcov (bsupp x par) W f h = wcov F.powerset (gw F φ') f h := by
    intro f h
    have e : ∀ h : Finset (Sym2 (V n)) → ℝ, ∑ S ∈ bsupp x par, W S * h S =
        ∑ S ∈ F.powerset, gw F φ' S * h S := by
      intro h
      rw [sum_congr rfl fun S (_ : S ∈ F.powerset) => by rw [gw' S]]
      exact sum_subset (filter_subset _ _) fun S hS hn => by rw [vanish S hS hn, zero_mul]
    have e1 := e (fun _ => 1)
    simp only [mul_one] at e1
    unfold wcov
    rw [e1, e f, e h, e (fun S => f S * h S)]
  have shift : wcov F.powerset (gw F φ') (bitX x u) (bitX x v) =
      sgn u * sgn v * wcov F.powerset (gw F φ') (dg F u) (dg F v) := by
    set cu := (1 - sgn u) / 2 - sgn u * regv x u with hcu
    set cv := (1 - sgn v) / 2 - sgn v * regv x v with hcv
    have eu : bitX x u = fun S => sgn u * dg F u S + cu := by
      funext S; simp only [bitX, hcu, hF]; ring
    have ev : bitX x v = fun S => sgn v * dg F v S + cv := by
      funext S; simp only [bitX, hcv, hF]; ring
    rw [← wcov_mul_mul, eu, ev]
    unfold wcov
    have a1 : ∀ (f : Finset (Sym2 (V n)) → ℝ) (c : ℝ), ∑ S ∈ F.powerset, gw F φ' S * (f S + c) =
        (∑ S ∈ F.powerset, gw F φ' S * f S) + c * ∑ S ∈ F.powerset, gw F φ' S := by
      intro f c
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have a2 : ∀ (f g : Finset (Sym2 (V n)) → ℝ) (c d : ℝ),
        ∑ S ∈ F.powerset, gw F φ' S * ((f S + c) * (g S + d)) =
        (∑ S ∈ F.powerset, gw F φ' S * (f S * g S)) + d * (∑ S ∈ F.powerset, gw F φ' S * f S) +
          c * (∑ S ∈ F.powerset, gw F φ' S * g S) + c * d * ∑ S ∈ F.powerset, gw F φ' S := by
      intro f g c d
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [a1, a1, a2]; ring
  rw [ext, shift]
  exact deg_cov_nonpos hl ha (fun w T => mul_nonneg (φ0 w T) (g'0 _ _))
    (fun w => (φg w).degFactor (g' w) (g'0 w)) sgn sgn_sq (sgn_supp hD) huv

/-! ## Facts on `ell` -/

variable (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n)

lemma wP_bounds (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n) : 0 ≤ wP n ∧ wP n < 1 := by
  unfold wP; constructor <;> linarith

lemma wdeg_Y (v : V n) : wdeg Y v = (bdem M v : ℝ) - wP n * wdeg x v := hD.Y_deg v

omit hpar in
lemma r_pos (hd : 0 < deltaP n) (v : V n) : 0 < wdeg Y v :=
  lt_of_lt_of_le (by positivity) (hD.Y_low v)

omit hpar in
lemma bdem_ge (v : V n) : 1 ≤ bdem M v ∧ bdem M v ≤ 2 := by
  have : deg M v ≤ 1 := hD.maximal.1.2 v
  unfold bdem
  omega

lemma bdem_hole {v : V n} (h : 1 < wdeg x v) : bdem M v = 2 := by
  have : v ∈ holes M := by
    by_contra c
    exact absurd (hD.x_covered v c) (not_le.2 h)
  have : deg M v = 0 := (mem_filter.1 this).2
  unfold bdem
  omega

/-- The grid: a degree below one is at most `1 - q`. -/
lemma grid_lt {v : V n} (h : wdeg x v < 1) : wdeg x v ≤ 1 - qP n := by
  choose j hj using hD.x_grid
  have e : wdeg x v = (∑ u, j s(v, u) : ℕ) * qP n := by
    unfold wdeg
    rw [Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun u _ => hj _
  have q0 := qP_pos n
  have K : (KP n : ℝ) * qP n = 1 := by
    unfold qP
    rw [mul_one_div, div_self (KP_pos n).ne']
  rw [e, ← K] at h ⊢
  have lt : (∑ u, j s(v, u)) < KP n := by
    have := (mul_lt_mul_iff_of_pos_right q0).1 h
    exact_mod_cast this
  have : ((∑ u, j s(v, u) : ℕ) : ℝ) + 1 ≤ KP n := by exact_mod_cast lt
  nlinarith

/-- A vertex of integer degree has `ell = 1` on the support. -/
lemma ell_fixed (hd : 0 < deltaP n) {v : V n} (h : wdeg x v = 0 ∨ wdeg x v = 1)
    {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) : ellF M Y x v S = 1 := by
  have reg : ¬ 1 < wdeg x v := by rcases h with h | h <;> rw [h] <;> norm_num
  have deg : dg (wsupp x) v S = wdeg x v := by
    have mean := tree_mean hD hpar v
    rw [← sum_bsupp hD hpar] at mean
    have total : ∑ T ∈ bsupp x par, treeW x par T = 1 := by
      have := sum_bsupp hD hpar (fun _ => 1)
      simp only [mul_one] at this
      rw [this]; exact treeW_sum hD hpar
    have pos : ∀ T ∈ bsupp x par, 0 < treeW x par T := fun T hT =>
      (treeW_nonneg hD hpar T).lt_of_ne' (mem_filter.1 hT).2
    rcases h with h | h
    · rw [h] at mean ⊢
      have z := (sum_eq_zero_iff_of_nonneg fun T hT => mul_nonneg (pos T hT).le
        (show 0 ≤ dg (wsupp x) v T by unfold dg; positivity)).1 mean S hS
      exact (mul_eq_zero.1 z).resolve_left (pos S hS).ne'
    · rw [h] at mean ⊢
      have le : ∀ T ∈ bsupp x par, 0 ≤ treeW x par T * (1 - dg (wsupp x) v T) := by
        intro T hT
        refine mul_nonneg (pos T hT).le ?_
        rcases (bsupp_deg hD hpar hT v).2 reg with q | q <;> rw [q] <;> norm_num
      have z : ∑ T ∈ bsupp x par, treeW x par T * (1 - dg (wsupp x) v T) = 0 := by
        rw [sum_congr rfl fun T _ => show treeW x par T * (1 - dg (wsupp x) v T) =
          treeW x par T - treeW x par T * dg (wsupp x) v T by ring, sum_sub_distrib, total, mean, sub_self]
      have z' := (sum_eq_zero_iff_of_nonneg le).1 z S hS
      have := (mul_eq_zero.1 z').resolve_left (pos S hS).ne'
      linarith
  unfold ellF
  rw [deg, ← wdeg_Y hD hpar, div_self (r_pos hD hd v).ne']

/-- Value of `ell / L` when the bit is `b`, with `L = 3 / q`. -/
noncomputable def hv (M : Finset (Sym2 (V n))) (Y x : Sym2 (V n) → ℝ) (v : V n) (b : ℝ) : ℝ :=
  if wdeg x v = 0 ∨ wdeg x v = 1 then qP n / 3
  else ((bdem M v : ℝ) - wP n * (regv x v + if sgn v = 1 then b else 1 - b)) / wdeg Y v * (qP n / 3)

lemma hv_bit (hd : 0 < deltaP n) (v : V n) {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) :
    hv M Y x v (bitX x v S) = ellF M Y x v S * (qP n / 3) := by
  unfold hv
  split_ifs with h h'
  · rw [ell_fixed hD hpar hd h hS, one_mul]
  · unfold ellF bitX
    rw [h']
    congr 4
    ring
  · unfold ellF bitX
    have m : sgn v = -1 := (sgn_cases v).resolve_left h'
    rw [m]
    congr 4
    ring

lemma hv_range (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n) (v : V n) {b : ℝ}
    (hb : b = 0 ∨ b = 1) : 0 ≤ hv M Y x v b ∧ hv M Y x v b ≤ 1 := by
  have q0 := qP_pos n
  have w := wP_bounds hD hpar hw hd
  have r0 := r_pos hD hd v
  unfold hv
  by_cases h : wdeg x v = 0 ∨ wdeg x v = 1
  · rw [if_pos h]; exact ⟨by positivity, by linarith⟩
  rw [if_neg h]
  obtain ⟨D, hDD⟩ : ∃ D, D = regv x v + (if sgn v = 1 then b else 1 - b) := ⟨_, rfl⟩
  rw [← hDD]
  have D' : D = regv x v + b ∨ D = regv x v + (1 - b) := by
    rw [hDD]; split_ifs <;> simp
  have D01 : regv x v ≤ D ∧ D ≤ regv x v + 1 := by
    rcases D' with e | e <;> rcases hb with c | c <;> rw [e, c] <;> constructor <;> norm_num
  have key : 0 ≤ (bdem M v : ℝ) - wP n * D ∧
      ((bdem M v : ℝ) - wP n * D) * (qP n / 3) ≤ wdeg Y v := by
    have b1 : (1 : ℝ) ≤ bdem M v := by exact_mod_cast (bdem_ge hD v).1
    have b2 : (bdem M v : ℝ) ≤ 2 := by exact_mod_cast (bdem_ge hD v).2
    have rY := wdeg_Y hD hpar v
    by_cases reg : 1 < wdeg x v
    · have e1 : regv x v = 1 := if_pos reg
      rw [e1] at D01
      have b3 : (bdem M v : ℝ) = 2 := by exact_mod_cast bdem_hole hD hpar reg
      have hole : v ∈ holes M := by
        by_contra c
        exact absurd (hD.x_covered v c) (not_le.2 reg)
      have up := hD.x_hole v hole
      have x0 : 0 ≤ wdeg x v := by linarith
      have m1 : wP n * D ≤ 2 := by
        have := mul_le_mul w.2.le (show D ≤ 2 by linarith) (by linarith) zero_le_one
        linarith
      have m2 : 0 ≤ wP n * D := mul_nonneg w.1 (by linarith)
      have m3 : wP n * wdeg x v ≤ wdeg x v := mul_le_of_le_one_left x0 w.2.le
      refine ⟨by linarith, ?_⟩
      have : ((bdem M v : ℝ) - wP n * D) * (qP n / 3) ≤ 2 * (1 / 108) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      rw [rY]; linarith
    · have e0 : regv x v = 0 := if_neg reg
      rw [e0, zero_add] at D01
      have lt : wdeg x v < 1 := lt_of_le_of_ne (not_lt.1 reg) fun c => h (Or.inr c)
      have gr := grid_lt hD hpar lt
      have x0 : 0 ≤ wdeg x v := sum_nonneg fun u _ => hD.x_weight.nonneg _
      have m1 : wP n * D ≤ 1 := mul_le_one₀ w.2.le D01.1 D01.2
      have m2 : 0 ≤ wP n * D := mul_nonneg w.1 D01.1
      have m3 : wP n * wdeg x v ≤ wdeg x v := mul_le_of_le_one_left x0 w.2.le
      refine ⟨by linarith, ?_⟩
      have : ((bdem M v : ℝ) - wP n * D) * (qP n / 3) ≤ 2 * (qP n / 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [rY]; linarith
  refine ⟨mul_nonneg (div_nonneg key.1 r0.le) (by positivity), ?_⟩
  rw [div_mul_eq_mul_div, div_le_one r0]
  exact key.2

/-- On the support `ell` lies in `[0, 3 / q]`. -/
lemma ell_range (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n) (v : V n)
    {S : Finset (Sym2 (V n))} (hS : S ∈ bsupp x par) :
    0 ≤ ellF M Y x v S ∧ ellF M Y x v S ≤ 3 / qP n := by
  have q0 := qP_pos n
  have := hv_range hD hpar hq hw hd v (bit_bsupp hD hpar v S hS)
  rw [hv_bit hD hpar hd v hS] at this
  constructor
  · exact nonneg_of_mul_nonneg_left this.1 (by positivity)
  · rw [le_div_iff₀ q0]
    nlinarith [this.2]

lemma tree_mean_ell (hd : 0 < deltaP n) (v : V n) :
    ∑ S ∈ (wsupp x).powerset, treeW x par S * ellF M Y x v S = 1 := by
  have r0 := (r_pos hD hd v).ne'
  have e : ∀ S, treeW x par S * ellF M Y x v S =
      ((bdem M v : ℝ) * treeW x par S - wP n * (treeW x par S * dg (wsupp x) v S)) / wdeg Y v := by
    intro S; unfold ellF; ring
  rw [sum_congr rfl fun S _ => e S, ← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, treeW_sum hD hpar,
    tree_mean hD hpar, mul_one, ← wdeg_Y hD hpar, div_self r0]

/-- **The concentration lemma for one rank**: `E (ell u * ell v) ≥ 1` for a free edge `uv`. -/
theorem treeW_mean_ell_mul (hd : 0 < deltaP n) {u v : V n} (huv : s(u, v) ∈ freeE M) :
    1 ≤ ∑ S ∈ (wsupp x).powerset, treeW x par S * (ellF M Y x u S * ellF M Y x v S) := by
  classical
  obtain ⟨φ, φ0, φg, φw⟩ := gibbs hD hpar
  have adj := (mem_freeE.1 huv).1
  have ne : u ≠ v := ((Q n).mem_edgeSet.1 adj).ne
  have opp : sgn u * sgn v = -1 := by
    have := Combined.sgn_adj adj
    rw [this, neg_mul, sgn_sq]
  have c := deg_cov_nonpos (supp_loopless hD) hD.x_forest φ0 φg sgn sgn_sq (sgn_supp hD) ne
  rw [opp] at c
  unfold wcov at c
  simp only [φw] at c
  rw [treeW_sum hD hpar, tree_mean hD hpar, tree_mean hD hpar, one_mul] at c
  have ru := r_pos hD hd u
  have rv := r_pos hD hd v
  set E := ∑ S ∈ (wsupp x).powerset, treeW x par S * (dg (wsupp x) u S * dg (wsupp x) v S) with hE
  have val : ∑ S ∈ (wsupp x).powerset, treeW x par S * (ellF M Y x u S * ellF M Y x v S) =
      1 + wP n ^ 2 * (E - wdeg x u * wdeg x v) / (wdeg Y u * wdeg Y v) := by
    have e : ∀ S, treeW x par S * (ellF M Y x u S * ellF M Y x v S) =
        ((bdem M u : ℝ) * bdem M v * treeW x par S
          - (bdem M u : ℝ) * wP n * (treeW x par S * dg (wsupp x) v S)
          - (bdem M v : ℝ) * wP n * (treeW x par S * dg (wsupp x) u S)
          + wP n ^ 2 * (treeW x par S * (dg (wsupp x) u S * dg (wsupp x) v S))) /
            (wdeg Y u * wdeg Y v) := by
      intro S; unfold ellF; ring
    rw [sum_congr rfl fun S _ => e S, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, treeW_sum hD hpar, tree_mean hD hpar,
      tree_mean hD hpar, ← hE]
    have eu := wdeg_Y hD hpar u
    have ev := wdeg_Y hD hpar v
    rw [one_add_div (mul_pos ru rv).ne', div_left_inj' (mul_pos ru rv).ne', eu, ev]
    ring
  rw [val]
  refine le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) ?_) (mul_pos ru rv).le)
  linarith

/-- **The concentration lemma for one rank**, products: concentration of `∑ c e * ell u * ell v` over a free matching.
-/
theorem treeW_prod_mgf (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n)
    (E0 : Finset (Sym2 (V n))) (hE : E0 ⊆ freeE M) (hm : ∀ v, deg E0 v ≤ 1) (c : Sym2 (V n) → ℝ) :
    ∑ S ∈ (wsupp x).powerset, treeW x par S *
        Real.exp (∑ e ∈ E0, c e * (prodEnds (fun v => ellF M Y x v S) e -
          ∑ T ∈ (wsupp x).powerset, treeW x par T * prodEnds (fun v => ellF M Y x v T) e)) ≤
      Real.exp (∑ e ∈ E0, (c e * (3 / qP n) ^ 2) ^ 2) := by
  classical
  have q0 := qP_pos n
  set L := 3 / qP n with hL
  have L0 : 0 < L := by rw [hL]; positivity
  have ends : ∀ e : E0, ∃ p : V n × V n, e.1 = s(p.1, p.2) ∧ sgn p.1 = 1 ∧ sgn p.2 = -1 := by
    rintro ⟨e, he⟩
    have adj := (mem_freeE.1 (hE he)).1
    induction e using Sym2.ind with
    | h a b =>
      have opp := Combined.sgn_adj adj
      rcases sgn_cases a with h | h
      · exact ⟨(a, b), rfl, h, by rw [h] at opp; linarith⟩
      · exact ⟨(b, a), Sym2.eq_swap, by rw [h] at opp; linarith, h⟩
  choose p pe peven podd using ends
  set B : E0 → Finset (V n) := fun e => {(p e).1, (p e).2} with hB
  set H : E0 → Finset (Sym2 (V n)) → ℝ := fun e S =>
    hv M Y x (p e).1 (bitX x (p e).1 S) * hv M Y x (p e).2 (bitX x (p e).2 S) with hH
  have uv : ∀ e, (p e).1 ≠ (p e).2 := by
    intro e c'
    have a := peven e
    have b := podd e
    rw [c'] at a
    linarith
  have mem : ∀ (e : E0) (z : V n), z ∈ B e → z ∈ e.1 := by
    intro e z hz
    simp only [hB, mem_insert, mem_singleton] at hz
    rw [pe e, Sym2.mem_iff]
    exact hz
  have disj : Set.PairwiseDisjoint (Set.univ : Set E0) B := by
    intro e _ f _ ne
    refine disjoint_left.2 fun z ze zf => ne (Subtype.ext ?_)
    have h1 : e.1 ∈ E0.filter (fun e => z ∈ e) := mem_filter.2 ⟨e.2, mem e z ze⟩
    have h2 : f.1 ∈ E0.filter (fun e => z ∈ e) := mem_filter.2 ⟨f.2, mem f z zf⟩
    exact card_le_one.1 (hm z) _ h1 _ h2
  have w0 : ∀ S ∈ bsupp x par, 0 ≤ treeW x par S := fun S _ => treeW_nonneg hD hpar S
  have nc : ∀ (U : Finset (V n)) (β : V n → ℝ) (u v : V n), u ≠ v →
      wcov (bsupp x par) (cw (treeW x par) (bitX x) U β) (bitX x u) (bitX x v) ≤ 0 := by
    intro U β u v huv
    have := bit_nc hD hpar (fun _ _ => 1) (fun _ _ => zero_le_one) U β u v huv
    simpa only [prod_const_one, mul_one] using this
  have range : ∀ (v : V n), ∀ S ∈ bsupp x par,
      0 ≤ hv M Y x v (bitX x v S) ∧ hv M Y x v (bitX x v S) ≤ 1 :=
    fun v S hS => hv_range hD hpar hq hw hd v (bit_bsupp hD hpar v S hS)
  have mono : ∀ e : E0, hv M Y x (p e).1 1 ≤ hv M Y x (p e).1 0 ∧
      hv M Y x (p e).2 0 ≤ hv M Y x (p e).2 1 := by
    intro e
    have w := wP_bounds hD hpar hw hd
    have key : ∀ (z : V n) (a b : ℝ), (bdem M z : ℝ) - wP n * a ≤ (bdem M z : ℝ) - wP n * b →
        ((bdem M z : ℝ) - wP n * a) / wdeg Y z * (qP n / 3) ≤
          ((bdem M z : ℝ) - wP n * b) / wdeg Y z * (qP n / 3) := fun z a b h =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (r_pos hD hd z).le) (by positivity)
    have m1 : sgn (p e).2 ≠ 1 := by rw [podd e]; norm_num
    constructor
    · unfold hv
      by_cases h : wdeg x (p e).1 = 0 ∨ wdeg x (p e).1 = 1
      · rw [if_pos h, if_pos h]
      rw [if_neg h, if_neg h, if_pos (peven e), if_pos (peven e)]
      refine key _ _ _ ?_
      have := mul_le_mul_of_nonneg_left (show regv x (p e).1 + 0 ≤ regv x (p e).1 + 1 by linarith) w.1
      linarith
    · unfold hv
      by_cases h : wdeg x (p e).2 = 0 ∨ wdeg x (p e).2 = 1
      · rw [if_pos h, if_pos h]
      rw [if_neg h, if_neg h, if_neg m1, if_neg m1]
      refine key _ _ _ ?_
      have := mul_le_mul_of_nonneg_left
        (show regv x (p e).2 + (1 - 1) ≤ regv x (p e).2 + (1 - 0) by linarith) w.1
      linarith
  have var : ∀ e, VarOK (bsupp x par) (treeW x par) (bitX x) (B e) (H e) := by
    intro e
    set u := (p e).1
    set v := (p e).2
    set mu := hv M Y x u 1 with hmu
    set tu := hv M Y x u 0 - hv M Y x u 1 with htu
    set mv := hv M Y x v 0 with hmv
    set tv := hv M Y x v 1 - hv M Y x v 0 with htv
    have r := fun z b (hb : b = (0 : ℝ) ∨ b = 1) => hv_range hD hpar hq hw hd z hb
    have main := var_prod (s := bsupp x par) (w := treeW x par) (X := bitX x) w0
      (bit_bsupp hD hpar) nc (uv e) (mu := mu) (tu := tu) (mv := mv) (tv := tv)
      (r u 1 (Or.inr rfl)).1 (sub_nonneg.2 (mono e).1) (r v 0 (Or.inl rfl)).1
      (sub_nonneg.2 (mono e).2) (by rw [hmu, htu]; have := (r u 0 (Or.inl rfl)).2; linarith)
      (by rw [hmv, htv]; have := (r v 1 (Or.inr rfl)).2; linarith)
    have eq : ∀ S ∈ bsupp x par, H e S =
        (mu + tu * (1 - bitX x u S)) * (mv + tv * bitX x v S) := by
      intro S hS
      simp only [hH, hmu, htu, hmv, htv]
      congr 1
      · rcases bit_bsupp hD hpar u S hS with a | a <;> rw [show bitX x (p e).1 S = bitX x u S from rfl, a] <;> ring
      · rcases bit_bsupp hD hpar v S hS with a | a <;> rw [show bitX x (p e).2 S = bitX x v S from rfl, a] <;> ring
    have mean : ∀ W : Finset (Sym2 (V n)) → ℝ, wmean (bsupp x par) W (H e) =
        wmean (bsupp x par) W (fun S => (mu + tu * (1 - bitX x u S)) * (mv + tv * bitX x v S)) := by
      intro W
      unfold wmean
      congr 1
      exact sum_congr rfl fun S hS => by rw [eq S hS]
    intro U β z hz zB z0 z1
    rw [mean, mean]
    exact main U β z hz zB z0 z1
  have key := reveal_terms (s := bsupp x par) (w := treeW x par) (X := bitX x) w0 (bit_bsupp hD hpar)
    (fun S hS _ => bit_sum hD hpar S hS) nc B disj H
    (fun e S _ T _ h => by
      simp only [hH]
      rw [h (p e).1 (mem_insert_self _ _), h (p e).2 (mem_insert_of_mem (mem_singleton_self _))])
    (fun e S hS T hT => by
      have a : H e S ≤ 1 := mul_le_one₀ (range _ S hS).2 (range _ S hS).1 (range _ S hS).2
      have b : 0 ≤ H e T := mul_nonneg (range _ T hT).1 (range _ T hT).1
      linarith)
    var (fun e => c e.1 * L ^ 2)
  have total : ∑ S ∈ bsupp x par, treeW x par S = 1 := by
    have := sum_bsupp hD hpar (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact treeW_sum hD hpar
  have val : ∀ e : E0, ∀ S ∈ bsupp x par,
      prodEnds (fun v => ellF M Y x v S) e.1 = L ^ 2 * H e S := by
    intro e S hS
    have E : prodEnds (fun v => ellF M Y x v S) e.1 =
        ellF M Y x (p e).1 S * ellF M Y x (p e).2 S := by
      conv_lhs => rw [pe e]
      rfl
    rw [E]
    simp only [hH]
    rw [hv_bit hD hpar hd _ hS, hv_bit hD hpar hd _ hS, hL]
    field_simp
  have meanv : ∀ e : E0, ∑ T ∈ (wsupp x).powerset, treeW x par T * prodEnds (fun v => ellF M Y x v T) e.1 =
      L ^ 2 * wmean (bsupp x par) (treeW x par) (H e) := by
    intro e
    rw [← sum_bsupp hD hpar, wmean, total, div_one, mul_sum]
    exact sum_congr rfl fun T hT => by rw [val e T hT]; ring
  rw [total, one_mul] at key
  rw [← sum_bsupp hD hpar]
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine sum_congr rfl fun S hS => ?_
    congr 2
    rw [← sum_coe_sort E0]
    refine sum_congr rfl fun e _ => ?_
    rw [val e S hS, meanv e]; ring
  · congr 1
    rw [← sum_coe_sort E0 (fun e => (c e * L ^ 2) ^ 2)]
    refine sum_congr rfl fun e _ => ?_
    simp only [hB]
    rw [card_pair (uv e)]
    push_cast; ring

end Combined.Draw
