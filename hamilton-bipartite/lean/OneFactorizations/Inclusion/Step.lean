module

public import OneFactorizations.Inclusion.Local

@[expose] public section

/-!
# One step of the recursion: the chord `uv` from the chord `bv` at the end of the path `u a b`
-/

namespace OneFactorizations.Inclusion

open Finset
open scoped Classical

noncomputable section

variable {N j M : ℕ}

/-- The chord `uv` has its expected first order value, up to a relative error `η`. -/
def Rb (N j : ℕ) (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) (u v : Fin N) (η : ℝ) : Prop :=
  V.card ≤ M ∧ |W j (insert s(u, v) E)
      - pr N j * (1 - ((dg' E u : ℝ) + dg' E v) * de N j) * W j E| ≤ pr N j * η * W j E

lemma theta {y p m w α : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hα : 0 ≤ α)
    (h : |y - p * m * w| ≤ p * α * w) : ∃ t, |t| ≤ α ∧ y = p * (m + t) * w := by
  rcases hw.eq_or_lt with hw0 | hw0
  · subst hw0
    simp only [mul_zero, sub_zero] at h
    exact ⟨0, by simpa using hα, by rw [abs_nonpos_iff.1 h, mul_zero]⟩
  refine ⟨y / (p * w) - m, ?_, by field_simp; ring⟩
  have e : y / (p * w) - m = (y - p * m * w) / (p * w) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hp hw0), div_le_iff₀ (mul_pos hp hw0)]
  nlinarith

lemma prod_pert {a b s t α B : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ B) (hs : |s| ≤ α) (ht : |t| ≤ α)
    (hα : α ≤ 1) (hB : 1 ≤ B) : |(a + s) * (b + t) - a * b| ≤ (2 * B + 1) * α := by
  have hα0 : 0 ≤ α := (abs_nonneg _).trans hs
  have e : (a + s) * (b + t) - a * b = a * t + s * b + s * t := by ring
  rw [e]
  have h1 : |a * t| ≤ 1 * α := by
    rw [abs_mul]; exact mul_le_mul ha ht (abs_nonneg _) (by norm_num)
  have h2 : |s * b| ≤ α * B := by
    rw [abs_mul]; exact mul_le_mul hs hb (abs_nonneg _) hα0
  have h3 : |s * t| ≤ α * 1 := by
    rw [abs_mul]; exact mul_le_mul hs (ht.trans hα) (abs_nonneg _) hα0
  have := abs_add_le (a * t + s * b) (s * t)
  have := abs_add_le (a * t) (s * b)
  have := mul_le_mul_of_nonneg_right hB hα0
  nlinarith

/-- The algebra of one step. -/
lemma step_algebra {p g h δ m X e η α μ t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hδ0 : 0 ≤ δ) (hg : g + δ ≤ m)
    (hh : h + δ ≤ m) (hm : m ≤ 1 / 2) (hX0 : 0 ≤ X) (hX : X ≤ 64) (he : |e| ≤ η) (hη : η ≤ 80)
    (hα1 : α ≤ 1) (hμ : μ = 1 - g - h)
    (ht1 : |t1| ≤ α) (ht2 : |t2| ≤ α) (ht3 : |t3| ≤ α) (ht4 : |t4| ≤ α) (ht5 : |t5| ≤ α)
    (ht6 : |t6| ≤ α) (ht7 : |t7| ≤ α) (ht8 : |t8| ≤ α) (ht9 : |t9| ≤ α)
    (hid : X * (1 + t1 - p * ((1 - (g + δ) + t2) * (1 - δ + t3))
          - p * ((1 - (h + δ) + t4) * (1 - δ + t5))
          + p * ((1 - (g + δ) + t2) * (1 - (h + δ) + t8)))
        = (1 - g + t6) * (1 - h + t7) - p * (1 - (h + δ) + e) * ((1 - g + t6) * (1 - δ + t9))) :
    |X - μ| ≤ 2 * p * η + 1100 * α + 20 * m ^ 2 := by
  have hα0 : 0 ≤ α := (abs_nonneg _).trans ht1
  have hη0 : 0 ≤ η := (abs_nonneg _).trans he
  have hδm : δ ≤ m := by linarith
  have hgm : g ≤ m := by linarith
  have hhm : h ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have A : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → |1 - x| ≤ 1 := by
    intro x h0 h1; rw [abs_le]; constructor <;> linarith
  have a1 := A (g + δ) (by positivity) (by linarith)
  have a2 := A (h + δ) (by positivity) (by linarith)
  have a3 := A δ hδ0 (by linarith)
  have a4 := A g hg0 (by linarith)
  have a5 := A h hh0 (by linarith)
  set Q' := 1 + t1 - p * ((1 - (g + δ) + t2) * (1 - δ + t3))
    - p * ((1 - (h + δ) + t4) * (1 - δ + t5))
    + p * ((1 - (g + δ) + t2) * (1 - (h + δ) + t8)) with hQ'
  set Q0 := 1 - p * ((1 - (g + δ)) * (1 - δ)) - p * ((1 - (h + δ)) * (1 - δ))
    + p * ((1 - (g + δ)) * (1 - (h + δ))) with hQ0
  have q1 := prod_pert a1 a3 ht2 ht3 hα1 le_rfl
  have q2 := prod_pert a2 a3 ht4 ht5 hα1 le_rfl
  have q3 := prod_pert a1 a2 ht2 ht8 hα1 le_rfl
  have hQQ : |Q0 - Q'| ≤ 6 * α := by
    have e1 : Q0 - Q' = -t1
        + p * ((1 - (g + δ) + t2) * (1 - δ + t3) - (1 - (g + δ)) * (1 - δ))
        + p * ((1 - (h + δ) + t4) * (1 - δ + t5) - (1 - (h + δ)) * (1 - δ))
        - p * ((1 - (g + δ) + t2) * (1 - (h + δ) + t8) - (1 - (g + δ)) * (1 - (h + δ))) := by
      rw [hQ0, hQ']; ring
    have B : ∀ z : ℝ, |z| ≤ (2 * 1 + 1) * α → |p * z| ≤ 3 / 2 * α := by
      intro z hz
      rw [abs_mul, abs_of_nonneg hp0]
      have := mul_le_mul hp hz (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    rw [e1]
    have b1 := abs_le.1 (B _ q1)
    have b2 := abs_le.1 (B _ q2)
    have b3 := abs_le.1 (B _ q3)
    have b0 := abs_le.1 ht1
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have hQ0low : 1 / 2 ≤ Q0 := by
    have e1 : Q0 = 1 - p * (1 - δ * (2 - (g + δ) - (h + δ)) - (g + δ) * (h + δ)) := by
      rw [hQ0]; ring
    have h1 : 0 ≤ δ * (2 - (g + δ) - (h + δ)) := mul_nonneg hδ0 (by linarith)
    have h2 : 0 ≤ (g + δ) * (h + δ) := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 - δ * (2 - (g + δ) - (h + δ)) - (g + δ) * (h + δ) ≤ 1 by linarith) hp0
    rw [e1]; linarith
  have r1 := prod_pert a4 a5 ht6 ht7 hα1 le_rfl
  have r2 := prod_pert a4 a3 ht6 ht9 hα1 le_rfl
  set P' := (1 - g + t6) * (1 - δ + t9) with hP'
  have hP'b : |P' - (1 - g) * (1 - δ)| ≤ 3 * α := by
    refine r2.trans_eq ?_; ring
  have hce : |1 - (h + δ) + e| ≤ 81 := by
    have := abs_add_le (1 - (h + δ)) e
    linarith
  set Δ := (1 - g) * (1 - h) - p * (1 - (h + δ)) * ((1 - g) * (1 - δ)) - Q0 * μ with hΔ
  have hΔb : |Δ| ≤ 10 * m ^ 2 := by
    have e1 : Δ = g * h - p * (-(h * δ) + 2 * (g * h) - g * h * δ + h * δ ^ 2 - g ^ 2 * h
        - g * h ^ 2) := by
      rw [hΔ, hQ0, hμ]; ring
    have m2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ m → y ≤ m → 0 ≤ x * y ∧ x * y ≤ m ^ 2 :=
      fun x y hx hy hxm hym => ⟨mul_nonneg hx hy, by rw [sq]; exact mul_le_mul hxm hym hy hm0⟩
    have m3 : ∀ x y : ℝ, 0 ≤ x → x ≤ m ^ 2 → 0 ≤ y → y ≤ m → 0 ≤ x * y ∧ x * y ≤ m ^ 2 := by
      intro x y hx hxm hy hym
      refine ⟨mul_nonneg hx hy, ?_⟩
      have := mul_le_mul hxm (show y ≤ 1 by linarith) hy (sq_nonneg m)
      linarith
    have c1 := m2 g h hg0 hh0 hgm hhm
    have c2 := m2 h δ hh0 hδ0 hhm hδm
    have c3 := m3 (g * h) δ c1.1 c1.2 hδ0 hδm
    have c4 := m3 (h * δ) δ c2.1 c2.2 hδ0 hδm
    have c5 := m3 (g * h) g c1.1 c1.2 hg0 hgm
    have c6 := m3 (g * h) h c1.1 c1.2 hh0 hhm
    have e4 : h * δ ^ 2 = h * δ * δ := by ring
    have e5 : g ^ 2 * h = g * h * g := by ring
    have e6 : g * h ^ 2 = g * h * h := by ring
    set z := -(h * δ) + 2 * (g * h) - g * h * δ + h * δ ^ 2 - g ^ 2 * h - g * h ^ 2 with hz
    have hzb : |z| ≤ 8 * m ^ 2 := by
      rw [abs_le, hz, e4, e5, e6]
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2,
        c6.1, c6.2]
    have hpz : |p * z| ≤ 4 * m ^ 2 := by
      rw [abs_mul, abs_of_nonneg hp0]
      have := mul_le_mul hp hzb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have b1 := abs_le.1 hpz
    have := sq_nonneg m
    rw [e1, abs_le]
    constructor <;> linarith [c1.1, c1.2, b1.1, b1.2]
  have main : Q0 * (X - μ) = X * (Q0 - Q')
      + (((1 - g + t6) * (1 - h + t7) - (1 - g) * (1 - h))
        - p * ((1 - (h + δ) + e) * (P' - (1 - g) * (1 - δ))))
      + Δ - p * e * ((1 - g) * (1 - δ)) := by
    rw [hΔ]; linear_combination hid
  have T1 : |X * (Q0 - Q')| ≤ 384 * α := by
    rw [abs_mul, abs_of_nonneg hX0]
    have := mul_le_mul hX hQQ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 64)
    linarith
  have T2 : |p * ((1 - (h + δ) + e) * (P' - (1 - g) * (1 - δ)))| ≤ 122 * α := by
    rw [abs_mul, abs_of_nonneg hp0, abs_mul]
    have h1 := mul_le_mul hce hP'b (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 81)
    have := mul_le_mul hp h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have T3 : |p * e * ((1 - g) * (1 - δ))| ≤ p * η := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0]
    have h1 : |1 - g| * |1 - δ| ≤ 1 := mul_le_one₀ a4 (abs_nonneg _) a3
    have h2 := mul_le_mul_of_nonneg_left he hp0
    exact (mul_le_of_le_one_right (mul_nonneg hp0 (abs_nonneg _)) h1).trans h2
  have r1' : |(1 - g + t6) * (1 - h + t7) - (1 - g) * (1 - h)| ≤ 3 * α := by
    refine r1.trans_eq ?_; ring
  have hsum : |Q0 * (X - μ)| ≤ 509 * α + 10 * m ^ 2 + p * η := by
    rw [main, abs_le]
    have b1 := abs_le.1 T1
    have b2 := abs_le.1 T2
    have b3 := abs_le.1 T3
    have b4 := abs_le.1 r1'
    have b5 := abs_le.1 hΔb
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Q0)] at hsum
  have h5 := mul_le_mul_of_nonneg_right hQ0low (abs_nonneg (X - μ))
  linarith

set_option maxHeartbeats 1600000 in
lemma step {ε η : ℝ} (hB : Big N j M) (hε : 0 ≤ ε) (hC : ChordBound N j M ε)
    (hα : al N j M ε ≤ 1) (hmd : (M : ℝ) * de N j ≤ 1 / 2) (hp : pr N j ≤ 1 / 2)
    {V : Finset (Fin N)} {E} (hV : V.card + 4 ≤ M) (h : Good V E) {u v a b : Fin N} (hu : u ∈ V)
    (hv : v ∈ V) (huv : u ≠ v) (hE : s(u, v) ∉ E) (hab : a ≠ b) (ha : a ∉ V) (hb : b ∉ V)
    (hη0 : 0 ≤ η) (hη : η ≤ 80)
    (hR : Rb (M := M) N j (insert a (insert b V)) (insert s(a, b) (insert s(u, a) E)) b v η) :
    Rb (M := M) N j V E u v
      (2 * pr N j * η + 1100 * al N j M ε + 20 * (M : ℝ) ^ 2 * de N j ^ 2) := by
  refine ⟨by omega, ?_⟩
  have hp0 := hB.p_pos
  have hδ0 := hB.de_nonneg
  have hw := W_nonneg (j := j) E
  have hα0 : 0 ≤ al N j M ε := by unfold al; positivity
  have hua : u ≠ a := fun e => ha (e ▸ hu)
  have hub : u ≠ b := fun e => hb (e ▸ hu)
  have hva : v ≠ a := fun e => ha (e ▸ hv)
  have hvb : v ≠ b := fun e => hb (e ▸ hv)
  have h1' : Good V (insert s(u, v) E) := h.insert huv hu hv
  have mem : ∀ z : Fin N, ∀ w ∈ V, w ∈ insert z V := fun z w hw => mem_insert_of_mem hw
  have cardi : ∀ z : Fin N, (insert z V).card ≤ M := fun z => (card_insert_le _ _).trans (by omega)
  have cV : V.card ≤ M := by omega
  have g2 : Good (insert a V) (insert s(u, a) (insert s(u, v) E)) :=
    (h1'.mono (subset_insert _ _)).insert hua (mem a u hu) (mem_insert_self _ _)
  have g3 : Good (insert b V) (insert s(v, b) (insert s(u, v) E)) :=
    (h1'.mono (subset_insert _ _)).insert hvb (mem b v hv) (mem_insert_self _ _)
  have g4 : Good (insert a V) (insert s(u, a) E) :=
    (h.mono (subset_insert _ _)).insert hua (mem a u hu) (mem_insert_self _ _)
  -- the new edges are not already there
  have uaE : s(u, a) ∉ E := h.notMem ha
  have vbE : s(v, b) ∉ E := h.notMem hb
  have abE : s(a, b) ∉ E := fun he => ha ((h _ he).2 a (Sym2.mem_mk_left _ _))
  have uaE1 : s(u, a) ∉ insert s(u, v) E := h1'.notMem ha
  have vbE1 : s(v, b) ∉ insert s(u, v) E := h1'.notMem hb
  have abE4 : s(a, b) ∉ insert s(u, a) E := g4.notMem (by simp [hb, hab.symm])
  have vbE4 : s(v, b) ∉ insert s(u, a) E := g4.notMem (by simp [hb, hab.symm])
  -- degrees
  set f := dg' E u with hf
  set k := dg' E v with hk
  have du1 : dg' (insert s(u, v) E) u = f + 1 := by rw [dg'_insert hE, if_pos (Or.inl rfl)]
  have dv1 : dg' (insert s(u, v) E) v = k + 1 := by rw [dg'_insert hE, if_pos (Or.inr rfl)]
  have da : dg' (insert s(u, a) (insert s(u, v) E)) a = 1 := by
    rw [dg'_insert uaE1, if_pos (Or.inr rfl), dg'_out h1' ha]
  have db : dg' (insert s(v, b) (insert s(u, v) E)) b = 1 := by
    rw [dg'_insert vbE1, if_pos (Or.inr rfl), dg'_out h1' hb]
  have dv2 : dg' (insert s(u, a) (insert s(u, v) E)) v = k + 1 := by
    rw [dg'_insert uaE1, if_neg (by simp [huv.symm, hva]), add_zero, dv1]
  have dv4 : dg' (insert s(u, a) E) v = k := by
    rw [dg'_insert uaE, if_neg (by simp [huv.symm, hva]), add_zero]
  have da4 : dg' (insert s(u, a) E) a = 1 := by
    rw [dg'_insert uaE, if_pos (Or.inr rfl), dg'_out h ha]
  have db6 : dg' (insert s(a, b) (insert s(u, a) E)) b = 1 := by
    rw [dg'_insert abE4, if_pos (Or.inr rfl), dg'_out g4 (by simp [hb, hab.symm])]
  have dv6 : dg' (insert s(a, b) (insert s(u, a) E)) v = k := by
    rw [dg'_insert abE4, if_neg (by simp [hva, hvb]), add_zero, dv4]
  -- crude bound on the chord
  have crude := chord_crude (j := j) hB hV h hu hv huv hE
  set x := W j (insert s(u, v) E) with hxdef
  have hx : 0 ≤ x := W_nonneg _
  -- the estimates
  have T1 := disj hB hε hC cV h1' hab ha hb
  have P2 := pend hB hε hC cV h1' hu ha
  have P2' := pend hB hε hC (cardi a) g2 (v := a) (a := b) (mem_insert_self _ _)
    (by simp [hb, hab.symm])
  have P3 := pend hB hε hC cV h1' hv hb
  have P3' := pend hB hε hC (cardi b) g3 (v := b) (a := a) (mem_insert_self _ _)
    (by simp [ha, hab])
  have P4 := pend hB hε hC cV h hu ha
  have P4' := pend hB hε hC (cardi a) g4 (v := v) (a := b) (mem a v hv) (by simp [hb, hab.symm])
  have P5 := pend hB hε hC (cardi a) g2 (v := v) (a := b) (mem a v hv) (by simp [hb, hab.symm])
  have P6 := pend hB hε hC (cardi a) g4 (v := a) (a := b) (mem_insert_self _ _)
    (by simp [hb, hab.symm])
  have P7 := hR.2
  rw [du1, ← hxdef] at P2
  rw [da, Nat.cast_one, one_mul] at P2'
  rw [dv1, ← hxdef] at P3
  rw [db, Nat.cast_one, one_mul, Sym2.eq_swap (a := b) (b := a)] at P3'
  rw [← hf] at P4
  rw [dv4] at P4'
  rw [dv2] at P5
  rw [da4, Nat.cast_one, one_mul] at P6
  rw [db6, dv6, Sym2.eq_swap (a := b) (b := v), Nat.cast_one] at P7
  have T1' : |W j (insert s(a, b) (insert s(u, v) E)) - pr N j * 1 * x|
      ≤ pr N j * al N j M ε * x := by rwa [mul_one]
  obtain ⟨t1, ht1, e1⟩ := theta hp0 hx hα0 T1'
  obtain ⟨t2, ht2, e2⟩ := theta hp0 hx hα0 P2
  obtain ⟨t3, ht3, e3⟩ := theta hp0 (W_nonneg _) hα0 P2'
  obtain ⟨t4, ht4, e4⟩ := theta hp0 hx hα0 P3
  obtain ⟨t5, ht5, e5⟩ := theta hp0 (W_nonneg _) hα0 P3'
  obtain ⟨t6, ht6, e6⟩ := theta hp0 hw hα0 P4
  obtain ⟨t7, ht7, e7⟩ := theta hp0 (W_nonneg _) hα0 P4'
  obtain ⟨t8, ht8, e8⟩ := theta hp0 (W_nonneg _) hα0 P5
  obtain ⟨t9, ht9, e9⟩ := theta hp0 (W_nonneg _) hα0 P6
  obtain ⟨e, he, e10'⟩ : ∃ e, |e| ≤ η ∧ W j (insert s(v, b) (insert s(a, b) (insert s(u, a) E)))
      - pr N j * (1 - ((1 : ℝ) + k) * de N j) * W j (insert s(a, b) (insert s(u, a) E))
      = pr N j * e * W j (insert s(a, b) (insert s(u, a) E)) := by
    have : |(W j (insert s(v, b) (insert s(a, b) (insert s(u, a) E)))
        - pr N j * (1 - ((1 : ℝ) + k) * de N j) * W j (insert s(a, b) (insert s(u, a) E)))
        - pr N j * 0 * W j (insert s(a, b) (insert s(u, a) E))|
        ≤ pr N j * η * W j (insert s(a, b) (insert s(u, a) E)) := by
      rw [mul_zero, zero_mul, sub_zero]; exact P7
    obtain ⟨e, he, hy⟩ := theta hp0 (W_nonneg _) hη0 this
    exact ⟨e, he, by rw [hy, zero_add]⟩
  have e10 := e10'
  rw [sub_eq_iff_eq_add] at e10
  -- the identity of the 2-switch
  have sw := switching (j := j) huv hab hua hub hva hvb (E := E) hE abE uaE vbE
  have expand : W j (insert s(a, b) (insert s(u, v) E))
      - W j (insert s(a, b) (insert s(u, a) (insert s(u, v) E)))
      - W j (insert s(a, b) (insert s(v, b) (insert s(u, v) E)))
      + W j (insert s(v, b) (insert s(u, a) (insert s(u, v) E)))
      = W j (insert s(v, b) (insert s(u, a) E))
        - W j (insert s(v, b) (insert s(a, b) (insert s(u, a) E))) := by
    unfold W
    rw [← sub_eq_zero] at sw ⊢
    rw [← sum_sub_distrib] at sw
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun G _ => ?_) sw
    simp only [has_insert]
    ring
  set μ := 1 - ((f : ℝ) + k) * de N j with hμ
  have hgoal : W j (insert s(u, v) E) - pr N j * μ * W j E = x - pr N j * μ * W j E := rfl
  rcases hw.eq_or_lt with hw0 | hw0
  · have : x = 0 := le_antisymm (hw0 ▸ W_insert_le _ _) hx
    rw [this, ← hw0]; simp
  set p := pr N j with hpdef
  set X := x / (p * W j E) with hX
  have hxX : x = p * X * W j E := by rw [hX]; field_simp
  have hf1 : (f : ℝ) + 1 ≤ M := by
    have := dg'_lt h hu
    exact_mod_cast (by omega : f + 1 ≤ M)
  have hk1 : (k : ℝ) + 1 ≤ M := by
    have := dg'_lt h hv
    exact_mod_cast (by omega : k + 1 ≤ M)
  have cf : ((f + 1 : ℕ) : ℝ) = f + 1 := by push_cast; ring
  have ck : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  rw [cf] at e2
  rw [ck] at e4 e8
  have main := step_algebra (p := p) (g := f * de N j) (h := k * de N j) (δ := de N j)
    (m := M * de N j) (X := X) (e := e) (η := η) (α := al N j M ε) (μ := μ)
    (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (t7 := t7) (t8 := t8)
    (t9 := t9) hp0.le hp (by positivity) (by positivity) hδ0
    (by have := mul_le_mul_of_nonneg_right hf1 hδ0; linarith)
    (by have := mul_le_mul_of_nonneg_right hk1 hδ0; linarith) hmd
    (div_nonneg hx (mul_nonneg hp0.le hw)) (by rw [hX, div_le_iff₀ (mul_pos hp0 hw0)]; linarith)
    he hη hα (by rw [hμ]; ring) ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ?_
  swap
  · rw [e10, e1, e3, e5, e8, e9, e2, e4, e7, e6, hxX] at expand
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp0.ne') hw0.ne') ?_
    have c : (f : ℝ) * de N j + de N j = (f + 1) * de N j := by ring
    have c' : (k : ℝ) * de N j + de N j = (k + 1) * de N j := by ring
    rw [c, c']
    linear_combination expand
  have e11 : x - p * μ * W j E = p * W j E * (X - μ) := by rw [hxX]; ring
  rw [e11, abs_mul, abs_of_nonneg (mul_nonneg hp0.le hw)]
  have := mul_le_mul_of_nonneg_left main (mul_nonneg hp0.le hw)
  refine this.trans_eq ?_
  ring

end

end OneFactorizations.Inclusion
