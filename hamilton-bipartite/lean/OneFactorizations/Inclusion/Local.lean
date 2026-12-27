module

public import OneFactorizations.Inclusion.Basic

@[expose] public section

/-!
# Local estimates: trivial bounds, pendant and disjoint edges, one step of the 2-switch
-/

namespace OneFactorizations.Inclusion

open Finset
open scoped Classical

noncomputable section

variable {N j M : ℕ}

/-- The density `j / (N - 1)`. -/
def pr (N j : ℕ) : ℝ := j / ((N : ℝ) - 1)

/-- `1/j - 1/(N-1)`. -/
def de (N j : ℕ) : ℝ := 1 / j - 1 / ((N : ℝ) - 1)

/-- Standing size conditions. -/
structure Big (N j M : ℕ) : Prop where
  j1 : 1 ≤ j
  jN : j + 1 ≤ N
  MN : 8 * M + 8 ≤ N
  M1 : 1 ≤ M

lemma Big.d_pos (h : Big N j M) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast (by have := h.MN; omega : 2 ≤ N)
  linarith

lemma Big.p_pos (h : Big N j M) : 0 < pr N j :=
  div_pos (by exact_mod_cast h.j1) h.d_pos

lemma Big.p_le_one (h : Big N j M) : pr N j ≤ 1 := by
  rw [pr, div_le_one h.d_pos]
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast h.jN
  linarith

lemma Big.de_nonneg (h : Big N j M) : 0 ≤ de N j := by
  have h1 : (0 : ℝ) < j := by exact_mod_cast h.j1
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast h.jN
  rw [de, sub_nonneg]
  exact one_div_le_one_div_of_le h1 (by linarith)

lemma Big.de_le (h : Big N j M) : de N j ≤ 1 / j := by
  have := h.d_pos
  rw [de]
  have : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  linarith

lemma dg'_insert {E : Finset (Sym2 (Fin N))} {a b : Fin N} (h : s(a, b) ∉ E) (x : Fin N) :
    dg' (insert s(a, b) E) x = dg' E x + if x = a ∨ x = b then 1 else 0 := by
  unfold dg'
  rw [filter_insert]
  by_cases hx : x = a ∨ x = b
  · rw [if_pos (Sym2.mem_iff.2 hx), if_pos hx, card_insert_of_notMem]
    exact fun hm => h (mem_filter.1 hm).1
  · rw [if_neg (fun h' => hx (Sym2.mem_iff.1 h')), if_neg hx, add_zero]

lemma dg'_out {V : Finset (Fin N)} {E} (h : Good V E) {a : Fin N} (ha : a ∉ V) : dg' E a = 0 := by
  rw [dg', card_eq_zero, filter_eq_empty_iff]
  exact fun e he hm => ha ((h e he).2 a hm)

lemma dg'_lt {V : Finset (Fin N)} {E} (h : Good V E) {v : Fin N} (hv : v ∈ V) :
    dg' E v + 1 ≤ V.card := by
  have := card_chords h hv
  omega

lemma exists_two {V : Finset (Fin N)} (h : V.card + 2 ≤ N) :
    ∃ a b : Fin N, a ≠ b ∧ a ∉ V ∧ b ∉ V := by
  have : 1 < Vᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 this
  exact ⟨a, b, hab, mem_compl.1 ha, mem_compl.1 hb⟩

/-! ## Trivial bounds -/

lemma pendant_le {V : Finset (Fin N)} {E} (h : Good V E) {v a : Fin N} (hv : v ∈ V) (ha : a ∉ V) :
    ((N - V.card : ℕ) : ℝ) * W j (insert s(v, a) E) ≤ j * W j E := by
  rw [← pendant_identity h hv ha]
  have h1 : 0 ≤ (dg' E v : ℝ) * W j E := mul_nonneg (Nat.cast_nonneg _) (W_nonneg _)
  have h2 : 0 ≤ ∑ y ∈ chords V E v, W j (insert s(v, y) E) := sum_nonneg fun _ _ => W_nonneg _
  linarith

lemma pendant_le' (hB : Big N j M) {V : Finset (Fin N)} {E} (hV : V.card ≤ M) (h : Good V E)
    {v a : Fin N} (hv : v ∈ V) (ha : a ∉ V) :
    W j (insert s(v, a) E) ≤ 2 * pr N j * W j E := by
  have key := pendant_le (j := j) h hv ha
  have hM := hB.MN
  have h1 : (N : ℝ) / 2 ≤ ((N - V.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * V.card : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * V.card ≤ N)
    linarith
  have hd := hB.d_pos
  have hj : (j : ℝ) ≤ pr N j * N := by
    rw [pr, div_mul_eq_mul_div, le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hN : (0 : ℝ) < N := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (W_nonneg (j := j) (insert s(v, a) E))
  have h3 := mul_le_mul_of_nonneg_right hj (W_nonneg (j := j) E)
  have : (N : ℝ) * W j (insert s(v, a) E) ≤ N * (2 * pr N j * W j E) := by nlinarith
  exact le_of_mul_le_mul_left this hN

lemma disjoint_ge (hB : Big N j M) {V : Finset (Fin N)} {E} (hV : V.card ≤ M) (h : Good V E)
    {a b : Fin N} (hab : a ≠ b) (ha : a ∉ V) (hb : b ∉ V) :
    pr N j / 4 * W j E ≤ W j (insert s(a, b) E) := by
  have key := disjoint_identity (j := j) h hab ha hb
  have hM := hB.MN
  have hS : 0 ≤ ∑ x ∈ V, ∑ y ∈ V, W j (insert s(x, y) E) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => W_nonneg _
  have hN : (16 : ℝ) ≤ N := by
    have := hB.M1
    exact_mod_cast (by omega : 16 ≤ N)
  have hV' : (4 * V.card : ℝ) ≤ N := by exact_mod_cast (by omega : 4 * V.card ≤ N)
  have h1 : (((N - V.card : ℕ) : ℝ) * ((N - V.card - 1 : ℕ) : ℝ)) ≤ (N : ℝ) * N := by
    apply mul_le_mul <;> first
      | exact_mod_cast (by omega : N - V.card ≤ N)
      | exact_mod_cast (by omega : N - V.card - 1 ≤ N)
      | positivity
  have hd := hB.d_pos
  have hj : pr N j * ((N : ℝ) - 1) = j := by rw [pr, div_mul_cancel₀ _ hd.ne']
  have hw := W_nonneg (j := j) E
  have hx := W_nonneg (j := j) (insert s(a, b) E)
  have h2 := mul_le_mul_of_nonneg_right h1 hx
  have h3 : (N : ℝ) / 2 * (pr N j * ((N : ℝ) / 2)) ≤ ((N : ℝ) - 2 * V.card) * j := by
    refine mul_le_mul (by linarith) ?_ ?_ (by linarith)
    · rw [← hj]
      exact mul_le_mul_of_nonneg_left (by linarith) hB.p_pos.le
    · have := hB.p_pos; positivity
  have h4 := mul_le_mul_of_nonneg_right h3 hw
  have : (N : ℝ) * N * (pr N j / 4 * W j E) ≤ N * N * W j (insert s(a, b) E) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma chord_crude (hB : Big N j M) {V : Finset (Fin N)} {E} (hV : V.card + 4 ≤ M) (h : Good V E)
    {u v : Fin N} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hE : s(u, v) ∉ E) :
    W j (insert s(u, v) E) ≤ 64 * pr N j * W j E := by
  have hp := hB.p_pos
  have hw := W_nonneg (j := j) E
  have hx := W_nonneg (j := j) (insert s(u, v) E)
  have hxw := W_insert_le (j := j) s(u, v) E
  rcases le_or_gt (1 / 64 : ℝ) (pr N j) with hbig | hsmall
  · exact hxw.trans (le_mul_of_one_le_left hw (by linarith))
  have hM := hB.MN
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two (V := V) (by omega)
  have hua : u ≠ a := fun e => ha (e ▸ hu)
  have hub : u ≠ b := fun e => hb (e ▸ hu)
  have hva : v ≠ a := fun e => ha (e ▸ hv)
  have hvb : v ≠ b := fun e => hb (e ▸ hv)
  have h1' : Good V (insert s(u, v) E) := h.insert huv hu hv
  have sw := switching (j := j) huv hab hua hub hva hvb (E := E) hE
    (fun he => ha ((h _ he).2 a (Sym2.mem_mk_left _ _))) (h.notMem ha) (h.notMem hb)
  have low : ∑ G ∈ regs N j, has G (insert s(a, b) (insert s(u, v) E))
      - ∑ G ∈ regs N j, has G (insert s(a, b) (insert s(u, a) (insert s(u, v) E)))
      - ∑ G ∈ regs N j, has G (insert s(a, b) (insert s(v, b) (insert s(u, v) E)))
      ≤ ∑ G ∈ regs N j, has G (insert s(v, b) (insert s(u, a) E)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine le_trans (le_trans (sum_le_sum fun G _ => ?_) sw.le) (sum_le_sum fun G _ => ?_)
    · simp only [has_insert]
      have := has_nonneg G E
      have i1 := ind_nonneg G s(u, v)
      have i2 := ind_nonneg G s(a, b)
      have i3 := ind_nonneg G s(u, a)
      have i4 := ind_nonneg G s(v, b)
      have : 0 ≤ has G E * (ind G s(u, v) * ind G s(a, b)) * (ind G s(u, a) * ind G s(v, b)) := by
        positivity
      nlinarith
    · simp only [has_insert]
      have i1 : 0 ≤ 1 - ind G s(u, v) := sub_nonneg.2 (ind_le_one _ _)
      have i2 : 0 ≤ 1 - ind G s(a, b) := sub_nonneg.2 (ind_le_one _ _)
      have l1 : 1 - ind G s(u, v) ≤ 1 := by linarith [ind_nonneg G s(u, v)]
      have l2 : 1 - ind G s(a, b) ≤ 1 := by linarith [ind_nonneg G s(a, b)]
      have i3 := ind_nonneg G s(u, a)
      have i4 := ind_nonneg G s(v, b)
      have e0 := has_nonneg G E
      have : ind G s(u, a) * ind G s(v, b) * (1 - ind G s(u, v)) * (1 - ind G s(a, b))
          ≤ ind G s(u, a) * ind G s(v, b) := by
        refine (mul_le_of_le_one_right (by positivity) l2).trans ?_
        exact mul_le_of_le_one_right (by positivity) l1
      refine (mul_le_mul_of_nonneg_left this e0).trans_eq ?_
      ring
  change W j (insert s(a, b) (insert s(u, v) E))
      - W j (insert s(a, b) (insert s(u, a) (insert s(u, v) E)))
      - W j (insert s(a, b) (insert s(v, b) (insert s(u, v) E)))
      ≤ W j (insert s(v, b) (insert s(u, a) E)) at low
  have T1 := disjoint_ge (j := j) hB (by omega : V.card ≤ M) h1' hab ha hb
  have mem : ∀ z : Fin N, ∀ w ∈ V, w ∈ insert z V := fun z w hw => mem_insert_of_mem hw
  have cardi : ∀ z : Fin N, (insert z V).card ≤ M := fun z => (card_insert_le _ _).trans (by omega)
  have g2 : Good (insert a V) (insert s(u, a) (insert s(u, v) E)) :=
    (h1'.mono (subset_insert _ _)).insert hua (mem a u hu) (mem_insert_self _ _)
  have g3 : Good (insert b V) (insert s(v, b) (insert s(u, v) E)) :=
    (h1'.mono (subset_insert _ _)).insert hvb (mem b v hv) (mem_insert_self _ _)
  have g4 : Good (insert a V) (insert s(u, a) E) :=
    (h.mono (subset_insert _ _)).insert hua (mem a u hu) (mem_insert_self _ _)
  have P2 := pendant_le' (j := j) hB (cardi a) g2 (v := a) (a := b) (mem_insert_self _ _)
    (by simp [hb, hab.symm])
  have P2' := pendant_le' (j := j) hB (by omega : V.card ≤ M) h1' (v := u) (a := a) hu ha
  have P3 := pendant_le' (j := j) hB (cardi b) g3 (v := b) (a := a) (mem_insert_self _ _)
    (by simp [ha, hab])
  have P3' := pendant_le' (j := j) hB (by omega : V.card ≤ M) h1' (v := v) (a := b) hv hb
  have P4 := pendant_le' (j := j) hB (cardi a) g4 (v := v) (a := b) (mem a v hv)
    (by simp [hb, hab.symm])
  have P4' := pendant_le' (j := j) hB (by omega : V.card ≤ M) h (v := u) (a := a) hu ha
  rw [Sym2.eq_swap (a := b) (b := a)] at P3
  have Q2 := P2.trans (mul_le_mul_of_nonneg_left P2' (by positivity))
  have Q3 := P3.trans (mul_le_mul_of_nonneg_left P3' (by positivity))
  have Q4 := P4.trans (mul_le_mul_of_nonneg_left P4' (by positivity))
  set x := W j (insert s(u, v) E)
  have key : pr N j * (x / 4 - 8 * pr N j * x) ≤ pr N j * (4 * pr N j * W j E) := by nlinarith
  have key' := le_of_mul_le_mul_left key hp
  have : 8 * pr N j * x ≤ x / 8 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 8 * pr N j ≤ 1 / 8) hx
    linarith
  nlinarith

/-! ## Pendant and disjoint edges, given a bound on the chords -/

/-- Every chord has conditional probability `p` up to a relative error `ε`. -/
def ChordBound (N j M : ℕ) (ε : ℝ) : Prop :=
  ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) (u v : Fin N), V.card ≤ M → Good V E →
    u ∈ V → v ∈ V → u ≠ v → s(u, v) ∉ E →
    |W j (insert s(u, v) E) - pr N j * W j E| ≤ pr N j * ε * W j E

def al (N j M : ℕ) (ε : ℝ) : ℝ := 4 * (M : ℝ) ^ 2 * (ε + 1 / j) / N

lemma pend {ε : ℝ} (hB : Big N j M) (hε : 0 ≤ ε) (hC : ChordBound N j M ε)
    {V : Finset (Fin N)} {E} (hV : V.card ≤ M) (h : Good V E) {v a : Fin N} (hv : v ∈ V)
    (ha : a ∉ V) :
    |W j (insert s(v, a) E) - pr N j * (1 - dg' E v * de N j) * W j E|
      ≤ pr N j * al N j M ε * W j E := by
  have key := pendant_identity (j := j) h hv ha
  have hk := card_chords h hv
  have hM := hB.MN
  have hd := hB.d_pos
  have hp := hB.p_pos
  have hw := W_nonneg (j := j) E
  have hj : (0 : ℝ) < j := by exact_mod_cast hB.j1
  set k := (chords V E v).card with hkdef
  set f := dg' E v with hfdef
  set p := pr N j with hpdef
  set w := W j E
  set X := W j (insert s(v, a) E)
  set n : ℝ := ((N - V.card : ℕ) : ℝ) with hndef
  have hn : n = (N : ℝ) - 1 - f - k := by
    rw [hndef, Nat.cast_sub (by omega), ← hk]
    push_cast; ring
  have hn2 : (N : ℝ) / 2 ≤ n := by
    rw [hndef, Nat.cast_sub (by omega)]
    have : (2 * V.card : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * V.card ≤ N)
    linarith
  have hjp : (j : ℝ) = p * ((N : ℝ) - 1) := by rw [hpdef, pr, div_mul_cancel₀ _ hd.ne']
  have hsum : ∑ y ∈ chords V E v, (W j (insert s(v, y) E) - p * w) =
      (∑ y ∈ chords V E v, W j (insert s(v, y) E)) - k * (p * w) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hbound : |∑ y ∈ chords V E v, (W j (insert s(v, y) E) - p * w)| ≤ k * (p * ε * w) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    rw [chords, mem_filter] at hy
    exact hC V E v y hV h hv hy.1 hy.2.1.symm hy.2.2
  have pde : p * de N j = (1 - p) / ((N : ℝ) - 1) := by
    rw [de, hpdef, pr]
    field_simp
  have main : n * (X - p * (1 - f * de N j) * w) =
      -(∑ y ∈ chords V E v, (W j (insert s(v, y) E) - p * w))
        - f * (f + k) * ((1 - p) / ((N : ℝ) - 1)) * w := by
    have e2 : n * p * (1 - f * de N j) = n * p - n * f * ((1 - p) / ((N : ℝ) - 1)) := by
      rw [← pde]; ring
    have e3 : ((1 - p) / ((N : ℝ) - 1)) * ((N : ℝ) - 1) = 1 - p := div_mul_cancel₀ _ hd.ne'
    rw [hsum]
    linear_combination key - w * e2 - w * p * hn + w * hjp + (w * f) * e3
      + (w * f * ((1 - p) / ((N : ℝ) - 1))) * hn
  have hf : (f : ℝ) + k ≤ M := by exact_mod_cast (by omega : f + k ≤ M)
  have hq : (1 - p) / ((N : ℝ) - 1) ≤ p / j := by
    have : p / j = 1 / ((N : ℝ) - 1) := by rw [hpdef, pr]; field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hq0 : 0 ≤ (1 - p) / ((N : ℝ) - 1) := div_nonneg (by linarith [hB.p_le_one]) hd.le
  have hB1 : n * |X - p * (1 - f * de N j) * w| ≤ p * w * ((M : ℝ) * ε + (M : ℝ) ^ 2 / j) := by
    have : n * |X - p * (1 - f * de N j) * w| = |n * (X - p * (1 - f * de N j) * w)| := by
      rw [abs_mul, abs_of_nonneg (by rw [hndef]; positivity : 0 ≤ n)]
    rw [this, main]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (show 0 ≤ (f : ℝ) * (f + k) * ((1 - p) / ((N : ℝ) - 1)) * w by
      positivity)]
    have h1 : (k : ℝ) * (p * ε * w) ≤ M * (p * ε * w) :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ f := Nat.cast_nonneg _; linarith)
        (by positivity)
    have h2 : (f : ℝ) * (f + k) ≤ (M : ℝ) ^ 2 := by
      rw [sq]
      refine mul_le_mul ?_ hf (by positivity) (by positivity)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have h3 : (f : ℝ) * (f + k) * ((1 - p) / ((N : ℝ) - 1)) * w ≤ (M : ℝ) ^ 2 * (p / j) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul h2 hq hq0 (by positivity)) hw
    have e : p * w * ((M : ℝ) * ε + (M : ℝ) ^ 2 / j) =
        M * (p * ε * w) + (M : ℝ) ^ 2 * (p / j) * w := by ring
    rw [e]
    exact add_le_add (hbound.trans h1) h3
  have hN : (0 : ℝ) < N := by linarith
  have h4 := mul_le_mul_of_nonneg_right hn2 (abs_nonneg (X - p * (1 - f * de N j) * w))
  have h5 : |X - p * (1 - f * de N j) * w| ≤
      p * w * (2 * ((M : ℝ) * ε + (M : ℝ) ^ 2 / j) / N) := by
    rw [mul_div_assoc', le_div_iff₀ hN]
    nlinarith
  refine h5.trans ?_
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hB.M1
  have hMM : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have : 2 * ((M : ℝ) * ε + (M : ℝ) ^ 2 / j) / N ≤ al N j M ε := by
    refine div_le_div_of_nonneg_right ?_ hN.le
    have h6 := mul_le_mul_of_nonneg_right hMM hε
    have h7 : 0 ≤ (M : ℝ) ^ 2 / j := by positivity
    have h8 : 0 ≤ (M : ℝ) ^ 2 * ε := by positivity
    have e : 4 * (M : ℝ) ^ 2 * (ε + 1 / j) = 4 * ((M : ℝ) ^ 2 * ε) + 4 * ((M : ℝ) ^ 2 / j) := by
      ring
    rw [e]; linarith
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  ring

lemma disj {ε : ℝ} (hB : Big N j M) (hε : 0 ≤ ε) (hC : ChordBound N j M ε)
    {V : Finset (Fin N)} {E} (hV : V.card ≤ M) (h : Good V E) {a b : Fin N} (hab : a ≠ b)
    (ha : a ∉ V) (hb : b ∉ V) :
    |W j (insert s(a, b) E) - pr N j * W j E| ≤ pr N j * al N j M ε * W j E := by
  have key := disjoint_identity (j := j) h hab ha hb
  have hM := hB.MN
  have hd := hB.d_pos
  have hp := hB.p_pos
  have hp1 := hB.p_le_one
  have hw := W_nonneg (j := j) E
  have hj : (0 : ℝ) < j := by exact_mod_cast hB.j1
  have hjp : (j : ℝ) = pr N j * ((N : ℝ) - 1) := by rw [pr, div_mul_cancel₀ _ hd.ne']
  set p := pr N j with hpdef
  set w := W j E with hwdef
  set X := W j (insert s(a, b) E)
  set n : ℝ := ((N - V.card : ℕ) : ℝ) with hndef
  set n' : ℝ := ((N - V.card - 1 : ℕ) : ℝ) with hndef'
  have hn : n = (N : ℝ) - V.card := by rw [hndef, Nat.cast_sub (by omega)]
  have hn' : n' = (N : ℝ) - V.card - 1 := by
    rw [hndef', Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hN : (16 : ℝ) ≤ N := by
    have := hB.M1
    exact_mod_cast (by omega : 16 ≤ N)
  have hV4 : (4 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 * V.card + 4 ≤ N)
  have main : n * n' * (X - p * w) =
      ∑ x ∈ V, ∑ y ∈ V, (W j (insert s(x, y) E) - if x = y then 0 else p * w) := by
    have count : ∑ x ∈ V, ∑ y ∈ V, (if x = y then (0 : ℝ) else p * w) =
        (V.card : ℝ) * ((V.card : ℝ) - 1) * (p * w) := by
      have : ∀ x ∈ V, ∑ y ∈ V, (if x = y then (0 : ℝ) else p * w) =
          ((V.card : ℝ) - 1) * (p * w) := by
        intro x hx
        have e : ∀ y ∈ V, (if x = y then (0 : ℝ) else p * w) =
            p * w - if x = y then p * w else 0 := by
          intro y _; split <;> ring
        rw [sum_congr rfl e, sum_sub_distrib, sum_const, sum_ite_eq, if_pos hx, nsmul_eq_mul]
        ring
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_assoc]
    simp only [sum_sub_distrib]
    rw [count, hn, hn']
    rw [hn, hn', hjp] at key
    linear_combination key
  have term : ∀ x ∈ V, ∀ y ∈ V,
      |W j (insert s(x, y) E) - if x = y then 0 else p * w| ≤ p * w * ((N : ℝ) / j + ε) := by
    intro x hx y hy
    have hNj : 1 ≤ p * ((N : ℝ) / j) := by
      rw [mul_div_assoc', le_div_iff₀ hj, hjp]
      have := mul_le_mul_of_nonneg_left (show (N : ℝ) - 1 ≤ N by linarith) hp.le
      linarith
    have hR : 0 ≤ p * w * ((N : ℝ) / j + ε) := by positivity
    have big : w ≤ p * w * ((N : ℝ) / j + ε) := by
      have := mul_le_mul_of_nonneg_right hNj hw
      have : 0 ≤ p * w * ε := by positivity
      nlinarith
    split_ifs with hxy
    · subst hxy
      have : W j (insert s(x, x) E) = 0 := by
        unfold W
        refine sum_eq_zero fun G _ => ?_
        rw [has_insert, ind_diag, zero_mul]
      rw [this, sub_zero, abs_zero]; exact hR
    by_cases hE : s(x, y) ∈ E
    · rw [insert_eq_of_mem hE, ← hwdef]
      have : 0 ≤ w - p * w := by
        have := mul_le_of_le_one_left hw hp1
        linarith
      rw [abs_of_nonneg this]
      have : 0 ≤ p * w := by positivity
      linarith
    · refine (hC V E x y hV h hx hy hxy hE).trans ?_
      have : 0 ≤ p * w * ((N : ℝ) / j) := by positivity
      nlinarith
  have hsum : n * n' * |X - p * w| ≤ (M : ℝ) ^ 2 * (p * w * ((N : ℝ) / j + ε)) := by
    have hnn : 0 ≤ n * n' := by rw [hndef, hndef']; positivity
    have : n * n' * |X - p * w| = |n * n' * (X - p * w)| := by
      rw [abs_mul, abs_of_nonneg hnn]
    rw [this, main]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun x hx => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (term x hx))).trans ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hV) 2
  have hNpos : (0 : ℝ) < N := by linarith
  have hlow : (N : ℝ) / 2 * ((N : ℝ) / 2) ≤ n * n' := by
    have : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    refine mul_le_mul (by rw [hn]; linarith) (by rw [hn']; linarith) (by positivity)
      (by rw [hn]; linarith)
  have h4 := mul_le_mul_of_nonneg_right hlow (abs_nonneg (X - p * w))
  have h5 : |X - p * w| ≤ p * w * (4 * (M : ℝ) ^ 2 * ((N : ℝ) / j + ε) / (N : ℝ) ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  refine h5.trans ?_
  have : 4 * (M : ℝ) ^ 2 * ((N : ℝ) / j + ε) / (N : ℝ) ^ 2 ≤ al N j M ε := by
    have e : al N j M ε - 4 * (M : ℝ) ^ 2 * ((N : ℝ) / j + ε) / (N : ℝ) ^ 2 =
        4 * (M : ℝ) ^ 2 * ε * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
      unfold al; field_simp; ring
    have : 0 ≤ 4 * (M : ℝ) ^ 2 * ε * ((N : ℝ) - 1) / (N : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  ring

end

end OneFactorizations.Inclusion
