module

public import RuskeySavage.Crossing.OneCall

@[expose] public section

/-!
# The crossing proposition: a doubling of the vertical step, resolving a matching of conflicts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The elements of region `false` of multiplicity one. -/
def ones (s : Fin n) (m : V n → ℕ) : Finset (V n) := (region (some s) false).filter fun x => m x = 1

lemma mem_ones {s : Fin n} {m : V n → ℕ} {x : V n} : x ∈ ones s m ↔ x s = false ∧ m x = 1 := by
  rw [ones, mem_filter, mem_reg]

lemma scount_split {s : Fin n} {m : V n → ℕ} (hm : ∀ x, m x ≤ 2) :
    scount s m = 2 * ∑ x ∈ (region (some s) false).filter (fun x => m x = 2), isgn x +
      ∑ x ∈ ones s m, isgn x := by
  have e : ∀ x ∈ region (some s) false, (if IsEvenV x then (1 : ℤ) else -1) * (m x : ℤ) =
      2 * (if m x = 2 then isgn x else 0) + (if m x = 1 then isgn x else 0) := by
    intro x _
    have := hm x
    change isgn x * (m x : ℤ) = _
    interval_cases h : m x <;> simp [mul_comm]
  unfold scount ones
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter]

lemma ones_even {s : Fin n} {m : V n → ℕ} (hm : ∀ x, m x ≤ 2) (h : Even (scount s m)) :
    Even (∑ x ∈ ones s m, isgn x) := by
  rw [scount_split hm] at h
  have := h.sub (even_two_mul (∑ x ∈ (region (some s) false).filter (fun x => m x = 2), isgn x))
  rwa [add_sub_cancel_left] at this

/-- Real form of the signed count. -/
lemma sum_sgn_vw (s : Fin n) (h : ℝ) (m : V n → ℕ) :
    ∑ x ∈ region (some s) false, sgn x * vw h m x = h * (scount s m : ℝ) := by
  unfold scount vw
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold sgn
  split_ifs <;> ring

variable {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

theorem double (c : Ctx a B M F P Z s) {e e' Bg : ℝ} {n₁ : ℕ} {K : ℝ}
    (hcall : ∀ n ≥ n₁, ∀ h : ℝ, 0 < h → h ≤ 1 / (2 * K) → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp e Bg 3 2 h o act W Pr I z →
      ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), IsWeight (cubeHor o) W' ∧
        (∀ d, W' d = 0 ↔ W d = 0) ∧ (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧
        (∀ d, |W' d - W d| ≤ K * h * W d) ∧
        (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-e) * wdeg W' u) ∧
        ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
          HasGap (restrictTo W' (region o j)) (c / 3))
    (hn : n₁ ≤ n) (hn8 : 8 ≤ n) {h : ℝ} (h0 : 0 < h) (h16 : h ≤ 1 / 16) (hK : h ≤ 1 / (2 * K))
    (hKh : K * h ≤ 1 / 2) {m : V n → ℕ} (hm2 : ∀ x, m x ≤ 2) (hmsym : ∀ x, m (fl s x) = m x)
    {W : Sym2 (V n) → ℝ} {gp θ : ℝ} (hSt : Stage P Z s (vw h m) W e gp θ)
    (hgp : (n : ℝ) ^ (-Bg) ≤ gp) (hgp0 : 0 ≤ gp) (hθ : 0 ≤ θ)
    (hee : 3 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-e'))
    (R : V n → V n → Prop) (hRs : ∀ x y, R x y → R y x) (hRi : ∀ x, ¬ R x x)
    (hRm : ∀ x ∈ ones s m, ∀ y ∈ ones s m, ∀ z ∈ ones s m, R x y → R x z → y = z)
    (hev : Even (scount s m)) :
    ∃ (m' : V n → ℕ) (W' : Sym2 (V n) → ℝ), Stage P Z s (vw (2 * h) m') W' e' (gp / 3) (θ / 2) ∧
      (∀ x, m' x ≤ 1) ∧ (∀ x, m' (fl s x) = m' x) ∧ (∀ x, m' x ≠ 0 → m x ≠ 0) ∧
      (∀ x ∈ ones s m, ∀ y ∈ ones s m, R x y → ¬ (m' x ≠ 0 ∧ m' y ≠ 0)) ∧
      2 * scount s m' = scount s m := by
  classical
  obtain ⟨g, side, Kd, hd⟩ := halving isgn R hRs hRi (ones s m) (fun x _ => isgn_or x)
    (ones_even hm2 hev) hRm
  set t : (coinP n).Outcome → V n → ℕ := fun ω x => take s m (ones s m) Kd g side ω x with ht
  have htle : ∀ ω x, t ω x ≤ 1 := fun ω x => take_le _ _ _ _ _ _ _ _
  have htsym : ∀ ω x, t ω (fl s x) = t ω x := fun ω x => by
    simp only [ht, take, base_fl, hmsym]
  have htm : ∀ ω x, t ω x ≠ 0 → m x ≠ 0 := by
    intro ω x h' hmx
    refine h' ?_
    simp only [ht, take]
    rw [if_neg (by omega), if_neg]
    rintro ⟨h1, -⟩
    rw [mem_ones, sym_base hmsym] at h1
    omega
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hpow : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [hpow]
    exact hn8'.trans (le_self_pow₀ (by linarith) (by norm_num))
  set Rd : V n → Finset (coinP n).ι := fun x =>
    if base s x ∈ ones s m then {g (base s x)} else ∅ with hRd
  have hbalZ : ∀ ω, 2 * ∑ x ∈ region (some s) false, isgn x * (t ω x : ℤ) = scount s m :=
    fun ω => take_balance hm2 rfl hd ω
  have hsc : ∀ ω, 2 * scount s (t ω) = scount s m := fun ω => hbalZ ω
  obtain ⟨ω, W', hSt'⟩ := vertical_call c hcall hn h0 hK hKh hSt hgp hgp0 hθ hee (coinP n) coinP_pos
    (fun x ω => vw (2 * h) (t ω) x)
    (fun x ω => by simp only [vw, htsym])
    (fun x ω => mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (fun x ω => by
      have : (t ω x : ℝ) ≤ 1 := by exact_mod_cast htle ω x
      have h1 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * h by linarith)
      unfold vw; linarith)
    (fun x ω h' => by
      refine hSt.cand x ?_
      have h1 : t ω x ≠ 0 := fun e => h' (by simp [vw, e])
      exact mul_ne_zero h0.ne' (Nat.cast_ne_zero.2 (htm ω x h1)))
    (fun x ω => by
      have h1 : (t ω x : ℝ) ≤ 1 := by exact_mod_cast htle ω x
      have h2 : (m x : ℝ) ≤ 2 := by exact_mod_cast hm2 x
      have h3 : (0 : ℝ) ≤ t ω x := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ m x := Nat.cast_nonneg _
      unfold vw
      rw [abs_le]
      constructor
      · nlinarith
      · have h5 : 2 * h * (t ω x : ℝ) ≤ 2 * h * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
        have h6 := mul_nonneg h0.le h4
        linarith)
    (fun ω => by
      have h1 := congrArg (fun z : ℤ => (z : ℝ)) (hsc ω)
      push_cast at h1
      simp only [mul_sub, sum_sub_distrib]
      rw [sum_sgn_vw, sum_sgn_vw, ← h1]; ring)
    Rd
    (fun x ω η he => by
      simp only [vw, ht, take]
      by_cases h1 : base s x ∈ ones s m
      · have : cval ω (g (base s x)) = cval η (g (base s x)) :=
          he _ (by simp [hRd, h1])
        rw [this]
      · simp only [h1, false_and, ite_false])
    (fun x => by
      have : (Rd x).card ≤ 1 := by
        simp only [hRd]; split_ifs <;> simp
      have : ((Rd x).card : ℝ) ≤ 1 := by exact_mod_cast this
      linarith)
    (fun i => by
      have h1 : (univ.filter fun x => i ∈ Rd x) ⊆
          univ.filter fun x => base s x ∈ ones s m ∧ g (base s x) = i := by
        intro x hx
        have h2 := (mem_filter.1 hx).2
        simp only [hRd] at h2
        split_ifs at h2 with h3
        · exact mem_filter.2 ⟨mem_univ _, h3, (mem_singleton.1 h2).symm⟩
        · exact absurd h2 (notMem_empty _)
      have h4 := (card_le_card h1).trans (card_group_pos hd.fib i)
      have h5 : ((univ.filter fun x => i ∈ Rd x).card : ℝ) ≤ 8 := by exact_mod_cast h4
      linarith)
    (univ.filter fun x => base s x ∈ Kd)
    (by
      have h1 : (univ.filter fun x => base s x ∈ Kd) ⊆ Kd ∪ Kd.image (fl s) := by
        intro x hx
        have h2 := (mem_filter.1 hx).2
        rcases base_or s x with h | h
        · rw [h] at h2; exact mem_union_left _ h2
        · exact mem_union_right _ (mem_image.2 ⟨_, h2, by rw [h, fl_fl']⟩)
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      have h4 := card_image_le (s := Kd) (f := fl s)
      have := hd.kcard
      have h5 : (univ.filter fun x => base s x ∈ Kd).card ≤ 8 := by omega
      have h6 : ((univ.filter fun x => base s x ∈ Kd).card : ℝ) ≤ 8 := by exact_mod_cast h5
      linarith)
    (fun x hx => by
      have hxK : base s x ∉ Kd := fun h' => hx (mem_filter.2 ⟨mem_univ _, h'⟩)
      have hmb : m (base s x) = m x := sym_base hmsym x
      by_cases h2 : m x = 2
      · have e1 : ∀ ω, vw (2 * h) (t ω) x = 2 * h := fun ω => by
          simp [vw, ht, take, h2]
        rw [(coinP n).expect_congr e1, (coinP n).expect_const]
        simp [vw, h2, mul_comm]
      by_cases h1 : base s x ∈ ones s m
      · have h3 : m x = 1 := by rw [← hmb]; exact (mem_ones.1 h1).2
        have e1 : ∀ ω, vw (2 * h) (t ω) x =
            if cval ω (g (base s x)) = side (base s x) then 2 * h else 0 := fun ω => by
          simp only [vw, ht, take, if_neg h2, h1, hxK, not_false_eq_true, true_and]
          split_ifs <;> simp
        rw [(coinP n).expect_congr e1, expect_coin]
        simp [vw, h3]
      · have h3 : m x = 0 := by
          have h4 : ¬ (base s x s = false ∧ m (base s x) = 1) := fun h => h1 (mem_ones.2 h)
          have h5 : m x ≠ 1 := fun h => h4 ⟨base_at s x, hmb.trans h⟩
          have := hm2 x
          omega
        have e1 : ∀ ω, vw (2 * h) (t ω) x = 0 := fun ω => by
          simp only [vw, ht, take, if_neg h2, h1, false_and, ite_false, Nat.cast_zero, mul_zero]
        rw [(coinP n).expect_congr e1, (coinP n).expect_const]
        simp [vw, h3])
  refine ⟨t ω, W', hSt', htle ω, htsym ω, htm ω, ?_, hsc ω⟩
  intro x hx y hy hxy ⟨h1, h2⟩
  have hval : ∀ z ∈ ones s m, t ω z ≠ 0 → z ∉ Kd ∧ cval ω (g z) = side z := by
    intro z hz' h
    have h3 := mem_ones.1 hz'
    simp only [ht, take] at h
    rw [if_neg (by omega), base_self h3.1] at h
    split_ifs at h with h4
    · exact ⟨h4.2.1, h4.2.2⟩
    · exact absurd rfl h
  obtain ⟨x1, x2⟩ := hval x hx h1
  obtain ⟨y1, y2⟩ := hval y hy h2
  rcases hd.sep x hx y hy hxy with ⟨h3, -⟩ | ⟨-, -, h3, h4⟩
  · exact x1 h3
  · exact h4 (by rw [← x2, ← y2, h3])

end Combined.Proofs.Cr
