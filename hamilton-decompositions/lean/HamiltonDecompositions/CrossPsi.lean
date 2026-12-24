module

public import HamiltonDecompositions.LemmaH

/-!
# The probability of one edge of a matching which closes two given matchings

`Q S M₁ M₂` is the number of the matchings `G` of `S` such that `M₁ ∪ G` and `M₂ ∪ G` are one cycle. If `#S = 2κ`,
`Q = 2^(κ-1) (κ-1)! ψ`, where `ψ` does not change when a common edge of `M₁` and `M₂` is removed. Hence the number of
the `G` which contain a given edge `xy ∉ M₁ ∪ M₂` is `Q / (2κ - 2)` exactly if `x` or `y` is on a common edge, and
`Q (1 + O(1/m)) / (2κ - 2)` otherwise, where `2m` is the number of the points which are on no common edge.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn)
open scoped Classical

noncomputable section

variable {t t' ρ σ : Multiset ℕ} {a b c j m : ℕ}

/-! ## Types -/

/-- The sum of the parts which are at least two. -/
def bs (t : Multiset ℕ) : ℕ := t.sum - ones t

/-- `ψ` as a function of the type. -/
def psiT (t : Multiset ℕ) : ℝ := pH t.sum * rT t

theorem bs_cons (ha : 1 ≤ a) (hρ : Val ρ) : bs (a ::ₘ ρ) = (if a = 1 then 0 else a) + bs ρ := by
  have h := ones_le_sum hρ
  unfold bs
  split_ifs with h1
  · subst h1; rw [ones_cons_one, Multiset.sum_cons]; omega
  · rw [ones_cons_ne h1, Multiset.sum_cons]; omega

theorem psiT_one (hρ : Val ρ) (h0 : ρ ≠ 0) : psiT (1 ::ₘ ρ) = psiT ρ := by
  have hs := hρ.sum_pos h0
  have hs' : (1 : ℝ) ≤ ρ.sum := by exact_mod_cast hs
  unfold psiT
  rw [rT_ones hρ h0, Multiset.sum_cons, add_comm 1, pH_succ hs]
  field_simp

theorem pH_zero : pH 0 = 1 := by unfold pH; rw [Icc_eq_empty (by norm_num)]; rfl

/-- `ψ` only depends on the parts which are at least two. -/
theorem psiT_core : ∀ (o : ℕ) (t : Multiset ℕ), ones t = o → Val t → t ≠ 0 →
    (bs t = 0 ∧ psiT t = 1) ∨ ∃ s, Big s ∧ s ≠ 0 ∧ s.sum = bs t ∧ psiT t = psiT s := by
  intro o
  induction o with
  | zero =>
    intro t ho ht h0
    exact Or.inr ⟨t, big_of_ones ht ho, h0, by unfold bs; rw [ho, Nat.sub_zero], rfl⟩
  | succ o ih =>
    intro t ho ht h0
    obtain ⟨σ, rfl⟩ := exists_one (by omega : ones t ≠ 0)
    obtain ⟨_, hσ⟩ := val_cons.1 ht
    rw [ones_cons_one] at ho
    have hb : bs (1 ::ₘ σ) = bs σ := by rw [bs_cons le_rfl hσ, if_pos rfl, zero_add]
    by_cases hσ0 : σ = 0
    · subst hσ0
      refine Or.inl ⟨by rw [hb]; rfl, ?_⟩
      have : (1 ::ₘ (0 : Multiset ℕ)) = {1} := rfl
      rw [this]
      unfold psiT
      rw [Multiset.sum_singleton, rT_one, pH_one, one_mul]
    · rw [hb, psiT_one hσ hσ0]
      exact ih σ (by omega) hσ hσ0

/-- `R` is bounded from below for the types of a given sum. -/
theorem rT_low : ∀ j : ℕ, ∃ c > (0 : ℝ), ∀ t, Val t → t.sum = j + 1 → c ≤ rT t := by
  intro j
  induction j with
  | zero => exact ⟨1, one_pos, fun t ht hs => by rw [eq_one_of_sum ht hs, rT_one]⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih
    have hθ : 0 < theta (j + 2) := theta_pos (by omega)
    refine ⟨min c (theta (j + 2) * c), lt_min hc (mul_pos hθ hc), fun t ht hs => ?_⟩
    have h0 : t ≠ 0 := ne_zero_of_sum (by omega)
    by_cases ho : ones t = 0
    · obtain ⟨a, ρ, rfl⟩ := exists_cons h0
      have hB := big_of_ones ht ho
      obtain ⟨ha, hρ⟩ := big_cons.1 hB
      rw [Multiset.sum_cons] at hs
      refine (min_le_right _ _).trans ?_
      rw [rT_rec (by omega) hρ.val (by omega), show a + ρ.sum = j + 2 by omega]
      refine mul_le_mul_of_nonneg_left ?_ hθ.le
      have h1 : c ≤ rT ((a - 1) ::ₘ ρ) := h _ (val_cons.2 ⟨by omega, hρ.val⟩) (by rw [Multiset.sum_cons]; omega)
      have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      unfold Phi
      have e1 : 0 ≤ (ρ.map fun t : ℕ => 2 * (t : ℝ) * rT ((a + t - 1) ::ₘ ρ.erase t)).sum := by
        refine Multiset.sum_nonneg fun x hx => ?_
        obtain ⟨d, _, rfl⟩ := Multiset.mem_map.1 hx
        exact mul_nonneg (by positivity) (rT_nonneg _)
      have e2 : 0 ≤ ∑ i ∈ Ico 1 (a - 1), rT (i ::ₘ (a - 1 - i) ::ₘ ρ) := sum_nonneg fun _ _ => rT_nonneg _
      have e3 : c ≤ ((a : ℝ) - 1) * rT ((a - 1) ::ₘ ρ) := by nlinarith [rT_nonneg ((a - 1) ::ₘ ρ)]
      linarith
    · obtain ⟨σ, rfl⟩ := exists_one ho
      obtain ⟨_, hσ⟩ := val_cons.1 ht
      rw [Multiset.sum_cons] at hs
      refine (min_le_left _ _).trans ((h σ hσ (by omega)).trans ?_)
      rw [rT_ones hσ (ne_zero_of_sum (by omega))]
      exact le_mul_of_one_le_left (rT_nonneg _) (by have : (0 : ℝ) ≤ 1 / (2 * (σ.sum : ℝ)) := by positivity
                                                    linarith)

/-- `ψ = p_m (1 + O(1/m))` and `ψ ≥ c p_m`, `m` the sum of the parts which are at least two. -/
theorem psiT_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t, Val t → t ≠ 0 →
    c * pH (bs t) ≤ psiT t ∧ |psiT t - pH (bs t)| ≤ C / bs t * pH (bs t) := by
  obtain ⟨_, C₁, C₃, _, _, hC₃, _, _, hbig⟩ := exists_big_bound
  obtain ⟨C, hC, hnorm⟩ := exists_norm
  have hB : ∀ s, Big s → s ≠ 0 → |rT s - 1| ≤ (C₃ + C) / s.sum := by
    intro s hs h0
    have e : rT s - 1 = (rT s - rT {s.sum}) + (rT {s.sum} - 1) := by ring
    rw [e, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hbig s hs h0) (hnorm _ (hs.val.sum_pos h0)))
  -- the lower bound
  obtain ⟨c, hc, hlow⟩ : ∃ c > (0 : ℝ), ∀ s, Big s → s ≠ 0 → c ≤ rT s := by
    set K := ⌈2 * (C₃ + C)⌉₊ with hK
    have hfin : ∀ K : ℕ, ∃ c > (0 : ℝ), ∀ s, Val s → s ≠ 0 → s.sum ≤ K → c ≤ rT s := by
      intro K
      induction K with
      | zero => exact ⟨1, one_pos, fun s hs h0 h => absurd (hs.sum_pos h0) (by omega)⟩
      | succ K ih =>
        obtain ⟨c, hc, h⟩ := ih
        obtain ⟨c', hc', h'⟩ := rT_low K
        refine ⟨min c c', lt_min hc hc', fun s hs h0 h1 => ?_⟩
        rcases Nat.lt_or_ge s.sum (K + 1) with h2 | h2
        · exact (min_le_left _ _).trans (h s hs h0 (by omega))
        · exact (min_le_right _ _).trans (h' s hs (by omega))
    obtain ⟨c, hc, h⟩ := hfin K
    refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun s hs h0 => ?_⟩
    rcases Nat.lt_or_ge K s.sum with h1 | h1
    · refine (min_le_right _ _).trans ?_
      have h2 := abs_le.1 (hB s hs h0)
      have hsum : (0 : ℝ) < s.sum := by exact_mod_cast hs.val.sum_pos h0
      have h3 : 2 * (C₃ + C) ≤ s.sum := (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
      have h4 : (C₃ + C) / s.sum ≤ 1 / 2 := by rw [div_le_iff₀ hsum]; linarith
      linarith [h2.1]
    · exact (min_le_left _ _).trans (h s hs.val h0 h1)
  refine ⟨min c 1, C₃ + C, lt_min hc one_pos, by linarith, fun t ht h0 => ?_⟩
  rcases psiT_core _ t rfl ht h0 with ⟨h1, h2⟩ | ⟨s, hs, hs0, h1, h2⟩
  · rw [h1, h2, pH_zero]
    norm_num
  · rw [← h1, h2]
    have hp := pH_pos s.sum
    unfold psiT
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hlow s hs hs0)) hp.le
    · have e : pH s.sum * rT s - pH s.sum = (rT s - 1) * pH s.sum := by ring
      rw [e, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (hB s hs hs0) hp.le

theorem pH_step (j : ℕ) : pH (j + 1) ≤ pH j ∧ pH j ≤ (1 + 1 / (j + 1 : ℕ)) * pH (j + 1) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; rw [pH_zero, zero_add, pH_one]; norm_num
  · have hj : (1 : ℝ) ≤ j := by exact_mod_cast h
    have hp := pH_pos j
    rw [pH_succ h]
    constructor
    · refine mul_le_of_le_one_right hp.le ?_
      rw [div_le_one (by positivity)]; linarith
    · have : 1 ≤ (1 + 1 / ((j + 1 : ℕ) : ℝ)) * (2 * j / (2 * j + 1)) := by
        push_cast
        rw [one_add_div (by positivity), div_mul_div_comm, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith

/-- `p_{m'} = p_m (1 + O(1/m))` if `m - 3 ≤ m' ≤ m`. -/
theorem pH_near (hm : 2 ≤ m) (h1 : b ≤ m) (h2 : m ≤ b + 3) : |pH b - pH m| ≤ 60 / m * pH m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := 3 / m with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 3 / 2 := by rw [hx, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have key : ∀ d : ℕ, d ≤ 3 → b + d ≤ m → m ≤ b + 3 → pH (b + d) ≤ pH b ∧ pH b ≤ (1 + x) ^ d * pH (b + d) := by
    intro d
    induction d with
    | zero => intro _ _ _; simp
    | succ d ih =>
      intro h3 h4 h5
      obtain ⟨i1, i2⟩ := ih (by omega) (by omega) h5
      obtain ⟨s1, s2⟩ := pH_step (b + d)
      refine ⟨s1.trans i1, i2.trans ?_⟩
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left (s2.trans (mul_le_mul_of_nonneg_right ?_ (pH_pos _).le)) (by positivity)
      have : (m : ℝ) ≤ 3 * ((b + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (b + d + 1))
      have hpos : (0 : ℝ) < ((b + d + 1 : ℕ) : ℝ) := by positivity
      rw [hx, add_le_add_iff_left, div_le_div_iff₀ hpos (by linarith)]
      linarith
  obtain ⟨k1, k2⟩ := key (m - b) (by omega) (by omega) h2
  rw [Nat.add_sub_cancel' h1] at k1 k2
  have hp := pH_pos m
  have h3 : (1 + x) ^ (m - b) ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : (1 + x) ^ 3 ≤ 1 + 20 * x := by nlinarith [mul_pos hx0 hx0, mul_nonneg (mul_nonneg hx0.le hx0.le) (sub_nonneg.2 hx1)]
  rw [abs_of_nonneg (by linarith)]
  have h5 : pH b ≤ (1 + 20 * x) * pH m := k2.trans (mul_le_mul_of_nonneg_right (h3.trans h4) hp.le)
  have h6 : (60 : ℝ) / m = 20 * x := by rw [hx]; ring
  rw [h6]; linarith

/-- The comparison of two types whose parts at least two have almost the same sum. -/
theorem psiT_ratio : ∃ C : ℝ, 0 ≤ C ∧ ∀ t t', Val t → t ≠ 0 → Val t' → t' ≠ 0 → 2 ≤ bs t → bs t' ≤ bs t → bs t ≤ bs t' + 3 →
    0 < psiT t ∧ |psiT t' - psiT t| * bs t ≤ C * psiT t := by
  obtain ⟨c, C, hc, hC, h⟩ := psiT_bound
  refine ⟨(9 * C * 31 + 60 + C) / c, by positivity, fun t t' ht h0 ht' h0' hm h1 h2 => ?_⟩
  obtain ⟨b1, b2⟩ := h t ht h0
  obtain ⟨-, b4⟩ := h t' ht' h0'
  have hn := pH_near hm h1 h2
  obtain ⟨m, hmd⟩ : ∃ m, m = bs t := ⟨_, rfl⟩
  obtain ⟨m', hmd'⟩ : ∃ m', m' = bs t' := ⟨_, rfl⟩
  rw [← hmd] at b1 b2 hn hm h1 h2 ⊢
  rw [← hmd'] at b4 hn h1 h2
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := pH_pos m
  have hp' := pH_pos m'
  have hpos : 0 < psiT t := lt_of_lt_of_le (mul_pos hc hp) b1
  refine ⟨hpos, ?_⟩
  have g1 : |psiT t - pH m| * m ≤ C * pH m := by
    have := mul_le_mul_of_nonneg_right b2 (by linarith : (0 : ℝ) ≤ m)
    refine this.trans_eq ?_
    field_simp
  have g2 : |pH m' - pH m| * m ≤ 60 * pH m := by
    have := mul_le_mul_of_nonneg_right hn (by linarith : (0 : ℝ) ≤ m)
    refine this.trans_eq ?_
    field_simp
  have g3 : pH m' ≤ 31 * pH m := by
    have h3 : (60 : ℝ) / m ≤ 30 := by rw [div_le_iff₀ (by linarith)]; linarith
    have := (abs_le.1 hn).2
    nlinarith
  have g4 : |psiT t' - pH m'| * m ≤ 9 * C * pH m' := by
    rcases Nat.eq_zero_or_pos m' with h3 | h3
    · rw [h3] at b4 ⊢
      rw [Nat.cast_zero, div_zero, zero_mul] at b4
      have : |psiT t' - pH 0| = 0 := le_antisymm b4 (abs_nonneg _)
      rw [this, zero_mul]
      have := pH_pos 0
      positivity
    · have h4 : (1 : ℝ) ≤ m' := by exact_mod_cast h3
      have h5 : (m : ℝ) ≤ m' + 3 := by exact_mod_cast h2
      have := mul_le_mul_of_nonneg_right b4 (by linarith : (0 : ℝ) ≤ m)
      refine this.trans ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have : C * pH m' * m ≤ C * pH m' * (9 * m') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
  have e : psiT t' - psiT t = (psiT t' - pH m') + (pH m' - pH m) + (pH m - psiT t) := by ring
  have g5 : |psiT t' - psiT t| * m ≤ (9 * C * 31 + 60 + C) * pH m := by
    rw [e]
    have a1 := abs_add_le ((psiT t' - pH m') + (pH m' - pH m)) (pH m - psiT t)
    have a2 := abs_add_le (psiT t' - pH m') (pH m' - pH m)
    rw [abs_sub_comm (pH m) (psiT t)] at a1
    have a3 : |(psiT t' - pH m') + (pH m' - pH m) + (pH m - psiT t)| * m ≤
        (|psiT t' - pH m'| + |pH m' - pH m| + |psiT t - pH m|) * m :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a4 : 9 * C * pH m' ≤ 9 * C * (31 * pH m) := mul_le_mul_of_nonneg_left g3 (by positivity)
    nlinarith
  refine g5.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 9 * C * 31 + 60 + C)
  linarith

/-! ## The children -/

section model

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M M₁ M₂ : Perm α} {x y : α}

theorem del_comm (h : M ∈ mOn S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hM : M x ≠ y) : del M x y = del M y x := by
  have hM' : M y ≠ x := fun e => hM (by rw [← e, inv_of_mem h])
  have h4 : M x ≠ M y := fun e => hxy (M.injective e)
  ext z
  rw [del_apply h hx hy hxy hM, del_apply h hy hx hxy.symm hM']
  by_cases a1 : z = x
  · rw [if_pos (Or.inl a1), if_pos (Or.inr a1)]
  by_cases a2 : z = y
  · rw [if_pos (Or.inr a2), if_pos (Or.inl a2)]
  rw [if_neg (not_or.2 ⟨a1, a2⟩), if_neg (not_or.2 ⟨a2, a1⟩)]
  by_cases a3 : z = M x
  · have a4 : z ≠ M y := fun e => h4 (a3.symm.trans e)
    rw [if_pos a3, if_neg a4, if_pos a3]
  · rw [if_neg a3, if_neg a3]

/-- The component of a point is an edge if and only if this edge is common. -/
theorem coord_one {a : ℕ} {u w : ℕ → α} (c : Coord M₁ M₂ x a u w) : a = 1 ↔ M₁ x = M₂ x := by
  constructor
  · intro h; subst h; rw [c.m1v, c.m2v]
  · intro h
    rw [c.m1v, c.m2v] at h
    have hp := c.pos
    have := c.yinj hp (by omega) h
    omega

/-- The type after the removal of `x` and `y`: common case. -/
theorem child_common (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (n₁ : M₁ x ≠ y)
    (n₂ : M₂ x ≠ y) (h : M₁ x = M₂ x) :
    psiT (typ (S \ {x, y}) (del M₁ x y) (del M₂ x y)) = psiT (typ S M₁ M₂) := by
  obtain ⟨a, u, w, c⟩ := exists_coord h₁ h₂ hx
  have ha := (coord_one c).2 h
  subst ha
  obtain ⟨T, hT, hyT⟩ := exists_comp h₁ h₂ hy
  have hyO : y ∉ orb 1 u w := by
    intro hy
    rcases c.mem_orb.1 hy with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · have : i = 0 := by omega
      subst this; rw [c.x0] at e; exact hxy e
    · have : i = 0 := by omega
      subst this; rw [← c.m1v] at e; exact n₁ e
  have hTO : T ∈ (comps S M₁ M₂).erase (orb 1 u w) := mem_erase.2 ⟨fun e => hyO (e ▸ hyT), hT⟩
  have ht := typ_eq c h₁ h₂ hx
  have hv : Val (rho S M₁ M₂ (orb 1 u w)) := (val_cons.1 (ht ▸ typ_pos h₁ h₂)).2
  have hb : T.card / 2 ∈ rho S M₁ M₂ (orb 1 u w) := Multiset.mem_map.2 ⟨T, hTO, rfl⟩
  rw [typ_merge c h₁ h₂ hx hTO hyT, ht, Nat.add_sub_cancel_left, Multiset.cons_erase hb,
    psiT_one hv (fun e => by rw [e] at hb; exact absurd hb (Multiset.notMem_zero _))]

/-- The type after the removal of `x` and `y`: the sum of the parts at least two decreases by at most three. -/
theorem child_near (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (n₁ : M₁ x ≠ y)
    (n₂ : M₂ x ≠ y) (hx' : M₁ x ≠ M₂ x) (hy' : M₁ y ≠ M₂ y) :
    2 ≤ bs (typ S M₁ M₂) ∧ bs (typ (S \ {x, y}) (del M₁ x y) (del M₂ x y)) ≤ bs (typ S M₁ M₂) ∧
      bs (typ S M₁ M₂) ≤ bs (typ (S \ {x, y}) (del M₁ x y) (del M₂ x y)) + 3 := by
  obtain ⟨a, u, w, c⟩ := exists_coord h₁ h₂ hx
  have ha : a ≠ 1 := fun e => hx' ((coord_one c).1 e)
  have hap := c.pos
  have ht := typ_eq c h₁ h₂ hx
  have hv : Val (rho S M₁ M₂ (orb a u w)) := (val_cons.1 (ht ▸ typ_pos h₁ h₂)).2
  have hbt : bs (typ S M₁ M₂) = a + bs (rho S M₁ M₂ (orb a u w)) := by rw [ht, bs_cons hap hv, if_neg ha]
  rw [hbt]
  refine ⟨by omega, ?_⟩
  by_cases hyO : y ∈ orb a u w
  · rcases c.mem_orb.1 hyO with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; rw [c.x0] at e; exact absurd e hxy
        · exact h
      rw [← e, typ_even c h₁ h₂ hx hi1 hi, bs_cons (by omega) hv]
      split_ifs <;> omega
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; rw [← c.m1v] at e; exact absurd e n₁
        · exact h
      have hi2 : i + 1 < a := by
        rcases Nat.lt_or_ge (i + 1) a with h | h
        · exact h
        · have : i = a - 1 := by omega
          subst this; rw [← c.m2v] at e; exact absurd e n₂
      rw [← e, typ_odd c h₁ h₂ hx hi1 hi2, bs_cons hi1 (val_cons.2 ⟨by omega, hv⟩), bs_cons (by omega) hv]
      split_ifs <;> omega
  · obtain ⟨T, hT, hyT⟩ := exists_comp h₁ h₂ hy
    have hTO : T ∈ (comps S M₁ M₂).erase (orb a u w) := mem_erase.2 ⟨fun e => hyO (e ▸ hyT), hT⟩
    have hb : T.card / 2 ∈ rho S M₁ M₂ (orb a u w) := Multiset.mem_map.2 ⟨T, hTO, rfl⟩
    -- the component of `y` has at least four points
    obtain ⟨a', u', w', c'⟩ := exists_coord h₁ h₂ hy
    have ha' : a' ≠ 1 := fun e => hy' ((coord_one c').1 e)
    have hap' := c'.pos
    have e : T = orb a' u' w' := (mem_comps.1 hT).2.eq c'.isMin hyT c'.v_mem
    have hcard : T.card / 2 = a' := by rw [e, c'.card_orb]; omega
    rw [typ_merge c h₁ h₂ hx hTO hyT, hcard, bs_cons (by omega) (hv.erase _), if_neg (by omega)]
    rw [hcard] at hb
    have hr : bs (rho S M₁ M₂ (orb a u w)) = a' + bs ((rho S M₁ M₂ (orb a u w)).erase a') := by
      conv_lhs => rw [← Multiset.cons_erase hb]
      rw [bs_cons hap' (hv.erase _), if_neg ha']
    omega

/-- `Q` in terms of `ψ`. -/
theorem Q_eq (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : S.card = 2 * (j + 1)) :
    (Q S M₁ M₂ : ℝ) = ((2 * j + 1).doubleFactorial : ℝ) * pH (j + 1) * psiT (typ S M₁ M₂) := by
  have hsum := typ_sum h₁ h₂
  have h := Rn_eq_rT j h₁ h₂ hS
  have hp := (pH_pos (j + 1)).ne'
  have hd : ((2 * j + 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  unfold Rn at h
  rw [card_mOn, hS, if_pos (even_two_mul _), show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    Nat.mul_div_cancel_left _ (by norm_num), div_eq_iff (by positivity)] at h
  unfold psiT
  rw [show (typ S M₁ M₂).sum = j + 1 by omega, h]
  ring

/-- The number of the points which are on no common edge. -/
theorem noncommon_le (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) :
    (S.filter fun x => M₁ x ≠ M₂ x).card ≤ 2 * bs (typ S M₁ M₂) := by
  have h1 := ones_typ h₁ h₂
  have h2 := typ_sum h₁ h₂
  have h3 := card_filter_add_card_filter_not (s := S) (fun x => M₁ x = M₂ x)
  have h4 := ones_le_sum (typ_pos h₁ h₂)
  unfold bs
  have e : (S.filter fun x => M₁ x ≠ M₂ x).card = (S.filter fun x => ¬M₁ x = M₂ x).card := rfl
  omega

/-- **The number of the matchings which contain a given edge.** -/
theorem edge_ratio : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α}
    {x y : α} {j : ℕ}, M₁ ∈ mOn S → M₂ ∈ mOn S → S.card = 2 * (j + 2) → x ∈ S → y ∈ S → x ≠ y → M₁ x ≠ y → M₂ x ≠ y →
    (M₁ x = M₂ x ∨ M₁ y = M₂ y →
      (2 * (j + 1) : ℝ) * Q (S \ {x, y}) (del M₁ x y) (del M₂ x y) = Q S M₁ M₂) ∧
    (M₁ x ≠ M₂ x → M₁ y ≠ M₂ y →
      |(2 * (j + 1) : ℝ) * Q (S \ {x, y}) (del M₁ x y) (del M₂ x y) - Q S M₁ M₂| *
        (S.filter fun x => M₁ x ≠ M₂ x).card ≤ C * Q S M₁ M₂) := by
  obtain ⟨C, hC, h⟩ := psiT_ratio
  refine ⟨2 * C, by positivity, ?_⟩
  intro α _ _ S M₁ M₂ x y j h₁ h₂ hS hx hy hxy n₁ n₂
  have hc := card_child (j := j + 1) hS hx hy hxy
  have d₁ := del_mem h₁ hx hy hxy n₁
  have d₂ := del_mem h₂ hx hy hxy n₂
  have e1 := Q_eq (j := j + 1) h₁ h₂ hS
  have e2 := Q_eq (j := j) d₁ d₂ hc
  set F : ℝ := ((2 * j + 1).doubleFactorial : ℝ) * pH (j + 1) with hF
  have hF0 : 0 < F := mul_pos (by exact_mod_cast Nat.doubleFactorial_pos _) (pH_pos _)
  have e3 : ((2 * (j + 1) + 1).doubleFactorial : ℝ) * pH (j + 1 + 1) = (2 * (j + 1)) * F := by
    rw [pH_succ (by omega), show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two, hF]
    push_cast
    field_simp
    ring
  rw [e3] at e1
  rw [e1, e2]
  have hj : (0 : ℝ) < 2 * (j + 1) := by positivity
  constructor
  · rintro (h1 | h1)
    · rw [child_common h₁ h₂ hx hy hxy n₁ n₂ h1]; ring
    · have m₁ : M₁ y ≠ x := fun e => n₁ (by rw [← e, inv_of_mem h₁])
      have m₂ : M₂ y ≠ x := fun e => n₂ (by rw [← e, inv_of_mem h₂])
      rw [del_comm h₁ hx hy hxy n₁, del_comm h₂ hx hy hxy n₂, pair_comm x y,
        child_common h₁ h₂ hy hx hxy.symm m₁ m₂ h1]
      ring
  · intro h1 h2
    obtain ⟨b1, b2, b3⟩ := child_near h₁ h₂ hx hy hxy n₁ n₂ h1 h2
    have s1 := typ_sum h₁ h₂
    have s2 := typ_sum d₁ d₂
    obtain ⟨p1, p2⟩ := h _ _ (typ_pos h₁ h₂) (ne_zero_of_sum (by omega)) (typ_pos d₁ d₂) (ne_zero_of_sum (by omega)) b1 b2 b3
    have hU : ((S.filter fun x => M₁ x ≠ M₂ x).card : ℝ) ≤ 2 * bs (typ S M₁ M₂) := by
      exact_mod_cast noncommon_le h₁ h₂
    set ψ := psiT (typ S M₁ M₂) with hψ
    set ψ' := psiT (typ (S \ {x, y}) (del M₁ x y) (del M₂ x y)) with hψ'
    have e4 : 2 * ((j : ℝ) + 1) * (F * ψ') - 2 * (j + 1) * F * ψ = (2 * (j + 1) * F) * (ψ' - ψ) := by ring
    rw [e4, abs_mul, abs_of_pos (mul_pos hj hF0)]
    have h3 : |ψ' - ψ| * (S.filter fun x => M₁ x ≠ M₂ x).card ≤ 2 * C * ψ := by
      have := mul_le_mul_of_nonneg_left hU (abs_nonneg (ψ' - ψ))
      linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_pos hj hF0).le
    linarith

/-- `Q` is positive. -/
theorem Q_pos (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : S.card = 2 * (j + 1)) : (0 : ℝ) < Q S M₁ M₂ := by
  obtain ⟨c, _, hc, _, h⟩ := psiT_bound
  have hsum := typ_sum h₁ h₂
  rw [Q_eq h₁ h₂ hS]
  have h1 := (h _ (typ_pos h₁ h₂) (ne_zero_of_sum (by omega))).1
  have := lt_of_lt_of_le (mul_pos hc (pH_pos _)) h1
  have hd : (0 : ℝ) < ((2 * j + 1).doubleFactorial : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  exact mul_pos (mul_pos hd (pH_pos _)) this

end model

end

end HamiltonDecompositions.LH
