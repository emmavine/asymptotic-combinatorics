module

public import RuskeySavage.Tools.Choice.Setup

@[expose] public section

/-!
# The choice theorem: the two colors

The colors are chosen first, once and for all, by the local lemma applied to fair coins
(`exists_coloring`). The article draws them together with the `X_i`; separating the two draws avoids
enlarging the product space.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

/-! ## Numerical facts -/

/-- `h = n^{-a} C (1 + log n)^C`: relative size of the terms of one variable around a vertex. -/
noncomputable def grpH (a C : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-a) * (C * (1 + Real.log n) ^ C)

/-- Numerical conditions on `n` for the first tests. -/
structure GrpNum (a C : ℝ) (n : ℕ) : Prop where
  one_le : 3 ≤ n
  pos : 0 < grpH a C n
  small : grpH a C n ≤ 1 / 576
  quarter : 2 * grpH a C n ≤ (n : ℝ) ^ (-(a / 4))
  fixed : (Real.log n) ^ 2 + 1 ≤ 1 / (576 * grpH a C n)
  moving : (Real.log n) ^ 2 + 1 ≤ ((n : ℝ) ^ (-(a / 4))) ^ 2 / (4 * grpH a C n)
  low : (n : ℝ) ^ (-(a / 4)) ≤ 1 / 4

lemma eventually_grpNum {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, GrpNum a C n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hK : 0 < 576 * C * 2 ^ (C + 2) := by positivity
  have h1 := ((isLittleO_log_rpow_rpow_atTop (C + 2) (half_pos ha)).def
    (inv_pos.2 hK)).filter_mono (le_refl _)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp hcast
  filter_upwards [hcast.eventually h1, hcast.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop 3, h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n h3 h4 h5 h6
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hn0).2 h4
  have hL0 : 0 < L := by linarith
  -- the main inequality `576 C (1+L)^C (L²+1) ≤ n^{a/2}`
  have hmain : 576 * (C * (1 + L) ^ C) * (L ^ 2 + 1) ≤ (n : ℝ) ^ (a / 2) := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ hK] at h3
    have e1 : (1 + L) ^ C ≤ (2 * L) ^ C := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have e2 : L ^ 2 + 1 ≤ (2 * L) ^ 2 := by nlinarith
    have e3 : (2 * L) ^ C * (2 * L) ^ 2 = 2 ^ (C + 2) * L ^ (C + 2) := by
      rw [← Real.rpow_natCast (2 * L) 2, ← Real.rpow_add (by positivity),
        Real.mul_rpow (by norm_num) hL0.le]
      norm_num
    calc 576 * (C * (1 + L) ^ C) * (L ^ 2 + 1)
        ≤ 576 * (C * (2 * L) ^ C) * (2 * L) ^ 2 := by
          refine mul_le_mul ?_ e2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by linarith)) (by norm_num)
      _ = 576 * C * ((2 * L) ^ C * (2 * L) ^ 2) := by ring
      _ = L ^ (C + 2) * (576 * C * 2 ^ (C + 2)) := by rw [e3]; ring
      _ ≤ _ := h3
  set η := (n : ℝ) ^ (-(a / 4)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  have hη1 : η ≤ 1 := by linarith
  have e4 : (n : ℝ) ^ (-a) = η ^ 4 := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
  have e5 : (n : ℝ) ^ (a / 2) * η ^ 2 = 1 := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
      show a / 2 + -(a / 4) * ((2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hC0 : 0 < C * (1 + L) ^ C := by positivity
  set H := grpH a C n with hH
  have hHval : H = η ^ 4 * (C * (1 + L) ^ C) := by rw [hH, grpH, e4]
  have hHpos : 0 < H := by rw [hHval]; positivity
  -- `576 H (L²+1) ≤ η²`
  have hkey : 576 * H * (L ^ 2 + 1) ≤ η ^ 2 := by
    calc 576 * H * (L ^ 2 + 1) = η ^ 4 * (576 * (C * (1 + L) ^ C) * (L ^ 2 + 1)) := by
          rw [hHval]; ring
      _ ≤ η ^ 4 * (n : ℝ) ^ (a / 2) := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = η ^ 2 * ((n : ℝ) ^ (a / 2) * η ^ 2) := by ring
      _ = η ^ 2 := by rw [e5, mul_one]
  have hL2 : 1 ≤ L ^ 2 + 1 := by nlinarith
  have hH2 : 576 * H ≤ η ^ 2 := by
    refine le_trans ?_ hkey
    exact le_mul_of_one_le_right (by positivity) hL2
  have hη2 : η ^ 2 ≤ η := by nlinarith
  refine ⟨h5, hHpos, by linarith, by linarith, ?_, ?_, h6⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos hHpos (show 0 < L ^ 2 + 1 by positivity)]

lemma two_exp_neg_le {x L : ℝ} (h : L ^ 2 + 1 ≤ x) : 2 * Real.exp (-x) ≤ Real.exp (-L ^ 2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-x) ≤ Real.exp 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (1 + -x) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Powers of `n^C + 1`. -/
lemma pow_succ_le {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ((n : ℝ) ^ C + 1) ^ k ≤ (n : ℝ) ^ ((C + 1) * k) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 1 ≤ (n : ℝ) ^ C := Real.one_le_rpow (by linarith) hC
  have h2 : (n : ℝ) ^ C + 1 ≤ (n : ℝ) ^ (C + 1) := by
    rw [Real.rpow_add hn0, Real.rpow_one]; nlinarith
  calc ((n : ℝ) ^ C + 1) ^ k ≤ ((n : ℝ) ^ (C + 1)) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]

open Classical in
/-- A family of local tests, each reading the variables of a ball, is admissible. -/
lemma testFamily_of_balls {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) {α : Type} [Fintype α]
    [DecidableEq α] {E : Finset (Sym2 α)} (hdeg : ∀ v, (deg E v : ℝ) ≤ (n : ℝ) ^ C) (P : FinProd)
    (ix : α → P.ι) (hvar : ∀ i, ((univ.filter fun v => ix v = i).card : ℝ) ≤ (n : ℝ) ^ C) (k : ℕ)
    {F : Type} [Fintype F] {κ : ℝ} (hκ : 0 ≤ κ) (hF : (Fintype.card F : ℝ) ≤ (n : ℝ) ^ κ)
    (bad : α × F → P.Outcome → Prop) (hdep : ∀ t, P.DependsOn (bad t) (rd E ix k t.1))
    (hp : ∀ t, P.prob (bad t) ≤ Real.exp (-(Real.log n) ^ 2)) :
    TestFamily (C + (C + 1) * k + κ) n P bad := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hΔ : (0 : ℝ) ≤ (n : ℝ) ^ C := by positivity
  have hpw := pow_succ_le hn hC k
  refine ⟨fun t => rd E ix k t.1, fun _ => True, fun _ => 0, hdep, fun t _ => ⟨?_, hp t⟩, fun i => ?_,
    ?_, fun t ht => absurd trivial ht⟩
  · refine (card_rd_le hΔ hdeg ix k t.1).trans (hpw.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have h1 : (univ.filter fun t : α × F => True ∧ i ∈ rd E ix k t.1).card ≤
        (univ.filter fun v => i ∈ rd E ix k v).card * Fintype.card F := by
      rw [← card_univ (α := F), ← card_product]
      refine card_le_card fun t ht => ?_
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (by simpa using ht)⟩, mem_univ _⟩
    have h2 := card_rd_mult_le hΔ hdeg ix hvar k i
    have h3 : ((univ.filter fun t : α × F => True ∧ i ∈ rd E ix k t.1).card : ℝ) ≤
        (univ.filter fun v => i ∈ rd E ix k v).card * Fintype.card F := by exact_mod_cast h1
    have h4 : ((univ.filter fun v => i ∈ rd E ix k v).card : ℝ) * Fintype.card F ≤
        ((n : ℝ) ^ C * (n : ℝ) ^ ((C + 1) * k)) * (n : ℝ) ^ κ :=
      mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hpw hΔ)) hF (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0] at h4
    exact le_trans (le_of_eq (by congr!)) (h3.trans h4)
  · simp; positivity

/-! ## The colors -/

/-- One fair coin per element of `ι`. -/
noncomputable def coins (ι : Type) [Fintype ι] [DecidableEq ι] : FinProd where
  ι := ι
  Ω := fun _ => Bool
  p := fun _ _ => 1 / 2
  p_nonneg := fun _ _ => by norm_num
  p_sum := fun _ => by simp

/-- Value of the coin `i`. -/
def coinVal {ι : Type} [Fintype ι] [DecidableEq ι] (ω : (coins ι).Outcome) (i : ι) : Bool := ω i

/-- `2` if the coin `i` differs from `g`, `0` otherwise: mean one. -/
noncomputable def coinEl {ι : Type} [Fintype ι] [DecidableEq ι] (g : Bool) (i : ι)
    (ω : (coins ι).Outcome) : ℝ := if coinVal ω i = g then 0 else 2

lemma coinEl_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (g : Bool) (i : ι)
    (ω : (coins ι).Outcome) : 0 ≤ coinEl g i ω := by unfold coinEl; split_ifs <;> norm_num

lemma coinEl_le {ι : Type} [Fintype ι] [DecidableEq ι] (g : Bool) (i : ι)
    (ω : (coins ι).Outcome) : coinEl g i ω ≤ 2 := by unfold coinEl; split_ifs <;> norm_num

lemma expect_coinEl {ι : Type} [Fintype ι] [DecidableEq ι] (g : Bool) (i : ι) :
    (coins ι).expect (coinEl g i) = 1 := by
  rw [← (coins ι).expect_average i]
  have h : ∀ ω, (coins ι).average i (coinEl g i) ω = 1 := fun ω => by
    have e : ∀ b : Bool, coinVal (Function.update ω i b : (coins ι).Outcome) i = b := fun b =>
      Function.update_self (β := (coins ι).Ω) i b ω
    unfold FinProd.average coinEl
    change ∑ b : Bool, (1 / 2 : ℝ) *
      (if coinVal (Function.update ω i b : (coins ι).Outcome) i = g then (0 : ℝ) else 2) = 1
    rw [Fintype.sum_bool, e true, e false]
    cases g <;> norm_num
  rw [(coins ι).expect_congr h, (coins ι).expect_const]

section

variable {a A C : ℝ}

/-- Admissible transitions for the color `g`: from `v` to a vertex `u` whose variable has the other color
and is not the variable of `v`, inside the same class. -/
def Adm {α I Λ : Type} (ix : α → I) (lab : α → Λ) (c : I → Bool) (g : Bool) (v u : α) : Prop :=
  c (ix u) ≠ g ∧ ix u ≠ ix v ∧ lab u = lab v

open Classical in
/-- **The choice theorem, the two colors.** For `n ≥ n₀(a, C)` there is a coloring of the variables such that around
every
vertex, for both `g`, the admissible neighbors carry at least a third of the degree. -/
theorem exists_coloring (ha : 0 < a) (hC : 1 ≤ C) : ∃ n₀ : ℕ, ∀ n ≥ n₀, GrpNum a C n ∧
    ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (pos : α → V n) (E : Finset (Sym2 α))
      (Y : Sym2 α → ℝ) (Pr : FinProd) (ix : α → Pr.ι) (el : α → Pr.Outcome → ℝ) (cc : Sym2 α → ℝ)
      (Λ : Type) (lab : α → Λ), ChoiceData a A C pos E Y Pr ix el cc →
      (∀ v, ∃ x, ∀ u, s(v, u) ∈ E → lab u ≠ lab v → pos u = x) →
      ∃ c : Pr.ι → Bool, ∀ v g, wdeg Y v / 3 ≤
        ∑ u ∈ univ.filter (Adm ix lab c g v), Y s(v, u) := by
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 (eventually_grpNum ha hC)
  obtain ⟨n₂, h₂⟩ := toolTests (C + (C + 1) * (1 : ℕ) + 1) (by push_cast; linarith)
  refine ⟨max n₁ n₂, fun n hn => ⟨h₁ n ((le_max_left _ _).trans hn), ?_⟩⟩
  intro α _ _ pos E Y Pr ix el cc Λ lab hd hcross
  have hN := h₁ n ((le_max_left _ _).trans hn)
  have hn3 := hN.one_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC0 : 0 ≤ C := by linarith
  set h := grpH a C n with hh
  have hCh : (n : ℝ) ^ (-a) * C ≤ h := by
    rw [hh, grpH]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC0 ?_) (by positivity)
    exact Real.one_le_rpow (by linarith [Real.log_nonneg hn1]) hC0
  set P := coins Pr.ι with hP
  -- the candidates around `v`
  set cand : α → α → Prop := fun v u => ix u ≠ ix v ∧ lab u = lab v with hcand
  set y : α → α → ℝ := fun v u => if cand v u then Y s(v, u) / wdeg Y v else 0 with hy
  have hr : ∀ v, 0 < wdeg Y v := cd_deg_pos hd (by omega)
  have hy0 : ∀ v u, 0 ≤ y v u := fun v u => by
    simp only [hy]; split_ifs <;> [exact div_nonneg (hd.weight.nonneg _) (hr v).le; exact le_rfl]
  have hyle : ∀ v u, y v u ≤ Y s(v, u) / wdeg Y v := fun v u => by
    simp only [hy]; split_ifs <;> [exact le_rfl; exact div_nonneg (hd.weight.nonneg _) (hr v).le]
  have hysum : ∀ v, ∑ u, y v u ≤ 1 := fun v => by
    calc _ ≤ ∑ u, Y s(v, u) / wdeg Y v := sum_le_sum fun u _ => hyle v u
      _ = 1 := by rw [← sum_div]; exact div_self (hr v).ne'
  -- total weight of the candidates
  have hlow : ∀ v, 1 - 2 * h ≤ ∑ u, y v u := fun v => by
    have e1 : ∑ u, Y s(v, u) / wdeg Y v = 1 := by rw [← sum_div]; exact div_self (hr v).ne'
    have e2 : ∀ u, Y s(v, u) / wdeg Y v ≤ y v u + (if ix u = ix v then Y s(v, u) / wdeg Y v else 0) +
        (if lab u ≠ lab v then Y s(v, u) / wdeg Y v else 0) := fun u => by
      have h0 := div_nonneg (hd.weight.nonneg s(v, u)) (hr v).le
      simp only [hy, hcand]
      by_cases h1 : ix u = ix v <;> by_cases h2 : lab u = lab v <;> simp [h1, h2, h0]
    have e3 := sum_le_sum fun u (_ : u ∈ univ) => e2 u
    rw [e1, sum_add_distrib, sum_add_distrib] at e3
    have e4 : ∑ u, (if ix u = ix v then Y s(v, u) / wdeg Y v else 0) ≤ h := by
      rw [← sum_filter, ← sum_div, div_le_iff₀ (hr v)]; exact cd_group_one hd v (ix v)
    have e5 : ∑ u, (if lab u ≠ lab v then Y s(v, u) / wdeg Y v else 0) ≤ h := by
      rw [← sum_filter, ← sum_div, div_le_iff₀ (hr v)]
      refine (cd_position hd v (fun u => lab u ≠ lab v) (hcross v)).trans ?_
      exact mul_le_mul_of_nonneg_right hCh (hr v).le
    linarith
  -- the tests
  let S : α × Bool → P.Outcome → ℝ := fun t ω => ∑ u, y t.1 u * coinEl t.2 (ix u) ω
  let bad : α × Bool → P.Outcome → Prop := fun t ω => 1 / 6 < |S t ω - ∑ u, y t.1 u|
  have hprob : ∀ t, P.prob (bad t) ≤ Real.exp (-(Real.log n) ^ 2) := fun t => by
    refine (index_sum P ix (fun u => coinEl t.2 (ix u)) (fun u ω η he => ?_) (fun u ω => ?_)
      (fun u => expect_coinEl t.2 (ix u)) (y t.1) (hy0 t.1) (hysum t.1) (h := 2 * h)
      (by linarith [hN.pos]) (fun i ω => ?_) (by norm_num) (by norm_num)).trans
      (two_exp_neg_le ?_)
    · unfold coinEl coinVal; rw [he (ix u) rfl]
    · exact coinEl_nonneg _ _ _
    · refine (sum_le_sum (g := fun u => Y s(t.1, u) / wdeg Y t.1 * 2) fun u _ =>
        mul_le_mul (hyle _ _) (coinEl_le _ _ _) (coinEl_nonneg _ _ _)
          (div_nonneg (hd.weight.nonneg _) (hr _).le)).trans ?_
      rw [← sum_mul, ← sum_div, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_iff₀ (hr _)]
      exact le_trans (le_of_eq (by congr!)) (cd_group_one hd t.1 i)
    · refine hN.fixed.trans (le_of_le_of_eq ?_ (show 1 / (288 * h) = _ by
        have := hN.pos; field_simp; norm_num))
      exact one_div_le_one_div_of_le (by linarith [hN.pos]) (by linarith [hN.pos])
  have hfam : TestFamily (C + (C + 1) * (1 : ℕ) + 1) n P bad := by
    refine testFamily_of_balls (by omega) hC0 hd.degree P ix hd.var_card 1 zero_le_one ?_ bad
      (fun t ω η he => ?_) hprob
    · rw [Fintype.card_bool, Real.rpow_one]; push_cast; exact_mod_cast (by omega : 2 ≤ n)
    · have h1 : S t ω = S t η := sum_congr rfl fun u _ => by
        by_cases hu : Y s(t.1, u) = 0
        · have : y t.1 u = 0 := by simp only [hy, hu, zero_div, ite_self]
          rw [this, zero_mul, zero_mul]
        · unfold coinEl coinVal
          rw [he (ix u) (mem_coe.2 (ix_nbr_mem_rd ix (cd_mem_of_ne hd hu)))]
      simp only [bad, h1]
  obtain ⟨ω, hω⟩ := h₂ n ((le_max_right _ _).trans hn) P (α × Bool) inferInstance bad hfam
  refine ⟨coinVal ω, fun v g => ?_⟩
  have h3 := not_lt.1 (hω (v, g))
  have h4 : S (v, g) ω = 2 * ((∑ u ∈ univ.filter (Adm ix lab (coinVal ω) g v), Y s(v, u)) /
      wdeg Y v) := by
    rw [sum_filter, sum_div, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hy, hcand, coinEl]
    by_cases h5 : coinVal ω (ix u) = g
    · rw [if_pos h5, if_neg (show ¬ Adm ix lab (coinVal ω) g v u from fun h => h.1 h5)]; simp
    · rw [if_neg h5]
      by_cases h6 : ix u ≠ ix v ∧ lab u = lab v
      · rw [if_pos h6, if_pos (show Adm ix lab (coinVal ω) g v u from ⟨h5, h6⟩)]; ring
      · rw [if_neg h6, if_neg (show ¬ Adm ix lab (coinVal ω) g v u from fun h => h6 h.2)]; simp
  have h5 := hlow v
  have h6 := (abs_le.1 h3).1
  have h7 : 1 / 3 ≤ (∑ u ∈ univ.filter (Adm ix lab (coinVal ω) g v), Y s(v, u)) / wdeg Y v := by
    rw [h4] at h6
    have := hN.small
    linarith
  rw [le_div_iff₀ (hr v)] at h7
  linarith

end

end Combined.Proofs
