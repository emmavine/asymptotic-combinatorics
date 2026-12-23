module

public import RibbonTilings.Path

/-!
# The matching matrix between two consecutive levels

`A` and `B` are the sets of abscissae of the cells of a region on two consecutive levels. A set `I`
of `s` cells of the first level can be followed by a set `J` of `s` cells of the second if there is
a bijection moving each abscissa by `0` or `1`. The operator norm of this relation is at most
`exp (q F (s / q))` with `q = |A| + |B|`.
-/

@[expose] public section

open scoped Real Topology
open Finset Filter

namespace RibbonTilings

/-! ## The function `F` -/

noncomputable def F (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, Real.log (2 * Real.cos (π * u))

lemma integrable_logcos (a b : ℝ) :
    IntervalIntegrable (fun u => Real.log (2 * Real.cos (π * u))) MeasureTheory.volume a b := by
  refine MeromorphicOn.intervalIntegrable_log (f := fun u => 2 * Real.cos (π * u))
    (fun x _ => ?_)
  refine AnalyticAt.meromorphicAt ?_
  exact analyticAt_const.mul (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))

lemma F_continuous : Continuous F :=
  intervalIntegral.continuous_primitive integrable_logcos 0

lemma F_zero : F 0 = 0 := intervalIntegral.integral_same

/-- Riemann sum bound for the eigenvalue of the particle system on a path. -/
lemma log_lam_le {N S : ℕ} (h : 2 * S ≤ N) :
    Real.log (lam N S) ≤ (N + 1) * F (S / (N + 1)) := by
  set g : ℝ → ℝ := fun u => Real.log (2 * Real.cos (π * u)) with hg
  set w : ℝ := (N : ℝ) + 1 with hw
  have hwpos : 0 < w := by positivity
  have hhalf : ∀ j : ℕ, j ≤ S → (j : ℝ) / w < 1 / 2 := by
    intro j hj
    rw [div_lt_iff₀ hwpos, hw]
    have : (j : ℝ) * 2 < N + 1 := by
      have : j * 2 < N + 1 := by omega
      exact_mod_cast this
    linarith
  have hcos : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → 0 < Real.cos (π * u) := by
    intro u h0 h1
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have step : ∀ j : ℕ, j < S → g (((j : ℝ) + 1) / w) ≤ w * ∫ u in ((j : ℝ) / w)..(((j + 1 : ℕ) : ℝ) / w), g u := by
    intro j hj
    have hle : (j : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) / w := by
      refine div_le_div_of_nonneg_right ?_ hwpos.le
      exact_mod_cast Nat.le_succ j
    have hmono : ∫ _ in ((j : ℝ) / w)..(((j + 1 : ℕ) : ℝ) / w), g (((j : ℝ) + 1) / w)
        ≤ ∫ u in ((j : ℝ) / w)..(((j + 1 : ℕ) : ℝ) / w), g u := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (integrable_logcos _ _) fun u hu => ?_
      have h2 : ((j + 1 : ℕ) : ℝ) / w < 1 / 2 := hhalf (j + 1) hj
      have e : ((j : ℝ) + 1) / w = ((j + 1 : ℕ) : ℝ) / w := by push_cast; ring
      have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
      have huv : u ≤ ((j : ℝ) + 1) / w := e ▸ hu.2
      have hv : ((j : ℝ) + 1) / w < 1 / 2 := e ▸ h2
      have hc := hcos (((j : ℝ) + 1) / w) (by positivity) hv
      refine Real.log_le_log (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu0) ?_
        (mul_le_mul_of_nonneg_left huv Real.pi_pos.le)
      nlinarith [Real.pi_pos]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have e : ((j + 1 : ℕ) : ℝ) / w - (j : ℝ) / w = 1 / w := by push_cast; ring
    rw [e] at hmono
    have := mul_le_mul_of_nonneg_left hmono hwpos.le
    rwa [← mul_assoc, mul_one_div_cancel hwpos.ne', one_mul] at this
  have hsum : ∑ j ∈ range S, ∫ u in ((j : ℝ) / w)..(((j + 1 : ℕ) : ℝ) / w), g u
      = F (S / w) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / w)
      (fun k _ => integrable_logcos _ _)]
    simp [F, hg]
  have hlog : Real.log (lam N S) = ∑ j ∈ range S, g (((j : ℝ) + 1) / w) := by
    unfold lam
    rw [Real.log_prod, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => g (((j : ℝ) + 1) / w))]
    · refine sum_congr rfl fun j _ => ?_
      simp only [hg, angle, hw]
      congr 3
      ring
    · intro j _
      have : (((j : ℕ) : ℝ) + 1) * angle N = π * ((((j : ℕ) + 1 : ℕ) : ℝ) / w) := by
        simp only [angle, hw]; push_cast; ring
      rw [this]
      exact (mul_pos two_pos (hcos _ (by positivity) (hhalf _ j.isLt))).ne'
  rw [hlog, ← hsum, mul_sum]
  exact sum_le_sum fun j hj => step j (mem_range.1 hj)

/-! ## The level matrix -/

/-- `J` is obtained from `I` by moving each element by `0` or `1`, injectively. -/
def Matched (I J : Finset ℤ) : Prop :=
  ∃ f : ℤ → ℤ, Set.BijOn f I J ∧ ∀ a ∈ I, f a = a ∨ f a = a + 1

/-- Sets of `s` elements of `A`. -/
abbrev Sub (A : Finset ℤ) (s : ℕ) := {I // I ∈ A.powersetCard s}

open Classical in
noncomputable def levelMatrix (A B : Finset ℤ) (s : ℕ) (I : Sub A s) (J : Sub B s) : ℝ :=
  if Matched I.1 J.1 then 1 else 0

lemma levelMatrix_nonneg (A B : Finset ℤ) (s : ℕ) (I : Sub A s) (J : Sub B s) :
    0 ≤ levelMatrix A B s I J := by
  unfold levelMatrix; split_ifs <;> norm_num

/-- An injection `x i ↦ y (π i)` by unit steps between increasing configurations of the same
parity is the order preserving one. -/
lemma adj_of_partner {S : ℕ} {x y : Fin S → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    {p : ℤ} (hp : ∀ i, x i % 2 = p)
    (h : ∀ i, ∃ j, (y j = x i + 1 ∨ y j = x i - 1) ∧
      ∀ i', (y j = x i' + 1 ∨ y j = x i' - 1) → x i' ≠ x i → ¬ ∃ σ : Fin S → Fin S,
        Function.Injective σ ∧ σ i = j ∧ σ i' = j)
    (σ : Fin S → Fin S) (hσ : Function.Injective σ)
    (hstep : ∀ i, y (σ i) = x i + 1 ∨ y (σ i) = x i - 1) : Adj x y := by
  have hmono : StrictMono σ := by
    intro i j hij
    have h1 := hx hij
    have h2 := hp i
    have h3 := hp j
    have h4 : y (σ i) ≤ y (σ j) := by
      rcases hstep i with a | a <;> rcases hstep j with b | b <;> omega
    exact lt_of_le_of_ne (hy.le_iff_le.1 h4) fun e => hij.ne (hσ e)
  have : σ = id := by
    have hs : Function.Surjective σ := Finite.surjective_of_injective hσ
    have e := (hmono.orderIsoOfSurjective σ hs)
    have : hmono.orderIsoOfSurjective σ hs = OrderIso.refl (Fin S) := Subsingleton.elim _ _
    funext i
    exact DFunLike.congr_fun this i
  intro i
  simpa [this] using hstep i

/-! ## Embedding into a path -/

section Embedding

variable (A B : Finset ℤ)

def keys : Finset ℤ := A.image (fun a => 2 * a + 1) ∪ B.image (fun b => 2 * b)

lemma card_keys : (keys A B).card = A.card + B.card := by
  unfold keys
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · intro a b h; simpa using h
  · intro a b h; simpa using h
  · rw [disjoint_left]
    intro t h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨b, -, h⟩ := mem_image.1 h2
    omega

def rk (t : ℤ) : ℤ := ((keys A B).filter (· < t)).card + 1

/-- Position of the key `t` in the path with `2 q` sites: first copy, preserving parity. -/
def pos1 (t : ℤ) : ℤ :=
  if rk A B t % 2 = t % 2 then rk A B t else 2 * (keys A B).card + 1 - rk A B t

/-- The second, mirrored copy, which flips parity. -/
def pos2 (t : ℤ) : ℤ := 2 * (keys A B).card + 1 - pos1 A B t

variable {A B}

lemma rk_bounds {t : ℤ} (ht : t ∈ keys A B) : 1 ≤ rk A B t ∧ rk A B t ≤ (keys A B).card := by
  have : ((keys A B).filter (· < t)).card < (keys A B).card :=
    card_lt_card (filter_ssubset.2 ⟨t, ht, lt_irrefl _⟩)
  unfold rk; omega

lemma rk_lt {t t' : ℤ} (ht : t ∈ keys A B) (h : t < t') : rk A B t < rk A B t' := by
  have : ((keys A B).filter (· < t)).card < ((keys A B).filter (· < t')).card := by
    refine card_lt_card ⟨fun u hu => ?_, fun hs => ?_⟩
    · rw [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans h⟩
    · have := hs (mem_filter.2 ⟨ht, h⟩)
      exact lt_irrefl _ (mem_filter.1 this).2
  unfold rk; omega

lemma rk_inj {t t' : ℤ} (ht : t ∈ keys A B) (ht' : t' ∈ keys A B) (h : rk A B t = rk A B t') :
    t = t' := by
  rcases lt_trichotomy t t' with h1 | h1 | h1
  · exact absurd h (rk_lt ht h1).ne
  · exact h1
  · exact absurd h (rk_lt ht' h1).ne'

lemma rk_succ {t : ℤ} (ht : t ∈ keys A B) : rk A B (t + 1) = rk A B t + 1 := by
  have : (keys A B).filter (· < t + 1) = insert t ((keys A B).filter (· < t)) := by
    ext u
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (Int.lt_add_one_iff.1 h2).lt_or_eq with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨ht, by omega⟩
      · exact ⟨h1, by omega⟩
  unfold rk
  rw [this, card_insert_of_notMem (by simp)]
  push_cast; ring

lemma pos1_parity {t : ℤ} (ht : t ∈ keys A B) : pos1 A B t % 2 = t % 2 := by
  unfold pos1
  split_ifs with h
  · exact h
  · omega

lemma pos1_bounds {t : ℤ} (ht : t ∈ keys A B) :
    1 ≤ pos1 A B t ∧ pos1 A B t ≤ 2 * (keys A B).card := by
  have := rk_bounds ht
  unfold pos1; split_ifs <;> omega

lemma pos2_bounds {t : ℤ} (ht : t ∈ keys A B) :
    1 ≤ pos2 A B t ∧ pos2 A B t ≤ 2 * (keys A B).card := by
  have := pos1_bounds ht
  unfold pos2; omega

lemma pos1_step_succ {t : ℤ} (ht : t ∈ keys A B) (ht' : t + 1 ∈ keys A B) :
    pos1 A B (t + 1) = pos1 A B t + 1 ∨ pos1 A B (t + 1) = pos1 A B t - 1 := by
  have h := rk_succ ht
  unfold pos1
  split_ifs <;> omega

lemma pos1_step {t t' : ℤ} (ht : t ∈ keys A B) (ht' : t' ∈ keys A B) (h : t' = t + 1 ∨ t' = t - 1) :
    pos1 A B t' = pos1 A B t + 1 ∨ pos1 A B t' = pos1 A B t - 1 := by
  rcases h with h | h
  · subst h; exact pos1_step_succ ht ht'
  · have e : t = t' + 1 := by omega
    subst e
    rcases pos1_step_succ ht' ht with h1 | h1 <;> omega

lemma pos_step (b : Bool) {t t' : ℤ} (ht : t ∈ keys A B) (ht' : t' ∈ keys A B)
    (h : t' = t + 1 ∨ t' = t - 1) :
    (if b then pos2 A B t' else pos1 A B t') = (if b then pos2 A B t else pos1 A B t) + 1 ∨
    (if b then pos2 A B t' else pos1 A B t') = (if b then pos2 A B t else pos1 A B t) - 1 := by
  have := pos1_step ht ht' h
  cases b <;> simp [pos2] <;> omega

lemma pos_inj {b b' : Bool} {t t' : ℤ} (ht : t ∈ keys A B) (ht' : t' ∈ keys A B)
    (h : (if b then pos2 A B t else pos1 A B t) = if b' then pos2 A B t' else pos1 A B t') :
    b = b' ∧ t = t' := by
  have h1 := rk_bounds ht
  have h2 := rk_bounds ht'
  have key : rk A B t = rk A B t' ∨ rk A B t + rk A B t' = 2 * (keys A B).card + 1 := by
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true, pos1, pos2] at h <;>
      split_ifs at h <;> omega
  have e : t = t' := by
    refine rk_inj ht ht' ?_
    omega
  subst e
  refine ⟨?_, rfl⟩
  have := pos1_bounds ht
  cases b <;> cases b' <;> simp [pos2] at h ⊢ <;> omega

end Embedding

/-! ## The norm bound -/

theorem opBound_levelMatrix_aux (A B : Finset ℤ) (s k : ℕ) (hk : k ≠ 0) (hA : s ≤ A.card)
    (hB : s ≤ B.card) :
    OpBound (levelMatrix A B s)
      (Real.exp (Real.log (lam (k * (2 * (A.card + B.card))) (k * (2 * s))) / (2 * k))) := by
  classical
  set q := A.card + B.card with hq
  set N := k * (2 * q) with hN
  set S := k * (2 * s) with hS
  have h2S : 2 * S ≤ N := by
    have : 2 * s ≤ q := by omega
    calc 2 * S = k * (2 * (2 * s)) := by rw [hS]; ring
      _ ≤ N := Nat.mul_le_mul_left _ (by omega)
  have hQ : (keys A B).card = q := card_keys A B
  have kA : ∀ a ∈ A, 2 * a + 1 ∈ keys A B := fun a ha =>
    mem_union_left _ (mem_image.2 ⟨a, ha, rfl⟩)
  have kB : ∀ b ∈ B, 2 * b ∈ keys A B := fun b hb =>
    mem_union_right _ (mem_image.2 ⟨b, hb, rfl⟩)
  -- position of the site `(block, copy, key)` in the long path
  set P : Fin k × Bool × ℤ → ℤ := fun z =>
    2 * q * (z.1 : ℕ) + if z.2.1 then pos2 A B z.2.2 else pos1 A B z.2.2 with hP
  have Pb : ∀ z : Fin k × Bool × ℤ, z.2.2 ∈ keys A B →
      2 * (q : ℤ) * (z.1 : ℕ) + 1 ≤ P z ∧ P z ≤ 2 * q * ((z.1 : ℕ) + 1) := by
    intro z hz
    have h1 := pos1_bounds hz
    have h2 := pos2_bounds hz
    rw [hQ] at h1 h2
    simp only [hP]
    rw [mul_add, mul_one]
    split_ifs <;> omega
  have Prange : ∀ z : Fin k × Bool × ℤ, z.2.2 ∈ keys A B → 1 ≤ P z ∧ P z ≤ N := by
    intro z hz
    obtain ⟨h1, h2⟩ := Pb z hz
    have h3 : (0 : ℤ) ≤ 2 * q * (z.1 : ℕ) := by positivity
    refine ⟨by omega, h2.trans ?_⟩
    have h4 : (z.1 : ℕ) + 1 ≤ k := z.1.isLt
    have h5 : 2 * q * ((z.1 : ℕ) + 1) ≤ N := by
      rw [hN, mul_comm k]; exact Nat.mul_le_mul_left _ h4
    exact_mod_cast h5
  have Pinj : ∀ z z' : Fin k × Bool × ℤ, z.2.2 ∈ keys A B → z'.2.2 ∈ keys A B → P z = P z' →
      z = z' := by
    intro z z' hz hz' h
    have h1 := Pb z hz
    have h2 := Pb z' hz'
    have hm : z.1 = z'.1 := by
      rcases lt_trichotomy (z.1 : ℕ) (z'.1 : ℕ) with hlt | heq | hlt
      · have : 2 * (q : ℤ) * ((z.1 : ℕ) + 1) ≤ 2 * q * (z'.1 : ℕ) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact Fin.ext heq
      · have : 2 * (q : ℤ) * ((z'.1 : ℕ) + 1) ≤ 2 * q * (z.1 : ℕ) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    simp only [hP, hm, add_right_inj] at h
    obtain ⟨hb, ht⟩ := pos_inj hz hz' h
    exact Prod.ext hm (Prod.ext hb ht)
  -- the sites occupied by a family of particle sets
  set dom : (Fin k → Finset ℤ) → (Fin k → Finset ℤ) → Finset (Fin k × Bool × ℤ) := fun U V =>
    (univ : Finset (Fin k)).biUnion fun m =>
      ((U m).image fun t => (m, false, t)) ∪ ((V m).image fun t => (m, true, t)) with hdom
  have mem_dom : ∀ U V (z : Fin k × Bool × ℤ),
      z ∈ dom U V ↔ z.2.2 ∈ (if z.2.1 then V z.1 else U z.1) := by
    intro U V ⟨m, b, t⟩
    simp only [hdom, mem_biUnion, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨m', ⟨t', ht', rfl, rfl, rfl⟩ | ⟨t', ht', rfl, rfl, rfl⟩⟩ <;> simpa using ht'
    · intro h
      cases b
      · exact ⟨m, Or.inl ⟨t, by simpa using h, rfl, rfl, rfl⟩⟩
      · exact ⟨m, Or.inr ⟨t, by simpa using h, rfl, rfl, rfl⟩⟩
  have card_dom : ∀ U V : Fin k → Finset ℤ, (∀ m, (U m).card = s) → (∀ m, (V m).card = s) →
      (dom U V).card = S := by
    intro U V hU hV
    simp only [hdom]
    rw [card_biUnion]
    · have : ∀ m : Fin k, (((U m).image fun t => (m, false, t)) ∪
          ((V m).image fun t => (m, true, t))).card = 2 * s := by
        intro m
        rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, hU, hV,
          two_mul]
        · exact fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
        · exact fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
        · rw [disjoint_left]
          intro z h1 h2
          obtain ⟨a, -, rfl⟩ := mem_image.1 h1
          obtain ⟨b, -, h⟩ := mem_image.1 h2
          simp at h
      rw [sum_congr rfl fun m _ => this m]
      simp [hS]
    · intro m _ m' _ hmm
      rw [Function.onFun, disjoint_left]
      intro z h1 h2
      apply hmm
      have e1 : z.1 = m := by
        rcases mem_union.1 h1 with h | h <;> obtain ⟨a, -, rfl⟩ := mem_image.1 h <;> rfl
      have e2 : z.1 = m' := by
        rcases mem_union.1 h2 with h | h <;> obtain ⟨a, -, rfl⟩ := mem_image.1 h <;> rfl
      rw [← e1, e2]
  -- the configuration attached to a family of particle sets
  have conf : ∀ (p : ℤ) (U V : Fin k → Finset ℤ), (∀ m, (U m).card = s) → (∀ m, (V m).card = s) →
      (∀ z ∈ dom U V, z.2.2 ∈ keys A B) → (∀ z ∈ dom U V, P z % 2 = p) →
      ∃ x : Conf N S p, univ.image x.1 = (dom U V).image P := by
    intro p U V hU hV hk' hpar
    have hc : ((dom U V).image P).card = S := by
      rw [card_image_of_injOn, card_dom U V hU hV]
      intro a ha b hb h
      exact Pinj a b (hk' a ha) (hk' b hb) h
    refine ⟨⟨((dom U V).image P).orderEmbOfFin hc, mem_confSet.2 ⟨fun i => ?_,
      (((dom U V).image P).orderEmbOfFin hc).strictMono, fun i => ?_⟩⟩,
      image_orderEmbOfFin_univ _ hc⟩
    · obtain ⟨z, hz, e⟩ := mem_image.1 (orderEmbOfFin_mem _ hc i)
      rw [← e]; exact Prange z (hk' z hz)
    · obtain ⟨z, hz, e⟩ := mem_image.1 (orderEmbOfFin_mem _ hc i)
      rw [← e]; exact hpar z hz
  set ka : Finset ℤ → Finset ℤ := fun I => I.image fun a => 2 * a + 1 with hka
  set kb : Finset ℤ → Finset ℤ := fun J => J.image fun b => 2 * b with hkb
  have cka : ∀ I, (ka I).card = I.card := fun I =>
    card_image_of_injective _ fun a b h => by simpa using h
  have ckb : ∀ I, (kb I).card = I.card := fun I =>
    card_image_of_injective _ fun a b h => by simpa using h
  have subA : ∀ I : Sub A s, I.1 ⊆ A ∧ I.1.card = s := fun I => mem_powersetCard.1 I.2
  have subB : ∀ J : Sub B s, J.1 ⊆ B ∧ J.1.card = s := fun J => mem_powersetCard.1 J.2
  have kaK : ∀ (I : Sub A s), ∀ t ∈ ka I.1, t ∈ keys A B ∧ t % 2 = 1 := by
    intro I t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    exact ⟨kA a ((subA I).1 ha), by omega⟩
  have kbK : ∀ (J : Sub B s), ∀ t ∈ kb J.1, t ∈ keys A B ∧ t % 2 = 0 := by
    intro J t ht
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
    exact ⟨kB b ((subB J).1 hb), by omega⟩
  have Ppar : ∀ z : Fin k × Bool × ℤ, z.2.2 ∈ keys A B →
      P z % 2 = if z.2.1 then (1 - z.2.2 % 2) else z.2.2 % 2 := by
    intro z hz
    have h1 := pos1_parity hz
    have e : 2 * (q : ℤ) * (z.1 : ℕ) = 2 * ((q : ℤ) * (z.1 : ℕ)) := by ring
    simp only [hP, e]
    split_ifs
    · unfold pos2; rw [hQ]; omega
    · omega
  have ex1 : ∀ f : Fin k → Sub A s × Sub B s, ∃ x : Conf N S 1,
      univ.image x.1 = (dom (fun m => ka (f m).1.1) (fun m => kb (f m).2.1)).image P := by
    intro f
    have hk' : ∀ z ∈ dom (fun m => ka (f m).1.1) (fun m => kb (f m).2.1),
        z.2.2 ∈ keys A B ∧ P z % 2 = 1 := by
      intro z hz
      rw [mem_dom] at hz
      cases hb : z.2.1
      · rw [hb] at hz
        obtain ⟨h1, h2⟩ := kaK (f z.1).1 _ (by simpa using hz)
        exact ⟨h1, by rw [Ppar z h1, hb]; simpa using h2⟩
      · rw [hb] at hz
        obtain ⟨h1, h2⟩ := kbK (f z.1).2 _ (by simpa using hz)
        exact ⟨h1, by rw [Ppar z h1, hb, h2]; rfl⟩
    exact conf 1 _ _ (fun m => (cka _).trans (subA _).2) (fun m => (ckb _).trans (subB _).2)
      (fun z hz => (hk' z hz).1) (fun z hz => (hk' z hz).2)
  have ex2 : ∀ g : Fin k → Sub B s × Sub A s, ∃ y : Conf N S 0,
      univ.image y.1 = (dom (fun m => kb (g m).1.1) (fun m => ka (g m).2.1)).image P := by
    intro g
    have hk' : ∀ z ∈ dom (fun m => kb (g m).1.1) (fun m => ka (g m).2.1),
        z.2.2 ∈ keys A B ∧ P z % 2 = 0 := by
      intro z hz
      rw [mem_dom] at hz
      cases hb : z.2.1
      · rw [hb] at hz
        obtain ⟨h1, h2⟩ := kbK (g z.1).1 _ (by simpa using hz)
        exact ⟨h1, by rw [Ppar z h1, hb]; simpa using h2⟩
      · rw [hb] at hz
        obtain ⟨h1, h2⟩ := kaK (g z.1).2 _ (by simpa using hz)
        exact ⟨h1, by rw [Ppar z h1, hb, h2]; rfl⟩
    exact conf 0 _ _ (fun m => (ckb _).trans (subB _).2) (fun m => (cka _).trans (subA _).2)
      (fun z hz => (hk' z hz).1) (fun z hz => (hk' z hz).2)
  choose ι₁ hι₁ using ex1
  choose ι₂ hι₂ using ex2
  -- recovering the particle sets from the configuration
  have recov : ∀ U V : Fin k → Finset ℤ, (∀ z ∈ dom U V, z.2.2 ∈ keys A B) →
      ∀ z : Fin k × Bool × ℤ, z.2.2 ∈ keys A B → (P z ∈ (dom U V).image P ↔ z ∈ dom U V) := by
    intro U V hk' z hz
    refine ⟨fun h => ?_, mem_image_of_mem P⟩
    obtain ⟨w, hw, e⟩ := mem_image.1 h
    exact Pinj w z (hk' w hw) hz e ▸ hw
  have domK : ∀ U V : Fin k → Finset ℤ, (∀ m, ∀ t ∈ U m, t ∈ keys A B) →
      (∀ m, ∀ t ∈ V m, t ∈ keys A B) → ∀ z ∈ dom U V, z.2.2 ∈ keys A B := by
    intro U V hU hV z hz
    rw [mem_dom] at hz
    split_ifs at hz
    · exact hV _ _ hz
    · exact hU _ _ hz
  have domeq : ∀ U V U' V' : Fin k → Finset ℤ, (∀ m, ∀ t ∈ U m, t ∈ keys A B) →
      (∀ m, ∀ t ∈ V m, t ∈ keys A B) → (∀ m, ∀ t ∈ U' m, t ∈ keys A B) →
      (∀ m, ∀ t ∈ V' m, t ∈ keys A B) → (dom U V).image P = (dom U' V').image P →
      U = U' ∧ V = V' := by
    intro U V U' V' hU hV hU' hV' h
    have key : ∀ z : Fin k × Bool × ℤ, z.2.2 ∈ keys A B → (z ∈ dom U V ↔ z ∈ dom U' V') := by
      intro z hz
      rw [← recov U V (domK U V hU hV) z hz, ← recov U' V' (domK U' V' hU' hV') z hz, h]
    constructor
    · funext m
      ext t
      have e : ∀ U V : Fin k → Finset ℤ, t ∈ U m ↔ (m, false, t) ∈ dom U V := fun U V =>
        (mem_dom U V (m, false, t)).symm
      constructor
      · intro ht
        exact (e U' V').2 ((key (m, false, t) (hU m t ht)).1 ((e U V).1 ht))
      · intro ht
        exact (e U V).2 ((key (m, false, t) (hU' m t ht)).2 ((e U' V').1 ht))
    · funext m
      ext t
      have e : ∀ U V : Fin k → Finset ℤ, t ∈ V m ↔ (m, true, t) ∈ dom U V := fun U V =>
        (mem_dom U V (m, true, t)).symm
      constructor
      · intro ht
        exact (e U' V').2 ((key (m, true, t) (hV m t ht)).1 ((e U V).1 ht))
      · intro ht
        exact (e U V).2 ((key (m, true, t) (hV' m t ht)).2 ((e U' V').1 ht))
  have kainj : Function.Injective ka := fun I J h =>
    image_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega) h
  have kbinj : Function.Injective kb := fun I J h =>
    image_injective (fun a b (h : 2 * a = 2 * b) => by omega) h
  have inj1 : Function.Injective ι₁ := by
    intro f f' h
    have e := (hι₁ f).symm.trans ((congrArg (fun x : Conf N S 1 => univ.image x.1) h).trans (hι₁ f'))
    obtain ⟨h1, h2⟩ := domeq _ _ _ _ (fun m t ht => (kaK (f m).1 t ht).1)
      (fun m t ht => (kbK (f m).2 t ht).1) (fun m t ht => (kaK (f' m).1 t ht).1)
      (fun m t ht => (kbK (f' m).2 t ht).1) e
    funext m
    exact Prod.ext (Subtype.ext (kainj (congrFun h1 m))) (Subtype.ext (kbinj (congrFun h2 m)))
  have inj2 : Function.Injective ι₂ := by
    intro g g' h
    have e := (hι₂ g).symm.trans ((congrArg (fun x : Conf N S 0 => univ.image x.1) h).trans (hι₂ g'))
    obtain ⟨h1, h2⟩ := domeq _ _ _ _ (fun m t ht => (kbK (g m).1 t ht).1)
      (fun m t ht => (kaK (g m).2 t ht).1) (fun m t ht => (kbK (g' m).1 t ht).1)
      (fun m t ht => (kaK (g' m).2 t ht).1) e
    funext m
    exact Prod.ext (Subtype.ext (kbinj (congrFun h1 m))) (Subtype.ext (kainj (congrFun h2 m)))
  have hle : ∀ f g, ∏ m, (levelMatrix A B s (f m).1 (g m).1 * levelMatrix A B s (g m).2 (f m).2)
      ≤ pathMatrix N S (ι₁ f) (ι₂ g) := by
    intro f g
    by_cases hall : ∀ m, Matched (f m).1.1 (g m).1.1 ∧ Matched (g m).2.1 (f m).2.1
    swap
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      rw [prod_eq_zero (mem_univ m)]
      · exact pathMatrix_nonneg _ _
      · unfold levelMatrix
        by_cases h1 : Matched (f m).1.1 (g m).1.1
        · rw [if_neg (hm h1), mul_zero]
        · rw [if_neg h1, zero_mul]
    have prod1 : ∏ m, (levelMatrix A B s (f m).1 (g m).1 * levelMatrix A B s (g m).2 (f m).2)
        = 1 := prod_eq_one fun m _ => by
      unfold levelMatrix
      rw [if_pos (hall m).1, if_pos (hall m).2, mul_one]
    rw [prod1]
    have adj : Adj (ι₁ f).1 (ι₂ g).1 := by
      choose φ hφ hφs using fun m => (hall m).1
      choose ψ hψ hψs using fun m => (hall m).2
      obtain ⟨hxI, hxm, hxp⟩ := mem_confSet.1 (ι₁ f).2
      obtain ⟨-, hym, -⟩ := mem_confSet.1 (ι₂ g).2
      -- the partner relation between sites
      set Rel : Fin k × Bool × ℤ → Fin k × Bool × ℤ → Prop := fun z w =>
        w.1 = z.1 ∧ w.2.1 = z.2.1 ∧
          if z.2.1 then ∃ a ∈ (g z.1).2.1, w.2.2 = 2 * a + 1 ∧ z.2.2 = 2 * ψ z.1 a
          else ∃ a ∈ (f z.1).1.1, z.2.2 = 2 * a + 1 ∧ w.2.2 = 2 * φ z.1 a with hRel
      have partner : ∀ i, ∃ j, ∃ z ∈ dom (fun m => ka (f m).1.1) (fun m => kb (f m).2.1),
          ∃ w ∈ dom (fun m => kb (g m).1.1) (fun m => ka (g m).2.1),
          (ι₁ f).1 i = P z ∧ (ι₂ g).1 j = P w ∧ Rel z w ∧ z.2.2 ∈ keys A B ∧
            w.2.2 ∈ keys A B ∧ (w.2.2 = z.2.2 + 1 ∨ w.2.2 = z.2.2 - 1) := by
        intro i
        have hi : (ι₁ f).1 i ∈ (dom (fun m => ka (f m).1.1) (fun m => kb (f m).2.1)).image P :=
          hι₁ f ▸ mem_image_of_mem _ (mem_univ i)
        obtain ⟨⟨m, b, t⟩, hz, e⟩ := mem_image.1 hi
        have hz' := (mem_dom _ _ _).1 hz
        have finish : ∀ w : Fin k × Bool × ℤ,
            w ∈ dom (fun m => kb (g m).1.1) (fun m => ka (g m).2.1) → Rel (m, b, t) w →
            t ∈ keys A B → w.2.2 ∈ keys A B → (w.2.2 = t + 1 ∨ w.2.2 = t - 1) →
            ∃ j, ∃ z ∈ dom (fun m => ka (f m).1.1) (fun m => kb (f m).2.1),
              ∃ w ∈ dom (fun m => kb (g m).1.1) (fun m => ka (g m).2.1),
              (ι₁ f).1 i = P z ∧ (ι₂ g).1 j = P w ∧ Rel z w ∧ z.2.2 ∈ keys A B ∧
                w.2.2 ∈ keys A B ∧ (w.2.2 = z.2.2 + 1 ∨ w.2.2 = z.2.2 - 1) := by
          intro w hw hR ht hwk hst
          have : P w ∈ univ.image (ι₂ g).1 := by rw [hι₂ g]; exact mem_image_of_mem P hw
          obtain ⟨j, -, ej⟩ := mem_image.1 this
          exact ⟨j, (m, b, t), hz, w, hw, e.symm, ej, hR, ht, hwk, hst⟩
        cases b
        · have ht : t ∈ ka (f m).1.1 := by simpa using hz'
          obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
          have hb : φ m a ∈ (g m).1.1 := (hφ m).mapsTo ha
          refine finish (m, false, 2 * φ m a) ?_ ?_ (kA a ((subA _).1 ha)) (kB _ ((subB _).1 hb)) ?_
          · rw [mem_dom]; exact mem_image.2 ⟨_, hb, rfl⟩
          · exact ⟨rfl, rfl, a, ha, rfl, rfl⟩
          · show 2 * φ m a = 2 * a + 1 + 1 ∨ 2 * φ m a = 2 * a + 1 - 1
            rcases hφs m a ha with h | h <;> omega
        · have ht : t ∈ kb (f m).2.1 := by simpa using hz'
          obtain ⟨b', hb', rfl⟩ := mem_image.1 ht
          obtain ⟨a, ha, hab⟩ := (hψ m).surjOn hb'
          have ha' : a ∈ (g m).2.1 := ha
          refine finish (m, true, 2 * a + 1) ?_ ?_ (kB _ ((subB _).1 hb')) (kA _ ((subA _).1 ha')) ?_
          · rw [mem_dom]; exact mem_image.2 ⟨_, ha', rfl⟩
          · exact ⟨rfl, rfl, a, ha', rfl, by rw [hab]⟩
          · show 2 * a + 1 = 2 * b' + 1 ∨ 2 * a + 1 = 2 * b' - 1
            rcases hψs m a ha' with h | h <;> omega
      choose σ z hz w hw ex ey hR hzk hwk hst using partner
      have hstep : ∀ i, (ι₂ g).1 (σ i) = (ι₁ f).1 i + 1 ∨ (ι₂ g).1 (σ i) = (ι₁ f).1 i - 1 := by
        intro i
        rw [ex i, ey i]
        obtain ⟨h1, h2, -⟩ := hR i
        simp only [hP, h1, h2]
        rcases pos_step (z i).2.1 (hzk i) (hwk i) (hst i) with h | h <;> rw [h]
        · left; ring
        · right; ring
      have relinj : ∀ z z' w, Rel z w → Rel z' w → z = z' := by
        rintro ⟨m, b, t⟩ ⟨m', b', t'⟩ ⟨n, c, u⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
        simp only at h1 h2 h3 h1' h2' h3'
        subst h1 h2 h1' h2'
        cases c
        · simp only [Bool.false_eq_true, if_false] at h3 h3'
          obtain ⟨a, ha, e1, e2⟩ := h3
          obtain ⟨a', ha', e1', e2'⟩ := h3'
          have : a = a' := (hφ n).injOn ha ha' (by omega)
          subst this
          rw [e1, e1']
        · simp only [if_true] at h3 h3'
          obtain ⟨a, ha, e1, e2⟩ := h3
          obtain ⟨a', ha', e1', e2'⟩ := h3'
          have : a = a' := by omega
          subst this
          rw [e2, e2']
      have σinj : Function.Injective σ := by
        intro i i' h
        have hw' : w i = w i' := Pinj _ _ (hwk i) (hwk i') (by rw [← ey i, ← ey i', h])
        have := relinj _ _ _ (hR i) (hw' ▸ hR i')
        exact hxm.injective (by rw [ex i, ex i', this])
      refine adj_of_partner hxm hym hxp (fun i => ⟨σ i, hstep i, fun i' _ hne => ?_⟩) σ σinj hstep
      rintro ⟨ρ, hρ, h1, h2⟩
      exact hne (by rw [hρ (h2.trans h1.symm)])
    unfold pathMatrix
    rw [if_pos adj]
  refine opBound_of_embedding hk (levelMatrix A B s) (levelMatrix_nonneg A B s) (pathMatrix N S)
    pathMatrix_nonneg (lam N S) (opBound_pathMatrix h2S) ι₁ ι₂ inj1 inj2 hle _ (Real.exp_pos _).le
    ?_
  rw [← Real.exp_nat_mul]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have : ((2 * k : ℕ) : ℝ) * (Real.log (lam N S) / (2 * k)) = Real.log (lam N S) := by
    push_cast; field_simp
  rw [this, Real.exp_log (lam_pos h2S)]

/-- **Norm of the matching matrix between two consecutive levels.** -/
theorem opBound_levelMatrix (A B : Finset ℤ) (s : ℕ) (hA : s ≤ A.card) (hB : s ≤ B.card) :
    OpBound (levelMatrix A B s)
      (Real.exp (((A.card + B.card : ℕ) : ℝ) * F (s / ((A.card + B.card : ℕ) : ℝ)))) := by
  refine ⟨(Real.exp_pos _).le, fun x => ?_⟩
  set q := A.card + B.card with hq
  set c : ℕ → ℝ := fun k =>
    Real.exp ((((k * (2 * q) : ℕ) : ℝ) + 1) * F (((k * (2 * s) : ℕ) : ℝ) / (((k * (2 * q) : ℕ) : ℝ) + 1))
      / (2 * k)) with hc
  have bound : ∀ k : ℕ, k ≠ 0 → ∑ I, (∑ J, levelMatrix A B s I J * x J) ^ 2
      ≤ c k ^ 2 * ∑ J, x J ^ 2 := by
    intro k hk
    have h2S : 2 * (k * (2 * s)) ≤ k * (2 * q) := by
      calc 2 * (k * (2 * s)) = k * (2 * (2 * s)) := by ring
        _ ≤ k * (2 * q) := Nat.mul_le_mul_left _ (by omega)
    have h := (opBound_levelMatrix_aux A B s k hk hA hB).2 x
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
    exact div_le_div_of_nonneg_right (log_lam_le h2S) (by positivity)
  have inv0 : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have lim : Tendsto c atTop (𝓝 (Real.exp ((q : ℝ) * F (s / (q : ℝ))))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    have main : Tendsto (fun k : ℕ => ((q : ℝ) + 1 / k / 2) *
        F ((2 * s) / (2 * q + 1 / k))) atTop (𝓝 ((q : ℝ) * F (s / (q : ℝ)))) := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · have hs : s = 0 := by omega
        have e : ∀ k : ℕ, ((q : ℝ) + 1 / k / 2) * F ((2 * s) / (2 * q + 1 / k)) = 0 := by
          intro k; simp [hs, F_zero]
        simp only [e]
        simp [h0]
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
        have h1 : Tendsto (fun k : ℕ => (q : ℝ) + 1 / k / 2) atTop (𝓝 q) := by
          simpa using (inv0.div_const 2).const_add (q : ℝ)
        have h2 : Tendsto (fun k : ℕ => (2 * (s : ℝ)) / (2 * q + 1 / k)) atTop (𝓝 (s / q)) := by
          have e : (s : ℝ) / q = (2 * s) / (2 * q + 0) := by
            rw [add_zero, mul_div_mul_left _ _ two_ne_zero]
          rw [e]
          refine tendsto_const_nhds.div (inv0.const_add _) ?_
          rw [add_zero]; exact mul_ne_zero two_ne_zero hq0
        exact h1.mul ((F_continuous.tendsto _).comp h2)
    refine main.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e : ((2 * s) / (2 * q + 1 / k) : ℝ) =
        ((k * (2 * s) : ℕ) : ℝ) / (((k * (2 * q) : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
    rw [e]
    push_cast
    field_simp
  refine ge_of_tendsto ((lim.pow 2).mul_const (∑ J, x J ^ 2)) ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  exact bound k hk

end RibbonTilings
