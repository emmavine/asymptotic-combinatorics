module

public import Mathlib

/-!
# Local systems of involutions and the linear balancing scheme

`s i` (`i : Fin m`) are involutions of a set `Ω`, and `s i`, `s j` commute as soon as `|i - j| ≥ 2`.
`deg x` is the number of `i` with `s i x ≠ x`. Starting from `F 0 = 1`, put `G j = F j / deg` and
`F (j + 1) = - (1/2) * ∑ v, D v (G j)`, where `D v f x = f (s v x) - f x`. The main result `exists_bound_F`
is `|F k x| ≤ K / deg x ^ k` with `K` depending on `k` only.
-/

@[expose] public section

namespace Ruskey

open Finset

/-- `|i - j| ≥ r`. -/
def Far (r : ℕ) {m : ℕ} (i j : Fin m) : Prop := (i : ℕ) + r ≤ j ∨ (j : ℕ) + r ≤ i

lemma Far.symm {r m : ℕ} {i j : Fin m} (h : Far r i j) : Far r j i := Or.symm h

lemma Far.mono {r r' m : ℕ} {i j : Fin m} (h : Far r i j) (hr : r' ≤ r) : Far r' i j := by
  unfold Far at *; omega

lemma Far.ne {r m : ℕ} {i j : Fin m} (h : Far r i j) (hr : 1 ≤ r) : i ≠ j := by
  rintro rfl; unfold Far at h; omega

/-- Involutions indexed by `0, ..., m - 1` which commute at distance at least two. -/
structure LocalSys (m : ℕ) (Ω : Type) where
  s : Fin m → Ω → Ω
  invol : ∀ i x, s i (s i x) = x
  comm : ∀ i j x, Far 2 i j → s i (s j x) = s j (s i x)

namespace LocalSys

variable {m : ℕ} {Ω : Type} (S : LocalSys m Ω)

open Classical in
/-- Indicator of `s i x ≠ x`. -/
noncomputable def av (i : Fin m) (x : Ω) : ℝ := if S.s i x = x then 0 else 1

/-- Number of moves available at `x`. -/
noncomputable def deg (x : Ω) : ℝ := ∑ i, S.av i x

/-- Difference in the direction `i`. -/
def D (i : Fin m) (f : Ω → ℝ) : Ω → ℝ := fun x => f (S.s i x) - f x

/-- Iterated difference. -/
def Ds (l : List (Fin m)) (f : Ω → ℝ) : Ω → ℝ := l.foldr S.D f

@[simp] lemma Ds_nil (f : Ω → ℝ) : S.Ds [] f = f := rfl

lemma Ds_cons (i : Fin m) (l : List (Fin m)) (f : Ω → ℝ) (x : Ω) :
    S.Ds (i :: l) f x = S.Ds l f (S.s i x) - S.Ds l f x := rfl

lemma s_inj (i : Fin m) {x y : Ω} (h : S.s i x = S.s i y) : x = y := by
  rw [← S.invol i x, h, S.invol]

lemma av_nonneg (i : Fin m) (x : Ω) : 0 ≤ S.av i x := by unfold av; split_ifs <;> norm_num
lemma av_le_one (i : Fin m) (x : Ω) : S.av i x ≤ 1 := by unfold av; split_ifs <;> norm_num

lemma av_far {i j : Fin m} (h : Far 2 i j) (x : Ω) : S.av i (S.s j x) = S.av i x := by
  unfold av
  rw [S.comm i j x h]
  by_cases h' : S.s i x = x
  · rw [if_pos h', h', if_pos rfl]
  · rw [if_neg h', if_neg fun e => h' (S.s_inj j e)]

lemma av_self (i : Fin m) (x : Ω) : S.av i (S.s i x) = S.av i x := by
  unfold av
  rw [S.invol]
  by_cases h' : S.s i x = x
  · rw [if_pos h', if_pos h'.symm]
  · rw [if_neg h', if_neg fun e => h' e.symm]

lemma D_comm {i j : Fin m} (h : Far 2 i j) (f : Ω → ℝ) : S.D i (S.D j f) = S.D j (S.D i f) := by
  funext x
  simp only [D]
  rw [S.comm i j x h]; ring

lemma card_near (r : ℕ) (i : Fin m) :
    haveI := Classical.decPred fun v : Fin m => ¬ Far r v i
    (univ.filter fun v : Fin m => ¬ Far r v i).card ≤ 2 * r := by
  classical
  have h : ((univ.filter fun v : Fin m => ¬ Far r v i).image fun v : Fin m => (v : ℕ)) ⊆
      Finset.Ico ((i : ℕ) + 1 - r) ((i : ℕ) + r) := by
    intro k hk
    simp only [mem_image, mem_filter, mem_univ, true_and] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    unfold Far at hv
    rw [Finset.mem_Ico]; omega
  have h1 := card_le_card h
  rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
  refine le_trans (le_of_eq (by congr)) (h1.trans (by omega))

lemma abs_D_deg_le (i : Fin m) (x : Ω) : |S.D i S.deg x| ≤ 2 := by
  classical
  have h1 : S.D i S.deg x = ∑ k, (S.av k (S.s i x) - S.av k x) := by
    simp only [D, deg, sum_sub_distrib]
  have h2 : ∀ k, |S.av k (S.s i x) - S.av k x| ≤ if ((k : ℕ) = i + 1 ∨ (k : ℕ) + 1 = i) then 1 else 0 := by
    intro k
    split_ifs with h
    · have := S.av_nonneg k x; have := S.av_le_one k x
      have := S.av_nonneg k (S.s i x); have := S.av_le_one k (S.s i x)
      rw [abs_le]; constructor <;> linarith
    · by_cases hk : k = i
      · subst hk; rw [S.av_self]; simp
      · have : Far 2 k i := by
          have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
          unfold Far; omega
        rw [S.av_far this]; simp
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h2 k).trans ?_)
  rw [sum_boole]
  have h3 : (univ.filter fun k : Fin m => (k : ℕ) = i + 1 ∨ (k : ℕ) + 1 = i).image (fun v : Fin m => (v : ℕ)) ⊆
      {(i : ℕ) + 1, (i : ℕ) - 1} := by
    intro k hk
    simp only [mem_image, mem_filter, mem_univ, true_and] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    simp only [mem_insert, mem_singleton]; omega
  have h4 := card_le_card h3
  rw [card_image_of_injective _ Fin.val_injective] at h4
  exact_mod_cast h4.trans card_le_two

lemma D_D_deg {i j : Fin m} (h : Far 3 i j) : S.D i (S.D j S.deg) = 0 := by
  funext x
  have h1 : S.D i (S.D j S.deg) x = ∑ k, S.D i (S.D j (S.av k)) x := by
    simp only [D, deg, sum_sub_distrib]
  rw [h1]
  refine sum_eq_zero fun k _ => ?_
  have h0 : ∀ v, Far 2 k v → S.D v (S.av k) = 0 := fun v hv => by
    funext y; simp only [D, Pi.zero_apply]; rw [S.av_far hv]; ring
  by_cases hk : Far 2 k j
  · rw [h0 j hk]; simp [D]
  · have h2 : Far 2 k i := by unfold Far at *; omega
    rw [S.D_comm (h.mono (by norm_num)), h0 i h2]; simp [D]

/-! ## Iterated differences -/

lemma Ds_perm {l l' : List (Fin m)} (h : l.Perm l') (hl : l.Pairwise (Far 2)) (f : Ω → ℝ) :
    S.Ds l f = S.Ds l' f := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.pairwise_cons] at hl
    simp only [Ds, List.foldr_cons] at ih ⊢
    rw [ih hl.2]
  | swap a b l =>
    simp only [Ds, List.foldr_cons]
    refine S.D_comm ?_ _
    rw [List.pairwise_cons] at hl
    exact hl.1 a (by simp)
  | trans h1 h2 ih1 ih2 =>
    rw [ih1 hl, ih2 ((h1.pairwise_iff fun h => Far.symm h).1 hl)]

lemma Ds_append (l : List (Fin m)) (v : Fin m) (f : Ω → ℝ) : S.Ds l (S.D v f) = S.Ds (l ++ [v]) f := by
  simp [Ds]

lemma Ds_D_far {l : List (Fin m)} {v : Fin m} (hl : l.Pairwise (Far 2)) (hv : ∀ k ∈ l, Far 2 v k)
    (f : Ω → ℝ) : S.Ds l (S.D v f) = S.Ds (v :: l) f := by
  rw [S.Ds_append]
  refine (S.Ds_perm (List.perm_append_singleton v l).symm (List.pairwise_cons.2 ⟨hv, hl⟩) f).symm

lemma Ds_sum {ι : Type} (T : Finset ι) (l : List (Fin m)) (f : ι → Ω → ℝ) (x : Ω) :
    S.Ds l (fun y => ∑ t ∈ T, f t y) x = ∑ t ∈ T, S.Ds l (f t) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [Ds_cons, ih, sum_sub_distrib]

lemma Ds_const_mul (c : ℝ) (l : List (Fin m)) (f : Ω → ℝ) (x : Ω) :
    S.Ds l (fun y => c * f y) x = c * S.Ds l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [Ds_cons, ih]; ring

lemma list_sum_map_sub {β : Type} (l : List β) (f g : β → ℝ) :
    (l.map fun b => f b - g b).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Leibniz formula for a product with `deg`. -/
lemma Ds_mul_deg (G : Ω → ℝ) {l : List (Fin m)} (hl : l.Pairwise (Far 3)) (x : Ω) :
    S.Ds l (fun y => S.deg y * G y) x = S.deg x * S.Ds l G x +
      (l.map fun k => S.D k S.deg x * S.Ds (l.erase k) G (S.s k x)).sum := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨hi, hl⟩ := hl
    rw [Ds_cons, ih hl, ih hl, Ds_cons]
    have h1 : (l.map fun k => S.D k S.deg (S.s i x) * S.Ds (l.erase k) G (S.s k (S.s i x))).sum -
        (l.map fun k => S.D k S.deg x * S.Ds (l.erase k) G (S.s k x)).sum =
        (l.map fun k => S.D k S.deg x * S.Ds ((i :: l).erase k) G (S.s k x)).sum := by
      rw [← list_sum_map_sub]
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      have hik := hi k hk
      have h2 : S.D k S.deg (S.s i x) = S.D k S.deg x := by
        have := congrFun (S.D_D_deg hik) x
        simp only [D, Pi.zero_apply] at this ⊢
        linarith
      rw [h2, List.erase_cons_tail (by simpa using hik.ne (by norm_num)), Ds_cons,
        ← S.comm i k x (hik.mono (by norm_num))]
      ring
    rw [List.map_cons, List.sum_cons, List.erase_cons_head, ← h1]
    simp only [D]
    ring

/-! ## Classes of decay -/

/-- `|D_l f| ≤ K |l| / deg ^ (j + |l|)` for all lists `l` of indices at mutual distances at least `r`. -/
def Bd (r j : ℕ) (K : ℕ → ℝ) (f : Ω → ℝ) : Prop :=
  ∀ l : List (Fin m), l.Pairwise (Far r) → ∀ x, |S.Ds l f x| ≤ K l.length * (S.deg x)⁻¹ ^ (j + l.length)

variable {S}

lemma inv_deg_le (h1 : ∀ x, 1 ≤ S.deg x) (i : Fin m) (x : Ω) : (S.deg (S.s i x))⁻¹ ≤ 3 * (S.deg x)⁻¹ := by
  have h2 := abs_le.1 (S.abs_D_deg_le i x)
  have h3 := h1 x
  have h4 := h1 (S.s i x)
  simp only [D] at h2
  have h5 : S.deg x ≤ 3 * S.deg (S.s i x) := by linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  rw [mul_assoc, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ (by linarith)]
  linarith

lemma inv_deg_pow_le (h1 : ∀ x, 1 ≤ S.deg x) (i : Fin m) (x : Ω) (p : ℕ) :
    (S.deg (S.s i x))⁻¹ ^ p ≤ 3 ^ p * (S.deg x)⁻¹ ^ p := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith [h1 (S.s i x)])) (inv_deg_le h1 i x) p

/-- Constants for the division by `deg`. -/
noncomputable def divK (j : ℕ) (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => K 0
  | r + 1 => K (r + 1) + 2 * (r + 1) * 3 ^ (j + 1 + r) * divK j K r

lemma divK_nonneg {j : ℕ} {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) : ∀ r, 0 ≤ divK j K r
  | 0 => hK 0
  | r + 1 => by
    have := divK_nonneg (j := j) hK r
    have := hK (r + 1)
    unfold divK; positivity

lemma list_abs_sum_le {β : Type} (l : List β) (f : β → ℝ) (c : ℝ) (h : ∀ b ∈ l, |f b| ≤ c) :
    |(l.map f).sum| ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h b (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

/-- Division by the degree gains one order. -/
lemma Bd.div (h1 : ∀ x, 1 ≤ S.deg x) {r j : ℕ} (hr : 3 ≤ r) {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) {F : Ω → ℝ}
    (hF : S.Bd r j K F) : S.Bd r (j + 1) (divK j K) fun x => (S.deg x)⁻¹ * F x := by
  set G : Ω → ℝ := fun x => (S.deg x)⁻¹ * F x with hG
  have e : F = fun y => S.deg y * G y := by
    funext y
    rw [hG]; simp only
    rw [mul_inv_cancel_left₀ (by linarith [h1 y])]
  have main : ∀ q : ℕ, ∀ l : List (Fin m), l.length = q → l.Pairwise (Far r) → ∀ x,
      |S.Ds l G x| ≤ divK j K q * (S.deg x)⁻¹ ^ (j + 1 + q) := by
    intro q
    induction q with
    | zero =>
      intro l hl _ x
      obtain rfl := List.length_eq_zero_iff.1 hl
      have h2 := hF [] List.Pairwise.nil x
      have h3 : 0 ≤ (S.deg x)⁻¹ := inv_nonneg.2 (by linarith [h1 x])
      simp only [Ds_nil, List.length_nil, add_zero, divK] at h2 ⊢
      rw [hG]; simp only
      rw [abs_mul, abs_of_nonneg h3, pow_succ]
      calc _ ≤ (S.deg x)⁻¹ * (K 0 * (S.deg x)⁻¹ ^ j) := mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    | succ q ih =>
      intro l hl hp x
      have h3 : 0 < S.deg x := by linarith [h1 x]
      have hF' := hF l hp x
      rw [e, S.Ds_mul_deg G (hp.imp fun h => h.mono hr), hl] at hF'
      set R := (l.map fun k => S.D k S.deg x * S.Ds (l.erase k) G (S.s k x)).sum with hR
      have hRb : |R| ≤ l.length * (2 * (divK j K q * (3 ^ (j + 1 + q) * (S.deg x)⁻¹ ^ (j + 1 + q)))) := by
        refine list_abs_sum_le _ _ _ fun k hk => ?_
        rw [abs_mul]
        refine mul_le_mul (S.abs_D_deg_le k x) ?_ (abs_nonneg _) (by norm_num)
        have h4 := ih (l.erase k) (by rw [List.length_erase_of_mem hk, hl]; rfl)
          (hp.sublist List.erase_sublist) (S.s k x)
        exact h4.trans (mul_le_mul_of_nonneg_left (inv_deg_pow_le h1 k x _) (divK_nonneg hK q))
      have h5 : |S.deg x * S.Ds l G x| ≤ K (q + 1) * (S.deg x)⁻¹ ^ (j + (q + 1)) +
          l.length * (2 * (divK j K q * (3 ^ (j + 1 + q) * (S.deg x)⁻¹ ^ (j + 1 + q)))) := by
        have : S.deg x * S.Ds l G x = (S.deg x * S.Ds l G x + R) - R := by ring
        rw [this]
        exact (abs_sub _ _).trans (add_le_add hF' hRb)
      rw [abs_mul, abs_of_pos h3, hl] at h5
      have h6 : |S.Ds l G x| = (S.deg x)⁻¹ * (S.deg x * |S.Ds l G x|) := by
        rw [inv_mul_cancel_left₀ h3.ne']
      rw [h6]
      refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 h3.le)).trans_eq ?_
      rw [show divK j K (q + 1) = K (q + 1) + 2 * (q + 1) * 3 ^ (j + 1 + q) * divK j K q from rfl]
      generalize (S.deg x)⁻¹ = u
      push_cast
      ring
  intro l hl x
  exact main l.length l rfl hl x

/-- Constants for the sum of the differences. -/
noncomputable def sumK (r j : ℕ) (K : ℕ → ℝ) (q : ℕ) : ℝ :=
  K (q + 1) + 2 * r * q * (K q * (3 ^ (j + q) + 1))

lemma sumK_nonneg {r j : ℕ} {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) (q : ℕ) : 0 ≤ sumK r j K q := by
  have := hK q; have := hK (q + 1); unfold sumK; positivity

/-- The sum over all moves of the differences does not lose the gain. -/
lemma Bd.sum (h1 : ∀ x, 1 ≤ S.deg x) {r j : ℕ} (hr : 2 ≤ r) {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) {G : Ω → ℝ}
    (hG : S.Bd r j K G) : S.Bd (2 * r) j (sumK r j K) fun x => ∑ v, S.D v G x := by
  classical
  intro l hl x
  set q := l.length with hq
  set u := (S.deg x)⁻¹ with hu
  have hd : 0 < S.deg x := by linarith [h1 x]
  have hu0 : 0 ≤ u := inv_nonneg.2 hd.le
  have hlr : l.Pairwise (Far r) := hl.imp fun h => h.mono (by omega)
  have hl2 : l.Pairwise (Far 2) := hlr.imp fun h => h.mono hr
  rw [S.Ds_sum]
  have key : ∀ v : Fin m, |S.Ds l (S.D v G) x| ≤ S.av v x * (K (q + 1) * u ^ (j + (q + 1))) +
      (if ∃ i ∈ l, ¬ Far r v i then 1 else 0) * (K q * (3 ^ (j + q) + 1) * u ^ (j + q)) := by
    intro v
    have hKq := hK q
    have hKq' := hK (q + 1)
    by_cases hv : ∃ i ∈ l, ¬ Far r v i
    · rw [if_pos hv, one_mul]
      refine le_add_of_nonneg_of_le (mul_nonneg (S.av_nonneg v x) (by positivity)) ?_
      obtain ⟨i, hi, hvi⟩ := hv
      have hperm : l.Perm (i :: l.erase i) := List.perm_cons_erase hi
      have hp2 : (i :: l.erase i).Pairwise (Far (2 * r)) := (hperm.pairwise_iff fun h => Far.symm h).1 hl
      rw [List.pairwise_cons] at hp2
      have hvl : (v :: l.erase i).Pairwise (Far r) := by
        refine List.pairwise_cons.2 ⟨fun k hk => ?_, hp2.2.imp fun h => h.mono (by omega)⟩
        have := hp2.1 k hk
        unfold Far at *; omega
      have hvl' := List.pairwise_cons.1 hvl
      have e : S.Ds l (S.D v G) x = S.Ds (v :: l.erase i) G (S.s i x) - S.Ds (v :: l.erase i) G x := by
        rw [S.Ds_perm hperm hl2, Ds_cons,
          S.Ds_D_far (hvl'.2.imp fun h => h.mono hr) (fun k hk => (hvl'.1 k hk).mono hr)]
      have hlen : (v :: l.erase i).length = q := by
        rw [List.length_cons, List.length_erase_of_mem hi]
        have := List.length_pos_of_mem hi
        omega
      have a1 := hG _ hvl (S.s i x)
      have a2 := hG _ hvl x
      rw [hlen] at a1 a2
      rw [e]
      have a3 := mul_le_mul_of_nonneg_left (inv_deg_pow_le h1 i x (j + q)) hKq
      refine (abs_sub _ _).trans ((add_le_add (a1.trans a3) a2).trans_eq ?_)
      ring
    · rw [if_neg hv, zero_mul, add_zero]
      push Not at hv
      rw [S.Ds_D_far hl2 fun k hk => (hv k hk).mono hr]
      by_cases ha : S.s v x = x
      · rw [Ds_cons, ha, sub_self, abs_zero]
        exact mul_nonneg (S.av_nonneg v x) (by positivity)
      · have e : S.av v x = 1 := if_neg ha
        rw [e, one_mul]
        exact hG (v :: l) (List.pairwise_cons.2 ⟨hv, hlr⟩) x
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => key v).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_boole]
  have hcard : ((univ.filter fun v : Fin m => ∃ i ∈ l, ¬ Far r v i).card : ℝ) ≤ q * (2 * r) := by
    have h2 : (univ.filter fun v : Fin m => ∃ i ∈ l, ¬ Far r v i) ⊆
        l.toFinset.biUnion fun i => univ.filter fun v : Fin m => ¬ Far r v i := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, List.mem_toFinset] at hv ⊢
      exact hv
    have h3 := (card_le_card h2).trans (card_biUnion_le_card_mul _ _ (2 * r) fun i _ => by
      have := card_near r i; convert this)
    have h4 := h3.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le l))
    exact_mod_cast h4
  have hd2 : (∑ v, S.av v x) = S.deg x := rfl
  rw [hd2]
  have hKq := hK q
  have h5 : S.deg x * (K (q + 1) * u ^ (j + (q + 1))) = K (q + 1) * u ^ (j + q) := by
    rw [← add_assoc, pow_succ]
    have : S.deg x * u = 1 := mul_inv_cancel₀ hd.ne'
    linear_combination K (q + 1) * u ^ (j + q) * this
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ K q * (3 ^ (j + q) + 1) * u ^ (j + q) by positivity)
  unfold sumK
  linarith

lemma Bd.const_mul {r j : ℕ} {K : ℕ → ℝ} {f : Ω → ℝ} (hf : S.Bd r j K f) (c : ℝ) :
    S.Bd r j (fun q => |c| * K q) fun x => c * f x := by
  intro l hl x
  rw [S.Ds_const_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf l hl x) (abs_nonneg c)

/-! ## The scheme -/

variable (S)

/-- The successive defects: `F 0 = 1`, `F (j + 1) = - (1/2) ∑ v, D v (F j / deg)`. -/
noncomputable def F : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | j + 1 => fun x => (-1 / 2) * ∑ v, S.D v (fun y => (S.deg y)⁻¹ * F j y) x

/-- The successive densities `F j / deg`. -/
noncomputable def G (j : ℕ) (x : Ω) : ℝ := (S.deg x)⁻¹ * S.F j x

/-- **Decay of the defects**, with constants depending on `k` only. -/
theorem exists_bd_F (k : ℕ) : ∃ (r : ℕ) (K : ℕ → ℝ), 3 ≤ r ∧ (∀ i, 0 ≤ K i) ∧
    ∀ (m : ℕ) (Ω : Type) (S : LocalSys m Ω), (∀ x, 1 ≤ S.deg x) → S.Bd r k K (S.F k) := by
  induction k with
  | zero =>
    refine ⟨3, fun _ => 1, le_rfl, fun _ => zero_le_one, fun m Ω S h1 l _ x => ?_⟩
    have h0 : 0 ≤ (S.deg x)⁻¹ := inv_nonneg.2 (by linarith [h1 x])
    rcases l with _ | ⟨i, l⟩
    · simp [F]
    · have : ∀ (l : List (Fin m)) (x y : Ω), S.Ds l (S.F 0) x = S.Ds l (S.F 0) y := by
        intro l
        induction l with
        | nil => intro x y; rfl
        | cons i l ih => intro x y; rw [Ds_cons, Ds_cons, ih (S.s i x) x, ih (S.s i y) y]; ring
      rw [Ds_cons, this l (S.s i x) x, sub_self, abs_zero]
      positivity
  | succ k ih =>
    obtain ⟨r, K, hr, hK, h⟩ := ih
    refine ⟨2 * r, fun q => |(-1 / 2 : ℝ)| * sumK r (k + 1) (divK k K) q, by omega,
      fun i => mul_nonneg (abs_nonneg _) (sumK_nonneg (divK_nonneg hK) i), fun m Ω S h1 => ?_⟩
    exact (((h m Ω S h1).div h1 hr hK).sum h1 (by omega) (divK_nonneg hK)).const_mul _

theorem exists_bound_F (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (m : ℕ) (Ω : Type) (S : LocalSys m Ω), (∀ x, 1 ≤ S.deg x) → ∀ x, |S.F k x| ≤ K * (S.deg x)⁻¹ ^ k := by
  obtain ⟨r, K, -, hK, h⟩ := exists_bd_F k
  exact ⟨K 0, hK 0, fun m Ω S h1 x => h m Ω S h1 [] List.Pairwise.nil x⟩

/-- One step of the scheme: the symmetric weights `(G j x + G j y) / 2` have row sums `F j - F (j + 1)`. -/
lemma sum_av_G (h1 : ∀ x, 1 ≤ S.deg x) (j : ℕ) (x : Ω) :
    ∑ i, S.av i x * ((S.G j x + S.G j (S.s i x)) / 2) = S.F j x - S.F (j + 1) x := by
  have h2 : ∀ i, S.av i x * ((S.G j x + S.G j (S.s i x)) / 2) =
      S.av i x * S.G j x + 1 / 2 * S.D i (S.G j) x := by
    intro i
    unfold av D
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h3 : (∑ i, S.av i x) * S.G j x = S.F j x :=
    mul_inv_cancel_left₀ (show S.deg x ≠ 0 by have := h1 x; positivity) _
  have h4 : S.F (j + 1) x = (-1 / 2) * ∑ i, S.D i (S.G j) x := rfl
  rw [h3, h4]; ring

lemma sum_av_G_range (h1 : ∀ x, 1 ≤ S.deg x) (k : ℕ) (x : Ω) :
    ∑ i, S.av i x * ∑ j ∈ range k, ((S.G j x + S.G j (S.s i x)) / 2) = 1 - S.F k x := by
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun j _ => S.sum_av_G h1 j x, sum_range_sub']
  rfl

end LocalSys

end Ruskey
