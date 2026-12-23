module

public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Access after the removal, abstract form

`P` is the matrix of the walk before the removal, `Q` the matrix after it, `D` the set of the touched pieces.
`access_lower` bounds from below the mass of the walks of `Q` that reach `A` after `t` steps:

* a walk of `P` that avoids `D` at the times `1, …, t - 1` survives up to a constant factor;
* the mass that meets `D` at the time `j` is bounded in three ranges of `j`, as in the article.

It is used for the walk and for the reversed walk.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : ι → ι → ℝ}

lemma it_nonneg (hP : ∀ x y, 0 ≤ P x y) {f : ι → ℝ} (hf : ∀ v, 0 ≤ f v) (j : ℕ) (v : ι) :
    0 ≤ iterP P j f v := by
  induction j generalizing v with
  | zero => exact hf v
  | succ j ih => exact sum_nonneg fun u _ => mul_nonneg (hP v u) (ih u)

lemma it_mono (hP : ∀ x y, 0 ≤ P x y) {f g : ι → ℝ} (h : ∀ v, f v ≤ g v) (j : ℕ) (v : ι) :
    iterP P j f v ≤ iterP P j g v := by
  induction j generalizing v with
  | zero => exact h v
  | succ j ih => exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (hP v u)

lemma it_smul (c : ℝ) (f : ι → ℝ) (j : ℕ) (v : ι) :
    iterP P j (fun u => c * f u) v = c * iterP P j f v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    show ∑ u, P v u * iterP P j (fun u => c * f u) u = c * ∑ u, P v u * iterP P j f u
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [ih u]; ring

lemma it_add (i j : ℕ) (f : ι → ℝ) (v : ι) : iterP P (i + j) f v = iterP P i (iterP P j f) v := by
  induction i generalizing v with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add]
    exact sum_congr rfl fun u _ => by rw [ih u]

/-- A uniform bound is preserved. -/
lemma it_le (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y ≤ 1) {f : ι → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ v, f v ≤ m) (j : ℕ) (v : ι) : iterP P j f v ≤ m := by
  induction j generalizing v with
  | zero => exact h v
  | succ j ih =>
    calc ∑ u, P v u * iterP P j f u ≤ ∑ u, P v u * m :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (hP v u)
      _ = (∑ u, P v u) * m := (sum_mul _ _ _).symm
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right (h1 v) hm
      _ = m := one_mul m

/-- An entrywise upper bound of the matrices gives an upper bound of the iterates. -/
lemma it_le_of_le (hQ : ∀ x y, 0 ≤ Q x y) (hP : ∀ x y, 0 ≤ P x y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, Q x y ≤ c * P x y) {f : ι → ℝ} (hf : ∀ v, 0 ≤ f v) (j : ℕ) (v : ι) :
    iterP Q j f v ≤ c ^ j * iterP P j f v := by
  induction j generalizing v with
  | zero => simp [iterP]
  | succ j ih =>
    calc ∑ u, Q v u * iterP Q j f u ≤ ∑ u, c * P v u * (c ^ j * iterP P j f u) :=
          sum_le_sum fun u _ => mul_le_mul (h v u) (ih u) (it_nonneg hQ hf j u)
            (mul_nonneg hc (hP v u))
      _ = c ^ (j + 1) * ∑ u, P v u * iterP P j f u := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring

/-- Mass of the walks of `m` steps from `v` to `A` that avoid `D` at the intermediate times. -/
def avd (P : ι → ι → ℝ) (A D : Finset ι) : ℕ → ι → ℝ
  | 0, v => indS A v
  | 1, v => ∑ u, P v u * indS A u
  | m + 2, v => ∑ u, P v u * (if u ∈ D then 0 else avd P A D (m + 1) u)

/-- Mass that meets `D` at the time `j`, for walks of `m` steps. -/
def hit (P : ι → ι → ℝ) (A D : Finset ι) (m j : ℕ) (v : ι) : ℝ :=
  iterP P j (fun u => if u ∈ D then iterP P (m - j) (indS A) u else 0) v

lemma avd_nonneg (hP : ∀ x y, 0 ≤ P x y) (A D : Finset ι) : ∀ m v, 0 ≤ avd P A D m v
  | 0, v => by unfold avd indS; split_ifs <;> norm_num
  | 1, v => sum_nonneg fun u _ => mul_nonneg (hP v u) (by unfold indS; split_ifs <;> norm_num)
  | m + 2, v => sum_nonneg fun u _ => mul_nonneg (hP v u) (by
      split_ifs
      · exact le_rfl
      · exact avd_nonneg hP A D (m + 1) u)

/-- **Loss.** The mass that is lost by avoiding `D` is at most the sum of the masses that meet it. -/
theorem loss (hP : ∀ x y, 0 ≤ P x y) (A D : Finset ι) (m : ℕ) (v : ι) :
    iterP P (m + 1) (indS A) v ≤ avd P A D (m + 1) v +
      ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j v := by
  induction m generalizing v with
  | zero => simp only [zero_add]; simp [avd, iterP]
  | succ m ih =>
    -- first step
    have h1 : ∀ u, iterP P (m + 1) (indS A) u ≤ (if u ∈ D then 0 else avd P A D (m + 1) u) +
        ((if u ∈ D then iterP P (m + 1) (indS A) u else 0) +
          ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j u) := by
      intro u
      have hs : 0 ≤ ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j u := sum_nonneg fun j _ =>
        it_nonneg hP (fun w => by
          split_ifs
          · exact it_nonneg hP (fun w => by unfold indS; split_ifs <;> norm_num) _ _
          · exact le_rfl) _ _
      split_ifs with hu
      · linarith
      · have := ih u; linarith
    have h2 : iterP P (m + 1 + 1) (indS A) v ≤ ∑ u, P v u *
        ((if u ∈ D then 0 else avd P A D (m + 1) u) +
          ((if u ∈ D then iterP P (m + 1) (indS A) u else 0) +
            ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j u)) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h1 u) (hP v u)
    refine h2.trans (le_of_eq ?_)
    simp only [mul_add, sum_add_distrib]
    congr 1
    -- the time of the visit is shifted by one
    have h3 : ∑ j ∈ Finset.Icc 1 (m + 1), hit P A D (m + 1 + 1) j v =
        hit P A D (m + 1 + 1) 1 v + ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1 + 1) (j + 1) v := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (by omega : 1 ≤ m + 1), add_comm]
      congr 1
      refine (sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_).symm
      · intro j hj; rw [mem_Icc] at hj; rw [mem_Ioc]; omega
      · intro i _ j _ h; omega
      · intro j hj; rw [mem_Ioc] at hj; exact ⟨j - 1, by rw [mem_Icc]; omega, by omega⟩
      · intro j _; rfl
    rw [h3]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    show _ = ∑ u, P v u * iterP P j (fun u => if u ∈ D then
      iterP P (m + 1 + 1 - (j + 1)) (indS A) u else 0) u
    rw [show m + 1 + 1 - (j + 1) = m + 1 - j by omega]
    rfl

/-- The walks of `P` that avoid `D` survive in `Q`. `fx x`: the exit of `x` is free; `fe y`: the entry of `y`
is free. -/
theorem survive (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) {A D : Finset ι} {fx fe : ι → Prop}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x y, fx x → fe y → c * P x y ≤ Q x y) (hD : ∀ x, x ∉ D → fx x ∧ fe x)
    (hA : ∀ x ∈ A, fe x) : ∀ m v, fx v → c ^ (m + 1) * avd P A D (m + 1) v ≤
      iterP Q (m + 1) (indS A) v := by
  have hi : ∀ (B : Finset ι) (v : ι), 0 ≤ indS B v := fun B v => by unfold indS; split_ifs <;> norm_num
  intro m
  induction m with
  | zero =>
    intro v hv
    show c ^ (0 + 1) * ∑ u, P v u * indS A u ≤ ∑ u, Q v u * indS A u
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases hu : u ∈ A
    · have := h v u hv (hA u hu)
      unfold indS; rw [if_pos hu, zero_add, pow_one, mul_one, mul_one]; exact this
    · unfold indS; rw [if_neg hu]; simp
  | succ m ih =>
    intro v hv
    show c ^ (m + 1 + 1) * ∑ u, P v u * (if u ∈ D then 0 else avd P A D (m + 1) u) ≤
      ∑ u, Q v u * iterP Q (m + 1) (indS A) u
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rw [mul_zero, mul_zero]; exact mul_nonneg (hQ v u) (it_nonneg hQ (hi A) _ _)
    · obtain ⟨h1, h2⟩ := hD u hu
      calc c ^ (m + 1 + 1) * (P v u * avd P A D (m + 1) u)
          = (c * P v u) * (c ^ (m + 1) * avd P A D (m + 1) u) := by ring
        _ ≤ _ := mul_le_mul (h v u hv h2) (ih u h1)
            (mul_nonneg (pow_nonneg hc _) (avd_nonneg hP A D _ u)) (hQ v u)

/-- **Access after the removal.** `χ` is the density of `A`, `β` bounds the mass of one step into `D`, `γ` the
mass of `A` after `J` steps, `δ` the mass of `D` after at least `t/2` steps. -/
theorem access_lower (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y ≤ 1) (hQ : ∀ x y, 0 ≤ Q x y)
    {A D : Finset ι} {fx fe : ι → Prop} {c χ β γ δ : ℝ} {t J : ℕ} (hc : 0 ≤ c) (hχ : 0 ≤ χ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 1 ≤ t)
    (h : ∀ x y, fx x → fe y → c * P x y ≤ Q x y) (hD : ∀ x, x ∉ D → fx x ∧ fe x)
    (hA : ∀ x ∈ A, fe x)
    (hlow : ∀ x, χ / 2 ≤ iterP P t (indS A) x)
    (hup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ x, iterP P j (indS A) x ≤ 2 * χ)
    (hstep : ∀ x, iterP P 1 (indS D) x ≤ β)
    (hfar : ∀ x, iterP P J (indS A) x ≤ γ)
    (hmass : ∀ j, t ≤ 2 * j → j ≤ t → ∀ x, iterP P j (indS D) x ≤ δ)
    (hclose : ∀ s, 1 ≤ s → s < J → ∀ v ∈ D, iterP P s (indS A) v = 0)
    (hsmall : t * (2 * χ * β + γ * δ) ≤ χ / 4) {v : ι} (hv : fx v) :
    c ^ t * (χ / 4) ≤ iterP Q t (indS A) v := by
  have hi : ∀ (B : Finset ι) (v : ι), 0 ≤ indS B v := fun B v => by unfold indS; split_ifs <;> norm_num
  have hδ : 0 ≤ δ := (it_nonneg hP (hi D) t v).trans (hmass t (by omega) le_rfl v)
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  -- bound of each visit
  have hhit : ∀ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j v ≤ 2 * χ * β + γ * δ := by
    intro j hj
    rw [mem_Icc] at hj
    have hgen : ∀ (b : ℝ), 0 ≤ b → (∀ u ∈ D, iterP P (m + 1 - j) (indS A) u ≤ b) →
        hit P A D (m + 1) j v ≤ b * iterP P j (indS D) v := by
      intro b _ hb'
      unfold hit
      rw [← it_smul]
      refine it_mono hP (fun u => ?_) j v
      unfold indS
      by_cases hu : u ∈ D
      · rw [if_pos hu, if_pos hu, mul_one]; exact hb' u hu
      · rw [if_neg hu, if_neg hu, mul_zero]
    by_cases h1 : m + 1 ≤ 2 * (m + 1 - j)
    · -- early visit
      have h2 := hgen (2 * χ) (by linarith) fun u _ => hup _ h1 (by omega) u
      have h3 : iterP P j (indS D) v ≤ β := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [it_add]; exact it_le hP hP1 hβ hstep i v
      have h4 : 2 * χ * iterP P j (indS D) v ≤ 2 * χ * β := mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : 0 ≤ γ * δ := mul_nonneg hγ hδ
      linarith
    · by_cases h2 : J ≤ m + 1 - j
      · -- late visit, far from the target
        have h3 := hgen γ hγ fun u _ => by
          rw [show m + 1 - j = (m + 1 - j - J) + J by omega, it_add]
          exact it_le hP hP1 hγ hfar _ u
        have h4 : γ * iterP P j (indS D) v ≤ γ * δ :=
          mul_le_mul_of_nonneg_left (hmass j (by omega) (by omega) v) hγ
        have h5 : 0 ≤ 2 * χ * β := by positivity
        linarith
      · -- visit close to the target: impossible for reasons of level
        have h3 := hgen 0 le_rfl fun u hu => (hclose _ (by omega) (by omega) u hu).le
        have h5 : 0 ≤ 2 * χ * β := by positivity
        have h6 : 0 ≤ γ * δ := mul_nonneg hγ hδ
        linarith
  have h1 := loss hP A D m v
  have h2 : ∑ j ∈ Finset.Icc 1 m, hit P A D (m + 1) j v ≤ χ / 4 := by
    refine (sum_le_card_nsmul _ _ _ hhit).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc]
    refine le_trans ?_ hsmall
    have h5 : 0 ≤ 2 * χ * β + γ * δ := by have := mul_nonneg hγ hδ; positivity
    refine mul_le_mul_of_nonneg_right ?_ h5
    push_cast [Nat.add_sub_cancel]
    linarith
  have h3 : χ / 4 ≤ avd P A D (m + 1) v := by have := hlow v; linarith
  exact (mul_le_mul_of_nonneg_left h3 (pow_nonneg hc _)).trans (survive hP hQ hc h hD hA m v hv)

end Combined.Skel
