module

public import Superposition.Fourth.Split

/-!
# The fourth moment of the increments
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## Pairs through one or two cells -/

/-- The second symbol of the pair of first symbol `c` through the cell `(y, v)`. -/
noncomputable def mate (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (y v c : Fin n) : Fin n :=
  (par b v)⁻¹ (U (par a y c))

theorem tg_eq_iff {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    (U : Perm (Fin n)) (y v c i : Fin n) : tg a b U (c, i) y = v ↔ i = mate a b U y v c := by
  unfold tg mate
  have h1 : (a c)⁻¹ y = par a y c := (par_apply ha y c).symm
  rw [Perm.mul_apply, Perm.mul_apply]
  simp only
  rw [h1, eq_comm (a := i), Perm.inv_eq_iff_eq, eq_comm (a := U _), par_eq_iff hb]

theorem tg_mate {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    (U : Perm (Fin n)) (y v c : Fin n) : tg a b U (c, mate a b U y v c) y = v := (tg_eq_iff ha hb U y v c _).2 rfl

/-- The number of pairs through two cells. -/
def dbl (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (y v y' v' : Fin n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => tg a b U p y = v ∧ tg a b U p y' = v').card

theorem dbl_eq_tie {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    {y v y' v' : Fin n} (hy : y ≠ y') (hv : v ≠ v') : ∃ g f : Perm (Fin n), (∀ x, g x ≠ x) ∧ (∀ x, f x ≠ x) ∧
      ∀ U, dbl a b U y v y' v' = tie g f U := by
  refine ⟨par a y' * (par a y)⁻¹, par b v' * (par b v)⁻¹, ?_, ?_, fun U => ?_⟩
  · intro x e
    rw [Perm.mul_apply] at e
    have := latin_ne (par_latin ha) hy ((par a y)⁻¹ x)
    exact this ((apply_symm_apply (par a y) x).trans e.symm)
  · intro x e
    rw [Perm.mul_apply] at e
    have := latin_ne (par_latin hb) hv ((par b v)⁻¹ x)
    exact this ((apply_symm_apply (par b v) x).trans e.symm)
  · unfold dbl tie
    refine card_bij (fun p _ => par a y p.1) (fun p hp => ?_) (fun p hp q hq e => ?_) fun x hx => ?_
    · obtain ⟨c, i⟩ := p
      obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have e1 := (tg_eq_iff ha hb U y v c i).1 h1
      have e2 := (tg_eq_iff ha hb U y' v' c i).1 h2
      simp only [Perm.mul_apply]
      rw [show (par a y)⁻¹ (par a y c) = c from symm_apply_apply _ _]
      change U (par a y' c) = par b v' (mate a b U y v c)
      rw [← e1, e2]
      exact (apply_symm_apply (par b v') _).symm
    · obtain ⟨c, i⟩ := p
      obtain ⟨d, j⟩ := q
      have cd : c = d := (par a y).injective e
      subst cd
      rw [(tg_eq_iff ha hb U y v c i).1 (mem_filter.1 hp).2.1, (tg_eq_iff ha hb U y v c j).1 (mem_filter.1 hq).2.1]
    · have h := (mem_filter.1 hx).2
      set c := (par a y)⁻¹ x with hc
      have xc : par a y c = x := apply_symm_apply _ _
      refine ⟨(c, mate a b U y v c), mem_filter.2 ⟨mem_univ _, tg_mate ha hb U y v c, ?_⟩, xc⟩
      rw [tg_eq_iff ha hb]
      simp only [Perm.mul_apply] at h
      rw [← hc] at h
      unfold mate
      rw [xc, h]
      exact (symm_apply_apply (par b v') _).symm

theorem dbl_moment : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ y v y' v' : Fin n, y ≠ y' → v ≠ v' →
      av (fun U => (dbl a b U y v y' v' : ℝ) ^ 4) ≤ C := by
  obtain ⟨C, C0, n₀, h⟩ := tieMoment 4
  refine ⟨C, C0, n₀, fun n hn a b ha hb y v y' v' hy hv => ?_⟩
  obtain ⟨g, f, hg, hf, e⟩ := dbl_eq_tie ha hb hy hv
  simp only [e]
  exact h n hn g f hg hf

/-! ## The remainder -/

theorem rest_le_dbl (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) {y v : Fin n}
    (hy : y ∈ unused σ t) (hv : v ∈ unused τ t) : |rest a b U σ τ t y v| ≤ 36 / ((n - t : ℕ) : ℝ) ^ 2 *
      ∑ x ∈ (unused σ t).erase y ×ˢ (unused τ t).erase v, (dbl a b U y x.2 x.1 v : ℝ) := by
  classical
  set A := univ.filter fun p : Fin n × Fin n => tg a b U p y ≠ v ∧ tg a b U p y ∈ unused τ t ∧
    (tg a b U p).symm v ∈ unused σ t with hA
  have h1 : |rest a b U σ τ t y v| ≤ ∑ p ∈ A, 36 / ((n - t : ℕ) : ℝ) ^ 2 := by
    unfold rest
    rw [hA, sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    by_cases c : tg a b U p y ≠ v ∧ tg a b U p y ∈ unused τ t ∧ (tg a b U p).symm v ∈ unused σ t
    · rw [if_pos c]
      by_cases al : Alive a b U σ τ t p
      · rw [if_pos ⟨al, c⟩]
        refine gam_le (cells_le a b U σ τ t p) ?_
        have ne : y ≠ (tg a b U p).symm v := fun e => c.1 (by rw [e, apply_symm_apply])
        have sub : ({y, (tg a b U p).symm v} : Finset (Fin n)) ⊆
            (unused σ t).filter fun z => tg a b U p z ∈ unused τ t := by
          intro z hz
          rcases mem_insert.1 hz with e | e
          · rw [e]; exact mem_filter.2 ⟨hy, c.2.1⟩
          · rw [mem_singleton.1 e]; exact mem_filter.2 ⟨c.2.2, by rw [apply_symm_apply]; exact hv⟩
        have := card_le_card sub
        rwa [card_pair ne] at this
      · rw [if_neg fun q => al q.1, abs_zero]; positivity
    · rw [if_neg c, if_neg fun q => c q.2, abs_zero]
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : A.card ≤ ∑ x ∈ (unused σ t).erase y ×ˢ (unused τ t).erase v, dbl a b U y x.2 x.1 v := by
    unfold dbl
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => ⟨((tg a b U p).symm v, tg a b U p y), p⟩) (fun p hp => ?_)
      fun p _ q _ e => by simp only [Sigma.mk.injEq, heq_eq_eq] at e; exact e.2
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 (mem_coe.1 hp)).2
    refine mem_coe.2 (mem_sigma.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨fun e => h1 ?_, h3⟩, mem_erase.2 ⟨h1, h2⟩⟩,
      mem_filter.2 ⟨mem_univ _, rfl, apply_symm_apply _ _⟩⟩)
    simp only at e
    rw [← e, apply_symm_apply]
  exact_mod_cast h2

theorem rest_moment : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ (σ τ : Perm (Fin n)) (t : ℕ), t < n → ∀ y ∈ unused σ t, ∀ v ∈ unused τ t,
      av (fun U => rest a b U σ τ t y v ^ 4) ≤ C := by
  obtain ⟨C, C0, n₀, h⟩ := dbl_moment
  refine ⟨36 ^ 4 * C, by positivity, n₀, fun n hn a b ha hb σ τ t ht y hy v hv => ?_⟩
  set N : ℝ := ((n - t : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt ht
  set X := (unused σ t).erase y ×ˢ (unused τ t).erase v with hX
  have cX : (X.card : ℝ) ≤ N ^ 2 := by
    have : X.card ≤ (n - t) * (n - t) := by
      rw [hX, card_product]
      exact Nat.mul_le_mul ((card_erase_le).trans (card_unused σ t).le) ((card_erase_le).trans (card_unused τ t).le)
    have : (X.card : ℝ) ≤ ((n - t : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) := by exact_mod_cast this
    rw [sq]; exact this
  have pt : ∀ U : Perm (Fin n), rest a b U σ τ t y v ^ 4 ≤
      (36 / N ^ 2) ^ 4 * ((N ^ 2) ^ 3 * ∑ x ∈ X, (dbl a b U y x.2 x.1 v : ℝ) ^ 4) := by
    intro U
    have a1 := rest_le_dbl a b U σ τ t hy hv
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 4
    rw [mul_pow] at a2
    have e : |rest a b U σ τ t y v| ^ 4 = rest a b U σ τ t y v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [e] at a2
    refine a2.trans (mul_le_mul_of_nonneg_left ((sum_four X _).trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) cX 3)
      (sum_nonneg fun _ _ => by positivity)
  refine (av_mono pt).trans ?_
  rw [av_mul, av_mul, av_sum]
  have s : ∑ x ∈ X, av (fun U => (dbl a b U y x.2 x.1 v : ℝ) ^ 4) ≤ N ^ 2 * C := by
    have each : ∀ x ∈ X, av (fun U => (dbl a b U y x.2 x.1 v : ℝ) ^ 4) ≤ C := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      exact h n hn a b ha hb y x.2 x.1 v (mem_erase.1 h1).1.symm (mem_erase.1 h2).1
    refine (sum_le_sum each).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cX C0
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (by positivity)) (by positivity)).trans (le_of_eq ?_)
  rw [div_pow]; field_simp

/-! ## The load -/

/-- The weight of a pair. -/
noncomputable def wgt (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (p : Fin n × Fin n) : ℝ :=
  if Alive a b U σ τ t p then psi (n - t) (cells a b U σ τ t p) else 0

theorem wgt_le (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (p : Fin n × Fin n) :
    |wgt a b U σ τ t p| ≤ 6 := by
  unfold wgt
  split_ifs
  · exact psi_le (cells_le a b U σ τ t p) (Nat.sub_pos_of_lt ht)
  · rw [abs_zero]; norm_num

theorem load_eq {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) :
    load a b U σ τ t y v = ∑ c, wgt a b U σ τ t (c, mate a b U y v c) := by
  unfold load
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  have : ∀ i, (if tg a b U (c, i) y = v then
      (if Alive a b U σ τ t (c, i) then psi (n - t) (cells a b U σ τ t (c, i)) else 0) else 0) =
      if i = mate a b U y v c then wgt a b U σ τ t (c, i) else 0 := fun i =>
    if_congr (tg_eq_iff ha hb U y v c i) rfl rfl
  rw [sum_congr rfl fun i _ => this i, sum_ite_eq' univ (mate a b U y v c), if_pos (mem_univ _)]

/-- The coincidences which can change the life of a pair: `V` shows the pair in the row `x`, where the row `x'` was used
to compute it. -/
noncomputable def follow (a b : Fin n → Perm (Fin n)) (V U : Perm (Fin n)) (y v x x' : Fin n) : Finset (Fin n) :=
  univ.filter fun c => par a y c ≠ x' ∧ V (a c x) = b (mate a b U y v c) (U x')

/-- The effect of one exchange of two rows on the weight of a pair which keeps its two symbols. -/
theorem wgt_move (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (x₁ x₂ : Fin n)
    (p : Fin n × Fin n) : |wgt a b (U * swap x₁ x₂) σ τ t p - wgt a b U σ τ t p| ≤
      6 * ∑ x ∈ ({x₁, x₂} : Finset (Fin n)), ∑ x' ∈ ({x₁, x₂} : Finset (Fin n)),
        (if (τ * σ⁻¹) (a p.1 x) = b p.2 (U x') then (1 : ℝ) else 0) +
      12 / ((n - t : ℕ) : ℝ) * ∑ x ∈ ({x₁, x₂} : Finset (Fin n)), if a p.1 x ∈ unused σ t then (1 : ℝ) else 0 := by
  classical
  set X : Finset (Fin n) := {x₁, x₂} with hX
  set U' := U * swap x₁ x₂ with hU'
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  -- the targets differ only at two columns
  have same : ∀ z, (a p.1)⁻¹ z ∉ X → tg a b U' p z = tg a b U p z := by
    intro z hz
    simp only [hX, mem_insert, mem_singleton, not_or] at hz
    unfold tg
    simp only [Perm.mul_apply, hU']
    rw [swap_apply_of_ne_of_ne hz.1 hz.2]
  have value : ∀ z, (a p.1)⁻¹ z ∈ X → (∃ x' ∈ X, tg a b U' p z = b p.2 (U x')) ∧ ∃ x' ∈ X, tg a b U p z = b p.2 (U x') := by
    intro z hz
    unfold tg
    simp only [Perm.mul_apply, hU']
    refine ⟨⟨swap x₁ x₂ ((a p.1)⁻¹ z), ?_, rfl⟩, ⟨_, hz, rfl⟩⟩
    simp only [hX, mem_insert, mem_singleton] at hz ⊢
    rcases hz with h | h
    · rw [h, swap_apply_left]; exact Or.inr rfl
    · rw [h, swap_apply_right]; exact Or.inl rfl
  set H := ∑ x ∈ X, ∑ x' ∈ X, (if (τ * σ⁻¹) (a p.1 x) = b p.2 (U x') then (1 : ℝ) else 0) with hH
  set C := ∑ x ∈ X, if a p.1 x ∈ unused σ t then (1 : ℝ) else 0 with hC
  have nn : ∀ x ∈ X, ∀ x' ∈ X, (0 : ℝ) ≤ if (τ * σ⁻¹) (a p.1 x) = b p.2 (U x') then (1 : ℝ) else 0 :=
    fun _ _ _ _ => by split_ifs <;> norm_num
  have H0 : 0 ≤ H := sum_nonneg fun x hx => sum_nonneg fun x' hx' => nn x hx x' hx'
  have C0 : 0 ≤ C := sum_nonneg fun x _ => by split_ifs <;> norm_num
  have q0 : 0 ≤ 12 / ((n - t : ℕ) : ℝ) * C := by positivity
  -- a change of life
  have life : ¬(Alive a b U' σ τ t p ↔ Alive a b U σ τ t p) → 1 ≤ H := by
    intro h
    have ex : ∃ j : Fin n, j.val < t ∧ (a p.1)⁻¹ (σ j) ∈ X ∧ (tg a b U' p (σ j) = τ j ∨ tg a b U p (σ j) = τ j) := by
      by_contra no
      push Not at no
      refine h ⟨fun al j hj => ?_, fun al j hj => ?_⟩
      · by_cases m : (a p.1)⁻¹ (σ j) ∈ X
        · exact (no j hj m).2
        · rw [← same _ m]; exact al j hj
      · by_cases m : (a p.1)⁻¹ (σ j) ∈ X
        · exact (no j hj m).1
        · rw [same _ m]; exact al j hj
    obtain ⟨j, _, m, e⟩ := ex
    obtain ⟨⟨u, hu, eu⟩, ⟨u', hu', eu'⟩⟩ := value _ m
    have V : (τ * σ⁻¹) (a p.1 ((a p.1)⁻¹ (σ j))) = τ j := by
      rw [show a p.1 ((a p.1)⁻¹ (σ j)) = σ j from apply_symm_apply _ _, Perm.mul_apply,
        show σ⁻¹ (σ j) = j from symm_apply_apply _ _]
    have pick : ∀ x' ∈ X, τ j = b p.2 (U x') → 1 ≤ H := by
      intro x' hx' ee
      refine le_trans ?_ (single_le_sum (fun x hx => sum_nonneg fun x' hx' => nn x hx x' hx') m)
      refine le_trans ?_ (single_le_sum (fun x' hx' => nn _ m x' hx') hx')
      rw [if_pos (V.trans ee)]
    rcases e with e | e
    · exact pick u hu (e.symm.trans eu)
    · exact pick u' hu' (e.symm.trans eu')
  by_cases eqv : Alive a b U' σ τ t p ↔ Alive a b U σ τ t p
  · -- same life
    unfold wgt
    by_cases al : Alive a b U σ τ t p
    · rw [if_pos al, if_pos (eqv.2 al)]
      refine (psi_lip' (cells_le a b U' σ τ t p) (cells_le a b U σ τ t p)).trans ?_
      have d : |(cells a b U' σ τ t p : ℝ) - cells a b U σ τ t p| ≤ C := by
        set D := (unused σ t).filter fun z => (a p.1)⁻¹ z ∈ X with hD
        have cD : (D.card : ℝ) ≤ C := by
          have : D ⊆ (X.filter fun x => a p.1 x ∈ unused σ t).image fun x => a p.1 x := by
            intro z hz
            obtain ⟨h1, h2⟩ := mem_filter.1 hz
            have ez : a p.1 ((a p.1)⁻¹ z) = z := apply_symm_apply _ _
            exact mem_image.2 ⟨_, mem_filter.2 ⟨h2, by rw [ez]; exact h1⟩, ez⟩
          have := (card_le_card this).trans card_image_le
          rw [hC, sum_boole]; exact_mod_cast this
        have one : ∀ W W' : Perm (Fin n), (∀ z, (a p.1)⁻¹ z ∉ X → tg a b W p z = tg a b W' p z) →
            cells a b W σ τ t p ≤ cells a b W' σ τ t p + D.card := by
          intro W W' h
          unfold cells
          refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          by_cases m : (a p.1)⁻¹ z ∈ X
          · exact mem_union_right _ (mem_filter.2 ⟨h1, m⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨h1, by rw [← h z m]; exact h2⟩)
        have o1 : (cells a b U' σ τ t p : ℝ) ≤ cells a b U σ τ t p + D.card := by exact_mod_cast one U' U same
        have o2 : (cells a b U σ τ t p : ℝ) ≤ cells a b U' σ τ t p + D.card := by
          exact_mod_cast one U U' fun z hz => (same z hz).symm
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul_of_nonneg_left d (show 0 ≤ 12 / ((n - t : ℕ) : ℝ) by positivity)
      linarith
    · rw [if_neg al, if_neg fun h => al (eqv.1 h), sub_zero, abs_zero]; linarith
  · have h1 := life eqv
    have : |wgt a b U' σ τ t p - wgt a b U σ τ t p| ≤ 6 := by
      unfold wgt
      by_cases al : Alive a b U σ τ t p
      · have al' : ¬Alive a b U' σ τ t p := fun h => eqv ⟨fun _ => al, fun _ => h⟩
        rw [if_pos al, if_neg al', zero_sub, abs_neg]
        exact psi_le (cells_le a b U σ τ t p) (Nat.sub_pos_of_lt ht)
      · have al' : Alive a b U' σ τ t p := by
          by_contra h; exact eqv ⟨fun q => absurd q h, fun q => absurd q al⟩
        rw [if_neg al, if_pos al', sub_zero]
        exact psi_le (cells_le a b U' σ τ t p) (Nat.sub_pos_of_lt ht)
    linarith

end Superposition
