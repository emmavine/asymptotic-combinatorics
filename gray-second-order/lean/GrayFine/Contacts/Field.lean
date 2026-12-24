module

public import GrayFine.Cycles.Walsh

/-!
# The signed field of a set of holes

The core directions are those with index less than `κ`. If every core subcube contains as many even holes as odd holes, the
indicator of the holes is the sum of incident values of an explicit field, obtained by symmetrizing the core directions
one after the other. All bounds for this field are bounds for averages of the indicator.
-/

@[expose] public section

open Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Contact

variable {d : ℕ}

/-- The sign of a vertex in the core directions. -/
def cs (κ : ℕ) (v : V d) : ℝ := ∏ i : Fin d, if i.val < κ then Cycles.sgn true (v i) else 1

lemma cs_flip {κ : ℕ} (v : V d) {i : Fin d} (hi : i.val < κ) : cs κ (bitFlip i v) = - cs κ v := by
  unfold cs
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => if j.val < κ then Cycles.sgn true (v j) else 1) (mem_univ i)]
  have h : ∏ x ∈ univ.erase i, (if x.val < κ then Cycles.sgn true (bitFlip i v x) else 1) =
      ∏ x ∈ univ.erase i, (if x.val < κ then Cycles.sgn true (v x) else 1) :=
    prod_congr rfl fun x hx => by rw [RuskeySavage.flip_apply_ne (mem_erase.mp hx).1]
  rw [h, ite_eq_left hi, ite_eq_left hi, RuskeySavage.flip_apply_self]
  cases v i <;> norm_num [Cycles.sgn]

lemma cs_mul_self (κ : ℕ) (v : V d) : cs κ v * cs κ v = 1 := by
  unfold cs
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  split
  · exact Cycles.sgn_mul_self _ _
  · exact one_mul _

/-- The core subcube of a vertex. -/
def cell (κ : ℕ) (v : V d) : Finset (V d) := univ.filter fun u => ∀ i : Fin d, κ ≤ i.val → u i = v i

/-- The function after the symmetrization of the first directions. -/
def G (f : V d → ℝ) : ℕ → V d → ℝ
  | 0 => f
  | t + 1 => fun v => if h : t < d then (G f t v - G f t (bitFlip ⟨t, h⟩ v)) / 2 else G f t v

lemma G_step (f : V d → ℝ) {t : ℕ} (h : t < d) (v : V d) :
    G f (t + 1) v = (G f t v - G f t (bitFlip ⟨t, h⟩ v)) / 2 := by
  simp only [G, h, dite_true]

lemma G_step' (f : V d → ℝ) {t : ℕ} (h : ¬ t < d) (v : V d) : G f (t + 1) v = G f t v := by
  simp only [G, h, dite_false]

lemma G_succ (f : V d → ℝ) (i : Fin d) (v : V d) : G f (i.val + 1) v = (G f i.val v - G f i.val (bitFlip i v)) / 2 :=
  G_step f i.isLt v

lemma flip_swap (i j : Fin d) (v : V d) : bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  funext k
  by_cases hi : k = i
  · subst hi
    rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne h, RuskeySavage.flip_apply_ne h,
      RuskeySavage.flip_apply_self]
  · by_cases hj : k = j
    · subst hj
      rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hi,
        RuskeySavage.flip_apply_self]
    · rw [RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hj, RuskeySavage.flip_apply_ne hj,
        RuskeySavage.flip_apply_ne hi]

/-- `G f t` is antisymmetric in the first `t` directions. -/
lemma G_anti (f : V d → ℝ) (t : ℕ) (i : Fin d) (hi : i.val < t) (v : V d) : G f t (bitFlip i v) = - G f t v := by
  induction t generalizing v with
  | zero => omega
  | succ t ih =>
    by_cases h : t < d
    · rw [G_step f h, G_step f h]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · rw [flip_swap, ih h', ih h']
        ring
      · have : i = ⟨t, h⟩ := Fin.ext h'
        rw [← this, RuskeySavage.flip_flip]
        ring
    · rw [G_step' f h, G_step' f h]
      have := i.isLt
      exact ih (by omega) v

lemma cell_flip {κ : ℕ} (v : V d) {i : Fin d} (hi : i.val < κ) (g : V d → ℝ) :
    ∑ u ∈ cell κ v, g (bitFlip i u) = ∑ u ∈ cell κ v, g u := by
  have hm (u : V d) (hu : u ∈ cell κ v) : bitFlip i u ∈ cell κ v := by
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    rw [RuskeySavage.flip_apply_ne (fun h => by subst h; omega)]
    exact (mem_filter.mp hu).2 j hj
  exact sum_nbij' (bitFlip i) (bitFlip i) hm hm (fun _ _ => RuskeySavage.flip_flip _ _)
    (fun _ _ => RuskeySavage.flip_flip _ _) fun _ _ => rfl

lemma G_sum (f : V d → ℝ) (κ : ℕ) (v : V d) (t : ℕ) (ht : t ≤ κ) :
    ∑ u ∈ cell κ v, cs κ u * G f t u = ∑ u ∈ cell κ v, cs κ u * f u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega)]
    by_cases h : t < d
    · have h1 : ∑ u ∈ cell κ v, cs κ u * G f t (bitFlip ⟨t, h⟩ u) = - ∑ u ∈ cell κ v, cs κ u * G f t u := by
        rw [← cell_flip v (i := ⟨t, h⟩) ht (fun u => cs κ u * G f t u), ← sum_neg_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [cs_flip u (i := ⟨t, h⟩) ht]
        ring
      have h2 : ∑ u ∈ cell κ v, cs κ u * G f (t + 1) u =
          (∑ u ∈ cell κ v, cs κ u * G f t u - ∑ u ∈ cell κ v, cs κ u * G f t (bitFlip ⟨t, h⟩ u)) / 2 := by
        rw [← sum_sub_distrib, sum_div]
        refine sum_congr rfl fun u _ => ?_
        rw [G_step f h]
        ring
      rw [h2, h1]
      ring
    · refine sum_congr rfl fun u _ => ?_
      rw [G_step' f h]

/-- An antisymmetric function on a core subcube is a multiple of the sign. -/
lemma anti_const {κ : ℕ} {g : V d → ℝ} (hg : ∀ i : Fin d, i.val < κ → ∀ v, g (bitFlip i v) = - g v) (v u : V d)
    (hu : u ∈ cell κ v) : cs κ u * g u = cs κ v * g v := by
  have key : ∀ n (u : V d), hammingDist u v = n → u ∈ cell κ v → cs κ u * g u = cs κ v * g v := by
    intro n
    induction n with
    | zero => intro u h _; rw [hammingDist_eq_zero.mp h]
    | succ n ih =>
      intro u h hu
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
        by_contra hn
        push Not at hn
        rw [funext hn, hammingDist_self] at h
        omega
      have hiκ : i.val < κ := by
        by_contra hlt
        exact hi ((mem_filter.mp hu).2 i (not_lt.mp hlt))
      have h1 := RuskeySavage.hammingDist_flip_of_ne hi
      have h2 := ih (bitFlip i u) (by omega) (by
        refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
        rw [RuskeySavage.flip_apply_ne (fun h => by subst h; omega)]
        exact (mem_filter.mp hu).2 j hj)
      rw [cs_flip u hiκ, hg i hiκ] at h2
      linarith
  exact key _ u rfl hu

/-- If the holes are balanced, the symmetrization gives zero. -/
lemma G_zero (f : V d → ℝ) {κ : ℕ} (hf : ∀ v, ∑ u ∈ cell κ v, cs κ u * f u = 0) (v : V d) : G f κ v = 0 := by
  have h1 := G_sum f κ v κ le_rfl
  rw [hf, sum_congr rfl fun u hu => anti_const (G_anti f κ) v u hu, sum_const, nsmul_eq_mul] at h1
  have h2 : ((cell κ v).card : ℝ) ≠ 0 := by
    have : v ∈ cell κ v := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
    exact_mod_cast (card_pos.mpr ⟨v, this⟩).ne'
  have h3 := (mul_eq_zero.mp h1).resolve_left h2
  have h4 := cs_mul_self κ v
  rcases mul_eq_zero.mp h3 with h | h
  · rw [h] at h4; norm_num at h4
  · exact h

/-- The field of the symmetrization. -/
def P₀ (κ : ℕ) (f : V d → ℝ) : Field d := fun v i => if i.val < κ then (G f i.val v + G f i.val (bitFlip i v)) / 2 else 0

lemma P₀_symm (κ : ℕ) (f : V d → ℝ) : Symm (P₀ κ f) := by
  intro v i
  unfold P₀
  split
  · rw [RuskeySavage.flip_flip, add_comm]
  · rfl

lemma P₀_sum (f : V d → ℝ) {κ : ℕ} (hκ : κ ≤ d) (hf : ∀ v, ∑ u ∈ cell κ v, cs κ u * f u = 0) (v : V d) :
    bd (P₀ κ f) v = f v := by
  have h : ∀ t ≤ d, ∑ i : Fin d, (if i.val < t then (G f i.val v + G f i.val (bitFlip i v)) / 2 else 0) = f v - G f t v := by
    intro t
    induction t with
    | zero => intro _; simp [G]
    | succ t ih =>
      intro ht
      have h1 (i : Fin d) : (if i.val < t + 1 then (G f i.val v + G f i.val (bitFlip i v)) / 2 else 0) =
          (if i.val < t then (G f i.val v + G f i.val (bitFlip i v)) / 2 else 0) +
          if i = ⟨t, ht⟩ then (G f t v + G f t (bitFlip ⟨t, ht⟩ v)) / 2 else 0 := by
        by_cases hi : i = ⟨t, ht⟩
        · subst hi
          simp
        · have hi' : i.val ≠ t := fun h => hi (Fin.ext h)
          rw [ite_eq_right hi, add_zero]
          by_cases hlt : i.val < t
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      simp_rw [h1]
      rw [sum_add_distrib, ih (by omega), sum_ite_eq' univ, ite_eq_left (mem_univ _)]
      have h2 := G_succ f ⟨t, ht⟩ v
      simp only at h2
      rw [h2]
      ring
  have h1 := h κ hκ
  rw [G_zero f hf, sub_zero] at h1
  exact h1

/-! ### Averages -/

lemma avV_flip (f : V d → ℝ) (i : Fin d) (v : V d) : avV (fun u => f (bitFlip i u)) v = avV f (bitFlip i v) := by
  unfold avV
  congr 1
  exact sum_congr rfl fun j _ => by rw [flip_swap]

lemma avV_G (f : V d → ℝ) (t : ℕ) (v : V d) : avV (G f t) v = G (avV f) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    by_cases h : t < d
    · rw [G_step _ h, ← ih, ← ih, ← avV_flip]
      simp only [avV, G_step f h, ← sum_div, sum_sub_distrib]
      ring
    · rw [G_step' _ h, ← ih]
      unfold avV
      congr 1
      exact sum_congr rfl fun j _ => by rw [G_step' f h]

lemma av_P₀ (κ : ℕ) (f : V d → ℝ) : av (P₀ κ f) = P₀ κ (avV f) := by
  funext v i
  unfold av P₀
  split
  · rw [← avV_G, ← avV_G, ← avV_flip]
    simp only [avV, ← sum_div, sum_add_distrib]
    ring
  · simp

lemma G_bound {f : V d → ℝ} {a : ℝ} (hf : ∀ v, |f v| ≤ a) (t : ℕ) (v : V d) : |G f t v| ≤ a := by
  induction t generalizing v with
  | zero => exact hf v
  | succ t ih =>
    by_cases h : t < d
    · rw [G_step f h]
      have h1 := abs_le.mp (ih v)
      have h2 := abs_le.mp (ih (bitFlip ⟨t, h⟩ v))
      rw [abs_le]
      constructor <;> linarith
    · rw [G_step' f h]
      exact ih v

lemma P₀_bound {f : V d → ℝ} {a : ℝ} (hf : ∀ v, |f v| ≤ a) (κ : ℕ) (v : V d) (i : Fin d) : |P₀ κ f v i| ≤ a := by
  unfold P₀
  split
  · have h1 := abs_le.mp (G_bound hf i.val v)
    have h2 := abs_le.mp (G_bound hf i.val (bitFlip i v))
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hf v)

lemma P₀_support (κ : ℕ) (f : V d → ℝ) (v : V d) {i : Fin d} (hi : ¬ i.val < κ) : P₀ κ f v i = 0 := ite_eq_right hi

/-- Subtracting a constant only changes the first direction. -/
lemma G_sub_const (f : V d → ℝ) (c : ℝ) (t : ℕ) (v : V d) (ht : 0 < t) (hd : 0 < d) :
    G (fun u => f u - c) t v = G f t v := by
  induction t generalizing v with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [G_step _ hd, G_step _ hd]
      simp only [G]
      ring
    · by_cases h : t < d
      · rw [G_step _ h, G_step _ h, ih v h0, ih _ h0]
      · rw [G_step' _ h, G_step' _ h, ih v h0]

/-- The centered field: the constant part is spread over all directions. -/
def holeField (κ : ℕ) (f : V d → ℝ) (η : ℝ) : Field d := fun v i =>
  P₀ κ f v i - (if i.val = 0 then η else 0) + η / d

lemma holeField_symm (κ : ℕ) (f : V d → ℝ) (η : ℝ) : Symm (holeField κ f η) := by
  intro v i
  unfold holeField
  rw [P₀_symm]

lemma sum_first (hd : 0 < d) (η : ℝ) : ∑ i : Fin d, (if i.val = 0 then η else 0) = η := by
  rw [sum_eq_single ⟨0, hd⟩] <;> simp
  intro b hb hb'
  exact absurd (Fin.ext hb') hb

lemma holeField_sum (hd : 0 < d) {κ : ℕ} (hκ : κ ≤ d) {f : V d → ℝ} (η : ℝ)
    (hf : ∀ v, ∑ u ∈ cell κ v, cs κ u * f u = 0) (v : V d) : bd (holeField κ f η) v = f v := by
  have h := P₀_sum f hκ hf v
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold bd holeField at *
  rw [sum_add_distrib, sum_sub_distrib, h, sum_first hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma av_holeField (hd : 0 < d) (κ : ℕ) (f : V d → ℝ) (η : ℝ) : av (holeField κ f η) = holeField κ (avV f) η := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := av_P₀ κ f
  funext v i
  have h1 := congrFun (congrFun h v) i
  unfold av at h1 ⊢
  unfold holeField
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    ← h1]
  field_simp

/-- The first average is small. -/
lemma holeField_inc (hd : 0 < d) (κ : ℕ) {f : V d → ℝ} {a η : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hf : ∀ v, |avV f v| ≤ a) :
    IncLe (av (holeField κ f η)) (κ * a + 2 * η) := by
  intro v
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [av_holeField hd]
  have h1 (i : Fin d) : |holeField κ (avV f) η v i| ≤ (if i.val < κ then a else 0) + (if i.val = 0 then η else 0) + η / d := by
    unfold holeField
    have h2 : |P₀ κ (avV f) v i| ≤ if i.val < κ then a else 0 := by
      split
      · exact P₀_bound hf κ v i
      · next h => rw [P₀_support _ _ _ h, abs_zero]
    have h3 : 0 ≤ (if i.val = 0 then η else 0) := by split <;> simp [hη]
    have h4 : 0 ≤ η / d := by positivity
    have h5 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_first hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hd', ← sum_filter, sum_const, nsmul_eq_mul]
  have h6 : ((univ.filter fun i : Fin d => i.val < κ).card : ℝ) ≤ κ := by
    have : (univ.filter fun i : Fin d => i.val < κ).card ≤ (range κ).card :=
      card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
    rw [card_range] at this
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right h6 ha
  linarith

/-- The third average is small, if the third average of the indicator is almost constant. -/
lemma holeField_cube (hd : 0 < d) (κ : ℕ) {f : V d → ℝ} {a η : ℝ} (hη : 0 ≤ η)
    (hκ : 0 < κ) (hf : ∀ v, |avV (avV (avV f)) v - η| ≤ a) (v : V d) (i : Fin d) :
    |av (av (av (holeField κ f η))) v i| ≤ a + η / d := by
  rw [av_holeField hd, av_holeField hd, av_holeField hd]
  set g := avV (avV (avV f))
  have h1 : P₀ κ g v i - (if i.val = 0 then η else 0) = P₀ κ (fun u => g u - η) v i := by
    unfold P₀
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, h0, ite_eq_left hκ, ite_eq_left hκ]
      simp only [G]
      ring
    · rw [ite_eq_right h0, sub_zero, G_sub_const g η _ _ (by omega) hd, G_sub_const g η _ _ (by omega) hd]
  have h2 : |P₀ κ (fun u => g u - η) v i| ≤ a := P₀_bound hf κ v i
  have h3 : 0 ≤ η / d := by positivity
  unfold holeField
  rw [h1]
  have h4 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

end GrayFine.Contact
