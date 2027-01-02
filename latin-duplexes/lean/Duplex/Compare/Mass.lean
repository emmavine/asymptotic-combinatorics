module

public import Duplex.Gains.Sector

@[expose] public section

/-!
# The mass of the words in isolated pairs

The upper bound is `Gains.layer_bound`. For the lower bound, a word and a new pair of equal rows give a word as soon as they share no
letter, and the loss is controlled by the sum of the squares of the weights through one letter.
-/

namespace Duplex.Compare
open Finset NearTransversals NearTransversals.Reveal PerfectCovers.Full Duplex.Gains
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : Box n → ℝ} {τ : ℝ}

/-- The mass of the words with `2 l` rows in isolated pairs. -/
def mass (p : Box n → ℝ) (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) : ℝ := layer p (fun _ => 1) I l

lemma mass_eq (p : Box n → ℝ) (l : ℕ) : mass p I l = ∑ f : I → Box n, if #(twins f) = 2 * l then ∏ i, p (f i) else 0 := by
  unfold mass layer charge
  simp

lemma card_bound (f : I → Box n) : #{x : I × I | Bound f x} ≤ #(twins f) := by
  refine card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy e => ?_
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.2⟩
  · have h1 := (mem_filter.mp (mem_coe.mp hx)).2
    have h2 := (mem_filter.mp (mem_coe.mp hy)).2
    have t1 := h1.touch
    have t2 := h2.touch
    rw [e] at t1
    refine Prod.ext e ?_
    have h3 : x.2 ∈ ({y.1, y.2} : Finset I) := by rw [← t2, t1]; simp
    rw [mem_insert, mem_singleton] at h3
    exact h3.resolve_left fun h => h1.1 (e.trans h.symm)

/-- A word with a new pair of equal rows. -/
def glue (x : I × I) (v : Box n) (f : Rest x → Box n) : I → Box n := fun z => if h : z ≠ x.1 ∧ z ≠ x.2 then f ⟨z, h⟩ else v

lemma glue_rest (x : I × I) (v : Box n) (f : Rest x → Box n) (z : Rest x) : glue x v f z.1 = f z := by rw [glue, dif_pos z.2]
lemma glue_first (x : I × I) (v : Box n) (f : Rest x → Box n) : glue x v f x.1 = v := by rw [glue, dif_neg (by simp)]
lemma glue_second (x : I × I) (v : Box n) (f : Rest x → Box n) : glue x v f x.2 = v := by rw [glue, dif_neg (by simp)]
lemma cut_glue (x : I × I) (v : Box n) (f : Rest x → Box n) : cut x (glue x v f) = f := funext fun z => glue_rest x v f z

/-- The row shares no letter with the word. -/
def Away {x : I × I} (v : Box n) (f : Rest x → Box n) : Prop := ∀ z i, v i ≠ f z i

lemma glue_bound {x : I × I} (hx : x.1 ≠ x.2) {v : Box n} {f : Rest x → Box n} (h : Away v f) : Bound (glue x v f) x := by
  have e1 := glue_first x v f
  have e2 := glue_second x v f
  refine ⟨hx, by rw [e1, e2], by rw [tri, tagged_card]; simp, ?_, ?_⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨h1, h2⟩ := mem_lone.mp ha
    have h3 : ({x.1, x.2} : Finset I) ⊆ owners (tri (glue x v f)) a := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rw [mem_owners]
      rcases hz with rfl | rfl
      · exact h1
      · rw [tri, e2, ← e1]; exact h1
    have := card_le_card h3
    rw [card_pair hx, h2] at this
    omega
  · rw [← card_pair hx]
    refine card_le_card fun z hz => ?_
    obtain ⟨⟨i, a⟩, h1, h2⟩ := mem_touch.mp hz
    rw [mem_insert, mem_singleton]
    by_contra hc
    push Not at hc
    rw [tri, e1, mem_tagged] at h1
    rw [tri, show glue x v f z = f ⟨z, hc⟩ from glue_rest x v f ⟨z, hc⟩, mem_tagged] at h2
    exact h ⟨z, hc⟩ i (h1.2.trans h2.2.symm)

/-- Most of the squares are away from a word. -/
lemma away_sum (hτ : ∀ i a, ∑ v : Box n with v i = a, p v ^ 2 ≤ τ) {x : I × I} (f : Rest x → Box n) :
    ∑ v, p v ^ 2 - 3 * Fintype.card (Rest x) * τ ≤ ∑ v : Box n with Away v f, p v ^ 2 := by
  have h1 := sum_filter_add_sum_filter_not univ (fun v : Box n => Away v f) fun v => p v ^ 2
  have h2 : ∑ v : Box n with ¬ Away v f, p v ^ 2 ≤ ∑ y : Rest x × Fin 3, ∑ v : Box n with v y.2 = f y.1 y.2, p v ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    have pos : ∀ y : Rest x × Fin 3, 0 ≤ if v y.2 = f y.1 y.2 then p v ^ 2 else 0 := fun y => by split_ifs <;> positivity
    by_cases h : Away v f
    · rw [if_neg (not_not.mpr h)]; exact sum_nonneg fun y _ => pos y
    · rw [if_pos h]
      unfold Away at h
      push Not at h
      obtain ⟨z, i, hi⟩ := h
      have := single_le_sum (fun y _ => pos y) (mem_univ (z, i))
      rwa [if_pos hi] at this
  have h3 := h2.trans (sum_le_card_nsmul _ _ τ fun y _ => hτ _ _)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

/-- **One pair more.** -/
theorem mass_step (hp : ∀ v, 0 ≤ p v) (hτ : ∀ i a, ∑ v : Box n with v i = a, p v ^ 2 ≤ τ) (l : ℕ) (hI : Fintype.card I = 2 * (l + 1)) {N N' : ℝ}
    (hN : ∀ x : I × I, x.1 ≠ x.2 → N ≤ mass p (Rest x) l ∧ mass p (Rest x) l ≤ N') (t0 : 0 ≤ τ) :
    (2 * l + 1) * ((∑ v, p v ^ 2) * N - 6 * l * τ * N') ≤ mass p I (l + 1) := by
  have h1 : ∀ x : I × I, x.1 ≠ x.2 → (∑ v, p v ^ 2) * N - 6 * l * τ * N' ≤
      ∑ f : I → Box n, if Bound f x ∧ #(twins f) = 2 * (l + 1) then ∏ i, p (f i) else 0 := by
    intro x hx
    have hc : (Fintype.card (Rest x) : ℝ) = 2 * l := by
      have := card_rest hx
      have : Fintype.card (Rest x) = 2 * l := by omega
      rw [this]; push_cast; ring
    have h0 : (∑ v, p v ^ 2) * N - 6 * l * τ * N' ≤ (∑ v, p v ^ 2 - 6 * l * τ) * mass p (Rest x) l := by
      have a1 := mul_le_mul_of_nonneg_left (hN x hx).1 (sum_nonneg fun v _ => sq_nonneg (p v) : 0 ≤ ∑ v, p v ^ 2)
      have a2 := mul_le_mul_of_nonneg_left (hN x hx).2 (by positivity : 0 ≤ 6 * l * τ)
      rw [sub_mul]; linarith
    refine h0.trans ?_
    rw [mass_eq, mul_sum]
    have h2 : ∀ f : Rest x → Box n, (∑ v, p v ^ 2 - 6 * l * τ) * (if #(twins f) = 2 * l then ∏ i, p (f i) else 0) ≤
        ∑ v : Box n, if Away v f ∧ #(twins f) = 2 * l then p v ^ 2 * ∏ i, p (f i) else 0 := by
      intro f
      split_ifs with h
      · simp only [h, and_true]
        rw [← sum_filter, ← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => hp _)
        have := away_sum hτ f
        rw [hc] at this; linarith
      · simp [h]
    refine (sum_le_sum fun f _ => h2 f).trans ?_
    rw [← Fintype.sum_prod_type' (f := fun (f : Rest x → Box n) (v : Box n) =>
      if Away v f ∧ #(twins f) = 2 * l then p v ^ 2 * ∏ i, p (f i) else 0), ← sum_filter, ← sum_filter]
    refine sum_le_image (fun y => glue x y.2 y.1) ?_ ?_ ?_ fun _ _ => prod_nonneg fun _ _ => hp _
    · rintro ⟨f, v⟩ h
      obtain ⟨-, h3, h4⟩ := mem_filter.mp h
      have b := glue_bound hx h3
      refine mem_filter.mpr ⟨mem_univ _, b, ?_⟩
      rw [b.twins_card, cut_glue, h4]; ring
    · rintro ⟨f, v⟩ - ⟨f', v'⟩ - e
      dsimp only at e
      refine Prod.ext ?_ ?_
      · rw [← cut_glue x v f, e, cut_glue]
      · have := congrFun e x.1
        rwa [glue_first, glue_first] at this
    · rintro ⟨f, v⟩ -
      dsimp only
      rw [prod_rest hx, glue_first, glue_second]
      simp only [glue_rest]
      exact le_of_eq (by ring)
  have h5 : ∑ x : I × I with x.1 ≠ x.2, ∑ f : I → Box n, (if Bound f x ∧ #(twins f) = 2 * (l + 1) then ∏ i, p (f i) else 0) ≤
      (2 * (l + 1) : ℕ) * mass p I (l + 1) := by
    rw [sum_comm, mass_eq, mul_sum]
    refine sum_le_sum fun f _ => ?_
    have h0 : 0 ≤ ∏ i, p (f i) := prod_nonneg fun _ _ => hp _
    split_ifs with h
    · simp only [h, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have h6 := (card_le_card (filter_subset_filter (Bound f) (filter_subset (fun x : I × I => x.1 ≠ x.2) univ))).trans (card_bound f)
      rw [h] at h6
      exact_mod_cast h6
    · rw [mul_zero]
      exact (sum_eq_zero fun x _ => if_neg fun c => h c.2).le
  have h6 := (sum_le_sum fun x hx => h1 x (mem_filter.mp hx).2).trans h5
  have h7 : #({x : I × I | x.1 ≠ x.2} : Finset (I × I)) = (2 * l + 2) * (2 * l + 1) := by
    have : ({x : I × I | x.1 ≠ x.2} : Finset (I × I)) = univ.offDiag := by ext x; simp
    rw [this, offDiag_card, card_univ, hI, ← Nat.mul_sub_one]; rfl
  rw [sum_const, h7, nsmul_eq_mul] at h6
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (2 * (l + 1) : ℕ) by positivity)
  refine le_trans (le_of_eq ?_) h6
  push_cast; ring

lemma mass_empty (p : Box n → ℝ) (I : Type) [Fintype I] [DecidableEq I] (h : Fintype.card I = 0) : mass p I 0 = 1 := layer_empty I h

/-- The normalized mass is the term of the exponential series, up to a multiple of `n ^ 2 τ`. -/
theorem mass_near (hn : 0 < n) (hp : ∀ v, 0 ≤ p v) (hτ : ∀ i a, ∑ v : Box n with v i = a, p v ^ 2 ≤ τ) (t0 : 0 ≤ τ) {s : ℝ}
    (hs : s = (n : ℝ) ^ 2 * ∑ v, p v ^ 2) (s1 : s ≤ 2) (l : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 2 * l →
      (s / 2) ^ l / l.factorial - 3 * l ^ 2 * (n ^ 2 * τ) ≤ (n : ℝ) ^ (2 * l) / (2 * l).factorial * mass p I l ∧
        (n : ℝ) ^ (2 * l) / (2 * l).factorial * mass p I l ≤ (s / 2) ^ l / l.factorial := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have S0 : 0 ≤ ∑ v, p v ^ 2 := sum_nonneg fun v _ => sq_nonneg (p v)
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have small : ∀ l : ℕ, (s / 2) ^ l / l.factorial ≤ 1 := fun l => by
    rw [div_le_one (by positivity)]
    exact (pow_le_one₀ (by positivity) (by linarith)).trans (by exact_mod_cast l.factorial_pos)
  have up : ∀ (l : ℕ) (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 2 * l →
      (n : ℝ) ^ (2 * l) / (2 * l).factorial * mass p I l ≤ (s / 2) ^ l / l.factorial := by
    intro l I _ _ h
    have h1 := layer_bound (c := fun _ => 1) (b := 0) (B := 1) hp (fun _ => zero_le_one) (fun I _ _ h => (layer_empty I h).le) l I h
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have f0 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
    rw [hs, div_pow, mul_pow, ← pow_mul]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, mul_one, add_zero]
    field_simp
  refine fun I _ _ h => ⟨?_, up l I h⟩
  induction l generalizing I with
  | zero => simp [mass_empty p I h]
  | succ l ih =>
    set w : ℝ := (n : ℝ) ^ (2 * l) / (2 * l).factorial with hw
    have w0 : 0 < w := by positivity
    have key := mass_step (I := I) hp hτ l h (N := ((s / 2) ^ l / l.factorial - 3 * l ^ 2 * (n ^ 2 * τ)) / w) (N' := 1 / w)
      (fun x hx => by
        have hc : Fintype.card (Rest x) = 2 * l := by have := card_rest hx; omega
        constructor
        · rw [div_le_iff₀ w0, mul_comm _ w]; exact ih (Rest x) _ _ hc
        · rw [le_div_iff₀ w0, mul_comm _ w]; exact (up l (Rest x) hc).trans (small l)) t0
    have f1 : ((2 * (l + 1)).factorial : ℝ) = (2 * l + 2) * ((2 * l + 1) * (2 * l).factorial) := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have c0 : 0 ≤ (n : ℝ) ^ (2 * (l + 1)) / (2 * (l + 1)).factorial := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left key c0)
    set P := (s / 2) ^ l / (l.factorial : ℝ) with hP
    set e := (n : ℝ) ^ 2 * τ with he
    have e0 : 0 ≤ e := by positivity
    have g : (n : ℝ) ^ (2 * (l + 1)) / (2 * (l + 1)).factorial * ((2 * l + 1) * ((∑ v, p v ^ 2) * ((P - 3 * l ^ 2 * e) / w) - 6 * l * τ * (1 / w))) =
        1 / (l + 1) * (s / 2 * (P - 3 * l ^ 2 * e) - 3 * l * e) := by
      have q0 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
      have q1 : (n : ℝ) ≠ 0 := n0.ne'
      rw [f1, hw, hs, he, show 2 * (l + 1) = 2 * l + 2 by ring, pow_add]
      field_simp; ring
    have g' : (s / 2) ^ (l + 1) / ((l + 1).factorial : ℝ) = 1 / (l + 1) * (s / 2 * P) := by
      rw [hP, Nat.factorial_succ, pow_succ]; push_cast; field_simp
    rw [g, g']
    have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have u0 : (0 : ℝ) < 1 / (l + 1) := by positivity
    have u1 : 1 / ((l : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have b1 : s / 2 * (3 * l ^ 2 * e) ≤ 1 * (3 * l ^ 2 * e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b2 : 1 / ((l : ℝ) + 1) * (s / 2 * (3 * l ^ 2 * e) + 3 * l * e) ≤ 1 * (3 * l ^ 2 * e + 3 * l * e) :=
      mul_le_mul u1 (by linarith) (by positivity) zero_le_one
    have b3 : 3 * (((l + 1 : ℕ) : ℝ)) ^ 2 * e = 3 * l ^ 2 * e + 6 * l * e + 3 * e := by push_cast; ring
    have b4 : 1 / ((l : ℝ) + 1) * (s / 2 * (P - 3 * l ^ 2 * e) - 3 * l * e) =
        1 / (l + 1) * (s / 2 * P) - 1 / (l + 1) * (s / 2 * (3 * l ^ 2 * e) + 3 * l * e) := by ring
    rw [b3, b4]
    have : 0 ≤ (l : ℝ) * e := by positivity
    linarith

end

end Duplex.Compare
