module

public import CircularSchedules.Spec.Trace

/-! # A uniform random subset of given size -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {l : ℕ}

/-- Average over the subsets of size `l`. -/
noncomputable def Ex (V : Type*) [Fintype V] [DecidableEq V] (l : ℕ) (f : Finset V → ℝ) : ℝ :=
  (∑ S ∈ powersetCard l (univ : Finset V), f S) / (Fintype.card V).choose l

/-- Probability that `k` given points are chosen. -/
noncomputable def Pk (D l k : ℕ) : ℝ := ((D - k).choose (l - k) : ℝ) / D.choose l

lemma card_supersets (K : Finset V) (hK : K.card ≤ l) :
    ((powersetCard l (univ : Finset V)).filter fun S => K ⊆ S).card = (Fintype.card V - K.card).choose (l - K.card) := by
  have : (univ \ K).card = Fintype.card V - K.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [← this, ← card_powersetCard]
  refine card_nbij' (fun S => S \ K) (fun S => S ∪ K) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
    rw [card_sdiff_of_subset h2, (mem_powersetCard.1 h1).2]
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have d : Disjoint S K := disjoint_of_subset_left h1 sdiff_disjoint
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint d, h2]; omega
  · exact sdiff_union_of_subset (mem_filter.1 hS).2
  · have d : Disjoint S K := disjoint_of_subset_left (mem_powersetCard.1 hS).1 sdiff_disjoint
    exact union_sdiff_cancel_right d

lemma Ex_subset (K : Finset V) (hK : K.card ≤ l) : Ex V l (fun S => if K ⊆ S then 1 else 0) = Pk (Fintype.card V) l K.card := by
  unfold Ex Pk; rw [sum_boole, card_supersets K hK]

lemma Ex_sum {ι : Type*} (s : Finset ι) (f : ι → Finset V → ℝ) : Ex V l (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, Ex V l (f i) := by
  unfold Ex; rw [sum_comm, sum_div]

lemma Ex_mul (r : ℝ) (f : Finset V → ℝ) : Ex V l (fun S => r * f S) = r * Ex V l f := by
  unfold Ex; rw [← mul_sum, mul_div_assoc]

lemma Ex_add (f g : Finset V → ℝ) : Ex V l (fun S => f S + g S) = Ex V l f + Ex V l g := by
  unfold Ex; rw [sum_add_distrib, add_div]

lemma Ex_const (hl : l ≤ Fintype.card V) (r : ℝ) : Ex V l (fun _ => r) = r := by
  unfold Ex
  have : ((Fintype.card V).choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]; field_simp

lemma Ex_mono {f g : Finset V → ℝ} (h : ∀ S, S.card = l → f S ≤ g S) : Ex V l f ≤ Ex V l g :=
  div_le_div_of_nonneg_right (sum_le_sum fun S hS => h S (mem_powersetCard.1 hS).2) (Nat.cast_nonneg _)

variable {D : ℕ}

lemma Pk_nonneg (k : ℕ) : 0 ≤ Pk D l k := by unfold Pk; positivity

lemma Pk_zero (h : l ≤ D) : Pk D l 0 = 1 := by
  unfold Pk; simp only [Nat.sub_zero]; exact div_self (by exact_mod_cast (Nat.choose_pos h).ne')

lemma Pk_succ {k : ℕ} (h : l ≤ D) (hk : k < l) : Pk D l (k + 1) = Pk D l k * (((l - k : ℕ) : ℝ) / ((D - k : ℕ) : ℝ)) := by
  unfold Pk
  obtain ⟨a, ha⟩ : ∃ a, D - k = a + 1 := ⟨D - k - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, l - k = b + 1 := ⟨l - k - 1, by omega⟩
  rw [show D - (k + 1) = a by omega, show l - (k + 1) = b by omega, ha, hb]
  have := Nat.add_one_mul_choose_eq a b
  have h1 : ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) = ((a + 1).choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) := by exact_mod_cast this
  have h2 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, ← h1]; field_simp

lemma ratio_le {k : ℕ} (h : l ≤ D) (hk : k < l) : ((l - k : ℕ) : ℝ) / ((D - k : ℕ) : ℝ) ≤ (l : ℝ) / D := by
  have h1 : (0 : ℝ) < ((D - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - k)
  have h2 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rw [div_le_div_iff₀ h1 h2, Nat.cast_sub hk.le, Nat.cast_sub (hk.le.trans h)]
  have : (l : ℝ) ≤ D := by exact_mod_cast h
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `P₁ = q`, `P₂ ≤ q²`, `P₃ ≤ q³`, `P₄ ≤ P₂²`, and the value of `P₂`. -/
lemma Pk_vals (h : l ≤ D) (hl : 4 ≤ l) : Pk D l 1 = l / D ∧ Pk D l 2 ≤ (l / D : ℝ) ^ 2 ∧ Pk D l 3 ≤ (l / D : ℝ) ^ 3 ∧
    Pk D l 4 ≤ Pk D l 2 ^ 2 ∧ Pk D l 2 = (l / D : ℝ) * (((l - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ)) := by
  have p1 : Pk D l 1 = l / D := by rw [Pk_succ h (by omega : 0 < l), Pk_zero h, one_mul]; simp
  have p2 := Pk_succ h (by omega : 1 < l)
  have p3 := Pk_succ h (by omega : 2 < l)
  have p4 := Pk_succ h (by omega : 3 < l)
  have r1 := ratio_le h (by omega : 1 < l)
  have r2 := ratio_le h (by omega : 2 < l)
  have q0 : (0 : ℝ) ≤ l / D := by positivity
  have a2 : Pk D l 2 ≤ (l / D : ℝ) ^ 2 := by rw [p2, p1, sq]; exact mul_le_mul_of_nonneg_left r1 q0
  refine ⟨p1, a2, ?_, ?_, by rw [p2, p1]⟩
  · rw [p3, pow_succ]; exact mul_le_mul a2 r2 (by positivity) (by positivity)
  · have s3 : ((l - 3 : ℕ) : ℝ) / ((D - 3 : ℕ) : ℝ) ≤ ((l - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((D - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 3)
      have h2 : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 1)
      rw [div_le_div_iff₀ h1 h2, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (l : ℝ) ≤ D := by exact_mod_cast h
      push_cast; nlinarith
    rw [p4, p3, mul_assoc, sq]
    refine mul_le_mul_of_nonneg_left ?_ (Pk_nonneg 2)
    rw [p2, p1]
    exact mul_le_mul r2 s3 (by positivity) q0

/-- Sum over the chosen points. -/
lemma Ex_lin (hl : 1 ≤ l) (g : V → ℝ) : Ex V l (fun S => ∑ a ∈ S, g a) = Pk (Fintype.card V) l 1 * ∑ a, g a := by
  have : (fun S : Finset V => ∑ a ∈ S, g a) = fun S => ∑ a, g a * (if ({a} : Finset V) ⊆ S then 1 else 0) := by
    funext S
    simp only [singleton_subset_iff, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  rw [this, Ex_sum, mul_sum]
  exact sum_congr rfl fun a _ => by rw [Ex_mul, Ex_subset _ (by simpa using hl), card_singleton]; ring

/-- Quadratic form over the chosen points. -/
def qS (w : V → V → ℝ) (S : Finset V) : ℝ := ∑ a ∈ S, ∑ b ∈ S, w a b

lemma qS_eq (w : V → V → ℝ) (S : Finset V) : qS w S = ∑ x : V × V, w x.1 x.2 * (if ({x.1, x.2} : Finset V) ⊆ S then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  have : ∀ a b, w a b * (if ({a, b} : Finset V) ⊆ S then (1 : ℝ) else 0) = if a ∈ S then (if b ∈ S then w a b else 0) else 0 := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [insert_subset_iff, ha, hb]
  simp only [this]
  unfold qS
  have inner : ∀ a, ∑ b, (if a ∈ S then (if b ∈ S then w a b else 0) else 0) = if a ∈ S then ∑ b ∈ S, w a b else 0 := by
    intro a
    split_ifs
    · rw [sum_ite_mem, univ_inter]
    · simp
  simp only [inner]
  rw [sum_ite_mem, univ_inter]

/-- Total weight. -/
def tot (w : V → V → ℝ) : ℝ := ∑ x : V × V, w x.1 x.2

/-- The square of a sum of total zero over the chosen points. -/
lemma Ex_lin_sq (hl : 2 ≤ l) {g : V → ℝ} (hg : ∑ a, g a = 0) :
    Ex V l (fun S => (∑ a ∈ S, g a) ^ 2) ≤ Pk (Fintype.card V) l 1 * ∑ a, g a ^ 2 := by
  set p := Pk (Fintype.card V) l with hp
  have e : (fun S : Finset V => (∑ a ∈ S, g a) ^ 2) = fun S => ∑ x : V × V, g x.1 * g x.2 * (if ({x.1, x.2} : Finset V) ⊆ S then 1 else 0) := by
    funext S
    rw [← qS_eq (fun a b => g a * g b), sq, sum_mul_sum]; rfl
  rw [e, Ex_sum]
  have val : ∀ x : V × V, Ex V l (fun S => g x.1 * g x.2 * (if ({x.1, x.2} : Finset V) ⊆ S then 1 else 0)) =
      g x.1 * g x.2 * p 2 + if x.1 = x.2 then (p 1 - p 2) * g x.1 ^ 2 else 0 := by
    intro x
    rw [Ex_mul, Ex_subset _ (card_le_two.trans hl)]
    split_ifs with q
    · rw [q, pair_eq_singleton, card_singleton]; ring
    · rw [card_pair q, add_zero]
  rw [sum_congr rfl fun x _ => val x, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have z : ∑ a, ∑ b, g a * g b * p 2 = 0 := by
    have : ∀ a, ∑ b, g a * g b * p 2 = g a * p 2 * ∑ b, g b := fun a => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    simp only [this, hg, mul_zero, sum_const_zero]
  rw [z, zero_add]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have : 0 ≤ p 2 := Pk_nonneg 2
  linarith

lemma Ex_qS (hl : 2 ≤ l) {w : V → V → ℝ} (w0 : ∀ a, w a a = 0) : Ex V l (qS w) = Pk (Fintype.card V) l 2 * tot w := by
  have : qS w = fun S => ∑ x : V × V, w x.1 x.2 * (if ({x.1, x.2} : Finset V) ⊆ S then 1 else 0) := funext fun S => qS_eq w S
  rw [this, Ex_sum, tot, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Ex_mul, Ex_subset _ (card_le_two.trans hl)]
  by_cases q : x.1 = x.2
  · rw [q, w0]; ring
  · rw [card_pair q]; ring

/-- The number of points of two pairs. -/
lemma card_two_pairs {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    ({a, b} ∪ {c, d} : Finset V).card = 4 - ((if a = c then 1 else 0) + (if a = d then 1 else 0) + (if b = c then 1 else 0) +
      if b = d then 1 else 0) := by
  have h := card_union_add_card_inter ({a, b} : Finset V) {c, d}
  rw [card_pair hab, card_pair hcd] at h
  have i : ({a, b} ∩ {c, d} : Finset V).card = (if a = c then 1 else 0) + (if a = d then 1 else 0) + (if b = c then 1 else 0) +
      if b = d then 1 else 0 := by
    rw [← filter_mem_eq_inter, card_filter, sum_pair hab]
    simp only [mem_insert, mem_singleton]
    by_cases h1 : a = c <;> by_cases h2 : a = d <;> by_cases h3 : b = c <;> by_cases h4 : b = d <;> simp_all
  omega

/-- **Variance of a quadratic form.** -/
theorem Ex_qS_var (hl : 4 ≤ l) (h : l ≤ Fintype.card V) {w : V → V → ℝ} (w0 : ∀ a, w a a = 0) (ws : ∀ a b, w a b = w b a)
    {R W : ℝ} (hR : ∑ a, (∑ b, |w a b|) ^ 2 ≤ R) (hW : ∑ a, ∑ b, w a b ^ 2 ≤ W) :
    Ex V l (fun S => (qS w S - Pk (Fintype.card V) l 2 * tot w) ^ 2) ≤
      4 * Pk (Fintype.card V) l 3 * R + 2 * Pk (Fintype.card V) l 2 * W := by
  set p := Pk (Fintype.card V) l with hp
  have pn : ∀ k, 0 ≤ p k := fun k => Pk_nonneg k
  obtain ⟨-, -, -, p42, -⟩ := Pk_vals h hl
  have mono : p 4 ≤ p 3 ∧ p 3 ≤ p 2 := by
    have st : ∀ k, k < l → p (k + 1) ≤ p k := fun k hk => by
      rw [hp, Pk_succ h hk]
      refine mul_le_of_le_one_right (Pk_nonneg k) (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
      exact_mod_cast Nat.sub_le_sub_right h k
    exact ⟨st 3 (by omega), st 2 (by omega)⟩
  have sm : Ex V l (fun S => qS w S ^ 2) ≤ p 4 * tot w ^ 2 + (4 * p 3 * R + 2 * p 2 * W) := by
    have e : (fun S => qS w S ^ 2) = fun S => ∑ x : V × V, ∑ y : V × V, w x.1 x.2 * w y.1 y.2 *
        (if ({x.1, x.2} ∪ {y.1, y.2} : Finset V) ⊆ S then 1 else 0) := by
      funext S
      rw [qS_eq, sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have key : ∀ (K K' : Finset V) (r s : ℝ), r * (if K ⊆ S then (1 : ℝ) else 0) * (s * (if K' ⊆ S then (1 : ℝ) else 0)) =
          r * s * (if K ∪ K' ⊆ S then (1 : ℝ) else 0) := by
        intro K K' r s
        by_cases h1 : K ⊆ S <;> by_cases h2 : K' ⊆ S <;> simp [union_subset_iff, h1, h2]
      exact key _ _ _ _
    rw [e, Ex_sum]
    have pt : ∀ x y : V × V, Ex V l (fun S => w x.1 x.2 * w y.1 y.2 * (if ({x.1, x.2} ∪ {y.1, y.2} : Finset V) ⊆ S then 1 else 0)) ≤
        p 4 * (w x.1 x.2 * w y.1 y.2) + |w x.1 x.2| * |w y.1 y.2| *
          (p 3 * ((if x.1 = y.1 then 1 else 0) + (if x.1 = y.2 then 1 else 0) + (if x.2 = y.1 then 1 else 0) + if x.2 = y.2 then 1 else 0) +
            p 2 * ((if x.1 = y.1 ∧ x.2 = y.2 then 1 else 0) + if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0)) := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      dsimp only
      rw [Ex_mul, Ex_subset _ ((card_union_le _ _).trans ((add_le_add card_le_two card_le_two).trans hl)), ← hp]
      by_cases hab : a = b
      · subst hab; rw [w0]; simp
      by_cases hcd : c = d
      · subst hcd; rw [w0]; simp
      rw [card_two_pairs hab hcd]
      have ab : w a b * w c d ≤ |w a b| * |w c d| := by rw [← abs_mul]; exact le_abs_self _
      have ab0 : 0 ≤ |w a b| * |w c d| := by positivity
      have gen : ∀ P B : ℝ, p 4 ≤ P → P ≤ B → w a b * w c d * P ≤ p 4 * (w a b * w c d) + |w a b| * |w c d| * B := by
        intro P B h1 h2
        have h3 : w a b * w c d * (P - p 4) ≤ |w a b| * |w c d| * (P - p 4) := mul_le_mul_of_nonneg_right ab (by linarith)
        have h4 : |w a b| * |w c d| * (P - p 4) ≤ |w a b| * |w c d| * B := mul_le_mul_of_nonneg_left (by linarith [pn 4]) ab0
        linarith
      have g3 := pn 3
      have g2 := pn 2
      have big : p 2 ≤ p 3 * 2 + p 2 := by linarith
      have go : ∀ (α β γ δ : Prop) [Decidable α] [Decidable β] [Decidable γ] [Decidable δ], ¬ (α ∧ β) → ¬ (γ ∧ δ) → ¬ (α ∧ γ) →
          ¬ (β ∧ δ) → w a b * w c d * p (4 - ((if α then 1 else 0) + (if β then 1 else 0) + (if γ then 1 else 0) + if δ then 1 else 0)) ≤
            p 4 * (w a b * w c d) + |w a b| * |w c d| *
              (p 3 * ((if α then 1 else 0) + (if β then 1 else 0) + (if γ then 1 else 0) + if δ then 1 else 0) +
                p 2 * ((if α ∧ δ then 1 else 0) + if β ∧ γ then 1 else 0)) := by
        intro α β γ δ _ _ _ _ n1 n2 n3 n4
        by_cases h1 : α <;> by_cases h2 : β <;> by_cases h3 : γ <;> by_cases h4 : δ
        all_goals simp only [h1, h2, h3, h4, if_true, if_false, and_true, and_false, true_and, false_and, and_self, Nat.reduceAdd, Nat.reduceSub,
              Nat.add_zero, Nat.zero_add, Nat.sub_zero, not_true_eq_false, not_false_eq_true] at n1 n2 n3 n4 ⊢
        · exact gen _ _ (mono.1.trans mono.2) (by linarith)
        · exact gen _ _ mono.1 (by linarith)
        · exact gen _ _ (mono.1.trans mono.2) (by linarith)
        · exact gen _ _ mono.1 (by linarith)
        · exact gen _ _ mono.1 (by linarith)
        · exact gen _ _ mono.1 (by linarith)
        · exact le_of_eq (by ring)
      exact go _ _ _ _ (fun q => hcd (q.1.symm.trans q.2)) (fun q => hcd (q.1.symm.trans q.2)) (fun q => hab (q.1.trans q.2.symm))
        fun q => hab (q.1.trans q.2.symm)
    refine (sum_le_sum fun x _ => (le_of_eq (Ex_sum _ _)).trans (sum_le_sum fun y _ => pt x y)).trans ?_
    have t1 : ∑ x : V × V, ∑ y : V × V, p 4 * (w x.1 x.2 * w y.1 y.2) = p 4 * tot w ^ 2 := by
      unfold tot; rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]
    have as : ∀ a b, |w a b| = |w b a| := fun a b => by rw [ws]
    have r1 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.1 then (1 : ℝ) else 0) ≤ R := by
      refine le_trans (le_of_eq ?_) hR
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
      refine sum_congr rfl fun a _ => ?_
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun d _ => by simp
    have sw : ∀ g : V × V → ℝ, ∑ x : V × V, g x.swap = ∑ x, g x := fun g => (Equiv.prodComm V V).sum_comp g
    have r2 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.2 then (1 : ℝ) else 0) ≤ R := by
      refine le_trans (le_of_eq ?_) r1
      refine sum_congr rfl fun x _ => ?_
      rw [← sw]
      exact sum_congr rfl fun y _ => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [as y.2 y.1]
    have r3 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.2 = y.1 then (1 : ℝ) else 0) ≤ R := by
      refine le_trans (le_of_eq ?_) r1
      rw [← sw]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [as x.2 x.1]
    have r4 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.2 = y.2 then (1 : ℝ) else 0) ≤ R := by
      refine le_trans (le_of_eq ?_) r2
      rw [← sw]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [as x.2 x.1]
    have s1 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.1 ∧ x.2 = y.2 then (1 : ℝ) else 0) ≤ W := by
      refine le_trans (le_of_eq ?_) hW
      rw [← Fintype.sum_prod_type' (fun a b => w a b ^ 2)]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single x]
      · simp only [and_self, if_true, mul_one]; rw [← sq, sq_abs]
      · intro y _ hy
        rw [if_neg fun q => hy (Prod.ext q.1.symm q.2.symm), mul_zero]
      · intro h; exact absurd (mem_univ x) h
    have s2 : ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.2 ∧ x.2 = y.1 then (1 : ℝ) else 0) ≤ W := by
      refine le_trans (le_of_eq ?_) s1
      refine sum_congr rfl fun x _ => ?_
      rw [← sw]
      exact sum_congr rfl fun y _ => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [as y.2 y.1]
    have split : ∑ x : V × V, ∑ y : V × V, (p 4 * (w x.1 x.2 * w y.1 y.2) + |w x.1 x.2| * |w y.1 y.2| *
          (p 3 * ((if x.1 = y.1 then 1 else 0) + (if x.1 = y.2 then 1 else 0) + (if x.2 = y.1 then 1 else 0) + if x.2 = y.2 then 1 else 0) +
            p 2 * ((if x.1 = y.1 ∧ x.2 = y.2 then 1 else 0) + if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0))) =
        (∑ x : V × V, ∑ y : V × V, p 4 * (w x.1 x.2 * w y.1 y.2)) +
        p 3 * ((∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.1 then (1 : ℝ) else 0)) +
          (∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.2 then (1 : ℝ) else 0)) +
          (∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.2 = y.1 then (1 : ℝ) else 0)) +
          ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.2 = y.2 then (1 : ℝ) else 0)) +
        p 2 * ((∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.1 ∧ x.2 = y.2 then (1 : ℝ) else 0)) +
          ∑ x : V × V, ∑ y : V × V, |w x.1 x.2| * |w y.1 y.2| * (if x.1 = y.2 ∧ x.2 = y.1 then (1 : ℝ) else 0)) := by
      simp only [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [split, t1]
    have q3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add r1 r2) r3) r4) (pn 3)
    have q2 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) (pn 2)
    linarith
  have m1 := Ex_qS (l := l) (by omega) w0
  rw [← hp] at m1
  have e : Ex V l (fun S => (qS w S - p 2 * tot w) ^ 2) = Ex V l (fun S => qS w S ^ 2) - (p 2 * tot w) ^ 2 := by
    have : (fun S => (qS w S - p 2 * tot w) ^ 2) = fun S => qS w S ^ 2 + ((-2 * (p 2 * tot w)) * qS w S + (p 2 * tot w) ^ 2) := by
      funext S; ring
    rw [this, Ex_add, Ex_add, Ex_mul, Ex_const h]
    change _ + (_ * Ex V l (qS w) + _) = _
    rw [m1]; ring
  rw [e]
  have : p 4 * tot w ^ 2 ≤ (p 2 * tot w) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right p42 (sq_nonneg _)
  linarith

/-- Markov's inequality for the average over subsets. -/
lemma markov {f : Finset V → ℝ} (f0 : ∀ S, 0 ≤ f S) {t : ℝ} (ht : 0 < t) :
    Ex V l (fun S => if t ≤ f S then 1 else 0) ≤ Ex V l f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← Ex_mul]
  refine Ex_mono fun S _ => ?_
  split_ifs with q
  · linarith
  · rw [mul_zero]; exact f0 S

end CircularSchedules.Spec
