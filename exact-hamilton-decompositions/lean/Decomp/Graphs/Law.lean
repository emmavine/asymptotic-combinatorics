module

public import Mathlib
public import Decomp.Host
public import Decomp.Graphs.Gap
public import Decomp.Graphs.Copies

@[expose] public section

/-!
# The law of the copies: a uniform permutation of the points

One copy of the commutator is moved by a uniform permutation of `{1, …, v}`. The image of a vertex is uniform, the image of an
arc is uniform on the arcs, and given the image of a vertex the image of another one takes at least `v - k` values, all with the
same probability. This gives `PatternLaw` for `J(v,k,s)` (one part) and for its bipartite double cover (two parts).
-/

namespace Decomp.Graphs

open Finset Realization Commutator

/-! ## Images of the uniform law -/

section Push

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- The law of the image of a uniform element. -/
noncomputable def push (Φ : Ω → Ω') (φ : Ω') : ℝ := ((univ.filter fun σ => Φ σ = φ).card : ℝ) / Fintype.card Ω

lemma push_nonneg (Φ : Ω → Ω') (φ : Ω') : 0 ≤ push Φ φ := by unfold push; positivity

lemma exists_of_push {Φ : Ω → Ω'} {φ : Ω'} (h : push Φ φ ≠ 0) : ∃ σ, Φ σ = φ := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [push, filter_false_of_mem fun σ _ => hc σ]
  simp

open Classical in
lemma prob_push (Φ : Ω → Ω') (E : Ω' → Prop) :
    prob (push Φ) E = (∑ σ, if E (Φ σ) then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob push
  rw [sum_div]
  have h1 : ∀ φ : Ω', (if E φ then ((univ.filter fun σ => Φ σ = φ).card : ℝ) / Fintype.card Ω else 0) =
      ∑ σ, if Φ σ = φ then (if E (Φ σ) then (1 : ℝ) else 0) / Fintype.card Ω else 0 := by
    intro φ
    rw [card_filter]
    push_cast
    split_ifs with h
    · rw [sum_div]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs with h2 h3
      · rfl
      · exact absurd (h2 ▸ h) h3
      · simp
    · refine (sum_eq_zero fun σ _ => ?_).symm
      split_ifs with h2 h3
      · exact absurd (h2 ▸ h3) h
      · simp
      · rfl
  rw [sum_congr rfl fun φ _ => h1 φ, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]

lemma sum_push [Nonempty Ω] (Φ : Ω → Ω') : ∑ φ, push Φ φ = 1 := by
  classical
  have h := prob_push Φ fun _ => True
  simp only [prob, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

end Push

/-! ## The two probabilities -/

variable {v k s : ℕ}

open Classical in
/-- The image of a subset is uniform. -/
lemma prob_one (X x : Subsets v k) :
    (∑ σ : Equiv.Perm (Fin v), if act σ X = x then (1 : ℝ) else 0) / Fintype.card (Equiv.Perm (Fin v)) =
      (v.choose k : ℝ)⁻¹ := by
  have h := sum_act_one (fun y => if y = x then (1 : ℝ) else 0) X
  rw [sum_ite_eq', if_pos (mem_univ _), mul_one] at h
  have hN : (v.choose k : ℝ) ≠ 0 := by
    rw [← card_subsets]
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨X⟩).ne'
  have hF : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast v.factorial_ne_zero
  rw [Fintype.card_perm, Fintype.card_fin, div_eq_iff hF, eq_inv_mul_iff_mul_eq₀ hN, h]

open Classical in
/-- The image of a pair is uniform on the pairs at the same distance. -/
lemma prob_two (X Y x y : Subsets v k) :
    (∑ σ : Equiv.Perm (Fin v), if act σ X = x ∧ act σ Y = y then (1 : ℝ) else 0) / Fintype.card (Equiv.Perm (Fin v)) ≤
      (v.choose k : ℝ)⁻¹ * ((k.choose (dis X Y) * (v - k).choose (dis X Y) : ℕ) : ℝ)⁻¹ := by
  have h := sum_act (fun x' y' => if x' = x ∧ y' = y then (1 : ℝ) else 0) X Y
  have hN : 0 < v.choose k := by
    rw [← card_subsets]
    exact Fintype.card_pos_iff.2 ⟨X⟩
  have hD : 0 < k.choose (dis X Y) * (v - k).choose (dis X Y) := by
    rw [← card_dis X]
    exact card_pos.2 ⟨Y, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hF : (0 : ℝ) < v.factorial := by exact_mod_cast v.factorial_pos
  have h1 : (∑ x' : Subsets v k, ∑ y' : Subsets v k,
      if dis x' y' = dis X Y then (if x' = x ∧ y' = y then (1 : ℝ) else 0) else 0) ≤ 1 := by
    calc _ ≤ ∑ x' : Subsets v k, ∑ y' : Subsets v k, if x' = x ∧ y' = y then (1 : ℝ) else 0 :=
          sum_le_sum fun x' _ => sum_le_sum fun y' _ => by split_ifs <;> norm_num
      _ = 1 := by simp [ite_and]
  have h2 := h.le.trans (mul_le_mul_of_nonneg_left h1 hF.le)
  rw [mul_one, Nat.cast_mul] at h2
  have hN' : (0 : ℝ) < v.choose k := by exact_mod_cast hN
  have hD' : (0 : ℝ) < ((k.choose (dis X Y) * (v - k).choose (dis X Y) : ℕ) : ℝ) := by exact_mod_cast hD
  rw [Fintype.card_perm, Fintype.card_fin, div_le_iff₀ hF, ← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

lemma le_choose {m i : ℕ} (h1 : 1 ≤ i) (h2 : i < m) : m ≤ m.choose i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.choose_succ_succ]
    change m + 1 ≤ m.choose i + m.choose (i + 1)
    have h3 : 0 < m.choose i := Nat.choose_pos (by omega)
    rcases (show i + 1 ≤ m by omega).eq_or_lt with h | h
    · rw [← h, Nat.choose_self]
      have : (i + 1).choose i = i + 1 := by simp
      omega
    · have := ih (by omega) h
      omega

/-- Number of values of the image of the second vertex. -/
lemma le_values {X Y : Subsets v k} (hXY : X ≠ Y) (h : dis X Y < v - k) :
    v - k ≤ k.choose (dis X Y) * (v - k).choose (dis X Y) := by
  have h0 : dis X Y ≠ 0 := fun h => hXY (dis_eq_zero.1 h)
  exact (le_choose (by omega) h).trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos (dis_le X Y)))

/-! ## One part -/

/-- **The law of the copies in `J(v,k,s)`.** -/
theorem johnson_law {φ : Vertex → Subsets v k} (hφ : Function.Injective φ) (hs : 1 ≤ s)
    (harc : ∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s) (hdis : ∀ p q, dis (φ p) (φ q) < v - k)
    {a A ρ : ℝ} {w : ℕ} (hA : 1 ≤ A) (hw : ((v - k : ℕ) : ℝ)⁻¹ ≤ (w : ℝ) ^ (-a)) :
    PatternLaw a A ρ w (johnson v k s) (johnsonDegree v k s) univ univ
      (push fun (σ : Equiv.Perm (Fin v)) p => act σ (φ p)) := by
  classical
  have hcard : ((univ : Finset (Subsets v k)).card : ℝ) = v.choose k := by rw [card_univ, card_subsets]
  have hone : ∀ p x, prob (push fun (σ : Equiv.Perm (Fin v)) p => act σ (φ p)) (fun ψ => ψ p = x) =
      (v.choose k : ℝ)⁻¹ := fun p x => by rw [prob_push]; convert prob_one (φ p) x
  have htwo : ∀ p q x y, prob (push fun (σ : Equiv.Perm (Fin v)) p => act σ (φ p)) (fun ψ => ψ p = x ∧ ψ q = y) ≤
      (v.choose k : ℝ)⁻¹ * ((k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) : ℕ) : ℝ)⁻¹ :=
    fun p q x y => by rw [prob_push]; convert prob_two (φ p) (φ q) x y
  have hvk : ∀ p : Vertex, 0 < v - k := fun p => (Nat.zero_le _).trans_lt (hdis p p)
  refine ⟨push_nonneg _, sum_push _, fun ψ h => ?_, fun ψ h p q hpq => ?_, fun _ _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun p q hpq x y => ?_, fun p q hpq x y => ?_, fun p _ => ?_, fun p _ => ?_⟩
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    exact fun p q h => hφ (act_injective σ h)
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    rw [johnson_adj hs, dis_act, harc p q hpq]
  · refine (htwo p q x y).trans ?_
    rw [harc p q hpq, hcard, ← mul_inv, ← one_div]
    exact div_le_div_of_nonneg_right hA (by positivity)
  · rw [hone]
    refine (htwo p q x y).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hw) (by positivity)
    refine inv_anti₀ (by exact_mod_cast hvk p) ?_
    exact_mod_cast le_values (fun h => hpq (hφ h)) (hdis p q)
  · refine transportRows_of_uniform (by positivity) (walk_nonneg _ _) fun x _ => ?_
    rw [hone, hcard, mul_inv_cancel₀, sub_self]
    rw [← hcard, card_univ]
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨x⟩).ne'
  · refine transportRows_of_uniform (by positivity) (fun x y => walk_nonneg _ _ y x) fun x _ => ?_
    rw [hone, hcard, mul_inv_cancel₀, sub_self]
    rw [← hcard, card_univ]
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨x⟩).ne'

/-! ## Two parts -/

/-- The copy `b` of the vertices of the double cover. -/
def side (v k : ℕ) (b : Bool) : Finset (Subsets v k × Bool) := univ.filter fun p => p.2 = b

lemma mem_side {b : Bool} {p : Subsets v k × Bool} : p ∈ side v k b ↔ p.2 = b := by simp [side]

/-- Sums on one side. -/
lemma sum_side (b : Bool) (f : Subsets v k × Bool → ℝ) : ∑ p ∈ side v k b, f p = ∑ x, f (x, b) := by
  rw [side, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq', if_pos (mem_univ _)]

lemma card_side (b : Bool) : ((side v k b).card : ℝ) = v.choose k := by
  have h := sum_side (v := v) (k := k) b fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, card_subsets] at h
  exact h

lemma walk_cover (G : SimpleGraph (Subsets v k)) (d : ℕ) (x y : Subsets v k) {a b : Bool} (h : a ≠ b) :
    walkMatrix (doubleCover G) d (x, a) (y, b) = walkMatrix G d x y := by
  classical
  simp [walkMatrix, doubleCover, h]

lemma walk_cover_nonneg (G : SimpleGraph (Subsets v k)) (d : ℕ) (p q : Subsets v k × Bool) :
    0 ≤ walkMatrix (doubleCover G) d p q := by
  classical
  rw [walkMatrix]
  split_ifs <;> positivity

/-- The part of a vertex of the pattern. -/
def par (p : Vertex) : Bool := decide (Odd (commutator.stage p))

/-- **The law of the copies in the double cover of `J(v,k,s)`.** -/
theorem cover_law {φ : Vertex → Subsets v k} (hφ : Function.Injective φ) (hs : 1 ≤ s)
    (harc : ∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s) (hdis : ∀ p q, dis (φ p) (φ q) < v - k)
    {a A ρ : ℝ} {w : ℕ} (hA : 1 ≤ A) (hw : ((v - k : ℕ) : ℝ)⁻¹ ≤ (w : ℝ) ^ (-a)) :
    PatternLaw a A ρ w (doubleCover (johnson v k s)) (johnsonDegree v k s) (side v k false) (side v k true)
      (push fun (σ : Equiv.Perm (Fin v)) p => (act σ (φ p), par p)) := by
  classical
  have hone : ∀ p x b, prob (push fun (σ : Equiv.Perm (Fin v)) p => (act σ (φ p), par p)) (fun ψ => ψ p = (x, b)) =
      if par p = b then (v.choose k : ℝ)⁻¹ else 0 := fun p x b => by
    rw [prob_push]
    split_ifs with h
    · simp only [Prod.mk.injEq, h, and_true]
      exact prob_one (φ p) x
    · simp [h]
  have htwo : ∀ p q x y, prob (push fun (σ : Equiv.Perm (Fin v)) p => (act σ (φ p), par p))
      (fun ψ => ψ p = x ∧ ψ q = y) ≤ if par p = x.2 then
        (v.choose k : ℝ)⁻¹ * ((k.choose (dis (φ p) (φ q)) * (v - k).choose (dis (φ p) (φ q)) : ℕ) : ℝ)⁻¹ else 0 := by
    rintro p q ⟨x, b⟩ ⟨y, b'⟩
    rw [prob_push]
    split_ifs with h
    · refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)) (prob_two (φ p) (φ q) x y)
      simp only [Prod.mk.injEq]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨h1.1.1, h1.2.1⟩ h2
      · exact zero_le_one
      · exact le_rfl
    · refine le_of_eq ?_
      simp only at h
      simp [h]
  have hvk : ∀ p : Vertex, 0 < v - k := fun p => (Nat.zero_le _).trans_lt (hdis p p)
  have hNx : ∀ _x : Subsets v k, (v.choose k : ℝ) ≠ 0 := fun x => by
    rw [← card_subsets]
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨x⟩).ne'
  refine ⟨push_nonneg _, sum_push _, fun ψ h => ?_, fun ψ h p q hpq => ?_, fun ψ h p hp => ?_,
    fun ψ h p hp => ?_, fun p q hpq x y => ?_, fun p q hpq x y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    exact fun p q h => hφ (act_injective σ (congrArg Prod.fst h))
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    refine ⟨?_, ?_⟩
    · rw [johnson_adj hs, dis_act, harc p q hpq]
    · change par p ≠ par q
      have := hpq.stage_succ
      rw [par, par, this, ne_eq, decide_eq_decide, Nat.odd_add_one]
      tauto
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    exact mem_side.2 (decide_eq_false (Nat.not_odd_iff_even.2 hp))
  · obtain ⟨σ, rfl⟩ := exists_of_push h
    exact mem_side.2 (decide_eq_true hp)
  · refine (htwo p q x y).trans ?_
    rw [harc p q hpq, card_side, ← mul_inv, ← one_div]
    split_ifs
    · exact div_le_div_of_nonneg_right hA (by positivity)
    · positivity
  · refine (htwo p q x y).trans ?_
    rw [show x = (x.1, x.2) from rfl, hone]
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hw) (by positivity)
      refine inv_anti₀ (by exact_mod_cast hvk p) ?_
      exact_mod_cast le_values (fun h => hpq (hφ h)) (hdis p q)
    · simp
  · refine transportRows_of_uniform (by positivity) (walk_cover_nonneg _ _) ?_
    rintro ⟨x, b⟩ hx
    have hb : b = false := mem_side.1 hx
    subst hb
    have hpar : par p = false := decide_eq_false (Nat.not_odd_iff_even.2 hp)
    rw [hone, card_side, if_pos hpar, mul_inv_cancel₀ (hNx x), sub_self]
  · refine transportRows_of_uniform (by positivity) (fun x y => walk_cover_nonneg _ _ y x) ?_
    rintro ⟨x, b⟩ hx
    have hb : b = true := mem_side.1 hx
    subst hb
    have hpar : par p = true := decide_eq_true hp
    rw [hone, card_side, if_pos hpar, mul_inv_cancel₀ (hNx x), sub_self]

end Decomp.Graphs
