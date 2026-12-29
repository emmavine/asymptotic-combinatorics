module

public import Decomp.Large.Online
public import Decomp.Host

@[expose] public section

/-!
# A family of edge-disjoint copies of a pattern

`copies`: from a law of embeddings with exactly uniform images, whose arcs are spread over all arcs of the host and whose pairs are spread, we select
`M c` embeddings without common edge, such that every vertex is the image of every place about `c` times, no pair of vertices is used too often, and
the number of arcs between two sets is controlled by the host.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- Hypotheses on the law `ν` of the embeddings; `Arr` is a set of oriented arcs of the pattern, `side p` the set of the images of `p`. -/
structure ArrLaw (M d : ℕ) (τ : ℝ) (Arr : Finset (P × P)) (side : P → Finset V) (ν : (P → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  one : ∀ p x, prob ν (fun φ => φ p = x) = if x ∈ side p then (M : ℝ)⁻¹ else 0
  arc : ∀ a ∈ Arr, ∀ x y, prob ν (fun φ => φ a.1 = x ∧ φ a.2 = y) ≤ ((M : ℝ) * d)⁻¹
  pair : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ τ * (M : ℝ)⁻¹
  ne : ∀ a ∈ Arr, a.1 ≠ a.2

section Prob

variable {Ω : Type} [Fintype Ω] {ν : Ω → ℝ}

lemma prob_as (E : Ω → Prop) [DecidablePred E] : prob ν E = ∑ φ, if E φ then ν φ else 0 := by unfold prob; exact sum_congr rfl fun φ _ => by congr

lemma prob_mono' (h0 : ∀ φ, 0 ≤ ν φ) {E F : Ω → Prop} (h : ∀ φ, E φ → F φ) : prob ν E ≤ prob ν F := by
  classical
  rw [prob_as, prob_as]
  refine sum_le_sum fun φ _ => ?_
  by_cases c : E φ
  · rw [if_pos c, if_pos (h φ c)]
  · rw [if_neg c]; split_ifs; exacts [h0 φ, le_rfl]

lemma prob_or' (h0 : ∀ φ, 0 ≤ ν φ) (E F : Ω → Prop) : prob ν (fun φ => E φ ∨ F φ) ≤ prob ν E + prob ν F := by
  classical
  rw [prob_as, prob_as, prob_as, ← sum_add_distrib]
  refine sum_le_sum fun φ _ => ?_
  have := h0 φ
  by_cases c : E φ <;> by_cases c' : F φ <;> simp [c, c', this]

lemma prob_nonneg' (h0 : ∀ φ, 0 ≤ ν φ) (E : Ω → Prop) : 0 ≤ prob ν E := by
  classical
  rw [prob_as]; exact sum_nonneg fun φ _ => by split_ifs; exacts [h0 φ, le_rfl]

end Prob

/-- Two embeddings have a common edge. -/
def Meet (Arr : Finset (P × P)) (φ ψ : P → V) : Prop := ∃ a ∈ Arr, ∃ a' ∈ Arr, s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2)

/-- The part of the law of `φ` with `φ p = x` which is forbidden by `ψ`, at most. -/
noncomputable def hit (Arr : Finset (P × P)) (ν : (P → V) → ℝ) (p : P) (x : V) (ψ : P → V) : ℝ :=
  ∑ a ∈ Arr, ∑ a' ∈ Arr, prob ν fun φ => φ p = x ∧ s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2)

section Hit

variable {M d : ℕ} {τ : ℝ} {Arr : Finset (P × P)} {side : P → Finset V} {ν : (P → V) → ℝ}

lemma hit_nonneg (H : ArrLaw M d τ Arr side ν) (p : P) (x : V) (ψ : P → V) : 0 ≤ hit Arr ν p x ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prob_nonneg' H.nonneg _

lemma sum_const2 (Arr : Finset (P × P)) (c : ℝ) : ∑ _a ∈ Arr, ∑ _a' ∈ Arr, c = (#Arr : ℝ) ^ 2 * c := by
  simp only [sum_const, nsmul_eq_mul]; ring

lemma hit_le (H : ArrLaw M d τ Arr side ν) (p : P) (x : V) (ψ : P → V) : hit Arr ν p x ψ ≤ (#Arr : ℝ) ^ 2 * (2 * (τ * (M : ℝ)⁻¹)) := by
  rw [← sum_const2]
  refine sum_le_sum fun a ha => sum_le_sum fun a' _ => ?_
  have key : ∀ q, q ≠ p → ∀ y z, prob ν (fun φ => φ p = x ∧ (φ q = y ∨ φ q = z)) ≤ 2 * (τ * (M : ℝ)⁻¹) := by
    intro q hq y z
    refine (prob_mono' H.nonneg (F := fun φ => (φ p = x ∧ φ q = y) ∨ (φ p = x ∧ φ q = z)) fun φ h => ?_).trans ((prob_or' H.nonneg _ _).trans ?_)
    · exact h.2.imp (fun h2 => ⟨h.1, h2⟩) fun h2 => ⟨h.1, h2⟩
    · linarith [H.pair p q (Ne.symm hq) x y, H.pair p q (Ne.symm hq) x z]
  by_cases c : a.1 = p
  · have c2 : a.2 ≠ p := fun h => H.ne a ha (c.trans h.symm)
    refine (prob_mono' H.nonneg fun φ h => ⟨h.1, ?_⟩).trans (key a.2 c2 (ψ a'.1) (ψ a'.2))
    rcases Sym2.eq_iff.1 h.2 with h2 | h2
    exacts [.inr h2.2, .inl h2.2]
  · refine (prob_mono' H.nonneg fun φ h => ⟨h.1, ?_⟩).trans (key a.1 c (ψ a'.1) (ψ a'.2))
    rcases Sym2.eq_iff.1 h.2 with h2 | h2
    exacts [.inl h2.1, .inr h2.1]

lemma hit_mean (H : ArrLaw M d τ Arr side ν) (p : P) (x : V) : ∑ ψ, ν ψ * hit Arr ν p x ψ ≤ (#Arr : ℝ) ^ 2 * (2 * ((M : ℝ) * d)⁻¹ * (M : ℝ)⁻¹) := by
  classical
  have e : ∑ ψ, ν ψ * hit Arr ν p x ψ = ∑ a ∈ Arr, ∑ a' ∈ Arr, ∑ ψ, ν ψ * prob ν fun φ => φ p = x ∧ s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2) := by
    simp only [hit, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  rw [e, ← sum_const2]
  refine sum_le_sum fun a _ => sum_le_sum fun a' ha' => ?_
  have e2 : ∑ ψ, ν ψ * prob ν (fun φ => φ p = x ∧ s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2)) =
      ∑ φ, (if φ p = x then ν φ else 0) * prob ν fun ψ => s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2) := by
    simp only [prob_as, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => sum_congr rfl fun ψ _ => ?_
    by_cases c : φ p = x <;> by_cases c' : s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2) <;> simp [c, c', mul_comm]
  rw [e2]
  have h1 : ∀ φ : P → V, prob ν (fun ψ => s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2)) ≤ 2 * ((M : ℝ) * d)⁻¹ := by
    intro φ
    refine (prob_mono' H.nonneg (F := fun ψ => (ψ a'.1 = φ a.1 ∧ ψ a'.2 = φ a.2) ∨ (ψ a'.1 = φ a.2 ∧ ψ a'.2 = φ a.1)) fun ψ h => ?_).trans ((prob_or' H.nonneg _ _).trans ?_)
    · rcases Sym2.eq_iff.1 h with h2 | h2
      exacts [.inl ⟨h2.1.symm, h2.2.symm⟩, .inr ⟨h2.2.symm, h2.1.symm⟩]
    · linarith [H.arc a' ha' (φ a.1) (φ a.2), H.arc a' ha' (φ a.2) (φ a.1)]
  have h2 : ∑ φ : P → V, (if φ p = x then ν φ else 0) ≤ (M : ℝ)⁻¹ := by
    rw [← prob_as, H.one]; split_ifs
    exacts [le_rfl, by positivity]
  calc _ ≤ ∑ φ : P → V, (if φ p = x then ν φ else 0) * (2 * ((M : ℝ) * d)⁻¹) :=
        sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (h1 φ) (by split_ifs; exacts [H.nonneg φ, le_rfl])
    _ = (∑ φ : P → V, if φ p = x then ν φ else 0) * (2 * ((M : ℝ) * d)⁻¹) := (sum_mul _ _ _).symm
    _ ≤ (M : ℝ)⁻¹ * (2 * ((M : ℝ) * d)⁻¹) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

open Classical in
/-- The forbidden part of the event `φ p = x`. -/
lemma bad_le (H : ArrLaw M d τ Arr side ν) (p : P) (x : V) (l : List (P → V)) :
    ∑ φ, (if (∃ ψ ∈ l, Meet Arr φ ψ) ∧ φ p = x then ν φ else 0) ≤ (l.map (hit Arr ν p x)).sum := by
  induction l with
  | nil => simp
  | cons ψ l ih =>
    rw [List.map_cons, List.sum_cons]
    have h1 : ∑ φ, (if Meet Arr φ ψ ∧ φ p = x then ν φ else 0) ≤ hit Arr ν p x ψ := by
      simp only [hit, prob_as]
      rw [sum_congr rfl fun a (_ : a ∈ Arr) => sum_comm (s := Arr), sum_comm]
      refine sum_le_sum fun φ _ => ?_
      have n0 : ∀ a ∈ Arr, ∀ a' ∈ Arr, 0 ≤ if φ p = x ∧ s(φ a.1, φ a.2) = s(ψ a'.1, ψ a'.2) then ν φ else 0 := fun a _ a' _ => by
        split_ifs; exacts [H.nonneg φ, le_rfl]
      split_ifs with c
      · obtain ⟨⟨a, ha, a', ha', h⟩, hx⟩ := c
        refine le_trans ?_ (single_le_sum (fun a ha => sum_nonneg (n0 a ha)) ha)
        refine le_trans ?_ (single_le_sum (n0 a ha) ha')
        rw [if_pos ⟨hx, h⟩]
      · exact sum_nonneg fun a ha => sum_nonneg (n0 a ha)
    refine le_trans ?_ (add_le_add h1 ih)
    rw [← sum_add_distrib]
    refine sum_le_sum fun φ _ => ?_
    have n0 := H.nonneg φ
    by_cases c : φ p = x
    · by_cases c1 : Meet Arr φ ψ <;> by_cases c2 : ∃ ψ ∈ l, Meet Arr φ ψ <;> simp [c, c1, c2, n0]
    · simp [c]

end Hit

/-! ## The selection -/

/-- The number of arcs of `G` from `S` to `T`. -/
noncomputable def cnt (G : SimpleGraph V) (S T : Finset V) : ℝ := by classical exact ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0

lemma cnt_nonneg (G : SimpleGraph V) (S T : Finset V) : 0 ≤ cnt G S T := by
  classical
  unfold cnt; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

open Classical in
/-- The list of statistics. -/
noncomputable def stat (M d : ℕ) (τ ε : ℝ) (Arr : Finset (P × P)) (side : P → Finset V) (ν : (P → V) → ℝ) (G : SimpleGraph V) :
    ((P × V × Bool) ⊕ (P × P × V × V)) ⊕ ((P × V) ⊕ (P × P × Finset V × Finset V)) → (P → V) → ℝ
  | .inl (.inl (p, x, true)), φ => if x ∈ side p then (if φ p = x then ε else 0) - (ε + 3 * ε ^ 2) * (M : ℝ)⁻¹ else 0
  | .inl (.inl (p, x, false)), φ => if x ∈ side p then (if φ p = x then -ε else 0) + (ε - 2 * ε ^ 2) * (M : ℝ)⁻¹ else 0
  | .inl (.inr (p, q, x, y)), φ => if p ≠ q then (if φ p = x ∧ φ q = y then 1 else 0) - 4 * (τ * (M : ℝ)⁻¹) else 0
  | .inr (.inl (p, x)), φ => hit Arr ν p x φ * (M / (2 * (#Arr : ℝ) ^ 2 * τ)) - 4 * (((M : ℝ) * d)⁻¹ * τ⁻¹)
  | .inr (.inr (p, q, S, T)), φ => if (p, q) ∈ Arr then (if φ p ∈ S ∧ φ q ∈ T then 1 else 0) - 4 * (((M : ℝ) * d)⁻¹ * cnt G S T) else 0

/-- The budgets. -/
noncomputable def budget (w : ℕ) : ((P × V × Bool) ⊕ (P × P × V × V)) ⊕ ((P × V) ⊕ (P × P × Finset V × Finset V)) → ℝ
  | .inl (.inl _) => 2 * w
  | .inl (.inr _) => 3 * w
  | .inr (.inl _) => 2 * w
  | .inr (.inr (_, _, S, T)) => w + w * #S + w * #T

lemma budget_sum {w : ℕ} (hN : (2 * Fintype.card V : ℝ) ≤ Real.exp w) (hP : 16 * (Fintype.card P : ℝ) ^ 2 ≤ Real.exp w) (hP1 : 1 ≤ Fintype.card P) :
    ∑ s, Real.exp (-budget (V := V) (P := P) w s) ≤ 1 := by
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set K : ℝ := (Fintype.card P : ℝ) with hK
  have K1 : 1 ≤ K := by rw [hK]; exact_mod_cast hP1
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  set u := Real.exp (-(w : ℝ)) with hu
  have u0 : 0 < u := Real.exp_pos _
  have hu1 : u * Real.exp w = 1 := by rw [hu, ← Real.exp_add]; simp
  have nu : 2 * N * u ≤ 1 := by nlinarith
  have ku : 16 * K ^ 2 * u ≤ 1 := by nlinarith
  have e2 : Real.exp (-(2 * w : ℝ)) = u * u := by rw [hu, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(3 * w : ℝ)) = u * u * u := by rw [hu, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have sets : ∑ S : Finset V, Real.exp (-(w * #S : ℝ)) ≤ 2 := by
    have h1 : ∀ S : Finset V, Real.exp (-(w * #S : ℝ)) = u ^ #S := fun S => by rw [hu, ← Real.exp_nat_mul]; congr 1; ring
    rw [sum_congr rfl fun S _ => h1 S]
    have h2 := Fintype.sum_pow_mul_eq_add_pow V u (1 : ℝ)
    simp only [one_pow, mul_one] at h2
    rw [h2]
    have h3 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    calc (u + 1) ^ Fintype.card V ≤ Real.exp u ^ Fintype.card V := pow_le_pow_left₀ (by linarith) h3 _
      _ = Real.exp (N * u) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
        norm_num at this ⊢; exact this
  have sn : 0 ≤ ∑ S : Finset V, Real.exp (-(w * #S : ℝ)) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have t1 : ∑ s : P × V × Bool, Real.exp (-budget (V := V) (P := P) w (.inl (.inl s))) = K * N * 2 * (u * u) := by
    simp only [budget, e2, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  have t2 : ∑ s : P × P × V × V, Real.exp (-budget (V := V) (P := P) w (.inl (.inr s))) = K * K * N * N * (u * u * u) := by
    simp only [budget, e3, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have t3 : ∑ s : P × V, Real.exp (-budget (V := V) (P := P) w (.inr (.inl s))) = K * N * (u * u) := by
    simp only [budget, e2, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have t4 : ∑ s : P × P × Finset V × Finset V, Real.exp (-budget (V := V) (P := P) w (.inr (.inr s))) =
      K * K * u * ((∑ S : Finset V, Real.exp (-(w * #S : ℝ))) * ∑ S : Finset V, Real.exp (-(w * #S : ℝ))) := by
    simp only [Fintype.sum_prod_type, budget, sum_const, card_univ, nsmul_eq_mul]
    have e : ∀ S T : Finset V, Real.exp (-(w + w * #S + w * #T : ℝ)) = u * (Real.exp (-(w * #S : ℝ)) * Real.exp (-(w * #T : ℝ))) := fun S T => by
      rw [hu, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [e, sum_mul_sum, ← mul_sum, ← hK]
    ring
  rw [t1, t2, t3, t4]
  have Ku : K * u ≤ 1 / 16 := by nlinarith
  have a1 : K * N * 2 * (u * u) ≤ 1 / 16 := by nlinarith [mul_nonneg (by linarith : 0 ≤ K) u0.le]
  have a3 : K * N * (u * u) ≤ 1 / 16 := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ K) N0) (mul_nonneg u0.le u0.le)]
  have KKu : 0 ≤ K * K * u := by positivity
  have a2 : K * K * N * N * (u * u * u) ≤ 1 / 16 := by
    have h1 : (N * u) * (N * u) ≤ 1 := by nlinarith [mul_nonneg N0 u0.le]
    calc _ = K * K * u * ((N * u) * (N * u)) := by ring
      _ ≤ K * K * u * 1 := mul_le_mul_of_nonneg_left h1 KKu
      _ ≤ _ := by nlinarith
  have a4 : K * K * u * ((∑ S : Finset V, Real.exp (-(w * #S : ℝ))) * ∑ S : Finset V, Real.exp (-(w * #S : ℝ))) ≤ 1 / 4 := by
    have h1 : (∑ S : Finset V, Real.exp (-(w * #S : ℝ))) * ∑ S : Finset V, Real.exp (-(w * #S : ℝ)) ≤ 2 * 2 := mul_le_mul sets sets sn (by norm_num)
    calc _ ≤ K * K * u * (2 * 2) := mul_le_mul_of_nonneg_left h1 KKu
      _ ≤ _ := by nlinarith
  linarith

/-- The result of the selection. -/
structure Family (M c d w : ℕ) (τ ε : ℝ) (Arr : Finset (P × P)) (side : P → Finset V) (ν : (P → V) → ℝ) (G : SimpleGraph V)
    (Φ : Fin (M * c) → P → V) : Prop where
  supp : ∀ j, ν (Φ j) ≠ 0
  disj : ∀ i j, i ≠ j → ¬ Meet Arr (Φ i) (Φ j)
  count : ∀ p, ∀ x ∈ side p, |∑ j, (if Φ j p = x then (1 : ℝ) else 0) - c| ≤ 5 * ε * c
  pair : ∀ p q, p ≠ q → ∀ x y, ∑ j, (if Φ j p = x ∧ Φ j q = y then (1 : ℝ) else 0) ≤ 4 * τ * c + 3 * w
  dens : ∀ a ∈ Arr, ∀ S T : Finset V, ∑ j, (if Φ j a.1 ∈ S ∧ Φ j a.2 ∈ T then (1 : ℝ) else 0) ≤ 4 * c * (cnt G S T / d) + (w + w * #S + w * #T)

set_option maxHeartbeats 1000000 in
/-- **Selection of the copies.** -/
theorem copies {M c d w : ℕ} {τ ε : ℝ} {Arr : Finset (P × P)} {side : P → Finset V} {ν : (P → V) → ℝ} {G : SimpleGraph V}
    (H : ArrLaw M d τ Arr side ν) (hG : ∀ φ, ν φ ≠ 0 → ∀ a ∈ Arr, G.Adj (φ a.1) (φ a.2)) (hside : ∀ p, #(side p) = M) (hA : Arr.Nonempty) (M0 : 0 < M) (d0 : 0 < d) (τ0 : 0 < τ)
    (hN : (2 * Fintype.card V : ℝ) ≤ Real.exp w) (hP : 16 * (Fintype.card P : ℝ) ^ 2 ≤ Real.exp w) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (h1 : (w : ℝ) ≤ c * ε ^ 2) (h2 : 2 * (#Arr : ℝ) ^ 2 * (4 * (c / d) + 2 * w * τ) ≤ ε / 2) : ∃ Φ, Family M c d w τ ε Arr side ν G Φ := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  have A0 : (0 : ℝ) < #Arr := by exact_mod_cast card_pos.2 ⟨a₀, ha₀⟩
  have m0 : (0 : ℝ) < M := by exact_mod_cast M0
  have dd0 : (0 : ℝ) < d := by exact_mod_cast d0
  have mi : 0 < (M : ℝ)⁻¹ := inv_pos.2 m0
  have ν0 := H.nonneg
  have hP1 : 1 ≤ Fintype.card P := Fintype.card_pos_iff.2 ⟨a₀.1⟩
  -- the step
  have step : ∀ l : List (P → V), l.length < M * c → (∀ φ ∈ l, ν φ ≠ 0) → (∀ s, (l.map (stat M d τ ε Arr side ν G s)).sum ≤ budget w s) →
      0 < free ν (Meet Arr) l (fun _ => 1) ∧ ∀ s, free ν (Meet Arr) l (fun φ => Real.exp (stat M d τ ε Arr side ν G s φ)) ≤ free ν (Meet Arr) l fun _ => 1 := by
    intro l hl hν hb
    -- the forbidden part
    have bad : ∀ p x, ∑ φ, (if (∃ ψ ∈ l, Meet Arr φ ψ) ∧ φ p = x then ν φ else 0) ≤ if x ∈ side p then ε / 2 * (M : ℝ)⁻¹ else 0 := by
      intro p x
      split_ifs with hx
      · refine (bad_le H p x l).trans ?_
        have h3 := hb (.inr (.inl (p, x)))
        have h4 : (l.map (stat M d τ ε Arr side ν G (.inr (.inl (p, x))))).sum =
            (l.map (hit Arr ν p x)).sum * (M / (2 * (#Arr : ℝ) ^ 2 * τ)) - l.length * (4 * (((M : ℝ) * d)⁻¹ * τ⁻¹)) := by
          clear h3 hb hl hν
          induction l with
          | nil => simp
          | cons φ l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]; simp only [stat]; push_cast; ring
        rw [h4] at h3
        simp only [budget] at h3
        have h5 : (l.length : ℝ) ≤ M * c := by exact_mod_cast hl.le
        have h6 : (l.length : ℝ) * (4 * (((M : ℝ) * d)⁻¹ * τ⁻¹)) ≤ M * c * (4 * (((M : ℝ) * d)⁻¹ * τ⁻¹)) := mul_le_mul_of_nonneg_right h5 (by positivity)
        have h7 : (l.map (hit Arr ν p x)).sum * (M / (2 * (#Arr : ℝ) ^ 2 * τ)) ≤ 2 * w + M * c * (4 * (((M : ℝ) * d)⁻¹ * τ⁻¹)) := by linarith
        rw [← le_div_iff₀ (by positivity)] at h7
        refine h7.trans ?_
        have e : (2 * w + M * c * (4 * (((M : ℝ) * d)⁻¹ * τ⁻¹))) / (M / (2 * (#Arr : ℝ) ^ 2 * τ)) = 2 * (#Arr : ℝ) ^ 2 * (4 * (c / d) + 2 * w * τ) * (M : ℝ)⁻¹ := by
          field_simp; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h2 mi.le
      · refine (sum_le_sum fun φ _ => ?_ : _ ≤ ∑ φ, if φ p = x then ν φ else 0).trans (le_of_eq ?_)
        · split_ifs with c1 c2 c2
          exacts [le_rfl, absurd c1.2 c2, ν0 φ, le_rfl]
        · rw [← prob_as, H.one, if_neg hx]
    have split1 : ∀ h : (P → V) → ℝ, free ν (Meet Arr) l h = ∑ φ, ν φ * h φ - ∑ φ, if ∃ ψ ∈ l, Meet Arr φ ψ then ν φ * h φ else 0 := by
      intro h
      unfold free
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun φ _ => ?_
      split_ifs <;> simp
    have hZ : 1 - ε / 2 ≤ free ν (Meet Arr) l fun _ => 1 := by
      rw [split1]
      simp only [mul_one, H.sum_one]
      have h3 : ∑ φ, (if ∃ ψ ∈ l, Meet Arr φ ψ then ν φ else 0) = ∑ x, ∑ φ, if (∃ ψ ∈ l, Meet Arr φ ψ) ∧ φ a₀.1 = x then ν φ else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun φ _ => ?_
        by_cases c : ∃ ψ ∈ l, Meet Arr φ ψ <;> simp [c]
      have h4 : ∑ x, (if x ∈ side a₀.1 then ε / 2 * (M : ℝ)⁻¹ else 0) = ε / 2 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hside, nsmul_eq_mul]; field_simp
      have h5 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => bad a₀.1 x
      rw [h4, ← h3] at h5
      linarith
    have hZ1 : free ν (Meet Arr) l (fun _ => 1) ≤ 1 := by
      rw [split1]
      simp only [mul_one, H.sum_one]
      have : 0 ≤ ∑ φ, if ∃ ψ ∈ l, Meet Arr φ ψ then ν φ else 0 := sum_nonneg fun φ _ => by split_ifs; exacts [ν0 φ, le_rfl]
      linarith
    have hZ2 : 1 / 2 ≤ free ν (Meet Arr) l fun _ => 1 := by linarith
    refine ⟨by linarith, fun s => ?_⟩
    have triv : free ν (Meet Arr) l (fun _ => Real.exp 0) ≤ free ν (Meet Arr) l fun _ => 1 := by rw [Real.exp_zero]
    rcases s with (⟨p, x, b⟩ | ⟨p, q, x, y⟩) | (⟨p, x⟩ | ⟨p, q, S, T⟩)
    · by_cases hx : x ∈ side p
      · have one := H.one p x
        rw [if_pos hx, prob_as] at one
        cases b
        · simp only [stat, if_pos hx]
          refine free_lower ν ν0 _ l e0 e1 mi.le (by linarith) hZ1 (fun φ => φ p = x) ?_
          rw [split1]
          have h3 := bad p x
          rw [if_pos hx] at h3
          have h4 : ∑ φ : P → V, ν φ * (if φ p = x then 1 else 0) = (M : ℝ)⁻¹ := by rw [← one]; exact sum_congr rfl fun φ _ => by simp
          have h5 : ∑ φ : P → V, (if ∃ ψ ∈ l, Meet Arr φ ψ then ν φ * (if φ p = x then 1 else 0) else 0) =
              ∑ φ, if (∃ ψ ∈ l, Meet Arr φ ψ) ∧ φ p = x then ν φ else 0 := sum_congr rfl fun φ _ => by
            by_cases c : ∃ ψ ∈ l, Meet Arr φ ψ <;> by_cases c' : φ p = x <;> simp [c, c']
          rw [h4, h5]
          nlinarith [mul_pos e0 mi]
        · simp only [stat, if_pos hx]
          exact free_upper ν ν0 _ l e0 e1 mi.le hZ (fun φ => φ p = x) one
      · cases b <;> simp only [stat, if_neg hx] <;> exact triv
    · by_cases hpq : p ≠ q
      · simp only [stat, if_pos hpq]
        refine free_exp_le ν ν0 _ l hZ2 (fun φ => by split_ifs <;> norm_num) (fun φ _ => by split_ifs <;> norm_num) ?_
        refine le_trans (le_of_eq ?_) (H.pair p q hpq x y)
        rw [prob_as]; exact sum_congr rfl fun φ _ => by simp
      · simp only [stat, if_neg hpq]; exact triv
    · simp only [stat]
      have p0 : 0 ≤ (M : ℝ) / (2 * (#Arr : ℝ) ^ 2 * τ) := by positivity
      refine free_exp_le ν ν0 _ l hZ2 (fun φ => mul_nonneg (hit_nonneg H p x φ) p0) (fun φ _ => ?_) ?_
      · refine (mul_le_mul_of_nonneg_right (hit_le H p x φ) p0).trans (le_of_eq ?_)
        field_simp
      · have h3 := mul_le_mul_of_nonneg_right (hit_mean H p x) p0
        rw [sum_mul] at h3
        refine le_trans (le_of_eq (sum_congr rfl fun φ _ => by ring)) (h3.trans (le_of_eq ?_))
        field_simp
    · by_cases ha : (p, q) ∈ Arr
      · simp only [stat, if_pos ha]
        refine free_exp_le ν ν0 _ l hZ2 (fun φ => by split_ifs <;> norm_num) (fun φ _ => by split_ifs <;> norm_num) ?_
        have h3 : ∀ φ : P → V, ν φ * (if φ p ∈ S ∧ φ q ∈ T then 1 else 0) = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then (if φ p = x ∧ φ q = y then ν φ else 0) else 0 := by
          intro φ
          by_cases c : ν φ = 0
          · simp [c]
          have adj := hG φ c _ ha
          have h4 : ∀ x ∈ S, ∀ y ∈ T, (if G.Adj x y then (if φ p = x ∧ φ q = y then ν φ else 0) else 0) = if x = φ p then (if y = φ q then ν φ else 0) else 0 := by
            intro x _ y _
            by_cases c1 : x = φ p
            · by_cases c2 : y = φ q
              · subst c1; subst c2; simp [adj]
              · simp [c1, c2, Ne.symm c2]
            · simp [c1, Ne.symm c1]
          rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h4 x hx y hy]
          by_cases c1 : φ p ∈ S <;> by_cases c2 : φ q ∈ T <;> simp [c1, c2, sum_ite_eq', sum_const_zero, apply_ite]
        rw [sum_congr rfl fun φ _ => h3 φ, sum_comm, cnt, mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun y _ => ?_
        by_cases c : G.Adj x y
        · simp only [if_pos c, mul_one]
          exact (le_of_eq (prob_as _).symm).trans (H.arc _ ha x y)
        · simp [if_neg c]
      · simp only [stat, if_neg ha]; exact triv
  obtain ⟨l, l1, l2, l3, l4⟩ := online ν ν0 (stat M d τ ε Arr side ν G) (budget w) (budget_sum hN hP hP1) (Meet Arr) (M * c) step
  let Φ : Fin (M * c) → P → V := fun j => l.get (Fin.cast l1.symm j)
  have tot : ∀ h : (P → V) → ℝ, (l.map h).sum = ∑ j, h (Φ j) := by
    intro h
    rw [← Fin.sum_univ_fun_getElem l h]
    exact Fintype.sum_equiv (finCongr l1) _ _ fun i => rfl
  have cast1 : (((M * c : ℕ) : ℝ)) = M * c := by push_cast; ring
  have budg : ∀ s, ∑ j, stat M d τ ε Arr side ν G s (Φ j) ≤ budget w s := fun s => by rw [← tot]; exact l4 s
  refine ⟨Φ, fun j => l2 _ (List.get_mem _ _), fun i j hij => ?_, fun p x hx => ?_, fun p q hpq x y => ?_, fun a ha S T => ?_⟩
  · have sym : ∀ φ ψ : P → V, Meet Arr φ ψ → Meet Arr ψ φ := fun φ ψ ⟨a, ha, a', ha', h⟩ => ⟨a', ha', a, ha, h.symm⟩
    have pw := List.pairwise_iff_get.1 l3
    rcases lt_or_gt_of_ne hij with h | h
    · exact pw _ _ (by simpa using h)
    · exact fun h' => pw (Fin.cast l1.symm j) (Fin.cast l1.symm i) (by simpa using h) (sym _ _ h')
  · have b1 := budg (.inl (.inl (p, x, true)))
    have b2 := budg (.inl (.inl (p, x, false)))
    simp only [stat, if_pos hx, budget, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cast1] at b1 b2
    set C := ∑ j, (if Φ j p = x then (1 : ℝ) else 0) with hC
    have f1 : ∑ j, (if Φ j p = x then ε else 0) = ε * C := by rw [hC, mul_sum]; exact sum_congr rfl fun j _ => by simp
    have f2 : ∑ j, (if Φ j p = x then -ε else 0) = -(ε * C) := by rw [hC, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
    have f3 : ∀ z : ℝ, (M : ℝ) * c * (z * (M : ℝ)⁻¹) = c * z := fun z => by field_simp
    rw [f1, f3] at b1
    rw [f2, f3] at b2
    refine abs_le.2 ⟨?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ e0
      nlinarith
    · refine le_of_mul_le_mul_left ?_ e0
      nlinarith
  · have b1 := budg (.inl (.inr (p, q, x, y)))
    simp only [stat, if_pos hpq, budget, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cast1] at b1
    have : (M : ℝ) * c * (4 * (τ * (M : ℝ)⁻¹)) = 4 * τ * c := by field_simp
    linarith
  · have b1 := budg (.inr (.inr (a.1, a.2, S, T)))
    simp only [stat, if_pos (show (a.1, a.2) ∈ Arr from ha), budget, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cast1] at b1
    have : (M : ℝ) * c * (4 * (((M : ℝ) * d)⁻¹ * cnt G S T)) = 4 * c * (cnt G S T / d) := by field_simp
    linarith

end Decomp.Large
