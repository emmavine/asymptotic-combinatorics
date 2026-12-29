module

public import Decomp.Large.Frame
public import Decomp.Large.Dense

@[expose] public section

/-!
# The copies, completed to a regular graph

`core`: the edges of the selected copies are completed by a graph of small degree inside the frame, so that all degrees are equal. The result has
small norms on the sets on which the host has small norms.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

lemma row_norm (N : V → V → Prop) {S T : Finset V} {Δ : ℝ} (hr : ∀ x ∈ S, ∑ y ∈ T, ones N x y ≤ Δ) (hc : ∀ y ∈ T, ∑ x ∈ S, ones N x y ≤ Δ) (f g : V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ T, ones N x y * (|f x| * |g y|) ≤ Δ / 2 * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  have h1 : ∑ x ∈ S, ∑ y ∈ T, ones N x y * (|f x| * |g y|) ≤ ∑ x ∈ S, ∑ y ∈ T, (ones N x y * f x ^ 2 / 2 + ones N x y * g y ^ 2 / 2) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h2 : |f x| * |g y| ≤ f x ^ 2 / 2 + g y ^ 2 / 2 := by rw [← sq_abs (f x), ← sq_abs (g y)]; nlinarith [sq_nonneg (|f x| - |g y|)]
    have := mul_le_mul_of_nonneg_left h2 (ones_nonneg N x y)
    linarith
  refine h1.trans ?_
  simp only [sum_add_distrib]
  have h3 : ∑ x ∈ S, ∑ y ∈ T, ones N x y * f x ^ 2 / 2 ≤ Δ / 2 * ∑ x ∈ S, f x ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun x hx => ?_
    rw [← sum_div, ← sum_mul]
    have := mul_le_mul_of_nonneg_right (hr x hx) (sq_nonneg (f x))
    linarith
  have h4 : ∑ x ∈ S, ∑ y ∈ T, ones N x y * g y ^ 2 / 2 ≤ Δ / 2 * ∑ y ∈ T, g y ^ 2 := by
    rw [sum_comm, mul_sum]; refine sum_le_sum fun x hx => ?_
    rw [← sum_div, ← sum_mul]
    have := mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg (g x))
    linarith
  linarith

/-- The arcs of the copies. -/
def EA {m : ℕ} (Arr : Finset (P × P)) (Φ : Fin m → P → V) (x y : V) : Prop := ∃ j, ∃ a ∈ Arr, Φ j a.1 = x ∧ Φ j a.2 = y

section Arcs

variable {G : SimpleGraph V} {d c w M : ℕ} {τ ε : ℝ} {Arr : Finset (P × P)} {side : P → Finset V} {ν : (P → V) → ℝ} {Φ : Fin (M * c) → P → V}

lemma EA_ones (hF : Family M c d w τ ε Arr side ν G Φ) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (x y : V) :
    ones (EA Arr Φ) x y = ∑ a ∈ Arr, ∑ j, if Φ j a.1 = x ∧ Φ j a.2 = y then (1 : ℝ) else 0 := by
  by_cases h : EA Arr Φ x y
  · obtain ⟨j, a, ha, h1, h2⟩ := h
    have uniq : ∀ j' a', a' ∈ Arr → Φ j' a'.1 = x → Φ j' a'.2 = y → j' = j ∧ a' = a := by
      intro j' a' ha' h1' h2'
      have e : j' = j := by
        by_contra c
        exact hF.disj j' j c ⟨a', ha', a, ha, by rw [h1, h2, h1', h2']⟩
      subst e
      have i := inj _ (hF.supp j')
      exact ⟨rfl, Prod.ext (i (h1'.trans h1.symm)) (i (h2'.trans h2.symm))⟩
    rw [ones_of (A := EA Arr Φ) ⟨j, a, ha, h1, h2⟩, sum_eq_single a, sum_eq_single j, if_pos ⟨h1, h2⟩]
    · intro j' _ hj; exact if_neg fun h => hj (uniq j' a ha h.1 h.2).1
    · simp
    · intro a' ha' hne; exact sum_eq_zero fun j' _ => if_neg fun h => hne (uniq j' a' ha' h.1 h.2).2
    · exact fun c => absurd ha c
  · rw [ones_not h]
    exact (sum_eq_zero fun a ha => sum_eq_zero fun j _ => if_neg fun hh => h ⟨j, a, ha, hh.1, hh.2⟩).symm

lemma EA_anti (hF : Family M c d w τ ε Arr side ν G Φ) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (anti : ∀ p q, (p, q) ∈ Arr → (q, p) ∉ Arr) (x y : V)
    (h : EA Arr Φ x y) : ¬ EA Arr Φ y x := by
  rintro ⟨j', a', ha', h1', h2'⟩
  obtain ⟨j, a, ha, h1, h2⟩ := h
  have e : j' = j := by
    by_contra c
    exact hF.disj j' j c ⟨a', ha', a, ha, by rw [h1, h2, h1', h2', Sym2.eq_swap]⟩
  subst e
  have i := inj _ (hF.supp j')
  have e1 := i (h1'.trans h2.symm)
  have e2 := i (h2'.trans h1.symm)
  exact anti a.1 a.2 ha (by rw [← e1, ← e2]; exact ha')

lemma Phi_side (H : ArrLaw M d τ Arr side ν) {φ : P → V} (hφ : ν φ ≠ 0) (p : P) : φ p ∈ side p := by
  by_contra h
  have h1 := H.one p (φ p)
  rw [if_neg h, prob_as] at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun ψ _ => by split_ifs; exacts [H.nonneg ψ, le_rfl]).1 h1 φ (mem_univ _)
  rw [if_pos rfl] at h2
  exact hφ h2

lemma count_le (hF : Family M c d w τ ε Arr side ν G Φ) (H : ArrLaw M d τ Arr side ν) (e1 : 5 * ε ≤ 1) (p : P) (x : V) :
    ∑ j, (if Φ j p = x then (1 : ℝ) else 0) ≤ 2 * c := by
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases h : x ∈ side p
  · have := (abs_le.1 (hF.count p x h)).2
    nlinarith
  · rw [sum_eq_zero fun j _ => if_neg fun hh : Φ j p = x => h (hh ▸ Phi_side H (hF.supp j) p)]; positivity

lemma EA_row (hF : Family M c d w τ ε Arr side ν G Φ) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (x : V) :
    ∑ y, ones (EA Arr Φ) x y = ∑ a ∈ Arr, ∑ j, if Φ j a.1 = x then (1 : ℝ) else 0 := by
  simp only [EA_ones hF inj]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Φ j a.1 = x <;> simp [h]

lemma EA_col (hF : Family M c d w τ ε Arr side ν G Φ) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (y : V) :
    ∑ x, ones (EA Arr Φ) x y = ∑ a ∈ Arr, ∑ j, if Φ j a.2 = y then (1 : ℝ) else 0 := by
  simp only [EA_ones hF inj]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Φ j a.2 = y <;> simp [h]

lemma sum_near {f : P × P → ℝ} {t e : ℝ} (h : ∀ a ∈ Arr, |f a - t| ≤ e) : |∑ a ∈ Arr, f a - #Arr * t| ≤ #Arr * e := by
  have e1 : ∑ a ∈ Arr, f a - #Arr * t = ∑ a ∈ Arr, (f a - t) := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)); rw [nsmul_eq_mul]

/-- Density of the arcs of the copies. -/
lemma EA_dens (hF : Family M c d w τ ε Arr side ν G Φ) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) {β : ℝ} {A B : Finset V}
    (hβ : cnt G A B / d ≤ β / 2 * (#A + #B)) : ∑ x ∈ A, ∑ y ∈ B, ones (EA Arr Φ) x y ≤ #Arr * (2 * c * β + 2 * w) * (#A + #B) := by
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (#A + #B) with h | h
  · have h1 : A = ∅ := card_eq_zero.1 (by omega)
    subst h1
    have h2 : B = ∅ := card_eq_zero.1 (by omega)
    subst h2; simp
  have h1 : (1 : ℝ) ≤ #A + #B := by exact_mod_cast h
  have e : ∑ x ∈ A, ∑ y ∈ B, ones (EA Arr Φ) x y = ∑ a ∈ Arr, ∑ j, if Φ j a.1 ∈ A ∧ Φ j a.2 ∈ B then (1 : ℝ) else 0 := by
    simp only [EA_ones hF inj]
    rw [sum_congr rfl fun x _ => sum_comm (s := B), sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm (s := B), sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : Φ j a.1 ∈ A <;> by_cases h2 : Φ j a.2 ∈ B <;> simp [h1, h2, ite_and]
  rw [e, mul_assoc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a ha => (hF.dens a ha A B).trans ?_
  have h2 := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 4 * (c : ℝ))
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  linarith

end Arcs

lemma cnt_eq (G : SimpleGraph V) (d : ℕ) (A B : Finset V) : cnt G A B / d = ∑ x ∈ A, ∑ y ∈ B, walkMatrix G d x y * 1 * 1 := by
  classical
  unfold cnt
  rw [sum_div]; refine sum_congr rfl fun x _ => ?_
  rw [sum_div]; refine sum_congr rfl fun y _ => ?_
  rw [walk_ones, mul_one, mul_one]; unfold ones; congr

lemma cnt_symm (G : SimpleGraph V) (A B : Finset V) : cnt G A B = cnt G B A := by
  classical
  unfold cnt; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm]

lemma sum_sub_le (N : V → V → Prop) (x : V) (T : Finset V) : ∑ y ∈ T, ones N x y ≤ ∑ y, ones N x y :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ones_nonneg _ _ _

lemma sum_sub_le' (N : V → V → Prop) (y : V) (T : Finset V) : ∑ x ∈ T, ones N x y ≤ ∑ x, ones N x y :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ones_nonneg _ _ _

set_option maxHeartbeats 1600000 in
/-- **The completed copies.** -/
theorem core {G : SimpleGraph V} {d c w μ rb : ℕ} {I J : Finset V} {τ ε Γ er : ℝ} {Arr : Finset (P × P)} {side : P → Finset V} {ν : (P → V) → ℝ} {Φ : Fin (#I * c) → P → V}
    {B : V → V → Prop} (hB : Base G d I J B μ Γ er) (H : ArrLaw #I d τ Arr side ν) (one : ∀ a ∈ Arr, side a.1 = I ∧ side a.2 = J) (anti : ∀ p q, (p, q) ∈ Arr → (q, p) ∉ Arr)
    (cIJ : #I = #J) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (adj : ∀ φ, ν φ ≠ 0 → ∀ a ∈ Arr, G.Adj (φ a.1) (φ a.2)) (hF : Family #I c d w τ ε Arr side ν G Φ)
    (hA : 0 < #Arr) (hc : 0 < c) (hw : 0 < w) (e1 : 5 * ε ≤ 1) (d0 : 0 < d) (Γ0 : 0 < Γ) (n2 : 4 * rb ≤ d) (n3 : 16 * (#Arr * c : ℝ) ≤ Γ)
    (n4 : 5 * #Arr * ε * c + rb * μ / d * (er + 4 * #Arr * c) ≤ rb * μ / d * Γ / 4) (n5 : 5 * #Arr * ε * c ≤ rb) :
    ∃ K : SimpleGraph V, K ≤ G ∧ IsRegular K (μ * (#Arr * c + rb)) ∧ (∀ j, ∀ a ∈ Arr, K.Adj (Φ j a.1) (Φ j a.2)) ∧
      ∀ S ⊆ I, ∀ T ⊆ J, ∀ β : ℝ, 0 ≤ β → LocalNormLE (walkMatrix G d) S T β → ∀ f g : V → ℝ, ∑ x ∈ S, ∑ y ∈ T, ones K.Adj x y * (|f x| * |g y|) ≤
        (2 * √(2 * (#Arr * (2 * c * β + 2 * w)) * (2 * #Arr * c)) + 2 * rb) * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  classical
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  have a0 : (0 : ℝ) < #Arr := by exact_mod_cast hA
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have rb0 : (0 : ℝ) ≤ rb := Nat.cast_nonneg _
  have μ2 : (μ : ℝ) ≤ 2 := by rcases hB.mu with h | h <;> rw [h] <;> norm_num
  have μ0 : (0 : ℝ) < μ := by rcases hB.mu with h | h <;> rw [h] <;> norm_num
  set E := EA Arr Φ with hE
  have Emem : ∀ x y, E x y → x ∈ I ∧ y ∈ J := by
    rintro x y ⟨j, a, ha, rfl, rfl⟩
    exact ⟨(one a ha).1 ▸ Phi_side H (hF.supp j) a.1, (one a ha).2 ▸ Phi_side H (hF.supp j) a.2⟩
  have Eadj : ∀ x y, E x y → G.Adj x y := by rintro x y ⟨j, a, ha, rfl, rfl⟩; exact adj _ (hF.supp j) a ha
  have Eanti := EA_anti hF inj anti
  -- degrees of the arcs of the copies
  have Erow : ∀ x ∈ I, |∑ y, ones E x y - #Arr * c| ≤ #Arr * (5 * ε * c) := fun x hx => by
    rw [EA_row hF inj]; exact sum_near fun a ha => hF.count a.1 x ((one a ha).1 ▸ hx)
  have Ecol : ∀ y ∈ J, |∑ x, ones E x y - #Arr * c| ≤ #Arr * (5 * ε * c) := fun x hx => by
    rw [EA_col hF inj]; exact sum_near fun a ha => hF.count a.2 x ((one a ha).2 ▸ hx)
  have Erow2 : ∀ x, ∑ y, ones E x y ≤ 2 * #Arr * c := fun x => by
    rw [EA_row hF inj]; refine (sum_le_card_nsmul _ _ _ fun a _ => count_le hF H e1 a.1 x).trans (le_of_eq ?_); rw [nsmul_eq_mul]; ring
  have Ecol2 : ∀ y, ∑ x, ones E x y ≤ 2 * #Arr * c := fun x => by
    rw [EA_col hF inj]; refine (sum_le_card_nsmul _ _ _ fun a _ => count_le hF H e1 a.2 x).trans (le_of_eq ?_); rw [nsmul_eq_mul]; ring
  -- the free part of the frame
  let H0 : V → V → Prop := fun x y => B x y ∧ ¬ E x y ∧ ¬ E y x
  have hlow : ∀ x y, ones B x y - (ones E x y + ones E y x) ≤ ones H0 x y := by
    intro x y
    have p1 := ones_nonneg E x y
    have p2 := ones_nonneg E y x
    by_cases h1 : B x y
    · by_cases h2 : E x y
      · rw [ones_of h1, ones_of h2, ones_not (A := H0) fun h => h.2.1 h2]; linarith
      · by_cases h3 : E y x
        · rw [ones_of h1, ones_of h3, ones_not (A := H0) fun h => h.2.2 h3]; linarith
        · rw [ones_of h1, ones_of (A := H0) ⟨h1, h2, h3⟩]; linarith
    · rw [ones_not h1, ones_not (A := H0) fun h => h1 h.1]; linarith
  have hup : ∀ x y, ones H0 x y ≤ ones B x y := by
    intro x y
    by_cases h : H0 x y
    · rw [ones_of h, ones_of h.1]
    · rw [ones_not h]; exact ones_nonneg _ _ _
  have subI : ∀ F : V → ℝ, ∑ x : I, F x = ∑ x ∈ I, F x := fun F => sum_coe_sort I F
  have subJ : ∀ F : V → ℝ, ∑ x : J, F x = ∑ x ∈ J, F x := fun F => sum_coe_sort J F
  have EErow : ∀ x : I, ∑ y : J, (ones E (x : V) (y : V) + ones E (y : V) (x : V)) ≤ 4 * #Arr * c := fun x => by
    rw [sum_add_distrib, subJ fun y => ones E x y, subJ fun y => ones E y x]
    linarith [(sum_sub_le E x J).trans (Erow2 x), (sum_sub_le' E x J).trans (Ecol2 x)]
  have EEcol : ∀ y : J, ∑ x : I, (ones E (x : V) (y : V) + ones E (y : V) (x : V)) ≤ 4 * #Arr * c := fun y => by
    rw [sum_add_distrib, subI fun x => ones E x y, subI fun x => ones E y x]
    linarith [(sum_sub_le' E y I).trans (Ecol2 y), (sum_sub_le E y I).trans (Erow2 y)]
  have gapH : Gap (ones (rct H0 I J)) (Γ / 2) := by
    refine (hB.gap.perturb (δ := 8 * #Arr * c) fun f => ?_).mono (by linarith)
    have h1 := En_le_norm (M := fun (x : I) (y : J) => ones E (x : V) (y : V) + ones E (y : V) (x : V)) (fun x y => add_nonneg (ones_nonneg _ _ _) (ones_nonneg _ _ _)) EErow EEcol f
    have h2 : En (ones (rct B I J)) f - En (fun (x : I) (y : J) => ones E (x : V) (y : V) + ones E (y : V) (x : V)) f ≤ En (ones (rct H0 I J)) f := by
      unfold En
      rw [← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (hlow x y) (sq_nonneg _)
    linarith
  -- the targets
  set tt := #Arr * c + rb with htt
  have ttr : (tt : ℝ) = #Arr * c + rb := by rw [htt]; push_cast; ring
  have nrow : ∀ x, (({y | E x y}.ncard : ℕ) : ℝ) = ∑ y, ones E x y := fun x => (Reserve.sum_ones_row E x).symm
  have ncol : ∀ y, (({x | E x y}.ncard : ℕ) : ℝ) = ∑ x, ones E x y := fun x => (Reserve.sum_ones_col E x).symm
  have n5' : #Arr * (5 * ε * c) ≤ rb := by linarith
  have ler : ∀ x ∈ I, {y | E x y}.ncard ≤ tt := fun x hx => by
    have h1 := (abs_le.1 (Erow x hx)).2; rw [← nrow] at h1
    have : (({y | E x y}.ncard : ℕ) : ℝ) ≤ tt := by rw [ttr]; linarith
    exact_mod_cast this
  have lec : ∀ x ∈ J, {y | E y x}.ncard ≤ tt := fun x hx => by
    have h1 := (abs_le.1 (Ecol x hx)).2; rw [← ncol] at h1
    have : (({y | E y x}.ncard : ℕ) : ℝ) ≤ tt := by rw [ttr]; linarith
    exact_mod_cast this
  let r : I → ℕ := fun x => tt - {y | E x y}.ncard
  let k : J → ℕ := fun y => tt - {x | E x y}.ncard
  have rr : ∀ x : I, (r x : ℝ) = tt - ∑ y, ones E x y := fun x => by simp only [r]; rw [Nat.cast_sub (ler x x.2), nrow]
  have kk : ∀ x : J, (k x : ℝ) = tt - ∑ y, ones E y x := fun x => by simp only [k]; rw [Nat.cast_sub (lec x x.2), ncol]
  have restI : ∀ y, ∑ x ∈ I, ones E x y = ∑ x, ones E x y := fun y => sum_subset (subset_univ _) fun x _ hx => ones_not fun h => hx (Emem x y h).1
  have restJ : ∀ x, ∑ y ∈ J, ones E x y = ∑ y, ones E x y := fun y => sum_subset (subset_univ _) fun x _ hx => ones_not fun h => hx (Emem _ _ h).2
  have hrk : ∑ x, r x = ∑ y, k y := by
    have : (∑ x, (r x : ℝ)) = ∑ y, (k y : ℝ) := by
      simp only [rr, kk, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, cIJ]
      congr 1
      rw [subI fun x => ∑ y, ones E x y, subJ fun y => ∑ x, ones E x y, sum_congr rfl fun x _ => (restJ x).symm, sum_comm]
      exact sum_congr rfl fun y _ => restI y
    exact_mod_cast this
  set θ : ℝ := rb * μ / d with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ dr]
    have : (4 * rb : ℝ) ≤ d := by exact_mod_cast n2
    nlinarith
  have θh : θ * (d / μ) = rb := by rw [hθ]; field_simp
  have hrow : ∀ x : I, |(r x : ℝ) - θ * ∑ y, ones (rct H0 I J) x y| ≤ θ * (Γ / 2) / 2 := by
    intro x
    have h1 := abs_le.1 (Erow x x.2)
    have h2 := abs_le.1 (hB.row x)
    have h3 : ∑ y, ones (rct H0 I J) x y ≤ ∑ y, ones (rct B I J) x y := sum_le_sum fun y _ => hup x y
    have h4 : ∑ y, ones (rct B I J) x y - 4 * #Arr * c ≤ ∑ y, ones (rct H0 I J) x y := by
      have h5 : ∑ y, (ones (rct B I J) x y - (ones E (x : V) (y : V) + ones E (y : V) (x : V))) ≤ ∑ y, ones (rct H0 I J) x y := sum_le_sum fun y _ => hlow x y
      rw [sum_sub_distrib] at h5
      linarith [EErow x]
    have h6 : θ * ∑ y, ones (rct H0 I J) x y ≤ θ * (d / μ + er) := mul_le_mul_of_nonneg_left (by linarith) θ0
    have h7 : θ * (d / μ - er - 4 * #Arr * c) ≤ θ * ∑ y, ones (rct H0 I J) x y := mul_le_mul_of_nonneg_left (by linarith) θ0
    have h8 : 0 ≤ θ * (4 * #Arr * c) := by positivity
    have n4' : 5 * #Arr * ε * c + (θ * er + θ * (4 * #Arr * c)) ≤ θ * Γ / 4 := by rw [← mul_add]; exact n4
    rw [rr, ttr]
    rw [mul_add, θh] at h6
    rw [mul_sub, mul_sub, θh] at h7
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcol : ∀ y : J, |(k y : ℝ) - θ * ∑ x, ones (rct H0 I J) x y| ≤ θ * (Γ / 2) / 2 := by
    intro x
    have h1 := abs_le.1 (Ecol x x.2)
    have h2 := abs_le.1 (hB.col x)
    have h3 : ∑ y, ones (rct H0 I J) y x ≤ ∑ y, ones (rct B I J) y x := sum_le_sum fun y _ => hup y x
    have h4 : ∑ y, ones (rct B I J) y x - 4 * #Arr * c ≤ ∑ y, ones (rct H0 I J) y x := by
      have h5 : ∑ y : I, (ones (rct B I J) y x - (ones E (y : V) (x : V) + ones E (x : V) (y : V))) ≤ ∑ y, ones (rct H0 I J) y x := sum_le_sum fun y _ => hlow y x
      rw [sum_sub_distrib] at h5
      linarith [EEcol x]
    have h6 : θ * ∑ y, ones (rct H0 I J) y x ≤ θ * (d / μ + er) := mul_le_mul_of_nonneg_left (by linarith) θ0
    have h7 : θ * (d / μ - er - 4 * #Arr * c) ≤ θ * ∑ y, ones (rct H0 I J) y x := mul_le_mul_of_nonneg_left (by linarith) θ0
    have h8 : 0 ≤ θ * (4 * #Arr * c) := by positivity
    have n4' : 5 * #Arr * ε * c + (θ * er + θ * (4 * #Arr * c)) ≤ θ * Γ / 4 := by rw [← mul_add]; exact n4
    rw [kk, ttr]
    rw [mul_add, θh] at h6
    rw [mul_sub, mul_sub, θh] at h7
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨R, r1, r2, r3⟩ := fill (by linarith : 0 < Γ / 2) gapH θ0 θ1 r k hrk hrow hcol
  let R' : V → V → Prop := fun x y => ∃ (hx : x ∈ I) (hy : y ∈ J), R ⟨x, hx⟩ ⟨y, hy⟩
  have R'H : ∀ x y, R' x y → H0 x y := fun x y ⟨hx, hy, h⟩ => r1 _ _ h
  have R'row : ∀ x : I, ∑ y, ones R' x y = r x := fun x => by
    rw [← r2 x, ← sum_subset (subset_univ J) fun y _ hy => ones_not fun h => hy h.2.1, ← subJ fun y => ones R' x y]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : R x y
    · rw [ones_of h, ones_of (A := R') ⟨x.2, y.2, h⟩]
    · rw [ones_not h, ones_not (A := R') fun ⟨_, _, h'⟩ => h h']
  have R'col : ∀ y : J, ∑ x, ones R' x y = k y := fun y => by
    rw [← r3 y, ← sum_subset (subset_univ I) fun x _ hx => ones_not fun h => hx h.1, ← subI fun x => ones R' x y]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : R x y
    · rw [ones_of h, ones_of (A := R') ⟨x.2, y.2, h⟩]
    · rw [ones_not h, ones_not (A := R') fun ⟨_, _, h'⟩ => h h']
  let U : V → V → Prop := fun x y => E x y ∨ R' x y
  have Uanti : ∀ x y, U x y → ¬ U y x := by
    rintro x y (h | h) (h' | h')
    · exact Eanti x y h h'
    · exact (R'H y x h').2.2 h
    · exact (R'H x y h).2.2 h'
    · exact hB.anti x y (R'H x y h).1 (R'H y x h').1
  have Usum : ∀ x y, ones U x y = ones E x y + ones R' x y := by
    intro x y
    by_cases h : E x y
    · rw [ones_of h, ones_of (A := U) (.inl h), ones_not (A := R') fun h' => (R'H x y h').2.1 h, add_zero]
    · by_cases h' : R' x y
      · rw [ones_not h, ones_of h', ones_of (A := U) (.inr h'), zero_add]
      · rw [ones_not h, ones_not h', ones_not (A := U) fun c => c.elim h h', zero_add]
  have Uadj : ∀ x y, U x y → G.Adj x y := fun x y h => h.elim (Eadj x y) fun h => hB.adj x y (R'H x y h).1
  have Ureg := hB.deg U Uanti tt (fun x y h => h.elim (Emem x y) fun h => ⟨h.1, h.2.1⟩) (fun x hx => by
      have h1 := Reserve.sum_ones_row U x
      simp only [Usum, sum_add_distrib] at h1
      have h2 := R'row ⟨x, hx⟩
      rw [rr] at h2
      have : (({y | U x y}.ncard : ℕ) : ℝ) = tt := by rw [← h1, h2]; ring
      exact_mod_cast this) (fun x hx => by
      have h1 := Reserve.sum_ones_col U x
      simp only [Usum, sum_add_distrib] at h1
      have h2 := R'col ⟨x, hx⟩
      rw [kk] at h2
      have : (({y | U y x}.ncard : ℕ) : ℝ) = tt := by rw [← h1, h2]; ring
      exact_mod_cast this)
  refine ⟨symG U Uanti, fun x y h => h.elim (Uadj x y) fun h => (Uadj y x h).symm, Ureg, fun j a ha => .inl (.inl ⟨j, a, ha, rfl, rfl⟩), fun S hS T hT β hβ hl f g => ?_⟩
  -- the norm
  set Q := ∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2 with hQ
  have Q0 : 0 ≤ Q := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  set ρ : ℝ := #Arr * (2 * c * β + 2 * w) with hρ
  have ρ0 : 0 < ρ := by positivity
  have Δ0 : (0 : ℝ) < 2 * #Arr * c := by positivity
  have loc : ∀ A ⊆ S, ∀ B ⊆ T, cnt G A B / d ≤ β / 2 * (#A + #B) := by
    intro A hA B hB
    have h1 := sum_of_localNorm hβ hl (fun x => if x ∈ A then 1 else 0) fun y => if y ∈ B then 1 else 0
    have e1 : ∑ x ∈ S, ∑ y ∈ T, walkMatrix G d x y * (if x ∈ A then 1 else 0) * (if y ∈ B then 1 else 0) = cnt G A B / d := by
      rw [cnt_eq, ← sum_subset hA fun x _ hx => sum_eq_zero fun y _ => by simp [hx]]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_subset hB fun y _ hy => by simp [hy]]
      exact sum_congr rfl fun y hy => by rw [if_pos hx, if_pos hy]
    have e2 : ∀ {A S : Finset V}, A ⊆ S → ∑ x ∈ S, (if x ∈ A then (1 : ℝ) else 0) ^ 2 = #A := fun {A S} h => by
      simp [ite_pow, inter_eq_right.2 h]
    rw [e1, e2 hA, e2 hB] at h1
    exact (le_abs_self _).trans h1
  have b1 : ∑ x ∈ S, ∑ y ∈ T, ones E x y * (|f x| * |g y|) ≤ √(2 * ρ * (2 * #Arr * c)) * Q :=
    dense_norm E ρ0 Δ0 (fun A hA B hB => EA_dens hF inj (loc A hA B hB)) (fun x _ => (sum_sub_le E x T).trans (Erow2 x)) (fun y _ => (sum_sub_le' E y S).trans (Ecol2 y)) f g
  have b2 : ∑ x ∈ S, ∑ y ∈ T, ones (fun x y => E y x) x y * (|f x| * |g y|) ≤ √(2 * ρ * (2 * #Arr * c)) * Q :=
    dense_norm (fun x y => E y x) ρ0 Δ0 (fun A hA B hB => by
      have h1 := EA_dens (A := B) (B := A) hF inj (by rw [cnt_symm, add_comm]; exact loc A hA B hB)
      rw [sum_comm, add_comm (#B : ℝ)] at h1; exact h1)
      (fun x _ => (sum_sub_le' E x T).trans (Ecol2 x)) (fun y _ => (sum_sub_le E y S).trans (Erow2 y)) f g
  have Rr : ∀ x, ∑ y, ones R' x y ≤ 2 * rb := fun x => by
    by_cases hx : x ∈ I
    · rw [R'row ⟨x, hx⟩, rr, ttr]; linarith [(abs_le.1 (Erow x hx)).1]
    · rw [sum_eq_zero fun y _ => ones_not fun h => hx h.1]; positivity
  have Rc : ∀ y, ∑ x, ones R' x y ≤ 2 * rb := fun x => by
    by_cases hx : x ∈ J
    · rw [R'col ⟨x, hx⟩, kk, ttr]; linarith [(abs_le.1 (Ecol x hx)).1]
    · rw [sum_eq_zero fun y _ => ones_not fun h => hx h.2.1]; positivity
  have b3 := row_norm R' (S := S) (T := T) (fun x _ => (sum_sub_le R' x T).trans (Rr x)) (fun y _ => (sum_sub_le' R' y S).trans (Rc y)) f g
  have b4 := row_norm (fun x y => R' y x) (S := S) (T := T) (fun x _ => (sum_sub_le' R' x T).trans (Rc x)) (fun y _ => (sum_sub_le R' y S).trans (Rr y)) f g
  have b5 : ∑ x ∈ S, ∑ y ∈ T, ones (symG U Uanti).Adj x y * (|f x| * |g y|) ≤
      (∑ x ∈ S, ∑ y ∈ T, ones E x y * (|f x| * |g y|)) + (∑ x ∈ S, ∑ y ∈ T, ones (fun x y => E y x) x y * (|f x| * |g y|)) +
      (∑ x ∈ S, ∑ y ∈ T, ones R' x y * (|f x| * |g y|)) + ∑ x ∈ S, ∑ y ∈ T, ones (fun x y => R' y x) x y * (|f x| * |g y|) := by
    simp only [← sum_add_distrib, ← add_mul]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e1 : ones (fun x y => E y x) x y = ones E y x := rfl
    have e2 : ones (fun x y => R' y x) x y = ones R' y x := rfl
    have q1 := Usum x y
    have q2 := Usum y x
    rw [e1, e2]
    by_cases h : (symG U Uanti).Adj x y
    · rw [ones_of h]
      rcases h with h | h
      · rw [ones_of h] at q1; linarith [ones_nonneg E y x, ones_nonneg R' y x]
      · rw [ones_of h] at q2; linarith [ones_nonneg E x y, ones_nonneg R' x y]
    · rw [ones_not h]; linarith [ones_nonneg E y x, ones_nonneg R' y x, ones_nonneg E x y, ones_nonneg R' x y]
  linarith

end Decomp.Large
