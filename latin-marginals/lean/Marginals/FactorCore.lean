module

public import Marginals.FactorPairing
public import Marginals.Duality

@[expose] public section

/-!
# One-factorizations of `K_N`, `4 ∣ N`: the gain of independent switches

A one-factorization of `K_{N/2}` (round robin) is doubled: every edge becomes a `K_{2,2}`, split into
two matchings whose colours can be exchanged independently (`ε`); the pairs of twins form the last
colour class.  Vertices and colours get independent uniform names.
-/

namespace Marginals
open Finset

/-! ## Round robin -/

section robin
variable {r : ℕ}

/-- Round robin colouring of the complete graph on `ZMod r ∪ {∞}`, `r` odd. -/
def robin : Option (ZMod r) → Option (ZMod r) → ZMod r
  | some x, some y => x + y
  | some x, none => x + x
  | none, some y => y + y
  | none, none => 0

theorem robin_comm (a b : Option (ZMod r)) : robin a b = robin b a := by
  cases a <;> cases b <;> simp [robin, add_comm]

theorem add_self_inj (hr : Odd r) {x y : ZMod r} (h : x + x = y + y) : x = y := by
  obtain ⟨k, hk⟩ := hr
  have h2 : (2 : ZMod r) * (k + 1 : ℕ) = 1 := by
    have : ((2 * (k + 1) : ℕ) : ZMod r) = ((r + 1 : ℕ) : ZMod r) := by congr 1; omega
    simpa using this
  have : (2 : ZMod r) * (k + 1 : ℕ) * x = 2 * (k + 1 : ℕ) * y := by
    calc _ = ((k + 1 : ℕ) : ZMod r) * (x + x) := by ring
      _ = ((k + 1 : ℕ) : ZMod r) * (y + y) := by rw [h]
      _ = _ := by ring
  rwa [h2, one_mul, one_mul] at this

theorem robin_inj (hr : Odd r) {a b b' : Option (ZMod r)} (h1 : b ≠ a) (h2 : b' ≠ a)
    (h : robin a b = robin a b') : b = b' := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases b' with _ | y' <;>
    simp only [robin, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true,
      Option.some.injEq] at h1 h2 h ⊢
  · exact add_self_inj hr h
  · exact h2 (add_left_cancel h).symm
  · exact h1 (add_left_cancel h)
  · exact add_left_cancel h

end robin

/-! ## The switchable colouring -/

section colouring
variable {r N : ℕ}

/-- Vertices of the doubled graph. -/
abbrev Dbl (r : ℕ) := Option (ZMod r) × Bool

/-- Colours of the doubled graph; `none` is the colour of the twins. -/
abbrev DCol (r : ℕ) := Option (ZMod r × Bool)

/-- The doubled colouring: the colours on the `K_{2,2}` above `a b` are exchanged if `ε a b`. -/
def baseCol (ε : Option (ZMod r) → Option (ZMod r) → Bool) (p q : Dbl r) : DCol r :=
  if p.1 = q.1 then none else some (robin p.1 q.1, xor (xor p.2 q.2) (ε p.1 q.1))

theorem baseCol_comm {ε : Option (ZMod r) → Option (ZMod r) → Bool} (hε : ∀ a b, ε a b = ε b a)
    (p q : Dbl r) : baseCol ε p q = baseCol ε q p := by
  unfold baseCol
  rw [robin_comm p.1 q.1, hε p.1 q.1, Bool.xor_comm p.2 q.2]
  simp only [eq_comm]

theorem baseCol_inj (hr : Odd r) (ε : Option (ZMod r) → Option (ZMod r) → Bool) {p q q' : Dbl r}
    (h1 : q ≠ p) (h2 : q' ≠ p) (h : baseCol ε p q = baseCol ε p q') : q = q' := by
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  obtain ⟨b', t'⟩ := q'
  unfold baseCol at h
  by_cases e1 : a = b <;> by_cases e2 : a = b'
  · subst e1; subst e2
    simp only [ne_eq, Prod.mk.injEq, true_and] at h1 h2 ⊢
    cases s <;> cases t <;> cases t' <;> simp_all
  · simp [e1, e2] at h
    subst e1; simp [e2] at h
  · simp [e1, e2] at h
    exact absurd (e2.trans h) e1
  · simp only [e1, e2, if_false, Option.some.injEq, Prod.mk.injEq] at h
    have hb : b = b' := robin_inj hr (Ne.symm e1) (Ne.symm e2) h.1
    subst hb
    simpa using h.2

/-- The doubled colouring with new names for vertices and colours. -/
def col (α : Dbl r ≃ Fin N) (γ : DCol r ≃ Fin (N - 1))
    (ε : Option (ZMod r) → Option (ZMod r) → Bool) (x y : Fin N) : Fin (N - 1) :=
  γ (baseCol ε (α.symm x) (α.symm y))

/-- Proper colourings of `K_N`, as symmetric functions of two vertices. -/
def IsProperPair {N : ℕ} (K : Fin N → Fin N → Fin (N - 1)) : Prop :=
  (∀ x y, K x y = K y x) ∧ ∀ x y y', y ≠ x → y' ≠ x → K x y = K x y' → y = y'

theorem col_proper (hr : Odd r) (α : Dbl r ≃ Fin N) (γ : DCol r ≃ Fin (N - 1))
    {ε : Option (ZMod r) → Option (ZMod r) → Bool} (hε : ∀ a b, ε a b = ε b a) :
    IsProperPair (col α γ ε) := by
  refine ⟨fun x y => by simp only [col]; rw [baseCol_comm hε], fun x y y' h1 h2 h => ?_⟩
  exact α.symm.injective (baseCol_inj hr ε (α.symm.injective.ne h1) (α.symm.injective.ne h2)
    (γ.injective h))

variable [NeZero r]

/-- With the best choice of the switches, the value of `l` on the renamed colouring is the mean over
the switches plus half the sum of the absolute differences. -/
theorem exists_switch_col {l : Fin N → Fin N → Fin (N - 1) → ℝ}
    (hs : ∀ x y c, l x y c = l y x c) (α : Dbl r ≃ Fin N) (γ : DCol r ≃ Fin (N - 1)) :
    ∃ ε : Option (ZMod r) → Option (ZMod r) → Bool, (∀ a b, ε a b = ε b a) ∧
      ∑ x, ∑ y, l x y (col α γ ε x y) = ∑ a, ∑ b,
        if a = b then ∑ s, ∑ t, l (α (a, s)) (α (a, t)) (γ none) else
        ((∑ s, ∑ t, ∑ e, l (α (a, s)) (α (b, t)) (γ (some (robin a b, e)))) / 2 +
          |quad l (α (a, false)) (α (b, false)) (α (a, true)) (α (b, true))
            (γ (some (robin a b, false))) (γ (some (robin a b, true)))| / 2) := by
  let T : Option (ZMod r) → Option (ZMod r) → Bool → ℝ := fun a b e =>
    ∑ s, ∑ t, l (α (a, s)) (α (b, t)) (γ (some (robin a b, xor (xor s t) e)))
  have hT : ∀ a b e, T a b e = T b a e := by
    intro a b e
    simp only [T]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    rw [hs, robin_comm a b, Bool.xor_comm s t]
  refine ⟨fun a b => decide (T a b false < T a b true), fun a b => by simp only [hT a b], ?_⟩
  rw [← Equiv.sum_comp α, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  calc _ = ∑ s, ∑ b, ∑ t, l (α (a, s)) (α (b, t)) (γ (baseCol
        (fun a b => decide (T a b false < T a b true)) (a, s) (b, t))) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← Equiv.sum_comp α, Fintype.sum_prod_type]
        simp [col]
    _ = ∑ b, ∑ s, ∑ t, l (α (a, s)) (α (b, t)) (γ (baseCol
        (fun a b => decide (T a b false < T a b true)) (a, s) (b, t))) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun b _ => ?_
        by_cases hab : a = b
        · subst hab; simp [baseCol]
        rw [if_neg hab]
        simp only [baseCol, hab, if_false]
        have hsum : ∑ s, ∑ t, ∑ e, l (α (a, s)) (α (b, t)) (γ (some (robin a b, e))) =
            T a b false + T a b true := by
          simp only [T, Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_true,
            Bool.not_false, Bool.false_xor, Bool.true_xor]
          ring
        have hd : quad l (α (a, false)) (α (b, false)) (α (a, true)) (α (b, true))
            (γ (some (robin a b, false))) (γ (some (robin a b, true))) =
            T a b false - T a b true := by
          simp only [T, quad, Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_true,
            Bool.not_false, Bool.false_xor, Bool.true_xor, hs (α (b, _)) (α (a, _))]
          ring
        rw [hsum, hd]
        change T a b (decide (T a b false < T a b true)) = _
        by_cases h : T a b false < T a b true
        · rw [abs_of_neg (by linarith)]; simp only [h, decide_true]; ring
        · rw [abs_of_nonneg (by linarith)]; simp only [h, decide_false]; ring

/-- The support function of the one-factorizations, near the centre (sums over ordered pairs). -/
theorem exists_col_ge (hr : Odd r) (hN : N = 2 * (r + 1)) {l G : Fin N → Fin N → Fin (N - 1) → ℝ}
    (hs : ∀ x y c, l x y c = l y x c) (h0 : ∀ x c, l x x c = 0)
    (Gs : ∀ x y c, G x y c = G y x c) (G0 : ∀ x c, G x x c = 0)
    (Ge : ∀ x y, ∑ c, G x y c = 0) (Gv : ∀ x c, ∑ y, G x y c = 0)
    (hG : ∀ x y c, |G x y c| ≤ 1 / (8 * ((N : ℝ) - 3))) :
    ∃ K : Fin N → Fin N → Fin (N - 1), IsProperPair K ∧
      (∑ x, ∑ y, ∑ c, l x y c) / ((N : ℝ) - 1) + ∑ x, ∑ y, ∑ c, G x y c * l x y c ≤
      ∑ x, ∑ y, l x y (K x y) := by
  classical
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hcI : Fintype.card (Dbl r) = N := by simp [ZMod.card, hN, mul_comm]
  have hcC : Fintype.card (DCol r) = N - 1 := by simp [ZMod.card, hN]; omega
  have : Nonempty (Dbl r ≃ Fin N) := ⟨Fintype.equivOfCardEq (by simpa using hcI)⟩
  have : Nonempty (DCol r ≃ Fin (N - 1)) := ⟨Fintype.equivOfCardEq (by simpa using hcC)⟩
  choose ε hε hval using exists_switch_col (r := r) hs
  set M : ℝ := (Fintype.card (Dbl r ≃ Fin N) : ℝ) with hM
  set M' : ℝ := (Fintype.card (DCol r ≃ Fin (N - 1)) : ℝ) with hM'
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hMpos' : 0 < M' := by rw [hM']; exact_mod_cast Fintype.card_pos
  have hN4 : 4 ≤ N := by omega
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hc1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
  have hrN : (r : ℝ) + 1 = N / 2 := by rw [hN]; push_cast; ring
  set t : ℝ := ∑ x, ∑ y, ∑ c, l x y c
  set g : ℝ := ∑ x, ∑ y, ∑ c, G x y c * l x y c
  have p1 : (0 : ℝ) < N := by linarith
  have p2 : (0 : ℝ) < N - 1 := by linarith
  have p3 : (0 : ℝ) < N - 2 := by linarith
  have p4 : (0 : ℝ) < N - 3 := by linarith
  have hpair := pair_le_quadSum hs h0 Gs G0 Ge Gv hG
  rw [Fintype.card_fin, Fintype.card_fin, hc1] at hpair
  -- averages of one entry
  set E : ℝ := M * M' * t / (N * (N - 1) * (N - 1)) with hE
  have hed : ∀ (p q : Dbl r) (z : DCol r), p ≠ q →
      ∑ α : Dbl r ≃ Fin N, ∑ γ : DCol r ≃ Fin (N - 1), l (α p) (α q) (γ z) = E := by
    intro p q z hpq
    have := avg_edge h0 hpq z
    rw [hcI, hcC, hc1] at this
    rw [hE, eq_div_iff (by positivity), ← this]; ring
  have hed0 : ∀ (p : Dbl r) (z : DCol r),
      ∑ α : Dbl r ≃ Fin N, ∑ γ : DCol r ≃ Fin (N - 1), l (α p) (α p) (γ z) = 0 := by
    intro p z; simp [h0]
  -- averages of one switch
  set Q : ℝ := M * M' * quadSum l /
    ((N * (N - 1) * (N - 2) * (N - 3)) * ((N - 1) * (N - 2))) with hQ
  have hdf : ((N.descFactorial 4 : ℕ) : ℝ) = N * (N - 1) * (N - 2) * (N - 3) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN4
    have : (k + 4).descFactorial 4 = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
      simp [Nat.descFactorial]; ring
    rw [this]; push_cast; ring
  have hqu : ∀ {a b x y : Dbl r} {z z' : DCol r}, Distinct4 a b x y → z ≠ z' →
      ∑ α : Dbl r ≃ Fin N, ∑ γ : DCol r ≃ Fin (N - 1),
        |quad l (α a) (α b) (α x) (α y) (γ z) (γ z')| = Q := by
    intro a b x y z z' h hz
    have := avg_quad l h hz
    rw [hcI, hcC, hc1, hdf] at this
    rw [hQ, eq_div_iff (by positivity), ← this]; ring
  -- the total over all names
  have htot : ∑ ω : (Dbl r ≃ Fin N) × (DCol r ≃ Fin (N - 1)),
      ∑ x, ∑ y, l x y (col ω.1 ω.2 (ε ω.1 ω.2) x y) =
      N * (N - 1) * E + N * (N - 2) / 8 * Q := by
    simp only [Fintype.sum_prod_type, hval]
    have sw : ∀ F : (Dbl r ≃ Fin N) → (DCol r ≃ Fin (N - 1)) →
        Option (ZMod r) → Option (ZMod r) → ℝ,
        ∑ α, ∑ γ, ∑ a, ∑ b, F α γ a b = ∑ a, ∑ b, ∑ α, ∑ γ, F α γ a b := by
      intro F
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
        fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        fun _ => rfl
    rw [sw]
    have hterm : ∀ a b : Option (ZMod r), ∑ α : Dbl r ≃ Fin N, ∑ γ : DCol r ≃ Fin (N - 1),
        (if a = b then ∑ s, ∑ t, l (α (a, s)) (α (a, t)) (γ none) else
        ((∑ s, ∑ t, ∑ e, l (α (a, s)) (α (b, t)) (γ (some (robin a b, e)))) / 2 +
          |quad l (α (a, false)) (α (b, false)) (α (a, true)) (α (b, true))
            (γ (some (robin a b, false))) (γ (some (robin a b, true)))| / 2)) =
        (4 * E + Q / 2) - (if a = b then 2 * E + Q / 2 else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp only [if_true, sum_add_distrib, Fintype.sum_bool, hed0]
        rw [hed _ _ _ (by simp), hed _ _ _ (by simp)]
        ring
      · simp only [if_neg hab, sum_add_distrib, ← sum_div, Fintype.sum_bool]
        rw [hed _ _ _ (by simp [hab]), hed _ _ _ (by simp [hab]), hed _ _ _ (by simp [hab]),
          hed _ _ _ (by simp [hab]), hed _ _ _ (by simp [hab]), hed _ _ _ (by simp [hab]),
          hed _ _ _ (by simp [hab]), hed _ _ _ (by simp [hab]),
          hqu (by simp [Distinct4, hab, Ne.symm hab]) (by simp)]
        ring
    simp only [hterm, sum_sub_distrib, sum_const, card_univ, sum_ite_eq, mem_univ, if_true,
      nsmul_eq_mul, Fintype.card_option, ZMod.card]
    push_cast
    rw [hrN]
    ring
  obtain ⟨ω, hω⟩ := exists_ge_of_mean (fun ω : (Dbl r ≃ Fin N) × (DCol r ≃ Fin (N - 1)) =>
      ∑ x, ∑ y, l x y (col ω.1 ω.2 (ε ω.1 ω.2) x y)) (t / (N - 1) + g) (by
    rw [htot]
    simp only [Fintype.card_prod, Nat.cast_mul, ← hM, ← hM']
    have hg : g ≤ quadSum l / (8 * (N - 3) * ((N - 1) * ((N - 1) * (N - 2)))) := by
      rw [le_div_iff₀ (by positivity)]
      calc g * (8 * (N - 3) * ((N - 1) * ((N - 1) * (N - 2))))
          = ((N - 1) * ((N - 1) * (N - 2)) * g) * (8 * (N - 3)) := by ring
        _ ≤ (1 / (8 * (N - 3)) * quadSum l) * (8 * (N - 3)) := by gcongr
        _ = _ := by field_simp
    calc M * M' * (t / (N - 1) + g)
        ≤ M * M' * (t / (N - 1) + quadSum l / (8 * (N - 3) * ((N - 1) * ((N - 1) * (N - 2))))) := by
          gcongr
      _ = _ := by rw [hE, hQ]; field_simp)
  exact ⟨_, col_proper hr _ _ (hε _ _), hω⟩

end colouring

end Marginals
