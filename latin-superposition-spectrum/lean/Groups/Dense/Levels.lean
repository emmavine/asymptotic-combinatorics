module

public import Groups.Sparse.Signed
public import Groups.Dense.Transfer
public import Groups.Dense.Round

/-!
# All tables with `2^k` columns

From `K` to `K ⊕ K`: transfers between the two halves (values `Z - W`), transfers from the columns to copies (values `W`), and the
lists for each half of the copies. The copies become formal.
-/

@[expose] public section

namespace Groups.Lists

open Finset

lemma sum_ite_one {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, p i → p j → i = j) : ∑ i, (if p i then M else 0) ≤ M := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (univ.filter p).card ≤ 1 := card_le_one.2 fun a ha b hb => h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
  have : ((univ.filter p).card : ℝ) ≤ 1 := by exact_mod_cast this
  exact mul_le_of_le_one_left hM this

section Step

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- The columns and their copies. -/
abbrev Dbl (K : Type) := (K ⊕ K) ⊕ (K ⊕ K)

/-- The tables. -/
abbrev LT (K : Type) := K ⊕ ((K ⊕ K) ⊕ Bool)

/-- The half `b` of the copies. -/
def halfC (b : Bool) (y : K) : Dbl K := .inr (if b then .inl y else .inr y)

lemma halfC_inj (b : Bool) : Function.Injective (halfC (K := K) b) := by
  intro y y' h
  cases b
  · exact Sum.inr_injective (Sum.inr_injective h)
  · exact Sum.inl_injective (Sum.inr_injective h)

/-- The values. -/
def Lv (Z W : J × (K ⊕ K) → ℤ) : LT K → J × Dbl K → ℤ
  | .inl y, (i, .inl (.inl z)) => if z = y then Z (i, .inl y) - W (i, .inl y) else 0
  | .inl y, (i, .inl (.inr z)) => if z = y then -(Z (i, .inl y) - W (i, .inl y)) else 0
  | .inl _, (_, .inr _) => 0
  | .inr (.inl s), (i, .inl z) => if z = s then W (i, s) else 0
  | .inr (.inl s), (i, .inr z) => if z = s then -W (i, s) else 0
  | .inr (.inr _), (_, .inl _) => 0
  | .inr (.inr b), (i, .inr (.inl z)) => if b then W (i, .inl z) else 0
  | .inr (.inr b), (i, .inr (.inr z)) => if b then 0 else W (i, .inr z)

lemma Lv1 (Z W : J × (K ⊕ K) → ℤ) (y : K) :
    Lv Z W (.inl y) = trE (fun i => Z (i, .inl y) - W (i, .inl y)) (.inl (.inl y)) (.inl (.inr y)) := by
  funext p; obtain ⟨i, (z | z) | z⟩ := p <;> simp only [Lv, trE, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false] <;> (try split_ifs) <;> ring

lemma Lv2 (Z W : J × (K ⊕ K) → ℤ) (s : K ⊕ K) : Lv Z W (.inr (.inl s)) = trE (fun i => W (i, s)) (.inl s) (.inr s) := by
  funext p; obtain ⟨i, z | z⟩ := p <;> simp only [Lv, trE, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false] <;> (try split_ifs) <;> ring

/-- The relation between `Z` and `W`. -/
structure ZW (Z W : J × (K ⊕ K) → ℤ) : Prop where
  Z1 : ∀ p, Z p = -1 ∨ Z p = 0 ∨ Z p = 1
  W1 : ∀ p, W p = -1 ∨ W p = 0 ∨ W p = 1
  add : ∀ i y, W (i, .inl y) + W (i, .inr y) = Z (i, .inl y) + Z (i, .inr y)
  near : ∀ i y, Z (i, .inl y) - W (i, .inl y) = -1 ∨ Z (i, .inl y) - W (i, .inl y) = 0 ∨ Z (i, .inl y) - W (i, .inl y) = 1
  Zcol : ∀ s, ∑ i, Z (i, s) = 0
  Wcol : ∀ s, ∑ i, W (i, s) = 0
  Wrow1 : ∀ i, ∑ y, W (i, .inl y) = 0
  Wrow2 : ∀ i, ∑ y, W (i, .inr y) = 0

lemma exists_W {Z : J × (K ⊕ K) → ℤ} (h1 : ∀ p, Z p = -1 ∨ Z p = 0 ∨ Z p = 1) (h2 : ZeroMargins Z) : ∃ W, ZW Z W := by
  have two : ∀ i, 0 = ∑ y, Z (i, .inl y) + ∑ y, Z (i, .inr y) := fun i => by
    rw [← h2.1 i, Fintype.sum_sum_type]
  obtain ⟨A, a1, a2, a3⟩ := exists_half (fun i (y : K) => Z (i, .inl y) + Z (i, .inr y))
    (fun i => by rw [sum_add_distrib, ← two])
    (fun y => by rw [sum_add_distrib, h2.2, h2.2]; rfl)
  refine ⟨fun p => p.2.elim (fun y => A p.1 y) fun y => Z (p.1, .inl y) + Z (p.1, .inr y) - A p.1 y, h1, ?_, ?_, ?_, h2.2, ?_, ?_, ?_⟩
  · rintro ⟨i, y | y⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
      have b1 := h1 (i, .inl y) <;> have b2 := h1 (i, .inr y) <;> have b3 := a1 i y <;> omega
  · intro i y; dsimp only [Sum.elim_inl, Sum.elim_inr]; ring
  · intro i y
    dsimp only [Sum.elim_inl]
    have b1 := h1 (i, .inl y); have b2 := h1 (i, .inr y); have b3 := a1 i y
    omega
  · rintro (y | y) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · exact a3 y
    · rw [sum_sub_distrib, sum_add_distrib, h2.2, h2.2, a3]; rfl
  · exact a2
  · intro i
    dsimp only [Sum.elim_inr]
    rw [sum_sub_distrib, sum_add_distrib, ← two, a2]; rfl

lemma Lv_sum {Z W : J × (K ⊕ K) → ℤ} (h : ZW Z W) (i : J) :
    (∀ s, ∑ t, Lv Z W t (i, .inl s) = Z (i, s)) ∧ ∀ s, ∑ t, Lv Z W t (i, .inr s) = 0 := by
  constructor
  · rintro (z | z) <;> rw [Fintype.sum_sum_type, Fintype.sum_sum_type] <;>
      simp only [Lv, sum_ite_eq, mem_univ, if_true, sum_const_zero, add_zero]
    · ring
    · have := h.add i z; linarith
  · rintro (z | z) <;> rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] <;>
      simp only [Lv, sum_ite_eq, mem_univ, if_true, sum_const_zero, zero_add, Bool.false_eq_true, if_false, add_zero] <;> ring

/-- The columns of the half `b`. -/
def inH (b : Bool) : Dbl K → Bool
  | .inl _ => false
  | .inr (.inl _) => b
  | .inr (.inr _) => !b

lemma inH_half (b : Bool) (y : K) : inH b (halfC b y) = true := by cases b <;> rfl

/-- The places which may be used with the sign `ε`. -/
def Us (Z W : J × (K ⊕ K) → ℤ) (ε : ℤ) : LT K → J × Dbl K → Prop
  | .inr (.inr b), p => inH b p.2 = true ∧ Lv Z W (.inr (.inr b)) p ≠ -ε
  | .inl y, p => Lv Z W (.inl y) p = ε
  | .inr (.inl s), p => Lv Z W (.inr (.inl s)) p = ε

lemma Us_cross {Z W : J × (K ⊕ K) → ℤ} (h : ZW Z W) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p : J × Dbl K) (t t' : LT K) (ht : t ≠ t') :
    Us Z W ε t p → ¬Us Z W ε t' p := by
  obtain ⟨i, (z | z) | (z | z)⟩ := p
  all_goals
    have a1 := h.Z1 (i, .inl z)
    have a2 := h.Z1 (i, .inr z)
    have a3 := h.W1 (i, .inl z)
    have a4 := h.W1 (i, .inr z)
    have a5 := h.add i z
    rcases t with y | s | b <;> rcases t' with y' | s' | b' <;> (try cases b) <;> (try cases b') <;>
      simp only [Us, Lv, inH, Bool.not_true, Bool.not_false, Bool.false_eq_true, false_and, true_and, if_true, if_false,
        not_false_eq_true, IsEmpty.forall_iff, implies_true] <;>
      (try split_ifs) <;> (try subst_vars) <;> first
      | exact absurd rfl ht
      | (intro h1 h2; omega)

end Step

/-- In a clean list, a place used positively does not have the value `-1`, and conversely. -/
lemma Lst.Makes.strong {R K : Type} [DecidableEq R] [DecidableEq K] {L : Lst R K} {E : R × K → ℤ} {Zp Zn : R × K → Prop}
    (h : L.Makes E Zp Zn) : L.Makes E (fun p => Zp p ∧ E p ≠ -1) fun p => Zn p ∧ E p ≠ 1 := by
  obtain ⟨S, hS, hc, hs, hz⟩ := h
  refine ⟨S, hS, hc, hs, fun r hr i x => ?_⟩
  have hq := hs (.inl i, .inl x)
  rw [sum_congr rfl fun r hr => ent_pn (L.ok r (hS hr)) _, sum_sub_distrib, sum_boole, sum_boole] at hq
  change _ = E (i, x) at hq
  obtain ⟨c1, c2⟩ := hc (.inl i, .inl x)
  constructor <;> intro hp
  · have : 0 < (S.filter fun r => r.Pos (.inl i, .inl x)).card := card_pos.2 ⟨r, mem_filter.2 ⟨hr, hp⟩⟩
    exact ⟨(hz r hr i x).1 hp, by omega⟩
  · have : 0 < (S.filter fun r => r.Neg (.inl i, .inl x)).card := card_pos.2 ⟨r, mem_filter.2 ⟨hr, hp⟩⟩
    exact ⟨(hz r hr i x).2 hp, by omega⟩

lemma Lst.Makes.weak {R K : Type} [DecidableEq R] [DecidableEq K] {L : Lst R K} {E : R × K → ℤ} {Zp Zn Zp' Zn' : R × K → Prop}
    (h : L.Makes E Zp Zn) (h1 : ∀ p, Zp p → Zp' p) (h2 : ∀ p, Zn p → Zn' p) : L.Makes E Zp' Zn' := by
  obtain ⟨S, hS, hc, hs, hz⟩ := h
  exact ⟨S, hS, hc, hs, fun r hr i x => ⟨fun h => h1 _ ((hz r hr i x).1 h), fun h => h2 _ ((hz r hr i x).2 h)⟩⟩

/-- **All tables with `2^k` columns.** -/
theorem levels {J : Type} [Fintype J] [DecidableEq J] {C M : ℝ} (N : Net J C M) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (k : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K), Fintype.card K = 2 ^ k ∧ ∃ L : Lst J K,
      (∀ Z : J × K → ℤ, (∀ p, Z p = -1 ∨ Z p = 0 ∨ Z p = 1) → ZeroMargins Z → L.Makes Z (fun _ => True) fun _ => True) ∧
      L.Bd (3 * C) (fun _ => 2 * C) (fun _ => 3 * C * (k * 2 ^ k)) (fun _ => 2 * M) (3 * M + C) (3 * M * (k * 2 ^ k)) ∧
      L.Rf C := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, rfl, ⟨Empty, Empty, ∅, by simp⟩, fun Z _ hz => ?_, ?_, fun f => f.elim⟩
    · refine ⟨∅, empty_subset _, fun p => by simp, fun p => ?_, by simp⟩
      rw [sum_empty]
      obtain ⟨i | i, x | x⟩ := p
      · have := hz.1 i
        rw [Fintype.sum_unique] at this
        exact this.symm
      · exact x.elim
      · exact i.elim
      · exact i.elim
    · refine ⟨fun f => f.elim, fun _ f => f.elim, fun i x => ?_, fun i => ?_, fun f => f.elim, fun x => ?_, fun f => f.elim, ?_⟩ <;>
        simp [uses, rowUses, colUses] <;> positivity
  | succ k ih =>
    obtain ⟨K, _, _, hK, L, g1, g2, g3⟩ := ih
    refine ⟨K ⊕ K, inferInstance, inferInstance, by rw [Fintype.card_sum, hK]; ring, ?_⟩
    let Λ : LT K → Lst J (Dbl K) := fun t => match t with
      | .inl y => transfer N (.inl (.inl y)) (.inl (.inr y)) (by simp) (fun _ => True) fun _ => True
      | .inr (.inl s) => transfer N (.inl s) (.inr s) (by simp) (fun _ => True) fun _ => True
      | .inr (.inr b) => L.push id (halfC b) Function.injective_id (halfC_inj b)
    have q0 : (0 : ℝ) ≤ k * 2 ^ k := by positivity
    have cK : (Fintype.card K : ℝ) = 2 ^ k := by exact_mod_cast hK
    refine ⟨(Lst.glue Λ).hide, fun Z hZ hz => ?_, ?_, Lst.hide_rf (Lst.glue_rf ?_)⟩
    · obtain ⟨W, w⟩ := exists_W hZ hz
      have gz : ∀ t, (Λ t).Makes (Lv Z W t) (Us Z W 1 t) (Us Z W (-1) t) := by
        rintro (y | s | b)
        · have := transfer_gz N (c := (.inl (.inl y) : Dbl K)) (c' := .inl (.inr y)) (by simp)
            (Pp := fun _ => True) (Pn := fun _ => True) (fun i => w.near i y)
            (by rw [sum_sub_distrib, w.Zcol, w.Wcol]; rfl) (fun _ _ => trivial) fun _ _ => trivial
          rw [← Lv1] at this
          exact this
        · have := transfer_gz N (c := (.inl s : Dbl K)) (c' := .inr s) (by simp)
            (Pp := fun _ => True) (Pn := fun _ => True) (fun i => w.W1 (i, s)) (w.Wcol s) (fun _ _ => trivial) fun _ _ => trivial
          rw [← Lv2] at this
          exact this
        · have hv : ∀ i y, Lv Z W (.inr (.inr b)) (i, halfC b y) = W (i, if b then .inl y else .inr y) := by
            intro i y; cases b <;> rfl
          refine Lst.push_makes L _ _ _ _ _ _ (g1 (fun p => W (p.1, if b then .inl p.2 else .inr p.2)) (fun p => w.W1 _)
            ⟨fun i => ?_, fun y => w.Wcol (if b then .inl y else .inr y)⟩).strong (fun i y => hv i y) ?_ ?_ ?_
          · cases b
            exacts [w.Wrow2 i, w.Wrow1 i]
          · rintro ⟨i, z | (z | z)⟩ hp
            · rfl
            · cases b
              · rfl
              · exact absurd rfl (hp i z)
            · cases b
              · exact absurd rfl (hp i z)
              · rfl
          · rintro i y ⟨-, h1⟩
            exact ⟨inH_half b y, fun h => h1 ((hv i y).symm.trans h)⟩
          · rintro i y ⟨-, h1⟩
            exact ⟨inH_half b y, fun h => h1 ((hv i y).symm.trans (h.trans (by norm_num)))⟩
      have m := Lst.glue_makes' Λ gz fun p t t' ht => ⟨Us_cross w (Or.inl rfl) p t t' ht, Us_cross w (Or.inr rfl) p t t' ht⟩
      have m2 := Lst.hide_makes m fun i y => (Lv_sum w i).2 y
      have e : (fun p : J × (K ⊕ K) => ∑ t, Lv Z W t (p.1, .inl p.2)) = Z := funext fun p => (Lv_sum w p.1).1 p.2
      rw [e] at m2
      exact m2.weak (fun _ _ => trivial) fun _ _ => trivial
    · -- the bounds
      let υ : LT K → J × Dbl K → ℝ := fun t p => match t with
        | .inl y => if p.2 = .inl (.inl y) ∨ p.2 = .inl (.inr y) then C else 0
        | .inr (.inl s) => if p.2 = .inl s ∨ p.2 = .inr s then C else 0
        | .inr (.inr b) => if inH b p.2 = true then 2 * C else 0
      let ρ : LT K → J → ℝ := fun t _ => match t with
        | .inl _ => C
        | .inr (.inl _) => C
        | .inr (.inr _) => 3 * C * (k * 2 ^ k)
      let χ : LT K → Dbl K → ℝ := fun t x => match t with
        | .inl y => if x = .inl (.inl y) ∨ x = .inl (.inr y) then M else 0
        | .inr (.inl s) => if x = .inl s ∨ x = .inr s then M else 0
        | .inr (.inr b) => if inH b x = true then 2 * M else 0
      let ν : LT K → ℝ := fun t => match t with
        | .inl _ => M
        | .inr (.inl _) => M
        | .inr (.inr _) => 3 * M * (k * 2 ^ k)
      have each : ∀ t, (Λ t).Bd (3 * C) (υ t) (ρ t) (χ t) (3 * M + C) (ν t) := by
        rintro (y | s | b)
        · exact (transfer_bd N (c := (.inl (.inl y) : Dbl K)) (c' := .inl (.inr y)) (by simp) (Pp := fun _ => True)
            (Pn := fun _ => True) (show C ≤ 3 * M + C by linarith) M0).mono (by linarith) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl) le_rfl le_rfl
        · exact (transfer_bd N (c := (.inl s : Dbl K)) (c' := .inr s) (by simp) (Pp := fun _ => True)
            (Pn := fun _ => True) (show C ≤ 3 * M + C by linarith) M0).mono (by linarith) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl) le_rfl le_rfl
        · refine Lst.push_bd L _ _ _ _ g2 (by linarith) (fun i x => ?_) (fun p => ?_) (fun _ => le_rfl) (fun _ => ?_)
            (fun x => ?_) fun x => ?_
          · change 2 * C ≤ if inH b (halfC b x) = true then 2 * C else 0
            rw [if_pos (inH_half b x)]
          · change 0 ≤ if inH b p.2 = true then 2 * C else 0
            split_ifs <;> linarith
          · change 0 ≤ 3 * C * (k * 2 ^ k)
            positivity
          · change 2 * M ≤ if inH b (halfC b x) = true then 2 * M else 0
            rw [if_pos (inH_half b x)]
          · change 0 ≤ if inH b x = true then 2 * M else 0
            split_ifs <;> linarith
      -- a column occurs in at most one table of each kind
      have sums : ∀ (c : ℝ), 0 ≤ c → ∀ x : Dbl K,
          ∑ y : K, (if x = .inl (.inl y) ∨ x = .inl (.inr y) then c else 0) ≤ (if x.isLeft then c else 0) ∧
          ∑ s : K ⊕ K, (if x = .inl s ∨ x = .inr s then c else 0) ≤ c ∧
          ∑ b, (if inH b x = true then 2 * c else 0) = if x.isLeft then 0 else 2 * c := by
        intro c hc x
        refine ⟨?_, sum_ite_one _ hc ?_, ?_⟩
        · rcases x with x | x
          · refine sum_ite_one _ hc ?_
            rcases x with x | x <;> intro i j h1 h2 <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at h1 h2 <;>
              exact h1.symm.trans h2
          · simp
        · rcases x with x | x <;> intro i j h1 h2 <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at h1 h2 <;>
            exact h1.symm.trans h2
        · rcases x with x | (x | x) <;> simp [inH]
      have split : ∀ F : LT K → ℝ, ∑ t, F t = ∑ y, F (.inl y) + (∑ s, F (.inr (.inl s)) + ∑ b, F (.inr (.inr b))) := fun F => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have cnt : ∀ c : ℝ, 0 ≤ c → ∑ _y : K, c + (∑ _s : K ⊕ K, c + ∑ _b : Bool, 3 * c * (k * 2 ^ k)) ≤
          3 * c * (((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1)) := by
        intro c hc
        rw [sum_const, sum_const, sum_const, card_univ, card_univ, card_univ, Fintype.card_sum, Fintype.card_bool, nsmul_eq_mul,
          nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        rw [cK, pow_succ]
        have : 0 ≤ c * 2 ^ k := by positivity
        nlinarith
      have gb := Lst.glue_bd Λ (show 0 ≤ 3 * C by linarith) each
      have gb' := gb.mono le_rfl (fun _ => le_rfl) (ρ' := fun _ => 3 * C * (((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1)))
        (N' := 3 * M * (((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1))) (fun i => by rw [split]; exact cnt C C0) (fun _ => le_rfl) le_rfl
        (by rw [split]; exact cnt M M0)
      refine Lst.hide_bd gb' (by linarith) (by linarith) (by linarith) (by positivity) (by linarith) (by linarith) ?_ ?_ ?_ ?_
      · intro i x
        rw [split]
        obtain ⟨h1, h2, h3⟩ := sums C C0 (.inl x)
        have := add_le_add h1 (add_le_add h2 h3.le)
        refine this.trans ?_
        simp only [Sum.isLeft_inl, if_true]; linarith
      · intro i x
        rw [split]
        obtain ⟨h1, h2, h3⟩ := sums C C0 (.inr x)
        have := add_le_add h1 (add_le_add h2 h3.le)
        refine this.trans ?_
        simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false]; linarith
      · intro x
        rw [split]
        obtain ⟨h1, h2, h3⟩ := sums M M0 (.inl x)
        have := add_le_add h1 (add_le_add h2 h3.le)
        refine this.trans ?_
        simp only [Sum.isLeft_inl, if_true]; linarith
      · intro x
        rw [split]
        obtain ⟨h1, h2, h3⟩ := sums M M0 (.inr x)
        have := add_le_add h1 (add_le_add h2 h3.le)
        refine this.trans ?_
        simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false]; linarith
    · rintro (y | s | b)
      exacts [transfer_rf N _, transfer_rf N _, Lst.push_rf g3 _ _ _ _]

end Groups.Lists
