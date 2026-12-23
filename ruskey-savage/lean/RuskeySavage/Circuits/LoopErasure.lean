module

public import Mathlib

@[expose] public section

/-!
# Walks of a substochastic matrix and loop erasure

The loop erasure is encoded without lists of walks:
`coef A u S c t` is the weight of the walks of `S` closing at `u` whose loop erasure is `c` and whose erased
length is `t`; it is defined by convolution. The only combinatorial input is the last-exit identity `lastExit`.
-/

set_option linter.unusedSectionVars false

namespace Combined.Circuits

open Finset Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Nonnegative entries and row sums at most one. -/
structure Sub (A : Matrix α α ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y ≤ 1

/-- Restriction to the rows and columns of `S` (zero elsewhere). -/
def res (A : Matrix α α ℝ) (S : Finset α) : Matrix α α ℝ :=
  Matrix.of fun x y => if x ∈ S ∧ y ∈ S then A x y else 0

lemma res_apply (A : Matrix α α ℝ) (S : Finset α) (x y : α) :
    res A S x y = if x ∈ S ∧ y ∈ S then A x y else 0 := rfl

lemma res_univ (A : Matrix α α ℝ) : res A univ = A := by
  ext x y; simp [res_apply]

lemma pow_succ_apply (A : Matrix α α ℝ) (n : ℕ) (x w : α) :
    (A ^ (n + 1)) x w = ∑ y, A x y * (A ^ n) y w := by
  rw [pow_succ', Matrix.mul_apply]

lemma pow_add_apply (A : Matrix α α ℝ) (m n : ℕ) (x w : α) :
    (A ^ (m + n)) x w = ∑ y, (A ^ m) x y * (A ^ n) y w := by
  rw [pow_add, Matrix.mul_apply]

variable {A : Matrix α α ℝ}

lemma Sub.res (h : Sub A) (S : Finset α) : Sub (res A S) := by
  refine ⟨fun x y => ?_, fun x => le_trans (sum_le_sum fun y _ => ?_) (h.row x)⟩
  · rw [res_apply]; split_ifs <;> [exact h.nonneg x y; exact le_rfl]
  · rw [res_apply]; split_ifs <;> [exact le_rfl; exact h.nonneg x y]

lemma res_mono (h : Sub A) {S T : Finset α} (hST : S ⊆ T) (x y : α) : res A S x y ≤ res A T x y := by
  rw [res_apply, res_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨hST h1.1, hST h1.2⟩ h2
  · exact h.nonneg x y
  · exact le_rfl

lemma res_le (h : Sub A) (S : Finset α) (x y : α) : res A S x y ≤ A x y := by
  have := res_mono h (subset_univ S) x y
  rwa [res_univ] at this

lemma pow_nonneg' (h : ∀ x y, 0 ≤ A x y) (n : ℕ) (x y : α) : 0 ≤ (A ^ n) x y := by
  induction n generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ_apply]
    exact sum_nonneg fun w _ => mul_nonneg (h x w) (ih w)

lemma Sub.pow (h : Sub A) (n : ℕ) : Sub (A ^ n) := by
  refine ⟨pow_nonneg' h.nonneg n, ?_⟩
  induction n with
  | zero => intro x; simp [Matrix.one_apply]
  | succ n ih =>
    intro x
    simp only [pow_succ_apply]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun y _ => ?_) (h.row x)
    rw [← mul_sum]
    exact mul_le_of_le_one_right (h.nonneg x y) (ih y)

lemma Sub.le_one (h : Sub A) (x y : α) : A x y ≤ 1 :=
  (single_le_sum (fun w _ => h.nonneg x w) (mem_univ y)).trans (h.row x)

lemma pow_mono {B : Matrix α α ℝ} (h0 : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) (n : ℕ)
    (x y : α) : (A ^ n) x y ≤ (B ^ n) x y := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ_apply, pow_succ_apply]
    exact sum_le_sum fun w _ => mul_le_mul (hAB x w) (ih w) (pow_nonneg' h0 n w y)
      ((h0 x w).trans (hAB x w))

/-! ## Last exit -/

/-- Weight of leaving `v` for the last time and then reaching `w` in `m` steps in all. -/
def exitW (A : Matrix α α ℝ) (S : Finset α) (v w : α) : ℕ → ℝ
  | 0 => if w = v then 1 else 0
  | m + 1 => ∑ y ∈ S.erase v, A v y * (res A (S.erase v) ^ m) y w

/-- **Last-exit identity.** -/
theorem lastExit (A : Matrix α α ℝ) {S : Finset α} {v w : α} (n : ℕ) (x : α) (hx : x ∈ S) :
    (res A S ^ n) x w = (if x ∈ S.erase v then (res A (S.erase v) ^ n) x w else 0) +
      ∑ j ∈ range (n + 1), (res A S ^ j) x v * exitW A S v w (n - j) := by
  have hstep : ∀ (T : Finset α) (m : ℕ) (x : α), x ∈ T →
      (res A T ^ (m + 1)) x w = ∑ y ∈ T, A x y * (res A T ^ m) y w := by
    intro T m x hx
    rw [pow_succ_apply, ← sum_subset (subset_univ T)]
    · exact sum_congr rfl fun y hy => by rw [res_apply, if_pos ⟨hx, hy⟩]
    · intro y _ hy
      rw [res_apply, if_neg (fun h => hy h.2), zero_mul]
  induction n generalizing x with
  | zero =>
    by_cases hxv : x = v
    · subst hxv; simp [exitW, Matrix.one_apply, eq_comm]
    · simp [hx, hxv, Matrix.one_apply, mem_erase]
  | succ n ih =>
    have hsum : ∑ j ∈ range (n + 1 + 1), (res A S ^ j) x v * exitW A S v w (n + 1 - j) =
        (∑ y ∈ S, A x y * ∑ j ∈ range (n + 1), (res A S ^ j) y v * exitW A S v w (n - j)) +
          (if x = v then exitW A S v w (n + 1) else 0) := by
      rw [sum_range_succ']
      congr 1
      · simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have : (res A S ^ (j + 1)) x v = ∑ y ∈ S, A x y * (res A S ^ j) y v := by
          rw [pow_succ_apply, ← sum_subset (subset_univ S)]
          · exact sum_congr rfl fun y hy => by rw [res_apply, if_pos ⟨hx, hy⟩]
          · intro y _ hy
            rw [res_apply, if_neg (fun h => hy h.2), zero_mul]
        rw [this, sum_mul, Nat.succ_sub_succ]
        exact sum_congr rfl fun y _ => by ring
      · rw [pow_zero, Matrix.one_apply, Nat.sub_zero]
        split_ifs <;> ring
    have hQ : ∑ y ∈ S, A x y * (if y ∈ S.erase v then (res A (S.erase v) ^ n) y w else 0) =
        ∑ y ∈ S.erase v, A x y * (res A (S.erase v) ^ n) y w := by
      simp only [mul_ite, mul_zero]
      rw [sum_ite_mem, inter_eq_right.2 (erase_subset _ _)]
    rw [hstep S n x hx, sum_congr rfl fun y hy => by rw [ih y hy, mul_add], sum_add_distrib, hQ, hsum]
    by_cases hxv : x = v
    · subst hxv
      rw [if_neg (by simp), if_pos rfl]
      simp only [exitW]
      ring
    · rw [if_neg hxv, if_pos (mem_erase.2 ⟨hxv, hx⟩), hstep (S.erase v) n x (mem_erase.2 ⟨hxv, hx⟩)]
      ring

/-! ## Simple paths -/

/-- Simple paths of `S` starting at `v`. -/
def paths (S : Finset α) (v : α) : Finset (List α) :=
  if _h : v ∈ S then
    insert [v] ((S.erase v).biUnion fun y => (paths (S.erase v) y).image (v :: ·))
  else ∅
termination_by S.card
decreasing_by exact card_erase_lt_of_mem _h

lemma mem_paths {c : List α} : ∀ {S : Finset α} {v : α},
    c ∈ paths S v ↔ c.head? = some v ∧ c.Nodup ∧ ∀ x ∈ c, x ∈ S := by
  induction c with
  | nil =>
    intro S v
    rw [paths]
    split_ifs <;> simp
  | cons a c ih =>
    intro S v
    rw [paths]
    split_ifs with hv
    · simp only [mem_insert, mem_biUnion, mem_image, List.cons.injEq, List.head?_cons,
        Option.some.injEq, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨y, hy, c', hc', rfl, rfl⟩)
        · simp [hv]
        · obtain ⟨-, h2, h3⟩ := ih.1 hc'
          exact ⟨rfl, ⟨fun h => by simpa using h3 _ h, h2⟩, hv,
            fun x hx => mem_of_mem_erase (h3 x hx)⟩
      · rintro ⟨rfl, ⟨h1, h2⟩, -, h3⟩
        cases c with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons b c =>
          have hb : b ∈ S.erase a := mem_erase.2
            ⟨fun h => h1 (by simp [h]), h3 b List.mem_cons_self⟩
          refine Or.inr ⟨b, hb, b :: c, ih.2 ⟨rfl, h2, fun x hx => ?_⟩, rfl, rfl⟩
          exact mem_erase.2 ⟨fun h => h1 (h ▸ hx), h3 x hx⟩
    · simp only [notMem_empty, false_iff, List.head?_cons, Option.some.injEq, not_and]
      rintro rfl - h
      exact hv (h a List.mem_cons_self)

lemma sum_paths {S : Finset α} {v : α} (hv : v ∈ S) (f : List α → ℝ) :
    ∑ c ∈ paths S v, f c = f [v] + ∑ y ∈ S.erase v, ∑ c ∈ paths (S.erase v) y, f (v :: c) := by
  rw [paths, dif_pos hv, sum_insert, sum_biUnion]
  · congr 1
    exact sum_congr rfl fun y _ => sum_image fun a _ b _ h => by simpa using h
  · intro y _ y' _ hyy'
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
    obtain ⟨b, hb, hab⟩ := mem_image.1 hc'
    obtain rfl : b = a := by simpa using hab
    have h1 := (mem_paths.1 ha).1
    have h2 := (mem_paths.1 hb).1
    exact hyy' (Option.some.inj (h1.symm.trans h2))
  · simp only [mem_biUnion, mem_image, List.cons.injEq, true_and, exists_eq_right, not_exists,
      not_and]
    intro y _ h
    have := (mem_paths.1 h).1
    simp at this

/-! ## Loop erasure -/

/-- Weight of the walks in `S`, closing at `u`, with loop erasure `c` and erased length `t`. -/
def coef (A : Matrix α α ℝ) (u : α) : List α → Finset α → ℕ → ℝ
  | [], _, _ => 0
  | [v], S, t => (res A S ^ t) v v * A v u
  | v :: y :: c, S, t => ∑ j ∈ range (t + 1),
      (res A S ^ j) v v * A v y * coef A u (y :: c) (S.erase v) (t - j)

/-- Weight of the walks of `n` steps from `v` to `u` that stay in `S` before their last step. -/
def hit (A : Matrix α α ℝ) (S : Finset α) (u v : α) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∑ w ∈ S, (res A S ^ n) v w * A w u

lemma coef_nonneg (h : Sub A) (u : α) (c : List α) (S : Finset α) (t : ℕ) : 0 ≤ coef A u c S t := by
  induction c generalizing S t with
  | nil => exact le_rfl
  | cons v c ih =>
    cases c with
    | nil => exact mul_nonneg (pow_nonneg' (h.res S).nonneg _ _ _) (h.nonneg _ _)
    | cons y c =>
      exact sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (pow_nonneg' (h.res S).nonneg _ _ _) (h.nonneg _ _)) (ih _ _)

lemma coef_mono (h : Sub A) (u : α) (c : List α) {S T : Finset α} (hST : S ⊆ T) (t : ℕ) :
    coef A u c S t ≤ coef A u c T t := by
  induction c generalizing S T t with
  | nil => exact le_rfl
  | cons v c ih =>
    have hp : ∀ j, (res A S ^ j) v v ≤ (res A T ^ j) v v := fun j =>
      pow_mono (h.res S).nonneg (res_mono h hST) j v v
    cases c with
    | nil => exact mul_le_mul_of_nonneg_right (hp t) (h.nonneg _ _)
    | cons y c =>
      refine sum_le_sum fun j _ => mul_le_mul (mul_le_mul_of_nonneg_right (hp j) (h.nonneg _ _))
        (ih (erase_subset_erase v hST) _) (coef_nonneg h _ _ _ _)
        (mul_nonneg (pow_nonneg' (h.res T).nonneg _ _ _) (h.nonneg _ _))

lemma hit_le (h : Sub A) (S : Finset α) (u v : α) {n : ℕ} (hn : 1 ≤ n) :
    hit A S u v n ≤ (A ^ n) v u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hit, pow_add_apply, pow_one]
  refine (sum_le_sum fun w _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ =>
      mul_nonneg (pow_nonneg' h.nonneg _ _ _) (h.nonneg _ _))
  exact mul_le_mul_of_nonneg_right (pow_mono (h.res S).nonneg (res_le h S) _ _ _) (h.nonneg _ _)

lemma hit_nonneg (h : Sub A) (S : Finset α) (u v : α) (n : ℕ) : 0 ≤ hit A S u v n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact sum_nonneg fun w _ => mul_nonneg (pow_nonneg' (h.res S).nonneg _ _ _) (h.nonneg _ _)

/-- Weight of the last excursion out of `v`. -/
def lastW (A : Matrix α α ℝ) (S : Finset α) (u v : α) (m : ℕ) : ℝ :=
  (if m = 1 then A v u else 0) + ∑ y ∈ S.erase v, A v y * hit A (S.erase v) u y (m - 1)

lemma hit_lastExit {S : Finset α} {v : α} (hv : v ∈ S) (u : α) (n : ℕ) :
    hit A S u v n = ∑ j ∈ range n, (res A S ^ j) v v * lastW A S u v (n - j) := by
  cases n with
  | zero => rfl
  | succ n =>
    have hE : ∀ m, ∑ w ∈ S, exitW A S v w m * A w u = lastW A S u v (m + 1) := by
      intro m
      cases m with
      | zero =>
        simp [exitW, lastW, hit, ite_mul, hv]
      | succ k =>
        simp only [exitW, lastW, Nat.add_sub_cancel, hit, sum_mul, mul_sum]
        rw [if_neg (by omega), zero_add, sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_erase_add S _ hv]
        have h0 : (res A (S.erase v) ^ k) y v = 0 := by
          cases k with
          | zero => rw [pow_zero, Matrix.one_apply_ne (ne_of_mem_erase hy)]
          | succ k =>
            rw [pow_succ, Matrix.mul_apply]
            exact sum_eq_zero fun x _ => by
              rw [res_apply (y := v), if_neg (by simp), mul_zero]
        rw [h0, mul_zero, zero_mul, add_zero]
        exact sum_congr rfl fun w _ => by ring
    rw [hit, sum_congr rfl fun w _ => by
      rw [lastExit A n v hv (v := v) (w := w), if_neg (by simp), zero_add, sum_mul], sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa using Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show n + 1 - j = n - j + 1 by omega, ← hE, mul_sum]
    exact sum_congr rfl fun w _ => by ring

/-- Truncated convolution. -/
lemma conv_shift (f g : ℕ → ℝ) (L n : ℕ) :
    (if L + 1 ≤ n then ∑ j ∈ range (n - (L + 1) + 1), f j * g (n - (L + 1) - j) else 0) =
      ∑ j ∈ range n, f j * (if L ≤ n - j - 1 then g (n - j - 1 - L) else 0) := by
  split_ifs with h
  · rw [← sum_subset (s₁ := range (n - (L + 1) + 1)) (s₂ := range n)]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [if_pos (by omega)]
      congr 2; omega
    · exact range_subset_range.2 (by omega)
    · intro j hj hj'
      rw [mem_range] at hj hj'
      rw [if_neg (by omega), mul_zero]
  · refine (sum_eq_zero fun j hj => ?_).symm
    have := mem_range.1 hj
    rw [if_neg (by omega), mul_zero]

/-- Term of a path in the walks of `n` steps. -/
def term (A : Matrix α α ℝ) (u : α) (S : Finset α) (n : ℕ) (c : List α) : ℝ :=
  if c.length ≤ n then coef A u c S (n - c.length) else 0

/-- The same, weighted by the erased length. -/
def eterm (A : Matrix α α ℝ) (u : α) (S : Finset α) (n : ℕ) (c : List α) : ℝ :=
  if c.length ≤ n then ((n - c.length : ℕ) : ℝ) * coef A u c S (n - c.length) else 0

lemma term_cons (u : α) {S : Finset α} {v y : α} (c : List α) (hc : c.head? = some y) (n : ℕ) :
    term A u S n (v :: c) =
      ∑ j ∈ range n, (res A S ^ j) v v * (A v y * term A u (S.erase v) (n - j - 1) c) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = y :: c' := by
    cases c with
    | nil => simp at hc
    | cons a c => exact ⟨c, by simp at hc; rw [hc]⟩
  have := conv_shift (fun j => (res A S ^ j) v v * A v y)
    (fun t => coef A u (y :: c') (S.erase v) t) (y :: c').length n
  unfold term
  rw [List.length_cons (a := v)]
  simp only [coef]
  rw [this]
  exact sum_congr rfl fun j _ => by ring

lemma eterm_cons (h : Sub A) (u : α) {S : Finset α} {v y : α} (c : List α) (hc : c.head? = some y)
    (n : ℕ) :
    eterm A u S n (v :: c) =
      ∑ j ∈ range n, (res A S ^ j) v v *
        (A v y * (j * term A u (S.erase v) (n - j - 1) c + eterm A u (S.erase v) (n - j - 1) c)) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = y :: c' := by
    cases c with
    | nil => simp at hc
    | cons a c => exact ⟨c, by simp at hc; rw [hc]⟩
  set L := (y :: c').length with hL
  have h1 : eterm A u S n (v :: y :: c') =
      if L + 1 ≤ n then ∑ j ∈ range (n - (L + 1) + 1), ((res A S ^ j) v v * A v y) *
        ((n - (L + 1) : ℕ) : ℝ) * coef A u (y :: c') (S.erase v) (n - (L + 1) - j) else 0 := by
    unfold eterm
    rw [List.length_cons (a := v), ← hL]
    simp only [coef, mul_sum]
    split_ifs with hn
    · exact sum_congr rfl fun j _ => by ring
    · rfl
  have h2 : ∀ j ∈ range n, (res A S ^ j) v v *
        (A v y * (j * term A u (S.erase v) (n - j - 1) (y :: c') +
          eterm A u (S.erase v) (n - j - 1) (y :: c'))) =
      (res A S ^ j) v v * A v y * (if L ≤ n - j - 1 then
        ((j + (n - j - 1 - L) : ℕ) : ℝ) * coef A u (y :: c') (S.erase v) (n - j - 1 - L) else 0) := by
    intro j _
    unfold term eterm
    rw [← hL]
    split_ifs
    · push_cast; ring
    · ring
  rw [h1, sum_congr rfl h2]
  split_ifs with hn
  · rw [← sum_subset (s₁ := range (n - (L + 1) + 1)) (s₂ := range n)]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [if_pos (by omega), show n - j - 1 - L = n - (L + 1) - j by omega,
        show j + (n - (L + 1) - j) = n - (L + 1) by omega]
      ring
    · exact range_subset_range.2 (by omega)
    · intro j hj hj'
      rw [mem_range] at hj hj'
      rw [if_neg (by omega), mul_zero]
  · refine (sum_eq_zero fun j hj => ?_).symm
    have := mem_range.1 hj
    rw [if_neg (by omega), mul_zero]

/-- **Loop erasure** (the loop-erasure lemma at fixed length). -/
theorem sum_term (u : α) (S : Finset α) (v : α) (hv : v ∈ S) (n : ℕ) :
    ∑ c ∈ paths S v, term A u S n c = hit A S u v n := by
  induction S using Finset.strongInduction generalizing v n with
  | _ S ih =>
    have h1 : term A u S n [v] =
        ∑ j ∈ range n, (res A S ^ j) v v * (if n - j = 1 then A v u else 0) := by
      unfold term
      simp only [List.length_singleton, coef]
      cases n with
      | zero => simp
      | succ n =>
        rw [if_pos (by omega), sum_range_succ, sum_eq_zero, zero_add, if_pos (by omega),
          Nat.add_sub_cancel]
        intro j hj
        have := mem_range.1 hj
        rw [if_neg (by omega), mul_zero]
    have h2 : ∀ y ∈ S.erase v, ∑ c ∈ paths (S.erase v) y, term A u S n (v :: c) =
        ∑ j ∈ range n, (res A S ^ j) v v * (A v y * hit A (S.erase v) u y (n - j - 1)) := by
      intro y hy
      rw [sum_congr rfl fun c hc => term_cons u c (mem_paths.1 hc).1 n, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, ← mul_sum, ih _ (erase_ssubset hv) y hy]
    rw [sum_paths hv, h1, sum_congr rfl h2, sum_comm, hit_lastExit hv, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [lastW, mul_add, mul_sum]

lemma sum_range_tri (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range (n - 1 - j), f j i =
      ∑ i ∈ range n, ∑ j ∈ range i, f j (i - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => ∑ j ∈ range i, f j (i - 1 - j)), ← ih, sum_range_succ]
    rw [show n + 1 - 1 - n = 0 by omega, range_zero, sum_empty, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show n + 1 - 1 - j = n - 1 - j + 1 by omega, sum_range_succ]

/-- Repetitions whose first visit is at `w`, with `m` steps left. -/
def beta (A : Matrix α α ℝ) (u w : α) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, (j : ℝ) * (A ^ j) w w * (A ^ (m - j)) w u

/-- Expected total length of the repetitions. -/
def phi (A : Matrix α α ℝ) (S : Finset α) (u v : α) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ w ∈ S, (res A S ^ i) v w * beta A u w (n - i)

lemma beta_nonneg (h : Sub A) (u w : α) (m : ℕ) : 0 ≤ beta A u w m :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg' h.nonneg _ _ _))
    (pow_nonneg' h.nonneg _ _ _)

lemma lastW_le (h : Sub A) (S : Finset α) (u v : α) {m : ℕ} (hm : 1 ≤ m) :
    lastW A S u v m ≤ (A ^ m) v u := by
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · obtain rfl : m = 1 := by omega
    simp [lastW, hit]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [lastW, if_neg (by omega), zero_add, pow_succ_apply]
    refine (sum_le_sum fun y _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ (S.erase v)) fun y _ _ =>
        mul_nonneg (h.nonneg _ _) (pow_nonneg' h.nonneg _ _ _))
    exact mul_le_mul_of_nonneg_left (hit_le h _ u y (by omega)) (h.nonneg _ _)

/-- **Erased length** is at most the total length of the repetitions. -/
theorem sum_eterm_le (h : Sub A) (u : α) (S : Finset α) (v : α) (hv : v ∈ S) (n : ℕ) :
    ∑ c ∈ paths S v, eterm A u S n c ≤ phi A S u v n := by
  induction S using Finset.strongInduction generalizing v n with
  | _ S ih =>
    set Q := S.erase v with hQ
    have h1 : eterm A u S n [v] =
        ∑ j ∈ range n, (res A S ^ j) v v * ((j : ℝ) * (if n - j = 1 then A v u else 0)) := by
      unfold eterm
      simp only [List.length_singleton, coef]
      cases n with
      | zero => simp
      | succ n =>
        rw [if_pos (by omega), sum_range_succ, sum_eq_zero, zero_add, if_pos (by omega),
          Nat.add_sub_cancel]
        · ring
        intro j hj
        have := mem_range.1 hj
        rw [if_neg (by omega), mul_zero, mul_zero]
    have h2 : ∀ y ∈ Q, ∑ c ∈ paths Q y, eterm A u S n (v :: c) ≤
        ∑ j ∈ range n, (res A S ^ j) v v *
          (A v y * (j * hit A Q u y (n - j - 1) + phi A Q u y (n - j - 1))) := by
      intro y hy
      rw [sum_congr rfl fun c hc => eterm_cons h u c (mem_paths.1 hc).1 n, sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← hQ, sum_term u Q y hy]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h.nonneg _ _))
        (pow_nonneg' (h.res S).nonneg _ _ _)
      exact add_le_add le_rfl (ih _ (erase_ssubset hv) y hy _)
    have hfirst : ∑ j ∈ range n, (res A S ^ j) v v * ((j : ℝ) * lastW A S u v (n - j)) ≤
        beta A u v n := by
      refine sum_le_sum fun j hj => ?_
      have := mem_range.1 hj
      rw [show (j : ℝ) * (A ^ j) v v * (A ^ (n - j)) v u =
        (A ^ j) v v * ((j : ℝ) * (A ^ (n - j)) v u) by ring]
      refine mul_le_mul (pow_mono (h.res S).nonneg (res_le h S) _ _ _)
        (mul_le_mul_of_nonneg_left (lastW_le h S u v (by omega)) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) ?_) (pow_nonneg' h.nonneg _ _ _)
      unfold lastW
      refine add_nonneg ?_ (sum_nonneg fun y _ => mul_nonneg (h.nonneg _ _) (hit_nonneg h _ _ _ _))
      split_ifs <;> [exact h.nonneg _ _; exact le_rfl]
    have hsecond : ∑ j ∈ range n, (res A S ^ j) v v * ∑ y ∈ Q, A v y * phi A Q u y (n - j - 1) ≤
        ∑ i ∈ range n, ∑ w ∈ S, (if i = 0 then 0 else (res A S ^ i) v w * beta A u w (n - i)) := by
      set f : ℕ → ℕ → ℝ := fun j i' => (res A S ^ j) v v *
        ∑ y ∈ Q, A v y * ∑ w ∈ Q, (res A Q ^ i') y w * beta A u w (n - 1 - j - i') with hf
      have e1 : ∑ j ∈ range n, (res A S ^ j) v v * ∑ y ∈ Q, A v y * phi A Q u y (n - j - 1) =
          ∑ j ∈ range n, ∑ i' ∈ range (n - 1 - j), f j i' := by
        refine sum_congr rfl fun j _ => ?_
        rw [hf, ← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_sum, phi, show n - j - 1 = n - 1 - j by omega]
      rw [e1, sum_range_tri]
      refine sum_le_sum fun i hi => ?_
      have hin := mem_range.1 hi
      split_ifs with h0
      · subst h0; simp
      have e2 : ∑ j ∈ range i, f j (i - 1 - j) =
          ∑ w ∈ Q, (∑ j ∈ range i, (res A S ^ j) v v * exitW A S v w (i - j)) *
            beta A u w (n - i) := by
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have hji := mem_range.1 hj
        simp only [hf, show n - 1 - j - (i - 1 - j) = n - i by omega, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [show i - j = (i - 1 - j) + 1 by omega, exitW, ← hQ, mul_sum, sum_mul]
        exact sum_congr rfl fun y _ => by ring
      rw [e2]
      refine (sum_le_sum fun w _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset v S) fun w _ _ =>
          mul_nonneg (pow_nonneg' (h.res S).nonneg _ _ _) (beta_nonneg h _ _ _))
      refine mul_le_mul_of_nonneg_right ?_ (beta_nonneg h _ _ _)
      rw [lastExit A i v hv (v := v) (w := w), if_neg (by simp), zero_add, sum_range_succ]
      refine le_add_of_nonneg_right (mul_nonneg (pow_nonneg' (h.res S).nonneg _ _ _) ?_)
      rw [Nat.sub_self]
      simp only [exitW]
      split_ifs <;> norm_num
    have hphi : phi A S u v n = beta A u v n * (if n = 0 then 0 else 1) +
        ∑ i ∈ range n, ∑ w ∈ S, (if i = 0 then 0 else (res A S ^ i) v w * beta A u w (n - i)) := by
      cases n with
      | zero => simp [phi, beta]
      | succ n =>
        have : ∑ w ∈ S, (res A S ^ 0) v w * beta A u w (n + 1 - 0) = beta A u v (n + 1) := by
          simp [Matrix.one_apply, ite_mul, hv]
        rw [phi, sum_range_succ', sum_range_succ', this, if_neg (by omega), mul_one]
        simp only [Nat.succ_ne_zero, if_false, if_true, sum_const_zero, add_zero]
        ring
    have hb : beta A u v n * (if n = 0 then (0 : ℝ) else 1) = beta A u v n := by
      split_ifs with h0
      · subst h0; simp [beta]
      · rw [mul_one]
    rw [sum_paths hv, h1, hphi, hb, ← hQ]
    refine (add_le_add le_rfl (sum_le_sum h2)).trans ?_
    rw [sum_comm, ← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (add_le_add hfirst hsecond)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [lastW, ← hQ]
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [add_assoc]
    congr 2
    exact sum_congr rfl fun y _ => by ring

lemma sum_range_sub_swap (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range (n - i), g j = ∑ j ∈ range n, ((n - j : ℕ) : ℝ) * g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i), g j = ∑ j ∈ range (n - i), g j + g (n - i) := by
      intro i hi
      have := mem_range.1 hi
      rw [show n + 1 - i = n - i + 1 by omega, sum_range_succ]
    have h2 : ∑ i ∈ range (n + 1), g (n - i) = ∑ j ∈ range (n + 1), g j := by
      have := sum_range_reflect g (n + 1)
      simpa using this
    have h3 : ∀ j ∈ range (n + 1), ((n + 1 - j : ℕ) : ℝ) * g j = ((n - j : ℕ) : ℝ) * g j + g j := by
      intro j hj
      have := mem_range.1 hj
      rw [show n + 1 - j = n - j + 1 by omega]; push_cast; ring
    rw [sum_congr rfl h1, sum_add_distrib, h2, sum_congr rfl h3, sum_add_distrib, sum_range_succ,
      ih, sum_range_succ (fun j => ((n - j : ℕ) : ℝ) * g j)]
    simp

lemma phi_le (h : Sub A) (S : Finset α) (u v : α) (n : ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, 1 ≤ j → j < n → ∀ w, (A ^ j) w w ≤ M j) (hM0 : ∀ j, 0 ≤ M j) :
    phi A S u v n ≤
      ∑ j ∈ range n, ((n - j : ℕ) : ℝ) * ((j : ℝ) * M j * (A ^ (n - j)) v u) := by
  rw [← sum_range_sub_swap]
  refine sum_le_sum fun i hi => ?_
  have hin := mem_range.1 hi
  simp only [beta, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  have hsplit : (A ^ (n - j)) v u = ∑ w, (A ^ i) v w * (A ^ (n - i - j)) w u := by
    rw [← pow_add_apply, show i + (n - i - j) = n - j by omega]
  rw [hsplit, mul_sum]
  refine (sum_le_sum fun w _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hM0 j))
      (mul_nonneg (pow_nonneg' h.nonneg _ _ _) (pow_nonneg' h.nonneg _ _ _)))
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp
  have h1 : (res A S ^ i) v w ≤ (A ^ i) v w := pow_mono (h.res S).nonneg (res_le h S) _ _ _
  have h2 := hM j h0 (by omega) w
  have h3 : 0 ≤ (A ^ (n - i - j)) w u := pow_nonneg' h.nonneg _ _ _
  calc (res A S ^ i) v w * ((j : ℝ) * (A ^ j) w w * (A ^ (n - i - j)) w u)
      ≤ (A ^ i) v w * ((j : ℝ) * M j * (A ^ (n - i - j)) w u) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h3)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg' h.nonneg _ _ _)) h3)
          (pow_nonneg' h.nonneg _ _ _)
    _ = _ := by ring

end Combined.Circuits
