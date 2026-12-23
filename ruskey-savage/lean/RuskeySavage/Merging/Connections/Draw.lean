module

public import RuskeySavage.Levels.Walk.Bridge
public import RuskeySavage.Merging.Connections.ChoosingWalks

@[expose] public section

/-!
# The lemma on disjoint connections: drawing one conditioned walk for each demand

Every demand draws its walk with the law of the bridge, independently. `draw`: under smallness hypotheses on the
products of the walk and of its transpose, some choice of the walks has positive probability and

* avoids `S` at the interior times, and a neighbourhood `BS` of `S` after `J` steps from each end;
* does not come back near itself after `J` steps;
* has no conflict between two demands;
* has bounded masses for a family of tests.

The times are counted from each end, up to `T` steps before the other end; these two ranges cover the walk.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset RuskeySavage Combined Combined.Skel Combined.Mix Combined.Proofs
open Classical

variable {ι : Type} [Fintype ι] {A : ι → ι → ℝ} {l T L : ℕ} {S : Finset ι} {Δ : Type} [Fintype Δ]
  {st gl : Δ → ι} {len : Δ → ℕ}

/-- The end `e` of the demand `i`. -/
def en (st gl : Δ → ι) (e : Bool) (i : Δ) : ι := if e then st i else gl i

/-- The demands and the walk. -/
structure Dem (A : ι → ι → ℝ) (l T L : ℕ) (S : Finset ι) (st gl : Δ → ι) (len : Δ → ℕ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = 1
  col : ∀ y, ∑ x, A x y = 1
  l_pos : 0 < l
  max : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l
  adm : ∀ i, 1 / (4 * (l : ℝ)) ≤ powM A (len i) (st i) (gl i)
  len_le : ∀ i, len i ≤ L
  st_inj : Function.Injective st
  gl_inj : Function.Injective gl
  ne : ∀ i j, st i ≠ gl j
  mem : ∀ i, st i ∈ S ∧ gl i ∈ S

section

variable (hQ : Dem A l T L S st gl len)
include hQ

lemma Dem.dir_nonneg (e : Bool) (x y : ι) : 0 ≤ dir A e x y := by
  cases e
  · exact hQ.nonneg y x
  · exact hQ.nonneg x y

lemma Dem.dir_row (e : Bool) (x : ι) : ∑ y, dir A e x y = 1 := by
  cases e
  · exact hQ.col x
  · exact hQ.row x

lemma Dem.en_inj (e : Bool) : Function.Injective (en st gl e) := by
  cases e
  · exact hQ.gl_inj
  · exact hQ.st_inj

lemma Dem.en_ne {i j : Δ} (h : i ≠ j) (e e' : Bool) : en st gl e i ≠ en st gl e' j := by
  cases e <;> cases e'
  · exact fun h' => h (hQ.gl_inj h')
  · exact fun h' => hQ.ne j i h'.symm
  · exact hQ.ne i j
  · exact fun h' => h (hQ.st_inj h')

lemma Dem.en_mem (e : Bool) (i : Δ) : en st gl e i ∈ S := by
  cases e
  · exact (hQ.mem i).2
  · exact (hQ.mem i).1

/-- The product law of the walks. -/
noncomputable def Dem.law : FinProd where
  ι := Δ
  instDι := Classical.decEq Δ
  Ω i := Fin (len i + 1) → ι
  instDΩ i := Classical.decEq _
  p i := bridge A (len i) (st i) (gl i)
  p_nonneg i := bridge_nonneg hQ.nonneg _ _ _
  p_sum i := bridge_sum (lt_of_lt_of_le
    (by have : (0 : ℝ) < l := by exact_mod_cast hQ.l_pos
        positivity) (hQ.adm i)).ne'

/-- Law of one instant of one walk. -/
lemma Dem.mean_one (i : Δ) (e : Bool) {τ : ℕ} (hτ : τ + T ≤ len i) {φ : ι → ℝ} (hφ : ∀ v, 0 ≤ φ v) :
    hQ.law.expect (fun ω => φ (pos e (ω i) τ)) ≤ 8 * iterP (dir A e) τ φ (en st gl e i) := by
  have h := Resampling.expect_coord hQ.law i fun a : Fin (len i + 1) → ι => φ (pos e a τ)
  refine (le_of_eq h).trans ?_
  exact bridge_one hQ.nonneg hQ.l_pos hQ.max (hQ.adm i) hφ e hτ

/-- Law of two instants of one walk. -/
lemma Dem.mean_two (i : Δ) (e : Bool) {τ q : ℕ} (hτ : τ + q + T ≤ len i) {ψ : ι → ι → ℝ}
    (hψ : ∀ v w, 0 ≤ ψ v w) : hQ.law.expect (fun ω => ψ (pos e (ω i) τ) (pos e (ω i) (τ + q))) ≤
      8 * iterP (dir A e) τ (fun v => iterP (dir A e) q (ψ v) v) (en st gl e i) := by
  have h := Resampling.expect_coord hQ.law i fun a : Fin (len i + 1) → ι => ψ (pos e a τ) (pos e a (τ + q))
  refine (le_of_eq h).trans ?_
  exact bridge_two hQ.nonneg hQ.l_pos hQ.max (hQ.adm i) hψ e hτ

/-- Two different walks are independent. -/
lemma Dem.mean_pair {i j : Δ} (hij : i ≠ j) (e e' : Bool) {τ τ' : ℕ} (hτ : τ + T ≤ len i)
    (hτ' : τ' + T ≤ len j) {ψ : ι → ι → ℝ} (hψ : ∀ v w, 0 ≤ ψ v w) :
    hQ.law.expect (fun ω => ψ (pos e (ω i) τ) (pos e' (ω j) τ')) ≤
      64 * iterP (dir A e) τ (fun z => iterP (dir A e') τ' (ψ z) (en st gl e' j)) (en st gl e i) := by
  set c : ι → ℝ := fun z => iterP (dir A e') τ' (ψ z) (en st gl e' j) with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z => it_nonneg (hQ.dir_nonneg e') (hψ z) _ _
  have h1 : ∀ ω : hQ.law.Outcome, ψ (pos e (ω i) τ) (pos e' (ω j) τ') =
      ∑ z, (if pos e (ω i) τ = z then 1 else 0) * ψ z (pos e' (ω j) τ') := fun ω => by
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _)]
  have h2 : ∀ z, hQ.law.expect (fun ω => (if pos e (ω i) τ = z then 1 else 0) * ψ z (pos e' (ω j) τ')) =
      hQ.law.expect (fun ω => if pos e (ω i) τ = z then 1 else 0) *
        hQ.law.expect (fun ω => ψ z (pos e' (ω j) τ')) := by
    intro z
    refine hQ.law.expect_independent (S := {i}) (T := {j}) ?_ ?_ ?_
    · intro ω η he
      have h3 : ω i = η i := he i (mem_coe.2 (mem_singleton_self i))
      show (if pos e (ω i) τ = z then (1 : ℝ) else 0) = if pos e (η i) τ = z then 1 else 0
      rw [h3]
    · intro ω η he
      have h3 : ω j = η j := he j (mem_coe.2 (mem_singleton_self j))
      show ψ z (pos e' (ω j) τ') = ψ z (pos e' (η j) τ')
      rw [h3]
    · exact Finset.disjoint_singleton.2 hij
  calc hQ.law.expect (fun ω => ψ (pos e (ω i) τ) (pos e' (ω j) τ'))
      = ∑ z, hQ.law.expect (fun ω => if pos e (ω i) τ = z then 1 else 0) *
        hQ.law.expect (fun ω => ψ z (pos e' (ω j) τ')) := by
        rw [hQ.law.expect_congr h1, Proofs.expect_sum]
        exact sum_congr rfl fun z _ => h2 z
    _ ≤ ∑ z, hQ.law.expect (fun ω => if pos e (ω i) τ = z then 1 else 0) * (8 * c z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hQ.mean_one j e' hτ' (hψ z))
          (expect_nonneg _ fun ω => by split_ifs <;> norm_num)
    _ = 8 * hQ.law.expect (fun ω => c (pos e (ω i) τ)) := by
        have h3 : ∀ ω : hQ.law.Outcome, c (pos e (ω i) τ) =
            ∑ z, c z * (if pos e (ω i) τ = z then 1 else 0) := fun ω => by
          simp only [mul_ite, mul_one, mul_zero]
          rw [sum_ite_eq, if_pos (mem_univ _)]
        rw [hQ.law.expect_congr h3, Proofs.expect_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [Proofs.expect_smul]; ring
    _ ≤ 8 * (8 * iterP (dir A e) τ c (en st gl e i)) :=
        mul_le_mul_of_nonneg_left (hQ.mean_one i e hτ hc0) (by norm_num)
    _ = _ := by ring

end

/-! ## Sums over the demands -/

lemma iterP_sum (P : ι → ι → ℝ) (τ : ℕ) (φ : ι → ℝ) (y : ι) :
    iterP P τ φ y = ∑ w, powM P τ y w * φ w := by
  rw [iterP_mulVec]; simp only [powM_eq]; rfl

lemma powM_dir (e : Bool) (τ : ℕ) (x y : ι) : powM (dir A e) τ x y = powM (dir A (!e)) τ y x := by
  cases e
  · exact powM_rev A τ x y
  · exact (powM_rev A τ y x).symm

/-- Summing over distinct ends reverses the walk. -/
lemma sum_ends (e : Bool) (τ : ℕ) (φ : ι → ℝ) {g : Δ → ι} (hg : Function.Injective g) (s : Finset Δ) :
    ∑ j ∈ s, iterP (dir A e) τ φ (g j) = ∑ w, φ w * iterP (dir A (!e)) τ (indS (s.image g)) w := by
  simp only [iterP_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  unfold indS
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter, sum_image fun x _ y _ h => hg h]
  exact sum_congr rfl fun j _ => by rw [powM_dir e]; ring

lemma sum_lt_le (N J : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∑ τ ∈ range N, (if τ < J then c else 0) ≤ J * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h : (range N).filter (· < J) ⊆ range J := fun τ h => mem_range.2 (mem_filter.1 h).2
  have := card_le_card h
  rw [card_range] at this
  exact_mod_cast this

/-- Probability of an event with a deterministic condition. -/
lemma prob_and_le (Pr : FinProd) {p : Prop} {B : Pr.Outcome → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : p → Pr.prob B ≤ c) : Pr.prob (fun ω => p ∧ B ω) ≤ c := by
  by_cases hp : p
  · exact (Pr.prob_mono fun ω h => h.2).trans (h hp)
  · refine (Pr.prob_mono (B := fun _ => False) fun ω h => hp h.1).trans ?_
    rw [Pr.prob_false]; exact hc

/-! ## The smallness hypotheses -/

/-- Smallness of the products of the walk and of its transpose. `N` stands for "at distance at most `2 H₀`". -/
structure Small (A : ι → ι → ℝ) (S BS : Finset ι) (N : ι → ι → Prop) (J bb : ℕ) (ε β : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  β_nonneg : 0 ≤ β
  symm : ∀ x y, N x y → N y x
  /-- after at least one step -/
  one : ∀ e e' τ τ' x, 1 ≤ τ + τ' → τ + τ' < J →
    iterP (dir A e) τ (iterP (dir A e') τ' (indS S)) x ≤ ε
  /-- after at least `J` steps -/
  far : ∀ e e' τ τ' x, J ≤ τ + τ' → iterP (dir A e) τ (iterP (dir A e') τ' (indS S)) x ≤ β
  ball : ∀ e τ x, J ≤ τ → iterP (dir A e) τ (indS BS) x ≤ β
  back : ∀ e τ x, J ≤ τ → iterP (dir A e) τ (fun w => if N x w then 1 else 0) x ≤ β
  card : ∀ z, (univ.filter fun w => N z w).card ≤ bb

section

variable {BS : Finset ι} {N : ι → ι → Prop} {J bb : ℕ} {ε β : ℝ}

/-- Common bound of a product of `τ` steps on `S`, `τ ≥ 1`. -/
noncomputable def G (J : ℕ) (ε β : ℝ) (τ : ℕ) : ℝ := (if τ < J then ε else 0) + β

lemma Small.g_nonneg (hs : Small A S BS N J bb ε β) (τ : ℕ) : 0 ≤ G J ε β τ := by
  have := hs.ε_nonneg; have := hs.β_nonneg
  unfold G; split_ifs <;> linarith

lemma Small.le_g (hs : Small A S BS N J bb ε β) (e e' : Bool) (τ τ' : ℕ) (x : ι) (h : 1 ≤ τ + τ') :
    iterP (dir A e) τ (iterP (dir A e') τ' (indS S)) x ≤ G J ε β (τ + τ') := by
  unfold G
  by_cases hJ : τ + τ' < J
  · rw [if_pos hJ]; linarith [hs.one e e' τ τ' x h hJ, hs.β_nonneg]
  · rw [if_neg hJ, zero_add]; exact hs.far e e' τ τ' x (not_lt.1 hJ)

/-- Failure of one demand. -/
def fail (S BS : Finset ι) (N : ι → ι → Prop) (T J : ℕ) (len : Δ → ℕ) (i : Δ)
    (ω : ∀ i, Fin (len i + 1) → ι) : Prop :=
  (∃ e τ, 1 ≤ τ ∧ τ + T ≤ len i ∧ pos e (ω i) τ ∈ S) ∨
  (∃ e τ, J ≤ τ ∧ τ + T ≤ len i ∧ pos e (ω i) τ ∈ BS) ∨
  ∃ e τ q, J ≤ q ∧ τ + q + T ≤ len i ∧ N (pos e (ω i) τ) (pos e (ω i) (τ + q))

/-- Conflict of two demands. -/
def clash (N : ι → ι → Prop) (T J : ℕ) (len : Δ → ℕ) (i j : Δ)
    (ω : ∀ i, Fin (len i + 1) → ι) : Prop :=
  i ≠ j ∧ ∃ e τ e' τ', τ + T ≤ len i ∧ τ' + T ≤ len j ∧ (pos e (ω i) τ = pos e' (ω j) τ' ∨
    (J ≤ τ ∧ J ≤ τ' ∧ N (pos e (ω i) τ) (pos e' (ω j) τ')))

variable (hQ : Dem A l T L S st gl len) (hs : Small A S BS N J bb ε β)
include hQ hs

lemma prob_fail (i : Δ) : hQ.law.prob (fail S BS N T J len i) ≤
    16 * (J * ε) + 48 * ((L + 1 : ℝ) ^ 2 * β) := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  have hL := hQ.len_le i
  let U : Finset (Bool × ℕ) := univ ×ˢ range (L + 1)
  let U' : Finset (Bool × ℕ × ℕ) := univ ×ˢ (range (L + 1) ×ˢ range (L + 1))
  have hcov : ∀ ω : hQ.law.Outcome, fail S BS N T J len i ω →
      ((∃ a ∈ U, (1 ≤ a.2 ∧ a.2 + T ≤ len i) ∧ pos a.1 (ω i) a.2 ∈ S) ∨
        ∃ a ∈ U, (J ≤ a.2 ∧ a.2 + T ≤ len i) ∧ pos a.1 (ω i) a.2 ∈ BS) ∨
        ∃ a ∈ U', (J ≤ a.2.2 ∧ a.2.1 + a.2.2 + T ≤ len i) ∧
          N (pos a.1 (ω i) a.2.1) (pos a.1 (ω i) (a.2.1 + a.2.2)) := by
    rintro ω (⟨e, τ, h1, h2, h3⟩ | ⟨e, τ, h1, h2, h3⟩ | ⟨e, τ, q, h1, h2, h3⟩)
    · exact Or.inl (Or.inl ⟨(e, τ), mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inr ⟨(e, τ), mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩, ⟨h1, h2⟩, h3⟩)
    · exact Or.inr ⟨(e, τ, q), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_range.2 (show τ < L + 1 by omega),
        mem_range.2 (show q < L + 1 by omega)⟩⟩, ⟨h1, h2⟩, h3⟩
  refine (hQ.law.prob_mono hcov).trans ((UnionBounds.prob_or_le hQ.law _ _).trans
    ((add_le_add ((UnionBounds.prob_or_le hQ.law _ _).trans (add_le_add (UnionBounds.prob_exists_le hQ.law _ _)
      (UnionBounds.prob_exists_le hQ.law _ _))) (UnionBounds.prob_exists_le hQ.law _ _)).trans ?_))
  have p1 : ∑ a ∈ U, hQ.law.prob (fun ω => (1 ≤ a.2 ∧ a.2 + T ≤ len i) ∧ pos a.1 (ω i) a.2 ∈ S) ≤
      16 * (J * ε) + 16 * ((L + 1 : ℝ) * β) := by
    calc _ ≤ ∑ a ∈ U, 8 * G J ε β a.2 := by
          refine sum_le_sum fun a _ => prob_and_le _ (mul_nonneg (by norm_num) (hs.g_nonneg _)) fun h => ?_
          rw [hQ.law.prob_eq_expect]
          refine (hQ.mean_one i a.1 h.2 (φ := indS S) (indS_nonneg S)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hs.le_g a.1 true a.2 0 _ (by omega)
      _ = 16 * ∑ τ ∈ range (L + 1), G J ε β τ := by
          rw [sum_product, Fintype.sum_bool, ← mul_sum]; ring
      _ ≤ 16 * (J * ε + (L + 1 : ℝ) * β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          unfold G
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          push_cast
          linarith [sum_lt_le (L + 1) J hε]
      _ = _ := by ring
  have p2 : ∑ a ∈ U, hQ.law.prob (fun ω => (J ≤ a.2 ∧ a.2 + T ≤ len i) ∧ pos a.1 (ω i) a.2 ∈ BS) ≤
      16 * ((L + 1 : ℝ) * β) := by
    calc _ ≤ ∑ _a ∈ U, 8 * β := by
          refine sum_le_sum fun a _ => prob_and_le _ (by positivity) fun h => ?_
          rw [hQ.law.prob_eq_expect]
          refine (hQ.mean_one i a.1 h.2 (φ := indS BS) (indS_nonneg BS)).trans ?_
          exact mul_le_mul_of_nonneg_left (hs.ball a.1 a.2 _ h.1) (by norm_num)
      _ = _ := by
          rw [sum_const, card_product, card_range, nsmul_eq_mul, card_univ, Fintype.card_bool]
          push_cast; ring
  have p3 : ∑ a ∈ U', hQ.law.prob (fun ω => (J ≤ a.2.2 ∧ a.2.1 + a.2.2 + T ≤ len i) ∧
      N (pos a.1 (ω i) a.2.1) (pos a.1 (ω i) (a.2.1 + a.2.2))) ≤ 16 * ((L + 1 : ℝ) ^ 2 * β) := by
    calc _ ≤ ∑ _a ∈ U', 8 * β := by
          refine sum_le_sum fun a _ => prob_and_le _ (by positivity) fun h => ?_
          rw [hQ.law.prob_eq_expect]
          refine (hQ.mean_two i a.1 h.2 (ψ := fun v w => if N v w then 1 else 0)
            fun v w => by split_ifs <;> norm_num).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact it_le (hQ.dir_nonneg _) (fun x => (hQ.dir_row _ x).le) hβ
            (fun v => hs.back a.1 a.2.2 v h.1) _ _
      _ = _ := by
          rw [sum_const, card_product, card_product, card_range, nsmul_eq_mul, card_univ, Fintype.card_bool]
          push_cast; ring
  have h1 : (L + 1 : ℝ) * β ≤ (L + 1 : ℝ) ^ 2 * β := by
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  linarith

/-- Sum over the other demands, at fixed instants. -/
lemma sum_clash (i : Δ) (e e' : Bool) (τ τ' : ℕ) :
    ∑ j, hQ.law.prob (fun ω => (i ≠ j ∧ τ + T ≤ len i ∧ τ' + T ≤ len j) ∧
      (pos e (ω i) τ = pos e' (ω j) τ' ∨ (J ≤ τ ∧ J ≤ τ' ∧ N (pos e (ω i) τ) (pos e' (ω j) τ')))) ≤
      64 * G J ε β (τ + τ') + 64 * (bb * β) := by
  have hβ := hs.β_nonneg
  by_cases hi : τ + T ≤ len i
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (add_nonneg (mul_nonneg (by norm_num)
      (hs.g_nonneg _)) (by positivity))
    refine le_antisymm (prob_and_le _ le_rfl fun h => absurd h.2.1 hi) (hQ.law.prob_nonneg _)
  let s : Finset Δ := univ.filter fun j => i ≠ j ∧ τ' + T ≤ len j
  let S' : Finset ι := s.image (en st gl e')
  have hS' : ∀ v, indS S' v ≤ indS S v := by
    intro v
    unfold indS
    by_cases h : v ∈ S'
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      rw [if_pos h, if_pos (hQ.en_mem e' j)]
    · rw [if_neg h]; split_ifs <;> norm_num
  -- one pair of instants, for a general test
  have key : ∀ ψ : ι → ι → ℝ, (∀ v w, 0 ≤ ψ v w) →
      ∑ j ∈ s, hQ.law.expect (fun ω => ψ (pos e (ω i) τ) (pos e' (ω j) τ')) ≤
        64 * iterP (dir A e) τ (fun z => ∑ w, ψ z w * iterP (dir A (!e')) τ' (indS S') w)
          (en st gl e i) := by
    intro ψ hψ
    calc _ ≤ ∑ j ∈ s, 64 * iterP (dir A e) τ (fun z => iterP (dir A e') τ' (ψ z) (en st gl e' j))
          (en st gl e i) := sum_le_sum fun j hj =>
            hQ.mean_pair (mem_filter.1 hj).2.1 e e' hi (mem_filter.1 hj).2.2 hψ
      _ = 64 * iterP (dir A e) τ (fun z => ∑ j ∈ s, iterP (dir A e') τ' (ψ z) (en st gl e' j))
          (en st gl e i) := by
            rw [← mul_sum, it_sum s (fun j z => iterP (dir A e') τ' (ψ z) (en st gl e' j)) τ]
      _ = _ := by
            congr 2; funext z
            exact sum_ends e' τ' (ψ z) (hQ.en_inj e') s
  have hsplit : ∑ j, hQ.law.prob (fun ω => (i ≠ j ∧ τ + T ≤ len i ∧ τ' + T ≤ len j) ∧
      (pos e (ω i) τ = pos e' (ω j) τ' ∨ (J ≤ τ ∧ J ≤ τ' ∧ N (pos e (ω i) τ) (pos e' (ω j) τ')))) ≤
      ∑ j ∈ s, hQ.law.expect (fun ω => if pos e (ω i) τ = pos e' (ω j) τ' then 1 else 0) +
      ∑ j ∈ s, hQ.law.expect (fun ω =>
        if J ≤ τ ∧ J ≤ τ' ∧ N (pos e (ω i) τ) (pos e' (ω j) τ') then 1 else 0) := by
    rw [← sum_add_distrib, sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases h : i ≠ j ∧ τ' + T ≤ len j
    · rw [if_pos h, ← hQ.law.prob_eq_expect, ← hQ.law.prob_eq_expect]
      exact (hQ.law.prob_mono fun ω h => h.2).trans (UnionBounds.prob_or_le hQ.law _ _)
    · rw [if_neg h]
      exact prob_and_le _ le_rfl fun h' => absurd ⟨h'.1, h'.2.2⟩ h
  refine hsplit.trans (add_le_add ?_ ?_)
  · -- the same piece
    refine (key (fun v w => if v = w then 1 else 0) fun v w => by split_ifs <;> norm_num).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have e1 : (fun z => ∑ w, (if z = w then (1 : ℝ) else 0) * iterP (dir A (!e')) τ' (indS S') w) =
        iterP (dir A (!e')) τ' (indS S') := by
      funext z; simp only [ite_mul, one_mul, zero_mul]; rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [e1]
    by_cases h0 : 1 ≤ τ + τ'
    · refine le_trans ?_ (hs.le_g e (!e') τ τ' (en st gl e i) h0)
      exact it_mono (hQ.dir_nonneg _) (fun v => it_mono (hQ.dir_nonneg _) hS' _ v) _ _
    · obtain ⟨rfl, rfl⟩ : τ = 0 ∧ τ' = 0 := by omega
      refine le_trans (le_of_eq ?_) (hs.g_nonneg _)
      show indS S' (en st gl e i) = 0
      refine if_neg fun h => ?_
      obtain ⟨j, hj, h1⟩ := mem_image.1 h
      exact hQ.en_ne (mem_filter.1 hj).2.1 e e' h1.symm
  · -- two close pieces, far from the ends
    by_cases hJ : J ≤ τ ∧ J ≤ τ'
    · have e1 : ∀ j, hQ.law.expect (fun ω =>
          if J ≤ τ ∧ J ≤ τ' ∧ N (pos e (ω i) τ) (pos e' (ω j) τ') then 1 else 0) =
          hQ.law.expect (fun ω => (fun v w => if N v w then (1 : ℝ) else 0) (pos e (ω i) τ)
            (pos e' (ω j) τ')) := fun j => hQ.law.expect_congr fun ω =>
              if_congr ⟨fun h => h.2.2, fun h => ⟨hJ.1, hJ.2, h⟩⟩ rfl rfl
      refine (le_of_eq (sum_congr rfl fun j _ => e1 j)).trans ?_
      refine (key (fun v w => if N v w then 1 else 0) fun v w => by split_ifs <;> norm_num).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine it_le (hQ.dir_nonneg _) (fun x => (hQ.dir_row _ x).le) (by positivity) (fun z => ?_) _ _
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      calc _ ≤ ∑ _w ∈ univ.filter (fun w => N z w), β := by
            refine sum_le_sum fun w _ => ?_
            refine (it_mono (hQ.dir_nonneg _) hS' _ w).trans ?_
            exact hs.far true (!e') 0 τ' w (by omega)
        _ ≤ bb * β := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.card z) hβ
    · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (by positivity)
      rw [hQ.law.expect_congr (g := fun _ => 0) fun ω => if_neg fun h => hJ ⟨h.1, h.2.1⟩]
      exact hQ.law.expect_const 0

lemma prob_clash (i : Δ) : ∑ j, hQ.law.prob (clash N T J len i j) ≤
    256 * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  let U : Finset ((Bool × ℕ) × (Bool × ℕ)) := (univ ×ˢ range (L + 1)) ×ˢ (univ ×ˢ range (L + 1))
  have h1 : ∀ j, hQ.law.prob (clash N T J len i j) ≤ ∑ a ∈ U, hQ.law.prob (fun ω =>
      (i ≠ j ∧ a.1.2 + T ≤ len i ∧ a.2.2 + T ≤ len j) ∧ (pos a.1.1 (ω i) a.1.2 = pos a.2.1 (ω j) a.2.2 ∨
        (J ≤ a.1.2 ∧ J ≤ a.2.2 ∧ N (pos a.1.1 (ω i) a.1.2) (pos a.2.1 (ω j) a.2.2)))) := by
    intro j
    refine le_trans (hQ.law.prob_mono fun ω h => ?_) (UnionBounds.prob_exists_le hQ.law U _)
    obtain ⟨hij, e, τ, e', τ', h2, h3, h4⟩ := h
    have := hQ.len_le i
    have := hQ.len_le j
    exact ⟨((e, τ), (e', τ')), mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩,
      mem_product.2 ⟨mem_univ _, mem_range.2 (show τ' < L + 1 by omega)⟩⟩, ⟨hij, h2, h3⟩, h4⟩
  calc _ ≤ ∑ j, ∑ a ∈ U, _ := sum_le_sum fun j _ => h1 j
    _ = ∑ a ∈ U, ∑ j, hQ.law.prob (fun ω =>
      (i ≠ j ∧ a.1.2 + T ≤ len i ∧ a.2.2 + T ≤ len j) ∧ (pos a.1.1 (ω i) a.1.2 = pos a.2.1 (ω j) a.2.2 ∨
        (J ≤ a.1.2 ∧ J ≤ a.2.2 ∧ N (pos a.1.1 (ω i) a.1.2) (pos a.2.1 (ω j) a.2.2)))) := sum_comm
    _ ≤ ∑ a ∈ U, (64 * G J ε β (a.1.2 + a.2.2) + 64 * (bb * β)) :=
        sum_le_sum fun a _ => sum_clash hQ hs i a.1.1 a.2.1 a.1.2 a.2.2
    _ = 256 * ∑ τ ∈ range (L + 1), ∑ τ' ∈ range (L + 1), (G J ε β (τ + τ') + bb * β) := by
        rw [sum_product, sum_product, Fintype.sum_bool]
        simp only [sum_product, Fintype.sum_bool, ← mul_add, ← mul_sum, ← sum_add_distrib]
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun τ' _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h2 : ∀ τ, ∑ τ' ∈ range (L + 1), (G J ε β (τ + τ') + bb * β) ≤
            (if τ < J then J * ε else 0) + (L + 1 : ℝ) * ((bb + 1) * β) := by
          intro τ
          unfold G
          rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
            nsmul_eq_mul]
          have h3 : ∑ τ' ∈ range (L + 1), (if τ + τ' < J then ε else 0) ≤ if τ < J then J * ε else 0 := by
            by_cases h : τ < J
            · rw [if_pos h]
              refine le_trans (sum_le_sum fun τ' _ => ?_) (sum_lt_le (L + 1) J hε)
              by_cases h' : τ + τ' < J
              · rw [if_pos h', if_pos (by omega)]
              · rw [if_neg h']; split_ifs <;> [exact hε; exact le_rfl]
            · rw [if_neg h]
              exact le_of_eq (sum_eq_zero fun τ' _ => if_neg (by omega))
          push_cast
          nlinarith
        refine (sum_le_sum fun τ _ => h2 τ).trans ?_
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        have h4 := sum_lt_le (L + 1) J (mul_nonneg (Nat.cast_nonneg J) hε)
        push_cast
        nlinarith

omit hs in
lemma clash_symm (hN : ∀ x y, N x y → N y x) (i j : Δ) (ω : ∀ i, Fin (len i + 1) → ι)
    (h : clash N T J len i j ω) : clash N T J len j i ω := by
  obtain ⟨hij, e, τ, e', τ', h2, h3, h4⟩ := h
  refine ⟨hij.symm, e', τ', e, τ, h3, h2, ?_⟩
  rcases h4 with h | ⟨h5, h6, h7⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h6, h5, hN _ _ h7⟩

/-- **Choice of the walks.** -/
theorem draw (hJ : 1 ≤ J)
    (hsm : 48 * (256 * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β))) ≤ 1) {ρ : Type} [Fintype ρ]
    (f : ρ → ι → ℝ) (hf0 : ∀ r w, 0 ≤ f r w) {m₁ κ θ : ℝ} (hm₁ : 0 < m₁) (hf1 : ∀ r w, f r w ≤ m₁)
    (hκ : ∀ r e, ∀ τ ≤ L, ∑ w, f r w * iterP (dir A e) τ (indS S) w ≤ κ)
    (hθ : Fintype.card ρ * Real.exp ((4 * (16 * ((L + 1 : ℝ) * κ)) - θ) / (2 * ((L + 1 : ℝ) * m₁))) < 1) :
    ∃ ω : ∀ i, Fin (len i + 1) → ι, (∀ i, bridge A (len i) (st i) (gl i) (ω i) ≠ 0) ∧
      (∀ i, ¬ fail S BS N T J len i ω) ∧ (∀ i j, ¬ clash N T J len i j ω) ∧
      ∀ r, ∑ i, ∑ e : Bool, ∑ τ ∈ range (L + 1),
        (if τ + T ≤ len i then f r (pos e (ω i) τ) else 0) ≤ θ := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hbb : (0 : ℝ) ≤ bb := Nat.cast_nonneg bb
  set σ : ℝ := 256 * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) with hσ
  let X : ρ → Δ → (∀ i, Fin (len i + 1) → ι) → ℝ := fun r i ω => ∑ e : Bool, ∑ τ ∈ range (L + 1),
    if τ + T ≤ len i then f r (pos e (ω i) τ) else 0
  suffices h : ∃ ω, hQ.law.weight ω ≠ 0 ∧ (∀ i, ¬ fail S BS N T J len i ω) ∧
      (∀ i j, ¬ clash N T J len i j ω) ∧ ∀ r, ∑ i, X r i ω ≤ θ by
    obtain ⟨ω, h1, h2, h3, h4⟩ := h
    refine ⟨ω, fun i => ?_, h2, h3, h4⟩
    intro h0
    exact h1 (prod_eq_zero (mem_univ i) h0)
  refine select hQ.law (bad₁ := fail S BS N T J len) (bad₂ := clash N T J len) (σ := σ)
    hsm (fun i => (prob_fail hQ hs i).trans ?_) (fun i => prob_clash hQ hs i) (fun j => ?_) (fun i => ?_)
    (fun i j => ?_) X (fun r i => ?_) (m₀ := 2 * ((L + 1 : ℝ) * m₁)) (μ := 16 * ((L + 1 : ℝ) * κ)) (θ := θ)
    (by positivity) (fun r i ω => ?_) (fun r i ω => ?_) (fun r => ?_) hθ
  · -- one failure is less than the common bound
    have e1 : (J : ℝ) * ε ≤ (J : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε
    have e2 : (L + 1 : ℝ) ^ 2 * β ≤ (L + 1 : ℝ) ^ 2 * ((bb + 1) * β) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have e3 : 0 ≤ (J : ℝ) ^ 2 * ε := by positivity
    have e4 : 0 ≤ (L + 1 : ℝ) ^ 2 * β := by positivity
    rw [hσ]; linarith
  · exact (sum_le_sum fun i _ => hQ.law.prob_mono fun ω h => clash_symm hQ hs.symm i j ω h).trans
      (prob_clash hQ hs j)
  · intro ω η he
    have h : ω i = η i := he i (by simp)
    show fail S BS N T J len i ω = fail S BS N T J len i η
    unfold fail; rw [h]
  · intro ω η he
    have h : ω i = η i := he i (by simp)
    have h' : ω j = η j := he j (by simp)
    show clash N T J len i j ω = clash N T J len i j η
    unfold clash; rw [h, h']
  · intro ω η he
    have h : ω i = η i := he i (by simp)
    show X r i ω = X r i η
    simp only [X]; rw [h]
  · exact sum_nonneg fun e _ => sum_nonneg fun τ _ => by split_ifs; exacts [hf0 _ _, le_rfl]
  · calc X r i ω ≤ ∑ _e : Bool, ∑ _τ ∈ range (L + 1), m₁ :=
          sum_le_sum fun e _ => sum_le_sum fun τ _ => by split_ifs; exacts [hf1 _ _, hm₁.le]
      _ = _ := by
          rw [Fintype.sum_bool, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · -- expectations
    have e1 : ∀ i, hQ.law.expect (X r i) = ∑ e : Bool, ∑ τ ∈ range (L + 1),
        hQ.law.expect (fun ω => if τ + T ≤ len i then f r (pos e (ω i) τ) else 0) := fun i => by
      show hQ.law.expect (fun ω => ∑ e : Bool, ∑ τ ∈ range (L + 1),
        if τ + T ≤ len i then f r (pos e (ω i) τ) else 0) = _
      rw [Proofs.expect_sum]
      exact sum_congr rfl fun e _ => Proofs.expect_sum _ _ _
    refine (le_of_eq ((sum_congr rfl fun i _ => e1 i).trans sum_comm)).trans ?_
    have e2 : ∀ (e : Bool), ∀ τ ∈ range (L + 1), ∑ i : Δ, hQ.law.expect
        (fun ω => if τ + T ≤ len i then f r (pos e (ω i) τ) else 0) ≤ 8 * κ := by
      intro e τ hτ
      let s : Finset Δ := univ.filter fun i => τ + T ≤ len i
      calc _ = ∑ i ∈ s, hQ.law.expect (fun ω => f r (pos e (ω i) τ)) := by
            rw [sum_filter]
            refine sum_congr rfl fun i _ => ?_
            by_cases h : τ + T ≤ len i
            · simp only [if_pos h]
            · simp only [if_neg h]; exact hQ.law.expect_const 0
        _ ≤ ∑ i ∈ s, 8 * iterP (dir A e) τ (f r) (en st gl e i) :=
            sum_le_sum fun i hi => hQ.mean_one i e (mem_filter.1 hi).2 (hf0 r)
        _ = 8 * ∑ w, f r w * iterP (dir A (!e)) τ (indS (s.image (en st gl e))) w := by
            rw [← mul_sum, sum_ends e τ (f r) (hQ.en_inj e) s]
        _ ≤ 8 * ∑ w, f r w * iterP (dir A (!e)) τ (indS S) w := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (it_mono (hQ.dir_nonneg _) (fun v => ?_) _ w) (hf0 r w)) (by norm_num)
            unfold indS
            by_cases h : v ∈ s.image (en st gl e)
            · obtain ⟨j, -, rfl⟩ := mem_image.1 h
              rw [if_pos h, if_pos (hQ.en_mem e j)]
            · rw [if_neg h]; split_ifs <;> norm_num
        _ ≤ 8 * κ := mul_le_mul_of_nonneg_left (hκ r (!e) τ (by have := mem_range.1 hτ; omega)) (by norm_num)
    calc _ ≤ ∑ _e : Bool, ∑ _τ ∈ range (L + 1), 8 * κ := by
          refine sum_le_sum fun e _ => ?_
          exact (le_of_eq sum_comm).trans (sum_le_sum fun τ hτ => e2 e τ hτ)
      _ = _ := by
          rw [Fintype.sum_bool, sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end

end Combined.Paths
