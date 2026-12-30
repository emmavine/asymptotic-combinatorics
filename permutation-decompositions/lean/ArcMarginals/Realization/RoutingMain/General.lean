module

public import ArcMarginals.Realization.Network.Routing
public import ArcMarginals.Toolbox.Paths.Draw

@[expose] public section

/-!
# The routing lemma for an arbitrary family of demands
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Realization.RoutingMain

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Mix Toolbox.Proofs Toolbox.Paths

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ]

/-- Substochastic matrices, stable by transposition. -/
structure Mats (U : κ → ι → ι → ℝ) (tr : κ → κ) : Prop where
  nonneg : ∀ k x y, 0 ≤ U k x y
  row : ∀ k x, ∑ y, U k x y ≤ 1
  transpose : ∀ k x y, U (tr k) x y = U k y x
  tr_tr : ∀ k, tr (tr k) = k

lemma indS_nn (W : Finset ι) (v : ι) : 0 ≤ indS W v := by
  unfold indS; split_ifs <;> norm_num

/-- One random walk to be drawn, with its two halves. -/
structure Demand (U : κ → ι → ι → ℝ) (S : Finset ι) (L : ℕ) where
  Om : Type
  [fin : Fintype Om]
  [dec : DecidableEq Om]
  p : Om → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_sum : ∑ ω, p ω = 1
  /-- the fixed end of the half `e` -/
  st : Bool → ι
  mat : Bool → κ
  /-- the half `e` has at least `τ` steps -/
  live : Bool → Om → ℕ → Prop
  /-- position after `τ` steps of the half `e` -/
  pos : Bool → Om → ℕ → ι
  st_mem : ∀ e, st e ∈ S
  pos_zero : ∀ e ω, p ω ≠ 0 → live e ω 0 → pos e ω 0 = st e
  live_le : ∀ e ω τ, live e ω τ → τ ≤ L
  live_mono : ∀ e ω τ q, live e ω (τ + q) → live e ω τ
  step : ∀ e ω τ, p ω ≠ 0 → live e ω (τ + 1) → U (mat e) (pos e ω τ) (pos e ω (τ + 1)) ≠ 0
  one : ∀ e τ (φ : ι → ℝ), (∀ v, 0 ≤ φ v) →
    ∑ ω, p ω * (if live e ω τ then φ (pos e ω τ) else 0) ≤ 8 * iterP (U (mat e)) τ φ (st e)
  two : ∀ e τ q (ψ : ι → ι → ℝ), (∀ v w, 0 ≤ ψ v w) →
    ∑ ω, p ω * (if live e ω (τ + q) then ψ (pos e ω τ) (pos e ω (τ + q)) else 0) ≤
      8 * iterP (U (mat e)) τ (fun v => iterP (U (mat e)) q (ψ v) v) (st e)

attribute [instance] Demand.fin Demand.dec

variable {U : κ → ι → ι → ℝ} {tr : κ → κ} {S BS : Finset ι} {N : ι → ι → Prop} {L J bb μ : ℕ} {ε β : ℝ}
  {Δ : Type} [Fintype Δ]

/-- Each point is the end of at most `μ` halves. -/
def Mult (Q : Δ → Demand U S L) (μ : ℕ) : Prop :=
  ∀ x, (univ.filter fun a : Δ × Bool => (Q a.1).st a.2 = x).card ≤ μ

/-- Smallness of the products. `N` stands for "close to each other". -/
structure Smallness (U : κ → ι → ι → ℝ) (S BS : Finset ι) (N : ι → ι → Prop) (J bb : ℕ) (ε β : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  β_nonneg : 0 ≤ β
  symm : ∀ x y, N x y → N y x
  one : ∀ k k' τ τ' x, 1 ≤ τ + τ' → τ + τ' < J → iterP (U k) τ (iterP (U k') τ' (indS S)) x ≤ ε
  far : ∀ k k' τ τ' x, J ≤ τ + τ' → iterP (U k) τ (iterP (U k') τ' (indS S)) x ≤ β
  ball : ∀ k τ x, J ≤ τ → iterP (U k) τ (indS BS) x ≤ β
  back : ∀ k τ x, J ≤ τ → iterP (U k) τ (fun w => if N x w then 1 else 0) x ≤ β
  card : ∀ z, (univ.filter fun w => N z w).card ≤ bb

/-- Common bound of a product of `τ ≥ 1` steps on `S`. -/
noncomputable def G (J : ℕ) (ε β : ℝ) (τ : ℕ) : ℝ := (if τ < J then ε else 0) + β

lemma Smallness.g_nonneg (hs : Smallness U S BS N J bb ε β) (τ : ℕ) : 0 ≤ G J ε β τ := by
  have := hs.ε_nonneg; have := hs.β_nonneg
  unfold G; split_ifs <;> linarith

lemma Smallness.le_g (hs : Smallness U S BS N J bb ε β) (k k' : κ) (τ τ' : ℕ) (x : ι) (h : 1 ≤ τ + τ') :
    iterP (U k) τ (iterP (U k') τ' (indS S)) x ≤ G J ε β (τ + τ') := by
  unfold G
  by_cases hJ : τ + τ' < J
  · rw [if_pos hJ]; linarith [hs.one k k' τ τ' x h hJ, hs.β_nonneg]
  · rw [if_neg hJ, zero_add]; exact hs.far k k' τ τ' x (not_lt.1 hJ)

/-- The product law of the walks. -/
noncomputable def law (Q : Δ → Demand U S L) : FinProd where
  ι := Δ
  instDι := Classical.decEq Δ
  Ω i := (Q i).Om
  p i := (Q i).p
  p_nonneg i := (Q i).p_nonneg
  p_sum i := (Q i).p_sum

/-- Failure of one demand. -/
def fail (Q : Δ → Demand U S L) (BS : Finset ι) (N : ι → ι → Prop) (J : ℕ) (i : Δ) (ω : ∀ i, (Q i).Om) : Prop :=
  (∃ e τ, 1 ≤ τ ∧ (Q i).live e (ω i) τ ∧ (Q i).pos e (ω i) τ ∈ S) ∨
  (∃ e τ, J ≤ τ ∧ (Q i).live e (ω i) τ ∧ (Q i).pos e (ω i) τ ∈ BS) ∨
  ∃ e τ q, J ≤ q ∧ (Q i).live e (ω i) (τ + q) ∧ N ((Q i).pos e (ω i) τ) ((Q i).pos e (ω i) (τ + q))

/-- Conflict of two demands. -/
def clash (Q : Δ → Demand U S L) (N : ι → ι → Prop) (J : ℕ) (i j : Δ) (ω : ∀ i, (Q i).Om) : Prop :=
  i ≠ j ∧ ∃ e τ e' τ', 1 ≤ τ ∧ 1 ≤ τ' ∧ (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' ∧
    ((Q i).pos e (ω i) τ = (Q j).pos e' (ω j) τ' ∨
      (J ≤ τ ∧ J ≤ τ' ∧ N ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ')))

variable (Q : Δ → Demand U S L)

lemma mean_one (i : Δ) (e : Bool) (τ : ℕ) {φ : ι → ℝ} (hφ : ∀ v, 0 ≤ φ v) :
    (law Q).expect (fun ω => if (Q i).live e (ω i) τ then φ ((Q i).pos e (ω i) τ) else 0) ≤
      8 * iterP (U ((Q i).mat e)) τ φ ((Q i).st e) := by
  have h := ExpectTools.expect_coord (law Q) i fun a : (Q i).Om => if (Q i).live e a τ then φ ((Q i).pos e a τ) else 0
  refine (le_of_eq h).trans ?_
  exact (Q i).one e τ φ hφ

lemma mean_two (i : Δ) (e : Bool) (τ q : ℕ) {ψ : ι → ι → ℝ} (hψ : ∀ v w, 0 ≤ ψ v w) :
    (law Q).expect (fun ω => if (Q i).live e (ω i) (τ + q) then
      ψ ((Q i).pos e (ω i) τ) ((Q i).pos e (ω i) (τ + q)) else 0) ≤
      8 * iterP (U ((Q i).mat e)) τ (fun v => iterP (U ((Q i).mat e)) q (ψ v) v) ((Q i).st e) := by
  have h := ExpectTools.expect_coord (law Q) i fun a : (Q i).Om =>
    if (Q i).live e a (τ + q) then ψ ((Q i).pos e a τ) ((Q i).pos e a (τ + q)) else 0
  refine (le_of_eq h).trans ?_
  exact (Q i).two e τ q ψ hψ

variable (hU : Mats U tr)
include hU

/-- Two different demands are independent. -/
lemma mean_pair {i j : Δ} (hij : i ≠ j) (e e' : Bool) (τ τ' : ℕ) {ψ : ι → ι → ℝ} (hψ : ∀ v w, 0 ≤ ψ v w) :
    (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
      ψ ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0) ≤
      64 * iterP (U ((Q i).mat e)) τ (fun z => iterP (U ((Q j).mat e')) τ' (ψ z) ((Q j).st e')) ((Q i).st e) := by
  set c : ι → ℝ := fun z => iterP (U ((Q j).mat e')) τ' (ψ z) ((Q j).st e') with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z => it_nonneg (hU.nonneg _) (hψ z) _ _
  set f : ι → (law Q).Outcome → ℝ := fun z ω =>
    if (Q i).live e (ω i) τ then (if (Q i).pos e (ω i) τ = z then 1 else 0) else 0 with hf
  set g : ι → (law Q).Outcome → ℝ := fun z ω =>
    if (Q j).live e' (ω j) τ' then ψ z ((Q j).pos e' (ω j) τ') else 0 with hg
  have h1 : ∀ ω : (law Q).Outcome, (if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
      ψ ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0) = ∑ z, f z ω * g z ω := fun ω => by
    simp only [hf, hg]
    by_cases a : (Q i).live e (ω i) τ
    · simp only [a, true_and, if_true, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, if_pos (mem_univ _)]
    · simp [a]
  have h2 : ∀ z, (law Q).expect (fun ω => f z ω * g z ω) = (law Q).expect (f z) * (law Q).expect (g z) := by
    intro z
    refine (law Q).expect_independent (S := ({i} : Finset Δ)) (T := ({j} : Finset Δ)) ?_ ?_ ?_
    · intro ω η he
      have h3 : ω i = η i := he i (mem_coe.2 (mem_singleton_self i))
      simp only [hf]; rw [h3]
    · intro ω η he
      have h3 : ω j = η j := he j (mem_coe.2 (mem_singleton_self j))
      simp only [hg]; rw [h3]
    · exact Finset.disjoint_singleton.2 hij
  calc (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        ψ ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0)
      = ∑ z, (law Q).expect (f z) * (law Q).expect (g z) := by
        rw [(law Q).expect_congr h1, Proofs.expect_sum]
        exact sum_congr rfl fun z _ => h2 z
    _ ≤ ∑ z, (law Q).expect (f z) * (8 * c z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mean_one Q j e' τ' (hψ z))
          (expect_nonneg _ fun ω => by simp only [hf]; split_ifs <;> norm_num)
    _ = 8 * (law Q).expect (fun ω => if (Q i).live e (ω i) τ then c ((Q i).pos e (ω i) τ) else 0) := by
        have h3 : ∀ ω : (law Q).Outcome, (if (Q i).live e (ω i) τ then c ((Q i).pos e (ω i) τ) else 0) =
            ∑ z, c z * f z ω := fun ω => by
          simp only [hf]
          by_cases a : (Q i).live e (ω i) τ
          · simp only [a, if_true, mul_ite, mul_one, mul_zero]
            rw [sum_ite_eq, if_pos (mem_univ _)]
          · simp [a]
        rw [(law Q).expect_congr h3, Proofs.expect_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [Proofs.expect_smul]; ring
    _ ≤ 8 * (8 * iterP (U ((Q i).mat e)) τ c ((Q i).st e)) :=
        mul_le_mul_of_nonneg_left (mean_one Q i e τ hc0) (by norm_num)
    _ = _ := by ring

/-- Summing over the ends reverses the walk. -/
lemma sum_st {μ : ℕ} (hμ : Mult Q μ) (τ : ℕ) {φ : ι → ℝ} (hφ : ∀ v, 0 ≤ φ v) (s : Finset (Δ × Bool)) :
    ∑ a ∈ s, iterP (U ((Q a.1).mat a.2)) τ φ ((Q a.1).st a.2) ≤
      (μ : ℝ) * ∑ k, ∑ w, φ w * iterP (U (tr k)) τ (indS S) w := by
  have flip : ∀ (k : κ) (x y : ι), powM (U k) τ x y = powM (U (tr k)) τ y x := by
    intro k x y
    have e : U (tr k) = fun x y => U k y x := funext fun x => funext fun y => hU.transpose k x y
    rw [e]
    convert (powM_rev (U k) τ y x).symm using 3
  have pn : ∀ (k : κ) (x y : ι), 0 ≤ powM (U k) τ x y := fun k x y =>
    it_nonneg (hU.nonneg k) (fun v => indS_nn _ v) _ _
  have each : ∀ a ∈ s, iterP (U ((Q a.1).mat a.2)) τ φ ((Q a.1).st a.2) ≤
      ∑ k, iterP (U k) τ φ ((Q a.1).st a.2) := fun a _ =>
    single_le_sum (f := fun k => iterP (U k) τ φ ((Q a.1).st a.2))
      (fun k _ => it_nonneg (hU.nonneg k) hφ _ _) (mem_univ _)
  refine (sum_le_sum each).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h0 : ∀ x, 0 ≤ iterP (U k) τ φ x := it_nonneg (hU.nonneg k) hφ τ
  have h1 : ∑ a ∈ s, iterP (U k) τ φ ((Q a.1).st a.2) ≤ (μ : ℝ) * ∑ x ∈ S, iterP (U k) τ φ x := by
    have maps : ∀ a ∈ s, (Q a.1).st a.2 ∈ S := fun a _ => (Q a.1).st_mem a.2
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun a ha => ?_).trans (hμ x))) (h0 x)
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
  refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
  simp only [iterP_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  unfold indS
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]
  exact sum_congr rfl fun x _ => (mul_comm _ _).trans (congrArg (φ w * ·) (by convert flip k x w))

variable (hs : Smallness U S BS N J bb ε β)
include hs

lemma prob_fail (i : Δ) : (law Q).prob (fail Q BS N J i) ≤
    16 * (J * ε) + 48 * ((L + 1 : ℝ) ^ 2 * β) := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  let V : Finset (Bool × ℕ) := univ ×ˢ range (L + 1)
  let V' : Finset (Bool × ℕ × ℕ) := univ ×ˢ (range (L + 1) ×ˢ range (L + 1))
  have hcov : ∀ ω : (law Q).Outcome, fail Q BS N J i ω →
      ((∃ a ∈ V, 1 ≤ a.2 ∧ (Q i).live a.1 (ω i) a.2 ∧ (Q i).pos a.1 (ω i) a.2 ∈ S) ∨
        ∃ a ∈ V, J ≤ a.2 ∧ (Q i).live a.1 (ω i) a.2 ∧ (Q i).pos a.1 (ω i) a.2 ∈ BS) ∨
        ∃ a ∈ V', J ≤ a.2.2 ∧ (Q i).live a.1 (ω i) (a.2.1 + a.2.2) ∧
          N ((Q i).pos a.1 (ω i) a.2.1) ((Q i).pos a.1 (ω i) (a.2.1 + a.2.2)) := by
    rintro ω (⟨e, τ, h1, h2, h3⟩ | ⟨e, τ, h1, h2, h3⟩ | ⟨e, τ, q, h1, h2, h3⟩)
    · have := (Q i).live_le _ _ _ h2
      exact Or.inl (Or.inl ⟨(e, τ), mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩, h1, h2, h3⟩)
    · have := (Q i).live_le _ _ _ h2
      exact Or.inl (Or.inr ⟨(e, τ), mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩, h1, h2, h3⟩)
    · have := (Q i).live_le _ _ _ h2
      exact Or.inr ⟨(e, τ, q), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_range.2 (show τ < L + 1 by omega),
        mem_range.2 (show q < L + 1 by omega)⟩⟩, h1, h2, h3⟩
  -- one instant in a set, after `τ` steps
  have inst : ∀ (e : Bool) (τ : ℕ) (W : Finset ι), (law Q).prob (fun ω => (Q i).live e (ω i) τ ∧
      (Q i).pos e (ω i) τ ∈ W) ≤ 8 * iterP (U ((Q i).mat e)) τ (indS W) ((Q i).st e) := by
    intro e τ W
    rw [(law Q).prob_eq_expect]
    refine le_trans (le_of_eq ((law Q).expect_congr fun ω => ?_)) (mean_one Q i e τ (indS_nn W))
    unfold indS
    by_cases a : (Q i).live e (ω i) τ <;> by_cases b : (Q i).pos e (ω i) τ ∈ W <;> simp [a, b]
  refine ((law Q).prob_mono hcov).trans ((ProbTools.prob_or_le (law Q) _ _).trans
    ((add_le_add ((ProbTools.prob_or_le (law Q) _ _).trans (add_le_add (ProbTools.prob_exists_le (law Q) _ _)
      (ProbTools.prob_exists_le (law Q) _ _))) (ProbTools.prob_exists_le (law Q) _ _)).trans ?_))
  have p1 : ∑ a ∈ V, (law Q).prob (fun ω => 1 ≤ a.2 ∧ (Q i).live a.1 (ω i) a.2 ∧ (Q i).pos a.1 (ω i) a.2 ∈ S) ≤
      16 * (J * ε) + 16 * ((L + 1 : ℝ) * β) := by
    calc _ ≤ ∑ a ∈ V, 8 * G J ε β a.2 := by
          refine sum_le_sum fun a _ => prob_and_le _ (mul_nonneg (by norm_num) (hs.g_nonneg _)) fun h => ?_
          refine (inst a.1 a.2 S).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact hs.le_g ((Q i).mat a.1) ((Q i).mat a.1) a.2 0 _ (by omega)
      _ = 16 * ∑ τ ∈ range (L + 1), G J ε β τ := by
          rw [sum_product, Fintype.sum_bool, ← mul_sum]; ring
      _ ≤ 16 * (J * ε + (L + 1 : ℝ) * β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          unfold G
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          push_cast
          linarith [sum_lt_le (L + 1) J hε]
      _ = _ := by ring
  have p2 : ∑ a ∈ V, (law Q).prob (fun ω => J ≤ a.2 ∧ (Q i).live a.1 (ω i) a.2 ∧ (Q i).pos a.1 (ω i) a.2 ∈ BS) ≤
      16 * ((L + 1 : ℝ) * β) := by
    calc _ ≤ ∑ _a ∈ V, 8 * β := by
          refine sum_le_sum fun a _ => prob_and_le _ (by positivity) fun h => ?_
          exact (inst a.1 a.2 BS).trans (mul_le_mul_of_nonneg_left (hs.ball _ a.2 _ h) (by norm_num))
      _ = _ := by
          rw [sum_const, card_product, card_range, nsmul_eq_mul, card_univ, Fintype.card_bool]
          push_cast; ring
  have p3 : ∑ a ∈ V', (law Q).prob (fun ω => J ≤ a.2.2 ∧ (Q i).live a.1 (ω i) (a.2.1 + a.2.2) ∧
      N ((Q i).pos a.1 (ω i) a.2.1) ((Q i).pos a.1 (ω i) (a.2.1 + a.2.2))) ≤ 16 * ((L + 1 : ℝ) ^ 2 * β) := by
    calc _ ≤ ∑ _a ∈ V', 8 * β := by
          refine sum_le_sum fun a _ => prob_and_le _ (by positivity) fun h => ?_
          rw [(law Q).prob_eq_expect]
          refine le_trans (le_of_eq ((law Q).expect_congr fun ω => ?_))
            ((mean_two Q i a.1 a.2.1 a.2.2 (ψ := fun v w => if N v w then 1 else 0)
              fun v w => by split_ifs <;> norm_num).trans ?_)
          · by_cases c : (Q i).live a.1 (ω i) (a.2.1 + a.2.2) <;>
              by_cases d : N ((Q i).pos a.1 (ω i) a.2.1) ((Q i).pos a.1 (ω i) (a.2.1 + a.2.2)) <;> simp [c, d]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact it_le (hU.nonneg _) (hU.row _) hβ (fun v => hs.back _ a.2.2 v h) _ _
      _ = _ := by
          rw [sum_const, card_product, card_product, card_range, nsmul_eq_mul, card_univ, Fintype.card_bool]
          push_cast; ring
  have h1 : (L + 1 : ℝ) * β ≤ (L + 1 : ℝ) ^ 2 * β := by
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Sum over the other demands, at fixed instants. -/
lemma sum_clash (hμ : Mult Q μ) (i : Δ) (e e' : Bool) (τ τ' : ℕ) (h1 : 1 ≤ τ) :
    ∑ j, (law Q).prob (fun ω => i ≠ j ∧ (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' ∧
      ((Q i).pos e (ω i) τ = (Q j).pos e' (ω j) τ' ∨
        (J ≤ τ ∧ J ≤ τ' ∧ N ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ')))) ≤
      64 * μ * Fintype.card κ * (G J ε β (τ + τ') + bb * β) := by
  have hβ := hs.β_nonneg
  let s : Finset Δ := univ.filter fun j => i ≠ j
  -- one pair of instants, for a general test
  have key : ∀ ψ : ι → ι → ℝ, (∀ v w, 0 ≤ ψ v w) →
      ∑ j ∈ s, (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        ψ ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0) ≤
        64 * μ * ∑ k, iterP (U ((Q i).mat e)) τ (fun z => ∑ w, ψ z w * iterP (U (tr k)) τ' (indS S) w)
          ((Q i).st e) := by
    intro ψ hψ
    calc _ ≤ ∑ j ∈ s, 64 * iterP (U ((Q i).mat e)) τ
          (fun z => iterP (U ((Q j).mat e')) τ' (ψ z) ((Q j).st e')) ((Q i).st e) :=
          sum_le_sum fun j hj => mean_pair Q hU (mem_filter.1 hj).2 e e' τ τ' hψ
      _ = 64 * iterP (U ((Q i).mat e)) τ
          (fun z => ∑ j ∈ s, iterP (U ((Q j).mat e')) τ' (ψ z) ((Q j).st e')) ((Q i).st e) := by
            rw [← mul_sum, it_sum s (fun j z => iterP (U ((Q j).mat e')) τ' (ψ z) ((Q j).st e')) τ]
      _ ≤ 64 * iterP (U ((Q i).mat e)) τ
          (fun z => (μ : ℝ) * ∑ k, ∑ w, ψ z w * iterP (U (tr k)) τ' (indS S) w) ((Q i).st e) := by
            refine mul_le_mul_of_nonneg_left (it_mono (hU.nonneg _) (fun z => ?_) _ _) (by norm_num)
            have inj : Set.InjOn (fun j => (j, e')) (s : Set Δ) := fun a _ b _ h => (Prod.ext_iff.1 h).1
            have h := sum_st Q hU hμ τ' (hψ z) (s.image fun j => (j, e'))
            rwa [sum_image inj] at h
      _ = _ := by
            have e1 : (fun z => (μ : ℝ) * ∑ k, ∑ w, ψ z w * iterP (U (tr k)) τ' (indS S) w) =
                fun z => ∑ k, (μ : ℝ) * ∑ w, ψ z w * iterP (U (tr k)) τ' (indS S) w :=
              funext fun z => mul_sum _ _ _
            rw [e1, it_sum, mul_assoc, mul_sum _ _ (μ : ℝ)]
            congr 1
            refine sum_congr rfl fun k _ => ?_
            exact it_smul _ _ _ _
  have split : ∑ j, (law Q).prob (fun ω => i ≠ j ∧ (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' ∧
      ((Q i).pos e (ω i) τ = (Q j).pos e' (ω j) τ' ∨
        (J ≤ τ ∧ J ≤ τ' ∧ N ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ')))) ≤
      ∑ j ∈ s, (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        (fun v w => if v = w then (1 : ℝ) else 0) ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0) +
      ∑ j ∈ s, (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        (fun v w => if J ≤ τ ∧ J ≤ τ' ∧ N v w then (1 : ℝ) else 0) ((Q i).pos e (ω i) τ)
          ((Q j).pos e' (ω j) τ') else 0) := by
    rw [← sum_add_distrib, sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases h : i ≠ j
    swap
    · rw [if_neg h]
      exact prob_and_le _ le_rfl fun h' => absurd h' h
    rw [if_pos h, (law Q).prob_eq_expect, ← expect_add]
    refine expect_mono (law Q) fun ω => ?_
    beta_reduce
    split_ifs <;> simp_all
  refine split.trans ?_
  have t1 : ∑ j ∈ s, (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        (fun v w => if v = w then (1 : ℝ) else 0) ((Q i).pos e (ω i) τ) ((Q j).pos e' (ω j) τ') else 0) ≤
      64 * μ * Fintype.card κ * G J ε β (τ + τ') := by
    refine (key (fun v w => if v = w then (1 : ℝ) else 0) fun v w => by split_ifs <;> norm_num).trans ?_
    rw [mul_assoc (64 * (μ : ℝ)) (Fintype.card κ : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_card_nsmul univ _ (G J ε β (τ + τ')) fun k _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, card_univ])
    have e1 : (fun z => ∑ w, (if z = w then (1 : ℝ) else 0) * iterP (U (tr k)) τ' (indS S) w) =
        iterP (U (tr k)) τ' (indS S) := by
      funext z; simp only [ite_mul, one_mul, zero_mul]; rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [e1]
    exact hs.le_g _ _ τ τ' _ (by omega)
  have t2 : ∑ j ∈ s, (law Q).expect (fun ω => if (Q i).live e (ω i) τ ∧ (Q j).live e' (ω j) τ' then
        (fun v w => if J ≤ τ ∧ J ≤ τ' ∧ N v w then (1 : ℝ) else 0) ((Q i).pos e (ω i) τ)
          ((Q j).pos e' (ω j) τ') else 0) ≤ 64 * μ * Fintype.card κ * (bb * β) := by
    refine (key (fun v w => if J ≤ τ ∧ J ≤ τ' ∧ N v w then (1 : ℝ) else 0) fun v w => by split_ifs <;> norm_num).trans ?_
    rw [mul_assoc (64 * (μ : ℝ)) (Fintype.card κ : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_card_nsmul univ _ (bb * β) fun k _ => ?_).trans_eq (by rw [nsmul_eq_mul, card_univ])
    refine it_le (hU.nonneg _) (hU.row _) (by positivity) (fun z => ?_) _ _
    by_cases hJ : J ≤ τ ∧ J ≤ τ'
    · simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      calc _ ≤ ∑ _w ∈ univ.filter (fun w => J ≤ τ ∧ J ≤ τ' ∧ N z w), β := by
            refine sum_le_sum fun w _ => ?_
            have h := hs.far (tr k) (tr k) 0 τ' w (by omega)
            exact h
        _ ≤ bb * β := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun w hw => ?_).trans (hs.card z))) hβ
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2.2⟩
    · refine le_trans (le_of_eq (sum_eq_zero fun w _ => ?_)) (by positivity)
      rw [if_neg fun h => hJ ⟨h.1, h.2.1⟩, zero_mul]
  refine (add_le_add t1 t2).trans_eq (by ring)

lemma prob_clash (hμ : Mult Q μ) (i : Δ) : ∑ j, (law Q).prob (clash Q N J i j) ≤
    256 * μ * Fintype.card κ * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  let V : Finset ((Bool × ℕ) × (Bool × ℕ)) := (univ ×ˢ range (L + 1)) ×ˢ (univ ×ˢ range (L + 1))
  have h1 : ∀ j, (law Q).prob (clash Q N J i j) ≤ ∑ a ∈ V, (law Q).prob (fun ω =>
      (1 ≤ a.1.2 ∧ 1 ≤ a.2.2) ∧ (i ≠ j ∧ (Q i).live a.1.1 (ω i) a.1.2 ∧ (Q j).live a.2.1 (ω j) a.2.2 ∧
        ((Q i).pos a.1.1 (ω i) a.1.2 = (Q j).pos a.2.1 (ω j) a.2.2 ∨ (J ≤ a.1.2 ∧ J ≤ a.2.2 ∧
          N ((Q i).pos a.1.1 (ω i) a.1.2) ((Q j).pos a.2.1 (ω j) a.2.2))))) := by
    intro j
    refine le_trans ((law Q).prob_mono fun ω h => ?_) (ProbTools.prob_exists_le (law Q) V _)
    obtain ⟨hij, e, τ, e', τ', a1, a2, h2, h3, h4⟩ := h
    have := (Q i).live_le _ _ _ h2
    have := (Q j).live_le _ _ _ h3
    exact ⟨((e, τ), (e', τ')), mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by omega)⟩,
      mem_product.2 ⟨mem_univ _, mem_range.2 (show τ' < L + 1 by omega)⟩⟩, ⟨a1, a2⟩, hij, h2, h3, h4⟩
  set C : ℝ := 64 * μ * Fintype.card κ with hC
  have C0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ j, ∑ a ∈ V, _ := sum_le_sum fun j _ => h1 j
    _ = ∑ a ∈ V, ∑ j, (law Q).prob (fun ω =>
      (1 ≤ a.1.2 ∧ 1 ≤ a.2.2) ∧ (i ≠ j ∧ (Q i).live a.1.1 (ω i) a.1.2 ∧ (Q j).live a.2.1 (ω j) a.2.2 ∧
        ((Q i).pos a.1.1 (ω i) a.1.2 = (Q j).pos a.2.1 (ω j) a.2.2 ∨ (J ≤ a.1.2 ∧ J ≤ a.2.2 ∧
          N ((Q i).pos a.1.1 (ω i) a.1.2) ((Q j).pos a.2.1 (ω j) a.2.2))))) := sum_comm
    _ ≤ ∑ a ∈ V, C * ((if a.1.2 + a.2.2 < J then ε else 0) + (β + bb * β)) := by
        refine sum_le_sum fun a _ => ?_
        by_cases h : 1 ≤ a.1.2 ∧ 1 ≤ a.2.2
        · refine (sum_le_sum fun j _ => (law Q).prob_mono fun ω h => h.2).trans ?_
          refine (sum_clash Q hU hs hμ i a.1.1 a.2.1 a.1.2 a.2.2 h.1).trans_eq ?_
          rw [hC]; unfold G; ring
        · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (mul_nonneg C0 (add_nonneg
            (by split_ifs; exacts [hε, le_rfl]) (by positivity)))
          exact le_antisymm (prob_and_le _ le_rfl fun c => absurd c h) ((law Q).prob_nonneg _)
    _ = 4 * C * ∑ τ ∈ range (L + 1), ∑ τ' ∈ range (L + 1), ((if τ + τ' < J then ε else 0) + (β + bb * β)) := by
        rw [sum_product, sum_product, Fintype.sum_bool]
        simp only [sum_product, Fintype.sum_bool, ← mul_add, ← mul_sum, ← sum_add_distrib]
        rw [mul_assoc (4 : ℝ), mul_left_comm (4 : ℝ), mul_sum _ _ (4 : ℝ)]
        congr 1
        refine sum_congr rfl fun τ _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun τ' _ => by ring
    _ ≤ 4 * C * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h2 : ∀ τ, ∑ τ' ∈ range (L + 1), ((if τ + τ' < J then ε else 0) + (β + bb * β)) ≤
            (if τ < J then J * ε else 0) + (L + 1 : ℝ) * ((bb + 1) * β) := by
          intro τ
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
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
    _ = _ := by rw [hC]; ring

omit hU hs in
lemma clash_symm (hN : ∀ x y, N x y → N y x) (i j : Δ) (ω : ∀ i, (Q i).Om) (h : clash Q N J i j ω) :
    clash Q N J j i ω := by
  obtain ⟨hij, e, τ, e', τ', a1, a2, h2, h3, h4⟩ := h
  refine ⟨hij.symm, e', τ', e, τ, a2, a1, h3, h2, ?_⟩
  rcases h4 with h | ⟨h5, h6, h7⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h6, h5, hN _ _ h7⟩

omit hU hs

/-- The points visited by the demand `i`. -/
noncomputable def pts (ω : ∀ i, (Q i).Om) (i : Δ) : Finset ι :=
  univ.filter fun x => ∃ e τ, (Q i).live e (ω i) τ ∧ (Q i).pos e (ω i) τ = x

/-- All the visited points. -/
noncomputable def allPts (ω : ∀ i, (Q i).Om) : Finset ι := univ.biUnion (pts Q ω)

lemma mem_pts {ω : ∀ i, (Q i).Om} {i : Δ} {x : ι} :
    x ∈ pts Q ω i ↔ ∃ e τ, (Q i).live e (ω i) τ ∧ (Q i).pos e (ω i) τ = x := by
  simp [pts]

/-- The properties of an outcome with no failure and no conflict. -/
structure Success (BS : Finset ι) (N : ι → ι → Prop) (J μ : ℕ) (ω : ∀ i, (Q i).Om) : Prop where
  pos_prob : ∀ i, (Q i).p (ω i) ≠ 0
  ok : ∀ i, ¬ fail Q BS N J i ω
  free : ∀ i j, ¬ clash Q N J i j ω

variable {Q}

/-- (a): a visit to `S` is the end of its half. -/
lemma Success.visit_S {ω : ∀ i, (Q i).Om} (h : Success Q BS N J μ ω) {i : Δ} {e : Bool} {τ : ℕ}
    (hl : (Q i).live e (ω i) τ) (hS : (Q i).pos e (ω i) τ ∈ S) : τ = 0 ∧ (Q i).pos e (ω i) τ = (Q i).st e := by
  have h0 : τ = 0 := by
    by_contra c
    exact h.ok i (Or.inl ⟨e, τ, by omega, hl, hS⟩)
  subst h0
  exact ⟨rfl, (Q i).pos_zero e _ (h.pos_prob i) hl⟩

/-- (a): two demands meet only in `S`. -/
lemma Success.disjoint {ω : ∀ i, (Q i).Om} (h : Success Q BS N J μ ω) {i j : Δ} (hij : i ≠ j) {x : ι}
    (hi : x ∈ pts Q ω i) (hj : x ∈ pts Q ω j) : x ∈ S := by
  obtain ⟨e, τ, l, p⟩ := (mem_pts Q).1 hi
  obtain ⟨e', τ', l', p'⟩ := (mem_pts Q).1 hj
  rcases Nat.eq_zero_or_pos τ with z | z
  · subst z
    rw [← p, (Q i).pos_zero e _ (h.pos_prob i) l]; exact (Q i).st_mem e
  rcases Nat.eq_zero_or_pos τ' with z' | z'
  · subst z'
    rw [← p', (Q j).pos_zero e' _ (h.pos_prob j) l']; exact (Q j).st_mem e'
  exact absurd ⟨hij, e, τ, e', τ', z, z', l, l', Or.inl (p.trans p'.symm)⟩ (h.free i j)

/-- (b): the neighbourhood `BS` of `S` is met only in the first `J` steps. -/
lemma Success.near_BS {ω : ∀ i, (Q i).Om} (h : Success Q BS N J μ ω) {i : Δ} {e : Bool} {τ : ℕ}
    (hl : (Q i).live e (ω i) τ) (hB : (Q i).pos e (ω i) τ ∈ BS) : τ < J := by
  by_contra c
  exact h.ok i (Or.inr (Or.inl ⟨e, τ, by omega, hl, hB⟩))

/-- (b): boundedly many visited points in a set of pairwise close points. `T` contains the ends of the halves
which meet the set in their first `J` steps. -/
lemma Success.card_le {ω : ∀ i, (Q i).Om} (h : Success Q BS N J μ ω) (hμ : Mult Q μ) (hJ : 1 ≤ J)
    (W T : Finset ι) (close : ∀ w ∈ W, ∀ w' ∈ W, N w w')
    (early : ∀ i e τ, τ < J → (Q i).live e (ω i) τ → (Q i).pos e (ω i) τ ∈ W → (Q i).st e ∈ T) :
    (W ∩ allPts Q ω).card ≤ μ * T.card * J + 2 * J := by
  -- the early visits
  set I : Finset (Δ × Bool) := univ.filter fun a => (Q a.1).st a.2 ∈ T with hI
  have cI : I.card ≤ μ * T.card := by
    have : I ⊆ T.biUnion fun x => univ.filter fun a : Δ × Bool => (Q a.1).st a.2 = x := fun a ha =>
      mem_biUnion.2 ⟨_, (mem_filter.1 ha).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ μ fun x _ => hμ x).trans_eq ?_)
    exact mul_comm _ _
  set E : Finset ι := I.biUnion fun a => (range J).image fun τ => (Q a.1).pos a.2 (ω a.1) τ with hE
  have cE : E.card ≤ μ * T.card * J := by
    refine (card_biUnion_le_card_mul _ _ J fun a _ => ?_).trans (Nat.mul_le_mul_right _ cI)
    exact card_image_le.trans (card_range J).le
  -- the late visits
  set late : Δ → Bool → ℕ → Prop := fun i e τ =>
    J ≤ τ ∧ (Q i).live e (ω i) τ ∧ (Q i).pos e (ω i) τ ∈ W with hlate
  have one : ∀ i j e e' τ τ', late i e τ → late j e' τ' → i = j := by
    intro i j e e' τ τ' a b
    by_contra ne
    exact h.free i j ⟨ne, e, τ, e', τ', by have := a.1; omega, by have := b.1; omega, a.2.1, b.2.1,
      Or.inr ⟨a.1, b.1, close _ a.2.2 _ b.2.2⟩⟩
  have window : ∀ i e, ∃ m, ∀ τ, late i e τ → τ ∈ Ico m (m + J) := by
    intro i e
    by_cases ex : ∃ τ, late i e τ
    · refine ⟨Nat.find ex, fun τ a => mem_Ico.2 ⟨Nat.find_min' ex a, ?_⟩⟩
      by_contra c
      have b := Nat.find_spec ex
      have le := Nat.find_min' ex a
      have eq : Nat.find ex + (τ - Nat.find ex) = τ := by omega
      exact h.ok i (Or.inr (Or.inr ⟨e, Nat.find ex, τ - Nat.find ex, by omega, by rw [eq]; exact a.2.1,
        by rw [eq]; exact close _ b.2.2 _ a.2.2⟩))
    · exact ⟨0, fun τ a => absurd ⟨τ, a⟩ ex⟩
  have cover : ∃ F : Finset ι, F.card ≤ 2 * J ∧ ∀ i e τ, late i e τ → (Q i).pos e (ω i) τ ∈ F := by
    by_cases ex : ∃ i e τ, late i e τ
    · obtain ⟨i₀, e₀, τ₀, a₀⟩ := ex
      choose m hm using window i₀
      refine ⟨univ.biUnion fun e => (Ico (m e) (m e + J)).image fun τ => (Q i₀).pos e (ω i₀) τ, ?_, ?_⟩
      · refine (card_biUnion_le_card_mul _ _ J fun e _ => ?_).trans_eq (by rw [card_univ, Fintype.card_bool])
        exact card_image_le.trans (by rw [Nat.card_Ico]; omega)
      · intro i e τ a
        obtain rfl := one i i₀ e e₀ τ τ₀ a a₀
        exact mem_biUnion.2 ⟨e, mem_univ _, mem_image.2 ⟨τ, hm e τ a, rfl⟩⟩
    · exact ⟨∅, by simp, fun i e τ a => absurd ⟨i, e, τ, a⟩ ex⟩
  obtain ⟨F, cF, hF⟩ := cover
  have sub : W ∩ allPts Q ω ⊆ E ∪ F := by
    intro x hx
    obtain ⟨hW, hx⟩ := mem_inter.1 hx
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
    obtain ⟨e, τ, l, p⟩ := (mem_pts Q).1 hi
    rcases lt_or_ge τ J with c | c
    · refine mem_union_left _ (mem_biUnion.2 ⟨(i, e), mem_filter.2 ⟨mem_univ _, early i e τ c l (p ▸ hW)⟩,
        mem_image.2 ⟨τ, mem_range.2 c, p⟩⟩)
    · exact mem_union_right _ (p ▸ hF i e τ ⟨c, l, p ▸ hW⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add cE cF))

variable (Q)

/-- **The routing lemma.** -/
theorem routing (hU : Mats U tr) (hs : Smallness U S BS N J bb ε β) (hμ : Mult Q μ)
    (hsm : 48 * (16 * ((J : ℝ) * ε) + 48 * ((L + 1 : ℝ) ^ 2 * β) +
      256 * μ * Fintype.card κ * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β))) ≤ 1)
    {ρ : Type} [Fintype ρ] (f : ρ → ι → ℝ) (hf0 : ∀ r w, 0 ≤ f r w) {m₁ κf θ : ℝ} (hm₁ : 0 < m₁)
    (hf1 : ∀ r w, f r w ≤ m₁) (hκf0 : 0 ≤ κf)
    (hκ : ∀ r k, ∀ τ ≤ L, ∑ w, f r w * iterP (U k) τ (indS S) w ≤ κf)
    (hθ : Fintype.card ρ * Real.exp ((4 * (8 * μ * Fintype.card κ * ((L + 1 : ℝ) * κf) * 2) - θ) /
      (2 * ((L + 1 : ℝ) * m₁))) ≤ 1 / 2) :
    ∃ q : (∀ i, (Q i).Om) → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
      (∀ ω, q ω ≠ 0 → Success Q BS N J μ ω ∧ ∀ r, ∑ x ∈ allPts Q ω, f r x ≤ θ) ∧
      ∀ x, Realization.prob q (fun ω => x ∈ allPts Q ω) ≤
        32 * μ * ∑ k, ∑ τ ∈ range (L + 1), iterP (U k) τ (indS S) x := by
  have hε := hs.ε_nonneg
  have hβ := hs.β_nonneg
  set σ : ℝ := 16 * ((J : ℝ) * ε) + 48 * ((L + 1 : ℝ) ^ 2 * β) +
    256 * μ * Fintype.card κ * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) with hσ
  have σ1 : 0 ≤ 16 * ((J : ℝ) * ε) + 48 * ((L + 1 : ℝ) ^ 2 * β) := by positivity
  have σ2 : (0 : ℝ) ≤ 256 * μ * Fintype.card κ * ((J : ℝ) ^ 2 * ε + (L + 1 : ℝ) ^ 2 * ((bb + 1) * β)) := by
    positivity
  let X : ρ → Δ → (∀ i, (Q i).Om) → ℝ := fun r i ω => ∑ e : Bool, ∑ τ ∈ range (L + 1),
    if (Q i).live e (ω i) τ then f r ((Q i).pos e (ω i) τ) else 0
  have X0 : ∀ r i ω, 0 ≤ X r i ω := fun r i ω =>
    sum_nonneg fun e _ => sum_nonneg fun τ _ => by split_ifs; exacts [hf0 _ _, le_rfl]
  have X1 : ∀ r i ω, X r i ω ≤ 2 * ((L + 1 : ℝ) * m₁) := by
    intro r i ω
    calc X r i ω ≤ ∑ _e : Bool, ∑ _τ ∈ range (L + 1), m₁ :=
          sum_le_sum fun e _ => sum_le_sum fun τ _ => by split_ifs; exacts [hf1 _ _, hm₁.le]
      _ = _ := by rw [Fintype.sum_bool, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have EX : ∀ r, ∑ i, (law Q).expect (X r i) ≤ 8 * μ * Fintype.card κ * ((L + 1 : ℝ) * κf) * 2 := by
    intro r
    have e1 : ∀ i, (law Q).expect (X r i) ≤ ∑ e : Bool, ∑ τ ∈ range (L + 1),
        8 * iterP (U ((Q i).mat e)) τ (f r) ((Q i).st e) := by
      intro i
      show (law Q).expect (fun ω => ∑ e : Bool, ∑ τ ∈ range (L + 1),
        if (Q i).live e (ω i) τ then f r ((Q i).pos e (ω i) τ) else 0) ≤ _
      rw [Proofs.expect_sum]
      refine sum_le_sum fun e _ => ?_
      rw [Proofs.expect_sum]
      exact sum_le_sum fun τ _ => mean_one Q i e τ (hf0 r)
    refine (sum_le_sum fun i _ => e1 i).trans ?_
    have e2 : ∑ i : Δ, ∑ e : Bool, ∑ τ ∈ range (L + 1), 8 * iterP (U ((Q i).mat e)) τ (f r) ((Q i).st e) =
        ∑ τ ∈ range (L + 1), 8 * ∑ a : Δ × Bool, iterP (U ((Q a.1).mat a.2)) τ (f r) ((Q a.1).st a.2) := by
      rw [← Fintype.sum_prod_type' (f := fun (i : Δ) (e : Bool) => ∑ τ ∈ range (L + 1),
        8 * iterP (U ((Q i).mat e)) τ (f r) ((Q i).st e)), sum_comm]
      exact sum_congr rfl fun τ _ => (mul_sum _ _ _).symm
    rw [e2]
    have each : ∀ τ ∈ range (L + 1), 8 * ∑ a : Δ × Bool, iterP (U ((Q a.1).mat a.2)) τ (f r) ((Q a.1).st a.2) ≤
        8 * ((μ : ℝ) * (Fintype.card κ * κf)) := by
      intro τ hτ
      refine mul_le_mul_of_nonneg_left ((sum_st Q hU hμ τ (hf0 r) univ).trans
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) (by norm_num)
      refine (sum_le_card_nsmul univ _ κf fun k _ =>
        hκ r (tr k) τ (Nat.lt_succ_iff.1 (mem_range.1 hτ))).trans_eq (by rw [nsmul_eq_mul, card_univ])
    refine (sum_le_sum each).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (0 : ℝ) ≤ μ * Fintype.card κ * ((L + 1 : ℝ) * κf) := by positivity
    push_cast
    nlinarith
  obtain ⟨q, q0, q1, qs, qe⟩ := Realization.Network.select_law (law Q) (bad₁ := fail Q BS N J)
    (bad₂ := clash Q N J) (σ := σ) hsm
    (fun i => (prob_fail Q hU hs i).trans (le_add_of_nonneg_right σ2))
    (fun i => (prob_clash Q hU hs hμ i).trans (le_add_of_nonneg_left σ1))
    (fun j => ((sum_le_sum fun i _ => (law Q).prob_mono fun ω h => clash_symm Q hs.symm i j ω h).trans
      (prob_clash Q hU hs hμ j)).trans (le_add_of_nonneg_left σ1))
    (fun i ω η he => by
      have h : ω i = η i := he i (by simp)
      show fail Q BS N J i ω = fail Q BS N J i η
      unfold fail; rw [h])
    (fun i j ω η he => by
      have h : ω i = η i := he i (by simp)
      have h' : ω j = η j := he j (by simp)
      show clash Q N J i j ω = clash Q N J i j η
      unfold clash; rw [h, h'])
    X (fun r i ω η he => by
      have h : ω i = η i := he i (by simp)
      show X r i ω = X r i η
      simp only [X]; rw [h])
    (m₀ := 2 * ((L + 1 : ℝ) * m₁)) (μ := 8 * μ * Fintype.card κ * ((L + 1 : ℝ) * κf) * 2) (θ := θ)
    (by positivity) X0 X1 EX hθ
  refine ⟨q, q0, q1, fun ω hω => ?_, fun x => ?_⟩
  · obtain ⟨w, f1, f2, ht⟩ := qs ω hω
    refine ⟨⟨fun i c => w (prod_eq_zero (mem_univ (α := (law Q).ι) i) c), f1, f2⟩,
      fun r => le_trans ?_ (ht r)⟩
    -- a sum over the visited points is at most the sum over the visits
    have pts_le : ∀ i, ∑ x ∈ pts Q ω i, f r x ≤ X r i ω := by
      intro i
      set V : Finset (Bool × ℕ) := (univ ×ˢ range (L + 1)).filter fun a => (Q i).live a.1 (ω i) a.2 with hV
      have sub : pts Q ω i ⊆ V.image fun a => (Q i).pos a.1 (ω i) a.2 := by
        intro x hx
        obtain ⟨e, τ, l, p⟩ := (mem_pts Q).1 hx
        have := (Q i).live_le _ _ _ l
        exact mem_image.2 ⟨(e, τ), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2
          (show τ < L + 1 by omega)⟩, l⟩, p⟩
      refine (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => hf0 r x).trans
        ((sum_image_le_of_nonneg fun x _ => hf0 r x).trans_eq ?_)
      rw [hV, sum_filter, sum_product]
    refine le_trans ?_ (sum_le_sum fun i _ => pts_le i)
    have : ∀ s : Finset Δ, ∑ x ∈ s.biUnion (pts Q ω), f r x ≤ ∑ i ∈ s, ∑ x ∈ pts Q ω i, f r x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [biUnion_insert, sum_insert ha]
        have u := sum_union_inter (s₁ := pts Q ω a) (s₂ := s.biUnion (pts Q ω)) (f := f r)
        have n0 : 0 ≤ ∑ x ∈ pts Q ω a ∩ s.biUnion (pts Q ω), f r x := sum_nonneg fun x _ => hf0 r x
        linarith
    exact this univ
  · -- (d)
    set V : Finset (Δ × Bool × ℕ) := univ ×ˢ (univ ×ˢ range (L + 1)) with hV
    have union : Realization.prob q (fun ω => x ∈ allPts Q ω) ≤
        ∑ a ∈ V, Realization.prob q (fun ω => (Q a.1).live a.2.1 (ω a.1) a.2.2 ∧
          (Q a.1).pos a.2.1 (ω a.1) a.2.2 = x) := by
      unfold Realization.prob
      rw [sum_comm]
      refine sum_le_sum fun ω _ => ?_
      by_cases c : x ∈ allPts Q ω
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 c
        obtain ⟨e, τ, l, p⟩ := (mem_pts Q).1 hi
        have := (Q i).live_le _ _ _ l
        have m : (i, e, τ) ∈ V := mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _,
          mem_range.2 (show τ < L + 1 by omega)⟩⟩
        rw [if_pos c]
        refine le_trans ?_ (single_le_sum (fun a _ => ?_) m)
        · rw [if_pos (by exact ⟨l, p⟩)]
        · split_ifs; exacts [q0 ω, le_rfl]
      · rw [if_neg c]; exact sum_nonneg fun a _ => by split_ifs; exacts [q0 ω, le_rfl]
    have each : ∀ a ∈ V, Realization.prob q (fun ω => (Q a.1).live a.2.1 (ω a.1) a.2.2 ∧
        (Q a.1).pos a.2.1 (ω a.1) a.2.2 = x) ≤
        32 * iterP (U ((Q a.1).mat a.2.1)) a.2.2 (indS {x}) ((Q a.1).st a.2.1) := by
      intro a _
      have h := qe a.1 (fun ω => (Q a.1).live a.2.1 (ω a.1) a.2.2 ∧ (Q a.1).pos a.2.1 (ω a.1) a.2.2 = x)
        (fun ω η he => by
          have h : ω a.1 = η a.1 := he a.1 (mem_coe.2 (mem_singleton_self (α := (law Q).ι) a.1))
          show ((Q a.1).live a.2.1 (ω a.1) a.2.2 ∧ _) = ((Q a.1).live a.2.1 (η a.1) a.2.2 ∧ _)
          rw [h])
      refine h.trans ?_
      have m := mean_one Q a.1 a.2.1 a.2.2 (indS_nn {x})
      have e : (law Q).prob (fun ω => (Q a.1).live a.2.1 (ω a.1) a.2.2 ∧ (Q a.1).pos a.2.1 (ω a.1) a.2.2 = x) =
          (law Q).expect (fun ω => if (Q a.1).live a.2.1 (ω a.1) a.2.2 then
            indS {x} ((Q a.1).pos a.2.1 (ω a.1) a.2.2) else 0) := by
        rw [(law Q).prob_eq_expect]
        refine (law Q).expect_congr fun ω => ?_
        unfold indS
        by_cases c : (Q a.1).live a.2.1 (ω a.1) a.2.2 <;>
          by_cases d : (Q a.1).pos a.2.1 (ω a.1) a.2.2 = x <;> simp [c, d]
      rw [e]
      linarith
    refine union.trans ((sum_le_sum each).trans ?_)
    have e : ∑ a ∈ V, 32 * iterP (U ((Q a.1).mat a.2.1)) a.2.2 (indS {x}) ((Q a.1).st a.2.1) =
        32 * ∑ τ ∈ range (L + 1), ∑ b : Δ × Bool, iterP (U ((Q b.1).mat b.2)) τ (indS {x}) ((Q b.1).st b.2) := by
      rw [← mul_sum, hV, sum_product]
      congr 1
      simp only [sum_product]
      rw [← Fintype.sum_prod_type' (f := fun (i : Δ) (b : Bool) => ∑ τ ∈ range (L + 1),
        iterP (U ((Q i).mat b)) τ (indS {x}) ((Q i).st b)), sum_comm]
    rw [e]
    have flip : ∀ τ, ∑ k, ∑ w, indS {x} w * iterP (U (tr k)) τ (indS S) w =
        ∑ k, iterP (U (tr k)) τ (indS S) x := fun τ => by
      refine sum_congr rfl fun k _ => ?_
      simp only [indS, mem_singleton, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq', if_pos (mem_univ _)]
    have inj : ∀ τ, ∑ k, iterP (U (tr k)) τ (indS S) x = ∑ k, iterP (U k) τ (indS S) x := fun τ => by
      let t : κ ≃ κ := ⟨tr, tr, hU.tr_tr, hU.tr_tr⟩
      exact t.sum_comp fun k => iterP (U k) τ (indS S) x
    have main : ∑ τ ∈ range (L + 1), ∑ b : Δ × Bool, iterP (U ((Q b.1).mat b.2)) τ (indS {x}) ((Q b.1).st b.2) ≤
        (μ : ℝ) * ∑ τ ∈ range (L + 1), ∑ k, iterP (U k) τ (indS S) x := by
      rw [mul_sum]
      refine sum_le_sum fun τ _ => (sum_st Q hU hμ τ (indS_nn {x}) univ).trans ?_
      rw [flip]
      rw [inj τ]
    refine (mul_le_mul_of_nonneg_left main (by norm_num)).trans_eq ?_
    rw [sum_comm, ← mul_assoc]

end Realization.RoutingMain
