module

public import Decomp.CountLarge.Double
public import Decomp.CountLarge.Orientation

@[expose] public section

/-!
# One stage of the count

`stage`: if the number of factorizations is at most `Λ` times the number of decompositions for the graphs of at most half the degree, the same holds for `L` with
the factor `h ^ h * stageErr * (k + 2 h) ^ h`, where `stageErr` is the exponential of a small multiple of `N h`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Decomp Decomp.Count Decomp.Thin Decomp.Extract Decomp.Large

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G K L : SimpleGraph V} {d k h D w : ℕ} {e ε Λ : ℝ}

/-- The loss of one stage, without the labels and the orders. -/
def stageErr (N h w : ℕ) (ε : ℝ) : ℝ := Real.exp (3 * ε * (N * h) + Real.log 2 + Real.exp (-(2 * w)) * (h * (N * w)))

/-- The hypotheses of a stage. -/
structure StageHyp (G K L : SimpleGraph V) (d k h D w : ℕ) (e ε Λ : ℝ) : Prop where
  three : 3 ≤ Nat.card V
  one_le : 1 ≤ w
  size : (Fintype.card V : ℝ) ≤ Real.exp w
  two_le : 2 ≤ D
  large : D ^ 2 ≤ h
  apart : ∀ x y, L.Adj x y → ¬ K.Adj x y
  eps : 0 ≤ ε
  lam : 0 ≤ Λ
  law : ∀ (S : SimpleGraph V) (s : ℕ), S ≤ L → IsRegular S (2 * s) → D ≤ s → s < 2 * D → IsNear G d S (2 * s) (e + 70 * √(w / D)) → ∃ p, SeqLaw S (s / 2) (s - s / 2) ε p
  up : ∀ s : ℕ, D ≤ s → upSum (2 * s) ≤ prof (2 * s : ℕ) + ε * (2 * s : ℕ)
  next : ∀ (L' : SimpleGraph V) (h' : ℕ), L' ≤ L → IsRegular L' (2 * h') → 2 * h' ≤ h → IsNear G d L' (2 * h') (e + 118 * √(w / D)) →
    (nFac (Fin h') L' : ℝ) ≤ Λ * numDec (K ⊔ L') (k + 2 * h')

section Class

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → ℕ} {S : ι → SimpleGraph V}

lemma Groups.le (H : Groups G d L h D e t S) (i : ι) : S i ≤ L := fun x y hh => (H.adj x y).2 ⟨i, hh⟩

/-- **One class**: the factorizations of the groups are not more numerous than the outcomes together with the factorizations of the rests. -/
lemma class_le (H : StageHyp G K L d k h D w e ε Λ) (hS : Groups G d L h D (e + 70 * √(w / D)) t S) {F : ι → Type} [∀ i, Fintype (F i)] (hF : ∀ i, Fintype.card (F i) = t i) :
    ∃ A : Finset (Outc V t), (∀ ω ∈ A, GoodOut G d (e + 118 * √(w / D)) t S ω) ∧
      ((∏ i, nFac (F i) (S i) : ℕ) : ℝ) ≤ stageErr (Nat.card V) h w ε * (∑ ω ∈ A, ∏ i, nFac (Fin (hf t i)) (rest (S i) (ω i)) : ℕ) := by
  obtain ⟨A, hA, h1⟩ := many_outcomes H.one_le H.size H.two_le H.large hS H.eps fun i => H.law (S i) (t i) (hS.le i) (hS.regular i) (hS.low i) (hS.high i) (hS.near i)
  have ee : e + 70 * √(w / D : ℝ) + 48 * √(w / D : ℝ) = e + 118 * √(w / D : ℝ) := by ring
  rw [ee] at hA
  refine ⟨A, fun ω hω => (hA ω).1 hω, ?_⟩
  set N := Nat.card V with hN
  -- upper bound
  have u1 : ((∏ i, nFac (F i) (S i) : ℕ) : ℝ) ≤ Real.exp (N * ∑ i, prof (2 * t i : ℕ) + 2 * ε * (N * h)) := by
    rw [Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => nFac_le (hS.regular i) (hF i)).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
    have e1 : (h : ℝ) = ∑ i, (t i : ℝ) := by rw [← hS.sum]; push_cast; rfl
    have h2 : ∑ i, upSum (2 * t i) ≤ ∑ i, prof (2 * t i : ℕ) + 2 * ε * h := by
      rw [e1, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => (H.up _ (hS.low i)).trans (le_of_eq ?_)
      push_cast; ring
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)).trans (le_of_eq ?_)
    ring
  -- lower bound
  have u2 : (#A : ℝ) * Real.exp (N * ∑ i, prof (2 * hf t i : ℕ)) ≤ (∑ ω ∈ A, ∏ i, nFac (Fin (hf t i)) (rest (S i) (ω i)) : ℕ) := by
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ω hω => ?_
    rw [Nat.cast_prod, mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    refine le_nFac (((hA ω).1 hω).1 i |>.regular H.three ?_) (Fintype.card_fin _)
    rw [Fintype.card_fin, show hf t i + (t i - hf t i) = t i by simp only [hf]; omega]
    exact hS.regular i
  have E0 : 0 ≤ stageErr N h w ε := (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans u2) E0)
  refine u1.trans (le_of_eq ?_)
  rw [stageErr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [sum_sub_distrib]
  ring

/-- **All the classes** of the same sizes. -/
lemma classes_le (H : StageHyp G K L d k h D w e ε Λ) (hr : IsRegular L (2 * h)) {F : ι → Type} [∀ i, Fintype (F i)] (hF : ∀ i, Fintype.card (F i) = t i) :
    ((∑ᶠ S : {S : ι → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) t S}, ∏ i, nFac (F i) (S.1 i) : ℕ) : ℝ) ≤
      stageErr (Nat.card V) h w ε * (Λ * (((k + 2 * h) ^ h : ℕ) * numDec (K ⊔ L) (k + 2 * h))) := by
  classical
  have E0 : 0 ≤ stageErr (Nat.card V) h w ε := (Real.exp_pos _).le
  have fF : Fintype {S : ι → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) t S} := Fintype.ofFinite _
  rcases isEmpty_or_nonempty {S : ι → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) t S} with c | ⟨⟨S₀, hS₀⟩⟩
  · rw [finsum_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg E0 (mul_nonneg H.lam (by positivity))
  choose A a1 a2 using fun S : {S : ι → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) t S} => class_le H S.2 hF
  let 𝒯 : Finset ((Σ i, Fin (t i - hf t i)) → Equiv.Perm V) := univ.filter fun T => IsPeel L T ∧ IsNear G d (rest L T) (2 * ∑ i, hf t i) (e + 118 * √(w / D))
  have m𝒯 : ∀ T, T ∈ 𝒯 ↔ IsPeel L T ∧ IsNear G d (rest L T) (2 * ∑ i, hf t i) (e + 118 * √(w / D)) := fun T => by simp only [𝒯, mem_filter, mem_univ, true_and]
  have s1 := sum_classes A a1 𝒯 fun T h1 h2 => (m𝒯 T).2 ⟨h1, h2⟩
  set h' := ∑ i, hf t i with hh'
  have ck : Fintype.card (Σ i, Fin (t i - hf t i)) = h - h' := by
    have h1 : ∑ i, (t i - hf t i) + ∑ i, hf t i = h := by
      rw [← sum_add_distrib, ← hS₀.sum]; exact sum_congr rfl fun i _ => by simp only [hf]; omega
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; omega
  have hh2 : 2 * h' ≤ h := by
    rw [hh', mul_sum, ← hS₀.sum]; exact sum_le_sum fun i _ => by simp only [hf]; omega
  have hle : h' ≤ h := by omega
  have s2 : ((∑ T ∈ 𝒯, nFac (Σ i, Fin (hf t i)) (rest L T) : ℕ) : ℝ) ≤ Λ * (∑ T ∈ 𝒯, numDec (K ⊔ rest L T) (k + 2 * h') : ℕ) := by
    rw [Nat.cast_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun T hT => ?_
    obtain ⟨p1, p2⟩ := (m𝒯 T).1 hT
    rw [nFac_congr (Fintype.equivFinOfCardEq (n := h') (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rfl))]
    refine H.next _ _ (rest_le _ _) (p1.regular H.three ?_) hh2 p2
    rwa [ck, Nat.add_sub_cancel' hle]
  have s3 := sum_numDec_rest (m := k + 2 * h') H.three H.apart 𝒯 fun T hT => ((m𝒯 T).1 hT).1
  rw [ck, show k + 2 * h' + 2 * (h - h') = k + 2 * h by omega] at s3
  have s4 : (∑ T ∈ 𝒯, numDec (K ⊔ rest L T) (k + 2 * h') : ℕ) ≤ (k + 2 * h) ^ h * numDec (K ⊔ L) (k + 2 * h) := by
    refine s3.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ?_ (Nat.sub_le _ _)))
    have := H.two_le; have := H.large; nlinarith
  rw [finsum_eq_sum_of_fintype] at s1 ⊢
  rw [Nat.cast_sum]
  refine (sum_le_sum fun S _ => a2 S).trans ?_
  rw [← mul_sum, ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ((Nat.cast_le.2 s1).trans (s2.trans (mul_le_mul_of_nonneg_left ?_ H.lam))) E0
  exact_mod_cast s4

end Class

/-! ## Labels -/

section Labels

/-- The blocks of a label function. -/
abbrev Blk (c : Fin h → Fin h) : Type := {b : Fin h // ∃ i, c i = b}

instance (c : Fin h → Fin h) : Fintype (Blk c) := Fintype.ofFinite _

/-- The indices of a block. -/
abbrev Fib (c : Fin h → Fin h) (b : Blk c) : Type := {i : Fin h // c i = b.1}

/-- The size of a block. -/
abbrev bsize (c : Fin h → Fin h) (b : Blk c) : ℕ := Fintype.card (Fib c b)

/-- The graphs of the blocks. -/
def fam (c : Fin h → Fin h) (Φ : Fin h → Equiv.Perm V) (b : Blk c) : SimpleGraph V := un (fun i => cycleGraph (Φ i)) (univ.filter fun i => c i = b.1)

lemma fam_adj {c : Fin h → Fin h} {Φ : Fin h → Equiv.Perm V} {b : Blk c} {x y : V} : (fam c Φ b).Adj x y ↔ ∃ i, c i = b.1 ∧ (cycleGraph (Φ i)).Adj x y :=
  ⟨fun ⟨i, hi, h⟩ => ⟨i, (mem_filter.1 hi).2, h⟩, fun ⟨i, hi, h⟩ => ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, h⟩⟩

lemma bsize_eq (c : Fin h → Fin h) (b : Blk c) : #(univ.filter fun i => c i = b.1) = bsize c b := (Fintype.card_subtype _).symm

/-- **Every factorization has a label function with good blocks.** -/
lemma exists_label (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hD : 1 ≤ D) (hDh : D ≤ h) (hL : IsNear G d L (2 * h) e) {Φ : Fin h → Equiv.Perm V}
    (hΦ : IsFac L Φ) : ∃ c : Fin h → Fin h, Groups G d L h D (e + 70 * √(w / D)) (bsize c) (fam c Φ) := by
  classical
  obtain ⟨Pt, p1, p2, p3⟩ := exists_groups (F := fun i => cycleGraph (Φ i)) hΦ.two hw hN hD h univ (by simp) hDh
  have ex : ∀ i : Fin h, ∃ B ∈ Pt, i ∈ B := fun i => by
    have : i ∈ Pt.biUnion id := by rw [p2]; exact mem_univ _
    simpa using this
  choose B b1 b2 using ex
  have uni : ∀ i j, i ∈ B j → B i = B j := fun i j hi => by
    by_contra c
    exact disjoint_left.1 (p1 _ (b1 i) _ (b1 j) c) (b2 i) hi
  let c : Fin h → Fin h := fun i => (B i).min' ⟨i, b2 i⟩
  have fibre : ∀ i j, c j = c i ↔ j ∈ B i := by
    intro i j
    constructor
    · intro hc
      have h1 : c j ∈ B j := min'_mem _ _
      have h2 : c i ∈ B i := min'_mem _ _
      rw [hc] at h1
      have h3 := (uni _ _ h1).symm.trans (uni _ _ h2)
      rw [← h3]; exact b2 j
    · intro hj
      have := uni j i hj
      simp only [c, this]
  have blk : ∀ i, (univ.filter fun j => c j = c i) = B i := fun i => by ext j; simp [fibre]
  have un1 : un (fun i => cycleGraph (Φ i)) univ = L := by ext x y; rw [un_adj, hΦ.cover]
  have fqe : ∀ s f, fq (fun i => cycleGraph (Φ i)) s f = qf (adjM (un (fun i => cycleGraph (Φ i)) s)) f := fun s f => by rw [adjM_un hΦ.disj, qf_sum]; rfl
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨c, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro b b' x y h1 h2
    obtain ⟨i, hi, h1⟩ := fam_adj.1 h1
    obtain ⟨j, hj, h2⟩ := fam_adj.1 h2
    obtain rfl := hΦ.disj i j x y h1 h2
    exact Subtype.ext (hi.symm.trans hj)
  · ext x y
    rw [un_adj, hΦ.cover]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨i, -, hi⟩ := fam_adj.1 hb
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨⟨c i, i, rfl⟩, fam_adj.2 ⟨i, rfl, hi⟩⟩
  · rw [← Fintype.card_sigma]
    refine (Fintype.card_congr (Equiv.ofBijective (fun z : Σ b, Fib c b => z.2.1) ⟨fun z z' e1 => ?_, fun i => ⟨⟨⟨c i, i, rfl⟩, ⟨i, rfl⟩⟩, rfl⟩⟩)).trans (Fintype.card_fin h)
    obtain ⟨b, i⟩ := z
    obtain ⟨b', i'⟩ := z'
    have e2 : i.1 = i'.1 := e1
    obtain rfl : b = b' := Subtype.ext (i.2.symm.trans ((congrArg c e2).trans i'.2))
    rw [Subtype.ext e2]
  · intro b
    have := un_regular hΦ.disj (r := fun _ => 2) hΦ.two (univ.filter fun i => c i = b.1)
    rwa [sum_const, smul_eq_mul, mul_comm, bsize_eq] at this
  · rintro ⟨_, i, rfl⟩
    rw [← bsize_eq, blk]; exact (p3 _ (b1 i)).1
  · rintro ⟨_, i, rfl⟩
    rw [← bsize_eq, blk]; exact (p3 _ (b1 i)).2.1
  · rintro ⟨_, i, rfl⟩
    refine hL.trans fun f => ?_
    have h1 := (p3 _ (b1 i)).2.2 f
    have n0 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [fqe, fqe, un1] at h1
    rw [← bsize_eq]
    unfold fam
    simp only [blk]
    have e1 : qf (adjM (un (fun i => cycleGraph (Φ i)) (B i))) f / (2 * #(B i) : ℕ) - qf (adjM L) f / (2 * h : ℕ) =
        (qf (adjM (un (fun i => cycleGraph (Φ i)) (B i))) f / #(B i) - qf (adjM L) f / h) / 2 := by
      push_cast; ring
    rw [e1, abs_div, abs_two]
    have h2 : 140 * √(w : ℝ) * ((√D)⁻¹ - (√h)⁻¹) * ∑ x, f x ^ 2 ≤ 140 * √(w / D) * ∑ x, f x ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ n0
      rw [Real.sqrt_div (Nat.cast_nonneg w), div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    linarith

/-- A block of a factorization is a factorization of the graph of the block. -/
lemma fam_fac {c : Fin h → Fin h} {Φ : Fin h → Equiv.Perm V} (hΦ : IsFac L Φ) (b : Blk c) : IsFac (fam c Φ b) fun i : Fib c b => Φ i.1 :=
  ⟨fun i => hΦ.two _, fun i j x y h1 h2 => Subtype.ext (hΦ.disj _ _ x y h1 h2), fun x y => fam_adj.trans ⟨fun ⟨i, hi, h1⟩ => ⟨⟨i, hi⟩, h1⟩, fun ⟨i, h1⟩ => ⟨i.1, i.2, h1⟩⟩⟩

/-- **The labels**: the factorizations are distributed among the label functions and the classes. -/
lemma nFac_le_labels (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hD : 1 ≤ D) (hDh : D ≤ h) (hL : IsNear G d L (2 * h) e) :
    nFac (Fin h) L ≤ ∑ c : Fin h → Fin h,
      ∑ᶠ S : {S : Blk c → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) (bsize c) S}, ∏ b, nFac (Fib c b) (S.1 b) := by
  classical
  choose lab hlab using fun Φ : {Φ : Fin h → Equiv.Perm V // IsFac L Φ} => exists_label hw hN hD hDh hL Φ.2
  let X := Σ c : Fin h → Fin h, Σ S : {S : Blk c → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) (bsize c) S}, ∀ b, {Ψ : Fib c b → Equiv.Perm V // IsFac (S.1 b) Ψ}
  let φ : {Φ : Fin h → Equiv.Perm V // IsFac L Φ} → X := fun Φ => ⟨lab Φ, ⟨fam (lab Φ) Φ.1, hlab Φ⟩, fun b => ⟨fun i => Φ.1 i.1, fam_fac Φ.2 b⟩⟩
  let ψ : X → Fin h → Equiv.Perm V := fun z i => (z.2.2 ⟨z.1 i, i, rfl⟩).1 ⟨i, rfl⟩
  have hφ : Function.Injective φ := fun Φ Φ' e => Subtype.ext (congrArg ψ e : ψ (φ Φ) = ψ (φ Φ'))
  refine (Nat.card_le_card_of_injective φ hφ).trans (le_of_eq ?_)
  rw [Nat.card_sigma]
  refine sum_congr rfl fun c _ => ?_
  have fF : Fintype {S : Blk c → SimpleGraph V // Groups G d L h D (e + 70 * √(w / D)) (bsize c) S} := Fintype.ofFinite _
  rw [Nat.card_sigma, finsum_eq_sum_of_fintype]
  exact sum_congr rfl fun S _ => by rw [Nat.card_pi]; rfl

end Labels

/-- **One stage.** -/
theorem stage (H : StageHyp G K L d k h D w e ε Λ) (hr : IsRegular L (2 * h)) (hL : IsNear G d L (2 * h) e) :
    (nFac (Fin h) L : ℝ) ≤ (h : ℝ) ^ h * (stageErr (Nat.card V) h w ε * (Λ * (((k + 2 * h) ^ h : ℕ) * numDec (K ⊔ L) (k + 2 * h)))) := by
  have hD := H.two_le
  have h1 := nFac_le_labels (d := d) (G := G) H.one_le H.size (D := D) (by omega) (by have := H.large; nlinarith) hL
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun c _ => classes_le H hr (t := bsize c) (F := Fib c) fun b => rfl).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

end

end Decomp.CountLarge
