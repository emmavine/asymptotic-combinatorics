module

public import Duplex.Closure.Core
public import Duplex.Lattice.Chain
public import Duplex.Scales.Counting

@[expose] public section

/-!
# The closure of a domain under phases of small cost

Starting from a domain, one adds a phase of small cost on some masked domain, as long as such a phase is far from all the words
with coefficients `0, 1, -1` in the phases already present. The loss of the mask becomes definitive, and the cells where the new
phase is not small are removed. The stars which lost many cells are removed, with the same number of letters of each type.
The number of phases is bounded, hence this stops: then every phase of small cost on a masked domain is close to a word.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {D D₀ R R' : Finset (Cell n)} {act act₀ hot A X Y : Finset (Letter n)}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ} {cut lac m r T K δ₀ ε : ℝ}

theorem mask_mono (hR : R ⊆ R') (hA : A ⊆ X) : mask L D R' X ⊆ mask L D R A := fun e he => by
  obtain ⟨h1, h2, h3⟩ := mem_mask.mp he
  exact mem_mask.mpr ⟨h1, fun h => h2 (hR h), disjoint_of_subset_right hA h3⟩

theorem mask_empty : mask L D ∅ ∅ = D := by ext e; simp [mem_mask]

/-- Every phase of cost at most `T` on a masked domain is close to a word of the list. -/
def MaskClosed (L : Square n) (D : Finset (Cell n)) (φ : ℕ → Phase n) (p : ℕ) (m r T : ℝ) : Prop :=
  ∀ (R : Finset (Cell n)) (A : Finset (Letter n)), (#R : ℝ) ≤ r → (#A : ℝ) ≤ m → ∀ θ : Phase n,
    cost L (mask L D R A) θ ≤ T → ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧ Near (θ - word φ p c)

/-- One more phase, on a smaller domain. -/
theorem snoc {C C' : Finset (Cell n)} (h : Chain L C cut φ δ p) (hC : C' ⊆ C) {θ : Phase n} {z : Cell n → ℝ}
    (hz : Lift L C' cut θ z) (hf : ∀ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) → ¬ Near (θ - word φ p c)) :
    Chain L C' cut (Function.update φ p θ) (Function.update δ p z) (p + 1) := by
  have hw (j : ℕ) (hj : j ≤ p) (c : ℕ → ℤ) : word (Function.update φ p θ) j c = word φ j c :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (by have := mem_range.mp hi; omega)]
  refine ⟨fun j hj => ?_, fun j hj c hc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
    · rw [Function.update_of_ne h1.ne, Function.update_of_ne h1.ne]
      exact (h.lift j h1).mono hC le_rfl
    · rwa [Function.update_self, Function.update_self]
  · rw [hw j (Nat.lt_succ_iff.mp hj)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
    · rw [Function.update_of_ne h1.ne]
      exact h.far j h1 c hc
    · rw [Function.update_self]
      exact hf c hc

/-! ## Sets with the same number of letters of each type -/

def Even (X : Finset (Letter n)) : Prop := ∀ i j : Fin 3, #{v ∈ X | v.1 = i} = #{v ∈ X | v.1 = j}

theorem card_types (X : Finset (Letter n)) : ∑ i : Fin 3, #{v ∈ X | v.1 = i} = #X :=
  (card_eq_sum_card_fiberwise (f := fun v : Letter n => v.1) fun _ _ => mem_univ _).symm

theorem Even.card (h : Even X) (i : Fin 3) : 3 * #{v ∈ X | v.1 = i} = #X := by
  rw [← card_types X, sum_congr rfl fun j _ => h j i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Enlarging a set with the same number of letters of each type, for three times the number of new letters. -/
theorem exists_even (hX : Even X) (hXa : X ⊆ act) (hYa : Y ⊆ act)
    (hr : ∀ i, #{v ∈ X | v.1 = i} + #(Y \ X) ≤ #{v ∈ act | v.1 = i}) :
    ∃ X', X ⊆ X' ∧ Y ⊆ X' ∧ X' ⊆ act ∧ Even X' ∧ #X' = #X + 3 * #(Y \ X) := by
  have h1 (i : Fin 3) : ∃ S : Finset (Letter n), {v ∈ X ∪ Y | v.1 = i} ⊆ S ∧ S ⊆ {v ∈ act | v.1 = i} ∧
      #S = #{v ∈ X | v.1 = i} + #(Y \ X) := by
    refine exists_subsuperset_card_eq (filter_subset_filter _ (union_subset hXa hYa)) ?_ (hr i)
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    simp only [mem_union, mem_filter, mem_sdiff] at hv ⊢
    tauto
  choose S h2 h3 h4 using h1
  have h5 (i : Fin 3) : {v ∈ univ.biUnion S | v.1 = i} = S i := by
    ext v
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rwa [(mem_filter.mp (h3 j hj)).2]
    · exact fun hv => ⟨⟨i, hv⟩, (mem_filter.mp (h3 i hv)).2⟩
  have h6 (v : Letter n) (hv : v ∈ X ∪ Y) : v ∈ univ.biUnion S :=
    mem_biUnion.mpr ⟨v.1, mem_univ _, h2 _ (mem_filter.mpr ⟨hv, rfl⟩)⟩
  refine ⟨univ.biUnion S, fun v hv => h6 v (mem_union_left _ hv), fun v hv => h6 v (mem_union_right _ hv), fun v hv => ?_,
    fun i j => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (h3 i hi)).1
  · rw [h5, h5, h4, h4, hX i j]
  · rw [← card_types, sum_congr rfl fun i _ => (congrArg Finset.card (h5 i)).trans (h4 i), sum_add_distrib, card_types]
    simp

/-! ## The states -/

/-- The letters which lost more than `lac` cells. -/
def heavy (L : Square n) (act : Finset (Letter n)) (R : Finset (Cell n)) (lac : ℝ) : Finset (Letter n) :=
  {v ∈ act | lac < #{e ∈ R | v ∈ latin L e}}

theorem heavy_mono (h : R ⊆ R') : heavy L act R lac ⊆ heavy L act R' lac := fun v hv => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h1, h2.trans_le (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h)))⟩

theorem heavy_card (L : Square n) (act : Finset (Letter n)) (R : Finset (Cell n)) (lac : ℝ) :
    lac * #(heavy L act R lac) ≤ 3 * #R := by
  have h1 : ∑ v, (#{e ∈ R | v ∈ latin L e} : ℝ) = 3 * #R := by
    have h2 := swap (L := L) R fun _ _ => (1 : ℝ)
    simp only [sum_const, three, nsmul_eq_mul, mul_one] at h2
    rw [← h2, mul_comm]
    norm_num
  rw [← h1, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun v hv => (mem_filter.mp hv).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)

/-- **The states of the closure.** `R` contains the cells removed one by one, `X` the letters whose stars were removed;
`m` bounds the stars of a mask and `K` the cells removed by one step. -/
structure State (L : Square n) (act₀ : Finset (Letter n)) (D₀ : Finset (Cell n)) (T cut m K lac : ℝ) (φ : ℕ → Phase n)
    (δ : ℕ → Cell n → ℝ) (p : ℕ) (R : Finset (Cell n)) (X : Finset (Letter n)) : Prop where
  chain : Chain L (mask L D₀ R X) cut φ δ p
  cheap : ∀ j < p, cost L (mask L D₀ R X) (φ j) ≤ T
  sub : X ⊆ act₀
  even : Even X
  cells : (#R : ℝ) ≤ p * K
  stars : (#X : ℝ) ≤ 3 * (p * m + #(heavy L act₀ R lac))
  heavy : heavy L act₀ R lac ⊆ X

namespace State

theorem light (h : State L act₀ D₀ T cut m K lac φ δ p R X) {v : Letter n} (hv : v ∈ act₀) (hX : v ∉ X) :
    (#{e ∈ R | v ∈ latin L e} : ℝ) ≤ lac := by
  by_contra! h1
  exact hX (h.heavy (mem_filter.mpr ⟨hv, h1⟩))

/-- The stars of the masks are counted, and the stars with many lost cells. -/
theorem stars_le (h : State L act₀ D₀ T cut m K lac φ δ p R X) (hl : 0 < lac) :
    (#X : ℝ) ≤ 3 * (p * m + 3 * #R / lac) := by
  have h1 : (#(Closure.heavy L act₀ R lac) : ℝ) ≤ 3 * #R / lac := by
    rw [le_div_iff₀ hl, mul_comm]
    exact heavy_card _ _ _ _
  linarith [h.stars]

theorem start (hl : 0 ≤ lac) : State L act₀ D₀ T cut m K lac φ δ 0 ∅ ∅ := by
  have h1 : Closure.heavy L act₀ ∅ lac = ∅ := by
    refine filter_eq_empty_iff.mpr fun v _ => ?_
    simpa using hl
  refine ⟨Chain.empty, fun j hj => (Nat.not_lt_zero _ hj).elim, empty_subset _, fun i j => rfl, by simp, by simp [h1], ?_⟩
  rw [h1]

/-- **One step.** -/
theorem step (h : State L act₀ D₀ T cut m (r + T / cut) lac φ δ p R X) (inside : ∀ e ∈ D₀, latin L e ⊆ act₀) (hc : 0 < cut)
    (hl : 0 < lac) (hroom : ∀ i, (p + 1 : ℕ) * m + 3 * ((p + 1 : ℕ) * (r + T / cut)) / lac ≤ #{v ∈ act₀ | v.1 = i})
    (hn : ¬ MaskClosed L (mask L D₀ R X) φ p m r T) :
    ∃ φ' δ' R' X', State L act₀ D₀ T cut m (r + T / cut) lac φ' δ' (p + 1) R' X' := by
  simp only [MaskClosed, not_forall, not_exists, not_and] at hn
  obtain ⟨B, A, hB, hA, θ, hT, hf⟩ := hn
  let U := {e ∈ mask L (mask L D₀ R X) B A | cut < ‖cellSum (latin L) θ e‖}
  let R₁ := R ∪ (B ∪ U)
  have hU : (#U : ℝ) ≤ T / cut := by
    rw [le_div_iff₀ hc, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun e he => (mem_filter.mp he).2.le).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans hT)
  have hR₁ : (#R₁ : ℝ) ≤ (p + 1 : ℕ) * (r + T / cut) := by
    have h1 : (#R₁ : ℝ) ≤ #R + (#B + #U) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    push_cast
    linarith [h.cells]
  let Y := A ∩ act₀ ∪ Closure.heavy L act₀ R₁ lac
  have hR : R ⊆ R₁ := subset_union_left
  have hYX : #(Y \ X) + #(Closure.heavy L act₀ R lac) ≤ #A + #(Closure.heavy L act₀ R₁ lac) := by
    have h1 : Y \ X ⊆ A ∪ (Closure.heavy L act₀ R₁ lac \ Closure.heavy L act₀ R lac) := fun v hv => by
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hv
      rcases mem_union.mp h2 with h4 | h4
      · exact mem_union_left _ (mem_inter.mp h4).1
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h4, fun h5 => h3 (h.heavy h5)⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_sdiff_add_card_eq_card (heavy_mono (L := L) (act := act₀) (lac := lac) hR)
    omega
  have hYX' : (#(Y \ X) : ℝ) + #(Closure.heavy L act₀ R lac) ≤ #A + #(Closure.heavy L act₀ R₁ lac) := by exact_mod_cast hYX
  have hhv : (#(Closure.heavy L act₀ R₁ lac) : ℝ) ≤ 3 * ((p + 1 : ℕ) * (r + T / cut)) / lac := by
    rw [le_div_iff₀ hl, mul_comm]
    exact (heavy_card _ _ _ _).trans (by gcongr)
  obtain ⟨X₁, h1, h2, h3, h4, h5⟩ := exists_even (act := act₀) (Y := Y) h.even h.sub
    (union_subset inter_subset_right (filter_subset _ _)) fun i => by
      have h6 : (3 : ℝ) * #{v ∈ X | v.1 = i} = #X := by exact_mod_cast h.even.card i
      have h7 := hroom i
      have h8 : (#{v ∈ X | v.1 = i} : ℝ) + #(Y \ X) ≤ #{v ∈ act₀ | v.1 = i} := by
        push_cast at h7 hhv ⊢
        linarith [h.stars]
      exact_mod_cast h8
  have hsub : mask L D₀ R₁ X₁ ⊆ {e ∈ mask L (mask L D₀ R X) B A | ‖cellSum (latin L) θ e‖ ≤ cut} := fun e he => by
    obtain ⟨h6, h7, h8⟩ := mem_mask.mp he
    have h9 : e ∈ mask L (mask L D₀ R X) B A := by
      refine mem_mask.mpr ⟨mem_mask.mpr ⟨h6, fun h9 => h7 (hR h9), disjoint_of_subset_right h1 h8⟩,
        fun h9 => h7 (mem_union_right _ (mem_union_left _ h9)), disjoint_left.mpr fun v hv hvA => ?_⟩
      exact disjoint_left.mp h8 hv (h2 (mem_union_left _ (mem_inter.mpr ⟨hvA, inside e h6 hv⟩)))
    refine mem_filter.mpr ⟨h9, ?_⟩
    by_contra! h10
    exact h7 (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h9, h10⟩)))
  have hmono : mask L D₀ R₁ X₁ ⊆ mask L D₀ R X := mask_mono hR h1
  refine ⟨_, _, R₁, X₁, snoc h.chain hmono (Lift.principal fun e he => (mem_filter.mp (hsub he)).2) hf, fun j hj => ?_, h3, h4,
    hR₁, ?_, subset_union_right.trans h2⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h6 | rfl
    · rw [Function.update_of_ne h6.ne]
      exact (cost_mono hmono _).trans (h.cheap j h6)
    · rw [Function.update_self]
      exact (cost_mono (hsub.trans (filter_subset _ _)) _).trans hT
  · have h6 : (#X₁ : ℝ) = #X + 3 * #(Y \ X) := by exact_mod_cast h5
    push_cast
    linarith [h.stars]

/-- Hot letters on the domain of a state. -/
theorem isHot (h : State L act₀ D₀ T cut m K lac φ δ p R X) (hh : Hot L hot D₀ δ₀) {N : ℕ} (hp : p ≤ N) (hl : 0 < lac)
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hδ : δ₀ + (N * K + 3 * (N * m + 3 * (N * K) / lac) * n) / n ^ 2 ≤ ε) :
    Hot L hot (mask L D₀ R X) ε := by
  refine (hh.mask R X).mono (subset_refl _) (le_trans ?_ hδ)
  have hp' : (p : ℝ) ≤ N := by exact_mod_cast hp
  have h1 : (#R : ℝ) ≤ N * K := h.cells.trans (by gcongr)
  have h2 : (#X : ℝ) ≤ 3 * (N * m + 3 * (N * K) / lac) := (h.stars_le hl).trans (by gcongr)
  gcongr

end State

/-- **The closure.** -/
theorem exists_closure (hh : Hot L hot D₀ δ₀) (inside : ∀ e ∈ D₀, latin L e ⊆ act₀) (hc : 0 < cut) (hl : 0 < lac) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hT : 0 ≤ T) {N J : ℕ} (hJ : 0 < J) (hN : 8 * 12 ^ J * (n : ℝ) < 2 ^ N) (hcut : N * cut ≤ ε)
    (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1)
    (hδ : δ₀ + (N * (r + T / cut) + 3 * (N * m + 3 * (N * (r + T / cut)) / lac) * n) / n ^ 2 ≤ ε)
    (hroom : ∀ i, N * m + 3 * (N * (r + T / cut)) / lac ≤ #{v ∈ act₀ | v.1 = i}) :
    ∃ p φ δ R X, p < N ∧ State L act₀ D₀ T cut m (r + T / cut) lac φ δ p R X ∧ MaskClosed L (mask L D₀ R X) φ p m r T := by
  have hK : 0 ≤ r + T / cut := by positivity
  have hlt (a : ℕ × (ℕ → Phase n) × (ℕ → Cell n → ℝ) × Finset (Cell n) × Finset (Letter n))
      (ha : a.1 ≤ N ∧ State L act₀ D₀ T cut m (r + T / cut) lac a.2.1 a.2.2.1 a.1 a.2.2.2.1 a.2.2.2.2) : a.1 < N := by
    refine lt_of_le_of_ne ha.1 fun he => ?_
    have h1 := ha.2.chain.two_pow_le (ha.2.isHot hh ha.1 hl hm hK hδ) hc.le (by rw [he]; exact hcut) hJ hε
    rw [he] at h1
    exact absurd h1 (not_le.mpr hN)
  obtain ⟨⟨p, φ, δ, R, X⟩, h1, h2⟩ := exists_final_state
    (valid := fun a : ℕ × (ℕ → Phase n) × (ℕ → Cell n → ℝ) × Finset (Cell n) × Finset (Letter n) =>
      a.1 ≤ N ∧ State L act₀ D₀ T cut m (r + T / cut) lac a.2.1 a.2.2.1 a.1 a.2.2.2.1 a.2.2.2.2)
    (act := fun a a' => a'.1 = a.1 + 1 ∧ State L act₀ D₀ T cut m (r + T / cut) lac a'.2.1 a'.2.2.1 a'.1 a'.2.2.2.1 a'.2.2.2.2)
    (idx := fun a => a.1) (B := N) (start := (0, fun _ => 0, fun _ => 0, ∅, ∅)) ⟨Nat.zero_le _, State.start hl.le⟩
    (fun a ha => ha.1) fun a a' ha h => ⟨⟨by have := hlt a ha; omega, h.2⟩, by omega⟩
  have h3 := hlt _ h1
  refine ⟨p, φ, δ, R, X, h3, h1.2, by_contra fun hn => ?_⟩
  have h5 : ((p + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h3
  have h6 (i : Fin 3) : (p + 1 : ℕ) * m + 3 * ((p + 1 : ℕ) * (r + T / cut)) / lac ≤ #{v ∈ act₀ | v.1 = i} := by
    refine le_trans ?_ (hroom i)
    gcongr
  obtain ⟨φ', δ', R', X', h4⟩ := h1.2.step inside hc hl h6 hn
  exact h2 (p + 1, φ', δ', R', X') ⟨rfl, h4⟩

end

end Duplex.Closure
