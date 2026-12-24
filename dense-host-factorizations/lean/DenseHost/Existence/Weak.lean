module

public import DenseHost.Existence.Factor
public import DenseHost.Inclusion.Weight

@[expose] public section

/-!
# The weak form of Lemma 7.3

`section7aWeak : Section7aWeak`: a dense host has at least `exp (-C N^(8/5))` times the random-graph number of
`j`-factors. Only Hall's theorem is used: a random subgraph is completed by a small bipartite factor.
-/

namespace DenseHost.Existence

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

variable {N n g j : ℕ} {G : SimpleGraph (Fin N)}

/-! ## A balanced cut -/

/-- The number of neighbours of `v` on the other side of `L`. -/
def cr (G : SimpleGraph (Fin N)) (L : Finset (Fin N)) (v : Fin N) : ℕ :=
  (univ.filter fun u => G.Adj v u ∧ (u ∈ L ↔ v ∉ L)).card

lemma exists_cut {G : SimpleGraph (Fin (2 * n))} (hG : IsRegular G g) (hn : 0 < n)
    (hsmall : 4 * (n : ℝ) * Real.exp 2 * Real.exp (-((g : ℝ) ^ 2 / (8 * n))) < 1) :
    ∃ L : Finset (Fin (2 * n)), L.card = n ∧ Lᶜ.card = n ∧ ∀ v, g ≤ 4 * cr G L v := by
  have e : Fin n × Bool ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [mul_comm])
  set side : (Fin n → Bool) → Fin n × Bool → Bool := fun σ p => xor (σ p.1) p.2 with hside
  set Lσ : (Fin n → Bool) → Finset (Fin (2 * n)) := fun σ => univ.filter fun v => side σ (e.symm v) = true with hLσ
  have hcardL : ∀ σ, (Lσ σ).card = n := by
    intro σ
    have h : Lσ σ = univ.image fun i : Fin n => e (i, !σ i) := by
      ext v
      simp only [hLσ, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        refine ⟨(e.symm v).1, ?_⟩
        have h2 : (!σ (e.symm v).1) = (e.symm v).2 := by
          rw [hside] at h; dsimp only at h
          revert h
          cases σ (e.symm v).1 <;> cases (e.symm v).2 <;> simp
        rw [h2, Prod.mk.eta, e.apply_symm_apply]
      · rintro ⟨i, rfl⟩
        rw [e.symm_apply_apply, hside]
        dsimp only
        cases σ i <;> rfl
    rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i i' h
    exact (Prod.ext_iff.1 (e.injective h)).1
  set lam : ℝ := (g : ℝ) / n with hlam
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) hnr.le
  have hg2 : g ≤ 2 * n := by
    have h1 := hG (e (⟨0, hn⟩, true))
    rw [← h1]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  -- the exponential moment of the cross degree
  have mom : ∀ v : Fin (2 * n), ∑ σ : Fin n → Bool, Real.exp (-(lam * cr G (Lσ σ) v)) ≤
      2 * (2 ^ n * Real.exp (-(lam * ((g : ℝ) - 2) / 2) + n * (lam ^ 2 / 8))) := by
    intro v
    set i0 := (e.symm v).1 with hi0
    set r0 := (e.symm v).2 with hr0
    set a : Fin n → Bool → ℕ := fun i r => if G.Adj v (e (i, r)) then 1 else 0 with ha
    set X : Bool → Fin n → Bool → ℕ := fun t i s => ∑ r : Bool, if xor s r ≠ xor t r0 then a i r else 0 with hX
    set ψ : Bool → Fin n → Bool → ℝ := fun t i s => if i = i0 then 1 else Real.exp (-(lam * X t i s)) with hψ
    have h1 : ∀ σ : Fin n → Bool, Real.exp (-(lam * cr G (Lσ σ) v)) ≤ ∑ t : Bool, ∏ i, ψ t i (σ i) := by
      intro σ
      refine le_trans ?_ (single_le_sum (f := fun t => ∏ i, ψ t i (σ i))
        (fun t _ => prod_nonneg fun i _ => by rw [hψ]; dsimp only; split_ifs <;> positivity) (mem_univ (σ i0)))
      have hcr : ∑ i ∈ univ.erase i0, X (σ i0) i (σ i) ≤ cr G (Lσ σ) v := by
        have hc : cr G (Lσ σ) v = ∑ i : Fin n, X (σ i0) i (σ i) := by
          unfold cr
          rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => ?_
          rw [hX]; dsimp only
          refine sum_congr rfl fun r _ => ?_
          have hmem : ∀ w, w ∈ Lσ σ ↔ side σ (e.symm w) = true := fun w => by rw [hLσ]; simp
          have hiff : (e (i, r) ∈ Lσ σ ↔ v ∉ Lσ σ) ↔ xor (σ i) r ≠ xor (σ i0) r0 := by
            rw [hmem, hmem, e.symm_apply_apply, hside]
            dsimp only
            rw [← hi0, ← hr0]
            cases xor (σ i) r <;> cases xor (σ i0) r0 <;> simp
          rw [ha]; dsimp only
          by_cases h1 : G.Adj v (e (i, r))
          · by_cases h2 : xor (σ i) r ≠ xor (σ i0) r0
            · rw [if_pos ⟨h1, hiff.2 h2⟩, if_pos h2, if_pos h1]
            · rw [if_neg (fun c => h2 (hiff.1 c.2)), if_neg h2]
          · rw [if_neg (fun c => h1 c.1), if_neg h1, ite_self]
        rw [hc]
        exact sum_le_sum_of_subset (erase_subset _ _)
      have h2 : ∏ i, ψ (σ i0) i (σ i) = Real.exp (-(lam * ∑ i ∈ univ.erase i0, (X (σ i0) i (σ i) : ℝ))) := by
        rw [← mul_prod_erase univ _ (mem_univ i0), mul_sum, ← sum_neg_distrib, Real.exp_sum]
        rw [show ψ (σ i0) i0 (σ i0) = 1 from if_pos rfl, one_mul]
        exact prod_congr rfl fun i hi => if_neg (mem_erase.1 hi).1
      rw [h2]
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hlam0))
      exact_mod_cast hcr
    refine (sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [sum_comm]
    have h3 : ∀ t : Bool, ∑ σ : Fin n → Bool, ∏ i, ψ t i (σ i) ≤
        2 ^ n * Real.exp (-(lam * ((g : ℝ) - 2) / 2) + n * (lam ^ 2 / 8)) := by
      intro t
      rw [← Fintype.prod_sum]
      set m : Fin n → ℝ := fun i => (a i true : ℝ) + a i false with hm
      have h4 : ∀ i, ∑ s : Bool, ψ t i s ≤
          2 * Real.exp (-(lam * (if i = i0 then 0 else m i) / 2) + lam ^ 2 / 8) := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hi : i = i0
        · rw [hψ]; dsimp only
          rw [if_pos hi, if_pos hi, if_pos hi, mul_zero, zero_div, neg_zero, zero_add]
          have := Real.one_le_exp (show 0 ≤ lam ^ 2 / 8 by positivity)
          linarith
        rw [if_neg hi]
        have hpair : Real.exp (-(lam * X t i true)) + Real.exp (-(lam * X t i false)) =
            Real.exp (-(lam * a i true)) + Real.exp (-(lam * a i false)) := by
          have hXv : ∀ s, X t i s = a i (!(xor s (xor t r0))) := by
            intro s
            rw [hX]; dsimp only
            rw [Fintype.sum_bool]
            cases s <;> cases t <;> cases r0 <;> simp
          rw [hXv, hXv]
          rcases Bool.eq_false_or_eq_true (xor t r0) with h | h <;>
            simp only [h, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false]
          exact add_comm _ _
        rw [hψ]; dsimp only
        rw [if_neg hi, if_neg hi, hpair, hm]
        dsimp only
        have hb : ∀ r, a i r = 0 ∨ a i r = 1 := fun r => by
          rw [ha]; dsimp only; split_ifs <;> simp
        have h8 : 0 ≤ lam ^ 2 / 8 := by positivity
        have same : ∀ x : ℝ, Real.exp (-(lam * x)) + Real.exp (-(lam * x)) ≤
            2 * Real.exp (-(lam * (x + x) / 2) + lam ^ 2 / 8) := by
          intro x
          have : Real.exp (-(lam * x)) ≤ Real.exp (-(lam * (x + x) / 2) + lam ^ 2 / 8) :=
            Real.exp_le_exp.2 (by linarith)
          linarith
        have diff : 1 + Real.exp (-lam) ≤ 2 * Real.exp (-(lam / 2) + lam ^ 2 / 8) := by
          have h9 := Real.cosh_le_exp_half_sq (lam / 2)
          rw [Real.cosh_eq] at h9
          have h10 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-(lam / 2))).le
          have e1 : Real.exp (-(lam / 2)) * ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) =
              (1 + Real.exp (-lam)) / 2 := by
            rw [mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
            congr 3; ring
          have e2 : Real.exp (-(lam / 2)) * Real.exp ((lam / 2) ^ 2 / 2) = Real.exp (-(lam / 2) + lam ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e1, e2] at h10
          linarith
        rcases hb true with h5 | h5 <;> rcases hb false with h6 | h6 <;> rw [h5, h6]
        · exact same _
        · simpa using diff
        · rw [add_comm]; simpa using diff
        · exact same _
      have h0 : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ ∑ s : Bool, ψ t i s := fun i _ =>
        sum_nonneg fun s _ => by rw [hψ]; dsimp only; split_ifs <;> positivity
      refine (Finset.prod_le_prod₀ h0 fun i _ => h4 i).trans ?_
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hsum : (g : ℝ) - 2 ≤ ∑ i, if i = i0 then 0 else m i := by
        have h5 : ∑ i, m i = g := by
          have h6 := hG v
          have h7 : (univ.filter (G.Adj v)).card = ∑ i : Fin n, ∑ r : Bool, a i r := by
            rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
          rw [h7] at h6
          rw [← h6]
          push_cast
          exact sum_congr rfl fun i _ => by rw [hm, Fintype.sum_bool]
        have h8 : m i0 ≤ 2 := by
          have : ∀ r, a i0 r ≤ 1 := fun r => by rw [ha]; dsimp only; split_ifs <;> omega
          have h9 : (a i0 true : ℝ) ≤ 1 := by exact_mod_cast this true
          have h10 : (a i0 false : ℝ) ≤ 1 := by exact_mod_cast this false
          rw [hm]; dsimp only; linarith
        have h9 : ∑ i, (if i = i0 then 0 else m i) = ∑ i, m i - m i0 := by
          have h10 : ∀ i, (if i = i0 then 0 else m i) = m i - (if i = i0 then m i0 else 0) := by
            intro i; split_ifs with h
            · rw [h, sub_self]
            · rw [sub_zero]
          simp only [h10]
          rw [sum_sub_distrib, sum_ite_eq' univ i0, if_pos (mem_univ _)]
        rw [h9, h5]; linarith
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_neg_distrib, ← sum_div, ← mul_sum]
      have h11 := mul_le_mul_of_nonneg_left hsum hlam0
      linarith
    refine (sum_le_sum fun t _ => h3 t).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  -- union bound
  have hex : ∃ σ : Fin n → Bool, ∀ v, g ≤ 4 * cr G (Lσ σ) v := by
    by_contra hcon
    have h1 : ∀ σ : Fin n → Bool, (1 : ℝ) ≤ ∑ v, Real.exp (lam * g / 4 - lam * cr G (Lσ σ) v) := by
      intro σ
      obtain ⟨v, hv⟩ := not_forall.1 (fun h => hcon ⟨σ, h⟩)
      refine le_trans (Real.one_le_exp ?_)
        (single_le_sum (f := fun v => Real.exp (lam * g / 4 - lam * cr G (Lσ σ) v))
          (fun _ _ => (Real.exp_pos _).le) (mem_univ v))
      have h2 : (4 : ℝ) * cr G (Lσ σ) v ≤ g := by exact_mod_cast (not_le.1 hv).le
      have h3 := mul_le_mul_of_nonneg_left h2 hlam0
      linarith
    have h2 := sum_le_sum (s := univ) fun σ (_ : σ ∈ univ) => h1 σ
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_comm] at h2
    set Z : ℝ := Real.exp (lam * g / 4) * (2 * (2 ^ n * Real.exp (-(lam * ((g : ℝ) - 2) / 2) + n * (lam ^ 2 / 8))))
      with hZ
    have h3 : ∀ v ∈ (univ : Finset (Fin (2 * n))),
        ∑ σ : Fin n → Bool, Real.exp (lam * g / 4 - lam * cr G (Lσ σ) v) ≤ Z := by
      intro v _
      have h4 := mul_le_mul_of_nonneg_left (mom v) (Real.exp_pos (lam * g / 4)).le
      rw [← hZ, mul_sum] at h4
      refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) h4
      rw [← Real.exp_add, sub_eq_add_neg]
    have h4 := h2.trans (sum_le_sum h3)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : ((2 * n : ℕ) : ℝ) * Z ≤
        (2 : ℝ) ^ n * (4 * (n : ℝ) * Real.exp 2 * Real.exp (-((g : ℝ) ^ 2 / (8 * n)))) := by
      have e1 : Real.exp (lam * g / 4) * Real.exp (-(lam * ((g : ℝ) - 2) / 2) + n * (lam ^ 2 / 8)) ≤
          Real.exp 2 * Real.exp (-((g : ℝ) ^ 2 / (8 * n))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h6 : lam ≤ 2 := by
          rw [hlam, div_le_iff₀ hnr]; exact_mod_cast hg2
        have h7 : lam * g / 4 + (-(lam * ((g : ℝ) - 2) / 2) + n * (lam ^ 2 / 8)) =
            lam + -((g : ℝ) ^ 2 / (8 * n)) := by
          rw [hlam]; field_simp; ring
        linarith
      have h8 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 4 * n * 2 ^ n by positivity)
      refine (le_of_eq ?_).trans (h8.trans_eq (by ring))
      rw [hZ]; push_cast; ring
    have h6 := h4.trans h5
    push_cast at h6
    have h7 := mul_lt_mul_of_pos_left hsmall (show (0 : ℝ) < 2 ^ n by positivity)
    linarith
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨Lσ σ, hcardL σ, ?_, hσ⟩
  rw [card_compl, Fintype.card_fin, hcardL]
  omega

/-! ## Random subgraphs -/

/-- The weight of a subset of `X` when each element is kept with probability `p`. -/
def wX {α : Type*} (p : ℝ) (X x : Finset α) : ℝ := p ^ x.card * (1 - p) ^ (X.card - x.card)

lemma wX_nonneg {α : Type*} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X x : Finset α) : 0 ≤ wX p X x :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma sum_wX {α : Type*} [DecidableEq α] (p : ℝ) (X : Finset α) : ∑ x ∈ X.powerset, wX p X x = 1 := by
  unfold wX
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

lemma sum_powerset_disj {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) (f : Finset α → ℝ) :
    ∑ W ∈ (A ∪ B).powerset, f W = ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, f (a ∪ b) := by
  rw [← sum_product']
  have hsplit : ∀ a b : Finset α, a ⊆ A → b ⊆ B → (a ∪ b) ∩ A = a ∧ (a ∪ b) ∩ B = b := by
    intro a b ha hb
    constructor
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (hb h1) (disjoint_left.1 h h2)
      · exact fun h1 => ⟨Or.inl h1, ha h1⟩
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h2 (disjoint_left.1 h (ha h1))
        · exact h1
      · exact fun h1 => ⟨Or.inr h1, hb h1⟩
  refine sum_bij' (fun W _ => (W ∩ A, W ∩ B)) (fun q _ => q.1 ∪ q.2) (fun W _ => ?_) (fun q hq => ?_) (fun W hW => ?_)
    (fun q hq => ?_) fun W hW => ?_
  · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hq
    exact mem_powerset.2 (union_subset_union (mem_powerset.1 h1) (mem_powerset.1 h2))
  · dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hW)]
  · obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h3, h4⟩ := hsplit q.1 q.2 (mem_powerset.1 h1) (mem_powerset.1 h2)
    exact Prod.ext h3 h4
  · dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hW)]

lemma wX_union {α : Type*} [DecidableEq α] (p : ℝ) {A B a b : Finset α} (h : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    wX p (A ∪ B) (a ∪ b) = wX p A a * wX p B b := by
  unfold wX
  rw [card_union_of_disjoint h, card_union_of_disjoint (disjoint_of_subset_left ha (disjoint_of_subset_right hb h))]
  have h1 := card_le_card ha
  have h2 := card_le_card hb
  rw [show A.card + B.card - (a.card + b.card) = (A.card - a.card) + (B.card - b.card) by omega, pow_add, pow_add]
  ring

/-- Two disjoint sets of the same size receive the same number of elements with probability at least `1/(m+1)`. -/
lemma balanced {α : Type*} [DecidableEq α] {E A B : Finset α} (hA : A ⊆ E) (hB : B ⊆ E) (hAB : Disjoint A B)
    (hm : A.card = B.card) (p : ℝ) :
    1 / ((A.card : ℝ) + 1) ≤ ∑ W ∈ E.powerset.filter (fun W => (W ∩ A).card = (W ∩ B).card), wX p E W := by
  set C := E \ (A ∪ B) with hC
  have hE : E = A ∪ (B ∪ C) := by
    rw [← union_assoc, hC, union_sdiff_of_subset (union_subset hA hB)]
  have hBC : Disjoint B C := disjoint_of_subset_left subset_union_right disjoint_sdiff
  have hABC : Disjoint A (B ∪ C) :=
    disjoint_union_right.2 ⟨hAB, disjoint_of_subset_left subset_union_left disjoint_sdiff⟩
  set m := A.card with hmA
  set β : ℕ → ℝ := fun k => (m.choose k : ℝ) * (p ^ k * (1 - p) ^ (m - k)) with hβ
  have hβsum : ∀ (X : Finset α), X.card = m → ∀ k, ∑ x ∈ X.powersetCard k, wX p X x = β k := by
    intro X hX k
    have h : ∀ x ∈ X.powersetCard k, wX p X x = p ^ k * (1 - p) ^ (m - k) := by
      intro x hx
      unfold wX
      rw [(mem_powersetCard.1 hx).2, hX]
    rw [sum_congr rfl h, sum_const, card_powersetCard, hX, nsmul_eq_mul]
  have key : ∑ W ∈ E.powerset.filter (fun W => (W ∩ A).card = (W ∩ B).card), wX p E W =
      ∑ k ∈ range (m + 1), β k ^ 2 := by
    rw [sum_filter, hE, sum_powerset_disj hABC]
    have h1 : ∀ a ∈ A.powerset, ∑ q ∈ (B ∪ C).powerset,
        (if ((a ∪ q) ∩ A).card = ((a ∪ q) ∩ B).card then wX p (A ∪ (B ∪ C)) (a ∪ q) else 0) =
        wX p A a * β a.card := by
      intro a ha
      have haA := mem_powerset.1 ha
      rw [sum_powerset_disj hBC, ← hβsum B (hm ▸ hmA ▸ rfl) a.card, powersetCard_eq_filter, sum_filter, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hbB := mem_powerset.1 hb
      have h2 : ∀ c ∈ C.powerset, (if ((a ∪ (b ∪ c)) ∩ A).card = ((a ∪ (b ∪ c)) ∩ B).card then
          wX p (A ∪ (B ∪ C)) (a ∪ (b ∪ c)) else 0) =
          (if b.card = a.card then wX p A a * wX p B b else 0) * wX p C c := by
        intro c hc
        have hcC := mem_powerset.1 hc
        have hcA : Disjoint c A := disjoint_of_subset_left hcC
          (disjoint_of_subset_right subset_union_left sdiff_disjoint)
        have hcB : Disjoint c B := disjoint_of_subset_left hcC
          (disjoint_of_subset_right subset_union_right sdiff_disjoint)
        have e1 : (a ∪ (b ∪ c)) ∩ A = a := by
          rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 haA,
            disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hbB hAB.symm), disjoint_iff_inter_eq_empty.1 hcA,
            union_empty, union_empty]
        have e2 : (a ∪ (b ∪ c)) ∩ B = b := by
          rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 hbB,
            disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left haA hAB), disjoint_iff_inter_eq_empty.1 hcB,
            union_empty, empty_union]
        rw [e1, e2, wX_union p hABC haA (union_subset_union hbB hcC), wX_union p hBC hbB hcC]
        by_cases h : a.card = b.card
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
      rw [sum_congr rfl h2, ← mul_sum, sum_wX, mul_one, mul_ite, mul_zero]
    rw [sum_congr rfl h1, sum_powerset]
    refine sum_congr (by rw [hmA]) fun k _ => ?_
    have h3 : ∀ a ∈ A.powersetCard k, wX p A a * β a.card = wX p A a * β k := fun a ha => by
      rw [(mem_powersetCard.1 ha).2]
    rw [sum_congr rfl h3, ← sum_mul, hβsum A hmA.symm, sq]
  have hone : ∑ k ∈ range (m + 1), β k = 1 := by
    have h := sum_wX p A
    rw [sum_powerset] at h
    rw [← h]
    exact sum_congr (by rw [hmA]) fun k _ => (hβsum A hmA.symm k).symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (m + 1)) (f := β)
  rw [hone, one_pow, card_range, Nat.cast_add, Nat.cast_one] at hcs
  rw [key, div_le_iff₀ (show (0 : ℝ) < (m : ℝ) + 1 from Nat.cast_add_one_pos m), mul_comm]
  exact hcs

/-- The number of elements of a fixed set is concentrated. -/
lemma conc (G : SimpleGraph (Fin N)) {p d : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hd : 0 ≤ d) (hN : 0 < N)
    {Z : Finset (Sym2 (Fin N))} (hZ : Z ⊆ G.edgeFinset) (hZc : Z.card ≤ N) :
    ∑ W ∈ G.edgeFinset.powerset.filter (fun W => d < |((W ∩ Z).card : ℝ) - p * Z.card|), wt G p W ≤
      2 * Real.exp (-(d ^ 2 / (4 * N))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set E := G.edgeFinset with hE
  set t : ℝ := d / (2 * N) with ht
  have ht0 : 0 ≤ t := div_nonneg hd (by positivity)
  have mom : ∀ l : ℝ, l ^ 2 = t ^ 2 →
      ∑ W ∈ E.powerset, wt G p W * Real.exp (l * (((W ∩ Z).card : ℝ) - p * Z.card)) ≤ Real.exp (t ^ 2 * Z.card) := by
    intro l hl
    have h := exp_moment G h0 h1 (fun e => if e ∈ Z then l else 0)
    have e1 : ∀ W ∈ E.powerset, (∑ e ∈ E, ((if e ∈ W then 1 else 0) - p) * (if e ∈ Z then l else 0)) =
        l * (((W ∩ Z).card : ℝ) - p * Z.card) := by
      intro W _
      have e2 : ∀ e ∈ E, ((if e ∈ W then 1 else 0) - p) * (if e ∈ Z then l else 0) =
          if e ∈ Z then l * ((if e ∈ W then 1 else 0) - p) else 0 := by
        intro e _
        split_ifs <;> ring
      rw [sum_congr rfl e2, sum_ite_mem, inter_eq_right.2 hZ, ← mul_sum, sum_sub_distrib, sum_ite_mem, sum_const,
        sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, inter_comm, mul_comm (Z.card : ℝ)]
    have e3 : ∑ e ∈ E, (if e ∈ Z then l else (0 : ℝ)) ^ 2 = t ^ 2 * Z.card := by
      have e4 : ∀ e ∈ E, (if e ∈ Z then l else (0 : ℝ)) ^ 2 = if e ∈ Z then t ^ 2 else 0 := by
        intro e _
        split_ifs
        · exact hl
        · exact zero_pow two_ne_zero
      rw [sum_congr rfl e4, sum_ite_mem, inter_eq_right.2 hZ, sum_const, nsmul_eq_mul, mul_comm]
    rw [← hE, e3] at h
    refine le_trans (le_of_eq (sum_congr rfl fun W hW => ?_)) h
    rw [e1 W hW]
  set bad := E.powerset.filter (fun W => d < |((W ∩ Z).card : ℝ) - p * Z.card|) with hbad
  have h2 : ∀ W ∈ bad, wt G p W ≤ Real.exp (-(t * d)) *
      (wt G p W * Real.exp (t * (((W ∩ Z).card : ℝ) - p * Z.card)) +
        wt G p W * Real.exp (-t * (((W ∩ Z).card : ℝ) - p * Z.card))) := by
    intro W hW
    have h3 := (mem_filter.1 hW).2
    set y : ℝ := ((W ∩ Z).card : ℝ) - p * Z.card with hy
    have h4 : (1 : ℝ) ≤ Real.exp (-(t * d)) * (Real.exp (t * y) + Real.exp (-t * y)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.1 h3 with h | h
      · have h5 := mul_le_mul_of_nonneg_left h.le ht0
        exact le_add_of_le_of_nonneg (Real.one_le_exp (by linarith)) (Real.exp_pos _).le
      · have h5 := mul_le_mul_of_nonneg_left h.le ht0
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp (by linarith))
    have h6 := mul_le_mul_of_nonneg_left h4 (wt_nonneg G h0 h1 W)
    rw [mul_one] at h6
    exact h6.trans_eq (by ring)
  have h3 : ∀ l : ℝ, l ^ 2 = t ^ 2 → ∑ W ∈ bad, wt G p W * Real.exp (l * (((W ∩ Z).card : ℝ) - p * Z.card)) ≤
      Real.exp (t ^ 2 * N) := by
    intro l hl
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun W _ _ =>
      mul_nonneg (wt_nonneg G h0 h1 W) (Real.exp_pos _).le).trans ((mom l hl).trans (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZc) (sq_nonneg _)
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h3 t rfl) (h3 (-t) (neg_sq t))) (Real.exp_pos _).le).trans ?_
  have e : Real.exp (-(t * d)) * Real.exp (t ^ 2 * N) = Real.exp (-(d ^ 2 / (4 * N))) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; field_simp; ring
  rw [← two_mul, mul_left_comm, e]

end

end DenseHost.Existence
