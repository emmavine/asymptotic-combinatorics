module

public import RuskeySavage.Levels.Divisibility
public import RuskeySavage.Levels.RandomRoles
public import RuskeySavage.Merging.Squares.Thresholds

@[expose] public section

/-!
# Preparation of the pieces

`prepare`: after a bounded number of contractions, and after deleting the links inside the last group, one has
(F1) to (F4) for the new forest, an indexing of its pieces, and a system of random roles such that no protected
place is in the last group and no link joins two places of the last group.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-- Everything that is used in the random choice of the levels. -/
structure Prep (a B C t₁ t₄ : ℝ) (k : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
    (A : V n → Finset (V n)) {ι : Type} [Fintype ι] (pa pb : ι → Place n)
    (R : RoleSys ι (Bool × Bool) k) (N₁ : ℕ) (c : ℝ) : Prop where
  wire : Wiring a B t₁ t₄ M o P W Prot priv A
  many : ManyTypes C o P
  idx : PcIdx P pa pb
  role : R.OK (fun x => ptype o (pa x)) (fun x => ptype o (pb x)) N₁ c
  prot : ∀ x s, (sd pa pb s x).1 ∈ Prot → x ∉ R.rest
  inner : ∀ x y s s', W s(sd pa pb s x, sd pa pb s' y) ≠ 0 → ¬ (x ∈ R.rest ∧ y ∈ R.rest)

lemma newP_empty (P : Finset (Sym2 (V n))) : newP P ∅ = P := by
  unfold newP posK edgesOf; simp

lemma used_empty : used (∅ : Finset (Place n × Place n)) = ∅ := by unfold used; simp

lemma phi_empty (p : Place n) : phi ∅ p = p := phi_of_not (by rw [used_empty]; simp)

lemma links_empty (P : Finset (Sym2 (V n))) : Links P ∅ :=
  ⟨fun κ h => absurd h (notMem_empty _), fun κ h => absurd h (notMem_empty _)⟩

lemma regSize_ge (o : Option (Fin n)) : 2 ^ (n - 1) ≤ regSize o :=
  Nat.pow_le_pow_right (by norm_num) (card_hdirs_ge o)

/-- Loss of pieces of each pair of types. -/
lemma many_new {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} {X : Finset (Sym2 (Place n))}
    {Θ : Finset (V n)} {r m₀ : ℕ} (hP : IsLinearForest P) (hK : Links P K) (hΘ : Touched P K X Θ r m₀)
    (o : Option (Fin n)) (t t' : Bool × Bool) :
    (univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧
      ptype o pq.2 = t').card ≤ (univ.filter fun pq : Place n × Place n => SamePiece (newP P K) pq.1 pq.2 ∧
        ptype o pq.1 = t ∧ ptype o pq.2 = t').card + 2 * Θ.card := by
  have h1 : (univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧
      ptype o pq.2 = t') ⊆ (univ.filter fun pq : Place n × Place n => SamePiece (newP P K) pq.1 pq.2 ∧
        ptype o pq.1 = t ∧ ptype o pq.2 = t') ∪
      univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ pq.1.1 ∈ Θ := by
    intro pq hpq
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hpq
    by_cases h : pq.1.1 ∈ Θ
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, samePiece_new hP hK hΘ h1 h, h2⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc _ ≤ (Θ ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn Prod.fst (fun pq hpq => ?_) fun pq hpq pq' hpq' h => ?_
        · exact mem_coe.2 (mem_product.2 ⟨(mem_filter.1 (mem_coe.1 hpq)).2.2, mem_univ _⟩)
        · have h2 := (mem_filter.1 (mem_coe.1 hpq)).2.1
          have h3 := (mem_filter.1 (mem_coe.1 hpq')).2.1
          have h' : pq.1 = pq'.1 := h
          rw [← h'] at h3
          exact Prod.ext h' ((existsUnique_mate hP h2.1).unique h2 h3)
    _ = 2 * Θ.card := by rw [card_product, card_univ, Fintype.card_bool, mul_comm]

/-- Number of pieces of a pair of types that is lost by a bounded number of positions. -/
lemma manyTypes_of {P P' : Finset (Sym2 (V n))} {o : Option (Fin n)} {C : ℝ} {m : ℕ} (h : ManyTypes C o P)
    (hm : ∀ t t', (univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = t ∧
      ptype o pq.2 = t').card ≤ (univ.filter fun pq : Place n × Place n => SamePiece P' pq.1 pq.2 ∧
        ptype o pq.1 = t ∧ ptype o pq.2 = t').card + m) {C' : ℝ}
    (hC : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') + m ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-C)) : ManyTypes C' o P' := by
  intro j j' hj
  have h1 := h j j' hj
  have h2 := hm (j, true) (j', false)
  have h3 : ((univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧
      ptype o pq.2 = (j', false)).card : ℝ) ≤ (univ.filter fun pq : Place n × Place n =>
        SamePiece P' pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧ ptype o pq.2 = (j', false)).card + m := by
    exact_mod_cast h2
  have h4 : ((univ.filter fun pq : Place n × Place n => SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧
      ptype o pq.2 = (j', false)).card : ℝ) = (univ.filter fun pq : Place n × Place n =>
      SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧ ptype o pq.2 = (j', false)).card := rfl
  have h5 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ (univ.filter fun pq : Place n × Place n =>
      SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧ ptype o pq.2 = (j', false)).card := by
    convert h1
  have h6 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') ≤ (univ.filter fun pq : Place n × Place n =>
      SamePiece P' pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧ ptype o pq.2 = (j', false)).card := by linarith
  convert h6

/-- Thresholds. -/
lemma prep_num (a C : ℝ) (k : ℕ) (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n ∧
    (32 * k : ℝ) * (n : ℝ) ^ (-a) < 1 ∧ (3000 * k + 2 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 2 ∧
    (2000 * k : ℝ) ≤ 2 ^ (n - 1) * (n : ℝ) ^ (-3 : ℝ) / 2 ∧
    (n : ℝ) ^ (-4 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) / 2 ∧ ((1000 * k : ℕ) ^ 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) ∧
    (2 : ℝ) ^ n * (n : ℝ) ^ (-(C + 1)) + 1000 * k ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-C) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => (32 * k : ℝ) * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp hcast).const_mul (32 * k : ℝ)
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcast
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 ((t1.eventually (gt_mem_nhds one_pos)).and
    (t2.eventually_ge_atTop (2 * (3000 * k + 2 : ℝ))))
  obtain ⟨n₂, h2⟩ := rpow_le_two_pow 5
  obtain ⟨n₃, h3⟩ := rpow_le_two_pow (C + 2)
  refine ⟨n₁ + n₂ + n₃ + (1000 * k) ^ 2 + 8000 * k + 4, fun n hn => ?_⟩
  obtain ⟨g1, g2⟩ := h1 n (by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hk8 : (8000 * k : ℝ) ≤ n := by exact_mod_cast (by omega : 8000 * k ≤ n)
  have hadd : ∀ r s : ℝ, (n : ℝ) ^ r * (n : ℝ) ^ s = (n : ℝ) ^ (r + s) := fun r s =>
    (Real.rpow_add hn0 r s).symm
  have hp : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hn0 r
  have hone : (n : ℝ) ^ (1 : ℝ) = n := Real.rpow_one _
  have hmul : ∀ r : ℝ, (n : ℝ) ^ r * n = (n : ℝ) ^ (r + 1) := fun r => by
    rw [Real.rpow_add hn0, Real.rpow_one]
  refine ⟨by omega, g1, by linarith, ?_, ?_, ?_, ?_⟩
  · have g3 := h2 n (by omega)
    have e1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : (n : ℝ) ^ (2 : ℝ) ≤ 2 ^ n * (n : ℝ) ^ (-3 : ℝ) := by
      calc (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by rw [hadd]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right g3 (hp _).le
    have e3 : (n : ℝ) ^ (2 : ℝ) = n * n := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, ← hadd, hone]
    rw [e3, e1] at e2
    nlinarith
  · have e1 : (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-4 : ℝ) * n := by
      rw [hmul]; norm_num
    rw [e1]; nlinarith [hp (-4 : ℝ)]
  · rw [hone]; exact_mod_cast (by omega : (1000 * k) ^ 2 ≤ n)
  · have g3 := h3 n (by omega)
    have e1 : (n : ℝ) ^ (-C) = (n : ℝ) ^ (-(C + 1)) * n := by
      rw [hmul]; congr 1; ring
    have e2 : (n : ℝ) ≤ 2 ^ n * (n : ℝ) ^ (-(C + 1)) := by
      calc (n : ℝ) = (n : ℝ) ^ (C + 2) * (n : ℝ) ^ (-(C + 1)) := by
            rw [hadd, show C + 2 + -(C + 1) = 1 by ring, hone]
        _ ≤ _ := mul_le_mul_of_nonneg_right g3 (hp _).le
    rw [e1, ← mul_assoc]
    nlinarith

/-- Smaller thresholds. -/
lemma Wiring.mono_t {a B t₁ t₄ t₁' t₄' : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
    {A : V n → Finset (V n)} (hW : Wiring a B t₁ t₄ M o P W Prot priv A) (h1 : t₁' ≤ t₁) (h4 : t₄' ≤ t₄) :
    Wiring a B t₁' t₄' M o P W Prot priv A :=
  { hW with
    A_card := fun x => h1.trans (hW.A_card x)
    list2 := fun i x hg => h1.trans (hW.list2 i x hg)
    list3 := fun x i i' h h' h'' => h1.trans (hW.list3 x i i' h h' h'')
    list4 := fun j i hi => h4.trans (hW.list4 j i hi) }

section Rest

variable {P : Finset (Sym2 (V n))} {ι : Type} [Fintype ι] {pa pb : ι → Place n}

/-- Places of a set of pieces. -/
noncomputable def plOf (pa pb : ι → Place n) (S : Finset ι) : Finset (Place n) :=
  (S ×ˢ (univ : Finset Bool)).image fun q => sd pa pb q.2 q.1

lemma mem_plOf {S : Finset ι} {p : Place n} : p ∈ plOf pa pb S ↔ ∃ x ∈ S, ∃ s, sd pa pb s x = p := by
  unfold plOf
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, s⟩, h, rfl⟩; exact ⟨x, (mem_product.1 h).1, s, rfl⟩
  · rintro ⟨x, hx, s, rfl⟩; exact ⟨(x, s), mem_product.2 ⟨hx, mem_univ _⟩, rfl⟩

lemma card_plOf (S : Finset ι) : (plOf pa pb S).card ≤ 2 * S.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]

/-- Links inside a set of pieces. -/
noncomputable def lkOf (pa pb : ι → Place n) (S : Finset ι) : Finset (Sym2 (Place n)) :=
  (plOf pa pb S ×ˢ plOf pa pb S).image fun q => s(q.1, q.2)

lemma touched_rest (hP : IsLinearForest P) (hI : PcIdx P pa pb) (S : Finset ι) {r m₀ : ℕ}
    (hm : 2 * S.card ≤ m₀) : Touched P ∅ (lkOf pa pb S) ((plOf pa pb S).image Prod.fst) r m₀ where
  ends κ hκ := absurd hκ (notMem_empty _)
  closed v hv w hvw hw := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    obtain ⟨x, hx, s, rfl⟩ := mem_plOf.1 hp
    by_cases h : (sd pa pb s x).1 = w
    · rw [← h]; exact hv
    · have h1 : Active P (w, false) := by simpa [Active] using hw
      have h2 : SamePiece P (sd pa pb s x) (w, false) :=
        ⟨hI.active x s, h1, fun h' => h (by rw [h']), hvw⟩
      obtain ⟨y, s', hy⟩ := (hI.act _).1 h1
      rw [← hy] at h2
      have h3 := hI.eq_of_same hP h2
      subst h3
      exact mem_image.2 ⟨(w, false), mem_plOf.2 ⟨x, hx, s', hy⟩, rfl⟩
  forb e he p hp := by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    exacts [mem_image_of_mem _ h1, mem_image_of_mem _ h2]
  loc x := (card_le_card (filter_subset _ _)).trans (card_image_le.trans ((card_plOf S).trans hm))
  deg_forb p := by
    refine le_trans ?_ ((card_plOf (pa := pa) (pb := pb) S).trans hm)
    unfold deg
    refine (card_le_card (t := (plOf pa pb S).image fun q => s(p, q)) fun e he => ?_).trans card_image_le
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h1
    obtain ⟨h3, h4⟩ := mem_product.1 hq
    rcases Sym2.mem_iff.1 h2 with rfl | rfl
    · exact mem_image.2 ⟨q.2, h4, rfl⟩
    · exact mem_image.2 ⟨q.1, h3, Sym2.eq_swap⟩

end Rest

/-- Bound for the size of the groups. -/
def grpN (k : ℕ) : ℕ := Fintype.card ((Bool × Bool) × (Bool × Bool)) * (6 * k) + 6 * k

lemma grpN_eq (k : ℕ) : grpN k = 102 * k := by
  have : Fintype.card ((Bool × Bool) × (Bool × Bool)) = 16 := by decide
  unfold grpN; rw [this]; ring

/-- **Preparation.** The exponents do not depend on `k`. -/
theorem prepare (a B C : ℝ) (k : ℕ) [NeZero k] (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n))), (∀ v, deg M v ≤ 1) →
      FinalData a B C M o P → ∃ (P' : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
        (priv : V n → Bool) (A : V n → Finset (V n)) (ι : Type) (_ : Fintype ι) (pa pb : ι → Place n)
        (R : RoleSys ι (Bool × Bool) k), P ⊆ P' ∧
          Prep (a / 2 / 2) (B + 1 + 1) (C + 1) ((n : ℝ) ^ (3 / 5 : ℝ) / 2)
            (regSize o * (n : ℝ) ^ (-3 : ℝ) / 2) k M o P' W Prot priv A pa pb R (grpN k) (cTri k) := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨r₁, -, h₁⟩ := contract a B 1 ha zero_le_one
  obtain ⟨n₁, h₁⟩ := h₁ (16 * k) (by omega)
  obtain ⟨r₂, -, h₂⟩ := contract (a / 2) (B + 1) 1 (by linarith) zero_le_one
  obtain ⟨n₂, h₂⟩ := h₂ (204 * k) (by omega)
  obtain ⟨n₃, h₃⟩ := prep_num a C k ha
  refine ⟨n₁ + n₂ + n₃, fun n hn M o P hM hF => ?_⟩
  obtain ⟨hn2, e1, e2, e3, e4, e5, e6⟩ := h₃ n (by omega)
  obtain ⟨hmany, W, Prot, priv, A, hW⟩ := hF
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : (2 : ℝ) ^ (n - 1) ≤ regSize o := by exact_mod_cast regSize_ge o
  have hL0 : (0 : ℝ) ≤ regSize o := Nat.cast_nonneg _
  have h3p : 0 < (n : ℝ) ^ (-3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hbig : (2000 * k : ℝ) ≤ regSize o * (n : ℝ) ^ (-3 : ℝ) / 2 :=
    e3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL h3p.le) (by norm_num))
  have h43 : (n : ℝ) ^ (-4 : ℝ) * regSize o ≤ regSize o * (n : ℝ) ^ (-3 : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right e4 hL0
    linarith
  -- contractions
  obtain ⟨K, hK, hKW, hKc, hdiv⟩ := divide hW hk1 (by linarith) e1
  have hKc' : 4 * K.card ≤ 16 * k := by omega
  have hP := hW.forest
  have hΘ₁ := touched_touch (r := r₁) hP hK hKc'
  have hΘ₁c : ((touch P K).card : ℝ) ≤ 16 * k := by exact_mod_cast (card_touch hP hK).trans hKc'
  obtain ⟨W₁, hW₁, -⟩ := h₁ n (by omega) _ _ M o P W Prot priv A K ∅ (touch P K) hM (by linarith)
    (h43.trans (by linarith)) hW hK hKW hΘ₁ (by
      rw [card_empty, Nat.cast_zero]; exact Real.rpow_nonneg hn0.le _)
  -- pieces and roles
  have hP₁ := hW₁.forest
  obtain ⟨ι, _, pa, pb, hI⟩ := exists_pieces hP₁
  obtain ⟨R, hR⟩ := exists_roles (k := k) (fun x => ptype o (pa x)) (fun x => ptype o (pb x)) fun t => by
    have h := hdiv t
    rw [hI.card_type o t] at h
    convert h
  have hRc : 2 * R.rest.card ≤ 204 * k := by
    have h1 := hR.rest_card
    have h2 := grpN_eq k
    unfold grpN at h2
    omega
  -- links inside the rest
  have hΘ₂ := touched_rest (r := r₂) hP₁ hI R.rest hRc
  have hpl : (plOf pa pb R.rest).card ≤ 204 * k := (card_plOf _).trans hRc
  have hΘ₂c : (((plOf pa pb R.rest).image Prod.fst).card : ℝ) ≤ 204 * k := by
    exact_mod_cast card_image_le.trans hpl
  obtain ⟨W₂, hW₂, hW₂'⟩ := h₂ n (by omega) _ _ M o (newP P K) W₁ _ priv _ ∅ (lkOf pa pb R.rest)
    ((plOf pa pb R.rest).image Prod.fst) hM (by push_cast; linarith) (by push_cast; linarith) hW₁
    (links_empty _) (fun κ h => absurd h (notMem_empty _)) hΘ₂ (by
      refine le_trans ?_ e5
      have h1 : (lkOf pa pb R.rest).card ≤ (1000 * k) ^ 2 := by
        refine card_image_le.trans ?_
        rw [card_product, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h1)
  rw [newP_empty] at hW₂
  refine ⟨newP P K, W₂, _, priv, _, ι, inferInstance, pa, pb, R, subset_union_left,
    { wire := Wiring.mono_t hW₂ (by push_cast; linarith) (by push_cast; linarith), many := ?_, idx := hI, role := hR
      prot := fun x s hx hxr => ?_, inner := fun x y s s' h hxy => ?_ }⟩
  · refine manyTypes_of (m := 32 * k) hmany (fun t t' => ?_) (by push_cast; linarith)
    refine (many_new hP hK hΘ₁ o t t').trans (Nat.add_le_add_left ?_ _)
    have := card_touch hP hK
    omega
  · exact (Finset.mem_sdiff.1 hx).2 (mem_image.2 ⟨_, mem_plOf.2 ⟨x, hxr, s, rfl⟩, rfl⟩)
  · have h1 := (hW₂' _ _ h).2
    rw [phi_empty, phi_empty] at h1
    exact h1 (mem_image.2 ⟨(sd pa pb s x, sd pa pb s' y), mem_product.2 ⟨mem_plOf.2 ⟨x, hxy.1, s, rfl⟩,
      mem_plOf.2 ⟨y, hxy.2, s', rfl⟩⟩, rfl⟩)

end Combined.Lev
