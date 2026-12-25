module

public import BoundedDegree.Small.Switch

@[expose] public section

/-!
# The reverse switchings (Lemma V.2): the probability of a new bad event is not much smaller than expected
-/

namespace BoundedDegree.Small

open Finset Equiv
open scoped Classical

noncomputable section

variable {H V Γ : Type*} [Fintype H] [DecidableEq H] {X : H → V} {γ : H → Γ}

/-- The size of the cell of the half-edge `h`, as a real number. -/
def mc (γ : H → Γ) (h : H) : ℝ := (cellCard γ (γ h) : ℝ)

/-- Common hypotheses of the counting estimates. -/
structure Setting (X : H → V) (γ : H → Γ) (s : ℕ) (Ms : ℝ) : Prop where
  one_le : 1 ≤ s
  deg : DegLe X s
  big : 28 * (s : ℝ) ^ 2 ≤ Ms
  cell : ∀ h, Ms ≤ mc γ h

variable {s : ℕ} {Ms : ℝ}

lemma Setting.Ms_pos (S : Setting X γ s Ms) : 0 < Ms := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast S.one_le
  have := S.big
  nlinarith

lemma Setting.mc_pos (S : Setting X γ s Ms) (h : H) : 0 < mc γ h := lt_of_lt_of_le S.Ms_pos (S.cell h)

/-- Disjointness of two pairs. -/
def Disj (p q : H × H) : Prop := q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2

/-- Lemma V.1 for one pair, in the form used below. -/
lemma step_le (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F) (x y : H)
    (L : List (H × H)) (hL : L.length ≤ 2) (hγ : γ x = γ y) (hd : ∀ p ∈ L, Disj (x, y) p) :
    ((withPairs γ F ((x, y) :: L)).card : ℝ) ≤ 2 / mc γ x * (withPairs γ F L).card := by
  have h := upper_step S.one_le S.deg hF x y L hL hγ (fun p hp => hd p hp)
  have hm := S.mc_pos x
  have h28 : 28 * (s : ℝ) ^ 2 ≤ mc γ x := S.big.trans (S.cell x)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have h1 : mc γ x / 2 ≤ mc γ x - 14 * s ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (withPairs γ F ((x, y) :: L)).card)
  unfold mc at h2 ⊢
  linarith

lemma withPairs_nil (F : Finset (Finset (Sym2 H))) : withPairs γ F [] = avoid γ F := by
  unfold withPairs
  exact filter_true_of_mem fun σ _ p hp => absurd hp List.not_mem_nil

lemma bound1 (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F) {a b : H}
    (h : γ a = γ b) : ((withPairs γ F [(a, b)]).card : ℝ) ≤ 2 / mc γ a * (avoid γ F).card := by
  have := step_le S hF a b [] (by simp) h (by simp)
  rwa [withPairs_nil] at this

lemma bound2 (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F) {a b c d : H}
    (h1 : γ a = γ b) (h2 : γ c = γ d) (hd : Disj (a, b) (c, d)) :
    ((withPairs γ F [(a, b), (c, d)]).card : ℝ) ≤ 2 / mc γ a * (2 / mc γ c * (avoid γ F).card) := by
  refine (step_le S hF a b [(c, d)] (by simp) h1 (by simpa using hd)).trans ?_
  have hm := S.mc_pos a
  exact mul_le_mul_of_nonneg_left (bound1 S hF h2) (by positivity)

lemma bound3 (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F) {a b c d e f : H}
    (h1 : γ a = γ b) (h2 : γ c = γ d) (h3 : γ e = γ f) (hd1 : Disj (a, b) (c, d))
    (hd2 : Disj (a, b) (e, f)) (hd3 : Disj (c, d) (e, f)) :
    ((withPairs γ F [(a, b), (c, d), (e, f)]).card : ℝ)
      ≤ 2 / mc γ a * (2 / mc γ c * (2 / mc γ e * (avoid γ F).card)) := by
  refine (step_le S hF a b [(c, d), (e, f)] (by simp) h1 ?_).trans ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [hd1, hd2]
  have hm := S.mc_pos a
  exact mul_le_mul_of_nonneg_left (bound2 S hF h2 h3 hd3) (by positivity)

/-- Union bound. -/
lemma card_le_union {α ι : Type*} [DecidableEq α] (T : Finset α) (I : Finset ι) (A : ι → Finset α) {c : ℝ}
    (hc : ∀ i ∈ I, ((A i).card : ℝ) ≤ c) (hcov : ∀ x ∈ T, ∃ i ∈ I, x ∈ A i) :
    (T.card : ℝ) ≤ I.card * c := by
  have h1 : T ⊆ I.biUnion A := fun x hx => mem_biUnion.2 (hcov x hx)
  have h2 : T.card ≤ ∑ i ∈ I, (A i).card := (card_le_card h1).trans card_biUnion_le
  have h3 : (T.card : ℝ) ≤ ∑ i ∈ I, ((A i).card : ℝ) := by exact_mod_cast h2
  exact h3.trans ((sum_le_sum hc).trans (by simp))

/-- The half-edges at the vertex `v`. -/
def at_ (X : H → V) (v : V) : Finset H := univ.filter fun h => X h = v

lemma mem_at {v : V} {h : H} : h ∈ at_ X v ↔ X h = v := by simp [at_]

/-- The half-edges of the cell of `x`. -/
def cellOf (γ : H → Γ) (x : H) : Finset H := univ.filter fun h => γ h = γ x

lemma card_cellOf (x : H) : ((cellOf γ x).card : ℝ) = mc γ x := rfl

lemma mem_cellOf {x h : H} : h ∈ cellOf γ x ↔ γ h = γ x := by simp [cellOf]

/-- The number of pairs of half-edges of one cell at a common vertex is at most `s` times the cell. -/
lemma card_samevertex (S : Setting X γ s Ms) (x : H) :
    ((((cellOf γ x) ×ˢ univ).filter fun p : H × H => X p.2 = X p.1).card : ℝ) ≤ mc γ x * s := by
  have h : (((cellOf γ x) ×ˢ univ).filter fun p : H × H => X p.2 = X p.1).card
      ≤ ((cellOf γ x).sigma fun h => at_ X (X h)).card := by
    refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) (fun p hp => ?_) (fun p _ q _ e => ?_)
    · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      exact mem_sigma.2 ⟨(mem_product.1 hp1).1, mem_at.2 hp2⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact Prod.ext e.1 e.2
  rw [card_sigma] at h
  have h2 : ∑ h ∈ cellOf γ x, (at_ X (X h)).card ≤ (cellOf γ x).card * s :=
    (sum_le_sum fun h _ => S.deg (X h)).trans (by simp)
  have h3 := h.trans h2
  rw [← card_cellOf]
  exact_mod_cast h3

/-- The configurations of `avoid γ F` which contain the event `B`. -/
def hit (γ : H → Γ) (F : Finset (Finset (Sym2 H))) (B : Finset (Sym2 H)) : Finset (Perm H) :=
  (avoid γ F).filter fun σ => Sat σ B

lemma mem_hit {σ : Perm H} {F : Finset (Finset (Sym2 H))} {B : Finset (Sym2 H)} :
    σ ∈ hit γ F B ↔ σ ∈ avoid γ F ∧ Sat σ B := mem_filter

/-! ## The loop case -/

lemma sat_loop {σ : Perm H} (hσ : σ ∈ conf γ) {x y : H} (hxy : x ≠ y) : Sat σ {s(x, y)} ↔ σ x = y := by
  unfold Sat
  simp only [mem_singleton, forall_eq]
  exact has_iff hσ hxy

lemma reverse_loop (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F)
    (hloops : ∀ B ∈ F, IsLoop X γ B) {x y : H} (hxy : x ≠ y) (hX : X x = X y) (hγ : γ x = γ y)
    (hnew : ({s(x, y)} : Finset (Sym2 H)) ∉ F) :
    (1 - 62 * (s : ℝ) ^ 2 / Ms) * (avoid γ F).card ≤ mc γ x * (hit γ F {s(x, y)}).card := by
  set E := avoid γ F with hE
  set EB := hit γ F {s(x, y)} with hEB
  set m := mc γ x with hm
  have hm0 : 0 < m := S.mc_pos x
  have hmy : mc γ y = m := by rw [hm]; unfold mc; rw [hγ]
  set bad : Finset (Perm H) := (E \ EB).filter fun σ => X (σ x) = X (σ y) with hbad
  set good : Finset (Perm H) := (E \ EB).filter fun σ => ¬ X (σ x) = X (σ y) with hgood
  have hsplit : (E.card : ℝ) ≤ EB.card + bad.card + good.card := by
    have h1 : bad.card + good.card = (E \ EB).card := card_filter_add_card_filter_not _
    have h2 := card_le_card_sdiff_add_card (s := E) (t := EB)
    exact_mod_cast (by omega : E.card ≤ EB.card + bad.card + good.card)
  have hEBle : (EB.card : ℝ) ≤ 2 / m * E.card := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun σ hσ => ?_)) (bound1 S hF hγ)
    obtain ⟨h1, h2⟩ := mem_hit.1 hσ
    refine mem_withPairs.2 ⟨h1, fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact (sat_loop (mem_avoid.1 h1).1 hxy).1 h2
  -- facts on a configuration outside `EB`
  have out : ∀ σ ∈ E \ EB, σ ∈ conf γ ∧ σ x ≠ y ∧ σ y ≠ x ∧ σ x ≠ x ∧ σ y ≠ y ∧ σ x ≠ σ y := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hσ
    have hc := (mem_avoid.1 h1).1
    obtain ⟨i1, i2, -⟩ := mem_conf.1 hc
    have n1 : σ x ≠ y := fun e => h2 (mem_hit.2 ⟨h1, (sat_loop hc hxy).2 e⟩)
    refine ⟨hc, n1, fun e => n1 (by rw [← e, i1]), i2 x, i2 y, fun e => hxy (σ.injective e)⟩
  have hbadle : (bad.card : ℝ) ≤ 4 * s / m * E.card := by
    set I : Finset (H × H) := (((cellOf γ x) ×ˢ univ).filter fun p : H × H => X p.2 = X p.1).filter
      fun p => p.1 ≠ x ∧ p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y ∧ p.1 ≠ p.2 ∧ γ p.2 = γ x with hI
    have h := card_le_union bad I (fun p => withPairs γ F [(x, p.1), (y, p.2)])
      (c := 2 / m * (2 / m * E.card)) ?_ ?_
    · have hIc : (I.card : ℝ) ≤ m * s :=
        le_trans (Nat.cast_le.2 (card_filter_le _ _)) (card_samevertex S x)
      refine h.trans ((mul_le_mul_of_nonneg_right hIc (by positivity)).trans (le_of_eq ?_))
      field_simp
      ring
    · intro p hp
      obtain ⟨hp1, n1, n2, n3, n4, n5, n6⟩ := mem_filter.1 hp
      have hp1' := (mem_product.1 (mem_filter.1 hp1).1).1
      rw [mem_cellOf] at hp1'
      have := bound2 S hF (a := x) (b := p.1) (c := y) (d := p.2) hp1'.symm (by rw [← hγ, n6])
        ⟨hxy.symm, n2.symm, n3, n5.symm⟩
      rwa [hmy] at this
    · intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      obtain ⟨hc, n1, n2, n3, n4, n5⟩ := out σ h1
      obtain ⟨i1, -, i3⟩ := mem_conf.1 hc
      refine ⟨(σ x, σ y), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_cellOf.2 (i3 x), mem_univ _⟩,
        h2.symm⟩, n3, n1, n2, n4, n5, by rw [i3, hγ]⟩, mem_withPairs.2 ⟨(mem_sdiff.1 h1).1, ?_⟩⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  have hgoodle : (good.card : ℝ) ≤ m * EB.card := by
    have h : good.card ≤ (EB ×ˢ cellOf γ x).card := by
      refine card_le_card_of_injOn (fun σ => (conj σ (σ x) y, σ x)) (fun σ hσ => ?_) (fun σ _ τ _ e => ?_)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
        obtain ⟨hc, n1, n2, n3, n4, n5⟩ := out σ h1
        obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
        obtain ⟨s1, s2, s3, s4, s5⟩ := switch_spec hc (x := x) (y := σ x) (u := y) (v := σ y) rfl rfl
          hxy n2.symm n1 n5
        have hc' := conj_mem_conf hc (a := σ x) (b := y) ((i3 x).trans hγ)
        refine mem_product.2 ⟨mem_hit.2 ⟨mem_avoid.2 ⟨hc', fun B hB hsat => ?_⟩,
          (sat_loop hc' hxy).2 s1⟩, mem_cellOf.2 (i3 x)⟩
        obtain ⟨a, b, hab, hXab, -, rfl⟩ := hloops B hB
        have h := (sat_loop hc' hab).1 hsat
        by_cases hax : a = x
        · rw [hax, s1] at h
          exact hnew (by rw [hax, ← h] at hB; exact hB)
        by_cases hay : a = y
        · rw [hay, s2] at h
          exact hnew (by rw [hay, ← h, Sym2.eq_swap] at hB; exact hB)
        by_cases haX : a = σ x
        · rw [haX, s3] at h
          exact h2 (by rw [← haX, h]; exact hXab)
        by_cases haY : a = σ y
        · rw [haY, s4] at h
          exact h2 (by rw [← haY, h]; exact hXab.symm)
        rw [s5 a hax haX hay haY] at h
        exact (mem_avoid.1 (mem_sdiff.1 h1).1).2 _ hB ((sat_loop hc hab).2 h)
      · simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        rw [e2] at e1
        have := congrArg (fun ρ => conj ρ (τ x) y) e1
        simpa only [conj_conj] using this
    rw [card_product] at h
    rw [hm, ← card_cellOf, mul_comm]
    exact_mod_cast h
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast S.one_le
  have hMs := S.Ms_pos
  have hMm : Ms ≤ m := S.cell x
  have hfrac : 2 / m * (E.card : ℝ) + 4 * s / m * E.card ≤ 62 * (s : ℝ) ^ 2 / Ms * E.card := by
    rw [← add_mul, ← add_div]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : 2 + 4 * (s : ℝ) ≤ 62 * (s : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) h1 hMs hMm
  have := sub_mul (1 : ℝ) (62 * (s : ℝ) ^ 2 / Ms) E.card
  linarith

/-! ## The double edge case -/

lemma sat_double {σ : Perm H} (hσ : σ ∈ conf γ) {a b c d : H} (hab : a ≠ b) (hcd : c ≠ d) :
    Sat σ {s(a, b), s(c, d)} ↔ σ a = b ∧ σ c = d := by
  unfold Sat
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rw [has_iff hσ hab, has_iff hσ hcd]

lemma two_new {H V : Type*} (X : H → V) {a b c d w w' z z' : H} (hab : X a ≠ X b) (hcd : X c ≠ X d)
    (ncd : ¬ ((X c = X a ∧ X d = X b) ∨ (X c = X b ∧ X d = X a)))
    (hw : (w = a ∧ w' = b) ∨ (w = b ∧ w' = a) ∨ (w = c ∧ w' = d) ∨ (w = d ∧ w' = c))
    (hz : (z = a ∧ z' = b) ∨ (z = b ∧ z' = a) ∨ (z = c ∧ z' = d) ∨ (z = d ∧ z' = c))
    (hne : w ≠ z) (h1 : X w = X z) (h2 : X w' = X z') : False := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact hne rfl
    | exact hab h1
    | exact hab h1.symm
    | exact hcd h1
    | exact hcd h1.symm
    | exact ncd (Or.inl ⟨h1, h2⟩)
    | exact ncd (Or.inl ⟨h2, h1⟩)
    | exact ncd (Or.inl ⟨h1.symm, h2.symm⟩)
    | exact ncd (Or.inl ⟨h2.symm, h1.symm⟩)
    | exact ncd (Or.inr ⟨h1, h2⟩)
    | exact ncd (Or.inr ⟨h2, h1⟩)
    | exact ncd (Or.inr ⟨h1.symm, h2.symm⟩)
    | exact ncd (Or.inr ⟨h2.symm, h1.symm⟩)

set_option maxHeartbeats 16000000 in
lemma reverse_double (S : Setting X γ s Ms) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F)
    (hall : ∀ B, IsLoop X γ B → B ∈ F) {x1 y1 x2 y2 : H} (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (hPx : X x1 = X x2) (hQy : X y1 = X y2) (hPQ : X x1 ≠ X y1) (hγ1 : γ x1 = γ y1) (hγ2 : γ x2 = γ y2)
    (hnew : ({s(x1, y1), s(x2, y2)} : Finset (Sym2 H)) ∉ F) :
    (1 - 62 * (s : ℝ) ^ 2 / Ms) * (avoid γ F).card
      ≤ mc γ x1 * mc γ x2 * (hit γ F {s(x1, y1), s(x2, y2)}).card := by
  set E := avoid γ F with hE
  set EB := hit γ F {s(x1, y1), s(x2, y2)} with hEB
  set m1 := mc γ x1 with hm1
  set m2 := mc γ x2 with hm2
  have h10 : 0 < m1 := S.mc_pos x1
  have h20 : 0 < m2 := S.mc_pos x2
  have hMs := S.Ms_pos
  have hM1 : Ms ≤ m1 := S.cell x1
  have hM2 : Ms ≤ m2 := S.cell x2
  have hmy1 : mc γ y1 = m1 := by rw [hm1]; unfold mc; rw [hγ1]
  have hmy2 : mc γ y2 = m2 := by rw [hm2]; unfold mc; rw [hγ2]
  have h11 : x1 ≠ y1 := fun e => hPQ (by rw [← e])
  have h22 : x2 ≠ y2 := fun e => hPQ (by rw [hPx, hQy, ← e])
  have h12 : x1 ≠ y2 := fun e => hPQ (by rw [hQy, ← e])
  have h21 : x2 ≠ y1 := fun e => hPQ (by rw [hPx, e])
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast S.one_le
  have hEnn : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have hfr : ∀ {m : ℝ}, Ms ≤ m → 2 / m ≤ 2 / Ms := fun h => div_le_div_of_nonneg_left (by norm_num) hMs h
  have inHit : ∀ σ ∈ E, σ x1 = y1 → σ x2 = y2 → σ ∈ EB := fun σ hσ a b =>
    mem_hit.2 ⟨hσ, (sat_double (mem_avoid.1 hσ).1 h11 h22).2 ⟨a, b⟩⟩
  have hEBle : (EB.card : ℝ) ≤ 4 / Ms * E.card := by
    have h1 : (EB.card : ℝ) ≤ 2 / m1 * (2 / m2 * E.card) := by
      refine le_trans (Nat.cast_le.2 (card_le_card fun σ hσ => ?_))
        (bound2 S hF hγ1 hγ2 ⟨hx.symm, h21, h12.symm, hy.symm⟩)
      obtain ⟨h1, h2⟩ := mem_hit.1 hσ
      have h3 := (sat_double (mem_avoid.1 h1).1 h11 h22).1 h2
      refine mem_withPairs.2 ⟨h1, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [h3.1, h3.2]
    have h2 : (2 : ℝ) / m2 ≤ 1 := by
      rw [div_le_one h20]
      have := S.big
      nlinarith
    have h3 : 2 / m1 * (2 / m2 * (E.card : ℝ)) ≤ 2 / Ms * (1 * E.card) :=
      mul_le_mul (hfr hM1) (mul_le_mul_of_nonneg_right h2 hEnn) (by positivity) (by positivity)
    have h4 : 2 / Ms * (1 * (E.card : ℝ)) ≤ 4 / Ms * E.card := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hMs.le) hEnn
    linarith
  -- the failure classes
  set R := E \ EB with hR
  set Fa := R.filter fun σ => σ x1 = y1 ∨ σ x2 = y2 ∨ σ x1 = y2 ∨ σ x2 = y1 with hFa
  set R' := R.filter fun σ => ¬ (σ x1 = y1 ∨ σ x2 = y2 ∨ σ x1 = y2 ∨ σ x2 = y1) with hR'
  -- the eight half-edges are distinct in `R'`
  have eight : ∀ σ ∈ R', σ ∈ conf γ ∧ σ ∈ E ∧
      (σ x1 ≠ x1 ∧ σ x1 ≠ x2 ∧ σ x1 ≠ y1 ∧ σ x1 ≠ y2) ∧ (σ x2 ≠ x1 ∧ σ x2 ≠ x2 ∧ σ x2 ≠ y1 ∧ σ x2 ≠ y2) ∧
      (σ y1 ≠ x1 ∧ σ y1 ≠ x2 ∧ σ y1 ≠ y1 ∧ σ y1 ≠ y2) ∧ (σ y2 ≠ x1 ∧ σ y2 ≠ x2 ∧ σ y2 ≠ y1 ∧ σ y2 ≠ y2) ∧
      X (σ x1) ≠ X x1 ∧ X (σ x2) ≠ X x1 ∧ X (σ y1) ≠ X y1 ∧ X (σ y2) ≠ X y1 := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    simp only [not_or] at h2
    obtain ⟨a1, a2, a3, a4⟩ := h2
    have hσE := (mem_sdiff.1 h1).1
    obtain ⟨hc, hav⟩ := mem_avoid.1 hσE
    obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
    have noloop : ∀ u, X (σ u) ≠ X u := by
      intro u e
      have hne : u ≠ σ u := (i2 u).symm
      exact hav _ (hall _ ⟨u, σ u, hne, e.symm, (i3 u).symm, rfl⟩) ((sat_loop hc hne).2 rfl)
    have inv : ∀ u w, σ u ≠ w → σ w ≠ u := fun u w h e => h (by rw [← e, i1])
    refine ⟨hc, hσE, ⟨i2 x1, fun e => noloop x1 (by rw [e, hPx]), a1, a3⟩,
      ⟨fun e => noloop x2 (by rw [e, hPx]), i2 x2, a4, a2⟩,
      ⟨inv x1 y1 a1, inv x2 y1 a4, i2 y1, fun e => noloop y1 (by rw [e, hQy])⟩,
      ⟨inv x1 y2 a3, inv x2 y2 a2, fun e => noloop y2 (by rw [e, hQy]), i2 y2⟩,
      noloop x1, fun e => noloop x2 (by rw [e, hPx]), noloop y1, fun e => noloop y2 (by rw [e, hQy])⟩
  set xy : Finset H := {x1, x2, y1, y2} with hxydef
  set Cb := R'.filter fun σ => X (σ x1) = X (σ y1) ∨ X (σ x2) = X (σ y2) with hCb
  set Cc := R'.filter fun σ => ∃ h, h ∉ xy ∧ σ h ∉ xy ∧
      ((h ≠ σ x1 ∧ h ≠ σ y1 ∧ h ≠ σ x2 ∧ h ≠ σ y2 ∧ X h = X (σ x1) ∧ X (σ h) = X (σ y1)) ∨
        (h ≠ σ x1 ∧ h ≠ σ y1 ∧ h ≠ σ x2 ∧ h ≠ σ y2 ∧ X h = X (σ x2) ∧ X (σ h) = X (σ y2))) with hCc
  set Cd := R'.filter fun σ => (X (σ x2) = X (σ x1) ∧ X (σ y2) = X (σ y1)) ∨
      (X (σ x2) = X (σ y1) ∧ X (σ y2) = X (σ x1)) with hCd
  set Ce := R'.filter fun σ => X (σ x1) = X y1 ∨ X (σ x2) = X y1 ∨ X (σ y1) = X x1 ∨ X (σ y2) = X x1 with hCe
  set Cf := R'.filter fun σ => ∃ h, h ∉ xy ∧ σ h ∉ xy ∧ X h = X x1 ∧ X (σ h) = X y1 with hCf
  set G := R'.filter fun σ => σ ∉ Cb ∧ σ ∉ Cc ∧ σ ∉ Cd ∧ σ ∉ Ce ∧ σ ∉ Cf with hG
  have hsplit : (E.card : ℝ) ≤ EB.card + Fa.card + Cb.card + Cc.card + Cd.card + Ce.card + Cf.card + G.card := by
    have h : E ⊆ EB ∪ Fa ∪ Cb ∪ Cc ∪ Cd ∪ Ce ∪ Cf ∪ G := by
      intro σ hσ
      simp only [mem_union]
      by_cases h0 : σ ∈ EB
      · tauto
      have hR1 : σ ∈ R := mem_sdiff.2 ⟨hσ, h0⟩
      by_cases ha : σ x1 = y1 ∨ σ x2 = y2 ∨ σ x1 = y2 ∨ σ x2 = y1
      · have : σ ∈ Fa := mem_filter.2 ⟨hR1, ha⟩
        tauto
      have hR2 : σ ∈ R' := mem_filter.2 ⟨hR1, ha⟩
      by_cases hg : σ ∈ G
      · tauto
      have : ¬ (σ ∉ Cb ∧ σ ∉ Cc ∧ σ ∉ Cd ∧ σ ∉ Ce ∧ σ ∉ Cf) := fun h => hg (mem_filter.2 ⟨hR2, h⟩)
      tauto
    have h' := card_le_card h
    have u1 := card_union_le (EB ∪ Fa ∪ Cb ∪ Cc ∪ Cd ∪ Ce ∪ Cf) G
    have u2 := card_union_le (EB ∪ Fa ∪ Cb ∪ Cc ∪ Cd ∪ Ce) Cf
    have u3 := card_union_le (EB ∪ Fa ∪ Cb ∪ Cc ∪ Cd) Ce
    have u4 := card_union_le (EB ∪ Fa ∪ Cb ∪ Cc) Cd
    have u5 := card_union_le (EB ∪ Fa ∪ Cb) Cc
    have u6 := card_union_le (EB ∪ Fa) Cb
    have u7 := card_union_le EB Fa
    exact_mod_cast (by omega :
      E.card ≤ EB.card + Fa.card + Cb.card + Cc.card + Cd.card + Ce.card + Cf.card + G.card)
  -- one prescribed pair
  have one : ∀ a b : H, γ a = γ b → ((withPairs γ F [(a, b)]).card : ℝ) ≤ 2 / Ms * E.card := fun a b h =>
    (bound1 S hF h).trans (mul_le_mul_of_nonneg_right (hfr (S.cell a)) hEnn)
  have wp1 : ∀ σ ∈ E, ∀ a b : H, σ a = b → σ ∈ withPairs γ F [(a, b)] := fun σ hσ a b h =>
    mem_withPairs.2 ⟨hσ, fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact h⟩
  have hFale : (Fa.card : ℝ) ≤ 8 / Ms * E.card := by
    have h : Fa ⊆ (withPairs γ F [(x1, y1)] ∪ withPairs γ F [(x2, y2)]) ∪
        ((withPairs γ F [(x1, y2)]).filter (fun σ => σ x1 = y2) ∪
          (withPairs γ F [(x2, y1)]).filter (fun σ => σ x2 = y1)) := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      have hσE := (mem_sdiff.1 h1).1
      simp only [mem_union, mem_filter]
      rcases h2 with h | h | h | h
      · exact Or.inl (Or.inl (wp1 σ hσE _ _ h))
      · exact Or.inl (Or.inr (wp1 σ hσE _ _ h))
      · exact Or.inr (Or.inl ⟨wp1 σ hσE _ _ h, h⟩)
      · exact Or.inr (Or.inr ⟨wp1 σ hσE _ _ h, h⟩)
    have cross : ∀ a b : H, γ a ≠ γ b → (withPairs γ F [(a, b)]).card = 0 := by
      intro a b hne
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_withPairs.1 hσ
      have h3 : σ a = b := h2 (a, b) List.mem_cons_self
      exact hne (by rw [← h3]; exact ((mem_conf.1 (mem_avoid.1 h1).1).2.2 a).symm)
    have any : ∀ a b : H, ((withPairs γ F [(a, b)]).card : ℝ) ≤ 2 / Ms * E.card := by
      intro a b
      by_cases h : γ a = γ b
      · exact one a b h
      · rw [cross a b h, Nat.cast_zero]; positivity
    have h' := card_le_card h
    have u1 := card_union_le (withPairs γ F [(x1, y1)] ∪ withPairs γ F [(x2, y2)])
      ((withPairs γ F [(x1, y2)]).filter (fun σ => σ x1 = y2) ∪
          (withPairs γ F [(x2, y1)]).filter (fun σ => σ x2 = y1))
    have u2 := card_union_le (withPairs γ F [(x1, y1)]) (withPairs γ F [(x2, y2)])
    have u3 := card_union_le ((withPairs γ F [(x1, y2)]).filter (fun σ => σ x1 = y2))
      ((withPairs γ F [(x2, y1)]).filter (fun σ => σ x2 = y1))
    have f1 := card_filter_le (withPairs γ F [(x1, y2)]) (fun σ => σ x1 = y2)
    have f2 := card_filter_le (withPairs γ F [(x2, y1)]) (fun σ => σ x2 = y1)
    have h'' : (Fa.card : ℝ) ≤ (withPairs γ F [(x1, y1)]).card + (withPairs γ F [(x2, y2)]).card
        + (withPairs γ F [(x1, y2)]).card + (withPairs γ F [(x2, y1)]).card := by
      exact_mod_cast (by omega : Fa.card ≤ (withPairs γ F [(x1, y1)]).card + (withPairs γ F [(x2, y2)]).card
        + (withPairs γ F [(x1, y2)]).card + (withPairs γ F [(x2, y1)]).card)
    have e : (8 : ℝ) / Ms * E.card = 2 / Ms * E.card + 2 / Ms * E.card + 2 / Ms * E.card
        + 2 / Ms * E.card := by ring
    linarith [any x1 y1, any x2 y2, any x1 y2, any x2 y1]
  -- the loop among the new pairs, for one index
  have loopb : ∀ x y : H, γ x = γ y → x ≠ y →
      ((R'.filter fun σ => X (σ x) = X (σ y) ∧ (σ x ≠ x ∧ σ x ≠ y) ∧ (σ y ≠ x ∧ σ y ≠ y)).card : ℝ)
        ≤ 4 * s / Ms * E.card := by
    intro x y hγ hxy
    set m := mc γ x with hm
    have hm0 : 0 < m := S.mc_pos x
    have hmy : mc γ y = m := by rw [hm]; unfold mc; rw [hγ]
    set I : Finset (H × H) := (((cellOf γ x) ×ˢ univ).filter fun p : H × H => X p.2 = X p.1).filter
      fun p => p.1 ≠ x ∧ p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y ∧ p.1 ≠ p.2 ∧ γ p.2 = γ x with hI
    have h := card_le_union (R'.filter fun σ => X (σ x) = X (σ y) ∧ (σ x ≠ x ∧ σ x ≠ y) ∧ (σ y ≠ x ∧ σ y ≠ y))
      I (fun p => withPairs γ F [(x, p.1), (y, p.2)]) (c := 2 / m * (2 / m * E.card)) ?_ ?_
    · have hIc : (I.card : ℝ) ≤ m * s :=
        le_trans (Nat.cast_le.2 (card_filter_le _ _)) (card_samevertex S x)
      refine h.trans ((mul_le_mul_of_nonneg_right hIc (by positivity)).trans ?_)
      have e : m * s * (2 / m * (2 / m * (E.card : ℝ))) = 4 * s / m * E.card := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hMs (S.cell x)) hEnn
    · intro p hp
      obtain ⟨hp1, n1, n2, n3, n4, n5, n6⟩ := mem_filter.1 hp
      have hp1' := (mem_product.1 (mem_filter.1 hp1).1).1
      rw [mem_cellOf] at hp1'
      have := bound2 S hF (a := x) (b := p.1) (c := y) (d := p.2) hp1'.symm (by rw [← hγ, n6])
        ⟨hxy.symm, n2.symm, n3, n5.symm⟩
      rwa [hmy] at this
    · intro σ hσ
      obtain ⟨h1, h2, ⟨n1, n2⟩, n3, n4⟩ := mem_filter.1 hσ
      obtain ⟨hc, hσE, -⟩ := eight σ h1
      obtain ⟨i1, -, i3⟩ := mem_conf.1 hc
      refine ⟨(σ x, σ y), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_cellOf.2 (i3 x), mem_univ _⟩,
        h2.symm⟩, n1, n2, n3, n4, fun e => hxy (σ.injective e), by rw [i3, hγ]⟩,
        mem_withPairs.2 ⟨hσE, ?_⟩⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  have hCble : (Cb.card : ℝ) ≤ 8 * s / Ms * E.card := by
    have h : Cb ⊆ (R'.filter fun σ => X (σ x1) = X (σ y1) ∧ (σ x1 ≠ x1 ∧ σ x1 ≠ y1) ∧ (σ y1 ≠ x1 ∧ σ y1 ≠ y1))
        ∪ (R'.filter fun σ => X (σ x2) = X (σ y2) ∧ (σ x2 ≠ x2 ∧ σ x2 ≠ y2) ∧ (σ y2 ≠ x2 ∧ σ y2 ≠ y2)) := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      obtain ⟨-, -, a, b, c, d, -⟩ := eight σ h1
      refine mem_union.2 ?_
      rcases h2 with h2 | h2
      · exact Or.inl (mem_filter.2 ⟨h1, h2, ⟨a.1, a.2.2.1⟩, c.1, c.2.2.1⟩)
      · exact Or.inr (mem_filter.2 ⟨h1, h2, ⟨b.2.1, b.2.2.2⟩, d.2.1, d.2.2.2⟩)
    have h' := (card_le_card h).trans (card_union_le _ _)
    have h'' := (Nat.cast_le (α := ℝ)).2 h'
    rw [Nat.cast_add] at h''
    have e : 8 * (s : ℝ) / Ms * E.card = 4 * s / Ms * E.card + 4 * s / Ms * E.card := by ring
    linarith [loopb x1 y1 hγ1 h11, loopb x2 y2 hγ2 h22]
  -- an old pair parallel to a new one, for one index
  have para : ∀ x y : H, γ x = γ y → x ≠ y →
      ((R'.filter fun σ => ∃ h, (σ x ≠ x ∧ σ x ≠ y) ∧ (σ y ≠ x ∧ σ y ≠ y) ∧ h ≠ x ∧ h ≠ y ∧ σ h ≠ x ∧
          σ h ≠ y ∧ h ≠ σ x ∧ h ≠ σ y ∧ X h = X (σ x) ∧ X (σ h) = X (σ y)).card : ℝ)
        ≤ 8 * (s : ℝ) ^ 2 / Ms * E.card := by
    intro x y hγ hxy
    set m := mc γ x with hm
    have hm0 : 0 < m := S.mc_pos x
    have hmy : mc γ y = m := by rw [hm]; unfold mc; rw [hγ]
    set I : Finset ((H × H) × (H × H)) := (((cellOf γ x) ×ˢ (cellOf γ x)).sigma
        fun p => (at_ X (X p.1)) ×ˢ (at_ X (X p.2))).image (fun q => (q.1, q.2)) with hI
    set I' := I.filter fun q => (q.1.1 ≠ x ∧ q.1.1 ≠ y) ∧ (q.1.2 ≠ x ∧ q.1.2 ≠ y) ∧ q.1.1 ≠ q.1.2 ∧
      q.2.1 ≠ x ∧ q.2.1 ≠ y ∧ q.2.2 ≠ x ∧ q.2.2 ≠ y ∧ q.2.1 ≠ q.1.1 ∧ q.2.1 ≠ q.1.2 ∧ q.2.2 ≠ q.1.1 ∧
      q.2.2 ≠ q.1.2 ∧ γ q.2.1 = γ q.2.2 with hI'
    have hIc : (I'.card : ℝ) ≤ m * m * (s * s) := by
      have h1 : I'.card ≤ (((cellOf γ x) ×ˢ (cellOf γ x)).sigma
          fun p => (at_ X (X p.1)) ×ˢ (at_ X (X p.2))).card :=
        (card_filter_le _ _).trans card_image_le
      rw [card_sigma] at h1
      have h2 : ∑ p ∈ (cellOf γ x) ×ˢ (cellOf γ x), ((at_ X (X p.1)) ×ˢ (at_ X (X p.2))).card
          ≤ ((cellOf γ x) ×ˢ (cellOf γ x)).card * (s * s) := by
        refine (sum_le_sum fun p _ => ?_).trans (by rw [sum_const, smul_eq_mul])
        rw [card_product]
        exact Nat.mul_le_mul (S.deg _) (S.deg _)
      have h3 := h1.trans h2
      rw [card_product] at h3
      rw [hm, ← card_cellOf]
      exact_mod_cast h3
    have h := card_le_union (R'.filter fun σ => ∃ h, (σ x ≠ x ∧ σ x ≠ y) ∧ (σ y ≠ x ∧ σ y ≠ y) ∧ h ≠ x ∧
        h ≠ y ∧ σ h ≠ x ∧ σ h ≠ y ∧ h ≠ σ x ∧ h ≠ σ y ∧ X h = X (σ x) ∧ X (σ h) = X (σ y))
      I' (fun q => withPairs γ F [(x, q.1.1), (y, q.1.2), (q.2.1, q.2.2)])
      (c := 2 / m * (2 / m * (2 / Ms * E.card))) ?_ ?_
    · refine h.trans ((mul_le_mul_of_nonneg_right hIc (by positivity)).trans (le_of_eq ?_))
      generalize (E.card : ℝ) = e0
      field_simp
      ring
    · intro q hq
      obtain ⟨hq1, ⟨n1, n2⟩, ⟨n3, n4⟩, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := mem_filter.1 hq
      obtain ⟨q', hq', e⟩ := mem_image.1 hq1
      obtain ⟨hq2, -⟩ := mem_sigma.1 hq'
      obtain ⟨hu, hw⟩ := mem_product.1 hq2
      rw [mem_cellOf] at hu hw
      have hu' : γ q.1.1 = γ x := by rw [← e]; exact hu
      have hw' : γ q.1.2 = γ x := by rw [← e]; exact hw
      have b := bound3 S hF (a := x) (b := q.1.1) (c := y) (d := q.1.2) (e := q.2.1) (f := q.2.2) hu'.symm
        (by rw [← hγ, hw']) n14 ⟨hxy.symm, n2.symm, n3, n5.symm⟩ ⟨n6, n10, n8, n12⟩ ⟨n7, n11, n9, n13⟩
      rw [hmy] at b
      refine b.trans ?_
      have h' : 2 / mc γ q.2.1 * (E.card : ℝ) ≤ 2 / Ms * E.card :=
        mul_le_mul_of_nonneg_right (hfr (S.cell _)) hEnn
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (by positivity)) (by positivity)
    · intro σ hσ
      obtain ⟨h1, h, ⟨n1, n2⟩, ⟨n3, n4⟩, n5, n6, n7, n8, n9, n10, n11, n12⟩ := mem_filter.1 hσ
      obtain ⟨hc, hσE, -⟩ := eight σ h1
      obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
      refine ⟨((σ x, σ y), (h, σ h)), mem_filter.2 ⟨mem_image.2 ⟨⟨(σ x, σ y), (h, σ h)⟩,
        mem_sigma.2 ⟨mem_product.2 ⟨mem_cellOf.2 (i3 x), mem_cellOf.2 ((i3 y).trans hγ.symm)⟩,
          mem_product.2 ⟨mem_at.2 n11, mem_at.2 n12⟩⟩, rfl⟩,
        ⟨n1, n2⟩, ⟨n3, n4⟩, fun e => hxy (σ.injective e), n5, n6, n7, n8, n9, n10,
        fun e => n5 (σ.injective e), fun e => n6 (σ.injective e), (i3 h).symm⟩,
        mem_withPairs.2 ⟨hσE, ?_⟩⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
  have hCcle : (Cc.card : ℝ) ≤ 16 * (s : ℝ) ^ 2 / Ms * E.card := by
    have h : Cc ⊆ (R'.filter fun σ => ∃ h, (σ x1 ≠ x1 ∧ σ x1 ≠ y1) ∧ (σ y1 ≠ x1 ∧ σ y1 ≠ y1) ∧ h ≠ x1 ∧
          h ≠ y1 ∧ σ h ≠ x1 ∧ σ h ≠ y1 ∧ h ≠ σ x1 ∧ h ≠ σ y1 ∧ X h = X (σ x1) ∧ X (σ h) = X (σ y1))
        ∪ (R'.filter fun σ => ∃ h, (σ x2 ≠ x2 ∧ σ x2 ≠ y2) ∧ (σ y2 ≠ x2 ∧ σ y2 ≠ y2) ∧ h ≠ x2 ∧
          h ≠ y2 ∧ σ h ≠ x2 ∧ σ h ≠ y2 ∧ h ≠ σ x2 ∧ h ≠ σ y2 ∧ X h = X (σ x2) ∧ X (σ h) = X (σ y2)) := by
      intro σ hσ
      obtain ⟨h1, h, hh, hsh, h2⟩ := mem_filter.1 hσ
      obtain ⟨-, -, a, b, c, d, -⟩ := eight σ h1
      simp only [hxydef, mem_insert, mem_singleton, not_or] at hh hsh
      refine mem_union.2 ?_
      rcases h2 with ⟨m1', m2', m3', m4', m5, m6⟩ | ⟨m1', m2', m3', m4', m5, m6⟩
      · exact Or.inl (mem_filter.2 ⟨h1, h, ⟨a.1, a.2.2.1⟩, ⟨c.1, c.2.2.1⟩, hh.1, hh.2.2.1, hsh.1, hsh.2.2.1,
          m1', m2', m5, m6⟩)
      · exact Or.inr (mem_filter.2 ⟨h1, h, ⟨b.2.1, b.2.2.2⟩, ⟨d.2.1, d.2.2.2⟩, hh.2.1, hh.2.2.2, hsh.2.1,
          hsh.2.2.2, m3', m4', m5, m6⟩)
    have h' := (card_le_card h).trans (card_union_le _ _)
    have h'' := (Nat.cast_le (α := ℝ)).2 h'
    rw [Nat.cast_add] at h''
    have e : 16 * (s : ℝ) ^ 2 / Ms * E.card = 8 * (s : ℝ) ^ 2 / Ms * E.card + 8 * (s : ℝ) ^ 2 / Ms * E.card := by
      ring
    linarith [para x1 y1 hγ1 h11, para x2 y2 hγ2 h22]
  have hCdle : (Cd.card : ℝ) ≤ 16 * s / Ms * E.card := by
    set I : Finset ((H × H) × H) := (((cellOf γ x1) ×ˢ (cellOf γ x1)).sigma
        fun p => at_ X (X p.1) ∪ at_ X (X p.2)).image (fun q => (q.1, q.2)) with hI
    set I' := I.filter fun q => (q.1.1 ≠ x1 ∧ q.1.1 ≠ y1 ∧ q.1.1 ≠ x2) ∧ (q.1.2 ≠ x1 ∧ q.1.2 ≠ y1 ∧ q.1.2 ≠ x2) ∧
      q.1.1 ≠ q.1.2 ∧ (q.2 ≠ x1 ∧ q.2 ≠ y1 ∧ q.2 ≠ x2) ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2 ∧ γ q.2 = γ x2 with hI'
    have hIc : (I'.card : ℝ) ≤ m1 * m1 * (2 * s) := by
      have h1 : I'.card ≤ (((cellOf γ x1) ×ˢ (cellOf γ x1)).sigma
          fun p => at_ X (X p.1) ∪ at_ X (X p.2)).card := (card_filter_le _ _).trans card_image_le
      rw [card_sigma] at h1
      have h2 : ∑ p ∈ (cellOf γ x1) ×ˢ (cellOf γ x1), (at_ X (X p.1) ∪ at_ X (X p.2)).card
          ≤ ((cellOf γ x1) ×ˢ (cellOf γ x1)).card * (2 * s) := by
        refine (sum_le_sum fun p _ => ?_).trans (by rw [sum_const, smul_eq_mul])
        have a : (at_ X (X p.1)).card ≤ s := S.deg _
        have b : (at_ X (X p.2)).card ≤ s := S.deg _
        have c := card_union_le (at_ X (X p.1)) (at_ X (X p.2))
        omega
      have h3 := h1.trans h2
      rw [card_product] at h3
      rw [hm1, ← card_cellOf]
      exact_mod_cast h3
    have h := card_le_union Cd I' (fun q => withPairs γ F [(x1, q.1.1), (y1, q.1.2), (x2, q.2)])
      (c := 2 / m1 * (2 / m1 * (2 / m2 * E.card))) ?_ ?_
    · have d1 : (0 : ℝ) ≤ 2 / m1 := div_nonneg zero_le_two h10.le
      have d2 : (0 : ℝ) ≤ 2 / m2 := div_nonneg zero_le_two h20.le
      refine h.trans ?_
      clear h
      generalize (E.card : ℝ) = e0 at hEnn ⊢
      refine (mul_le_mul_of_nonneg_right hIc (mul_nonneg d1 (mul_nonneg d1 (mul_nonneg d2 hEnn)))).trans ?_
      have e : m1 * m1 * (2 * s) * (2 / m1 * (2 / m1 * (2 / m2 * e0))) = 16 * s / m2 * e0 := by
        have a : m1 ≠ 0 := h10.ne'
        have b : m2 ≠ 0 := h20.ne'
        clear_value m1 m2
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg s)) hMs hM2) hEnn
    · intro q hq
      obtain ⟨hq1, ⟨n1, n2, n3⟩, ⟨n4, n5, n6⟩, n7, ⟨n8, n9, n10⟩, n11, n12, n13⟩ := mem_filter.1 hq
      obtain ⟨q', hq', e⟩ := mem_image.1 hq1
      obtain ⟨hq2, -⟩ := mem_sigma.1 hq'
      obtain ⟨hu, hw⟩ := mem_product.1 hq2
      rw [mem_cellOf] at hu hw
      have hu' : γ q.1.1 = γ x1 := by rw [← e]; exact hu
      have hw' : γ q.1.2 = γ x1 := by rw [← e]; exact hw
      have b := bound3 S hF (a := x1) (b := q.1.1) (c := y1) (d := q.1.2) (e := x2) (f := q.2) hu'.symm
        (by rw [← hγ1, hw']) n13.symm ⟨h11.symm, n2.symm, n4, n7.symm⟩ ⟨hx.symm, n3.symm, n8, n11⟩
        ⟨h21, n6.symm, n9, n12⟩
      rwa [hmy1] at b
    · intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      obtain ⟨hc, hσE, a, b, c, d, -⟩ := eight σ h1
      obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
      have inj : ∀ u w : H, u ≠ w → σ u ≠ σ w := fun u w h e => h (σ.injective e)
      refine ⟨((σ x1, σ y1), σ x2), mem_filter.2 ⟨mem_image.2 ⟨⟨(σ x1, σ y1), σ x2⟩,
        mem_sigma.2 ⟨mem_product.2 ⟨mem_cellOf.2 (i3 x1), mem_cellOf.2 ((i3 y1).trans hγ1.symm)⟩, ?_⟩, rfl⟩,
        ⟨a.1, a.2.2.1, a.2.1⟩, ⟨c.1, c.2.2.1, c.2.1⟩, inj _ _ h11, ⟨b.1, b.2.2.1, b.2.1⟩,
        inj _ _ hx.symm, inj _ _ h21, i3 x2⟩, mem_withPairs.2 ⟨hσE, ?_⟩⟩
      · rw [mem_union, mem_at, mem_at]
        rcases h2 with h2 | h2
        exacts [Or.inl h2.1, Or.inr h2.1]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> rfl
  have hCele : (Ce.card : ℝ) ≤ 8 * s / Ms * E.card := by
    have toV : ∀ (x : H) (v : V), ((E.filter fun σ => X (σ x) = v).card : ℝ) ≤ 2 * s / Ms * E.card := by
      intro x v
      have h := card_le_union (E.filter fun σ => X (σ x) = v) ((at_ X v).filter fun h => γ x = γ h)
        (fun h => withPairs γ F [(x, h)]) (c := 2 / Ms * E.card)
        (fun h hh => one x h (mem_filter.1 hh).2) (fun σ hσ => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hσ
          have i3 := (mem_conf.1 (mem_avoid.1 h1).1).2.2
          exact ⟨σ x, mem_filter.2 ⟨mem_at.2 h2, (i3 x).symm⟩, wp1 σ h1 _ _ rfl⟩)
      have hc : (((at_ X v).filter fun h => γ x = γ h).card : ℝ) ≤ s := by
        exact_mod_cast (card_filter_le _ _).trans (S.deg v)
      refine h.trans ((mul_le_mul_of_nonneg_right hc (mul_nonneg (div_nonneg zero_le_two hMs.le) hEnn)).trans (le_of_eq ?_))
      ring
    have h : Ce ⊆ (E.filter fun σ => X (σ x1) = X y1) ∪ (E.filter fun σ => X (σ x2) = X y1) ∪
        (E.filter fun σ => X (σ y1) = X x1) ∪ (E.filter fun σ => X (σ y2) = X x1) := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      have hσE := (eight σ h1).2.1
      simp only [mem_union, mem_filter]
      tauto
    have h' := card_le_card h
    have u1 := card_union_le ((E.filter fun σ => X (σ x1) = X y1) ∪ (E.filter fun σ => X (σ x2) = X y1) ∪
        (E.filter fun σ => X (σ y1) = X x1)) (E.filter fun σ => X (σ y2) = X x1)
    have u2 := card_union_le ((E.filter fun σ => X (σ x1) = X y1) ∪ (E.filter fun σ => X (σ x2) = X y1))
      (E.filter fun σ => X (σ y1) = X x1)
    have u3 := card_union_le (E.filter fun σ => X (σ x1) = X y1) (E.filter fun σ => X (σ x2) = X y1)
    have h'' : (Ce.card : ℝ) ≤ (E.filter fun σ => X (σ x1) = X y1).card + (E.filter fun σ => X (σ x2) = X y1).card
        + (E.filter fun σ => X (σ y1) = X x1).card + (E.filter fun σ => X (σ y2) = X x1).card := by
      exact_mod_cast (by omega : Ce.card ≤ (E.filter fun σ => X (σ x1) = X y1).card
        + (E.filter fun σ => X (σ x2) = X y1).card + (E.filter fun σ => X (σ y1) = X x1).card
        + (E.filter fun σ => X (σ y2) = X x1).card)
    have e : 8 * (s : ℝ) / Ms * E.card = 2 * s / Ms * E.card + 2 * s / Ms * E.card + 2 * s / Ms * E.card
        + 2 * s / Ms * E.card := by ring
    linarith [toV x1 (X y1), toV x2 (X y1), toV y1 (X x1), toV y2 (X x1)]
  have hCfle : (Cf.card : ℝ) ≤ 2 * (s : ℝ) ^ 2 / Ms * E.card := by
    set I := ((at_ X (X x1)) ×ˢ (at_ X (X y1))).filter fun p : H × H => γ p.1 = γ p.2 with hI
    have h := card_le_union Cf I (fun p => withPairs γ F [(p.1, p.2)]) (c := 2 / Ms * E.card)
      (fun p hp => one _ _ (mem_filter.1 hp).2) (fun σ hσ => by
        obtain ⟨h1, h, -, -, h2, h3⟩ := mem_filter.1 hσ
        obtain ⟨hc, hσE, -⟩ := eight σ h1
        exact ⟨(h, σ h), mem_filter.2 ⟨mem_product.2 ⟨mem_at.2 h2, mem_at.2 h3⟩,
          ((mem_conf.1 hc).2.2 h).symm⟩, wp1 σ hσE _ _ rfl⟩)
    have hc : (I.card : ℝ) ≤ s * s := by
      have h1 : I.card ≤ s * s := by
        refine (card_filter_le _ _).trans ?_
        rw [card_product]
        exact Nat.mul_le_mul (S.deg _) (S.deg _)
      exact_mod_cast h1
    refine h.trans ((mul_le_mul_of_nonneg_right hc (mul_nonneg (div_nonneg zero_le_two hMs.le) hEnn)).trans (le_of_eq ?_))
    ring
  have hGle : (G.card : ℝ) ≤ m1 * m2 * EB.card := by
    have h : G.card ≤ (EB ×ˢ (cellOf γ x1 ×ˢ cellOf γ x2)).card := by
      refine card_le_card_of_injOn (fun σ => (conj (conj σ (σ x1) y1) (σ x2) y2, (σ x1, σ x2)))
        (fun σ hσ => ?_) (fun σ hσ τ hτ e => ?_)
      · obtain ⟨h1, hb, hcc, hd, he, hf⟩ := mem_filter.1 hσ
        obtain ⟨hc, hσE, a, b, c, d, X1, X2, Y1, Y2⟩ := eight σ h1
        obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
        have inj : ∀ u w : H, u ≠ w → σ u ≠ σ w := fun u w h e => h (σ.injective e)
        obtain ⟨s1, s2, s3, s4, s5⟩ := switch_spec hc (x := x1) (y := σ x1) (u := y1) (v := σ y1) rfl rfl
          h11 c.1.symm a.2.2.1 (inj _ _ h11)
        set ρ := conj σ (σ x1) y1 with hρ
        have hcρ : ρ ∈ conf γ := conj_mem_conf hc ((i3 x1).trans hγ1)
        have r2 : ρ x2 = σ x2 := s5 x2 hx.symm a.2.1.symm h21 c.2.1.symm
        have r3 : ρ y2 = σ y2 := s5 y2 h12.symm a.2.2.2.symm hy.symm c.2.2.2.symm
        have hρx : ρ (σ x2) = x2 := by rw [← r2]; exact (mem_conf.1 hcρ).1 x2
        obtain ⟨t1, t2, t3, t4, t5⟩ := switch_spec hcρ (x := x2) (y := σ x2) (u := y2) (v := σ y2) r2 r3
          h22 d.2.1.symm b.2.2.2 (inj _ _ h22)
        set σ' := conj ρ (σ x2) y2 with hσ'
        have hc' : σ' ∈ conf γ := conj_mem_conf hcρ ((i3 x2).trans hγ2)
        -- the values of the switched configuration
        have v1 : σ' x1 = y1 := by
          rw [t5 x1 hx b.1.symm h12 d.1.symm, s1]
        have v2 : σ' y1 = x1 := by
          rw [t5 y1 h21.symm b.2.2.1.symm hy d.2.2.1.symm |>.trans rfl, s2]
        have v3 : σ' (σ x1) = σ y1 := by
          rw [t5 (σ x1) a.2.1 (inj _ _ hx) a.2.2.2 (inj _ _ h12), s3]
        have v4 : σ' (σ y1) = σ x1 := by
          rw [t5 (σ y1) c.2.1 (inj _ _ h21.symm) c.2.2.2 (inj _ _ hy), s4]
        have keep : ∀ w, w ≠ x1 → w ≠ x2 → w ≠ y1 → w ≠ y2 → w ≠ σ x1 → w ≠ σ x2 → w ≠ σ y1 →
            w ≠ σ y2 → σ' w = σ w := fun w n1 n2 n3 n4 n5 n6 n7 n8 => by
          rw [t5 w n2 n6 n4 n8, s5 w n1 n5 n3 n7]
        have hgoal : conj (conj σ (σ x1) y1) (σ x2) y2 = σ' := by rw [hσ', hρ]
        clear_value σ' ρ
        have hEB' : σ' ∈ EB := by
          refine mem_hit.2 ⟨mem_avoid.2 ⟨hc', fun B hB hsat => ?_⟩, (sat_double hc' h11 h22).2 ⟨v1, t1⟩⟩
          have nold : ∀ a b : H, σ' a = b → a ≠ b → a ≠ x1 → a ≠ x2 → a ≠ y1 → a ≠ y2 → a ≠ σ x1 →
              a ≠ σ x2 → a ≠ σ y1 → a ≠ σ y2 → σ a = b := fun w w' h _ n1 n2 n3 n4 n5 n6 n7 n8 => by
            rw [← keep w n1 n2 n3 n4 n5 n6 n7 n8]; exact h
          -- which pair of `σ'` starts at `w`
          have cls : ∀ w w' : H, σ' w = w' →
              (w = x1 ∧ w' = y1) ∨ (w = y1 ∧ w' = x1) ∨ (w = x2 ∧ w' = y2) ∨ (w = y2 ∧ w' = x2) ∨
              (w = σ x1 ∧ w' = σ y1) ∨ (w = σ y1 ∧ w' = σ x1) ∨ (w = σ x2 ∧ w' = σ y2) ∨
              (w = σ y2 ∧ w' = σ x2) ∨
              (σ w = w' ∧ w ∉ xy ∧ w' ∉ xy ∧ w ≠ σ x1 ∧ w ≠ σ y1 ∧ w ≠ σ x2 ∧ w ≠ σ y2) := by
            intro w w' h
            by_cases n1 : w = x1
            · exact Or.inl ⟨n1, by rw [← h, n1, v1]⟩
            by_cases n3 : w = y1
            · exact Or.inr (Or.inl ⟨n3, by rw [← h, n3, v2]⟩)
            by_cases n2 : w = x2
            · exact Or.inr (Or.inr (Or.inl ⟨n2, by rw [← h, n2, t1]⟩))
            by_cases n4 : w = y2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n4, by rw [← h, n4, t2]⟩)))
            by_cases n5 : w = σ x1
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5, by rw [← h, n5, v3]⟩))))
            by_cases n7 : w = σ y1
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n7, by rw [← h, n7, v4]⟩)))))
            by_cases n6 : w = σ x2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n6, by rw [← h, n6, t3]⟩))))))
            by_cases n8 : w = σ y2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨n8, by rw [← h, n8, t4]⟩)))))))
            have hw : σ w = w' := by rw [← keep w n1 n2 n3 n4 n5 n6 n7 n8]; exact h
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hw, ?_, ?_, n5, n7, n6, n8⟩)))))))
            · simp only [hxydef, mem_insert, mem_singleton, not_or]; exact ⟨n1, n2, n3, n4⟩
            · simp only [hxydef, mem_insert, mem_singleton, not_or]
              have back : σ w' = w := by rw [← hw, i1]
              exact ⟨fun e => n5 (by rw [← back, e]), fun e => n6 (by rw [← back, e]),
                fun e => n7 (by rw [← back, e]), fun e => n8 (by rw [← back, e])⟩
          rcases hF.1 B hB with ⟨p, q, hpq, hXpq, -, rfl⟩ | ⟨p, q, p', q', hpp, hqq, hXp, hXq, hXne, -, -, rfl⟩
          · have h := (sat_loop hc' hpq).1 hsat
            have hb' : X (σ x1) ≠ X (σ y1) ∧ X (σ x2) ≠ X (σ y2) := by
              have : ¬ (X (σ x1) = X (σ y1) ∨ X (σ x2) = X (σ y2)) := fun k => hb (mem_filter.2 ⟨h1, k⟩)
              exact not_or.1 this
            rcases cls p q h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ |
              ⟨e, e'⟩ | ⟨h0, -⟩
            · exact hPQ (by rw [← e, ← e']; exact hXpq)
            · exact hPQ (by rw [← e, ← e']; exact hXpq.symm)
            · exact hPQ (by rw [hPx, hQy, ← e, ← e']; exact hXpq)
            · exact hPQ (by rw [hPx, hQy, ← e, ← e']; exact hXpq.symm)
            · exact hb'.1 (by rw [← e, ← e']; exact hXpq)
            · exact hb'.1 (by rw [← e, ← e']; exact hXpq.symm)
            · exact hb'.2 (by rw [← e, ← e']; exact hXpq)
            · exact hb'.2 (by rw [← e, ← e']; exact hXpq.symm)
            · exact (mem_avoid.1 hσE).2 _ hB ((sat_loop hc hpq).2 h0)
          · have hpq : p ≠ q := fun h => hXne (by rw [h])
            have hpq' : p' ≠ q' := fun h => hXne (by rw [hXp, hXq, h])
            obtain ⟨hp, hp'⟩ := (sat_double hc' hpq hpq').1 hsat
            obtain ⟨j1, -, -⟩ := mem_conf.1 hc'
            have ncd : ¬ ((X (σ x2) = X (σ x1) ∧ X (σ y2) = X (σ y1)) ∨
                (X (σ x2) = X (σ y1) ∧ X (σ y2) = X (σ x1))) := fun k => hd (mem_filter.2 ⟨h1, k⟩)
            have nce : ¬ (X (σ x1) = X y1 ∨ X (σ x2) = X y1 ∨ X (σ y1) = X x1 ∨ X (σ y2) = X x1) :=
              fun k => he (mem_filter.2 ⟨h1, k⟩)
            simp only [not_or] at nce
            obtain ⟨e1, e2, e3, e4⟩ := nce
            have hbn : X (σ x1) ≠ X (σ y1) ∧ X (σ x2) ≠ X (σ y2) := by
              have : ¬ (X (σ x1) = X (σ y1) ∨ X (σ x2) = X (σ y2)) := fun k => hb (mem_filter.2 ⟨h1, k⟩)
              exact not_or.1 this
            -- the new pairs of the second kind
            set AB : H → H → Prop := fun u v => (u = σ x1 ∧ v = σ y1) ∨ (u = σ y1 ∧ v = σ x1) ∨
              (u = σ x2 ∧ v = σ y2) ∨ (u = σ y2 ∧ v = σ x2) with hAB
            have ABvert : ∀ u v : H, AB u v → (X u ≠ X x1 ∧ X u ≠ X y1) ∧ (X v ≠ X x1 ∧ X v ≠ X y1) := by
              intro u v h
              rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
              exacts [⟨⟨X1, e1⟩, e3, Y1⟩, ⟨⟨e3, Y1⟩, X1, e1⟩, ⟨⟨X2, e2⟩, e4, Y2⟩, ⟨⟨e4, Y2⟩, X2, e2⟩]
            have two : ∀ w w' z z' : H, AB w w' → AB z z' → w ≠ z → X w = X z → X w' = X z' → False :=
              fun w w' z z' hw hz => two_new X hbn.1 hbn.2 ncd hw hz
            have oldAB : ∀ w w' z z' : H, AB w w' → σ z = z' → z ∉ xy → z' ∉ xy → z ≠ σ x1 → z ≠ σ y1 →
                z ≠ σ x2 → z ≠ σ y2 → X z = X w → X z' = X w' → False := by
              intro w w' z z' hw h0 z1 z2 z3 z4 z5 z6 a b
              have z2' : σ z' = z := by rw [← h0, i1]
              have back : ∀ t, z' = σ t → z = t := fun t k => by rw [← z2', k, i1]
              have o1 : z' ≠ σ x1 := fun k => z1 (by rw [back _ k]; simp [hxydef])
              have o2 : z' ≠ σ y1 := fun k => z1 (by rw [back _ k]; simp [hxydef])
              have o3 : z' ≠ σ x2 := fun k => z1 (by rw [back _ k]; simp [hxydef])
              have o4 : z' ≠ σ y2 := fun k => z1 (by rw [back _ k]; simp [hxydef])
              have b' : X (σ z) = X w' := by rw [h0]; exact b
              have a' : X (σ z') = X w := by rw [z2']; exact a
              have zz : σ z ∉ xy := by rw [h0]; exact z2
              have zz' : σ z' ∉ xy := by rw [z2']; exact z1
              refine hcc (mem_filter.2 ⟨h1, ?_⟩)
              rcases hw with ⟨c, c'⟩ | ⟨c, c'⟩ | ⟨c, c'⟩ | ⟨c, c'⟩
              · exact ⟨z, z1, zz, Or.inl ⟨z3, z4, z5, z6, by rw [a, c], by rw [b', c']⟩⟩
              · exact ⟨z', z2, zz', Or.inl ⟨o1, o2, o3, o4, by rw [b, c'], by rw [a', c]⟩⟩
              · exact ⟨z, z1, zz, Or.inr ⟨z3, z4, z5, z6, by rw [a, c], by rw [b', c']⟩⟩
              · exact ⟨z', z2, zz', Or.inr ⟨o1, o2, o3, o4, by rw [b, c'], by rw [a', c]⟩⟩
            -- a pair of `σ'` parallel to a new pair `a b` is that pair
            have newAB : ∀ w w' z z' : H, σ' w = w' → σ' z = z' → w ≠ z → w' ≠ z' → X w = X z → X w' = X z' →
                w ≠ σ x1 ∧ w ≠ σ y1 ∧ w ≠ σ x2 ∧ w ≠ σ y2 := by
              intro w w' z z' hw hz hne _ hXw hXw'
              have main : AB w w' → False := by
                intro hww
                obtain ⟨V1, V2⟩ := ABvert _ _ hww
                have Z1 : X z ≠ X x1 ∧ X z ≠ X y1 := by rw [← hXw]; exact V1
                rcases cls z z' hz with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ |
                  ⟨k, k'⟩ | ⟨h0, z1, z2, z3, z4, z5, z6⟩
                · exact Z1.1 (by rw [k])
                · exact Z1.2 (by rw [k])
                · exact Z1.1 (by rw [k, ← hPx])
                · exact Z1.2 (by rw [k, ← hQy])
                · exact two w w' z z' hww (Or.inl ⟨k, k'⟩) hne hXw hXw'
                · exact two w w' z z' hww (Or.inr (Or.inl ⟨k, k'⟩)) hne hXw hXw'
                · exact two w w' z z' hww (Or.inr (Or.inr (Or.inl ⟨k, k'⟩))) hne hXw hXw'
                · exact two w w' z z' hww (Or.inr (Or.inr (Or.inr ⟨k, k'⟩))) hne hXw hXw'
                · exact oldAB w w' z z' hww h0 z1 z2 z3 z4 z5 z6 hXw.symm hXw'.symm
              refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
              · exact main (Or.inl ⟨k, by rw [← hw, k, v3]⟩)
              · exact main (Or.inr (Or.inl ⟨k, by rw [← hw, k, v4]⟩))
              · exact main (Or.inr (Or.inr (Or.inl ⟨k, by rw [← hw, k, t3]⟩)))
              · exact main (Or.inr (Or.inr (Or.inr ⟨k, by rw [← hw, k, t4]⟩)))
            have N1 := newAB p q p' q' hp hp' hpp hqq hXp hXq
            have N2 := newAB p' q' p q hp' hp hpp.symm hqq.symm hXp.symm hXq.symm
            have N3 := newAB q p q' p' (by rw [← hp, j1]) (by rw [← hp', j1]) hqq hpp hXq hXp
            have N4 := newAB q' p' q p (by rw [← hp', j1]) (by rw [← hp, j1]) hqq.symm hpp.symm hXq.symm hXp.symm
            have ncf : ∀ z, z ∉ xy → σ z ∉ xy → X z = X x1 → X (σ z) = X y1 → False :=
              fun z a b c d => hf (mem_filter.2 ⟨h1, z, a, b, c, d⟩)
            -- an old pair cannot be parallel to a pair `x y`
            have noOld : ∀ w w' z z' : H, (w ∈ xy ∧ w' ∈ xy ∧ ((X w = X x1 ∧ X w' = X y1) ∨ (X w = X y1 ∧ X w' = X x1))) →
                σ z = z' → z ∉ xy → z' ∉ xy → X w = X z → X w' = X z' → False := by
              intro w w' z z' h0' hz n1 n2 a b
              obtain ⟨-, -, hv⟩ := h0'
              rcases hv with ⟨u, v⟩ | ⟨u, v⟩
              · exact ncf z n1 (by rw [hz]; exact n2) (by rw [← a, u]) (by rw [hz, ← b, v])
              · have z2' : σ z' = z := by rw [← hz, i1]
                exact ncf z' n2 (by rw [z2']; exact n1) (by rw [← b, v]) (by rw [z2', ← a, u])
            have isxy : ∀ w w' : H, σ' w = w' → w ∈ xy →
                w' ∈ xy ∧ (((X w = X x1 ∧ X w' = X y1) ∧ (s(w, w') = s(x1, y1) ∨ s(w, w') = s(x2, y2))) ∨
                  ((X w = X y1 ∧ X w' = X x1) ∧ (s(w, w') = s(x1, y1) ∨ s(w, w') = s(x2, y2)))) := by
              intro w w' h hw
              have hw' : w = x1 ∨ w = x2 ∨ w = y1 ∨ w = y2 := by
                simpa only [hxydef, mem_insert, mem_singleton] using hw
              rcases hw' with k | k | k | k <;> subst k
              · rw [v1] at h; subst h
                exact ⟨by simp [hxydef], Or.inl ⟨⟨rfl, rfl⟩, Or.inl rfl⟩⟩
              · rw [t1] at h; subst h
                exact ⟨by simp [hxydef], Or.inl ⟨⟨hPx.symm, hQy.symm⟩, Or.inr rfl⟩⟩
              · rw [v2] at h; subst h
                exact ⟨by simp [hxydef], Or.inr ⟨⟨rfl, rfl⟩, Or.inl Sym2.eq_swap⟩⟩
              · rw [t2] at h; subst h
                exact ⟨by simp [hxydef], Or.inr ⟨⟨hQy.symm, hPx.symm⟩, Or.inr Sym2.eq_swap⟩⟩
            have isold : ∀ w w' : H, σ' w = w' → w ∉ xy → w ≠ σ x1 ∧ w ≠ σ y1 ∧ w ≠ σ x2 ∧ w ≠ σ y2 →
                σ w = w' ∧ w' ∉ xy := by
              intro w w' h hw ⟨n5, n7, n6, n8⟩
              simp only [hxydef, mem_insert, mem_singleton, not_or] at hw
              have hw2 : σ w = w' := by rw [← keep w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 n5 n6 n7 n8]; exact h
              refine ⟨hw2, ?_⟩
              have back : σ w' = w := by rw [← hw2, i1]
              simp only [hxydef, mem_insert, mem_singleton, not_or]
              exact ⟨fun e => n5 (by rw [← back, e]), fun e => n6 (by rw [← back, e]),
                fun e => n7 (by rw [← back, e]), fun e => n8 (by rw [← back, e])⟩
            by_cases hpxy : p ∈ xy
            · obtain ⟨hqxy, hP⟩ := isxy p q hp hpxy
              have hv : (X p = X x1 ∧ X q = X y1) ∨ (X p = X y1 ∧ X q = X x1) := by
                rcases hP with ⟨h, -⟩ | ⟨h, -⟩
                exacts [Or.inl h, Or.inr h]
              by_cases hp'xy : p' ∈ xy
              · obtain ⟨-, hP'⟩ := isxy p' q' hp' hp'xy
                have m1' : s(p, q) = s(x1, y1) ∨ s(p, q) = s(x2, y2) := by
                  rcases hP with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
                have m2' : s(p', q') = s(x1, y1) ∨ s(p', q') = s(x2, y2) := by
                  rcases hP' with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
                have hdiff : s(p, q) ≠ s(p', q') := by
                  intro h
                  rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, -⟩
                  · exact hpp a
                  · exact hXne (by rw [a, hXq])
                refine hnew ?_
                have : ({s(p, q), s(p', q')} : Finset (Sym2 H)) = {s(x1, y1), s(x2, y2)} := by
                  rcases m1' with a | a <;> rcases m2' with b' | b'
                  · exact absurd (a.trans b'.symm) hdiff
                  · rw [a, b']
                  · rw [a, b', pair_comm]
                  · exact absurd (a.trans b'.symm) hdiff
                rwa [this] at hB
              · obtain ⟨hz, hz'⟩ := isold p' q' hp' hp'xy N2
                exact noOld p q p' q' ⟨hpxy, hqxy, hv⟩ hz hp'xy hz' hXp hXq
            · obtain ⟨hz, hz'⟩ := isold p q hp hpxy N1
              by_cases hp'xy : p' ∈ xy
              · obtain ⟨hqxy, hP'⟩ := isxy p' q' hp' hp'xy
                have hv : (X p' = X x1 ∧ X q' = X y1) ∨ (X p' = X y1 ∧ X q' = X x1) := by
                  rcases hP' with ⟨h, -⟩ | ⟨h, -⟩
                  exacts [Or.inl h, Or.inr h]
                exact noOld p' q' p q ⟨hp'xy, hqxy, hv⟩ hz hpxy hz' hXp.symm hXq.symm
              · obtain ⟨hw, -⟩ := isold p' q' hp' hp'xy N2
                exact (mem_avoid.1 hσE).2 _ hB ((sat_double hc hpq hpq').2 ⟨hz, hw⟩)
        refine mem_product.2 ⟨show conj (conj σ (σ x1) y1) (σ x2) y2 ∈ EB by rw [hgoal]; exact hEB', mem_product.2 ⟨mem_cellOf.2 (i3 x1), mem_cellOf.2 (i3 x2)⟩⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        rw [e2, e3] at e1
        have := congrArg (fun ρ => conj (conj ρ (τ x2) y2) (τ x1) y1) e1
        simpa only [conj_conj] using this
    rw [card_product, card_product] at h
    rw [hm1, hm2, ← card_cellOf, ← card_cellOf, mul_comm]
    exact_mod_cast h
  have hsum : 4 / Ms * (E.card : ℝ) + 8 / Ms * E.card + 8 * s / Ms * E.card + 16 * (s : ℝ) ^ 2 / Ms * E.card
      + 16 * s / Ms * E.card + 8 * s / Ms * E.card + 2 * (s : ℝ) ^ 2 / Ms * E.card
      ≤ 62 * (s : ℝ) ^ 2 / Ms * E.card := by
    have e : 4 / Ms * (E.card : ℝ) + 8 / Ms * E.card + 8 * s / Ms * E.card + 16 * (s : ℝ) ^ 2 / Ms * E.card
      + 16 * s / Ms * E.card + 8 * s / Ms * E.card + 2 * (s : ℝ) ^ 2 / Ms * E.card
      = (4 + 8 + 32 * s + 18 * (s : ℝ) ^ 2) / Ms * E.card := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hMs.le) hEnn
    nlinarith
  have := sub_mul (1 : ℝ) (62 * (s : ℝ) ^ 2 / Ms) E.card
  linarith

end

end BoundedDegree.Small
