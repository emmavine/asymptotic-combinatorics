module

public import MatchingPositivity.Moments

/-! # Grouping the rooted cycles of a good configuration -/

@[expose] public section


open Finset

namespace MatchingPositivity

/-! ### Truncated products -/

section trunc
variable {Y : Type*} [DecidableEq Y]

/-- sum over the subfamilies with fewer than `m` members -/
def Lt (m : ℕ) (S : Finset Y) (g : Y → ℝ) : ℝ := ∑ A ∈ S.powerset with #A < m, ∏ C ∈ A, g C

lemma Lt_nonneg {m : ℕ} {S : Finset Y} {g : Y → ℝ} (hg : ∀ C ∈ S, 0 ≤ g C) : 0 ≤ Lt m S g :=
  sum_nonneg fun A hA => prod_nonneg fun C hC =>
    hg C (mem_powerset.1 (mem_filter.1 hA).1 hC)

lemma Lt_mono {m m' : ℕ} (h : m ≤ m') {S : Finset Y} {g : Y → ℝ} (hg : ∀ C ∈ S, 0 ≤ g C) :
    Lt m S g ≤ Lt m' S g := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun A hA _ => prod_nonneg fun C hC =>
    hg C (mem_powerset.1 (mem_filter.1 hA).1 hC)
  intro A hA
  exact mem_filter.2 ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2.trans_le h⟩

lemma Lt_zero (S : Finset Y) (g : Y → ℝ) : Lt 0 S g = 0 := by simp [Lt]

lemma Lt_insert {m : ℕ} {S : Finset Y} {C : Y} (hC : C ∉ S) (g : Y → ℝ) :
    Lt (m + 1) (insert C S) g = Lt (m + 1) S g + g C * Lt m S g := by
  simp only [Lt, sum_filter]
  rw [sum_powerset_insert hC, mul_sum]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have hCA : C ∉ A := fun h => hC (mem_powerset.1 hA h)
  rw [card_insert_of_notMem hCA, prod_insert hCA]
  simp only [Nat.add_lt_add_iff_right]
  split_ifs <;> simp

lemma Lt_mul_le {S : Finset Y} {g g' : Y → ℝ} (hg : ∀ C ∈ S, 0 ≤ g C)
    (hg' : ∀ C ∈ S, 2 * g C + g C ^ 2 ≤ g' C) :
    ∀ m m' : ℕ, Lt m S g * Lt m' S g ≤ Lt (m + m') S g' := by
  induction S using Finset.induction_on with
  | empty =>
    intro m m'
    simp only [Lt, powerset_empty, sum_filter, sum_singleton, card_empty, prod_empty]
    rcases Nat.eq_zero_or_pos m with rfl | h1 <;> rcases Nat.eq_zero_or_pos m' with rfl | h2 <;>
      simp [*]
  | insert C S hC ih =>
    have a1 : ∀ C ∈ S, 0 ≤ g C := fun D hD => hg D (mem_insert_of_mem hD)
    have a2 : ∀ C ∈ S, 2 * g C + g C ^ 2 ≤ g' C := fun D hD => hg' D (mem_insert_of_mem hD)
    have ih := ih a1 a2
    have b1 := hg C (mem_insert_self _ _)
    have b2 := hg' C (mem_insert_self _ _)
    have c0 : ∀ D ∈ S, 0 ≤ g' D := fun D hD => by
      have := a1 D hD; have := a2 D hD; nlinarith [sq_nonneg (g D)]
    have c1 : ∀ D ∈ insert C S, 0 ≤ g' D := fun D hD => by
      have := hg D hD; have := hg' D hD; nlinarith [sq_nonneg (g D)]
    rintro (_ | m) (_ | m')
    · rw [Lt_zero, zero_mul]; exact Lt_nonneg c1
    · rw [Lt_zero, zero_mul]; exact Lt_nonneg c1
    · rw [Lt_zero, mul_zero]; exact Lt_nonneg c1
    rw [Lt_insert hC, Lt_insert hC, show m + 1 + (m' + 1) = m + m' + 1 + 1 by ring, Lt_insert hC]
    have h1 := ih (m + 1) (m' + 1)
    rw [show m + 1 + (m' + 1) = m + m' + 1 + 1 by ring] at h1
    have h2 := ih m (m' + 1)
    rw [← add_assoc] at h2
    have h3 := ih (m + 1) m'
    rw [show m + 1 + m' = m + m' + 1 by ring] at h3
    have h4 := (ih m m').trans (Lt_mono (Nat.le_succ _) c0)
    have h5 : 0 ≤ Lt (m + m' + 1) S g' := Lt_nonneg c0
    calc _ = Lt (m + 1) S g * Lt (m' + 1) S g + g C * (Lt m S g * Lt (m' + 1) S g) +
          g C * (Lt (m + 1) S g * Lt m' S g) + g C ^ 2 * (Lt m S g * Lt m' S g) := by ring
      _ ≤ Lt (m + m' + 1 + 1) S g' + g C * Lt (m + m' + 1) S g' + g C * Lt (m + m' + 1) S g' +
          g C ^ 2 * Lt (m + m' + 1) S g' := by gcongr
      _ = Lt (m + m' + 1 + 1) S g' + (2 * g C + g C ^ 2) * Lt (m + m' + 1) S g' := by ring
      _ ≤ _ := by gcongr

lemma Lt_eq_prod {m : ℕ} {S : Finset Y} (h : #S < m) (g : Y → ℝ) :
    Lt m S g = ∏ C ∈ S, (1 + g C) := by
  rw [prod_one_add, Lt, filter_true_of_mem]
  intro A hA; exact (card_le_card (mem_powerset.1 hA)).trans_lt h

lemma Lt_eq_sum (m : ℕ) (S : Finset Y) (g : Y → ℝ) :
    Lt m S g = ∑ s ∈ range m, ∑ A ∈ powersetCard s S, ∏ C ∈ A, g C := by
  rw [Lt, ← sum_fiberwise_of_maps_to (t := range m) (g := fun A : Finset Y => #A)]
  · refine sum_congr rfl fun s hs => sum_congr ?_ fun _ _ => rfl
    ext A; simp only [mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.1 hs
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  · intro A hA; exact mem_range.2 (mem_filter.1 hA).2

/-- injective words and subsets -/
lemma sum_inj [Fintype Y] (S : Finset Y) (G : Y → ℝ) (s : ℕ) :
    ∑ φ : Fin s → Y with Function.Injective φ ∧ ∀ i, φ i ∈ S, ∏ i, G (φ i) =
      s.factorial * ∑ A ∈ powersetCard s S, ∏ C ∈ A, G C := by
  rw [← sum_fiberwise_of_maps_to (t := powersetCard s S) (g := fun φ : Fin s → Y => univ.image φ),
    mul_sum]
  · refine sum_congr rfl fun A hA => ?_
    obtain ⟨hAS, hAs⟩ := mem_powersetCard.1 hA
    have h1 : ∀ φ ∈ ((univ.filter fun φ : Fin s → Y => Function.Injective φ ∧ ∀ i, φ i ∈ S).filter
        fun φ => univ.image φ = A), ∏ i, G (φ i) = ∏ C ∈ A, G C := by
      intro φ hφ
      obtain ⟨h1, h2⟩ := mem_filter.1 hφ
      rw [← h2, prod_image]
      intro a _ b _ h; exact (mem_filter.1 h1).2.1 h
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    congr 2
    have e0 : Fin s ≃ {x // x ∈ A} := (A.equivFinOfCardEq hAs).symm
    have h2 : Fintype.card (Fin s ≃ {x // x ∈ A}) = s.factorial := by
      rw [Fintype.card_equiv e0, Fintype.card_fin]
    rw [← h2, ← card_univ]
    symm
    refine card_bij (fun e _ => fun i => (e i : Y)) ?_ ?_ ?_
    · intro e _
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨fun a b h => e.injective (Subtype.ext h), fun i => hAS (e i).2⟩, ?_⟩
      ext y; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
    · intro e _ e' _ h
      ext i; exact congrFun h i
    · intro φ hφ
      simp only [mem_filter, mem_univ, true_and] at hφ
      obtain ⟨⟨h3, -⟩, h4⟩ := hφ
      have h5 : ∀ i, φ i ∈ A := fun i => h4 ▸ mem_image_of_mem _ (mem_univ _)
      refine ⟨Equiv.ofBijective (fun i => ⟨φ i, h5 i⟩) ⟨fun a b h => h3 (congrArg Subtype.val h), ?_⟩,
        mem_univ _, rfl⟩
      rintro ⟨y, hy⟩
      rw [← h4] at hy
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact ⟨i, rfl⟩
  · intro φ hφ
    simp only [mem_filter, mem_univ, true_and] at hφ
    rw [mem_powersetCard]
    refine ⟨fun y hy => ?_, by rw [card_image_of_injective _ hφ.1, card_univ, Fintype.card_fin]⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact hφ.2 i

/-- words with distinct keys -/
lemma sum_keys {X : Type*} [Fintype X] [DecidableEq X] [Fintype Y] (P : Finset X) (key : X → Y)
    (ω : X → ℝ) (s : ℕ) :
    ∑ t : Fin s → X with (∀ i, t i ∈ P) ∧ Function.Injective (key ∘ t), ∏ i, ω (t i) =
      s.factorial * ∑ A ∈ powersetCard s (P.image key), ∏ C ∈ A, ∑ c ∈ P with key c = C, ω c := by
  rw [← sum_inj, ← sum_fiberwise_of_maps_to (g := fun t : Fin s → X => key ∘ t)
    (t := univ.filter fun φ : Fin s → Y => Function.Injective φ ∧ ∀ i, φ i ∈ P.image key)]
  · refine sum_congr rfl fun φ hφ => ?_
    have hφ := (mem_filter.1 hφ).2
    rw [prod_univ_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨a, -⟩, rfl⟩ i; exact ⟨a i, rfl⟩
    · intro h
      have : key ∘ t = φ := funext fun i => (h i).2
      exact ⟨⟨fun i => (h i).1, this ▸ hφ.1⟩, this⟩
  · intro t ht
    have ht := (mem_filter.1 ht).2
    exact mem_filter.2 ⟨mem_univ _, ht.2, fun i => mem_image_of_mem _ (ht.1 i)⟩

end trunc

/-! ### Rooted cycles with the same pairs -/

variable {n d b : ℕ}

lemma mem_hp {ι : Type*} [Fintype ι] [DecidableEq ι] {L : HP ι n d} :
    L ∈ hp ι n d ↔ Function.Injective L.1 ∧ ∀ j, (L.2 j).1 ≠ (L.2 j).2 := by
  simp only [hp, mem_filter, mem_univ, true_and]

lemma cycle_det {m : ℕ} {L R L' R' : HP (Fin (m + 1)) n d}
    (hL : L ∈ hp (Fin (m + 1)) n d) (hR : R ∈ hp (Fin (m + 1)) n d)
    (hL' : L' ∈ hp (Fin (m + 1)) n d) (hR' : R' ∈ hp (Fin (m + 1)) n d)
    (hE : ∀ k, ∃ k', pts L' k = pts L k' ∧
      pts R' (twist (finRotate (m + 1)) k) = pts R (twist (finRotate (m + 1)) k'))
    (h0 : pts L' (Sum.inl 0) = pts L (Sum.inl 0)) : L' = L ∧ R' = R := by
  have iL := pts_injective hL
  have iR := pts_injective hR
  have iL' := pts_injective hL'
  have iR' := pts_injective hR'
  have uL := (mem_hp.1 hL).1
  have uR := (mem_hp.1 hR).1
  set τ := finRotate (m + 1) with hτ
  have vL : ∀ (M : HP (Fin (m + 1)) n d) j, (pts M (Sum.inl j)).1 = M.1 j ∧
    (pts M (Sum.inr j)).1 = M.1 j := fun M j => ⟨rfl, rfl⟩
  have t1 : ∀ j, twist τ (Sum.inl j) = Sum.inl j := fun j => rfl
  have t2 : ∀ j, twist τ (Sum.inr j) = Sum.inr (τ j) := fun j => rfl
  -- one step along the cycle
  have step : ∀ j, pts L' (Sum.inl j) = pts L (Sum.inl j) →
      pts R' (Sum.inl j) = pts R (Sum.inl j) ∧ pts L' (Sum.inr j) = pts L (Sum.inr j) ∧
      pts R' (Sum.inr (τ j)) = pts R (Sum.inr (τ j)) ∧
        pts L' (Sum.inl (τ j)) = pts L (Sum.inl (τ j)) := by
    intro j hj
    have a1 : pts R' (Sum.inl j) = pts R (Sum.inl j) := by
      obtain ⟨k', h1, h2⟩ := hE (Sum.inl j)
      rw [hj] at h1
      rw [← iL h1, t1] at h2; exact h2
    have hu : L'.1 j = L.1 j := congrArg Prod.fst hj
    obtain ⟨k', h1, h2⟩ := hE (Sum.inr j)
    have a2 : k' = Sum.inr j := by
      rcases k' with i | i
      · have h3 : L'.1 j = L.1 i := congrArg Prod.fst h1
        rw [hu] at h3
        have := uL h3; subst this
        rw [← hj] at h1; exact absurd (iL' h1) (by simp)
      · have h3 : L'.1 j = L.1 i := congrArg Prod.fst h1
        rw [hu] at h3
        rw [uL h3]
    subst a2
    rw [t2] at h2
    have hw : R'.1 (τ j) = R.1 (τ j) := congrArg Prod.fst h2
    obtain ⟨k', h3, h4⟩ := hE (Sum.inl (τ j))
    rw [t1] at h4
    have a3 : k' = Sum.inl (τ j) := by
      rcases k' with i | i
      · have h5 : R'.1 (τ j) = R.1 i := congrArg Prod.fst h4
        rw [hw] at h5
        rw [uR h5]
      · rw [t2] at h4
        have h5 : R'.1 (τ j) = R.1 (τ i) := congrArg Prod.fst h4
        rw [hw] at h5
        have := uR h5
        rw [← this, ← h2] at h4
        exact absurd (iR' h4) (by simp)
    subst a3
    exact ⟨a1, h1, h2, h3⟩
  have all : ∀ j, pts L' (Sum.inl j) = pts L (Sum.inl j) := by
    have := finRotate_trans m (univ.filter fun j => pts L' (Sum.inl j) = pts L (Sum.inl j))
      ⟨0, mem_filter.2 ⟨mem_univ _, h0⟩⟩ fun j hj =>
        mem_filter.2 ⟨mem_univ _, (step j (mem_filter.1 hj).2).2.2.2⟩
    intro j
    have hj : j ∈ (univ : Finset (Fin (m + 1))) := mem_univ j
    rw [← this] at hj; exact (mem_filter.1 hj).2
  have hR2 : ∀ j, pts R' (Sum.inr j) = pts R (Sum.inr j) := by
    intro j
    obtain ⟨i, rfl⟩ := τ.surjective j
    exact (step i (all i)).2.2.1
  have fin : ∀ M M' : HP (Fin (m + 1)) n d, (∀ j, pts M' (Sum.inl j) = pts M (Sum.inl j)) →
      (∀ j, pts M' (Sum.inr j) = pts M (Sum.inr j)) → M' = M := by
    intro M M' h1 h2
    refine Prod.ext (funext fun j => congrArg Prod.fst (h1 j)) (funext fun j => Prod.ext ?_ ?_)
    · have h : (M'.2 j).1 = (M.2 j).1 := congrArg Prod.snd (h1 j)
      exact h
    · have h : (M'.2 j).2 = (M.2 j).2 := by
        have := congrArg Prod.snd (h2 j); simpa [pts] using this
      exact h
  exact ⟨fin L L' all fun j => (step j (all j)).2.1, fin R R' (fun j => (step j (all j)).1) hR2⟩

lemma class_length {c c' : RC b n d} (hc : Val c) (hc' : Val c') (h : EE c' = EE c) :
    c'.1 = c.1 := by
  have := card_EE hc
  rw [← h, card_EE hc'] at this
  exact Fin.ext (by omega)

/-- at most `2 ℓ` rooted cycles have the same pairs -/
lemma class_card (P : Finset (RC b n d)) (hP : ∀ c ∈ P, Val c) {c : RC b n d} (hc : Val c) :
    #{c' ∈ P | EE c' = EE c} ≤ 2 * (c.1 + 1) := by
  rw [← card_EE hc]
  refine le_trans ?_ (card_image_le (s := EE c) (f := Prod.fst))
  refine card_le_card_of_injOn (fun c' => pts c'.2.1 (Sum.inl 0)) ?_ ?_
  · intro c' hc'
    have h := (mem_filter.1 (mem_coe.1 hc')).2
    refine mem_coe.2 (mem_image.2 ⟨ed c' (Sum.inl 0), ?_, rfl⟩)
    rw [← h]; exact mem_image_of_mem _ (mem_univ _)
  · intro c₁ h₁ c₂ h₂ h12
    obtain ⟨p1, e1⟩ := mem_filter.1 (mem_coe.1 h₁)
    obtain ⟨p2, e2⟩ := mem_filter.1 (mem_coe.1 h₂)
    have v1 := hP _ p1
    have v2 := hP _ p2
    have hl := class_length v2 v1 (e1.trans e2.symm)
    obtain ⟨ℓ₁, L₁, R₁⟩ := c₁
    obtain ⟨ℓ₂, L₂, R₂⟩ := c₂
    dsimp only at hl
    subst hl
    have := cycle_det (L := L₂) (R := R₂) (L' := L₁) (R' := R₁) v2.1 v2.2 v1.1 v1.2 (fun k => by
      have h3 : ed (⟨ℓ₁, L₁, R₁⟩ : RC b n d) k ∈ EE (⟨ℓ₁, L₂, R₂⟩ : RC b n d) := by
        rw [e2, ← e1]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨k', -, hk'⟩ := mem_image.1 h3
      exact ⟨k', (congrArg Prod.fst hk').symm, (congrArg Prod.snd hk').symm⟩) h12
    rw [this.1, this.2]

/-! ### Families of disjoint cycles -/

/-- no common vertex -/
def Dj (c c' : RC b n d) : Prop :=
  (∀ j j', c.2.1.1 j ≠ c'.2.1.1 j') ∧ (∀ j j', c.2.2.1 j ≠ c'.2.2.1 j')

lemma Dj_iff {π : Equiv.Perm (Pt n d)} (hG : Good b π) {c c' : RC b n d} (hc : c ∈ pr b π)
    (hc' : c' ∈ pr b π) : Dj c c' ↔ EE c ≠ EE c' := by
  have mt : ∀ x y : RC b n d, ((∃ j j', x.2.1.1 j = y.2.1.1 j') ∨ (∃ j j', x.2.2.1 j = y.2.2.1 j')) →
      Meet (EE x) y := by
    intro x y h
    rcases h with ⟨j, j', h⟩ | ⟨j, j', h⟩
    · left; refine ⟨j', mem_image.2 ⟨ed x (Sum.inl j), mem_image_of_mem _ (mem_univ _), h⟩⟩
    · right; refine ⟨j', mem_image.2 ⟨ed x (Sum.inl j), mem_image_of_mem _ (mem_univ _), h⟩⟩
  constructor
  · intro h he
    have h1 : ed c (Sum.inl 0) ∈ EE c' := he ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨k, -, hk⟩ := mem_image.1 h1
    have h2 : (pts c'.2.1 k).1 = c.2.1.1 0 := congrArg (fun x => x.1.1) hk
    rcases k with j | j <;> exact h.1 0 j h2.symm
  · intro h
    by_contra hD
    apply h
    have hD' : (∃ j j', c.2.1.1 j = c'.2.1.1 j') ∨ (∃ j j', c.2.2.1 j = c'.2.2.1 j') := by
      unfold Dj at hD
      by_contra h'
      push Not at h'
      exact hD h'
    refine subset_antisymm (hG c' hc' c hc (mt _ _ ?_)) (hG c hc c' hc' (mt _ _ hD'))
    rcases hD' with ⟨j, j', h⟩ | ⟨j, j', h⟩
    · exact Or.inl ⟨j', j, h.symm⟩
    · exact Or.inr ⟨j', j, h.symm⟩

/-- the weight of a rooted cycle -/
noncomputable def om (w : ℕ → ℝ) (c : RC b n d) : ℝ := w c.1 / (2 * ((c.1 : ℕ) + 1))

open Classical in
/-- weighted sum over the ordered families of `s` disjoint cycles -/
noncomputable def Ts (b s : ℕ) (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) : ℝ :=
  ∑ t : Fin s → RC b n d with (∀ i, t i ∈ pr b π) ∧ (∀ i i', i ≠ i' → Dj (t i) (t i')),
    ∏ i, om w (t i)

lemma twist_cyc {s : ℕ} (t : Fin s → ℕ) (i : Fin s) (k : Fin (t i + 1) ⊕ Fin (t i + 1)) :
    twist (cyc t) (Sum.map (Sigma.mk i) (Sigma.mk i) k) =
      Sum.map (Sigma.mk i) (Sigma.mk i) (twist (finRotate (t i + 1)) k) := by
  rcases k with j | j <;> rfl

/-- expression through the pattern counts -/
theorem Ts_eq (b s : ℕ) (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) :
    Ts b s w π = ∑ t : Fin s → Fin b, (∏ i, (w (t i) / (2 * ((t i : ℕ) + 1)))) *
      SS (cyc fun i => (t i : ℕ)) π := by
  classical
  have h1 : ∀ t : Fin s → Fin b, (∏ i, (w (t i) / (2 * ((t i : ℕ) + 1)))) *
      (SS (n := n) (d := d) (cyc fun i => (t i : ℕ)) π : ℝ) =
      ∑ c ∈ ({c ∈ hp ((i : Fin s) × Fin ((t i : ℕ) + 1)) n d ×ˢ hp _ n d |
        ∀ k, π (pts c.1 k) = pts c.2 (twist (cyc fun i => (t i : ℕ)) k)} : Finset _),
        ∏ i, (w (t i) / (2 * ((t i : ℕ) + 1))) := by
    intro t
    rw [sum_const, nsmul_eq_mul, SS, mul_comm]
  rw [sum_congr rfl fun t _ => h1 t, sum_sigma', Ts]
  refine sum_bij' (fun t _ => ⟨fun i => (t i).1,
      ((fun x => (t x.1).2.1.1 x.2, fun x => (t x.1).2.1.2 x.2),
        (fun x => (t x.1).2.2.1 x.2, fun x => (t x.1).2.2.2 x.2))⟩)
    (fun c _ => fun i => ⟨c.1 i, ((fun j => c.2.1.1 ⟨i, j⟩, fun j => c.2.1.2 ⟨i, j⟩),
        (fun j => c.2.2.1 ⟨i, j⟩, fun j => c.2.2.2 ⟨i, j⟩))⟩) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and, pr] at ht
    obtain ⟨h2, h3⟩ := ht
    simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, mem_hp]
    refine ⟨⟨⟨?_, fun x => ((mem_hp.1 (h2 x.1).1.1).2 x.2)⟩, ?_,
      fun x => ((mem_hp.1 (h2 x.1).1.2).2 x.2)⟩, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      by_cases hi : i = i'
      · subst hi; exact congrArg (Sigma.mk i) ((mem_hp.1 (h2 i).1.1).1 h)
      · exact absurd h ((h3 i i' hi).1 j j')
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      by_cases hi : i = i'
      · subst hi; exact congrArg (Sigma.mk i) ((mem_hp.1 (h2 i).1.2).1 h)
      · exact absurd h ((h3 i i' hi).2 j j')
    · rintro (⟨i, j⟩ | ⟨i, j⟩)
      · exact (h2 i).2 (ed (t i) (Sum.inl j)) (mem_image_of_mem _ (mem_univ _))
      · exact (h2 i).2 (ed (t i) (Sum.inr j)) (mem_image_of_mem _ (mem_univ _))
  · rintro ⟨t, L, R⟩ hc
    simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, mem_hp] at hc
    obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := hc
    simp only [mem_filter, mem_univ, true_and, pr]
    refine ⟨fun i => ⟨⟨?_, ?_⟩, ?_⟩, fun i i' hi => ⟨fun j j' h => ?_, fun j j' h => ?_⟩⟩
    · refine mem_hp.2 ⟨fun j j' h => ?_, fun j => a2 ⟨i, j⟩⟩
      have := a1 h; simpa using this
    · refine mem_hp.2 ⟨fun j j' h => ?_, fun j => a4 ⟨i, j⟩⟩
      have := a3 h; simpa using this
    · intro e he
      obtain ⟨k, -, rfl⟩ := mem_image.1 he
      rcases k with j | j
      · exact a5 (Sum.inl ⟨i, j⟩)
      · exact a5 (Sum.inr ⟨i, j⟩)
    · have := a1 h; simp only [Sigma.mk.injEq] at this; exact hi this.1
    · have := a3 h; simp only [Sigma.mk.injEq] at this; exact hi this.1

/-- the classes -/
def CL (b : ℕ) (π : Equiv.Perm (Pt n d)) : Finset (Finset (Pt n d × Pt n d)) := (pr b π).image EE

/-- the weight of a class -/
noncomputable def gg (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) (C : Finset (Pt n d × Pt n d)) : ℝ :=
  ∑ c ∈ pr b π with EE c = C, om w c

/-- the truncated generating function -/
noncomputable def psi (b m : ℕ) (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) : ℝ :=
  ∑ s ∈ range m, Ts b s w π / s.factorial

theorem psi_good {π : Equiv.Perm (Pt n d)} (hG : Good b π) (m : ℕ) (w : ℕ → ℝ) :
    psi b m w π = Lt m (CL b π) (gg (b := b) w π) := by
  classical
  rw [Lt_eq_sum, psi]
  refine sum_congr rfl fun s _ => ?_
  have h1 := sum_keys (pr b π) (EE (b := b) (n := n) (d := d)) (om w) s
  have h2 : Ts b s w π = ∑ t : Fin s → RC b n d with (∀ i, t i ∈ pr b π) ∧
      Function.Injective (EE ∘ t), ∏ i, om w (t i) := by
    rw [Ts]
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun h => ⟨fun h3 i i' he => ?_, fun h3 i i' hi => ?_⟩
    · by_contra hi; exact (Dj_iff hG (h i) (h i')).1 (h3 i i' hi) he
    · exact (Dj_iff hG (h i) (h i')).2 fun he => hi (h3 he)
  have h3 : Ts b s w π = s.factorial * ∑ A ∈ powersetCard s ((pr b π).image EE),
      ∏ C ∈ A, ∑ c ∈ pr b π with EE c = C, om w c := h2.trans (by convert h1)
  rw [h3, mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- the length and the relative size of a class -/
lemma gg_eq (π : Equiv.Perm (Pt n d)) {C : Finset (Pt n d × Pt n d)} (hC : C ∈ CL b π) :
    ∃ (ℓ : Fin b) (θ : ℝ), 0 < θ ∧ θ ≤ 1 ∧ (∀ w : ℕ → ℝ, gg (b := b) w π C = θ * w ℓ) := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hC
  have hv : ∀ c ∈ pr b π, Val c := fun c hc => (mem_filter.1 hc).2.1
  refine ⟨c.1, #{c' ∈ pr b π | EE c' = EE c} / (2 * ((c.1 : ℕ) + 1)), ?_, ?_, fun w => ?_⟩
  · have : 0 < #{c' ∈ pr b π | EE c' = EE c} := card_pos.2 ⟨c, mem_filter.2 ⟨hc, rfl⟩⟩
    positivity
  · rw [div_le_one (by positivity)]
    exact_mod_cast class_card (pr b π) hv (hv c hc)
  · rw [gg, sum_congr rfl (g := fun _ => w c.1 / (2 * ((c.1 : ℕ) + 1)))]
    · rw [sum_const, nsmul_eq_mul]; ring
    · intro c' hc'
      obtain ⟨h1, h2⟩ := mem_filter.1 hc'
      rw [om, class_length (hv c hc) (hv c' h1) h2]

lemma sum_gg (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) :
    ∑ C ∈ CL b π, gg (b := b) w π C = ∑ c ∈ pr b π, om w c :=
  sum_fiberwise_of_maps_to (fun c hc => mem_image_of_mem _ hc) _

theorem psi_sq_le {π : Equiv.Perm (Pt n d)} (hG : Good b π) (m : ℕ) {w : ℕ → ℝ}
    (hw : ∀ ℓ, 0 ≤ w ℓ) : psi b m w π ^ 2 ≤ psi b (m + m) (fun ℓ => 2 * w ℓ + w ℓ ^ 2) π := by
  rw [psi_good hG, psi_good hG, sq]
  refine Lt_mul_le (fun C hC => ?_) (fun C hC => ?_) m m
  · obtain ⟨ℓ, θ, h0, h1, h⟩ := gg_eq π hC
    rw [h]; exact mul_nonneg h0.le (hw _)
  · obtain ⟨ℓ, θ, h0, h1, h⟩ := gg_eq π hC
    rw [h, h]
    have h2 : θ ^ 2 ≤ θ := by nlinarith
    nlinarith [sq_nonneg (w ℓ), mul_le_mul_of_nonneg_right h2 (sq_nonneg (w ℓ))]

lemma psi_nonneg (m : ℕ) {w : ℕ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) (π : Equiv.Perm (Pt n d)) :
    0 ≤ psi b m w π := by
  refine sum_nonneg fun s _ => div_nonneg (sum_nonneg fun t _ => prod_nonneg fun i _ => ?_)
    (by positivity)
  exact div_nonneg (hw _) (by positivity)

/-- crude polynomial bound -/
lemma psi_le (m : ℕ) {w : ℕ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) {B : ℝ} (hB : ∀ ℓ < b, w ℓ ≤ B)
    (π : Equiv.Perm (Pt n d)) : psi b m w π ≤ ∑ s ∈ range m, (B * YY b π) ^ s := by
  classical
  refine sum_le_sum fun s _ => ?_
  have ho : ∀ c : RC b n d, 0 ≤ om w c := fun c => div_nonneg (hw _) (by positivity)
  have h1 : Ts b s w π ≤ (∑ c ∈ pr b π, om w c) ^ s := by
    rw [← Fintype.card_fin s, ← card_univ (α := Fin s), ← prod_const, prod_univ_sum, card_univ,
      Fintype.card_fin, Ts]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => prod_nonneg fun i _ => ho _
    intro t ht
    exact Fintype.mem_piFinset.2 (mem_filter.1 ht).2.1
  have h2 : ∑ c ∈ pr b π, om w c ≤ B * YY b π := by
    calc _ ≤ ∑ _c ∈ pr b π, B := sum_le_sum fun c _ => by
          refine (div_le_self (hw _) ?_).trans (hB _ c.1.2)
          have : (0 : ℝ) ≤ (c.1 : ℕ) := by positivity
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul, YY, mul_comm]
  have h0 : 0 ≤ Ts b s w π := sum_nonneg fun t _ => prod_nonneg fun i _ => ho _
  calc _ ≤ Ts b s w π := div_le_self h0 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s))
    _ ≤ _ := h1.trans (pow_le_pow_left₀ (sum_nonneg fun c _ => ho c) h2 s)

end MatchingPositivity
