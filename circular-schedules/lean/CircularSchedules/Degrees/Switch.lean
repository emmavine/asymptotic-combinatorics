module

public import CircularSchedules.Degrees.Basics
public import CircularSchedules.Seq.Tuples
public import CircularSchedules.Kernel.Count2

/-!
# Lemma 6, switching part

`A σ M B` is the set of permutations commuting with `M` which send `B` to a matching avoiding the rounds `σ`. Its size is
almost unchanged when two edges of `B` are switched, hence almost constant in `B`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv SimpleGraph Sequential Kernel
open scoped Classical

noncomputable section

variable {N m : ℕ} {σ : Fin m → Perm (Fin N)} {M B : Perm (Fin N)}

/-- A matching disjoint from `M`. -/
structure Dj (M B : Perm (Fin N)) : Prop where
  pm : IsMatching B
  ne : ∀ v, B v ≠ M v

/-- Permutations commuting with `M` which send `B` outside the rounds `σ`. -/
def A (σ : Fin m → Perm (Fin N)) (M B : Perm (Fin N)) : Finset (Perm (Fin N)) :=
  univ.filter fun π => (∀ v, π (M v) = M (π v)) ∧ ∀ i v, π (B v) ≠ σ i (π v)

lemma mem_A {π : Perm (Fin N)} : π ∈ A σ M B ↔ (∀ v, π (M v) = M (π v)) ∧ ∀ i v, π (B v) ≠ σ i (π v) := by simp [A]

/-- The neighbours of `b` in the rounds. -/
def Nb (σ : Fin m → Perm (Fin N)) (b : Fin N) : Finset (Fin N) := univ.image fun i => σ i b

lemma mem_Nb {a b : Fin N} : a ∈ Nb σ b ↔ ∃ i, σ i b = a := by simp [Nb]

lemma card_Nb (b : Fin N) : (Nb σ b).card ≤ m := card_image_le.trans (by simp)

lemma Nb_symm (hσ : ∀ i, IsMatching (σ i)) {a b : Fin N} : a ∈ Nb σ b ↔ b ∈ Nb σ a := by
  have key : ∀ a b : Fin N, a ∈ Nb σ b → b ∈ Nb σ a := fun a b h => by
    obtain ⟨i, h⟩ := mem_Nb.1 h
    exact mem_Nb.2 ⟨i, by rw [← h, (hσ i).2]⟩
  exact ⟨key a b, key b a⟩

lemma ne_of_notMem {a b : Fin N} (h : a ∉ Nb σ b) (i : Fin m) : a ≠ σ i b := fun e => h (mem_Nb.2 ⟨i, e.symm⟩)

/-- Number of `z` whose image by an injective map is a neighbour of `b`. -/
lemma card_bad (f : Fin N → Fin N) (hf : Function.Injective f) (b : Fin N) :
    (univ.filter fun z => f z ∈ Nb σ b).card ≤ m := by
  refine le_trans ?_ (card_Nb (σ := σ) b)
  exact card_le_card_of_injOn f (fun z hz => (mem_filter.1 hz).2) hf.injOn

/-- Exchanging the `M`-edges at `u` and `z`. -/
def tz (M : Perm (Fin N)) (u z : Fin N) : Perm (Fin N) := swap u z * swap (M u) (M z)

section Tz

variable {u z : Fin N}

lemma tz_u (hM : IsMatching M) (_h1 : z ≠ u) (h2 : z ≠ M u) : tz M u z u = z := by
  rw [tz, Perm.mul_apply, swap_apply_of_ne_of_ne (hM.1 u).symm, swap_apply_left]
  intro h; exact h2 (by rw [h, hM.2])

lemma tz_z (hM : IsMatching M) (_h1 : z ≠ u) (h2 : z ≠ M u) : tz M u z z = u := by
  rw [tz, Perm.mul_apply, swap_apply_of_ne_of_ne h2 (hM.1 z).symm, swap_apply_right]

lemma tz_Mu (hM : IsMatching M) (h1 : z ≠ u) (_h2 : z ≠ M u) : tz M u z (M u) = M z := by
  rw [tz, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne]
  · intro h; exact _h2 (by rw [← h, hM.2])
  · exact hM.1 z

lemma tz_Mz (hM : IsMatching M) (h1 : z ≠ u) (h2 : z ≠ M u) : tz M u z (M z) = M u := by
  rw [tz, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne (hM.1 u)]
  exact h2.symm

lemma tz_other {v : Fin N} (a : v ≠ u) (b : v ≠ z) (c : v ≠ M u) (d : v ≠ M z) : tz M u z v = v := by
  rw [tz, Perm.mul_apply, swap_apply_of_ne_of_ne c d, swap_apply_of_ne_of_ne a b]

lemma tz_tz (hM : IsMatching M) (h1 : z ≠ u) (h2 : z ≠ M u) (v : Fin N) : tz M u z (tz M u z v) = v := by
  by_cases a : v = u
  · rw [a, tz_u hM h1 h2, tz_z hM h1 h2]
  by_cases b : v = z
  · rw [b, tz_z hM h1 h2, tz_u hM h1 h2]
  by_cases c : v = M u
  · rw [c, tz_Mu hM h1 h2, tz_Mz hM h1 h2]
  by_cases d : v = M z
  · rw [d, tz_Mz hM h1 h2, tz_Mu hM h1 h2]
  rw [tz_other a b c d, tz_other a b c d]

lemma tz_M (hM : IsMatching M) (h1 : z ≠ u) (h2 : z ≠ M u) (v : Fin N) : tz M u z (M v) = M (tz M u z v) := by
  by_cases a : v = u
  · rw [a, tz_u hM h1 h2, tz_Mu hM h1 h2]
  by_cases b : v = z
  · rw [b, tz_z hM h1 h2, tz_Mz hM h1 h2]
  by_cases c : v = M u
  · rw [c, hM.2, tz_u hM h1 h2, tz_Mu hM h1 h2, hM.2]
  by_cases d : v = M z
  · rw [d, hM.2, tz_z hM h1 h2, tz_Mz hM h1 h2, hM.2]
  rw [tz_other a b c d, tz_other]
  · intro h; exact c (by rw [← h, hM.2])
  · intro h; exact d (by rw [← h, hM.2])
  · intro h; exact a (M.injective h)
  · intro h; exact b (M.injective h)

end Tz

/-- **The affirmation of Lemma 6.** Few elements of `A` join the images of `u` and `w`. -/
lemma card_join (hσ : ∀ i, IsMatching (σ i)) (hM : IsMatching M) (hB : Dj M B) {u w : Fin N} (wu : w ≠ u) (wM : w ≠ M u) :
    ((A σ M B).filter fun π => π w ∈ Nb σ (π u)).card * (N - (8 + 4 * m)) ≤ m * (A σ M B).card := by
  set bad := (A σ M B).filter fun π => π w ∈ Nb σ (π u) with hbad
  set Ex : Finset (Fin N) := {u, M u, B u, M (B u), B (M u), M (B (M u)), w, M w} with hEx
  set good : Perm (Fin N) → Finset (Fin N) := fun π => (univ.filter fun z => z ∉ Ex ∧ π z ∉ Nb σ (π (B u)) ∧
    π (M z) ∉ Nb σ (π (B (M u))) ∧ π (B z) ∉ Nb σ (π u) ∧ π (B (M z)) ∉ Nb σ (π (M u))) with hgood
  have big : ∀ π : Perm (Fin N), N - (8 + 4 * m) ≤ (good π).card := by
    intro π
    set Z1 := univ.filter fun z => π z ∈ Nb σ (π (B u))
    set Z2 := univ.filter fun z => π (M z) ∈ Nb σ (π (B (M u)))
    set Z3 := univ.filter fun z => π (B z) ∈ Nb σ (π u)
    set Z4 := univ.filter fun z => π (B (M z)) ∈ Nb σ (π (M u))
    have c1 : Z1.card ≤ m := card_bad _ π.injective _
    have c2 : Z2.card ≤ m := card_bad (fun z => π (M z)) (π.injective.comp M.injective) _
    have c3 : Z3.card ≤ m := card_bad (fun z => π (B z)) (π.injective.comp B.injective) _
    have c4 : Z4.card ≤ m := card_bad (fun z => π (B (M z))) (π.injective.comp (B.injective.comp M.injective)) _
    have cE : Ex.card ≤ 8 := by
      have : Ex = [u, M u, B u, M (B u), B (M u), M (B (M u)), w, M w].toFinset := by
        simp [hEx]
      rw [this]
      exact List.toFinset_card_le _
    have cov : (univ : Finset (Fin N)) ⊆ good π ∪ (Ex ∪ Z1 ∪ Z2 ∪ Z3 ∪ Z4) := by
      intro z _
      by_cases h : z ∈ Ex ∪ Z1 ∪ Z2 ∪ Z3 ∪ Z4
      · exact mem_union_right _ h
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        simp only [mem_union, not_or, Z1, Z2, Z3, Z4, mem_filter, mem_univ, true_and] at h
        exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    have h1 := card_le_card cov
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := h1.trans (card_union_le _ _)
    have u1 := card_union_le (Ex ∪ Z1 ∪ Z2 ∪ Z3) Z4
    have u2 := card_union_le (Ex ∪ Z1 ∪ Z2) Z3
    have u3 := card_union_le (Ex ∪ Z1) Z2
    have u4 := card_union_le Ex Z1
    omega
  -- double counting
  set T := ((A σ M B) ×ˢ (univ : Finset (Fin N))).filter fun p => p.1 p.2 ∈ Nb σ (p.1 w) with hT
  have le1 : bad.card * (N - (8 + 4 * m)) ≤ (bad.sigma good).card := by
    rw [card_sigma]
    have := card_nsmul_le_sum bad (fun π => (good π).card) _ fun π _ => big π
    simpa using this
  have le2 : (bad.sigma good).card ≤ T.card := by
    refine card_le_card_of_injOn (fun p => (p.1 * tz M u p.2, p.2)) ?_ ?_
    · rintro ⟨π, z⟩ h
      obtain ⟨hπ, hz⟩ := mem_sigma.1 h
      obtain ⟨hπA, hw⟩ := mem_filter.1 hπ
      obtain ⟨πM, πB⟩ := mem_A.1 hπA
      obtain ⟨zE, z1, z2, z3, z4⟩ := (mem_filter.1 hz).2
      simp only [hEx, mem_insert, mem_singleton, not_or] at zE
      obtain ⟨zu, zMu, zBu, zMBu, zBMu, zMBMu, zw, zMw⟩ := zE
      have MM := hM.2
      have BB := hB.pm.2
      set t := tz M u z with ht
      have t_u : t u = z := tz_u hM zu zMu
      have t_z : t z = u := tz_z hM zu zMu
      have t_Mu : t (M u) = M z := tz_Mu hM zu zMu
      have t_Mz : t (M z) = M u := tz_Mz hM zu zMu
      have fix : ∀ v, v ≠ u → v ≠ z → v ≠ M u → v ≠ M z → t v = v := fun v a b c d => tz_other a b c d
      -- the images of the partners
      have p1 : t (B u) = B u := fix _ (hB.pm.1 u) (Ne.symm zBu) (hB.ne u) fun e => zMBu (by rw [e, MM])
      have p2 : t (B (M u)) = B (M u) := by
        refine fix _ (fun e => ?_) (Ne.symm zBMu) (hB.pm.1 (M u)) fun e => zMBMu (by rw [e, MM])
        have h1 := congrArg B e
        rw [BB] at h1
        exact hB.ne u h1.symm
      have p3 : t (B z) = B z := by
        refine fix _ (fun e => ?_) (hB.pm.1 z) (fun e => ?_) (hB.ne z)
        · have h1 := congrArg B e
          rw [BB] at h1
          exact zBu h1
        · have h1 := congrArg B e
          rw [BB] at h1
          exact zBMu h1
      have p4 : t (B (M z)) = B (M z) := by
        refine fix _ (fun e => ?_) (fun e => ?_) (fun e => ?_) (hB.pm.1 (M z))
        · have h1 := congrArg B e
          rw [BB] at h1
          exact zMBu (by rw [← h1, MM])
        · have h1 : M z = B z := by
            have := congrArg B e
            rwa [BB] at this
          exact hB.ne z h1.symm
        · have h1 := congrArg B e
          rw [BB] at h1
          exact zMBMu (by rw [← h1, MM])
      have main : π * t ∈ A σ M B := by
        refine mem_A.2 ⟨fun v => ?_, fun i => ?_⟩
        · simp only [Perm.mul_apply]
          rw [tz_M hM zu zMu, πM]
        have sym : ∀ v, π (t (B v)) ≠ σ i (π (t v)) → π (t v) ≠ σ i (π (t (B v))) := fun v h e =>
          h (by rw [e, (hσ i).2])
        have special : ∀ v, (v = u ∨ v = M u ∨ v = z ∨ v = M z) → π (t (B v)) ≠ σ i (π (t v)) := by
          rintro v (rfl | rfl | rfl | rfl)
          · rw [p1, t_u]
            exact ne_of_notMem (fun h => z1 ((Nb_symm hσ).1 h)) i
          · rw [p2, t_Mu]
            exact ne_of_notMem (fun h => z2 ((Nb_symm hσ).1 h)) i
          · rw [p3, t_z]
            exact ne_of_notMem z3 i
          · rw [p4, t_Mz]
            exact ne_of_notMem z4 i
        intro v
        simp only [Perm.mul_apply]
        by_cases a : v = u ∨ v = M u ∨ v = z ∨ v = M z
        · exact special v a
        by_cases b : B v = u ∨ B v = M u ∨ B v = z ∨ B v = M z
        · have := sym (B v) (special (B v) b)
          rwa [BB] at this
        simp only [not_or] at a b
        rw [fix v a.1 a.2.2.1 a.2.1 a.2.2.2, fix (B v) b.1 b.2.2.1 b.2.1 b.2.2.2]
        exact πB i v
      refine mem_filter.2 ⟨mem_product.2 ⟨main, mem_univ _⟩, ?_⟩
      change (π * t) z ∈ Nb σ ((π * t) w)
      have tw : t w = w := fix w wu (Ne.symm zw) wM fun e => zMw (by rw [e, MM])
      rw [Perm.mul_apply, Perm.mul_apply, t_z, tw]
      exact (Nb_symm hσ).1 hw
    · rintro ⟨π, z⟩ h ⟨π', z'⟩ h' e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2
      subst e2
      rw [mul_right_cancel e1]
  have le3 : T.card ≤ m * (A σ M B).card := by
    have : ∀ π ∈ A σ M B, ((T.filter fun p => p.1 = π).card) ≤ m := fun π _ => by
      refine le_trans ?_ (card_bad (σ := σ) π π.injective (π w))
      refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp p' hp' e => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← h2]
        exact (mem_filter.1 h1).2
      · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) e
    exact card_le_mul_card_image_of_maps_to (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) m this
  exact le1.trans (le2.trans le3)

/-! ## Switching two edges -/

/-- `x - B x`, `y - B y` are replaced by `x - y`, `B x - B y`. -/
def sw (B : Perm (Fin N)) (x y : Fin N) : Perm (Fin N) := swap (B x) y * B * swap (B x) y

structure Sw (B : Perm (Fin N)) (x y : Fin N) : Prop where
  pm : IsMatching B
  ne1 : y ≠ x
  ne2 : y ≠ B x

section Sw

variable {x y : Fin N}

lemma sw_x (h : Sw B x y) : sw B x y x = y := by
  have h1 : swap (B x) y x = x := swap_apply_of_ne_of_ne (h.pm.1 x).symm h.ne1.symm
  rw [sw, Perm.mul_apply, Perm.mul_apply, h1, swap_apply_left]

lemma sw_Bx (h : Sw B x y) : sw B x y (B x) = B y := by
  rw [sw, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne]
  · intro e; exact h.ne1 (B.injective e)
  · exact h.pm.1 y

lemma sw_matching (h : Sw B x y) : IsMatching (sw B x y) := by
  set t := swap (B x) y with ht
  have tt : ∀ v, t (t v) = v := fun v => swap_apply_self _ _ _
  have e : ∀ v, sw B x y v = t (B (t v)) := fun _ => rfl
  refine ⟨fun v q => ?_, fun v => ?_⟩
  · have := congrArg t q
    rw [e, tt] at this
    exact h.pm.1 _ this
  · rw [e, e, tt, h.pm.2, tt]

lemma sw_y (h : Sw B x y) : sw B x y y = x := by
  have := (sw_matching h).2 x
  rwa [sw_x h] at this

lemma sw_By (h : Sw B x y) : sw B x y (B y) = B x := by
  have := (sw_matching h).2 (B x)
  rwa [sw_Bx h] at this

lemma sw_other (h : Sw B x y) {v : Fin N} (a : v ≠ x) (b : v ≠ y) (c : v ≠ B x) (d : v ≠ B y) : sw B x y v = B v := by
  have h1 : swap (B x) y v = v := swap_apply_of_ne_of_ne c b
  rw [sw, Perm.mul_apply, Perm.mul_apply, h1, swap_apply_of_ne_of_ne]
  · intro e; exact a (B.injective e)
  · intro e; exact d (by rw [← e, h.pm.2])

lemma sw_sw (h : Sw B x y) : sw (sw B x y) x (B x) = B := by
  change swap (sw B x y x) (B x) * sw B x y * swap (sw B x y x) (B x) = B
  rw [sw_x h, sw]
  ext1 v
  simp only [sw, Perm.mul_apply, swap_comm y (B x), swap_apply_self]

end Sw

/-- Switching two edges changes `|A|` by little. -/
lemma switch_le (hσ : ∀ i, IsMatching (σ i)) (hM : IsMatching M) (hB : Dj M B) {x y : Fin N} (h : Sw B x y) (yM : y ≠ M x)
    (ByM : B y ≠ M (B x)) (hm : 16 * m ≤ N) (hN : 32 ≤ N) :
    (1 - 4 * (m:ℝ) / N) * (A σ M B).card ≤ (A σ M (sw B x y)).card := by
  set bad1 := (A σ M B).filter fun π => π y ∈ Nb σ (π x)
  set bad2 := (A σ M B).filter fun π => π (B y) ∈ Nb σ (π (B x))
  have b1 := card_join (σ := σ) hσ hM hB (u := x) (w := y) h.ne1 yM
  have b2 := card_join (σ := σ) hσ hM hB (u := B x) (w := B y) (fun e => h.ne1 (B.injective e)) ByM
  have sub : A σ M B ⊆ A σ M (sw B x y) ∪ (bad1 ∪ bad2) := by
    intro π hπ
    by_cases c : π ∈ bad1 ∪ bad2
    · exact mem_union_right _ c
    refine mem_union_left _ ?_
    simp only [mem_union, bad1, bad2, mem_filter, hπ, true_and, not_or] at c
    obtain ⟨πM, πB⟩ := mem_A.1 hπ
    refine mem_A.2 ⟨πM, fun i v => ?_⟩
    by_cases a : v = x
    · rw [a, sw_x h]; exact ne_of_notMem c.1 i
    by_cases b : v = y
    · rw [b, sw_y h]; exact ne_of_notMem (fun q => c.1 ((Nb_symm hσ).1 q)) i
    by_cases d : v = B x
    · rw [d, sw_Bx h]; exact ne_of_notMem c.2 i
    by_cases e : v = B y
    · rw [e, sw_By h]; exact ne_of_notMem (fun q => c.2 ((Nb_symm hσ).1 q)) i
    rw [sw_other h a b d e]
    exact πB i v
  have s := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have half : ∀ k : ℕ, k * (N - (8 + 4 * m)) ≤ m * (A σ M B).card → (k:ℝ) ≤ 2 * m / N * (A σ M B).card := fun k hk => by
    have h1 : N ≤ 2 * (N - (8 + 4 * m)) := by omega
    have h2 : k * N ≤ 2 * (m * (A σ M B).card) :=
      (Nat.mul_le_mul_left k h1).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hk)
    rw [div_mul_eq_mul_div, le_div_iff₀ N0]
    have : (k:ℝ) * N ≤ 2 * (m * (A σ M B).card) := by exact_mod_cast h2
    linarith
  have e1 := half _ b1
  have e2 := half _ b2
  have sR : ((A σ M B).card : ℝ) ≤ (A σ M (sw B x y)).card + (bad1.card + bad2.card) := by exact_mod_cast s
  have : (1 - 4 * (m:ℝ) / N) * (A σ M B).card =
      (A σ M B).card - (2 * m / N * (A σ M B).card + 2 * m / N * (A σ M B).card) := by ring
  rw [this]
  linarith

/-! ## Merging two cycles -/

/-- The partner of `x` remains reachable without the edge `x - B x`. -/
lemma reach_del (hM : IsMatching M) (hB : Dj M B) (x : Fin N) :
    ((uni M B).deleteEdges {s(x, B x)}).Reachable x (B x) := by
  by_contra c
  set H := (uni M B).deleteEdges {s(x, B x)} with hH
  set S := univ.filter fun u => H.Reachable x u with hS
  have mS : ∀ u, u ∈ S ↔ H.Reachable x u := fun u => by simp [hS]
  have adj : ∀ a b, (uni M B).Adj a b → s(a, b) ≠ s(x, B x) → H.Adj a b := fun a b h1 h2 => by
    rw [hH, deleteEdges_adj]; exact ⟨h1, h2⟩
  have even : ∀ (f : Perm (Fin N)), IsMatching f → ∀ T : Finset (Fin N), (∀ u ∈ T, f u ∈ T) → Even T.card := by
    intro f hf T hT
    have h0 : ∑ _u ∈ T, (1 : ZMod 2) = 0 :=
      sum_involution (fun u _ => f u) (fun _ _ => by decide) (fun u _ _ => hf.1 u) (fun u hu => hT u hu)
        (fun u _ => hf.2 u)
    rw [sum_const, nsmul_eq_mul, mul_one] at h0
    exact (ZMod.natCast_eq_zero_iff_even).1 h0
  have xS : x ∈ S := (mS x).2 (.refl _)
  have BxS : B x ∉ S := fun h => c ((mS _).1 h)
  have e1 : Even S.card := by
    refine even M hM S fun u hu => (mS _).2 (((mS u).1 hu).trans (Adj.reachable (adj _ _ ?_ fun e => ?_)))
    · exact (uni_adj (M := M) (B := B) hM hB.pm).2 (.inl rfl)
    · rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a] at b; exact hB.ne x b.symm
      · rw [a] at b
        have : M (B x) = x := b
        have h2 : B x = M x := by rw [← hM.2 (B x), this]
        exact hB.ne x h2
  have e2 : Even (S.erase x).card := by
    refine even B hB.pm _ fun u hu => ?_
    obtain ⟨ux, uS⟩ := mem_erase.1 hu
    have uBx : u ≠ B x := fun e => BxS (e ▸ uS)
    refine mem_erase.2 ⟨fun e => uBx (by rw [← e, hB.pm.2]), (mS _).2 (((mS u).1 uS).trans (Adj.reachable
      (adj _ _ ((uni_adj (M := M) (B := B) hM hB.pm).2 (.inr rfl)) fun e => ?_)))⟩
    rcases Sym2.eq_iff.1 e with ⟨a, -⟩ | ⟨a, -⟩
    exacts [ux a, uBx a]
  have pos : 0 < S.card := card_pos.2 ⟨x, xS⟩
  rw [card_erase_of_mem xS] at e2
  obtain ⟨p, hp⟩ := e1
  obtain ⟨q, hq⟩ := e2
  omega

/-- If `x` and `y` lie on different cycles, the switch gives a disjoint matching with fewer cycles. -/
lemma merge (hM : IsMatching M) (hB : Dj M B) {x y : Fin N} (hxy : ¬ (uni M B).Reachable x y) :
    Sw B x y ∧ y ≠ M x ∧ B y ≠ M (B x) ∧ Dj M (sw B x y) ∧ cc M (sw B x y) < cc M B := by
  set G := uni M B with hG
  have adj : ∀ a b, G.Adj a b ↔ M a = b ∨ B a = b := fun a b => uni_adj hM hB.pm
  have aM : ∀ a, G.Adj a (M a) := fun a => (adj _ _).2 (.inl rfl)
  have aB : ∀ a, G.Adj a (B a) := fun a => (adj _ _).2 (.inr rfl)
  have h : Sw B x y := ⟨hB.pm, fun e => hxy (by rw [e]), fun e => hxy (by rw [e]; exact (aB x).reachable)⟩
  have yM : y ≠ M x := fun e => hxy (by rw [e]; exact (aM x).reachable)
  have ByM : B y ≠ M (B x) := fun e => by
    refine hxy ((aB x).reachable.trans ((aM (B x)).reachable.trans ?_))
    rw [← e]; exact (aB y).reachable.symm
  have dj : Dj M (sw B x y) := by
    refine ⟨sw_matching h, fun v => ?_⟩
    by_cases a : v = x
    · rw [a, sw_x h]; exact yM
    by_cases b : v = y
    · rw [b, sw_y h]; exact fun e => yM (by rw [e, hM.2])
    by_cases d : v = B x
    · rw [d, sw_Bx h]; exact ByM
    by_cases e : v = B y
    · rw [e, sw_By h]
      intro q; exact ByM (by rw [q, hM.2])
    rw [sw_other h a b d e]; exact hB.ne v
  refine ⟨h, yM, ByM, dj, ?_⟩
  set G1 := uni M (sw B x y) with hG1
  have adj1 : ∀ a b, G1.Adj a b ↔ M a = b ∨ sw B x y a = b := fun a b => uni_adj hM dj.pm
  have keep : ∀ a, a ≠ x → a ≠ y → a ≠ B x → a ≠ B y → G1.Adj a (B a) := fun a c1 c2 c3 c4 =>
    (adj1 _ _).2 (.inr (sw_other h c1 c2 c3 c4))
  -- the edges `x - B x` and `y - B y` are still joined
  have side : ∀ x y : Fin N, ¬ G.Reachable x y → (∀ a, a ≠ x → a ≠ y → a ≠ B x → a ≠ B y → G1.Adj a (B a)) →
      G1.Reachable x (B x) := by
    intro x y hxy keep
    set H := G.deleteEdges {s(x, B x)} with hH
    have step : ∀ a b, H.Adj a b → G.Reachable x a → G1.Adj a b := by
      intro a b hab ra
      rw [hH, deleteEdges_adj] at hab
      obtain ⟨hab, ne⟩ := hab
      rcases (adj _ _).1 hab with q | q
      · exact (adj1 _ _).2 (.inl q)
      · rw [← q]
        refine keep a (fun e => ?_) (fun e => ?_) (fun e => ?_) fun e => ?_
        · exact ne (by rw [← q, e]; rfl)
        · exact hxy (e ▸ ra)
        · exact ne (by rw [← q, e, hB.pm.2]; exact Sym2.eq_swap)
        · rw [e] at ra
          exact hxy (ra.trans (aB y).reachable.symm)
    have walk : ∀ a b, H.Walk a b → G.Reachable x a → G1.Reachable a b := by
      intro a b p
      induction p with
      | nil => exact fun _ => .refl _
      | @cons a b c hab _ ih =>
        intro ra
        have h1 := step _ _ hab ra
        have h2 : G.Adj a b := by
          rw [hH, deleteEdges_adj] at hab; exact hab.1
        exact h1.reachable.trans (ih (ra.trans h2.reachable))
    obtain ⟨p⟩ := reach_del hM hB x
    exact walk _ _ p (.refl _)
  have rx : G1.Reachable x (B x) := side x y hxy keep
  have ry : G1.Reachable y (B y) := side y x (fun q => hxy q.symm) fun a c1 c2 c3 c4 => keep a c2 c1 c4 c3
  have rxy : G1.Reachable x y := ((adj1 _ _).2 (.inr (sw_x h))).reachable
  have edge : ∀ a b, G.Adj a b → G1.Reachable a b := by
    intro a b hab
    rcases (adj _ _).1 hab with q | q
    · exact ((adj1 _ _).2 (.inl q)).reachable
    rw [← q]
    by_cases c1 : a = x
    · rw [c1]; exact rx
    by_cases c2 : a = y
    · rw [c2]; exact ry
    by_cases c3 : a = B x
    · rw [c3, hB.pm.2]; exact rx.symm
    by_cases c4 : a = B y
    · rw [c4, hB.pm.2]; exact ry.symm
    exact (keep a c1 c2 c3 c4).reachable
  have mono : ∀ a b, G.Reachable a b → G1.Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .refl _
    | cons hab _ ih => exact (edge _ _ hab).trans ih
  unfold cc
  rw [← hG, ← hG1]
  set f : G.ConnectedComponent → G1.ConnectedComponent :=
    ConnectedComponent.lift (fun a => G1.connectedComponentMk a) fun a b p _ => ConnectedComponent.sound (mono a b ⟨p⟩)
  refine Fintype.card_lt_of_surjective_not_injective f (fun c => ?_) fun inj => ?_
  · induction c using ConnectedComponent.ind with
    | _ a => exact ⟨G.connectedComponentMk a, rfl⟩
  · have : f (G.connectedComponentMk x) = f (G.connectedComponentMk y) := ConnectedComponent.sound rxy
    exact hxy (ConnectedComponent.exact (inj this))

/-! ## `|A|` is almost constant -/

/-- Two matchings forming one cycle with `M` are conjugate by a permutation commuting with `M`. -/
lemma conj_of_con {B' : Perm (Fin N)} (hN : 0 < N) (hM : IsMatching M) (hB : IsMatching B) (hB' : IsMatching B')
    (hc : con M B) (hc' : con M B') : ∃ π : Perm (Fin N), (∀ v, π (M v) = M (π v)) ∧ ∀ v, π (B v) = B' (π v) := by
  set v0 : Fin N := ⟨0, hN⟩
  obtain ⟨n, hn, per, bij⟩ := orbit hM hB hc v0
  obtain ⟨n', hn', per', bij'⟩ := orbit hM hB' hc' v0
  obtain rfl : n = n' := by omega
  have n0 : 0 < n := by omega
  set e := Equiv.ofBijective _ bij
  set e' := Equiv.ofBijective _ bij'
  set π := e.symm.trans e'
  have md : ∀ (C : Perm (Fin N)), ((C * M) ^ n) v0 = v0 → ∀ j, ((C * M) ^ j) v0 = ((C * M) ^ (j % n)) v0 := by
    intro C h j
    conv_lhs => rw [← Nat.mod_add_div j n]
    rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self h]
  have πp : ∀ j b, π (pt M B v0 j b) = pt M B' v0 j b := by
    intro j b
    have h1 : pt M B v0 j b = e (⟨j % n, Nat.mod_lt _ n0⟩, b) := by
      change _ = pt M B v0 (j % n) b
      unfold pt; rw [md B per j]
    have h2 : pt M B' v0 j b = e' (⟨j % n, Nat.mod_lt _ n0⟩, b) := by
      change _ = pt M B' v0 (j % n) b
      unfold pt; rw [md B' per' j]
    rw [h1, h2]
    simp [π]
  have all : ∀ x, ∃ j b, pt M B v0 j b = x := fun x => by
    obtain ⟨⟨j, b⟩, h⟩ := bij.2 x
    exact ⟨j, b, h⟩
  have M_pt : ∀ (C : Perm (Fin N)) j b, M (pt M C v0 j b) = pt M C v0 j (!b) := by
    intro C j b; cases b <;> simp [pt, hM.2]
  have Bt : ∀ (C : Perm (Fin N)), IsMatching C → ∀ j, C (pt M C v0 j true) = pt M C v0 (j + 1) false := by
    intro C _ j
    simp only [pt, ↓reduceIte, Bool.false_eq_true]
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
  have Bf : ∀ (C : Perm (Fin N)), IsMatching C → ((C * M) ^ n) v0 = v0 → ∀ j,
      C (pt M C v0 j false) = pt M C v0 (j + n - 1) true := by
    intro C hC h j
    have e1 : pt M C v0 j false = C (pt M C v0 (j + n - 1) true) := by
      rw [Bt C hC, show j + n - 1 + 1 = j + n by omega]
      simp only [pt, Bool.false_eq_true, ↓reduceIte]
      rw [pow_add, Perm.mul_apply, h]
    rw [e1, hC.2]
  refine ⟨π, fun x => ?_, fun x => ?_⟩
  · obtain ⟨j, b, rfl⟩ := all x
    rw [M_pt, πp, πp, M_pt]
  · obtain ⟨j, b, rfl⟩ := all x
    cases b
    · rw [Bf B hB per, πp, πp, Bf B' hB' per']
    · rw [Bt B hB, πp, πp, Bt B' hB']

lemma card_A_conj {B' τ : Perm (Fin N)} (τM : ∀ v, τ (M v) = M (τ v)) (τB : ∀ v, τ (B v) = B' (τ v)) :
    (A σ M B').card = (A σ M B).card := by
  refine card_bij (fun π _ => π * τ) (fun π hπ => ?_) (fun a _ b _ e => mul_right_cancel e) fun ρ hρ => ?_
  · obtain ⟨πM, πB⟩ := mem_A.1 hπ
    refine mem_A.2 ⟨fun v => by simp only [Perm.mul_apply, τM, πM], fun i v => ?_⟩
    simp only [Perm.mul_apply, τB]
    exact πB i (τ v)
  · obtain ⟨ρM, ρB⟩ := mem_A.1 hρ
    refine ⟨ρ * τ⁻¹, mem_A.2 ⟨fun v => ?_, fun i v => ?_⟩, by rw [inv_mul_cancel_right]⟩
    · obtain ⟨w, rfl⟩ := τ.surjective v
      simp only [Perm.mul_apply, ← τM]
      simp only [Perm.coe_inv, symm_apply_apply, ρM]
    · obtain ⟨w, rfl⟩ := τ.surjective v
      simp only [Perm.mul_apply, ← τB]
      simp only [Perm.coe_inv, symm_apply_apply]
      exact ρB i w

/-- **`|A|` is almost constant**: it compares with its value at a Hamiltonian cycle according to the number of cycles. -/
lemma A_compare (hσ : ∀ i, IsMatching (σ i)) (hM : IsMatching M) (hm : 16 * m ≤ N) (hN : 32 ≤ N) {H : Perm (Fin N)}
    (hH : Dj M H) (hHc : con M H) : ∀ B, Dj M B →
    (1 - 4 * (m:ℝ) / N) ^ (cc M B - 1) * (A σ M B).card ≤ (A σ M H).card ∧
      (1 - 4 * (m:ℝ) / N) ^ (cc M B - 1) * (A σ M H).card ≤ (A σ M B).card := by
  set q := 1 - 4 * (m:ℝ) / N with hq
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have q0 : 0 ≤ q := by
    have : 4 * (m:ℝ) ≤ N := by exact_mod_cast (by omega : 4 * m ≤ N)
    have := (div_le_one N0).2 this
    linarith
  have q1 : q ≤ 1 := by
    have : 0 ≤ 4 * (m:ℝ) / N := by positivity
    linarith
  suffices ∀ k, ∀ B, Dj M B → cc M B ≤ k + 1 →
      q ^ (cc M B - 1) * (A σ M B).card ≤ (A σ M H).card ∧ q ^ (cc M B - 1) * (A σ M H).card ≤ (A σ M B).card from
    fun B hB => this (cc M B) B hB (by omega)
  have one : ∀ B, Dj M B → con M B → (A σ M B).card = (A σ M H).card := fun B hB hc => by
    obtain ⟨τ, t1, t2⟩ := conj_of_con (by omega) hM hH.pm hB.pm hHc hc
    exact card_A_conj t1 t2
  have trivial_case : ∀ B, Dj M B → con M B →
      q ^ (cc M B - 1) * (A σ M B).card ≤ (A σ M H).card ∧ q ^ (cc M B - 1) * (A σ M H).card ≤ (A σ M B).card := by
    intro B hB hc
    rw [one B hB hc]
    have h1 : q ^ (cc M B - 1) * ((A σ M H).card : ℝ) ≤ (A σ M H).card :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ q0 q1)
    exact ⟨h1, h1⟩
  intro k
  induction k with
  | zero =>
    intro B hB hk
    refine trivial_case B hB ?_
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    exact ConnectedComponent.exact (Fintype.card_le_one_iff.1 (show Fintype.card (uni M B).ConnectedComponent ≤ 1 from hk)
      _ _)
  | succ k ih =>
    intro B hB hk
    by_cases hc : con M B
    · exact trivial_case B hB hc
    obtain ⟨x, y, hxy⟩ : ∃ x y, ¬ (uni M B).Reachable x y := by
      by_contra h
      push Not at h
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      exact hc ⟨h⟩
    obtain ⟨h, yM, ByM, dj, lt⟩ := merge hM hB hxy
    have pos : 0 < cc M (sw B x y) := by
      have : Nonempty (Fin N) := ⟨x⟩
      exact Fintype.card_pos_iff.2 ⟨(uni M (sw B x y)).connectedComponentMk x⟩
    have fwd := switch_le (σ := σ) hσ hM hB h yM ByM hm hN
    have rev : q * (A σ M (sw B x y)).card ≤ (A σ M B).card := by
      have h' : Sw (sw B x y) x (B x) := by
        refine ⟨dj.pm, hB.pm.1 x, fun e => ?_⟩
        rw [sw_x h] at e
        exact h.ne2 e.symm
      have := switch_le (σ := σ) hσ hM dj h' (hB.ne x) (by
        rw [sw_x h, sw_Bx h]; exact hB.ne y) hm hN
      rwa [sw_sw h] at this
    obtain ⟨i1, i2⟩ := ih _ dj (by omega)
    have le : cc M (sw B x y) - 1 + 1 ≤ cc M B - 1 := by omega
    have pw : q ^ (cc M B - 1) ≤ q ^ (cc M (sw B x y) - 1) * q := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one q0 q1 le
    have qk : 0 ≤ q ^ (cc M (sw B x y) - 1) := pow_nonneg q0 _
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right pw (Nat.cast_nonneg _)) ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left fwd qk).trans i1
    · refine le_trans (mul_le_mul_of_nonneg_right pw (Nat.cast_nonneg _)) ?_
      rw [mul_comm (q ^ _) q, mul_assoc]
      exact (mul_le_mul_of_nonneg_left i2 q0).trans rev

end
end CircularSchedules.Degrees
