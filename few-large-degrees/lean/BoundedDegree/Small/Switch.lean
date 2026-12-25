module

public import Mathlib

@[expose] public section

/-!
# Matchings in cells and the upper switching (section 4 of the article, Lemma V.1)

Half-edges form a finite type `H`; `X h` is the vertex of `h` and `γ h` its cell. A configuration is a fixed point
free involution of `H` preserving the cells. Every switching used here is a conjugation by a transposition.
-/

namespace BoundedDegree.Small

open Finset Equiv
open scoped Classical

noncomputable section

variable {H V Γ : Type*} [Fintype H] [DecidableEq H] {X : H → V} {γ : H → Γ}

/-- The configurations: perfect matchings of the half-edges inside the cells. -/
def conf (γ : H → Γ) : Finset (Perm H) :=
  univ.filter fun σ => (∀ h, σ (σ h) = h) ∧ (∀ h, σ h ≠ h) ∧ ∀ h, γ (σ h) = γ h

lemma mem_conf {σ : Perm H} :
    σ ∈ conf γ ↔ (∀ h, σ (σ h) = h) ∧ (∀ h, σ h ≠ h) ∧ ∀ h, γ (σ h) = γ h := by simp [conf]

/-- The pair `e` is matched by `σ`. -/
def Has (σ : Perm H) (e : Sym2 H) : Prop := ∀ a ∈ e, σ a ∈ e

/-- All the pairs of the event `B` are matched. -/
def Sat (σ : Perm H) (B : Finset (Sym2 H)) : Prop := ∀ e ∈ B, Has σ e

lemma has_iff {σ : Perm H} (hσ : σ ∈ conf γ) {a b : H} (hab : a ≠ b) : Has σ s(a, b) ↔ σ a = b := by
  obtain ⟨h1, h2, -⟩ := mem_conf.1 hσ
  constructor
  · intro h
    rcases Sym2.mem_iff.1 (h a (Sym2.mem_mk_left a b)) with h' | h'
    · exact absurd h' (h2 a)
    · exact h'
  · intro h c hc
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    · rw [h]; exact Sym2.mem_mk_right _ _
    · rw [← h, h1]; exact Sym2.mem_mk_left _ _

/-- A precise loop. -/
def IsLoop (X : H → V) (γ : H → Γ) (B : Finset (Sym2 H)) : Prop :=
  ∃ a b : H, a ≠ b ∧ X a = X b ∧ γ a = γ b ∧ B = {s(a, b)}

/-- A precise double edge. -/
def IsDouble (X : H → V) (γ : H → Γ) (B : Finset (Sym2 H)) : Prop :=
  ∃ a b c d : H, a ≠ c ∧ b ≠ d ∧ X a = X c ∧ X b = X d ∧ X a ≠ X b ∧ γ a = γ b ∧ γ c = γ d ∧
    B = {s(a, b), s(c, d)}

/-- The families of forbidden events which occur: only loops, or all loops and some double edges. -/
def Adm (X : H → V) (γ : H → Γ) (F : Finset (Finset (Sym2 H))) : Prop :=
  (∀ B ∈ F, IsLoop X γ B ∨ IsDouble X γ B) ∧ ((∀ B ∈ F, IsLoop X γ B) ∨ ∀ B, IsLoop X γ B → B ∈ F)

/-- The configurations avoiding the events of `F`. -/
def avoid (γ : H → Γ) (F : Finset (Finset (Sym2 H))) : Finset (Perm H) :=
  (conf γ).filter fun σ => ∀ B ∈ F, ¬ Sat σ B

lemma mem_avoid {σ : Perm H} {F : Finset (Finset (Sym2 H))} :
    σ ∈ avoid γ F ↔ σ ∈ conf γ ∧ ∀ B ∈ F, ¬ Sat σ B := mem_filter

/-- The number of half-edges of the cell `c`. -/
def cellCard (γ : H → Γ) (c : Γ) : ℕ := (univ.filter fun h => γ h = c).card

/-- The degrees of the vertices are at most `s`. -/
def DegLe (X : H → V) (s : ℕ) : Prop := ∀ v, (univ.filter fun h => X h = v).card ≤ s

/-! ## Conjugation by a transposition -/

/-- `τ σ τ` for the transposition `τ = (a b)`. -/
def conj (σ : Perm H) (a b : H) : Perm H := swap a b * σ * swap a b

lemma conj_apply (σ : Perm H) (a b h : H) : conj σ a b h = swap a b (σ (swap a b h)) := rfl

lemma conj_conj (σ : Perm H) (a b : H) : conj (conj σ a b) a b = σ := by
  ext h
  simp [conj_apply]

lemma cell_swap {a b : H} (h : γ a = γ b) (c : H) : γ (swap a b c) = γ c := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

lemma conj_mem_conf {σ : Perm H} (hσ : σ ∈ conf γ) {a b : H} (hab : γ a = γ b) : conj σ a b ∈ conf γ := by
  obtain ⟨h1, h2, h3⟩ := mem_conf.1 hσ
  refine mem_conf.2 ⟨fun h => ?_, fun h e => ?_, fun h => ?_⟩
  · simp [conj_apply, h1]
  · refine h2 (swap a b h) ?_
    rw [conj_apply] at e
    have := congrArg (swap a b) e
    rwa [swap_apply_self] at this
  · rw [conj_apply, cell_swap hab, h3, cell_swap hab]

/-- The switching `x y, u v → x u, y v`. -/
lemma switch_spec {σ : Perm H} (hσ : σ ∈ conf γ) {x y u v : H} (hxy : σ x = y) (huv : σ u = v)
    (h1 : x ≠ u) (h2 : x ≠ v) (h3 : y ≠ u) (h4 : y ≠ v) :
    conj σ y u x = u ∧ conj σ y u u = x ∧ conj σ y u y = v ∧ conj σ y u v = y ∧
      ∀ h, h ≠ x → h ≠ y → h ≠ u → h ≠ v → conj σ y u h = σ h := by
  obtain ⟨i1, i2, -⟩ := mem_conf.1 hσ
  have hyx : σ y = x := by rw [← hxy, i1]
  have hvu : σ v = u := by rw [← huv, i1]
  have hxy' : x ≠ y := fun e => i2 x (hxy.trans e.symm)
  have huv' : u ≠ v := fun e => i2 u (huv.trans e.symm)
  refine ⟨?_, ?_, ?_, ?_, fun h a b c d => ?_⟩
  · rw [conj_apply, swap_apply_of_ne_of_ne hxy' h1, hxy, swap_apply_left]
  · rw [conj_apply, swap_apply_right, hyx, swap_apply_of_ne_of_ne hxy' h1]
  · rw [conj_apply, swap_apply_left, huv, swap_apply_of_ne_of_ne h4.symm huv'.symm]
  · rw [conj_apply, swap_apply_of_ne_of_ne h4.symm huv'.symm, hvu, swap_apply_right]
  · rw [conj_apply, swap_apply_of_ne_of_ne b c]
    have e1 : σ h ≠ y := fun e => a (by rw [← i1 h, e, hyx])
    have e2 : σ h ≠ u := fun e => d (by rw [← i1 h, e, huv])
    rw [swap_apply_of_ne_of_ne e1 e2]

/-! ## The upper switching -/

/-- The half-edges at the vertices of `S`. -/
def atV (X : H → V) (S : Finset V) : Finset H := univ.filter fun h => X h ∈ S

lemma card_atV_le {s : ℕ} (hs : DegLe X s) (S : Finset V) : (atV X S).card ≤ S.card * s := by
  have : atV X S = S.biUnion fun v => univ.filter fun h => X h = v := by
    ext h
    simp [atV]
  rw [this]
  exact card_biUnion_le.trans ((sum_le_sum fun v _ => hs v).trans (by simp))

/-- The neighbours of `v` in the multigraph of `σ`. -/
def nbr (X : H → V) (σ : Perm H) (v : V) : Finset V := (univ.filter fun h => X h = v).image fun h => X (σ h)

lemma card_nbr_le {s : ℕ} (hs : DegLe X s) (σ : Perm H) (v : V) : (nbr X σ v).card ≤ s :=
  card_image_le.trans (hs v)

lemma mem_nbr {σ : Perm H} {h : H} : X (σ h) ∈ nbr X σ (X h) :=
  mem_image.2 ⟨h, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

/-- The half-edges of a list of pairs. -/
def ends (L : List (H × H)) : Finset H := (L.map Prod.fst).toFinset ∪ (L.map Prod.snd).toFinset

lemma card_ends_le (L : List (H × H)) : (ends L).card ≤ 2 * L.length := by
  refine (card_union_le _ _).trans ?_
  have h1 := List.toFinset_card_le (L.map Prod.fst)
  have h2 := List.toFinset_card_le (L.map Prod.snd)
  rw [List.length_map] at h1 h2
  omega

lemma fst_mem_ends {L : List (H × H)} {p : H × H} (hp : p ∈ L) : p.1 ∈ ends L :=
  mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hp))

lemma snd_mem_ends {L : List (H × H)} {p : H × H} (hp : p ∈ L) : p.2 ∈ ends L :=
  mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hp))

/-- The configurations of `E = avoid γ F` containing the pairs of `L`. -/
def withPairs (γ : H → Γ) (F : Finset (Finset (Sym2 H))) (L : List (H × H)) : Finset (Perm H) :=
  (avoid γ F).filter fun σ => ∀ p ∈ L, σ p.1 = p.2

lemma mem_withPairs {σ : Perm H} {F : Finset (Finset (Sym2 H))} {L : List (H × H)} :
    σ ∈ withPairs γ F L ↔ σ ∈ avoid γ F ∧ ∀ p ∈ L, σ p.1 = p.2 := mem_filter

/-- Admissibility of the switched configuration. -/
lemma switch_mem_avoid {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F) {σ : Perm H} (hσ : σ ∈ avoid γ F)
    {x y u v : H} (hxy : σ x = y) (huv : σ u = v) (hγxy : γ x = γ y) (hγu : γ x = γ u)
    (hu1 : X u ≠ X x) (hu2 : X u ≠ X y) (hv1 : X v ≠ X x) (hv2 : X v ≠ X y)
    (hux : X u ∉ nbr X σ (X x)) (hvy : X v ∉ nbr X σ (X y)) :
    conj σ y u ∈ avoid γ F := by
  rw [mem_avoid] at hσ ⊢
  obtain ⟨hc, hav⟩ := hσ
  obtain ⟨i1, i2, i3⟩ := mem_conf.1 hc
  have hγyu : γ y = γ u := hγxy.symm.trans hγu
  have h1 : x ≠ u := fun e => hu1 (by rw [e])
  have h2 : x ≠ v := fun e => hv1 (by rw [e])
  have h3 : y ≠ u := fun e => hu2 (by rw [e])
  have h4 : y ≠ v := fun e => hv2 (by rw [e])
  obtain ⟨s1, s2, s3, s4, s5⟩ := switch_spec hc hxy huv h1 h2 h3 h4
  have hc' := conj_mem_conf hc hγyu
  refine ⟨hc', fun B hB hsat => ?_⟩
  set σ' := conj σ y u with hσ'
  rcases hF.1 B hB with ⟨a, b, hab, hXab, hγab, rfl⟩ | ⟨a, b, c, d, hac, hbd, hXac, hXbd, hXne, hγab, hγcd, rfl⟩
  · have h := (has_iff hc' hab).1 (hsat _ (mem_singleton_self _))
    have key : a ≠ x ∧ a ≠ y ∧ a ≠ u ∧ a ≠ v := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · rw [s1] at h; exact hu1 (by rw [h, hXab])
      · rw [s3] at h; exact hv2 (by rw [h, hXab])
      · rw [s2] at h; exact hu1 (by rw [hXab, ← h])
      · rw [s4] at h; exact hv2 (by rw [hXab, ← h])
    refine hav _ hB fun e he => ?_
    rw [mem_singleton] at he
    subst he
    refine (has_iff hc hab).2 ?_
    rw [← s5 a key.1 key.2.1 key.2.2.1 key.2.2.2]; exact h
  · -- the double edge case: `F` then contains all the loops, so `x` and `y` are at different vertices
    have hall : ∀ B, IsLoop X γ B → B ∈ F := by
      rcases hF.2 with hl | hl
      · exfalso
        obtain ⟨a', b', hab', -, -, e⟩ := hl _ hB
        have h1' : s(a, b) ∈ ({s(a', b')} : Finset (Sym2 H)) := e ▸ mem_insert_self _ _
        have h2' : s(c, d) ∈ ({s(a', b')} : Finset (Sym2 H)) :=
          e ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_singleton] at h1' h2'
        rcases Sym2.eq_iff.1 (h1'.trans h2'.symm) with ⟨h, -⟩ | ⟨-, h⟩
        · exact hac h
        · exact hXne (by rw [h, ← hXac])
      · exact hl
    have hXxy : X x ≠ X y := by
      intro e
      have hne : x ≠ y := fun h => i2 x (hxy.trans h.symm)
      refine hav _ (hall _ ⟨x, y, hne, e, hγxy, rfl⟩) fun p hp => ?_
      rw [mem_singleton] at hp
      subst hp
      exact (has_iff hc hne).2 hxy
    have hab : a ≠ b := fun h => hXne (by rw [h])
    have hcd : c ≠ d := fun h => hXne (by rw [hXac, hXbd, h])
    have hab' : σ' a = b := (has_iff hc' hab).1 (hsat _ (mem_insert_self _ _))
    have hcd' : σ' c = d := (has_iff hc' hcd).1 (hsat _ (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨j1, -, -⟩ := mem_conf.1 hc'
    -- the first half-edge of a pair of a double edge of `σ'` is not a switched one
    have old : ∀ p q p' q' : H, σ' p = q → σ' p' = q' → p ≠ p' → X p = X p' → X q = X q' →
        p ≠ x ∧ p ≠ y ∧ p ≠ u ∧ p ≠ v := by
      intro p q p' q' h h' hne hX hY
      have keep : ∀ w w' : H, σ' w = w' → w ≠ x → w ≠ y → w ≠ u → w ≠ v → σ w = w' :=
        fun w w' e n1 n2 n3 n4 => by rw [← s5 w n1 n2 n3 n4]; exact e
      have mem1 : ∀ w w' : H, σ w = w' → X w' ∈ nbr X σ (X w) := fun w w' e => e ▸ mem_nbr
      have mem2 : ∀ w w' : H, σ w = w' → X w ∈ nbr X σ (X w') := fun w w' e => by
        have := mem1 w' w (by rw [← e, i1])
        exact this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst p
      · rw [s1] at h; subst h
        have n : p' ≠ x ∧ p' ≠ y ∧ p' ≠ u ∧ p' ≠ v :=
          ⟨hne.symm, fun e => hXxy (by rw [hX, e]), fun e => hu1 (by rw [← e, hX]),
            fun e => hv1 (by rw [← e, hX])⟩
        have := mem1 p' q' (keep p' q' h' n.1 n.2.1 n.2.2.1 n.2.2.2)
        rw [← hX, ← hY] at this
        exact hux this
      · rw [s3] at h; subst h
        have n : p' ≠ x ∧ p' ≠ y ∧ p' ≠ u ∧ p' ≠ v :=
          ⟨fun e => hXxy (by rw [hX, e]), hne.symm, fun e => hu2 (by rw [← e, hX]),
            fun e => hv2 (by rw [← e, hX])⟩
        have := mem1 p' q' (keep p' q' h' n.1 n.2.1 n.2.2.1 n.2.2.2)
        rw [← hX, ← hY] at this
        exact hvy this
      · rw [s2] at h; subst h
        have n : p' ≠ x ∧ p' ≠ y ∧ p' ≠ u ∧ p' ≠ v := by
          refine ⟨fun e => hu1 (by rw [hX, e]), fun e => hu2 (by rw [hX, e]), hne.symm, fun e => ?_⟩
          rw [e, s4] at h'
          exact hXxy (by rw [hY, ← h'])
        have := mem2 p' q' (keep p' q' h' n.1 n.2.1 n.2.2.1 n.2.2.2)
        rw [← hX, ← hY] at this
        exact hux this
      · rw [s4] at h; subst h
        have n : p' ≠ x ∧ p' ≠ y ∧ p' ≠ u ∧ p' ≠ v := by
          refine ⟨fun e => hv1 (by rw [hX, e]), fun e => hv2 (by rw [hX, e]), fun e => ?_, hne.symm⟩
          rw [e, s2] at h'
          exact hXxy (by rw [hY, ← h'])
        have := mem2 p' q' (keep p' q' h' n.1 n.2.1 n.2.2.1 n.2.2.2)
        rw [← hX, ← hY] at this
        exact hvy this
    have na := old a b c d hab' hcd' hac hXac hXbd
    have nc := old c d a b hcd' hab' hac.symm hXac.symm hXbd.symm
    refine hav _ hB fun e he => ?_
    rcases mem_insert.1 he with rfl | he
    · exact (has_iff hc hab).2 (by rw [← s5 a na.1 na.2.1 na.2.2.1 na.2.2.2]; exact hab')
    · rw [mem_singleton] at he
      subst he
      exact (has_iff hc hcd).2 (by rw [← s5 c nc.1 nc.2.1 nc.2.2.1 nc.2.2.2]; exact hcd')

/-- **Lemma V.1**, one step: one more prescribed pair costs a factor `1 / (M - 14 s²)`. -/
theorem upper_step {s : ℕ} (hs1 : 1 ≤ s) (hs : DegLe X s) {F : Finset (Finset (Sym2 H))} (hF : Adm X γ F)
    (x y : H) (L : List (H × H)) (hL : L.length ≤ 2) (hγxy : γ x = γ y)
    (hd : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y) :
    ((cellCard γ (γ x) : ℝ) - 14 * s ^ 2) * (withPairs γ F ((x, y) :: L)).card
      ≤ (withPairs γ F L).card := by
  set A := withPairs γ F ((x, y) :: L) with hA
  set Q := ends ((x, y) :: L) with hQ
  have hQ6 : Q.card ≤ 6 := by
    refine (card_ends_le _).trans ?_
    rw [List.length_cons]; omega
  set S : Perm H → Finset V := fun σ => {X x, X y} ∪ nbr X σ (X x) ∪ nbr X σ (X y) with hS
  set bad : Perm H → Finset H := fun σ => Q ∪ atV X (S σ) ∪ (atV X (S σ)).image σ.symm with hbad
  set U : Perm H → Finset H := fun σ => (univ.filter fun h => γ h = γ x) \ bad σ with hU
  have hbadcard : ∀ σ, (bad σ).card ≤ 14 * s ^ 2 := by
    intro σ
    have h1 : (S σ).card ≤ 2 + 2 * s := by
      refine (card_union_le _ _).trans ?_
      have a := card_union_le ({X x, X y} : Finset V) (nbr X σ (X x))
      have b : ({X x, X y} : Finset V).card ≤ 2 := card_le_two
      have c := card_nbr_le hs σ (X x)
      have d := card_nbr_le hs σ (X y)
      omega
    have h2 : (atV X (S σ)).card ≤ (2 + 2 * s) * s :=
      (card_atV_le hs _).trans (Nat.mul_le_mul_right _ h1)
    have h3 := card_image_le (s := atV X (S σ)) (f := σ.symm)
    have h4 := card_union_le (Q ∪ atV X (S σ)) ((atV X (S σ)).image σ.symm)
    have h5 := card_union_le Q (atV X (S σ))
    have h6 : 6 + 2 * ((2 + 2 * s) * s) ≤ 14 * s ^ 2 := by
      have : s ≤ s ^ 2 := by nlinarith
      have : 1 ≤ s ^ 2 := by nlinarith
      have e : 6 + 2 * ((2 + 2 * s) * s) = 4 * s ^ 2 + 4 * s + 6 := by ring
      omega
    change (Q ∪ atV X (S σ) ∪ (atV X (S σ)).image σ.symm).card ≤ _
    omega
  have hUcard : ∀ σ, (cellCard γ (γ x) : ℝ) - 14 * s ^ 2 ≤ (U σ).card := by
    intro σ
    have h := le_card_sdiff (bad σ) (univ.filter fun h => γ h = γ x)
    have h' := hbadcard σ
    have : cellCard γ (γ x) ≤ (U σ).card + 14 * s ^ 2 := by
      unfold cellCard
      simp only [hU]
      omega
    have : (cellCard γ (γ x) : ℝ) ≤ (U σ).card + 14 * s ^ 2 := by exact_mod_cast this
    linarith
  -- the switching is injective
  have key : (A.sigma U).card ≤ (withPairs γ F L).card := by
    have spec : ∀ q ∈ A.sigma U, conj q.1 y q.2 ∈ withPairs γ F L ∧ conj q.1 y q.2 x = q.2 := by
      rintro ⟨σ, u⟩ hq
      obtain ⟨hσ, hu⟩ := mem_sigma.1 hq
      obtain ⟨hav, hp⟩ := mem_withPairs.1 hσ
      have hc := (mem_avoid.1 hav).1
      obtain ⟨i1, -, i3⟩ := mem_conf.1 hc
      obtain ⟨hucell, hubad⟩ := mem_sdiff.1 hu
      rw [mem_filter] at hucell
      simp only [hbad, mem_union, not_or] at hubad
      obtain ⟨⟨huQ, huS⟩, huI⟩ := hubad
      have hxy : σ x = y := hp (x, y) List.mem_cons_self
      set v := σ u with hv
      have huS' : X u ∉ S σ := fun h => huS (mem_filter.2 ⟨mem_univ _, h⟩)
      have hvS : X v ∉ S σ := fun h => huI (mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, h⟩, by
        rw [Equiv.symm_apply_eq]⟩)
      simp only [hS, mem_union, mem_insert, mem_singleton, not_or] at huS' hvS
      obtain ⟨⟨⟨u1, u2⟩, u3⟩, -⟩ := huS'
      obtain ⟨⟨⟨v1, v2⟩, -⟩, v4⟩ := hvS
      have hγxu : γ x = γ u := hucell.2.symm
      have hmem := switch_mem_avoid hF hav hxy hv.symm hγxy hγxu u1 u2 v1 v2 u3 v4
      have n1 : x ≠ u := fun e => u1 (by rw [e])
      have n2 : x ≠ v := fun e => v1 (by rw [e])
      have n3 : y ≠ u := fun e => u2 (by rw [e])
      have n4 : y ≠ v := fun e => v2 (by rw [e])
      obtain ⟨s1, -, -, -, s5⟩ := switch_spec hc hxy hv.symm n1 n2 n3 n4
      refine ⟨mem_withPairs.2 ⟨hmem, fun p hpL => ?_⟩, s1⟩
      have hpQ1 : p.1 ∈ Q := fst_mem_ends (List.mem_cons_of_mem _ hpL)
      have hpQ2 : p.2 ∈ Q := snd_mem_ends (List.mem_cons_of_mem _ hpL)
      have hp' := hp p (List.mem_cons_of_mem _ hpL)
      obtain ⟨d1, d2, d3, d4⟩ := hd p hpL
      have d5 : p.1 ≠ u := fun e => huQ (e ▸ hpQ1)
      have d6 : p.1 ≠ v := fun e => huQ (by
        have : p.2 = u := by rw [← hp', e, hv, i1]
        exact this ▸ hpQ2)
      rw [s5 p.1 d1 d2 d5 d6]; exact hp'
    refine card_le_card_of_injOn (fun q => conj q.1 y q.2) (fun q hq => (spec q hq).1) (fun q hq q' hq' h => ?_)
    have h2 : q.2 = q'.2 := by
      have a := (spec q hq).2
      have b := (spec q' hq').2
      simp only at h
      rw [h, b] at a
      exact a.symm
    obtain ⟨σ, u⟩ := q
    obtain ⟨σ', u'⟩ := q'
    simp only at h h2 ⊢
    subst h2
    have := congrArg (fun τ => conj τ y u) h
    simp only [conj_conj] at this
    rw [this]
  rw [card_sigma] at key
  have : ((cellCard γ (γ x) : ℝ) - 14 * s ^ 2) * A.card ≤ ∑ σ ∈ A, ((U σ).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hUcard σ
  refine this.trans ?_
  exact_mod_cast key

end

end BoundedDegree.Small
