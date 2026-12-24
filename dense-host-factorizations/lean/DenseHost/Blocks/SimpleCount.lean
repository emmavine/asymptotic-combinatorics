module

public import DenseHost.Blocks.Switching

@[expose] public section

/-!
# Simplicity, part 3: how many switchings there are
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type} {G : SimpleGraph (Fin N)} {lab : Pl N k → κ}

/-! ## Elementary counts -/

/-- Tuples with one coordinate in a small set which depends on the others only. -/
lemma card_coord {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (S : Finset α) (m : Fin (n + 1))
    (Z : (Fin (n + 1) → α) → Finset α) (z : ℕ) (hZ : ∀ u v, (∀ i, i ≠ m → u i = v i) → Z u = Z v)
    (hz : ∀ u, (Z u).card ≤ z) (T : Finset (Fin (n + 1) → α)) (hT : ∀ u ∈ T, (∀ i, u i ∈ S) ∧ u m ∈ Z u) :
    T.card ≤ S.card ^ n * z := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · simp
  set x0 := u0 m with hx0
  set U : Finset (Fin (n + 1) → α) := Fintype.piFinset fun i => if i = m then {x0} else S with hU
  have cU : U.card = S.card ^ n := by
    rw [hU, Fintype.card_piFinset, ← prod_erase_mul univ _ (mem_univ m), if_pos rfl, card_singleton, mul_one,
      prod_congr rfl (g := fun _ => S.card) (fun i hi => by rw [if_neg (ne_of_mem_erase hi)]), prod_const,
      card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [← cU, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun u => Function.update u m x0) (t := U) ?_ z ?_
  · intro u hu
    rw [hU, Fintype.mem_piFinset]
    intro i
    by_cases hi : i = m
    · subst hi; simp
    · simp only [if_neg hi, Function.update_of_ne hi]; exact (hT u hu).1 i
  · intro w _
    refine (card_le_card_of_injOn (fun u => u m) (t := Z w) ?_ ?_).trans (hz w)
    · intro u hu
      rw [Finset.mem_coe, mem_filter] at hu
      have : Z u = Z w := hZ u w fun i hi => by rw [← hu.2, Function.update_of_ne hi]
      rw [Finset.mem_coe, ← this]
      exact (hT u hu.1).2
    · intro u hu v hv h
      rw [Finset.mem_coe, mem_filter] at hu hv
      funext i
      by_cases hi : i = m
      · rw [hi]; exact h
      · have := congrFun (hu.2.trans hv.2.symm) i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this

variable (N k) in
/-- The places of a vertex. -/
def onV (v : Fin N) : Finset (Pl N k) := univ.filter fun w => w.1 = v

lemma mem_onV {v : Fin N} {w : Pl N k} : w ∈ onV N k v ↔ w.1 = v := by simp [onV]

lemma card_onV (v : Fin N) : (onV N k v).card ≤ k := by
  have : onV N k v ⊆ (univ : Finset (Fin k)).image fun i => (v, i) := fun w hw => by
    rw [mem_onV] at hw
    exact mem_image.2 ⟨w.2, mem_univ _, by rw [← hw]⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

/-- Places whose vertex is that of `s` or whose partner's vertex is that of `s`. -/
def nearV (ω : Perm (Pl N k)) (v : Fin N) : Finset (Pl N k) := onV N k v ∪ (onV N k v).image ω

lemma card_nearV (ω : Perm (Pl N k)) (v : Fin N) : (nearV ω v).card ≤ 2 * k := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_onV (k := k) v
  have h2 := card_image_le (s := onV N k v) (f := ω)
  omega

lemma mem_nearV {ω : Perm (Pl N k)} (hω : ∀ a, ω (ω a) = a) {v : Fin N} {w : Pl N k}
    (h : w.1 = v ∨ (ω w).1 = v) : w ∈ nearV ω v := by
  rcases h with h | h
  · exact mem_union_left _ (mem_onV.2 h)
  · exact mem_union_right _ (mem_image.2 ⟨ω w, mem_onV.2 h, hω w⟩)

/-- The places joined to the vertex of `s` by a link. -/
def joined (ω : Perm (Pl N k)) (s : Pl N k) : Finset (Pl N k) := univ.filter fun w => Jn ω s w

lemma mem_joined {ω : Perm (Pl N k)} {s w : Pl N k} : w ∈ joined ω s ↔ Jn ω s w := by simp [joined]

lemma card_joined (ω : Perm (Pl N k)) (s : Pl N k) : (joined ω s).card ≤ k * k := by
  have : joined ω s ⊆ (onV N k s.1).biUnion fun w => onV N k (ω w).1 := by
    intro t ht
    obtain ⟨w, h1, h2⟩ := mem_joined.1 ht
    exact mem_biUnion.2 ⟨w, mem_onV.2 h1, mem_onV.2 h2.symm⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun w _ => card_onV (ω w).1).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_onV _)

lemma card_joinedW (ω : Perm (Pl N k)) (hω : ∀ a, ω (ω a) = a) (s : Pl N k) :
    (univ.filter fun w => Jn ω s (ω w)).card ≤ k * k := by
  refine (card_le_card_of_injOn ω (t := joined ω s) ?_ ω.injective.injOn).trans (card_joined ω s)
  intro w hw
  rw [Finset.mem_coe, mem_filter] at hw
  exact mem_joined.2 hw.2

/-! ## The forward switchings -/

variable (G lab) in
/-- The cell of a place. -/
def cellOf (x : Pl N k) : Finset (Pl N k) := univ.filter fun b => lab b = lab x

lemma card_cellOf (x : Pl N k) : (cellOf lab x).card = Ms lab x := rfl

lemma mem_cellOf {x b : Pl N k} : b ∈ cellOf lab x ↔ lab b = lab x := by simp [cellOf]

/-- The tuple of a forward switching. -/
def eF (ω : Perm (Pl N k)) (x y : Pl N k) (u : Fin 3 → Pl N k) : Fin 8 → Pl N k :=
  ![x, y, u 0, ω (u 0), u 1, ω (u 1), u 2, ω (u 2)]

/-- The pairs of indices which have to be on different vertices. -/
def bad8 : Finset (Fin 8 × Fin 8) :=
  univ.filter fun p => p.1 < p.2 ∧ 2 ≤ (p.2 : ℕ) ∧ p ≠ (2, 3) ∧ p ≠ (4, 5) ∧ p ≠ (6, 7)

lemma injective_of_pairs {e : Fin 8 → Pl N k} (h01 : (e 0).1 ≠ (e 1).1) (h23 : (e 2).1 ≠ (e 3).1)
    (h45 : (e 4).1 ≠ (e 5).1) (h67 : (e 6).1 ≠ (e 7).1) (h : ∀ p ∈ bad8, (e p.1).1 ≠ (e p.2).1) :
    Function.Injective fun i => (e i).1 := by
  have key : ∀ i j : Fin 8, i < j → (e i).1 ≠ (e j).1 := by
    intro i j hij
    by_cases hb : (i, j) ∈ bad8
    · exact h _ hb
    · have : ∀ i j : Fin 8, i < j → (i, j) ∉ bad8 →
          (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7) := by
        unfold bad8; decide
      rcases this i j hij hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h01, h23, h45, h67]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key i j h' hij
  · exact key j i h' hij.symm

/-- The paths of a forward switching: `x u₁`, `u₁' u₂`, `u₂' u₃`, `u₃' y`. -/
def pathsF (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) (x y : Pl N k) :
    Finset (Fin 3 → Pl N k) :=
  univ.filter fun u => LK G lab x (u 0) ∧ LK G lab (ω (u 0)) (u 1) ∧ LK G lab (ω (u 1)) (u 2) ∧
    LK G lab (ω (u 2)) y

lemma sum_fin3 {α : Type*} [Fintype α] (f : α → α → α → ℝ) :
    ∑ u : Fin 3 → α, f (u 0) (u 1) (u 2) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp [Fin.consEquiv, Fin.cons]
  rfl

lemma sum_fin2 {α : Type*} [Fintype α] (f : α → α → ℝ) :
    ∑ u : Fin 2 → α, f (u 0) (u 1) = ∑ a, ∑ b, f a b := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma card_pathsF (ω : Perm (Pl N k)) (x y : Pl N k) : ((pathsF G lab ω x y).card : ℝ) = P4 G lab ω x y := by
  unfold pathsF P4
  rw [← sum_fin3, ← sum_boole]
  refine sum_congr rfl fun u _ => ?_
  unfold Kl
  by_cases h1 : LK G lab x (u 0) <;> by_cases h2 : LK G lab (ω (u 0)) (u 1) <;>
    by_cases h3 : LK G lab (ω (u 1)) (u 2) <;> by_cases h4 : LK G lab (ω (u 2)) y <;> simp [h1, h2, h3, h4]

/-- The three coordinates of a path are in the cell of `x`. -/
lemma pathsF_cell {ω : Perm (Pl N k)} (hω : Om G lab ω) {x y : Pl N k} {u : Fin 3 → Pl N k}
    (h : u ∈ pathsF G lab ω x y) : ∀ i, u i ∈ cellOf lab x := by
  obtain ⟨-, h0, h1, h2, -⟩ := mem_filter.1 h
  have l : ∀ a, lab (ω a) = lab a := fun a => (hω.2 a).1.symm
  have c0 : lab (u 0) = lab x := h0.1.symm
  have c1 : lab (u 1) = lab x := by rw [← h1.1, l, c0]
  have c2 : lab (u 2) = lab x := by rw [← h2.1, l, c1]
  intro i
  rw [mem_cellOf]
  fin_cases i
  exacts [c0, c1, c2]

lemma fw_lower {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {ω : Perm (Pl N k)} (hω : ω ∈ OmR G lab R)
    (hR : R.card ≤ 2) (hk : 1 ≤ k) (hx : ω x = y) :
    P4 G lab ω x y - 80 * (k : ℝ) ^ 2 * (Ms lab x : ℝ) ^ 2 ≤
      ((univ.filter fun e => Fw G lab R x y ω e).card : ℝ) := by
  have hO := (mem_OmR.1 hω).1
  have linked : ∀ a, a.1 ≠ (ω a).1 := fun a => (hO.2 a).2.ne
  have hxy : LK G lab x y := hx ▸ hO.2 x
  set S := cellOf lab x with hS
  set M := S.card with hM
  set P := pathsF G lab ω x y with hP
  -- the bad sets
  set B1 : Fin 8 × Fin 8 → Finset (Fin 3 → Pl N k) := fun p =>
    P.filter fun u => (eF ω x y u p.1).1 = (eF ω x y u p.2).1 with hB1
  set B2 : Fin 3 → Finset (Fin 3 → Pl N k) := fun m => P.filter fun u => u m ∈ Rp R with hB2
  set C0 := P.filter fun u => Jn ω x (u 0) with hC0
  set C1 := P.filter fun u => Jn ω (ω (u 0)) (u 1) with hC1
  set C2 := P.filter fun u => Jn ω (ω (u 1)) (u 2) with hC2
  set C3 := P.filter fun u => Jn ω y (ω (u 2)) with hC3
  set Bad := bad8.biUnion B1 ∪ univ.biUnion B2 ∪ (C0 ∪ C1 ∪ C2 ∪ C3) with hBad
  have coord : ∀ (B : Finset (Fin 3 → Pl N k)) (m : Fin 3) (Z : (Fin 3 → Pl N k) → Finset (Pl N k)) (z : ℕ),
      B ⊆ P → (∀ u v, (∀ i, i ≠ m → u i = v i) → Z u = Z v) → (∀ u, (Z u).card ≤ z) →
      (∀ u ∈ B, u m ∈ Z u) → B.card ≤ M ^ 2 * z := by
    intro B m Z z hsub h1 h2 h3
    exact card_coord S m Z z h1 h2 B fun u hu => ⟨pathsF_cell hO (hsub hu), h3 u hu⟩
  have b1 : ∀ p ∈ bad8, (B1 p).card ≤ M ^ 2 * (2 * k) := by
    rintro ⟨i, j⟩ hp
    have hp' : i < j ∧ 2 ≤ (j : ℕ) ∧ (i, j) ≠ (2, 3) ∧ (i, j) ≠ (4, 5) ∧ (i, j) ≠ (6, 7) :=
      (mem_filter.1 hp).2
    obtain ⟨m, hm, hmi⟩ : ∃ m : Fin 3, (∀ u : Fin 3 → Pl N k, eF ω x y u j = u m ∨ eF ω x y u j = ω (u m)) ∧
        (∀ u v : Fin 3 → Pl N k, (∀ t, t ≠ m → u t = v t) → eF ω x y u i = eF ω x y v i) := by
      have key : ∀ i j : Fin 8, i < j → 2 ≤ (j : ℕ) → (i, j) ≠ (2, 3) → (i, j) ≠ (4, 5) → (i, j) ≠ (6, 7) →
          (j : ℕ) < 4 ∧ (i : ℕ) < 2 ∨ (4 ≤ (j : ℕ) ∧ (j : ℕ) < 6 ∧ (i : ℕ) < 4) ∨ (6 ≤ (j : ℕ) ∧ (i : ℕ) < 6) := by
        decide
      have vals : ∀ u : Fin 3 → Pl N k, eF ω x y u 0 = x ∧ eF ω x y u 1 = y ∧ eF ω x y u 2 = u 0 ∧
          eF ω x y u 3 = ω (u 0) ∧ eF ω x y u 4 = u 1 ∧ eF ω x y u 5 = ω (u 1) ∧ eF ω x y u 6 = u 2 ∧
          eF ω x y u 7 = ω (u 2) := fun u => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have dep : ∀ (m : Fin 3) (i : Fin 8), ((i : ℕ) < 2 ∨ ((i : ℕ) - 2) / 2 ≠ (m : ℕ)) →
          ∀ u v : Fin 3 → Pl N k, (∀ t, t ≠ m → u t = v t) → eF ω x y u i = eF ω x y v i := by
        intro m i hi u v huv
        have h0 : (0 : Fin 3) ≠ m → u 0 = v 0 := huv 0
        have h1 : (1 : Fin 3) ≠ m → u 1 = v 1 := huv 1
        have h2 : (2 : Fin 3) ≠ m → u 2 = v 2 := huv 2
        fin_cases i <;> fin_cases m <;> simp [eF] at hi h0 h1 h2 ⊢ <;> assumption
      have hk' := key i j hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2
      have hj := hp'.2.1
      have j8 : (j : ℕ) < 8 := j.2
      rcases hk' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine ⟨0, fun u => ?_, dep 0 i (Or.inl h2)⟩
        have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · refine ⟨1, fun u => ?_, dep 1 i (by simp only [Fin.val_one]; omega)⟩
        have : j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · refine ⟨2, fun u => ?_, dep 2 i (by simp only [Fin.val_two]; omega)⟩
        have : j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
    refine coord _ m (fun u => nearV ω (eF ω x y u i).1) (2 * k) (filter_subset _ _)
      (fun u v h => by simp only [hmi u v h]) (fun u => card_nearV _ _) fun u hu => ?_
    have he := (mem_filter.1 hu).2
    dsimp only at he
    refine mem_nearV hO.1 ?_
    rcases hm u with h | h
    · left; rw [h] at he; exact he.symm
    · right; rw [h] at he; exact he.symm
  have b2 : ∀ m : Fin 3, (B2 m).card ≤ M ^ 2 * 4 := by
    intro m
    refine coord _ m (fun _ => Rp R) 4 (filter_subset _ _) (fun _ _ _ => rfl)
      (fun _ => (Rp_card R).trans (by omega)) fun u hu => (mem_filter.1 hu).2
  have c0 : C0.card ≤ M ^ 2 * (k * k) :=
    coord _ 0 (fun _ => joined ω x) _ (filter_subset _ _) (fun _ _ _ => rfl) (fun _ => card_joined _ _)
      fun u hu => mem_joined.2 (mem_filter.1 hu).2
  have c1 : C1.card ≤ M ^ 2 * (k * k) :=
    coord _ 1 (fun u => joined ω (ω (u 0))) _ (filter_subset _ _)
      (fun u v h => by simp only [h 0 (by decide)]) (fun _ => card_joined _ _)
      fun u hu => mem_joined.2 (mem_filter.1 hu).2
  have c2 : C2.card ≤ M ^ 2 * (k * k) :=
    coord _ 2 (fun u => joined ω (ω (u 1))) _ (filter_subset _ _)
      (fun u v h => by simp only [h 1 (by decide)]) (fun _ => card_joined _ _)
      fun u hu => mem_joined.2 (mem_filter.1 hu).2
  have c3 : C3.card ≤ M ^ 2 * (k * k) :=
    coord _ 2 (fun _ => univ.filter fun w => Jn ω y (ω w)) _ (filter_subset _ _) (fun _ _ _ => rfl)
      (fun _ => card_joinedW ω hO.1 y) fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
  have badcard : Bad.card ≤ 80 * k ^ 2 * M ^ 2 := by
    have h1 : (bad8.biUnion B1).card ≤ 25 * (M ^ 2 * (2 * k)) := by
      refine card_biUnion_le.trans ((sum_le_sum b1).trans ?_)
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold bad8; decide)
    have h2 : (univ.biUnion B2).card ≤ 3 * (M ^ 2 * 4) := by
      refine card_biUnion_le.trans ((sum_le_sum fun m _ => b2 m).trans ?_)
      simp
    have h3 : (C0 ∪ C1 ∪ C2 ∪ C3).card ≤ 4 * (M ^ 2 * (k * k)) := by
      have := card_union_le (C0 ∪ C1 ∪ C2) C3
      have := card_union_le (C0 ∪ C1) C2
      have := card_union_le C0 C1
      omega
    have tot : Bad.card ≤ 25 * (M ^ 2 * (2 * k)) + 3 * (M ^ 2 * 4) + 4 * (M ^ 2 * (k * k)) := by
      have := card_union_le (bad8.biUnion B1 ∪ univ.biUnion B2) (C0 ∪ C1 ∪ C2 ∪ C3)
      have := card_union_le (bad8.biUnion B1) (univ.biUnion B2)
      rw [hBad]
      omega
    have kk : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
    have k1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    have e1 : 25 * (M ^ 2 * (2 * k)) ≤ 50 * k ^ 2 * M ^ 2 := by
      have := Nat.mul_le_mul_left (50 * M ^ 2) kk
      linarith
    have e2 : 3 * (M ^ 2 * 4) ≤ 12 * k ^ 2 * M ^ 2 := by
      have := Nat.mul_le_mul_left (12 * M ^ 2) k1
      linarith
    have e3 : 4 * (M ^ 2 * (k * k)) = 4 * k ^ 2 * M ^ 2 := by ring
    have e4 : 80 * k ^ 2 * M ^ 2 = 50 * k ^ 2 * M ^ 2 + 12 * k ^ 2 * M ^ 2 + 4 * k ^ 2 * M ^ 2 + 14 * k ^ 2 * M ^ 2 := by
      ring
    omega
  -- the good paths are switchings
  have good : (P \ Bad).card ≤ (univ.filter fun e => Fw G lab R x y ω e).card := by
    refine card_le_card_of_injOn (eF ω x y) ?_ ?_
    · intro u hu
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hu)
      have hu' : LK G lab x (u 0) ∧ LK G lab (ω (u 0)) (u 1) ∧ LK G lab (ω (u 1)) (u 2) ∧ LK G lab (ω (u 2)) y :=
        (mem_filter.1 hu).2
      rw [hBad] at hn
      simp only [mem_union, not_or] at hn
      obtain ⟨⟨n1, n2⟩, ⟨⟨m0, m1⟩, m2⟩, m3⟩ := hn
      have hv : Function.Injective fun i => (eF ω x y u i).1 := by
        refine injective_of_pairs hxy.2.ne (linked (u 0)) (linked (u 1)) (linked (u 2)) fun p hp h => ?_
        exact n1 (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hu, h⟩⟩)
      have nR : ∀ m, u m ∉ Rp R := fun m h => n2 (mem_biUnion.2 ⟨m, mem_univ _, mem_filter.2 ⟨hu, h⟩⟩)
      have nR' : ∀ m, ω (u m) ∉ Rp R := fun m => Rp_notin hω (nR m)
      have j0 : ¬ Jn ω x (u 0) := fun h => m0 (mem_filter.2 ⟨hu, h⟩)
      have j1 : ¬ Jn ω (ω (u 0)) (u 1) := fun h => m1 (mem_filter.2 ⟨hu, h⟩)
      have j2 : ¬ Jn ω (ω (u 1)) (u 2) := fun h => m2 (mem_filter.2 ⟨hu, h⟩)
      have j3 : ¬ Jn ω y (ω (u 2)) := fun h => m3 (mem_filter.2 ⟨hu, h⟩)
      refine mem_filter.2 ⟨mem_univ _, rfl, rfl, hv, fun i => ?_, fun i hi => ?_, fun i => ?_, fun i => ?_⟩
      · have hy : ω y = x := by rw [← hx, hO.1]
        fin_cases i
        exacts [hx, hy, rfl, hO.1 _, rfl, hO.1 _, rfl, hO.1 _]
      · fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        exacts [nR 0, nR' 0, nR 1, nR' 1, nR 2, nR' 2]
      · fin_cases i
        exacts [hu'.1, LK_symm hu'.2.2.2, LK_symm hu'.1, hu'.2.1, LK_symm hu'.2.1, hu'.2.2.1,
          LK_symm hu'.2.2.1, hu'.2.2.2]
      · fin_cases i
        exacts [j0, fun h => j3 h, fun h => j0 (Jn_symm hO.1 h), j1, fun h => j1 (Jn_symm hO.1 h), j2,
          fun h => j2 (Jn_symm hO.1 h), fun h => j3 (Jn_symm hO.1 h)]
    · intro u _ v _ h
      funext i
      fin_cases i
      exacts [congrFun h 2, congrFun h 4, congrFun h 6]
  have : P.card ≤ (univ.filter fun e => Fw G lab R x y ω e).card + 80 * k ^ 2 * M ^ 2 := by
    have := card_le_card_sdiff_add_card (s := P) (t := Bad)
    omega
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this
  rw [card_pathsF] at this
  have e : (Ms lab x : ℝ) = M := rfl
  rw [e]
  linarith

/-! ## The reverse switchings -/

def eR (ω : Perm (Pl N k)) (x y : Pl N k) (w : Fin 2 → Pl N k) : Fin 8 → Pl N k :=
  ![x, y, ω x, w 0, ω (w 0), w 1, ω (w 1), ω y]

def pathsR (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) (x y : Pl N k) :
    Finset (Fin 2 → Pl N k) :=
  univ.filter fun w => LK G lab (ω x) (w 0) ∧ LK G lab (ω (w 0)) (w 1) ∧ LK G lab (ω (w 1)) (ω y)

lemma card_pathsR (ω : Perm (Pl N k)) (x y : Pl N k) :
    ((pathsR G lab ω x y).card : ℝ) = P3 G lab ω (ω x) (ω y) := by
  unfold pathsR P3
  rw [← sum_fin2, ← sum_boole]
  refine sum_congr rfl fun w _ => ?_
  unfold Kl
  by_cases h1 : LK G lab (ω x) (w 0) <;> by_cases h2 : LK G lab (ω (w 0)) (w 1) <;>
    by_cases h3 : LK G lab (ω (w 1)) (ω y) <;> simp [h1, h2, h3]

/-- A matching from which a reverse switching can start. -/
structure Base (R : Finset (Pl N k × Pl N k)) (x y : Pl N k) (ω : Perm (Pl N k)) : Prop where
  v1 : (ω x).1 ≠ y.1
  v2 : (ω y).1 ≠ x.1
  v3 : (ω x).1 ≠ (ω y).1
  free : ∀ w : Pl N k, w.1 = x.1 → (ω w).1 = y.1 → w ∈ Rp R

def grp : Fin 8 → Option (Fin 2) := ![none, none, none, some 0, some 0, some 1, some 1, none]

def bad8R : Finset (Fin 8 × Fin 8) := bad8.filter fun p => grp p.1 ≠ grp p.2

lemma bw_lower {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {ω : Perm (Pl N k)} (hω : ω ∈ OmR G lab R)
    (hR : R.card ≤ 2) (hk : 1 ≤ k) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (hxy : LK G lab x y) (hb : Base R x y ω) :
    P3 G lab ω (ω x) (ω y) - 80 * (k : ℝ) ^ 2 * (Ms lab x : ℝ) ≤
      ((univ.filter fun e => Bw G lab R x y ω e).card : ℝ) := by
  have hO := (mem_OmR.1 hω).1
  have linked : ∀ a, a.1 ≠ (ω a).1 := fun a => (hO.2 a).2.ne
  have l : ∀ a, lab (ω a) = lab a := fun a => (hO.2 a).1.symm
  set S := cellOf lab x with hS
  set M := S.card with hM
  set P := pathsR G lab ω x y with hP
  have cell : ∀ w ∈ P, ∀ i, w i ∈ S := by
    intro w hw
    obtain ⟨-, h0, h1, -⟩ := mem_filter.1 hw
    have c0 : lab (w 0) = lab x := by rw [← h0.1, l]
    have c1 : lab (w 1) = lab x := by rw [← h1.1, l, c0]
    intro i
    rw [hS, mem_cellOf]
    fin_cases i
    exacts [c0, c1]
  set B1 : Fin 8 × Fin 8 → Finset (Fin 2 → Pl N k) := fun p =>
    P.filter fun w => (eR ω x y w p.1).1 = (eR ω x y w p.2).1 with hB1
  set B2 : Fin 2 → Finset (Fin 2 → Pl N k) := fun m => P.filter fun w => w m ∈ Rp R with hB2
  set C1 := P.filter fun w => Jn ω (ω x) (w 0) with hC1
  set C2 := P.filter fun w => Jn ω (ω (w 0)) (w 1) with hC2
  set C3 := P.filter fun w => Jn ω (ω y) (ω (w 1)) with hC3
  set Bad := bad8R.biUnion B1 ∪ univ.biUnion B2 ∪ (C1 ∪ C2 ∪ C3) with hBad
  have coord : ∀ (B : Finset (Fin 2 → Pl N k)) (m : Fin 2) (Z : (Fin 2 → Pl N k) → Finset (Pl N k)) (z : ℕ),
      B ⊆ P → (∀ u v, (∀ i, i ≠ m → u i = v i) → Z u = Z v) → (∀ u, (Z u).card ≤ z) →
      (∀ u ∈ B, u m ∈ Z u) → B.card ≤ M * z := by
    intro B m Z z hsub h1 h2 h3
    have := card_coord S m Z z h1 h2 B fun u hu => ⟨cell u (hsub hu), h3 u hu⟩
    rwa [pow_one] at this
  have b1 : ∀ p ∈ bad8R, (B1 p).card ≤ M * (2 * k) := by
    rintro ⟨i, j⟩ hp
    have hg : grp i ≠ grp j := (mem_filter.1 hp).2
    have vals : ∀ (m : Fin 2) (a : Fin 8), grp a = some m →
        ∀ w : Fin 2 → Pl N k, eR ω x y w a = w m ∨ eR ω x y w a = ω (w m) := by
      intro m a ha w
      fin_cases a <;> fin_cases m <;> simp [grp, eR] at ha ⊢
    have dep : ∀ (m : Fin 2) (b : Fin 8), grp b ≠ some m →
        ∀ u v : Fin 2 → Pl N k, (∀ t, t ≠ m → u t = v t) → eR ω x y u b = eR ω x y v b := by
      intro m b hb' u v huv
      have h0 : (0 : Fin 2) ≠ m → u 0 = v 0 := huv 0
      have h1 : (1 : Fin 2) ≠ m → u 1 = v 1 := huv 1
      fin_cases b <;> fin_cases m <;> simp [grp, eR] at hb' h0 h1 ⊢ <;> simp [*]
    obtain ⟨m, a, b, ha, hb', hab⟩ : ∃ (m : Fin 2) (a b : Fin 8), grp a = some m ∧ grp b ≠ some m ∧
        (a = i ∧ b = j ∨ a = j ∧ b = i) := by
      cases hi : grp i with
      | some m => exact ⟨m, i, j, hi, by rw [← hi]; exact hg.symm, Or.inl ⟨rfl, rfl⟩⟩
      | none =>
        cases hj : grp j with
        | some m => exact ⟨m, j, i, hj, by rw [hi]; simp, Or.inr ⟨rfl, rfl⟩⟩
        | none => exact absurd (hi.trans hj.symm) hg
    refine coord _ m (fun w => nearV ω (eR ω x y w b).1) (2 * k) (filter_subset _ _)
      (fun u v h => by simp only [dep m b hb' u v h]) (fun u => card_nearV _ _) fun w hw => ?_
    have he := (mem_filter.1 hw).2
    dsimp only at he
    have he' : (eR ω x y w a).1 = (eR ω x y w b).1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [he, he.symm]
    refine mem_nearV hO.1 ?_
    rcases vals m a ha w with h | h
    · left; rwa [h] at he'
    · right; rwa [h] at he'
  have b2 : ∀ m : Fin 2, (B2 m).card ≤ M * 4 := fun m =>
    coord _ m (fun _ => Rp R) 4 (filter_subset _ _) (fun _ _ _ => rfl)
      (fun _ => (Rp_card R).trans (by omega)) fun w hw => (mem_filter.1 hw).2
  have c1 : C1.card ≤ M * (k * k) :=
    coord _ 0 (fun _ => joined ω (ω x)) _ (filter_subset _ _) (fun _ _ _ => rfl) (fun _ => card_joined _ _)
      fun w hw => mem_joined.2 (mem_filter.1 hw).2
  have c2 : C2.card ≤ M * (k * k) :=
    coord _ 1 (fun w => joined ω (ω (w 0))) _ (filter_subset _ _)
      (fun u v h => by simp only [h 0 (by decide)]) (fun _ => card_joined _ _)
      fun w hw => mem_joined.2 (mem_filter.1 hw).2
  have c3 : C3.card ≤ M * (k * k) :=
    coord _ 1 (fun _ => univ.filter fun w => Jn ω (ω y) (ω w)) _ (filter_subset _ _) (fun _ _ _ => rfl)
      (fun _ => card_joinedW ω hO.1 _) fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩
  have badcard : Bad.card ≤ 80 * k ^ 2 * M := by
    have h1 : (bad8R.biUnion B1).card ≤ 25 * (M * (2 * k)) := by
      refine card_biUnion_le.trans ((sum_le_sum b1).trans ?_)
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold bad8R bad8; decide)
    have h2 : (univ.biUnion B2).card ≤ 2 * (M * 4) := by
      refine card_biUnion_le.trans ((sum_le_sum fun m _ => b2 m).trans ?_)
      simp
    have tot : Bad.card ≤ 25 * (M * (2 * k)) + 2 * (M * 4) + 3 * (M * (k * k)) := by
      have := card_union_le (bad8R.biUnion B1 ∪ univ.biUnion B2) (C1 ∪ C2 ∪ C3)
      have := card_union_le (bad8R.biUnion B1) (univ.biUnion B2)
      have := card_union_le (C1 ∪ C2) C3
      have := card_union_le C1 C2
      rw [hBad]
      omega
    have kk : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
    have k1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    have e1 : 25 * (M * (2 * k)) ≤ 50 * k ^ 2 * M := by
      have := Nat.mul_le_mul_left (50 * M) kk
      linarith
    have e2 : 2 * (M * 4) ≤ 8 * k ^ 2 * M := by
      have := Nat.mul_le_mul_left (8 * M) k1
      linarith
    have e3 : 3 * (M * (k * k)) = 3 * k ^ 2 * M := by ring
    have e4 : 80 * k ^ 2 * M = 50 * k ^ 2 * M + 8 * k ^ 2 * M + 3 * k ^ 2 * M + 19 * k ^ 2 * M := by ring
    omega
  have good : (P \ Bad).card ≤ (univ.filter fun e => Bw G lab R x y ω e).card := by
    refine card_le_card_of_injOn (eR ω x y) ?_ ?_
    · intro w hw
      obtain ⟨hw, hn⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hw)
      have hw' : LK G lab (ω x) (w 0) ∧ LK G lab (ω (w 0)) (w 1) ∧ LK G lab (ω (w 1)) (ω y) := (mem_filter.1 hw).2
      rw [hBad] at hn
      simp only [mem_union, not_or] at hn
      obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩, m3⟩ := hn
      have hv : Function.Injective fun i => (eR ω x y w i).1 := by
        refine injective_of_pairs hxy.2.ne hw'.1.2.ne hw'.2.1.2.ne hw'.2.2.2.ne fun p hp h => ?_
        by_cases hg : grp p.1 = grp p.2
        · have key : ∀ q ∈ bad8, grp q.1 = grp q.2 → q = (0, 2) ∨ q = (1, 2) ∨ q = (0, 7) ∨ q = (1, 7) ∨
              q = (2, 7) ∨ q = (3, 4) ∨ q = (5, 6) := by unfold bad8 grp; decide
          rcases key p hp hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [linked x h, hb.v1 h.symm, hb.v2 h.symm, linked y h, hb.v3 h, linked (w 0) h, linked (w 1) h]
        · exact n1 (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hg⟩, mem_filter.2 ⟨hw, h⟩⟩)
      have nR : ∀ m, w m ∉ Rp R := fun m h => n2 (mem_biUnion.2 ⟨m, mem_univ _, mem_filter.2 ⟨hw, h⟩⟩)
      have nR' : ∀ m, ω (w m) ∉ Rp R := fun m => Rp_notin hω (nR m)
      have j1 : ¬ Jn ω (ω x) (w 0) := fun h => m1 (mem_filter.2 ⟨hw, h⟩)
      have j2 : ¬ Jn ω (ω (w 0)) (w 1) := fun h => m2 (mem_filter.2 ⟨hw, h⟩)
      have j3 : ¬ Jn ω (ω y) (ω (w 1)) := fun h => m3 (mem_filter.2 ⟨hw, h⟩)
      have xy' := hxy
      refine mem_filter.2 ⟨mem_univ _, rfl, rfl, hv, fun i => ?_, fun i hi => ?_, fun i => ?_, fun i hi => ?_,
        hb.free⟩
      · fin_cases i
        exacts [rfl, rfl, hO.1 _, rfl, hO.1 _, rfl, hO.1 _, hO.1 _]
      · fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        exacts [Rp_notin hω hx, nR 0, nR' 0, nR 1, nR' 1, Rp_notin hω hy]
      · fin_cases i
        exacts [hxy, LK_symm hxy, hw'.1, LK_symm hw'.1, hw'.2.1, LK_symm hw'.2.1, hw'.2.2, LK_symm hw'.2.2]
      · fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        exacts [j1, fun h => j1 (Jn_symm hO.1 h), j2, fun h => j2 (Jn_symm hO.1 h),
          fun h => j3 (Jn_symm hO.1 h), j3]
    · intro u _ v _ h
      funext i
      fin_cases i
      exacts [congrFun h 3, congrFun h 5]
  have : P.card ≤ (univ.filter fun e => Bw G lab R x y ω e).card + 80 * k ^ 2 * M := by
    have := card_le_card_sdiff_add_card (s := P) (t := Bad)
    omega
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this
  rw [card_pathsR] at this
  have e : (Ms lab x : ℝ) = M := rfl
  rw [e]
  linarith

/-! ## The number of paths per matching -/

lemma bw'_le {x y : Pl N k} {ω : Perm (Pl N k)} (hω : Om G lab ω) :
    ((univ.filter fun e => Bw' G lab x y ω e).card : ℝ) ≤ P3 G lab ω (ω x) (ω y) := by
  rw [← card_pathsR]
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun e => ![e 3, e 5]) ?_ ?_)
  · intro e he
    obtain ⟨e0, e1, -, hn, hl⟩ := (mem_filter.1 (Finset.mem_coe.1 he)).2
    have h2 : e 2 = ω x := by rw [← e0]; exact (hn 0).symm
    have h7 : e 7 = ω y := by rw [← e1]; exact (hn 1).symm
    have h4 : e 4 = ω (e 3) := (hn 3).symm
    have h6 : e 6 = ω (e 5) := (hn 5).symm
    have a : LK G lab (e 2) (e 3) := hl 2
    have b : LK G lab (e 4) (e 5) := hl 4
    have c : LK G lab (e 6) (e 7) := hl 6
    refine Finset.mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show LK G lab (ω x) (e 3) ∧ LK G lab (ω (e 3)) (e 5) ∧ LK G lab (ω (e 5)) (ω y)
    rw [← h2, ← h4, ← h6, ← h7]
    exact ⟨a, b, c⟩
  · have key : ∀ e : Fin 8 → Pl N k, Bw' G lab x y ω e → e = eR ω x y ![e 3, e 5] := by
      rintro e ⟨e0, e1, -, hn, -⟩
      funext i
      fin_cases i
      exacts [e0, e1, (hn 0).symm.trans (congrArg ω e0), rfl, (hn 3).symm, rfl, (hn 5).symm,
        (hn 1).symm.trans (congrArg ω e1)]
    intro e he e' he' h
    rw [key e (mem_filter.1 (Finset.mem_coe.1 he)).2, key e' (mem_filter.1 (Finset.mem_coe.1 he')).2]
    exact congrArg _ h

lemma fw'_le {x y : Pl N k} {ω : Perm (Pl N k)} :
    ((univ.filter fun e => Fw' G lab x y ω e).card : ℝ) ≤ P4 G lab ω x y := by
  rw [← card_pathsF]
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun e => ![e 2, e 4, e 6]) ?_ ?_)
  · intro e he
    obtain ⟨e0, e1, -, ho, hl⟩ := (mem_filter.1 (Finset.mem_coe.1 he)).2
    have h3 : e 3 = ω (e 2) := (ho 2).symm
    have h5 : e 5 = ω (e 4) := (ho 4).symm
    have h7 : e 7 = ω (e 6) := (ho 6).symm
    have a : LK G lab (e 0) (e 2) := hl 0
    have b : LK G lab (e 3) (e 4) := hl 3
    have c : LK G lab (e 5) (e 6) := hl 5
    have d : LK G lab (e 7) (e 1) := hl 7
    refine Finset.mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show LK G lab x (e 2) ∧ LK G lab (ω (e 2)) (e 4) ∧ LK G lab (ω (e 4)) (e 6) ∧ LK G lab (ω (e 6)) y
    rw [← h3, ← h5, ← h7, ← e0, ← e1]
    exact ⟨a, b, c, d⟩
  · have key : ∀ e : Fin 8 → Pl N k, Fw' G lab x y ω e → e = eF ω x y ![e 2, e 4, e 6] := by
      rintro e ⟨e0, e1, -, ho, -⟩
      funext i
      fin_cases i
      exacts [e0, e1, rfl, (ho 2).symm, rfl, (ho 4).symm, rfl, (ho 6).symm]
    intro e he e' he' h
    rw [key e (mem_filter.1 (Finset.mem_coe.1 he)).2, key e' (mem_filter.1 (Finset.mem_coe.1 he')).2]
    exact congrArg _ h

end

end DenseHost.Blocks
