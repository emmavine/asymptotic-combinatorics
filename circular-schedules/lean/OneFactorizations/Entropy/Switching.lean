module

public import OneFactorizations.Entropy.Counting

@[expose] public section

/-!
# Switchings: prescribed edges, and matchings avoiding a graph of bounded degree
-/

namespace OneFactorizations.Entropy

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N : ℕ} {I : Type*}

/-- Conjugation by the transposition `(a b)`. -/
def sw (a b : Fin N) (σ : Perm (Fin N)) : Perm (Fin N) := swap a b * σ * swap a b

theorem sw_apply (a b : Fin N) (σ : Perm (Fin N)) (x : Fin N) :
    sw a b σ x = swap a b (σ (swap a b x)) := rfl

theorem sw_sw (a b : Fin N) (σ : Perm (Fin N)) : sw a b (sw a b σ) = σ := by
  ext x; simp [sw_apply]

theorem isMatching_sw (a b : Fin N) {σ : Perm (Fin N)} (h : IsMatching σ) :
    IsMatching (sw a b σ) := by
  constructor
  · intro v hv
    have := congrArg (swap a b) hv
    rw [sw_apply, swap_apply_self] at this
    exact h.1 _ this
  · intro v
    simp [sw_apply, h.2]

/-! ## Prescribed disjoint edges -/

/-- The matchings containing the edges `p i — q i`, `i ∈ s`. -/
def pm (p q : I → Fin N) (s : Finset I) : Finset (Perm (Fin N)) :=
  (matchings N).filter fun σ => ∀ i ∈ s, σ (p i) = q i

theorem mem_pm {p q : I → Fin N} {s : Finset I} {σ : Perm (Fin N)} :
    σ ∈ pm p q s ↔ IsMatching σ ∧ ∀ i ∈ s, σ (p i) = q i := by
  simp [pm, mem_matchings]

theorem pm_step (p q : I → Fin N) (hinj : Function.Injective (Sum.elim p q)) (s : Finset I)
    (i : I) (hi : i ∉ s) :
    (pm p q (insert i s)).card * (N - (2 * s.card + 1)) ≤ (pm p q s).card := by
  have pp : ∀ {a b : I}, p a = p b → a = b := fun h =>
    Sum.inl_injective (hinj (a₁ := Sum.inl _) (a₂ := Sum.inl _) h)
  have qq : ∀ {a b : I}, q a = q b → a = b := fun h =>
    Sum.inr_injective (hinj (a₁ := Sum.inr _) (a₂ := Sum.inr _) h)
  have pq : ∀ a b : I, p a ≠ q b := fun a b h => by
    have := hinj (a₁ := Sum.inl a) (a₂ := Sum.inr b) h
    cases this
  set used : Finset (Fin N) := insert (p i) (s.image p ∪ s.image q) with hu
  have hused : used.card ≤ 2 * s.card + 1 := by
    refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le (s.image p) (s.image q)
    have h2 := card_image_le (s := s) (f := p)
    have h3 := card_image_le (s := s) (f := q)
    omega
  have hfree : N - (2 * s.card + 1) ≤ (univ \ used).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  refine le_trans (Nat.mul_le_mul_left _ hfree) ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => sw (q i) x.2 x.1) (fun x hx => ?_) (fun x hx y hy h => ?_)
  · rw [mem_coe, mem_product, mem_pm, mem_sdiff] at hx
    obtain ⟨⟨hm, hx1⟩, _, hw⟩ := hx
    rw [mem_coe, mem_pm]
    refine ⟨isMatching_sw _ _ hm, fun j hj => ?_⟩
    have hjs : j ≠ i := fun e => hi (e ▸ hj)
    have hwp : p j ≠ x.2 := fun e => hw (mem_insert_of_mem
      (mem_union_left _ (mem_image.2 ⟨j, hj, e⟩)))
    have hwq : q j ≠ x.2 := fun e => hw (mem_insert_of_mem
      (mem_union_right _ (mem_image.2 ⟨j, hj, e⟩)))
    rw [sw_apply, swap_apply_of_ne_of_ne (pq j i) hwp, hx1 j (mem_insert_of_mem hj),
      swap_apply_of_ne_of_ne (fun e => hjs (qq e)) hwq]
  · have key : ∀ z : Perm (Fin N) × Fin N, z ∈ pm p q (insert i s) ×ˢ (univ \ used) →
        sw (q i) z.2 z.1 (p i) = z.2 := by
      intro z hz
      rw [mem_product, mem_pm, mem_sdiff] at hz
      obtain ⟨⟨_, hz1⟩, _, hw⟩ := hz
      have hwp : p i ≠ z.2 := fun e => hw (e ▸ mem_insert_self _ _)
      rw [sw_apply, swap_apply_of_ne_of_ne (pq i i) hwp, hz1 i (mem_insert_self _ _),
        swap_apply_left]
    have h2 : x.2 = y.2 := by
      rw [← key x hx, ← key y hy]
      exact congrArg (fun σ : Perm (Fin N) => σ (p i)) h
    have h1 : sw (q i) x.2 x.1 = sw (q i) y.2 y.1 := h
    rw [← h2] at h1
    have h3 := congrArg (sw (q i) x.2) h1
    rw [sw_sw, sw_sw] at h3
    exact Prod.ext h3 h2

theorem pm_bound (p q : I → Fin N) (hinj : Function.Injective (Sum.elim p q)) (s : Finset I) :
    (pm p q s).card * ∏ k ∈ range s.card, (N - (2 * k + 1)) ≤ (matchings N).card := by
  induction s using Finset.induction with
  | empty => simp [pm]
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, prod_range_succ, mul_comm (∏ k ∈ range s.card, _),
      ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (pm_step p q hinj s i hi)) ih

theorem card_one_edge {v b : Fin N} (h : v ≠ b) :
    ((matchings N).filter fun σ => σ v = b).card * (N - 1) ≤ (matchings N).card := by
  have hinj : Function.Injective (Sum.elim (fun _ : Unit => v) fun _ : Unit => b) := by
    rintro (a | a) (c | c) e
    · rfl
    · exact absurd e h
    · exact absurd e h.symm
    · rfl
  have := pm_bound (fun _ : Unit => v) (fun _ => b) hinj univ
  simpa [pm] using this

/-! ## Matchings avoiding a graph of maximum degree `i` -/

/-- The vertices whose mate is forbidden. -/
def bad (B : Fin N → Finset (Fin N)) (σ : Perm (Fin N)) : Finset (Fin N) :=
  univ.filter fun v => σ v ∈ B v

/-- The matchings with at most `m` bad vertices. -/
def Tm (B : Fin N → Finset (Fin N)) (m : ℕ) : Finset (Perm (Fin N)) :=
  (matchings N).filter fun σ => (bad B σ).card ≤ m

variable {B : Fin N → Finset (Fin N)} {i : ℕ}

theorem level_bound (hsym : ∀ v w, w ∈ B v → v ∈ B w) (hdeg : ∀ v, (B v).card ≤ i) (m : ℕ) :
    ((matchings N).filter fun σ => (bad B σ).card = m + 1).card * ((m + 1) * (N - (2 * i + 2)))
      ≤ (Tm B m).card * (N * i) := by
  set S := (matchings N).filter fun σ => (bad B σ).card = m + 1 with hS
  set good : Perm (Fin N) → Fin N → Finset (Fin N) := fun σ u =>
    univ \ (insert u (insert (σ u) (B u ∪ (B (σ u)).image σ))) with hg
  set P := S.sigma fun σ => (bad B σ).sigma fun u => good σ u with hP
  set Q := Tm B m ×ˢ ((univ : Finset (Fin N)).sigma fun u => B u) with hQ
  have hgood : ∀ σ u, N - (2 * i + 2) ≤ (good σ u).card := by
    intro σ u
    simp only [hg]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h1 := card_insert_le u (insert (σ u) (B u ∪ (B (σ u)).image σ))
    have h2 := card_insert_le (σ u) (B u ∪ (B (σ u)).image σ)
    have h3 := card_union_le (B u) ((B (σ u)).image σ)
    have h4 := card_image_le (s := B (σ u)) (f := σ)
    have h5 := hdeg u
    have h6 := hdeg (σ u)
    omega
  have hPcard : S.card * ((m + 1) * (N - (2 * i + 2))) ≤ P.card := by
    rw [hP, card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun σ hσ => ?_
    rw [card_sigma, ← (mem_filter.1 hσ).2, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u _ => hgood σ u
  have hQcard : Q.card ≤ (Tm B m).card * (N * i) := by
    rw [hQ, card_product, card_sigma]
    refine Nat.mul_le_mul_left _ ((sum_le_sum fun u _ => hdeg u).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine hPcard.trans (le_trans ?_ hQcard)
  have key : ∀ z ∈ P, IsMatching z.1 ∧ (bad B z.1).card = m + 1 ∧ z.1 z.2.1 ∈ B z.2.1 ∧
      z.2.2 ≠ z.2.1 ∧ z.2.2 ≠ z.1 z.2.1 ∧ z.2.2 ∉ B z.2.1 ∧
      z.2.2 ∉ (B (z.1 z.2.1)).image z.1 := by
    intro z hz
    rw [hP, mem_sigma, mem_sigma] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    rw [hS, mem_filter, mem_matchings] at h1
    rw [bad, mem_filter] at h2
    simp only [hg, mem_sdiff, mem_univ, true_and, mem_insert, mem_union, not_or] at h3
    exact ⟨h1.1, h1.2, h2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  have hw : ∀ z ∈ P, sw (z.1 z.2.1) z.2.2 z.1 z.2.1 = z.2.2 := by
    intro z hz
    obtain ⟨hm, _, _, h4, _, _, _⟩ := key z hz
    rw [sw_apply, swap_apply_of_ne_of_ne (hm.1 z.2.1).symm h4.symm, swap_apply_left]
  refine card_le_card_of_injOn
    (fun z => (sw (z.1 z.2.1) z.2.2 z.1, ⟨z.2.1, z.1 z.2.1⟩)) (fun z hz => ?_)
    (fun x hx y hy h => ?_)
  · rw [mem_coe] at hz
    obtain ⟨hm, hc, hb, h4, h5, h6, h7⟩ := key z hz
    obtain ⟨σ, u, w⟩ := z
    dsimp only at hm hc hb h4 h5 h6 h7 ⊢
    rw [mem_coe, hQ, mem_product, mem_sigma]
    refine ⟨?_, mem_univ _, hb⟩
    rw [Tm, mem_filter, mem_matchings]
    refine ⟨isMatching_sw _ _ hm, ?_⟩
    set v := σ u with hv
    have hvu : v ≠ u := hm.1 u
    have hσv : σ v = u := hm.2 u
    have hxv : σ w ≠ v := fun e => h4 (by rw [← hm.2 w, e, hσv])
    have hxw : σ w ≠ w := hm.1 w
    have huw : sw v w σ u = w := by
      rw [sw_apply, swap_apply_of_ne_of_ne hvu.symm h4.symm, ← hv, swap_apply_left]
    have hwu : sw v w σ w = u := by
      have := (isMatching_sw v w hm).2 u
      rwa [huw] at this
    have hvx : sw v w σ v = σ w := by
      rw [sw_apply, swap_apply_left, swap_apply_of_ne_of_ne hxv hxw]
    have hxv' : sw v w σ (σ w) = v := by
      have := (isMatching_sw v w hm).2 v
      rwa [hvx] at this
    have hnx : σ w ∉ B v := fun h => h7 (mem_image.2 ⟨σ w, h, hm.2 w⟩)
    have hsub : bad B (sw v w σ) ⊆ ((bad B σ).erase u).erase v := by
      intro y hy
      simp only [bad, mem_filter, mem_univ, true_and] at hy
      have y1 : y ≠ u := by
        rintro rfl
        rw [huw] at hy
        exact h6 hy
      have y2 : y ≠ w := by
        rintro rfl
        rw [hwu] at hy
        exact h6 (hsym _ _ hy)
      have y3 : y ≠ v := by
        rintro rfl
        rw [hvx] at hy
        exact hnx hy
      have y4 : y ≠ σ w := by
        rintro rfl
        rw [hxv'] at hy
        exact hnx (hsym _ _ hy)
      have y5 : σ y ≠ v := fun e => y1 (by rw [← hm.2 y, e, hσv])
      have y6 : σ y ≠ w := fun e => y4 (by rw [← hm.2 y, e])
      have e : sw v w σ y = σ y := by
        rw [sw_apply, swap_apply_of_ne_of_ne y3 y2, swap_apply_of_ne_of_ne y5 y6]
      rw [e] at hy
      exact mem_erase.2 ⟨y3, mem_erase.2 ⟨y1, by simp [bad, hy]⟩⟩
    have hu : u ∈ bad B σ := by simp [bad, ← hv, hb]
    have := card_le_card hsub
    have h8 := card_erase_le (s := (bad B σ).erase u) (a := v)
    rw [card_erase_of_mem hu, hc] at h8
    dsimp only
    omega
  · rw [mem_coe] at hx hy
    have hwx := hw x hx
    have hwy := hw y hy
    obtain ⟨σ, u, w⟩ := x
    obtain ⟨σ', u', w'⟩ := y
    simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨h1, hu, h2⟩ := h
    subst hu
    dsimp only at h1 h2 hwx hwy
    have h2' : σ u = σ' u := eq_of_heq h2
    have hww : w = w' := by rw [← hwx, ← hwy, h1]
    subst hww
    rw [← h2'] at h1
    have h3 := congrArg (sw (σ u) w) h1
    rw [sw_sw, sw_sw] at h3
    subst h3
    rfl

theorem sum_bad_le (hdeg : ∀ v, (B v).card ≤ i) (hN : 2 ≤ N) :
    ∑ σ ∈ matchings N, (bad B σ).card ≤ 2 * i * (matchings N).card := by
  set A := (matchings N).card with hA
  have h1 : ∑ σ ∈ matchings N, (bad B σ).card =
      ∑ v, ∑ b ∈ B v, ((matchings N).filter fun σ => σ v = b).card := by
    simp only [bad, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => (sum_ite_eq (B v) (σ v) fun _ => 1).symm
  have h2 : ∀ v b, ((matchings N).filter fun σ => σ v = b).card * (N - 1) ≤ A := by
    intro v b
    by_cases h : v = b
    · subst h
      have : (matchings N).filter (fun σ => σ v = v) = ∅ :=
        filter_eq_empty_iff.2 fun σ hσ => (mem_matchings.1 hσ).1 v
      simp [this]
    · exact card_one_edge h
  have h3 : (∑ σ ∈ matchings N, (bad B σ).card) * (N - 1) ≤ N * (i * A) := by
    rw [h1, sum_mul]
    refine (sum_le_sum (g := fun _ => i * A) fun v _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    rw [sum_mul]
    refine (sum_le_sum fun b _ => h2 v b).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hdeg v)
  have h4 : N * (i * A) ≤ (2 * i * A) * (N - 1) := by
    calc N * (i * A) ≤ (2 * (N - 1)) * (i * A) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * i * A) * (N - 1) := by ring
  exact Nat.le_of_mul_le_mul_right (h3.trans h4) (by omega)

/-- The constant of the lower bound. -/
def Cav (i : ℕ) : ℝ := 4 / 3 * ((1 + 2 * i : ℕ) : ℝ) ^ (8 * i)

theorem avoid_lower (hsym : ∀ v w, w ∈ B v → v ∈ B w) (hdeg : ∀ v, (B v).card ≤ i)
    (hN : 4 * i + 4 ≤ N) :
    ((matchings N).card : ℝ) ≤ Cav i * ((matchings N).filter fun σ => ∀ v, σ v ∉ B v).card := by
  set A := (matchings N).card with hA
  have hstep : ∀ m, (Tm B (m + 1)).card ≤ (1 + 2 * i) * (Tm B m).card := by
    intro m
    have hsplit : (Tm B (m + 1)).card ≤
        (Tm B m).card + ((matchings N).filter fun σ => (bad B σ).card = m + 1).card := by
      refine le_trans (card_le_card fun σ hσ => ?_) (card_union_le _ _)
      simp only [Tm, mem_filter, mem_union] at hσ ⊢
      rcases Nat.lt_or_ge (bad B σ).card (m + 1) with h | h
      · exact Or.inl ⟨hσ.1, by omega⟩
      · exact Or.inr ⟨hσ.1, by omega⟩
    have hl := level_bound hsym hdeg m
    set S := ((matchings N).filter fun σ => (bad B σ).card = m + 1).card
    have h2 : N * i ≤ 2 * i * (N - (2 * i + 2)) := by
      calc N * i ≤ (2 * (N - (2 * i + 2))) * i := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * i * (N - (2 * i + 2)) := by ring
    have h3 : S * (N - (2 * i + 2)) ≤ (2 * i * (Tm B m).card) * (N - (2 * i + 2)) := by
      calc S * (N - (2 * i + 2)) ≤ S * ((m + 1) * (N - (2 * i + 2))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ (Tm B m).card * (N * i) := hl
        _ ≤ (Tm B m).card * (2 * i * (N - (2 * i + 2))) := Nat.mul_le_mul_left _ h2
        _ = (2 * i * (Tm B m).card) * (N - (2 * i + 2)) := by ring
    have h4 : S ≤ 2 * i * (Tm B m).card := Nat.le_of_mul_le_mul_right h3 (by omega)
    have : (1 + 2 * i) * (Tm B m).card = (Tm B m).card + 2 * i * (Tm B m).card := by ring
    omega
  have hiter : ∀ m, (Tm B m).card ≤ (1 + 2 * i) ^ m * (Tm B 0).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine (hstep m).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
      rw [pow_succ]; ring
  have hmarkov : 4 * A ≤ 4 * (Tm B (8 * i)).card + A := by
    set R := (matchings N).filter fun σ => ¬ (bad B σ).card ≤ 8 * i with hR
    have hsum : A = (Tm B (8 * i)).card + R.card :=
      (card_filter_add_card_filter_not (s := matchings N)
        (fun σ => (bad B σ).card ≤ 8 * i)).symm
    have h1 : R.card * (8 * i + 1) ≤ 2 * i * A := by
      refine le_trans ?_ (sum_bad_le hdeg (by omega))
      rw [← smul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun σ hσ => ?_)
        (sum_le_sum_of_subset (filter_subset _ _ : R ⊆ matchings N))
      have := (mem_filter.1 hσ).2
      omega
    have h2 : 4 * R.card ≤ A := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · have : R.card = 0 := by
          rw [hi] at h1
          simpa using h1
        omega
      · refine Nat.le_of_mul_le_mul_right (c := 2 * i) ?_ (by omega)
        calc 4 * R.card * (2 * i) = R.card * (8 * i) := by ring
          _ ≤ R.card * (8 * i + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * i * A := h1
          _ = A * (2 * i) := by ring
    omega
  have h0 : Tm B 0 = (matchings N).filter fun σ => ∀ v, σ v ∉ B v := by
    refine filter_congr fun σ _ => ?_
    simp [bad, filter_eq_empty_iff]
  have h5 : 3 * A ≤ 4 * ((1 + 2 * i) ^ (8 * i) * (Tm B 0).card) := by
    have := hiter (8 * i)
    omega
  have h6 : (3 : ℝ) * A ≤ 4 * (((1 + 2 * i : ℕ) : ℝ) ^ (8 * i) * (Tm B 0).card) := by
    exact_mod_cast h5
  rw [← h0]
  unfold Cav
  linarith

/-! ## The sequential law is dominated by independent uniform matchings -/

theorem Z_pre_lower {l : ℕ} {τ : Fin l → Perm (Fin N)} (hτ : IsPartial τ) (hN : 4 * l + 4 ≤ N)
    (t : Fin l) : ((matchings N).card : ℝ) ≤ Cav l * Z (rem (pre τ t)) := by
  have hp := isPartial_pre hτ t
  set B : Fin N → Finset (Fin N) := fun v => univ.image fun j => pre τ t j v with hB
  have hsym : ∀ v w, w ∈ B v → v ∈ B w := by
    intro v w h
    obtain ⟨j, _, rfl⟩ := mem_image.1 h
    exact mem_image.2 ⟨j, mem_univ _, (hp.1 j).2 v⟩
  have hdeg : ∀ v, (B v).card ≤ l := by
    intro v
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
    exact t.isLt.le
  refine (avoid_lower hsym hdeg hN).trans (le_of_eq ?_)
  congr 2
  unfold Z
  congr 1
  refine filter_congr fun σ hσ => forall_congr' fun v => ?_
  have hm := mem_matchings.1 hσ
  rw [rem_adj hp]
  simp only [hB, mem_image, mem_univ, true_and, not_exists]
  exact ⟨fun h => ⟨(hm.1 v).symm, h⟩, fun h => h.2⟩

end

end OneFactorizations.Entropy
