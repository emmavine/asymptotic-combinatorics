module

public import DenseHost.Blocks.OneMain

@[expose] public section

/-!
# Part (ii): `E_Γ ∏ u(η_v)` up to `O(N^{-3/2})`

Only the supports of one vertex (degree 4) and of two vertices (degrees 3, 3) contribute at order `1/N`.
-/

namespace DenseHost.Templates

open Finset OneFactorizations OneFactorizations.Common DenseHost.Blocks
open OneFactorizations.ClusterExpansion
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-! ## Two hafnians -/

lemma haf_two_one (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (a : Fin N) :
    haf W (Pi.single a 2) = W a a := by
  have e : (Pi.single a 2 : Fin N → ℕ) = e1 a + e1 a := by
    unfold e1; rw [← Pi.single_add]
  rw [e, haf_wick W hW, sum_eq_single a]
  · have h : (e1 a - e1 a : Fin N → ℕ) = 0 := tsub_self _
    rw [h, haf_zero]; simp [e1]
  · intro d _ hd
    simp [e1, Pi.single_eq_of_ne hd]
  · exact fun h => absurd (mem_univ _) h

lemma haf_four (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (a : Fin N) :
    haf W (Pi.single a 4) = 3 * W a a ^ 2 := by
  have e : (Pi.single a 4 : Fin N → ℕ) = Pi.single a 3 + e1 a := by
    unfold e1; rw [← Pi.single_add]
  have e2 : (Pi.single a 3 - e1 a : Fin N → ℕ) = Pi.single a 2 := by
    funext d
    by_cases h : d = a
    · subst h; simp [e1]
    · simp [e1, Pi.single_eq_of_ne h]
  rw [e, haf_wick W hW, sum_eq_single a]
  · rw [e2, haf_two_one W hW, Pi.single_eq_same]; push_cast; ring
  · intro d _ hd
    simp [Pi.single_eq_of_ne hd]
  · exact fun h => absurd (mem_univ _) h

/-- The exponent vector with `i` at `a` and `j` at `b`. -/
def two (a b : Fin N) (i j : ℕ) : Fin N → ℕ := Pi.single a i + Pi.single b j

lemma two_a {a b : Fin N} (h : a ≠ b) (i j : ℕ) : two a b i j a = i := by
  simp [two, Pi.single_eq_of_ne h]

lemma two_b {a b : Fin N} (h : a ≠ b) (i j : ℕ) : two a b i j b = j := by
  simp [two, Pi.single_eq_of_ne h.symm]

lemma two_o {a b d : Fin N} (ha : d ≠ a) (hb : d ≠ b) (i j : ℕ) : two a b i j d = 0 := by
  simp [two, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb]

lemma two_succ (a b : Fin N) (i j : ℕ) : two a b (i + 1) j = two a b i j + e1 a := by
  unfold two e1; rw [Pi.single_add]; abel

lemma two_sub_a {a b : Fin N} (h : a ≠ b) (i j : ℕ) : two a b (i + 1) j - e1 a = two a b i j := by
  rw [two_succ]; exact add_tsub_cancel_right _ _

lemma two_sub_b {a b : Fin N} (h : a ≠ b) (i j : ℕ) : two a b i (j + 1) - e1 b = two a b i j := by
  have : two a b i (j + 1) = two a b i j + e1 b := by
    unfold two e1; rw [Pi.single_add]; abel
  rw [this]; exact add_tsub_cancel_right _ _

lemma haf_two_succ (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) {a b : Fin N} (h : a ≠ b) (i j : ℕ) :
    haf W (two a b (i + 1) j) = W a a * i * haf W (two a b i j - e1 a) + W a b * j * haf W (two a b i j - e1 b) := by
  rw [two_succ, haf_wick W hW, ← sum_erase_add univ _ (mem_univ b), ← sum_erase_add (univ.erase b) _
    (mem_erase.2 ⟨h, mem_univ a⟩)]
  have z : ∑ d ∈ (univ.erase b).erase a, W a d * (two a b i j d : ℂ) * haf W (two a b i j - e1 d) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [mem_erase, mem_erase] at hd
    rw [two_o hd.1 hd.2.1]; simp
  rw [z, zero_add, two_a h, two_b h]

lemma haf_three_three (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) {a b : Fin N} (h : a ≠ b) :
    haf W (two a b 3 3) = 9 * W a a * W b b * W a b + 6 * W a b ^ 3 := by
  have s0 : ∀ j, two a b 0 j = Pi.single b j := fun j => by simp [two]
  have t0 : ∀ i, two a b i 0 = Pi.single a i := fun i => by simp [two]
  have h11 : haf W (two a b 1 1) = W a b := by
    show haf W (two a b (0 + 1) 1) = _
    rw [haf_two_succ W hW h 0 1]
    have e1' : two a b 0 1 - e1 b = two a b 0 0 := two_sub_b h 0 0
    have : two a b 0 0 = 0 := by simp [two]
    rw [e1', this, haf_zero]; simp
  have h13 : haf W (two a b 1 3) = 3 * W a b * W b b := by
    show haf W (two a b (0 + 1) 3) = _
    rw [haf_two_succ W hW h 0 3]
    have e1' : two a b 0 3 - e1 b = two a b 0 2 := two_sub_b h 0 2
    rw [e1', s0 2, haf_two_one W hW]
    push_cast; ring
  have h12 : two a b 1 2 - e1 b = two a b 1 1 := two_sub_b h 1 1
  have h22 : haf W (two a b 2 2) = W a a * W b b + 2 * W a b ^ 2 := by
    show haf W (two a b (1 + 1) 2) = _
    rw [haf_two_succ W hW h 1 2]
    have e1' : two a b 1 2 - e1 a = two a b 0 2 := two_sub_a h 0 2
    rw [e1', s0, haf_two_one W hW, h12, h11]
    push_cast; ring
  show haf W (two a b (2 + 1) 3) = _
  rw [haf_two_succ W hW h 2 3]
  have e1' : two a b 2 3 - e1 a = two a b 1 3 := two_sub_a h 1 3
  have e2' : two a b 2 3 - e1 b = two a b 2 2 := two_sub_b h 2 2
  rw [e1', e2', h13, h22]
  push_cast; ring

/-! ## Sums over supports -/

lemma powerset_sum_eq (b : ℕ → ℝ) : ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card =
    ∑ t ∈ range N, (N.choose (t + 1) : ℝ) * b (t + 1) ^ (t + 1) := by
  have h := sum_powerset_apply_card (fun t => if t = 0 then (0 : ℝ) else b t ^ t) (x := (univ : Finset (Fin N)))
  rw [card_univ, Fintype.card_fin, sum_range_succ'] at h
  simp only [Nat.succ_ne_zero, if_false, if_true, smul_zero, add_zero, nsmul_eq_mul] at h
  rw [← h, ← sum_erase (univ : Finset (Fin N)).powerset (a := ∅) (by simp)]
  refine sum_congr rfl fun J hJ => ?_
  rw [if_neg (card_ne_zero.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1))]

lemma choose_pow_le (t : ℕ) (ht : 1 ≤ t) {b : ℝ} (hb : 0 ≤ b) :
    (N.choose t : ℝ) * b ^ t ≤ (Real.exp 1 * N * b / t) ^ t := by
  have s0 : (0 : ℝ) < t := by exact_mod_cast ht
  have c1 : (N.choose t : ℝ) ≤ (Real.exp 1 * N / t) ^ t := by
    have h2 : (N.choose t : ℝ) ≤ (N : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t N
    have h3 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
    refine h2.trans ?_
    have h4 : (N : ℝ) ^ t / t.factorial = (N / t : ℝ) ^ t * ((t : ℝ) ^ t / t.factorial) := by
      rw [div_pow]; field_simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    rw [← Real.exp_one_pow, ← mul_pow]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_right c1 (pow_nonneg hb _)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- A sum over the vectors whose support has a size in `A`. -/
lemma sum_sizes (F : (Fin N → ℕ) → ℝ) (h : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (A : ℕ → Prop) [DecidablePred A]
    (hA : ¬A 0) (h0 : ∀ t m, 0 ≤ h t m) (hF0 : ∀ n, ¬A (spt n).card → F n = 0)
    (hF : ∀ n, A (spt n).card → F n ≤ ∏ a ∈ spt n, h (spt n).card (n a))
    (hb : ∀ t, A t → t ≤ N → ∀ M, ∑ m ∈ Ico 1 M, h t m ≤ b t) (s : Finset (Fin N → ℕ)) :
    ∑ n ∈ s, F n ≤ ∑ t ∈ range N, if A (t + 1) then (N.choose (t + 1) : ℝ) * b (t + 1) ^ (t + 1) else 0 := by
  set h' : ℕ → ℕ → ℝ := fun t m => if A t then h t m else 0 with hh
  set b' : ℕ → ℝ := fun t => if A t then b t else 0 with hb'
  have e : ∑ n ∈ s, F n = ∑ n ∈ s.erase 0, F n := by
    refine (sum_erase s (a := 0) (hF0 0 ?_)).symm
    have : spt (0 : Fin N → ℕ) = ∅ := by
      ext a; simp [spt]
    rw [this, card_empty]; exact hA
  have h1 := sum_le_supports F h' b' (fun t m => by simp only [hh]; split_ifs; exacts [h0 _ _, le_rfl])
    (fun n => by
      by_cases hn : A (spt n).card
      · simp only [hh, if_pos hn]; exact hF n hn
      · rw [hF0 n hn]
        exact prod_nonneg fun a _ => by simp only [hh, if_neg hn]; exact le_rfl)
    (fun t _ htN M => by
      simp only [hh, hb']
      split_ifs with ht
      · exact hb t ht htN M
      · simp) (s.erase 0) (notMem_erase _ _)
  rw [e]
  refine h1.trans_eq ?_
  rw [powerset_sum_eq]
  refine sum_congr rfl fun t _ => ?_
  simp only [hb']
  split_ifs
  · rfl
  · rw [zero_pow (Nat.succ_ne_zero t), mul_zero]

/-! ## The weights -/

lemma us_one : us 1 = 0 := by simp [us, bs]
lemma us_two : us 2 = 0 := by simp [us, bs]
lemma us_zero : us 0 = 1 := by simp [us]
lemma us_three : us 3 = 1 / 3 := by
  show bs 2 / ((2 : ℕ) + 1) = 1 / 3
  simp [bs, hs]; norm_num
lemma us_four : us 4 = -(1 / 4) := by
  show bs 3 / ((3 : ℕ) + 1) = -(1 / 4)
  simp [bs, hs]; norm_num

/-- `∑_{m ≥ k} y^m ≤ 2 y^k`. -/
lemma geo_tail {y : ℝ} (y0 : 0 ≤ y) (y2 : y ≤ 1 / 2) (k M : ℕ) :
    ∑ m ∈ Ico k M, y ^ m ≤ 2 * y ^ k := by
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add, ← mul_sum]
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg y0 _)
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ y0 y2 i).trans ?_
  exact sum_geometric_two_le _

/-- The sum of the weights from the degree `k ≥ 3` on. -/
lemma us_from {r : ℝ} (hr : 0 ≤ r) (h8 : 8 * r ≤ 1 / 2) (k M : ℕ) :
    ∑ m ∈ Ico 1 M, (if k ≤ m then ‖us m‖ * beta r m else 0) ≤ 2 * (8 * r) ^ k := by
  rw [← sum_filter]
  refine (sum_le_sum fun m _ => us_beta hr m).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico k M) (fun m hm => ?_) fun _ _ _ => by positivity).trans
    (geo_tail (by positivity) h8 k M)
  rw [mem_filter, mem_Ico] at hm
  exact mem_Ico.2 ⟨hm.2, hm.1.2⟩

lemma us_low {r : ℝ} {m : ℕ} (h1 : 1 ≤ m) (h3 : ‖us m‖ * beta r m ≠ 0) : 3 ≤ m := by
  by_contra h
  interval_cases m
  · simp [us_one] at h3
  · simp [us_two] at h3

/-! ## The expansion -/

/-- The term of the exponent vector `n`. -/
def Fx (Γ : Fin N → Fin N → ℂ) (n : Fin N → ℕ) : ℂ := (∏ a, us (n a)) * haf Γ n

/-- The terms of order `1/N`. -/
def Mx (Γ : Fin N → Fin N → ℂ) : ℂ :=
  (∑ v, -(3 / 4) * Γ v v ^ 2) +
    (1 / 2) * ∑ a, ∑ b ∈ univ.erase a, (1 / 9) * (9 * Γ a a * Γ b b * Γ a b + 6 * Γ a b ^ 3)

/-- `n_J = 3 · 1_J`. -/
def n3 (J : Finset (Fin N)) : Fin N → ℕ := fun a => if a ∈ J then 3 else 0

def n4 (v : Fin N) : Fin N → ℕ := Pi.single v 4

def S0 (N : ℕ) : Finset (Fin N → ℕ) := univ.image n4 ∪ ((univ : Finset (Fin N)).powersetCard 2).image n3

lemma spt_n4 (v : Fin N) : spt (n4 v) = {v} := by
  ext a
  simp only [spt, mem_filter, mem_univ, true_and, mem_singleton, n4]
  by_cases h : a = v
  · subst h; simp
  · simp [h]

lemma spt_n3 (J : Finset (Fin N)) : spt (n3 J) = J := by
  ext a
  simp only [spt, mem_filter, mem_univ, true_and, n3]
  by_cases h : a ∈ J <;> simp [h]

lemma n3_pair {a b : Fin N} (h : a ≠ b) : n3 {a, b} = two a b 3 3 := by
  funext d
  by_cases ha : d = a
  · subst ha; rw [two_a h]; simp [n3]
  by_cases hb : d = b
  · subst hb; rw [two_b h]; simp [n3]
  rw [two_o ha hb]; simp [n3, ha, hb]

lemma Fx_n4 (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) (v : Fin N) :
    Fx Γ (n4 v) = -(3 / 4) * Γ v v ^ 2 := by
  have h : ∏ a, us (n4 v a) = us 4 := by
    rw [Fintype.prod_eq_single v]
    · simp [n4]
    · intro a ha; simp [n4, ha, us_zero]
  unfold Fx
  rw [h, us_four, n4, haf_four Γ hΓ]
  ring

lemma Fx_n3 (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) {a b : Fin N} (hab : a ≠ b) :
    Fx Γ (n3 {a, b}) = (1 / 9) * (9 * Γ a a * Γ b b * Γ a b + 6 * Γ a b ^ 3) := by
  have h : ∏ d, us (n3 {a, b} d) = us 3 * us 3 := by
    have : ∀ d, us (n3 {a, b} d) = if d ∈ ({a, b} : Finset (Fin N)) then us 3 else 1 := by
      intro d; unfold n3; split_ifs <;> simp [us_zero]
    simp only [this, prod_ite_mem, univ_inter, prod_pair hab]
  unfold Fx
  rw [h, us_three, n3_pair hab, haf_three_three Γ hΓ hab]
  ring

lemma sum_S0 (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) : ∑ n ∈ S0 N, Fx Γ n = Mx Γ := by
  have d : Disjoint (univ.image (n4 (N := N))) (((univ : Finset (Fin N)).powersetCard 2).image n3) := by
    rw [disjoint_left]
    intro n h1 h2
    obtain ⟨v, -, rfl⟩ := mem_image.1 h1
    obtain ⟨J, hJ, e⟩ := mem_image.1 h2
    have := congrArg (fun m => (spt m).card) e
    simp only [spt_n3, spt_n4, card_singleton] at this
    rw [(mem_powersetCard.1 hJ).2] at this
    omega
  have i4 : Set.InjOn (n4 (N := N)) (univ : Finset (Fin N)) := fun a _ b _ h => by
    have := congrArg spt h
    rw [spt_n4, spt_n4] at this
    exact singleton_injective this
  have i3 : Set.InjOn (n3 (N := N)) ((univ : Finset (Fin N)).powersetCard 2) := fun J _ K _ h => by
    have := congrArg spt h
    rwa [spt_n3, spt_n3] at this
  unfold S0 Mx
  rw [sum_union d, sum_image i4, sum_image i3]
  congr 1
  · exact sum_congr rfl fun v _ => Fx_n4 Γ hΓ v
  have pairs : ∑ a : Fin N, ∑ b ∈ univ.erase a, Fx Γ (n3 {a, b}) = 2 * ∑ J ∈ (univ : Finset (Fin N)).powersetCard 2,
      Fx Γ (n3 J) := by
    have e1 : ∑ a : Fin N, ∑ b ∈ univ.erase a, Fx Γ (n3 {a, b}) =
        ∑ p ∈ (univ : Finset (Fin N)).offDiag, Fx Γ (n3 {p.1, p.2}) := by
      rw [sum_sigma' univ fun a : Fin N => univ.erase a]
      refine sum_nbij' (fun x => (x.1, x.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
        fun _ _ => rfl
      · intro x hx
        have := (mem_erase.1 (mem_sigma.1 hx).2).1
        exact mem_offDiag.2 ⟨mem_univ _, mem_univ _, this.symm⟩
      · intro p hp
        exact mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨(mem_offDiag.1 hp).2.2.symm, mem_univ _⟩⟩
    have maps : ∀ p ∈ (univ : Finset (Fin N)).offDiag, ({p.1, p.2} : Finset (Fin N)) ∈
        (univ : Finset (Fin N)).powersetCard 2 := fun p hp =>
      mem_powersetCard.2 ⟨subset_univ _, card_pair (mem_offDiag.1 hp).2.2⟩
    rw [e1, ← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hJ).2
    have fib : (univ : Finset (Fin N)).offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin N)) = {x, y}) =
        {(x, y), (y, x)} := by
      ext ⟨u, w⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨huw, h⟩
        have hu : u ∈ ({x, y} : Finset (Fin N)) := h ▸ mem_insert_self _ _
        have hw : w ∈ ({x, y} : Finset (Fin N)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, rfl⟩
        · exact ⟨hxy.symm, pair_comm _ _⟩
    have ne : (x, y) ≠ (y, x) := fun h => hxy (Prod.ext_iff.1 h).1
    have c : ∀ p ∈ (univ : Finset (Fin N)).offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin N)) = {x, y}),
        Fx Γ (n3 {p.1, p.2}) = Fx Γ (n3 {x, y}) := fun p hp => by rw [(mem_filter.1 hp).2]
    rw [sum_congr rfl c, sum_const, fib, card_pair ne, two_nsmul, two_mul]
  have e2 : ∑ a : Fin N, ∑ b ∈ univ.erase a, (1 / 9 : ℂ) * (9 * Γ a a * Γ b b * Γ a b + 6 * Γ a b ^ 3) =
      ∑ a : Fin N, ∑ b ∈ univ.erase a, Fx Γ (n3 {a, b}) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b hb => (Fx_n3 Γ hΓ (mem_erase.1 hb).1.symm).symm
  rw [e2, pairs]
  ring

/-- The bound of one term by the weights on its support. -/
lemma Fx_le (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) (μ : ℕ → ℝ)
    (hμ : ∀ t, 1 ≤ t → t ≤ N → 0 < μ t)
    (hbd : ∀ J : Finset (Fin N), J.Nonempty →
      Bd (fun a b => if a ∈ J ∧ b ∈ J then Γ a b else 0) (μ J.card))
    (n : Fin N → ℕ) (hne : (spt n).Nonempty) :
    ‖Fx Γ n‖ ≤ ∏ a ∈ spt n, ‖us (n a)‖ * beta (Real.sqrt (Real.exp 1 * μ (spt n).card)) (n a) := by
  set J := spt n with hJ
  have hJ1 : 1 ≤ J.card := card_pos.2 hne
  have hJN : J.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  set ΓJ : Fin N → Fin N → ℂ := fun a b => if a ∈ J ∧ b ∈ J then Γ a b else 0 with hΓJ
  have hsymJ : ∀ a b, ΓJ a b = ΓJ b a := fun a b => by simp only [hΓJ, and_comm, hΓ a b]
  have hn0 : ∀ a ∉ J, n a = 0 := fun a ha => by
    by_contra h
    exact ha (mem_filter.2 ⟨mem_univ _, h⟩)
  have hhaf : haf Γ n = haf ΓJ n :=
    haf_congr Γ ΓJ hΓ hsymJ J (fun a ha c hc => by simp [hΓJ, ha, hc]) n hn0
  have h1 := haf_bound (W := ΓJ) (hμ _ hJ1 hJN) (hbd J hne) le_rfl n
  have h2 : ∏ a, us (n a) = ∏ a ∈ J, us (n a) :=
    (prod_subset (subset_univ J) fun a _ ha => by rw [hn0 a ha, us_zero]).symm
  have h3 : ∏ a, beta (Real.sqrt (Real.exp 1 * μ J.card)) (n a) =
      ∏ a ∈ J, beta (Real.sqrt (Real.exp 1 * μ J.card)) (n a) :=
    (prod_subset (subset_univ J) fun a _ ha => by rw [hn0 a ha, beta_zero]).symm
  unfold Fx
  rw [norm_mul, hhaf, h2, norm_prod]
  rw [h3] at h1
  refine (mul_le_mul_of_nonneg_left h1 (prod_nonneg fun a _ => norm_nonneg _)).trans_eq ?_
  rw [← prod_mul_distrib]

/-- The terms which are not of order `1/N`. -/
lemma rest_bound (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) (μ : ℕ → ℝ)
    (hμ : ∀ t, 1 ≤ t → t ≤ N → 0 < μ t)
    (hbd : ∀ J : Finset (Fin N), J.Nonempty →
      Bd (fun a b => if a ∈ J ∧ b ∈ J then Γ a b else 0) (μ J.card))
    (y : ℕ → ℝ) (hy : ∀ t, y t = 8 * Real.sqrt (Real.exp 1 * μ t))
    (hy0 : ∀ t, 1 ≤ t → 0 < y t) (hy2 : ∀ t, y t ≤ 1 / 2)
    (s : Finset (Fin N → ℕ)) (hs : ∀ n ∈ s, n ≠ 0 ∧ n ∉ S0 N) :
    ∑ n ∈ s, ‖Fx Γ n‖ ≤ (N : ℝ) * (2 * y 1 ^ 5) + (N : ℝ) ^ 2 * (16 * y 2 ^ 7) +
      ∑ t ∈ range N, if 3 ≤ t + 1 then (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) else 0 := by
  set r : ℕ → ℝ := fun t => Real.sqrt (Real.exp 1 * μ t) with hr
  have r0 : ∀ t, 0 ≤ r t := fun t => Real.sqrt_nonneg _
  have yr : ∀ t, y t = 8 * r t := hy
  have r8 : ∀ t, 8 * r t ≤ 1 / 2 := fun t => (yr t) ▸ hy2 t
  set h : ℕ → ℕ → ℝ := fun t m => ‖us m‖ * beta (r t) m with hh
  have h0 : ∀ t m, 0 ≤ h t m := fun t m => mul_nonneg (norm_nonneg _) (beta_nonneg (r0 t) _)
  have hF : ∀ n, (spt n).Nonempty → ‖Fx Γ n‖ ≤ ∏ a ∈ spt n, h (spt n).card (n a) :=
    fun n hne => Fx_le Γ hΓ μ hμ hbd n hne
  -- the weights of a non zero term are at least 3
  have low : ∀ n, Fx Γ n ≠ 0 → ∀ a ∈ spt n, 3 ≤ n a := by
    intro n hn a ha
    have h1 : 1 ≤ n a := Nat.one_le_iff_ne_zero.2 (mem_filter.1 ha).2
    by_contra hc
    refine hn (mul_eq_zero_of_left (prod_eq_zero (mem_univ a) ?_) _)
    have : n a = 1 ∨ n a = 2 := by omega
    rcases this with e | e
    · rw [e, us_one]
    · rw [e, us_two]
  set G1 : (Fin N → ℕ) → ℝ := fun n => if (spt n).card = 1 ∧ n ∈ s then ‖Fx Γ n‖ else 0 with hG1
  set G2 : (Fin N → ℕ) → ℝ := fun n => if (spt n).card = 2 ∧ n ∈ s then ‖Fx Γ n‖ else 0 with hG2
  set G3 : (Fin N → ℕ) → ℝ := fun n => if 3 ≤ (spt n).card then ‖Fx Γ n‖ else 0 with hG3
  have split : ∀ n ∈ s, ‖Fx Γ n‖ ≤ G1 n + G2 n + G3 n := by
    intro n hn
    have h1 : 1 ≤ (spt n).card := by
      refine card_pos.2 (nonempty_iff_ne_empty.2 fun he => (hs n hn).1 ?_)
      funext a
      by_contra ha
      have : a ∈ spt n := mem_filter.2 ⟨mem_univ _, ha⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    have : (spt n).card = 1 ∨ (spt n).card = 2 ∨ 3 ≤ (spt n).card := by omega
    rcases this with c | c | c
    · simp [hG1, hG2, hG3, c, hn]
    · simp [hG1, hG2, hG3, c, hn]
    · have c1 : (spt n).card ≠ 1 := by omega
      have c2 : (spt n).card ≠ 2 := by omega
      simp [hG1, hG2, hG3, c, c1, c2]
  -- one vertex
  have b1 : ∑ n ∈ s, G1 n ≤ (N : ℝ) * (2 * y 1 ^ 5) := by
    have := sum_sizes (N := N) G1 (fun t m => if 5 ≤ m then h t m else 0) (fun t => 2 * y t ^ 5)
      (fun t => t = 1) (by omega) (fun t m => by split_ifs; exacts [h0 _ _, le_rfl])
      (fun n hn => by simp only [hG1]; rw [if_neg fun c => hn c.1]) (fun n hn => by
        simp only [hG1]
        split_ifs with c
        swap
        · exact prod_nonneg fun a _ => by split_ifs; exacts [h0 _ _, le_rfl]
        obtain ⟨v, hv⟩ := card_eq_one.1 hn
        by_cases hz : Fx Γ n = 0
        · rw [hz, norm_zero]; exact prod_nonneg fun a _ => by split_ifs; exacts [h0 _ _, le_rfl]
        have h3 : 3 ≤ n v := low n hz v (hv ▸ mem_singleton_self v)
        have hn1 : n = Pi.single v (n v) := by
          funext a
          by_cases ha : a = v
          · subst ha; simp
          rw [Pi.single_eq_of_ne ha]
          by_contra hc
          have : a ∈ spt n := mem_filter.2 ⟨mem_univ _, hc⟩
          rw [hv, mem_singleton] at this
          exact ha this
        have hs4 : n v ≠ 4 := by
          intro e
          refine (hs n c.2).2 (mem_union_left _ (mem_image.2 ⟨v, mem_univ _, ?_⟩))
          rw [n4, hn1, e]
        have hs3 : n v ≠ 3 := by
          intro e
          refine hz (mul_eq_zero_of_right _ (haf_odd Γ ?_))
          rw [hn1, e]
          simp [sz]
        have h5 : 5 ≤ n v := by omega
        have := hF n (card_pos.1 (by rw [hn]; exact one_pos))
        rw [hv, prod_singleton] at this ⊢
        rw [card_singleton] at this ⊢
        rwa [if_pos h5])
      (fun t ht _ M => by
        subst ht
        rw [yr]
        exact us_from (r0 1) (r8 1) 5 M) s
    refine this.trans ?_
    rcases N with _ | N
    · simp
    have : ∀ t ∈ range (N + 1), (if t + 1 = 1 then ((N + 1).choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 5) ^ (t + 1)
        else 0) = if t = 0 then ((N + 1 : ℕ) : ℝ) * (2 * y 1 ^ 5) else 0 := by
      intro t _
      by_cases ht : t = 0
      · subst ht; simp
      · rw [if_neg (by omega), if_neg ht]
    rw [sum_congr rfl this, sum_ite_eq' (range (N + 1)) 0, if_pos (mem_range.2 (Nat.succ_pos _))]
  -- two vertices
  have b2 : ∑ n ∈ s, G2 n ≤ (N : ℝ) ^ 2 * (16 * y 2 ^ 7) := by
    set Y := y 2 with hY
    have Y0 : 0 < Y := hy0 2 (by omega)
    have Y2 : Y ≤ 1 / 2 := hy2 2
    set h' : ℕ → ℝ := fun m => (if 3 ≤ m then h 2 m else 0) + (Y⁻¹ - 1) * (if 4 ≤ m then h 2 m else 0) with hh'
    have Yi : 0 ≤ Y⁻¹ - 1 := by
      have : 1 ≤ Y⁻¹ := (one_le_inv₀ Y0).2 (by linarith)
      linarith
    have h'0 : ∀ m, 0 ≤ h' m := fun m => by
      simp only [hh']
      refine add_nonneg (by split_ifs; exacts [h0 _ _, le_rfl]) (mul_nonneg Yi (by split_ifs; exacts [h0 _ _, le_rfl]))
    have h'3 : h' 3 = h 2 3 := by simp [hh']
    have h'4 : ∀ m, 4 ≤ m → h' m = Y⁻¹ * h 2 m := fun m hm => by
      simp only [hh', if_pos hm, if_pos (by omega : 3 ≤ m)]; ring
    have h'ge : ∀ m, 3 ≤ m → h 2 m ≤ h' m := fun m hm => by
      simp only [hh', if_pos hm]
      exact le_add_of_nonneg_right (mul_nonneg Yi (by split_ifs; exacts [h0 _ _, le_rfl]))
    set G2' : (Fin N → ℕ) → ℝ := fun n => Y⁻¹ * 0 + (if (spt n).card = 2 ∧ n ∈ s then Y⁻¹ * ‖Fx Γ n‖ else 0)
      with hG2'
    have := sum_sizes (N := N) G2' (fun _ m => h' m) (fun _ => 4 * Y ^ 3) (fun t => t = 2) (by omega)
      (fun _ m => h'0 m) (fun n hn => by simp only [hG2']; rw [if_neg fun c => hn c.1, mul_zero, add_zero])
      (fun n hn => by
        simp only [hG2', mul_zero, zero_add]
        split_ifs with c
        swap
        · exact prod_nonneg fun a _ => h'0 _
        obtain ⟨a, b, hab, hv⟩ := card_eq_two.1 hn
        by_cases hz : Fx Γ n = 0
        · rw [hz, norm_zero, mul_zero]; exact prod_nonneg fun a _ => h'0 _
        have ha3 : 3 ≤ n a := low n hz a (hv ▸ mem_insert_self _ _)
        have hb3 : 3 ≤ n b := low n hz b (hv ▸ mem_insert_of_mem (mem_singleton_self _))
        have h4 : 4 ≤ n a ∨ 4 ≤ n b := by
          by_contra hc
          have ea : n a = 3 := by omega
          have eb : n b = 3 := by omega
          refine (hs n c.2).2 (mem_union_right _ (mem_image.2 ⟨{a, b}, mem_powersetCard.2
            ⟨subset_univ _, card_pair hab⟩, ?_⟩))
          funext d
          unfold n3
          split_ifs with hd
          · rw [mem_insert, mem_singleton] at hd
            rcases hd with rfl | rfl
            exacts [ea.symm, eb.symm]
          · rw [← hv] at hd
            by_contra hc'
            exact hd (mem_filter.2 ⟨mem_univ _, Ne.symm hc'⟩)
        have hb := hF n (card_pos.1 (by rw [hn]; exact two_pos))
        rw [hv, card_pair hab, prod_pair hab] at hb
        rw [hv, prod_pair hab]
        refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 Y0.le)).trans ?_
        rcases h4 with h4 | h4
        · rw [h'4 _ h4, mul_assoc Y⁻¹ (h 2 (n a))]
          change Y⁻¹ * (h 2 (n a) * h 2 (n b)) ≤ Y⁻¹ * (h 2 (n a) * h' (n b))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h'ge _ hb3) (h0 _ _)) (inv_nonneg.2 Y0.le)
        · rw [h'4 _ h4, mul_left_comm (h' (n a))]
          change Y⁻¹ * (h 2 (n a) * h 2 (n b)) ≤ Y⁻¹ * (h' (n a) * h 2 (n b))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h'ge _ ha3) (h0 _ _)) (inv_nonneg.2 Y0.le))
      (fun t ht _ M => by
        simp only [hh', sum_add_distrib, ← mul_sum]
        have s3 := us_from (r0 2) (r8 2) 3 M
        have s4 := us_from (r0 2) (r8 2) 4 M
        rw [← yr 2, ← hY] at s3 s4
        have h1 := mul_le_mul_of_nonneg_left s4 Yi
        have e : (Y⁻¹ - 1) * (2 * Y ^ 4) ≤ 2 * Y ^ 3 - 2 * Y ^ 4 := by
          refine le_of_eq ?_
          field_simp
        have : 0 ≤ Y ^ 3 := pow_nonneg Y0.le 3
        have : 0 ≤ Y ^ 4 := pow_nonneg Y0.le 4
        simp only [hh]
        linarith) s
    have e : ∑ n ∈ s, G2 n = Y * ∑ n ∈ s, G2' n := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      simp only [hG2, hG2', mul_zero, zero_add]
      split_ifs
      · rw [← mul_assoc, mul_inv_cancel₀ Y0.ne', one_mul]
      · rw [mul_zero]
    have le : ∑ n ∈ s, G2' n ≤ (N : ℝ) ^ 2 * (16 * Y ^ 6) := by
      refine this.trans ?_
      have : ∀ t ∈ range N, (if t + 1 = 2 then (N.choose (t + 1) : ℝ) * (4 * Y ^ 3) ^ (t + 1) else 0) =
          if t = 1 then (N.choose 2 : ℝ) * (16 * Y ^ 6) else 0 := by
        intro t _
        by_cases ht : t = 1
        · subst ht; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (by omega), if_neg ht]
      rw [sum_congr rfl this, sum_ite_eq' (range N) 1]
      split_ifs
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.choose_le_pow N 2
      · positivity
    rw [e]
    refine (mul_le_mul_of_nonneg_left le Y0.le).trans_eq ?_
    ring
  -- three vertices and more
  have b3 : ∑ n ∈ s, G3 n ≤
      ∑ t ∈ range N, if 3 ≤ t + 1 then (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) else 0 := by
    refine sum_sizes (N := N) G3 (fun t m => if 3 ≤ m then h t m else 0) (fun t => 2 * y t ^ 3) (fun t => 3 ≤ t)
      (by omega) (fun t m => by split_ifs; exacts [h0 _ _, le_rfl])
      (fun n hn => by simp only [hG3]; rw [if_neg hn]) (fun n hn => ?_) (fun t _ _ M => ?_) s
    · simp only [hG3, if_pos hn]
      by_cases hz : Fx Γ n = 0
      · rw [hz, norm_zero]; exact prod_nonneg fun a _ => by split_ifs; exacts [h0 _ _, le_rfl]
      refine (hF n (card_pos.1 (by omega))).trans_eq (prod_congr rfl fun a ha => ?_)
      rw [if_pos (low n hz a ha)]
    · rw [yr]
      exact us_from (r0 t) (r8 t) 3 M
  refine (sum_le_sum split).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  exact add_le_add (add_le_add b1 b2) b3

end

end DenseHost.Templates
