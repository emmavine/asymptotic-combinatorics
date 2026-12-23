module

public import GrayCodes.Definitions

@[expose] public section

/-!
# The mean number of cycles of an allowed permutation

A uniform allowed permutation of `Q_d` has on average `O(V/d)` cycles, where `V = 2^d`. The Brégman and van der Waerden bounds
are taken as hypotheses here.

Plan (namespace `GrayCodes.CycleCount`):
1-3. symmetry (`cnt v w = N/d` by automorphisms) and mixing of the two parity classes:
   `dig v w * d² = N`, hence `∑ fix2 = V N / d` (digons);
4. `numCycles π ≤ #{π² v = v} + #(cycles of length in [3, L]) + V/(L+1)`;
5-6. Brégman on the complement of a family of cycles, expansion of `d^Z`:
   `∑ d^Z ≤ B^V exp((d-1) ∑_{cycles} B^{-ℓ})`;
7-9. short cycles encoded by their sequences of directions (each direction an even number of times), at most `(2√(dℓ))^ℓ`
   sequences; sum `O(1/d²)` for `L = d/576`;
10-11. Stirling, van der Waerden, Jensen, assembly (`C = 700000`, `d0 = 3`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace GrayCodes

open Equiv SimpleGraph

namespace CycleCount

open Finset

variable {d : ℕ}

/-! ### 1. The hypercube: neighbors, degree, parity -/

/-- Flip bit `i`. -/
def flip (x : Fin d → Bool) (i : Fin d) : Fin d → Bool := Function.update x i (!x i)

lemma adj_iff (x y : Fin d → Bool) : (Q d).Adj x y ↔ ∃ i, y = flip x i := by
  change hammingDist x y = 1 ↔ _
  unfold hammingDist flip
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj := congrArg (j ∈ ·) hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      eq_iff_iff] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have := hj.2 rfl
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [Function.update_of_ne hji]
      by_contra hne
      exact hji (hj.1 (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hji]

lemma adj_flip (x : Fin d → Bool) (i : Fin d) : (Q d).Adj x (flip x i) :=
  (adj_iff _ _).2 ⟨i, rfl⟩

lemma degree (x : Fin d → Bool) : (univ.filter ((Q d).Adj x)).card = d := by
  have h : univ.filter ((Q d).Adj x) = univ.image (fun i => flip x i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, adj_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp only [flip] at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  cases hx : x i <;> simp_all

lemma degree' (y : Fin d → Bool) : (univ.filter fun x => (Q d).Adj x y).card = d := by
  have h : (univ.filter fun x => (Q d).Adj x y) = univ.filter ((Q d).Adj y) := by
    ext x
    simp [SimpleGraph.adj_comm]
  rw [h, degree]

/-- Parity of a binary word. -/
def par (x : Fin d → Bool) : ZMod 2 := ∑ i, if x i then 1 else 0

lemma par_flip (x : Fin d → Bool) (i : Fin d) : par (flip x i) = par x + 1 := by
  unfold par flip
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  rw [Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])]
  rw [Function.update_self]
  have h2 : ∀ b : Bool, ((if (!b) = true then 1 else 0 : ZMod 2)) =
      (if b = true then 1 else 0) + 1 := by decide
  rw [h2]; ring

lemma par_adj {x y : Fin d → Bool} (h : (Q d).Adj x y) : par y = par x + 1 := by
  obtain ⟨i, rfl⟩ := (adj_iff _ _).1 h
  exact par_flip x i

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma zmod2_add_one_ne (a : ZMod 2) : a + 1 ≠ a := by revert a; decide

/-! ### 2. Symmetry: `#{π allowed | π v = w}` does not depend on the edge `vw` -/

/-- Translation by `v` (exclusive or). -/
def tr (v : Fin d → Bool) : Perm (Fin d → Bool) :=
  Function.Involutive.toPerm (fun x k => xor (x k) (v k)) (fun x => by funext k; simp)

/-- Permutation of the coordinates. -/
def cp (σ : Perm (Fin d)) : Perm (Fin d → Bool) := σ.arrowCongr (Equiv.refl Bool)

lemma tr_apply (v x : Fin d → Bool) (k : Fin d) : tr v x k = xor (x k) (v k) := rfl

lemma cp_apply (σ : Perm (Fin d)) (x : Fin d → Bool) (k : Fin d) : cp σ x k = x (σ.symm k) := rfl

lemma hd_tr (v x y : Fin d → Bool) : hammingDist (tr v x) (tr v y) = hammingDist x y := by
  have h : ∀ a b c : Bool, (xor a c ≠ xor b c) ↔ a ≠ b := by decide
  unfold hammingDist
  simp only [tr_apply, h]

lemma hd_cp (σ : Perm (Fin d)) (x y : Fin d → Bool) :
    hammingDist (cp σ x) (cp σ y) = hammingDist x y := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter]
  simp only [cp_apply]
  exact Equiv.sum_comp σ.symm (fun k => if x k ≠ y k then 1 else 0)

lemma xor_flip (x : Fin d → Bool) (i m : Fin d) : xor (flip x i m) (x m) = decide (m = i) := by
  unfold flip
  by_cases h : m = i
  · subst h; simp
  · simp [Function.update_of_ne h, h]

lemma exists_auto {v w v' w' : Fin d → Bool} (h : (Q d).Adj v w) (h' : (Q d).Adj v' w') :
    ∃ φ : Perm (Fin d → Bool), (∀ x y, (Q d).Adj x y → (Q d).Adj (φ x) (φ y)) ∧
      φ v = v' ∧ φ w = w' := by
  obtain ⟨i, rfl⟩ := (adj_iff _ _).1 h
  obtain ⟨j, rfl⟩ := (adj_iff _ _).1 h'
  refine ⟨tr v' * cp (Equiv.swap i j) * tr v, ?_, ?_, ?_⟩
  · intro x y hxy
    change hammingDist _ _ = 1
    simp only [Perm.mul_apply, hd_tr, hd_cp]
    exact hxy
  · funext k
    simp [tr_apply, cp_apply]
  · funext k
    show xor (xor (flip v i (Equiv.swap i j k)) (v (Equiv.swap i j k))) (v' k) = flip v' j k
    rw [xor_flip]
    unfold flip
    by_cases hk : k = j
    · subst hk; simp
    · have : Equiv.swap i j k ≠ i := by
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hk
      simp [this, Function.update_of_ne hk]

lemma mem_allowed {π : Perm (Fin d → Bool)} : π ∈ allowed (Q d) ↔ ∀ v, (Q d).Adj v (π v) := by
  simp [allowed]

/-- Number of allowed permutations sending `v` to `w`. -/
noncomputable def cnt (v w : Fin d → Bool) : ℕ := ((allowed (Q d)).filter fun π => π v = w).card

lemma cnt_le_of_auto (φ : Perm (Fin d → Bool))
    (hφ : ∀ x y, (Q d).Adj x y → (Q d).Adj (φ x) (φ y)) (v w : Fin d → Bool) :
    cnt v w ≤ cnt (φ v) (φ w) := by
  unfold cnt
  refine Finset.card_le_card_of_injOn (fun π => φ * π * φ⁻¹) ?_ ?_
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_allowed] at hπ ⊢
    refine ⟨fun x => ?_, ?_⟩
    · have := hφ _ _ (hπ.1 (φ⁻¹ x))
      simpa [Perm.mul_apply] using this
    · simp [Perm.mul_apply, hπ.2]
  · intro π _ π' _ h
    simpa using h

lemma cnt_eq {v w v' w' : Fin d → Bool} (h : (Q d).Adj v w) (h' : (Q d).Adj v' w') :
    cnt v w = cnt v' w' := by
  obtain ⟨φ, hφ, h1, h2⟩ := exists_auto h h'
  obtain ⟨ψ, hψ, h3, h4⟩ := exists_auto h' h
  have a := cnt_le_of_auto φ hφ v w
  have b := cnt_le_of_auto ψ hψ v' w'
  rw [h1, h2] at a
  rw [h3, h4] at b
  omega

lemma sum_cnt (v : Fin d → Bool) :
    ∑ w ∈ univ.filter ((Q d).Adj v), cnt v w = (allowed (Q d)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π => π v) (t := univ.filter ((Q d).Adj v))]
  · rfl
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_allowed] at hπ ⊢
    exact hπ v

lemma card_allowed_eq_cnt {v w : Fin d → Bool} (h : (Q d).Adj v w) :
    (allowed (Q d)).card = d * cnt v w := by
  rw [← sum_cnt v]
  have : ∀ w' ∈ univ.filter ((Q d).Adj v), cnt v w' = cnt v w := fun w' hw' =>
    cnt_eq (Finset.mem_filter.1 hw').2 h
  rw [Finset.sum_congr rfl this, Finset.sum_const, degree, smul_eq_mul]

/-! ### 3. Mixing the two parity classes; digons -/

/-- `π` on the even vertices, `ρ` on the odd ones. -/
noncomputable def mixFun (π ρ : Perm (Fin d → Bool)) (x : Fin d → Bool) : Fin d → Bool :=
  if par x = 0 then π x else ρ x

lemma mixFun_inj {π ρ : Perm (Fin d → Bool)} (hπ : π ∈ allowed (Q d)) (hρ : ρ ∈ allowed (Q d)) :
    Function.Injective (mixFun π ρ) := by
  rw [mem_allowed] at hπ hρ
  intro x y hxy
  unfold mixFun at hxy
  by_cases hx : par x = 0 <;> by_cases hy : par y = 0
  · rw [if_pos hx, if_pos hy] at hxy; exact π.injective hxy
  · rw [if_pos hx, if_neg hy] at hxy
    exfalso; apply hy
    have h1 : par x + 1 = par y + 1 := by rw [← par_adj (hπ x), ← par_adj (hρ y), hxy]
    rw [← hx]; exact (add_right_cancel h1).symm
  · rw [if_neg hx, if_pos hy] at hxy
    exfalso; apply hx
    have h1 : par x + 1 = par y + 1 := by rw [← par_adj (hρ x), ← par_adj (hπ y), hxy]
    rw [← hy]; exact add_right_cancel h1
  · rw [if_neg hx, if_neg hy] at hxy; exact ρ.injective hxy

noncomputable def mix (π ρ : Perm (Fin d → Bool)) : Perm (Fin d → Bool) :=
  if h : Function.Bijective (mixFun π ρ) then Equiv.ofBijective _ h else 1

lemma mix_apply {π ρ : Perm (Fin d → Bool)} (hπ : π ∈ allowed (Q d)) (hρ : ρ ∈ allowed (Q d))
    (x : Fin d → Bool) : mix π ρ x = mixFun π ρ x := by
  have hb : Function.Bijective (mixFun π ρ) := (mixFun_inj hπ hρ).bijective_of_finite
  rw [mix, dif_pos hb]; rfl

lemma mix_allowed {π ρ : Perm (Fin d → Bool)} (hπ : π ∈ allowed (Q d)) (hρ : ρ ∈ allowed (Q d)) :
    mix π ρ ∈ allowed (Q d) := by
  have hπ' := mem_allowed.1 hπ
  have hρ' := mem_allowed.1 hρ
  rw [mem_allowed]
  intro x
  rw [mix_apply hπ hρ, mixFun]
  split_ifs
  · exact hπ' x
  · exact hρ' x

lemma mix_mix {π ρ : Perm (Fin d → Bool)} (hπ : π ∈ allowed (Q d)) (hρ : ρ ∈ allowed (Q d)) :
    mix (mix π ρ) (mix ρ π) = π := by
  ext x
  rw [mix_apply (mix_allowed hπ hρ) (mix_allowed hρ hπ), mixFun]
  split_ifs with hx
  · rw [mix_apply hπ hρ, mixFun, if_pos hx]
  · rw [mix_apply hρ hπ, mixFun, if_neg hx]

/-- Number of allowed permutations containing the digon `v ⇄ w`. -/
noncomputable def dig (v w : Fin d → Bool) : ℕ :=
  ((allowed (Q d)).filter fun π => π v = w ∧ π w = v).card

lemma dig_aux {v w : Fin d → Bool} (hv : par v = 0) (h : (Q d).Adj v w) :
    dig v w * (allowed (Q d)).card = cnt v w * cnt w v := by
  have hw : ¬ par w = 0 := by rw [par_adj h, hv]; decide
  rw [dig, cnt, cnt, ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_nbij' (fun p => (mix p.1 p.2, mix p.2 p.1))
    (fun p => (mix p.1 p.2, mix p.2 p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp ⊢
    obtain ⟨⟨hπ, h1, h2⟩, hρ⟩ := hp
    refine ⟨⟨mix_allowed hπ hρ, ?_⟩, mix_allowed hρ hπ, ?_⟩
    · rw [mix_apply hπ hρ, mixFun, if_pos hv, h1]
    · rw [mix_apply hρ hπ, mixFun, if_neg hw, h2]
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp ⊢
    obtain ⟨⟨hπ, h1⟩, hρ, h2⟩ := hp
    refine ⟨⟨mix_allowed hπ hρ, ?_, ?_⟩, mix_allowed hρ hπ⟩
    · rw [mix_apply hπ hρ, mixFun, if_pos hv, h1]
    · rw [mix_apply hπ hρ, mixFun, if_neg hw, h2]
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hπ, -, -⟩, hρ⟩ := hp
    simp only [Prod.mk.injEq]
    exact ⟨mix_mix hπ hρ, mix_mix hρ hπ⟩
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hπ, -⟩, hρ, -⟩ := hp
    simp only [Prod.mk.injEq]
    exact ⟨mix_mix hπ hρ, mix_mix hρ hπ⟩

lemma dig_mul {v w : Fin d → Bool} (h : (Q d).Adj v w) :
    dig v w * (allowed (Q d)).card = cnt v w * cnt w v := by
  rcases zmod2_cases (par v) with hv | hv
  · exact dig_aux hv h
  · have hw : par w = 0 := by rw [par_adj h, hv]; decide
    have := dig_aux hw h.symm
    have e : dig w v = dig v w := by
      unfold dig; congr 1; ext π; simp only [Finset.mem_filter]; tauto
    rw [mul_comm (cnt v w), ← this, e]

lemma dig_mul_d {v w : Fin d → Bool} (h : (Q d).Adj v w) (hN : 0 < (allowed (Q d)).card) :
    dig v w * d = cnt v w := by
  have h1 := card_allowed_eq_cnt h
  have h2 := card_allowed_eq_cnt h.symm
  have h3 := dig_mul h
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
  have hc : cnt w v = cnt v w := by
    rw [h1] at h2
    exact (Nat.eq_of_mul_eq_mul_left hd h2).symm
  have hcpos : 0 < cnt v w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at h1; omega)
  rw [hc, h1] at h3
  have : (dig v w * d) * cnt v w = cnt v w * cnt v w := by rw [← h3]; ring
  exact Nat.eq_of_mul_eq_mul_right hcpos this

/-- Number of vertices `v` with `π (π v) = v`. -/
noncomputable def fix2 (π : Perm (Fin d → Bool)) : ℕ := (univ.filter fun v => π (π v) = v).card

lemma sum_fix2 (hN : 0 < (allowed (Q d)).card) :
    (∑ π ∈ allowed (Q d), fix2 π) * d = 2 ^ d * (allowed (Q d)).card := by
  have step : ∀ v : Fin d → Bool, ((allowed (Q d)).filter fun π => π (π v) = v).card * d =
      (allowed (Q d)).card := by
    intro v
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π => π v) (t := univ.filter ((Q d).Adj v))]
    · rw [Finset.sum_mul, ← sum_cnt v]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← dig_mul_d (Finset.mem_filter.1 hw).2 hN, dig, Finset.filter_filter]
      congr 2
      ext π
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hπ, h1, rfl⟩; exact ⟨hπ, rfl, h1⟩
      · rintro ⟨hπ, rfl, h1⟩; exact ⟨hπ, h1, rfl⟩
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_allowed] at hπ ⊢
      exact hπ.1 v
  unfold fix2
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_mul]
  simp only [← Finset.card_filter]
  rw [Finset.sum_congr rfl fun v _ => step v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]

/-! ### 4. Decomposition of the number of cycles -/

section classes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cycles of `π` of length between `3` and `L`. -/
noncomputable def midCyc (L : ℕ) (π : Perm V) : Finset (Perm V) :=
  π.cycleFactorsFinset.filter fun σ => 3 ≤ σ.support.card ∧ σ.support.card ≤ L

lemma card_classes_le (π : Perm V) (hfix : ∀ v, π v ≠ v) (L : ℕ) (K : Finset (Finset V))
    (hK : ∀ c ∈ K, ∃ v, ∀ w, w ∈ c ↔ π.SameCycle v w) :
    K.card ≤ (univ.filter fun v => π (π v) = v).card + (midCyc L π).card +
      Fintype.card V / (L + 1) := by
  classical
  have hdisj : ∀ c1 ∈ K, ∀ c2 ∈ K, c1 ≠ c2 → Disjoint c1 c2 := by
    intro c1 h1 c2 h2 hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    apply hne
    obtain ⟨v1, e1⟩ := hK c1 h1
    obtain ⟨v2, e2⟩ := hK c2 h2
    have s1 := (e1 w).1 hw1
    have s2 := (e2 w).1 hw2
    ext u
    rw [e1, e2]
    constructor
    · intro hu; exact (s2.trans s1.symm).trans hu
    · intro hu; exact (s1.trans s2.symm).trans hu
  rw [← Finset.card_filter_add_card_filter_not (s := K) (fun c : Finset V => c.card ≤ 2)]
  rw [← Finset.card_filter_add_card_filter_not (s := K.filter fun c => ¬ c.card ≤ 2)
    (fun c : Finset V => c.card ≤ L)]
  have ha : (K.filter fun c => c.card ≤ 2).card ≤ (univ.filter fun v => π (π v) = v).card := by
    apply Finset.card_le_card_of_surjOn (fun v => univ.filter fun w => π.SameCycle v w)
    intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    obtain ⟨v, e⟩ := hK c hc.1
    refine ⟨v, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne
      have : 2 < c.card := by
        rw [Finset.two_lt_card_iff]
        refine ⟨v, π v, π (π v), (e _).2 (Perm.SameCycle.refl _ _),
          (e _).2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)),
          (e _).2 (Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2
            (Perm.SameCycle.refl _ _))), (hfix v).symm, fun h => hne h.symm,
          (hfix (π v)).symm⟩
      omega
    · ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (e w).symm
  have hb : ((K.filter fun c => ¬ c.card ≤ 2).filter fun c => c.card ≤ L).card ≤
      (midCyc L π).card := by
    apply Finset.card_le_card_of_surjOn (fun σ : Perm V => σ.support)
    intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hc
    obtain ⟨v, e⟩ := hK c hc.1.1
    have hv : v ∈ π.support := Perm.mem_support.2 (hfix v)
    have hsupp : (π.cycleOf v).support = c := by
      ext w
      rw [Perm.mem_support_cycleOf_iff, e]
      exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
    refine ⟨π.cycleOf v, ?_, hsupp⟩
    rw [Finset.mem_coe, midCyc, Finset.mem_filter, hsupp]
    refine ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hv, by omega, hc.2⟩
  have hc : ((K.filter fun c => ¬ c.card ≤ 2).filter fun c => ¬ c.card ≤ L).card * (L + 1) ≤
      Fintype.card V := by
    set B := (K.filter fun c => ¬ c.card ≤ 2).filter fun c => ¬ c.card ≤ L
    have hBK : B ⊆ K := fun c hc => (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1
    have h1 : B.card • (L + 1) ≤ ∑ c ∈ B, c.card := by
      apply Finset.card_nsmul_le_sum
      intro c hc
      have := (Finset.mem_filter.1 hc).2
      omega
    have h2 : ∑ c ∈ B, c.card = (B.biUnion id).card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro c1 h1 c2 h2 hne
        exact hdisj c1 (hBK h1) c2 (hBK h2) hne
    rw [smul_eq_mul] at h1
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := Finset.card_le_univ _
  have hc' := (Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).2 hc
  omega

lemma numCycles_le (π : Perm V) (hfix : ∀ v, π v ≠ v) (L : ℕ) :
    numCycles π ≤ (univ.filter fun v => π (π v) = v).card + (midCyc L π).card +
      Fintype.card V / (L + 1) := by
  unfold numCycles
  apply card_classes_le π hfix L
  intro c hc
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨v, fun w => by simp⟩

end classes

/-! ### 5. Brégman on the complement of a family of cycles -/

/-- `B = (d!)^(1/d)`. -/
noncomputable def bB (d : ℕ) : ℝ := ((d.factorial : ℕ) : ℝ) ^ ((1 : ℝ) / d)

lemma bB_pos (d : ℕ) : 0 < bB d := by
  unfold bB
  have : (0 : ℝ) < (d.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos d
  positivity

lemma rpow_split (d : ℕ) (n s : ℕ) :
    ((d.factorial : ℕ) : ℝ) ^ (((n : ℝ) - s) / d) = bB d ^ n * (bB d)⁻¹ ^ s := by
  have hf : (0 : ℝ) < (d.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos d
  rw [inv_pow, ← div_eq_mul_inv]
  unfold bB
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hf.le, ← Real.rpow_mul hf.le,
    ← Real.rpow_sub hf]
  congr 1
  ring

lemma breg_sub (hB : BregmanBound) (hd : 0 < d) (S : Finset (Perm (Fin d → Bool))) :
    (((allowed (Q d)).filter fun π => S ⊆ π.cycleFactorsFinset).card : ℝ) ≤
      bB d ^ (2 ^ d) * (bB d)⁻¹ ^ (∑ σ ∈ S, σ.support.card) := by
  classical
  set A := (allowed (Q d)).filter fun π => S ⊆ π.cycleFactorsFinset with hAdef
  rcases A.eq_empty_or_nonempty with hA | ⟨π0, hπ0⟩
  · rw [hA, Finset.card_empty, Nat.cast_zero]
    have := bB_pos d
    positivity
  have hS0 : S ⊆ π0.cycleFactorsFinset := (Finset.mem_filter.1 hπ0).2
  set W := S.biUnion (fun σ => σ.support) with hWdef
  have hW : W.card = ∑ σ ∈ S, σ.support.card := by
    apply Finset.card_biUnion
    intro σ hσ τ hτ hne
    exact (Perm.cycleFactorsFinset_pairwise_disjoint π0 (hS0 hσ) (hS0 hτ) hne).disjoint_support
  have hmemA : ∀ π ∈ A, π ∈ allowed (Q d) ∧ ∀ σ ∈ S, ∀ a ∈ σ.support, σ a = π a := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    exact ⟨hπ.1, fun σ hσ => (Perm.mem_cycleFactorsFinset_iff.1 (hπ.2 hσ)).2⟩
  have hinv : ∀ π ∈ A, ∀ x, (π x ∉ W ↔ x ∉ W) := by
    intro π hπ x
    obtain ⟨-, hS⟩ := hmemA π hπ
    rw [not_iff_not]
    simp only [hWdef, Finset.mem_biUnion]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      refine ⟨σ, hσ, ?_⟩
      have h1 : σ⁻¹ (π x) ∈ σ.support := by
        rw [← Perm.support_inv, Perm.apply_mem_support, Perm.support_inv]; exact hx
      have h2 : π (σ⁻¹ (π x)) = π x := by rw [← hS σ hσ _ h1]; simp
      rw [π.injective h2] at h1
      exact h1
    · rintro ⟨σ, hσ, hx⟩
      refine ⟨σ, hσ, ?_⟩
      rw [← hS σ hσ x hx]
      exact Perm.apply_mem_support.2 hx
  have hcardα : Fintype.card {x : Fin d → Bool // x ∉ W} = 2 ^ d - W.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    simp
  let R : {x : Fin d → Bool // x ∉ W} → {x : Fin d → Bool // x ∉ W} → Prop :=
    fun a b => (Q d).Adj a.1 b.1
  have hrow : ∀ a, (univ.filter (R a)).card ≤ d := by
    intro a
    calc (univ.filter (R a)).card ≤ (univ.filter ((Q d).Adj a.1)).card := by
          apply Finset.card_le_card_of_injOn Subtype.val
          · intro b hb
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, R] at hb ⊢
            exact hb
          · intro b _ c _ h
            exact Subtype.ext h
      _ = d := degree _
  have hbreg := hB {x : Fin d → Bool // x ∉ W} R d hd hrow
  have hle : A.card ≤ (univ.filter fun τ : Perm {x : Fin d → Bool // x ∉ W} =>
      ∀ a, R a (τ a)).card := by
    refine Finset.card_le_card_of_injOn
      (fun π => if h : π ∈ A then π.subtypePerm (fun x => hinv π h x) else 1) ?_ ?_
    · intro π hπ
      have hπ' : π ∈ A := hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, dif_pos hπ']
      intro a
      exact mem_allowed.1 (hmemA π hπ').1 a.1
    · intro π hπ π' hπ' h
      have hπA : π ∈ A := hπ
      have hπA' : π' ∈ A := hπ'
      simp only [dif_pos hπA, dif_pos hπA'] at h
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ W
      · obtain ⟨σ, hσ, hxσ⟩ := Finset.mem_biUnion.1 hx
        rw [← (hmemA π hπA).2 σ hσ x hxσ, ← (hmemA π' hπA').2 σ hσ x hxσ]
      · have := congrArg (fun τ : Perm {x : Fin d → Bool // x ∉ W} => (τ ⟨x, hx⟩).1) h
        simpa using this
  have hWle : W.card ≤ 2 ^ d := by
    calc W.card ≤ (univ : Finset (Fin d → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ d := by simp
  calc (A.card : ℝ) ≤ _ := Nat.cast_le.2 hle
    _ ≤ _ := hbreg
    _ = ((d.factorial : ℕ) : ℝ) ^ ((((2 ^ d : ℕ) : ℝ) - ((W.card : ℕ) : ℝ)) / d) := by
        rw [hcardα, Nat.cast_sub hWle]
    _ = _ := by rw [rpow_split, hW]

/-! ### 6. Expansion of `d^Z` -/

/-- The oriented cycles of `Q_d` with length in `[3, L]`. -/
noncomputable def Ucyc (d L : ℕ) : Finset (Perm (Fin d → Bool)) := by
  classical
  exact univ.filter fun σ => σ.IsCycle ∧ 3 ≤ σ.support.card ∧ σ.support.card ≤ L ∧
    ∀ a ∈ σ.support, (Q d).Adj a (σ a)

lemma mem_Ucyc {L : ℕ} {σ : Perm (Fin d → Bool)} : σ ∈ Ucyc d L ↔
    σ.IsCycle ∧ 3 ≤ σ.support.card ∧ σ.support.card ≤ L ∧ ∀ a ∈ σ.support, (Q d).Adj a (σ a) := by
  unfold Ucyc
  simp

lemma midCyc_sub {L : ℕ} {π : Perm (Fin d → Bool)} (hπ : π ∈ allowed (Q d)) :
    midCyc L π ⊆ Ucyc d L := by
  intro σ hσ
  rw [midCyc, Finset.mem_filter, Perm.mem_cycleFactorsFinset_iff] at hσ
  rw [mem_Ucyc]
  refine ⟨hσ.1.1, hσ.2.1, hσ.2.2, fun a ha => ?_⟩
  rw [hσ.1.2 a ha]
  exact mem_allowed.1 hπ a

lemma expand (hB : BregmanBound) (hd : 0 < d) (L : ℕ) :
    ∑ π ∈ allowed (Q d), (d : ℝ) ^ (midCyc L π).card ≤
      bB d ^ (2 ^ d) * Real.exp (∑ σ ∈ Ucyc d L, ((d : ℝ) - 1) * (bB d)⁻¹ ^ σ.support.card) := by
  classical
  set U := Ucyc d L
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb := bB_pos d
  -- step 1
  have h1 : ∀ π ∈ allowed (Q d), (d : ℝ) ^ (midCyc L π).card =
      ∑ S ∈ U.powerset, if S ⊆ midCyc L π then ((d : ℝ) - 1) ^ S.card else 0 := by
    intro π hπ
    have e1 : (d : ℝ) ^ (midCyc L π).card = ∏ _σ ∈ midCyc L π, (1 + ((d : ℝ) - 1)) := by
      rw [Finset.prod_const]; ring_nf
    rw [e1, Finset.prod_one_add, ← Finset.sum_filter]
    have e2 : U.powerset.filter (fun S => S ⊆ midCyc L π) = (midCyc L π).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (midCyc_sub hπ), h⟩⟩
    rw [e2]
    simp [Finset.prod_const]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ S ∈ U.powerset, (∑ π ∈ allowed (Q d),
      if S ⊆ midCyc L π then ((d : ℝ) - 1) ^ S.card else 0) ≤
      bB d ^ (2 ^ d) * ∏ σ ∈ S, (((d : ℝ) - 1) * (bB d)⁻¹ ^ σ.support.card) := by
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (((allowed (Q d)).filter fun π => S ⊆ midCyc L π).card : ℝ) ≤
        (((allowed (Q d)).filter fun π => S ⊆ π.cycleFactorsFinset).card : ℝ) := by
      apply Nat.cast_le.2
      apply Finset.card_le_card
      intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨hπ.1, hπ.2.trans (Finset.filter_subset _ _)⟩
    have hbs := breg_sub hB hd S
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (bB d ^ (2 ^ d) * (bB d)⁻¹ ^ (∑ σ ∈ S, σ.support.card)) * ((d : ℝ) - 1) ^ S.card := by
          apply mul_le_mul_of_nonneg_right (hc.trans hbs)
          positivity
      _ = _ := by ring
  calc _ ≤ ∑ S ∈ U.powerset, bB d ^ (2 ^ d) *
        ∏ σ ∈ S, (((d : ℝ) - 1) * (bB d)⁻¹ ^ σ.support.card) := Finset.sum_le_sum h2
    _ = bB d ^ (2 ^ d) * ∏ σ ∈ U, (1 + ((d : ℝ) - 1) * (bB d)⁻¹ ^ σ.support.card) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.prod_one_add_le_exp_sum
        intro σ
        positivity

/-! ### 7. Counting short cycles by their sequences of directions -/

/-- Sequences of directions in which each direction appears an even number of times. -/
def Wset (d ℓ : ℕ) : Finset (Fin ℓ → Fin d) :=
  univ.filter fun s => ∀ i, Even (univ.filter fun k => s k = i).card

/-- The direction of an edge `x — y`. -/
noncomputable def dir [NeZero d] (x y : Fin d → Bool) : Fin d := by
  classical
  exact if h : ∃ i, y = flip x i then Classical.choose h else 0

lemma flip_dir [NeZero d] {x y : Fin d → Bool} (h : (Q d).Adj x y) : y = flip x (dir x y) := by
  have h' := (adj_iff x y).1 h
  unfold dir
  rw [dif_pos h']
  exact Classical.choose_spec h'

/-- The sequence of directions of the walk `v, σ v, σ² v, …`. -/
noncomputable def dseq [NeZero d] (σ : Perm (Fin d → Bool)) (v : Fin d → Bool) (k : ℕ) : Fin d :=
  dir ((σ ^ k) v) ((σ ^ (k + 1)) v)

lemma walk_step [NeZero d] {σ : Perm (Fin d → Bool)}
    (hadj : ∀ a ∈ σ.support, (Q d).Adj a (σ a)) {v : Fin d → Bool} (hv : v ∈ σ.support) (k : ℕ) :
    (σ ^ (k + 1)) v = flip ((σ ^ k) v) (dseq σ v k) := by
  have h1 : (σ ^ (k + 1)) v = σ ((σ ^ k) v) := by rw [pow_succ', Perm.mul_apply]
  have hmem : (σ ^ k) v ∈ σ.support := Perm.pow_apply_mem_support.2 hv
  have := flip_dir (hadj _ hmem)
  unfold dseq
  rw [h1]
  exact this

lemma walk_par [NeZero d] {σ : Perm (Fin d → Bool)}
    (hadj : ∀ a ∈ σ.support, (Q d).Adj a (σ a)) {v : Fin d → Bool} (hv : v ∈ σ.support)
    (i : Fin d) (m : ℕ) :
    (σ ^ m) v i =
      if Even ((range m).filter fun k => dseq σ v k = i).card then v i else !v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [walk_step hadj hv m, Finset.range_add_one, Finset.filter_insert]
    unfold flip
    rw [Function.update_apply]
    set c := ((range m).filter fun k => dseq σ v k = i).card with hc
    by_cases h : dseq σ v m = i
    · have hm : m ∉ (range m).filter (fun k => dseq σ v k = i) := by simp
      rw [if_pos h, if_pos h.symm, Finset.card_insert_of_notMem hm, ← hc, h, ih]
      by_cases he : Even c <;> simp [he, Nat.even_add_one]
    · rw [if_neg h, if_neg (Ne.symm h), ih]

lemma pow_card_support {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (hσ : σ.IsCycle) : σ ^ σ.support.card = 1 := by
  rw [← hσ.orderOf]
  exact pow_orderOf_eq_one σ

lemma walk_even [NeZero d] {σ : Perm (Fin d → Bool)} (hσ : σ.IsCycle)
    (hadj : ∀ a ∈ σ.support, (Q d).Adj a (σ a)) {v : Fin d → Bool} (hv : v ∈ σ.support)
    (i : Fin d) : Even ((range σ.support.card).filter fun k => dseq σ v k = i).card := by
  have h := walk_par hadj hv i σ.support.card
  rw [pow_card_support hσ, Perm.one_apply] at h
  by_contra hne
  rw [if_neg hne] at h
  cases hvi : v i <;> simp [hvi] at h

lemma card_filter_fin (ℓ : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun k : Fin ℓ => p k.val).card = ((range ℓ).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if p k then 1 else 0) ℓ

lemma walk_eq [NeZero d] {σ τ : Perm (Fin d → Bool)}
    (hadjσ : ∀ a ∈ σ.support, (Q d).Adj a (σ a)) (hadjτ : ∀ a ∈ τ.support, (Q d).Adj a (τ a))
    {v : Fin d → Bool} (hvσ : v ∈ σ.support) (hvτ : v ∈ τ.support) (ℓ : ℕ)
    (h : ∀ k < ℓ, dseq σ v k = dseq τ v k) : ∀ k ≤ ℓ, (σ ^ k) v = (τ ^ k) v := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih => rw [walk_step hadjσ hvσ, walk_step hadjτ hvτ, ih (by omega), h k (by omega)]

lemma apply_eq_of_walk {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Perm α}
    (hσ : σ.IsCycle) {v : α} (hvσ : v ∈ σ.support)
    (h : ∀ k ≤ σ.support.card, (σ ^ k) v = (τ ^ k) v) {x : α} (hx : x ∈ σ.support) :
    σ x = τ x := by
  classical
  have hsc : σ.SameCycle v x := hσ.sameCycle (Perm.mem_support.1 hvσ) (Perm.mem_support.1 hx)
  obtain ⟨k, hk, hkx⟩ := hsc.exists_pow_eq_of_mem_support hvσ
  rw [hσ.cycleOf_eq (Perm.mem_support.1 hvσ)] at hk
  rw [← hkx, ← Perm.mul_apply, ← pow_succ', h (k + 1) (by omega), pow_succ', Perm.mul_apply,
    ← h k (by omega)]

lemma perm_eq_of_walk {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Perm α}
    (hσ : σ.IsCycle) (hτ : τ.IsCycle) {v : α} (hvσ : v ∈ σ.support) (hvτ : v ∈ τ.support)
    (hcard : σ.support.card = τ.support.card)
    (h : ∀ k ≤ σ.support.card, (σ ^ k) v = (τ ^ k) v) : σ = τ := by
  refine Equiv.ext fun x => ?_
  by_cases hx : x ∈ σ.support
  · exact apply_eq_of_walk hσ hvσ h hx
  · by_cases hx' : x ∈ τ.support
    · exact (apply_eq_of_walk hτ hvτ (fun k hk => (h k (hcard ▸ hk)).symm) hx').symm
    · rw [Perm.notMem_support.1 hx, Perm.notMem_support.1 hx']

lemma card_Uv_le [NeZero d] (L ℓ : ℕ) (v : Fin d → Bool) :
    (((Ucyc d L).filter fun σ => v ∈ σ.support).filter fun σ => σ.support.card = ℓ).card ≤
      (Wset d ℓ).card := by
  apply Finset.card_le_card_of_injOn (fun σ => fun k : Fin ℓ => dseq σ v k.val)
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Ucyc] at hσ
    obtain ⟨⟨⟨hcyc, -, -, hadj⟩, hv⟩, hℓ⟩ := hσ
    simp only [Wset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [card_filter_fin ℓ (fun k => dseq σ v k = i), ← hℓ]
    exact walk_even hcyc hadj hv i
  · intro σ hσ τ hτ h
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Ucyc] at hσ hτ
    obtain ⟨⟨⟨hcσ, -, -, hadjσ⟩, hvσ⟩, hℓσ⟩ := hσ
    obtain ⟨⟨⟨hcτ, -, -, hadjτ⟩, hvτ⟩, hℓτ⟩ := hτ
    have hseq : ∀ k < ℓ, dseq σ v k = dseq τ v k := fun k hk => congrFun h ⟨k, hk⟩
    have hw := walk_eq hadjσ hadjτ hvσ hvτ ℓ hseq
    exact perm_eq_of_walk hcσ hcτ hvσ hvτ (hℓσ.trans hℓτ.symm) (fun k hk => hw k (hℓσ ▸ hk))

lemma sum_Ucyc_le [NeZero d] (L : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∑ σ ∈ Ucyc d L, r ^ σ.support.card ≤
      2 ^ d * ∑ ℓ ∈ Icc 3 L, ((Wset d ℓ).card : ℝ) * r ^ ℓ := by
  classical
  calc ∑ σ ∈ Ucyc d L, r ^ σ.support.card
      ≤ ∑ σ ∈ Ucyc d L, ∑ v, if v ∈ σ.support then r ^ σ.support.card else 0 := by
        apply Finset.sum_le_sum
        intro σ hσ
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : (1 : ℝ) ≤ ((univ.filter fun v => v ∈ σ.support).card : ℝ) := by
          have h3 := (mem_Ucyc.1 hσ).2.1
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact_mod_cast (by omega : 1 ≤ σ.support.card)
        nlinarith [pow_nonneg hr σ.support.card]
    _ = ∑ v, ∑ σ ∈ (Ucyc d L).filter (fun σ => v ∈ σ.support), r ^ σ.support.card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ v : Fin d → Bool, ∑ ℓ ∈ Icc 3 L, ((Wset d ℓ).card : ℝ) * r ^ ℓ := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ.support.card) (t := Icc 3 L)]
        · apply Finset.sum_le_sum
          intro ℓ _
          rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]),
            Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
          exact_mod_cast card_Uv_le L ℓ v
        · intro σ hσ
          have := mem_Ucyc.1 (Finset.mem_filter.1 hσ).1
          simp only [Finset.mem_Icc]
          omega
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp

/-! ### 8. Number of closed sequences of directions: `≤ (2√(dℓ))^ℓ` -/

lemma Wset_odd {ℓ : ℕ} (h : ¬ Even ℓ) : Wset d ℓ = ∅ := by
  ext s
  simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hs
  apply h
  have e : ℓ = ∑ i, (univ.filter fun k => s k = i).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ)
      (fun k _ => Finset.mem_univ _)]
    simp
  rw [e]
  exact Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ (fun i _ => hs i)

/-- First occurrence of the value `s k`. -/
def first {ℓ : ℕ} (s : Fin ℓ → Fin d) (k : Fin ℓ) : Fin ℓ :=
  (univ.filter fun j => s j = s k).min' ⟨k, by simp⟩

lemma first_le {ℓ : ℕ} (s : Fin ℓ → Fin d) (k : Fin ℓ) : first s k ≤ k :=
  Finset.min'_le _ _ (by simp)

lemma s_first {ℓ : ℕ} (s : Fin ℓ → Fin d) (k : Fin ℓ) : s (first s k) = s k := by
  have := Finset.min'_mem (univ.filter fun j => s j = s k) ⟨k, by simp⟩
  exact (Finset.mem_filter.1 this).2

/-- Encoding: the value at a first occurrence, otherwise the position of the first occurrence. -/
def enc {ℓ : ℕ} (s : Fin ℓ → Fin d) (k : Fin ℓ) : Fin d ⊕ Fin ℓ :=
  if first s k = k then Sum.inl (s k) else Sum.inr (first s k)

lemma enc_inj {ℓ : ℕ} : Function.Injective (enc (d := d) (ℓ := ℓ)) := by
  intro s s' h
  suffices H : ∀ n, ∀ k : Fin ℓ, k.val = n → s k = s' k from funext fun k => H _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    have hk' := congrFun h k
    unfold enc at hk'
    by_cases h1 : first s k = k <;> by_cases h2 : first s' k = k
    · rw [if_pos h1, if_pos h2] at hk'; exact Sum.inl.inj hk'
    · rw [if_pos h1, if_neg h2] at hk'; exact absurd hk' (by simp)
    · rw [if_neg h1, if_pos h2] at hk'; exact absurd hk' (by simp)
    · rw [if_neg h1, if_neg h2] at hk'
      have hj : first s k = first s' k := Sum.inr.inj hk'
      have hlt : first s k < k := lt_of_le_of_ne (first_le s k) h1
      have hlt' : (first s k).val < n := by rw [← hk]; exact Fin.lt_iff_val_lt_val.1 hlt
      rw [← s_first s k, ← s_first s' k, ← hj]
      exact ih _ hlt' _ rfl

lemma card_first_le {ℓ : ℕ} (s : Fin ℓ → Fin d) (hs : s ∈ Wset d ℓ) :
    (univ.filter fun k => first s k = k).card * 2 ≤ ℓ := by
  have h1 : (univ.filter fun k => first s k = k).card ≤ (univ.image s).card := by
    apply Finset.card_le_card_of_injOn s
    · intro k _; simp
    · intro k hk k' hk' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      rw [← hk, ← hk']
      unfold first
      simp only [e]
  have h2 : (univ.image s).card * 2 ≤ ℓ := by
    have := Finset.card_eq_sum_card_image s univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    calc (univ.image s).card * 2 = (univ.image s).card • 2 := by rw [smul_eq_mul]
      _ ≤ ∑ b ∈ univ.image s, (univ.filter fun a => s a = b).card := ?_
      _ = ℓ := this.symm
    apply Finset.card_nsmul_le_sum
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    have hev := (Finset.mem_filter.1 hs).2 (s k)
    have hpos : 0 < (univ.filter fun j => s j = s k).card := Finset.card_pos.2 ⟨k, by simp⟩
    obtain ⟨m, hm⟩ := hev
    omega
  omega

lemma card_Wset_le {ℓ : ℕ} (t : ℝ) (ht : 1 ≤ t) :
    ((Wset d ℓ).card : ℝ) ≤ ((d : ℝ) * t⁻¹ + ℓ * t) ^ ℓ := by
  classical
  set w : Fin d ⊕ Fin ℓ → ℝ := Sum.elim (fun _ => t⁻¹) (fun _ => t) with hwdef
  have ht0 : 0 < t := by linarith
  have hw : ∀ x, 0 ≤ w x := by
    intro x; cases x <;> simp [w] <;> positivity
  have key : ∀ s ∈ Wset d ℓ, (1 : ℝ) ≤ ∏ k, w (enc s k) := by
    intro s hs
    have e : ∀ k, w (enc s k) = if first s k = k then t⁻¹ else t := by
      intro k; unfold enc; split_ifs <;> rfl
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hab := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
      (fun k => first s k = k)
    rw [Finset.card_univ, Fintype.card_fin] at hab
    have ha := card_first_le s hs
    have hle : t ^ (univ.filter fun k => first s k = k).card ≤
        t ^ (univ.filter fun k => ¬ first s k = k).card := pow_le_pow_right₀ ht (by omega)
    calc (1 : ℝ) = t⁻¹ ^ (univ.filter fun k => first s k = k).card *
          t ^ (univ.filter fun k => first s k = k).card := by
            rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  calc ((Wset d ℓ).card : ℝ) = ∑ s ∈ Wset d ℓ, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ Wset d ℓ, ∏ k, w (enc s k) := Finset.sum_le_sum key
    _ = ∑ u ∈ (Wset d ℓ).image enc, ∏ k, w (u k) := by
        rw [Finset.sum_image (fun s _ s' _ h => enc_inj h)]
    _ ≤ ∑ u : Fin ℓ → Fin d ⊕ Fin ℓ, ∏ k, w (u k) :=
        Finset.sum_le_univ_sum_of_nonneg (fun u => Finset.prod_nonneg fun k _ => hw _)
    _ = (∑ x, w x) ^ ℓ := (Fintype.sum_pow w ℓ).symm
    _ = _ := by simp [w, Fintype.sum_sum_type]

/-! ### 9. Summation over the lengths -/

lemma aux_pow (n : ℕ) : (n + 4) ^ 2 ≤ 16 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc (n + 1 + 4) ^ 2 ≤ 2 * (n + 4) ^ 2 := by
          have h1 : (n + 1 + 4) ^ 2 = (n + 4) ^ 2 + 2 * (n + 4) + 1 := by ring
          have h2 : 4 * (n + 4) ≤ (n + 4) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
          omega
      _ ≤ 2 * (16 * 2 ^ n) := by omega
      _ = 16 * 2 ^ (n + 1) := by ring

lemma term_bound {ℓ : ℕ} (hd : 0 < d) (hℓ4 : 4 ≤ ℓ) (hℓ : 576 * ℓ ≤ d) :
    ((Wset d ℓ).card : ℝ) * (3 / d) ^ ℓ ≤ 331776 / (d : ℝ) ^ 2 * (1 / 2) ^ ℓ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓd : (ℓ : ℝ) ≤ d := by exact_mod_cast (by omega : ℓ ≤ d)
  have hℓd' : (576 : ℝ) * ℓ ≤ d := by exact_mod_cast hℓ
  set t := Real.sqrt (d / ℓ) with htdef
  have ht2 : t ^ 2 = d / ℓ := Real.sq_sqrt (by positivity)
  have ht1 : 1 ≤ t := by
    rw [htdef, Real.one_le_sqrt]
    rw [le_div_iff₀ hℓR]; linarith
  have ht0 : 0 < t := by linarith
  have hW := card_Wset_le (d := d) (ℓ := ℓ) t ht1
  have hdt : (d : ℝ) * t⁻¹ = ℓ * t := by
    have : (d : ℝ) = ℓ * t ^ 2 := by rw [ht2]; field_simp
    rw [this]; field_simp
  set y := 6 * ℓ * t / d with hydef
  have hy : ((d : ℝ) * t⁻¹ + ℓ * t) * (3 / d) = y := by
    rw [hdt, hydef]; ring
  have hy2 : y ^ 2 = 36 * ℓ / d := by
    rw [hydef, div_pow, mul_pow, ht2]; field_simp; ring
  have hy0 : 0 ≤ y := by positivity
  have hy4 : y ≤ 1 / 4 := by
    have : y ^ 2 ≤ 1 / 16 := by
      rw [hy2, div_le_iff₀ hdR]; linarith
    nlinarith
  have h1 : ((Wset d ℓ).card : ℝ) * (3 / d) ^ ℓ ≤ y ^ ℓ := by
    rw [← hy, mul_pow]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  refine h1.trans ?_
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 4 := ⟨ℓ - 4, by omega⟩
  set q : ℝ := (1 / 2) ^ n with hqdef
  have hq0 : 0 ≤ q := by positivity
  have h2n : (2 : ℝ) ^ n * q = 1 := by rw [hqdef, ← mul_pow]; norm_num
  have hA : ((n : ℝ) + 4) ^ 2 * q ≤ 16 := by
    have key : ((n : ℝ) + 4) ^ 2 ≤ 16 * 2 ^ n := by exact_mod_cast aux_pow n
    calc ((n : ℝ) + 4) ^ 2 * q ≤ 16 * 2 ^ n * q := mul_le_mul_of_nonneg_right key hq0
      _ = 16 := by rw [mul_assoc, h2n, mul_one]
  have hyn : y ^ n ≤ q * q := by
    calc y ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ hy0 hy4 n
      _ = q * q := by rw [hqdef, ← mul_pow]; norm_num
  calc y ^ (n + 4) = y ^ n * (y ^ 2) ^ 2 := by ring
    _ ≤ (q * q) * (36 * ((n + 4 : ℕ) : ℝ) / d) ^ 2 := by
        rw [hy2]
        exact mul_le_mul_of_nonneg_right hyn (by positivity)
    _ = 1296 * q * (((n : ℝ) + 4) ^ 2 * q) / (d : ℝ) ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 1296 * q * 16 / (d : ℝ) ^ 2 := by
        gcongr
    _ = 331776 / (d : ℝ) ^ 2 * (1 / 2) ^ (n + 4) := by
        rw [pow_add, ← hqdef]; field_simp; ring

lemma sumW_bound {L : ℕ} (hd : 0 < d) (hL : 576 * L ≤ d) :
    ∑ ℓ ∈ Icc 3 L, ((Wset d ℓ).card : ℝ) * (3 / d) ^ ℓ ≤ 663552 / (d : ℝ) ^ 2 := by
  calc _ ≤ ∑ ℓ ∈ Icc 3 L, 331776 / (d : ℝ) ^ 2 * (1 / 2) ^ ℓ := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        by_cases h3 : ℓ = 3
        · subst h3
          rw [Wset_odd (by decide)]
          simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
          positivity
        · exact term_bound hd (by omega) (by nlinarith)
    _ ≤ ∑ ℓ ∈ range (L + 1), 331776 / (d : ℝ) ^ 2 * (1 / 2) ^ ℓ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ℓ h
          simp only [Finset.mem_Icc, Finset.mem_range] at h ⊢
          omega
        · intros; positivity
    _ = 331776 / (d : ℝ) ^ 2 * ∑ ℓ ∈ range (L + 1), (1 / 2 : ℝ) ^ ℓ := by
        rw [Finset.mul_sum]
    _ ≤ 331776 / (d : ℝ) ^ 2 * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = _ := by ring

/-! ### 10. Stirling, van der Waerden, Jensen -/

lemma factorial_le_stirling (n : ℕ) (hn : 0 < n) :
    ((n.factorial : ℕ) : ℝ) ≤ Real.exp 1 * n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have hpos : 0 < √(2 * N) * (N / Real.exp 1) ^ (m + 1) := by
    have : 0 < 2 * N := by linarith
    positivity
  rw [div_le_iff₀ hpos] at h
  refine h.trans ?_
  have hs : √(2 * N) = √2 * √N := Real.sqrt_mul (by norm_num) N
  have hsN : √N ≤ N := by
    calc √N ≤ √(N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq (by linarith)
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [hs]
  calc Real.exp 1 / √2 * (√2 * √N * (N / Real.exp 1) ^ (m + 1))
      = Real.exp 1 * √N * (N / Real.exp 1) ^ (m + 1) := by field_simp
    _ ≤ Real.exp 1 * N * (N / Real.exp 1) ^ (m + 1) := by gcongr

lemma log_factorial_le (n : ℕ) (hn : 0 < n) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ 1 + Real.log n + n * (Real.log n - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log _ ≤ Real.log (Real.exp 1 * n * (n / Real.exp 1) ^ n) :=
        Real.log_le_log hf (factorial_le_stirling n hn)
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_div (by positivity) (by positivity),
        Real.log_exp]

lemma log_bB_le (hd : 0 < d) : Real.log (bB d) ≤ (1 + Real.log d) / d + (Real.log d - 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (0 : ℝ) < ((d.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
  unfold bB
  rw [Real.log_rpow hf]
  have key : (1 : ℝ) / d * Real.log ((d.factorial : ℕ) : ℝ) ≤
      1 / d * (1 + Real.log d + d * (Real.log d - 1)) :=
    mul_le_mul_of_nonneg_left (log_factorial_le d hd) (by positivity)
  calc _ ≤ _ := key
    _ = _ := by field_simp

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

lemma bB_ge (hd : 0 < d) : (d : ℝ) / Real.exp 1 ≤ bB d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (0 : ℝ) < ((d.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h1 : ((d : ℝ) / Real.exp 1) ^ d ≤ ((d.factorial : ℕ) : ℝ) := by
    have := Real.pow_div_factorial_le_exp (d : ℝ) (le_of_lt hdR) d
    rw [div_le_iff₀ hf] at this
    rw [div_pow, div_le_iff₀ (by positivity), Real.exp_one_pow, mul_comm]
    exact this
  unfold bB
  calc (d : ℝ) / Real.exp 1 = (((d : ℝ) / Real.exp 1) ^ d) ^ ((1 : ℝ) / d) := by
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)

lemma bB_inv_le (hd : 0 < d) : (bB d)⁻¹ ≤ 3 / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  calc (bB d)⁻¹ ≤ ((d : ℝ) / Real.exp 1)⁻¹ := inv_anti₀ (by positivity) (bB_ge hd)
    _ = Real.exp 1 / d := by rw [inv_div]
    _ ≤ 3 / d := by gcongr; exact exp_one_le_three

lemma vdw_Q (hV : VdWBound) (d : ℕ) :
    ((d : ℝ) / Real.exp 1) ^ (2 ^ d) ≤ (allowed (Q d)).card := by
  have := hV (Fin d → Bool) (Q d).Adj d (fun a => degree a) (fun b => degree' b)
  simpa [allowed, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this

lemma jensen {ι : Type*} (A : Finset ι) (hA : 0 < A.card) (f : ι → ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ i ∈ A, (f i : ℝ)) * Real.log a ≤
      A.card * Real.log ((∑ i ∈ A, a ^ f i) / A.card) := by
  have hAr : (0 : ℝ) < A.card := by exact_mod_cast hA
  have h := convexOn_exp.map_sum_le (t := A) (w := fun _ => 1 / (A.card : ℝ))
    (p := fun i => (f i : ℝ) * Real.log a) (fun i _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∀ i, Real.exp ((f i : ℝ) * Real.log a) = a ^ f i := fun i => by
    rw [Real.exp_nat_mul, Real.exp_log ha]
  simp only [e1] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h2
  calc (∑ i ∈ A, (f i : ℝ)) * Real.log a
      = A.card * (1 / A.card * ∑ i ∈ A, (f i : ℝ) * Real.log a) := by
        rw [← mul_assoc, mul_one_div_cancel hAr.ne', one_mul, Finset.sum_mul]
    _ ≤ A.card * Real.log (1 / A.card * ∑ i ∈ A, a ^ f i) := by gcongr
    _ = _ := by rw [one_div_mul_eq_div]

/-! ### 11. Assembly -/

theorem main (hB : BregmanBound) (hV : VdWBound) (d : ℕ) (hd3 : 3 ≤ d) :
    (∑ π ∈ allowed (Q d), (numCycles π : ℝ)) ≤
      700000 * (2 ^ d / d) * (allowed (Q d)).card := by
  have hd : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  set N := (allowed (Q d)).card with hNdef
  set L := d / 576 with hLdef
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hdpos : (0 : ℝ) < d := by linarith
  have hlog1 : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hdpos]; linarith [exp_one_le_three]
  have hvdw := vdw_Q hV d
  have hNR : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hvdw
  have hN : 0 < N := by exact_mod_cast hNR
  set V : ℝ := (2 : ℝ) ^ d with hVdef
  have hVpos : 0 < V := by positivity
  -- 1. pointwise bound
  have hpt : ∀ π ∈ allowed (Q d),
      (numCycles π : ℝ) ≤ fix2 π + (midCyc L π).card + V / (L + 1) := by
    intro π hπ
    have hfix : ∀ v, π v ≠ v := fun v => ((mem_allowed.1 hπ) v).ne.symm
    have h := numCycles_le π hfix L
    have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
    rw [hcard] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hdiv : ((2 ^ d / (L + 1) : ℕ) : ℝ) ≤ V / (L + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ d) (n := L + 1)
      push_cast at this
      exact this
    unfold fix2
    linarith
  -- 2. digons
  have hfix2 : (∑ π ∈ allowed (Q d), (fix2 π : ℝ)) = V * N / d := by
    have h := sum_fix2 hN
    have h' : ((∑ π ∈ allowed (Q d), fix2 π : ℕ) : ℝ) * d = (2 : ℝ) ^ d * N := by
      exact_mod_cast h
    push_cast at h'
    rw [eq_div_iff hdpos.ne']
    linarith
  -- 3. cycles of length in [3, L]
  have hX : ∑ σ ∈ Ucyc d L, ((d : ℝ) - 1) * (bB d)⁻¹ ^ σ.support.card ≤ 663552 * V / d := by
    rw [← Finset.mul_sum]
    have h1 : ∑ σ ∈ Ucyc d L, (bB d)⁻¹ ^ σ.support.card ≤
        ∑ σ ∈ Ucyc d L, (3 / (d : ℝ)) ^ σ.support.card := by
      apply Finset.sum_le_sum
      intro σ _
      exact pow_le_pow_left₀ (inv_nonneg.2 (bB_pos d).le) (bB_inv_le hd) _
    have h2 := sum_Ucyc_le (d := d) L (3 / (d : ℝ)) (by positivity)
    have h3 := sumW_bound (L := L) hd (by omega)
    have h4 : ∑ σ ∈ Ucyc d L, (bB d)⁻¹ ^ σ.support.card ≤ V * (663552 / (d : ℝ) ^ 2) :=
      h1.trans (h2.trans (by gcongr))
    calc ((d : ℝ) - 1) * ∑ σ ∈ Ucyc d L, (bB d)⁻¹ ^ σ.support.card
        ≤ (d : ℝ) * (V * (663552 / (d : ℝ) ^ 2)) := by
          apply mul_le_mul (by linarith) h4 (Finset.sum_nonneg fun σ _ => by
            have := bB_pos d; positivity) (by positivity)
      _ = 663552 * V / d := by field_simp
  have hexp := expand hB hd L
  have hJ := jensen (allowed (Q d)) hN (fun π => (midCyc L π).card) d hdpos
  have hS : 0 < ∑ π ∈ allowed (Q d), (d : ℝ) ^ (midCyc L π).card :=
    Finset.sum_pos (fun π _ => by positivity) (Finset.card_pos.1 hN)
  have hlogsum : Real.log ((∑ π ∈ allowed (Q d), (d : ℝ) ^ (midCyc L π).card) / N) ≤
      V * (1 + Real.log d) / d + 663552 * V / d := by
    rw [Real.log_div hS.ne' hNR.ne']
    have h1 := Real.log_le_log hS hexp
    have hb := bB_pos d
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h1
    have h2 : ((2 ^ d : ℕ) : ℝ) * Real.log (bB d) ≤
        V * ((1 + Real.log d) / d + (Real.log d - 1)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (log_bB_le hd) hVpos.le
    have h3 : V * (Real.log d - 1) ≤ Real.log N := by
      have := Real.log_le_log (by positivity) hvdw
      rw [Real.log_pow, Real.log_div hdpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
      push_cast at this
      linarith
    have e : V * (1 + Real.log d) / d = V * ((1 + Real.log d) / d) := by ring
    rw [e]
    nlinarith
  have hZ : (∑ π ∈ allowed (Q d), ((midCyc L π).card : ℝ)) ≤ 663554 * (V * N / d) := by
    set A := V * N / d with hA
    have hApos : 0 < A := by positivity
    have h1 : (∑ π ∈ allowed (Q d), ((midCyc L π).card : ℝ)) * Real.log d ≤
        N * (V * (1 + Real.log d) / d + 663552 * V / d) :=
      hJ.trans (mul_le_mul_of_nonneg_left hlogsum hNR.le)
    have e1 : (N : ℝ) * (V * (1 + Real.log d) / d + 663552 * V / d) =
        A * (663553 + Real.log d) := by
      rw [hA]; ring
    rw [e1] at h1
    have h2 : A * (663553 + Real.log d) ≤ (663554 * A) * Real.log d := by nlinarith
    have hlogpos : 0 < Real.log d := by linarith
    exact le_of_mul_le_mul_right (h1.trans h2) hlogpos
  -- 4. long cycles
  have hLd : (d : ℝ) ≤ 576 * (L + 1) := by
    have : d ≤ 576 * (L + 1) := by omega
    exact_mod_cast this
  have hbig : V / (L + 1) ≤ 576 * V / d := by
    rw [div_le_div_iff₀ (by positivity) hdpos]
    nlinarith
  -- conclusion
  calc (∑ π ∈ allowed (Q d), (numCycles π : ℝ))
      ≤ ∑ π ∈ allowed (Q d), ((fix2 π : ℝ) + (midCyc L π).card + V / (L + 1)) :=
        Finset.sum_le_sum hpt
    _ = (∑ π ∈ allowed (Q d), (fix2 π : ℝ)) +
          (∑ π ∈ allowed (Q d), ((midCyc L π).card : ℝ)) + N * (V / (L + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * N / d + 663554 * (V * N / d) + N * (576 * V / d) := by
        rw [hfix2]
        gcongr
    _ ≤ 700000 * (2 ^ d / d) * N := by
        rw [← hVdef]
        have : 0 ≤ V * N / d := by positivity
        have e : V * N / d + 663554 * (V * N / d) + N * (576 * V / d) =
            664131 * (V * N / d) := by ring
        have e2 : 700000 * (V / d) * N = 700000 * (V * N / d) := by ring
        rw [e, e2]
        linarith

end CycleCount

/-- Sum form of the bound: the sum of the numbers of cycles over the allowed permutations is at most `C · 2^d / d` times their
number. -/
theorem cycle_count_bound (hB : BregmanBound) (hV : VdWBound) :
    ∃ C : ℝ, ∃ d0 : ℕ, ∀ d ≥ d0,
      (∑ π ∈ allowed (Q d), (numCycles π : ℝ)) ≤ C * (2 ^ d / d) * (allowed (Q d)).card :=
  ⟨700000, 3, fun d hd => CycleCount.main hB hV d hd⟩

end GrayCodes
