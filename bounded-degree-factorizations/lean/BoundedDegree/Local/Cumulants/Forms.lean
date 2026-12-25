module

public import BoundedDegree.Local.Cumulants.Counting

@[expose] public section

/-!
# The sums over shapes with `r` marks, their derivative and bounds; the normalised counts
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v : ℕ}

/-- The sign and the orientation factor. -/
def cst' (τ : Fin n → Bool) : ℂ := (1 / 2 : ℂ) ^ n * (-1) ^ ncst τ

lemma norm_cst' (τ : Fin n → Bool) : ‖cst' τ‖ ≤ 1 := by
  unfold cst'
  rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  exact pow_le_one₀ (norm_nonneg _) (by norm_num)

/-- The shapes on `v` vertices, with `r` marks. -/
def Tv (j a : ℕ) (N n r v : ℕ) (x : ℂ) (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) : ℂ :=
  (v.factorial : ℂ)⁻¹ * ∑ τ : Fin n → Bool, ∑ s ∈ shapes n v,
    (∑ b : Fin r → Fin v, kap (mu j a x) (items τ s b)) * cst' τ * U τ s

lemma Tv_zero {x : ℂ} (h0 : psi j a x ≠ 0) (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) :
    Tv j a N n 0 v x U = (v.factorial : ℂ)⁻¹ * ∑ τ : Fin n → Bool, ∑ s ∈ shapes n v,
      kap (mu j a x) (fun i => Sum.inl (lk τ s i)) * cst' τ * U τ s := by
  unfold Tv
  refine congrArg _ (sum_congr rfl fun τ _ => sum_congr rfl fun s _ => ?_)
  congr 2
  rw [Fintype.sum_unique]
  have := kap_equiv (mu_zero h0) (items τ s (default : Fin 0 → Fin v)) (Equiv.sumEmpty (Fin n) (Fin 0)).symm
  rw [← this]
  rfl

/-- **The derivative in `x` adds a mark.** -/
lemma hasDerivAt_Tv (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) (hn : 0 < n)
    (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) :
    HasDerivAt (fun y => Tv j a N n r v y U) (Tv j a N n (r + 1) v x U) x := by
  have : Nonempty (Fin n ⊕ Fin r) := ⟨Sum.inl ⟨0, hn⟩⟩
  unfold Tv
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun τ _ => HasDerivAt.fun_sum fun s _ =>
    HasDerivAt.mul_const (HasDerivAt.mul_const ?_ _) _)
  have h : HasDerivAt (fun y => ∑ b : Fin r → Fin v, kap (mu j a y) (items τ s b))
      (∑ b : Fin r → Fin v, ∑ u : Fin v, kap (mu j a x) (addm (items τ s b) u)) x :=
    HasDerivAt.fun_sum fun b _ => hasDerivAt_kap hp2 hψ (items τ s b)
  refine h.congr_deriv ?_
  -- reindex the marks
  let e : Fin n ⊕ Fin (r + 1) ≃ Option (Fin n ⊕ Fin r) :=
    (Equiv.sumCongr (Equiv.refl _) finSuccEquivLast).trans
      { toFun := fun o => match o with
          | .inl i => some (.inl i)
          | .inr none => none
          | .inr (some k) => some (.inr k)
        invFun := fun o => match o with
          | some (.inl i) => .inl i
          | none => .inr none
          | some (.inr k) => .inr (some k)
        left_inv := fun o => by rcases o with i | (_ | k) <;> rfl
        right_inv := fun o => by rcases o with _ | (i | k) <;> rfl }
  have h1 : ∀ (b : Fin r → Fin v) (u : Fin v),
      kap (mu j a x) (addm (items τ s b) u) = kap (mu j a x) (items τ s (Fin.snoc b u)) := by
    intro b u
    have h2 : items τ s (Fin.snoc b u) = addm (items τ s b) u ∘ e := by
      funext o
      rcases o with i | k
      · rfl
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · simp [items, addm, e]
        · simp [items, addm, e]
    rw [h2, kap_equiv (mu_zero hψ)]
  simp only [h1]
  rw [← Fintype.sum_prod_type' (f := fun (b : Fin r → Fin v) (u : Fin v) =>
    kap (mu j a x) (items τ s (Fin.snoc b u)))]
  exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin v)) _ _ fun p => rfl

/-! ## Bounds -/

/-- Bound for one cumulant. -/
def Bk (K Q : ℝ) (L : ℕ) : ℝ := ∑ m ∈ range (L + 5), bnd (K ^ (2 * L) * Q ^ (2 * L + 4)) m

lemma Bk_nonneg {K Q : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (L : ℕ) : 0 ≤ Bk K Q L :=
  sum_nonneg fun _ _ => bnd_nonneg (by positivity) _

lemma norm_kap_le {K Q : ℝ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) {L : ℕ} (hnL : n ≤ L) (hr : r ≤ 4)
    (hv : v ≤ 2 * n) {x : ℂ} (h0 : psi j a x ≠ 0) (hmu : ∀ q, ‖mu j a x q‖ ≤ K * Q ^ q)
    (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (b : Fin r → Fin v) :
    ‖kap (mu j a x) (items τ s b)‖ ≤ Bk K Q L := by
  have hP : 0 ≤ K ^ (2 * L) * Q ^ (2 * L + 4) := by
    have : 0 ≤ K := zero_le_one.trans hK
    have : 0 ≤ Q := zero_le_one.trans hQ
    positivity
  have hM : ∀ B ⊆ univ, ‖Mf (momS (mu j a x)) (items τ s b) B‖ ≤ K ^ (2 * L) * Q ^ (2 * L + 4) := by
    intro B _
    rw [Mf_momS]
    split_ifs
    swap
    · rwa [norm_zero]
    rw [norm_prod]
    have h1 : ∏ u, ‖mu j a x (dg (items τ s b) B u)‖
        ≤ ∏ u, (if dg (items τ s b) B u = 0 then 1 else K) * Q ^ dg (items τ s b) B u := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
      split_ifs with h
      · rw [h, mu_zero h0]; simp
      · exact hmu _
    refine h1.trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hQ ?_) (by have := zero_le_one.trans hQ; positivity)
      (by have := zero_le_one.trans hK; positivity)
    · have h01 : ∀ u : Fin v, (if dg (items τ s b) B u = 0 then (1 : ℝ) else K) ≤ K := fun u => by
        split_ifs
        exacts [hK, le_rfl]
      have h00 : ∀ u : Fin v, (0 : ℝ) ≤ (if dg (items τ s b) B u = 0 then (1 : ℝ) else K) := fun u => by
        split_ifs
        exacts [zero_le_one, zero_le_one.trans hK]
      refine (prod_le_prod₀ (g := fun _ => K) (fun u _ => h00 u) fun u _ => h01 u).trans ?_
      rw [prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hK (by omega)
    · refine (sum_le_sum fun u _ => ?_ : ∑ u, dg (items τ s b) B u ≤ ∑ u, dg (items τ s b) univ u).trans ?_
      · exact sum_le_sum_of_subset (subset_univ _)
      · rw [sum_dg]; omega
  refine (norm_cum_le _ hP univ hM).trans ?_
  unfold Bk
  refine single_le_sum (fun m _ => bnd_nonneg hP m) (mem_range.2 ?_)
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The total weight of the shapes. -/
def Wt (K Q : ℝ) (L n r v : ℕ) : ℝ :=
  ∑ _τ : Fin n → Bool, ∑ _s ∈ shapes n v, ∑ _b : Fin r → Fin v, Bk K Q L

lemma norm_Tv_le {K Q : ℝ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) {L : ℕ} (hnL : n ≤ L) (hr : r ≤ 4)
    (hv : v ≤ 2 * n) {x : ℂ} (h0 : psi j a x ≠ 0) (hmu : ∀ q, ‖mu j a x q‖ ≤ K * Q ^ q)
    (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v,
      kap (mu j a x) (items τ s b) ≠ 0 → ‖U τ s‖ ≤ M) :
    ‖Tv j a N n r v x U‖ ≤ Wt K Q L n r v * M := by
  have hB : 0 ≤ Bk K Q L := Bk_nonneg (zero_le_one.trans hK) (zero_le_one.trans hQ) L
  unfold Tv Wt
  rw [norm_mul]
  have h1 : ‖(v.factorial : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast v.factorial_pos)
  refine (mul_le_mul h1 le_rfl (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  simp only [sum_mul (s := (univ : Finset (Fin n → Bool)))]
  refine (norm_sum_le _ _).trans (sum_le_sum fun τ _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  have hsurj := (mem_filter.1 hs).2
  rw [sum_mul, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  by_cases hk : kap (mu j a x) (items τ s b) = 0
  · rw [hk, zero_mul, zero_mul, norm_zero]
    exact mul_nonneg hB hM
  rw [norm_mul, norm_mul]
  refine mul_le_mul ?_ (hU τ s hsurj b hk) (norm_nonneg _) hB
  refine (mul_le_mul (norm_kap_le hK hQ hnL hr hv h0 hmu τ s b) (norm_cst' τ) (norm_nonneg _) hB).trans ?_
  rw [mul_one]

lemma Tv_sub (x : ℂ) (U U' : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) :
    Tv j a N n r v x U - Tv j a N n r v x U' = Tv j a N n r v x (fun τ s => U τ s - U' τ s) := by
  unfold Tv
  rw [← mul_sub, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun τ _ => ?_)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

lemma Tv_congr (x : ℂ) {U U' : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ}
    (h : ∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v,
      kap (mu j a x) (items τ s b) ≠ 0 → U τ s = U' τ s) :
    Tv j a N n r v x U = Tv j a N n r v x U' := by
  unfold Tv
  refine congrArg _ (sum_congr rfl fun τ _ => sum_congr rfl fun s hs => ?_)
  simp only [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases hk : kap (mu j a x) (items τ s b) = 0
  · simp [hk]
  · rw [h τ s (mem_filter.1 hs).2 b hk]

/-! ## The normalised counts `N^z T` and `N^z t` -/

/-- `N^z t_F`. -/
def Nt (N j : ℕ) {n v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : ℝ :=
  (N : ℝ) ^ (pat τ s).z * (pat τ s).t N j

/-- Adjacency links are not loops. -/
def NoLoop {n v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : Prop :=
  ∀ i, τ i = true → s (i, 0) ≠ s (i, 1)

lemma noLoop_of_kap {m : ℕ → ℂ} {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} {b : Fin r → Fin v}
    (hk : kap m (items τ s b) ≠ 0) : NoLoop τ s := fun i hi he =>
  kap_no_loop _ hk (Sum.inl i) _ ((apair_items τ s b i _).2 ⟨hi, rfl⟩) (Sym2.mk_isDiag_iff.2 he)

/-- The adjacency pairs are distinct. -/
def AdjInj {n v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : Prop :=
  Set.InjOn (fun i => s(s (i, 0), s (i, 1))) (univ.filter fun i => τ i = true : Finset (Fin n))

lemma pat_m (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : (pat τ s).m = n - ncst τ := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  have e : (pat τ s).m = (univ.filter fun i => τ i = true).card := by
    refine (List.length_map _).trans ?_
    rw [card_def, filter_val,
      show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
    simp [Multiset.filter_coe]
  unfold ncst
  omega

lemma ncst_le (τ : Fin n → Bool) : ncst τ ≤ n :=
  (card_filter_le _ _).trans (by simp)

lemma pat_l (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : (pat τ s).l = ncst τ := by
  refine (List.length_map _).trans ?_
  unfold ncst
  rw [card_def, filter_val,
    show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
  simp [Multiset.filter_coe]

lemma pat_z (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) :
    (pat τ s).z = if n = v - 1 then 1 else 0 := by
  unfold Pattern.z
  rw [pat_m, pat_l, Nat.sub_add_cancel (ncst_le τ)]
  rfl

lemma pat_H (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : (pat τ s).H = apairs τ s := by
  have key : List.toFinset (List.map (fun p : Fin v × Fin v => s(p.1, p.2))
      (((List.finRange n).filter fun i => τ i).map fun i => (s (i, 0), s (i, 1))))
      = apairs τ s := by
    unfold apairs
    ext e
    rw [List.mem_toFinset, mem_image, List.map_map, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, mem_filter.2 ⟨mem_univ _, (List.mem_filter.1 hi).2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, (mem_filter.1 hi).2⟩, rfl⟩
  unfold Pattern.H
  convert key using 2 <;> rfl

lemma pat_u (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : (pat τ s).u = (apairs τ s).card := by
  unfold Pattern.u
  rw [pat_H]
  rfl

lemma pat_hasLoop {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (h : NoLoop τ s) :
    ¬(pat τ s).hasLoop := by
  rintro ⟨p, hp, he⟩
  change p ∈ (((List.finRange n).filter fun i => τ i).map fun i => (s (i, 0), s (i, 1))) at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  exact h i (List.mem_filter.1 hi).2 he

lemma apairs_card {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (h : AdjInj τ s) :
    (apairs τ s).card = n - ncst τ := by
  unfold apairs
  rw [card_image_of_injOn h]
  have h' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h'
  unfold ncst
  omega

/-- A connected shape satisfies the deterministic bound. -/
lemma NT_nonneg (G : SimpleGraph (Fin N)) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) :
    0 ≤ NT G j n v τ s := by
  unfold NT Pattern.T
  refine mul_nonneg (by positivity) ?_
  split_ifs
  · exact le_rfl
  refine div_nonneg (sum_nonneg fun f _ => List.prod_nonneg fun x hx => ?_) (by positivity)
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> norm_num

lemma prod_adjL (G : SimpleGraph (Fin N)) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v)
    (f : Fin v → Fin N) :
    ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
      = if ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0 := by
  have h : ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
      = ∏ i ∈ univ.filter (fun i => τ i = true),
          if G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0 := by
    simp only [pat, List.map_map]
    rw [prod_eq_multiset_prod, filter_val,
      show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
    simp [Multiset.filter_coe, Function.comp_def]
  rw [h, prod_boole]
  simp only [mem_filter, mem_univ, true_and]

lemma NT_le (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N)
    (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv0 : 0 < v) (hv : v ≤ n + 1) : NT G j n v τ s ≤ N / (j : ℝ) ^ (n + 1 - v) := by
  have : Nonempty (Fin v) := ⟨⟨0, hv0⟩⟩
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le hj' (by exact_mod_cast hjN)
  have h := placements_le G hG hj hjN (fun i => τ i = true) (fun i => s (i, 0)) (fun i => s (i, 1)) hc
    (by simpa using hv)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  unfold NT Pattern.T
  split_ifs with hl
  · rw [mul_zero]; positivity
  have hm : (univ.filter fun i => τ i = true).card = (pat τ s).m := by
    have h' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h'
    rw [pat_m]
    unfold ncst
    omega
  have hlc : (univ.filter fun i => ¬τ i = true).card = (pat τ s).l := by
    rw [pat_l]
    unfold ncst
    simp only [Bool.not_eq_true]
  have hsum : ∑ f : Fin v ↪ Fin N,
        ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
      ≤ ((univ.filter fun f : Fin v → Fin N =>
          ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1)))).card : ℝ) := by
    rw [sum_congr rfl fun (f : Fin v ↪ Fin N) _ => prod_adjL G τ s f, sum_boole]
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun f => ⇑f) (fun f hf => ?_)
      fun f _ g _ h => DFunLike.coe_injective h)
    rw [mem_coe, mem_filter] at hf ⊢
    exact ⟨mem_univ _, hf.2⟩
  rw [← hm, ← hlc]
  refine le_trans ?_ h
  rw [pow_add, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  generalize hC : (Nat.cast (Finset.card _) : ℝ) = C at h
  have hsum' : ∑ f : Fin v ↪ Fin N,
      ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod ≤ C := by
    rw [← hC]
    refine hsum.trans (le_of_eq ?_)
    congr!
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum'
    (show (0 : ℝ) ≤ (N : ℝ) ^ (pat τ s).z by positivity))
    (show (0 : ℝ) ≤ (j : ℝ) ^ (univ.filter fun i => τ i = true).card
      * (N : ℝ) ^ (univ.filter fun i => ¬τ i = true).card by positivity)
  refine this.trans (le_of_eq ?_)
  ring

/-- A shape is one of the patterns of the family. -/
lemma dev_ge (G : SimpleGraph (Fin N)) (L : ℕ) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hnL : n ≤ L) (hv : v ≤ L + 1) (hcon : (pat τ s).Connected) (hl : ¬(pat τ s).hasLoop)
    (had : (pat τ s).Admissible) : |NT G j n v τ s - Nt N j τ s| ≤ (N : ℝ) ^ (pat τ s).z * devL L N j G := by
  set F := pat τ s with hF
  have hmn : F.m + F.l = n := by
    rw [hF, pat_m, pat_l, Nat.sub_add_cancel (ncst_le τ)]
  have hfam : ∃ i : FamIdx L, fam L i = F := by
    have key : ∀ (w : ℕ) (A B : List (Fin w × Fin w)), w ≤ L + 1 → A.length ≤ L → B.length ≤ L →
        ∃ D : PatData L, D.toPattern = (⟨w, A, B⟩ : Pattern) := by
      intro w A B hw hA hB
      refine ⟨⟨(⟨w, by omega⟩, ⟨A.length, by omega⟩, ⟨B.length, by omega⟩), (A.get, B.get)⟩, ?_⟩
      unfold PatData.toPattern
      simp only [List.ofFn_get]
    obtain ⟨D, hD⟩ := key F.v F.adjL F.cstL hv (by have := hmn; unfold Pattern.m at this; omega)
      (by have := hmn; unfold Pattern.l at this; omega)
    refine ⟨⟨D, ?_⟩, hD⟩
    rw [hD]
    exact ⟨by change F.m + F.l ≤ L; omega, hcon, hl, had⟩
  obtain ⟨i, hi⟩ := hfam
  have h1 : |F.T N j G - F.t N j| ≤ devL L N j G := by
    rw [← hi]
    exact single_le_sum (f := fun i => |(fam L i).T N j G - (fam L i).t N j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
  unfold NT Nt
  rw [← hF, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ F.z)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma pat_connected {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (hs : Function.Surjective s)
    (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1))) (hv0 : 0 < v) : (pat τ s).Connected := by
  unfold Pattern.Connected
  set H : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet
    {e | ∃ p ∈ (pat τ s).adjL ++ (pat τ s).cstL, s(p.1, p.2) = e} with hH
  change H.Connected
  have : Nonempty (Fin v) := ⟨⟨0, hv0⟩⟩
  refine ⟨fun x y => ?_⟩
  have hmem : ∀ i, (s (i, 0), s (i, 1)) ∈ (pat τ s).adjL ++ (pat τ s).cstL := by
    intro i
    refine List.mem_append.2 ?_
    cases hi : τ i
    · refine Or.inr (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, by simp [hi]⟩, rfl⟩)
    · exact Or.inl (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, by simp [hi]⟩, rfl⟩)
  have hP : ∀ i, H.Reachable x (s (i, 0)) ↔ H.Reachable x (s (i, 1)) := by
    intro i
    rcases eq_or_ne (s (i, 0)) (s (i, 1)) with he | hne
    · rw [he]
    have hadj : H.Adj (s (i, 0)) (s (i, 1)) := by
      rw [hH, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, hmem i, rfl⟩, hne⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  exact hc (fun z => H.Reachable x z) hP ⟨x, .refl x⟩ y

/-- `N^z t` for an admissible shape without loop. -/
lemma Nt_eq (hN : 0 < N) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (hl : NoLoop τ s) :
    Nt N j τ s = (N.descFactorial v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (apairs τ s).card
      / ((j : ℝ) ^ (n - ncst τ) * (N : ℝ) ^ ncst τ)
      * (1 - (pat τ s).iota * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ))) := by
  unfold Nt Pattern.t
  rw [if_neg (pat_hasLoop hl), pat_u, pat_m, pat_l]
  change (N : ℝ) ^ (pat τ s).z * ((N.descFactorial v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (apairs τ s).card
      / ((j : ℝ) ^ (n - ncst τ) * (N : ℝ) ^ (ncst τ + (pat τ s).z))
      * (1 - (pat τ s).iota * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)))) = _
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (N : ℝ) ^ (pat τ s).z ≠ 0 := pow_ne_zero _ hN'
  rw [pow_add]
  field_simp

end

end BoundedDegree.Local
