module

public import HamiltonDecompositions.HamZeroMain

/-!
# The Gaussian representation for a matrix which is not symmetric

`Lac Ω = ∑ ∏ Ω` over the sets of arcs without directed cycle such that every vertex has at most one arc out and one arc in. For
`Ω` with zero diagonal, zero row sums and zero column sums,

  `Lac Ω = det (1 - Ω) · mom · Xf Γ K`,

with `K = Ω (1 - Ω)⁻¹` and `Γ = W (1 + W)⁻¹`, `W` the block matrix of `Ω` and its transpose. This is `HamiltonDecompositions.rep`
(`HamZeroStep.lean`), where `Ω` is symmetric; only the covariance `W` changes. The value at the empty set shows that `mom ≠ 0`.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Matrix
open OneFactorizations.ClusterExpansion (haf haf_wick haf_zero E mom gs hs us Bd Adm2 conv ind e1)
open HamiltonDecompositions HamiltonDecompositions.HamZero
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- The sum over the sets of arcs without cycle. -/
def Lac (Ω : Matrix (Fin N) (Fin N) ℂ) : ℂ := ∑ E ∈ acArcs, ∏ q ∈ E, Ω q.1 q.2

/-- The covariance: `E a_x b_y = Ω x y`. -/
def Wn (Ω : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
  (fromBlocks 0 Ω Ωᵀ 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section Wn
variable (Ω : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N)

@[simp] lemma Wn_00 : Wn Ω (s0 i) (s0 j) = 0 := by simp [Wn, symm_s0]
@[simp] lemma Wn_01 : Wn Ω (s0 i) (s1 j) = Ω i j := by simp [Wn, symm_s0, symm_s1]
@[simp] lemma Wn_10 : Wn Ω (s1 i) (s0 j) = Ω j i := by simp [Wn, symm_s0, symm_s1]
@[simp] lemma Wn_11 : Wn Ω (s1 i) (s1 j) = 0 := by simp [Wn, symm_s1]

end Wn

lemma Wn_symm (Ω : Matrix (Fin N) (Fin N) ℂ) (a b : Fin (N + N)) : Wn Ω a b = Wn Ω b a := by
  induction a using site_ind <;> induction b using site_ind <;> simp

lemma Wn_row_zero {Ω : Matrix (Fin N) (Fin N) ℂ} (hr : ∀ a, ∑ b, Ω a b = 0) (hc : ∀ b, ∑ a, Ω a b = 0) (d : Fin (N + N)) :
    ∑ c, Wn Ω c d = 0 := by
  induction d using site_ind <;> rw [sum_sites] <;> simp [hr, hc]

lemma sum_sq_transpose (Ω : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) : ∑ a, ‖(Ωᵀ *ᵥ x) a‖ ^ 2 ≤ ‖Ω‖ ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  have h := sum_sq_mulVec Ωᴴ (fun a => star (x a))
  rw [l2_opNorm_conjTranspose] at h
  have e1 : ∀ a, ‖(Ωᴴ *ᵥ fun a => star (x a)) a‖ = ‖(Ωᵀ *ᵥ x) a‖ := by
    intro a
    have : (Ωᴴ *ᵥ fun a => star (x a)) a = star ((Ωᵀ *ᵥ x) a) := by
      simp only [mulVec, dotProduct, star_sum, star_mul', conjTranspose_apply, transpose_apply]
    rw [this, norm_star]
  simp only [e1, norm_star] at h
  exact h

lemma norm_Wn (Ω : Matrix (Fin N) (Fin N) ℂ) : ‖Wn Ω‖ ≤ ‖Ω‖ := by
  refine norm_le_of_mulVec _ (norm_nonneg _) fun x => ?_
  set x0 : Fin N → ℂ := fun i => x (s0 i) with hx0
  set x1 : Fin N → ℂ := fun i => x (s1 i) with hx1
  have e0 : ∀ i, (Wn Ω *ᵥ x) (s0 i) = (Ω *ᵥ x1) i := fun i => by
    simp only [mulVec, dotProduct, sum_sites, Wn_00, Wn_01, zero_mul, sum_const_zero, zero_add, hx1]
  have e1' : ∀ i, (Wn Ω *ᵥ x) (s1 i) = (Ωᵀ *ᵥ x0) i := fun i => by
    simp only [mulVec, dotProduct, sum_sites, Wn_10, Wn_11, zero_mul, sum_const_zero, add_zero, hx0, transpose_apply]
  rw [sum_sites, sum_sites (fun a => ‖x a‖ ^ 2)]
  simp only [e0, e1']
  refine (add_le_add (sum_sq_mulVec Ω x1) (sum_sq_transpose Ω x0)).trans_eq ?_
  simp only [hx0, hx1]
  ring

lemma Wn_row {Ω : Matrix (Fin N) (Fin N) ℂ} {T : ℝ} (h : ∀ a, ∑ b, ‖Ω a b‖ ≤ T) (h' : ∀ b, ∑ a, ‖Ω a b‖ ≤ T) (a : Fin (N + N)) :
    ∑ b, ‖Wn Ω a b‖ ≤ T := by
  induction a using site_ind <;> rw [sum_sites]
  · simpa using h _
  · simpa using h' _

/-! ## The expectation of `∏ (1 + a) (1 + b)` -/

/-- Wick's formula at one site, for a set of sites. -/
lemma haf_step' {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (hs : ∀ a b, W a b = W b a) (U : Finset (Fin M)) {c : Fin M} (hc : c ∈ U) :
    haf W (ind U) = ∑ d ∈ U.erase c, W c d * haf W (ind ((U.erase c).erase d)) := by
  have h1 : ind U = ind (U.erase c) + e1 c := by
    funext a
    by_cases ha : a = c
    · subst ha; simp [ind, e1, hc]
    · simp [ind, e1, ha]
  have z : ∑ d, W c d * (ind (U.erase c) d : ℂ) * haf W (ind (U.erase c) - e1 d) =
      ∑ d ∈ U.erase c, W c d * (ind (U.erase c) d : ℂ) * haf W (ind (U.erase c) - e1 d) := by
    symm
    refine sum_subset (subset_univ _) fun d _ hd => ?_
    have : ind (U.erase c) d = 0 := by simp only [ind, if_neg hd]
    rw [this, Nat.cast_zero, mul_zero, zero_mul]
  rw [h1, haf_wick _ hs, z]
  refine sum_congr rfl fun d hd => ?_
  have h2 : ind (U.erase c) d = 1 := by simp only [ind, if_pos hd]
  have h3 : ind (U.erase c) - e1 d = ind ((U.erase c).erase d) := by
    funext a
    by_cases ha : a = d
    · subst ha
      simp [ind, e1, hd]
    · simp [ind, e1, ha]
  rw [h2, h3, Nat.cast_one, mul_one]

lemma haf_Un (Ω : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ v, Ω v v = 0) (A B : Finset (Fin N)) :
    haf (Wn Ω) (ind (USet A B)) = MAB Ω A B := by
  induction A using Finset.strongInduction generalizing B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [MAB_empty]
      split_ifs with hB
      · have : ind (USet (∅ : Finset (Fin N)) B) = 0 := by
          funext x
          simp [ind, USet, hB]
        rw [this]; exact haf_zero _
      · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hB
        rw [haf_step' (Wn Ω) (Wn_symm Ω) (USet ∅ B) ((mem_U1 _ _ _).2 hb)]
        refine sum_eq_zero fun d hd' => ?_
        obtain ⟨-, hdU⟩ := mem_erase.1 hd'
        have : Wn Ω (s1 b) d = 0 := by
          unfold USet at hdU
          rw [image_empty, empty_union, mem_image] at hdU
          obtain ⟨j, -, rfl⟩ := hdU
          exact Wn_11 _ _ _
        rw [this, zero_mul]
    · have hc : s0 a ∈ USet A B := (mem_U0 _ _ _).2 ha
      have himg : (USet A B).erase (s0 a) = USet (A.erase a) B := by
        ext x
        induction x using site_ind with
        | h0 i => simp [mem_U0, s0_inj.eq_iff]
        | h1 i => simp [mem_U1, s1_ne_s0]
      have himg1 : ∀ b, (USet (A.erase a) B).erase (s1 b) = USet (A.erase a) (B.erase b) := by
        intro b
        ext x
        induction x using site_ind with
        | h0 i => simp [mem_U0, s0_ne_s1]
        | h1 i => simp [mem_U1, s1_inj.eq_iff]
      rw [haf_step' (Wn Ω) (Wn_symm Ω) _ hc, himg, MAB_step Ω hd A B ha]
      unfold USet
      rw [sum_union, sum_image s0_inj.injOn, sum_image s1_inj.injOn]
      · rw [sum_eq_zero fun i _ => by rw [Wn_00, zero_mul], zero_add]
        refine sum_congr rfl fun b _ => ?_
        rw [Wn_01]
        change Ω a b * haf (Wn Ω) (ind ((USet (A.erase a) B).erase (s1 b))) = _
        rw [himg1, ih _ (erase_ssubset ha)]
      · refine disjoint_left.2 fun x h h' => ?_
        obtain ⟨i, -, rfl⟩ := mem_image.1 h
        obtain ⟨j, -, h''⟩ := mem_image.1 h'
        exact s1_ne_s0 _ _ h''

/-- `E_W ∏_{v ∈ T} (1 + a_v) (1 + b_v) = PI(T)`. -/
lemma E_Wn (Ω : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ v, Ω v v = 0) (T : Finset (Fin N)) :
    E (Wn Ω) (fun a => if vtx a ∈ T then cOne else d0) = PI Ω T := by
  set φ : Fin (N + N) → ℕ → ℂ := fun a => if vtx a ∈ T then cOne else d0 with hφ
  set I : Finset (Finset (Fin N) × Finset (Fin N)) := T.powerset ×ˢ T.powerset with hI
  have hinj : Set.InjOn (fun p : Finset (Fin N) × Finset (Fin N) => ind (USet p.1 p.2)) I := by
    intro p _ q _ h
    have key : ∀ x, x ∈ USet p.1 p.2 ↔ x ∈ USet q.1 q.2 := fun x => by
      have := congrFun h x
      unfold ind at this
      by_cases h1 : x ∈ USet p.1 p.2 <;> by_cases h2 : x ∈ USet q.1 q.2 <;> simp_all
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
    · rw [← mem_U0 p.1 p.2, ← mem_U0 q.1 q.2, key]
    · rw [← mem_U1 p.1 p.2, ← mem_U1 q.1 q.2, key]
  have hval : ∀ p ∈ I, (∏ a, φ a (ind (USet p.1 p.2) a)) * haf (Wn Ω) (ind (USet p.1 p.2)) = MAB Ω p.1 p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_powerset] at h1 h2
    have : ∀ a, φ a (ind (USet p.1 p.2) a) = 1 := by
      intro a
      have hsub : a ∈ USet p.1 p.2 → vtx a ∈ T := by
        induction a using site_ind with
        | h0 i => rw [mem_U0, vtx_s0]; exact fun h => h1 h
        | h1 i => rw [mem_U1, vtx_s1]; exact fun h => h2 h
      simp only [hφ]
      unfold ind
      by_cases hU : a ∈ USet p.1 p.2
      · rw [if_pos hU, if_pos (hsub hU)]; rfl
      · rw [if_neg hU]
        split_ifs
        · rfl
        · exact Pi.single_eq_same _ _
    rw [prod_eq_one fun a _ => this a, one_mul, haf_Un Ω hd]
  have hsupp : ∀ n : Fin (N + N) → ℕ, n ∉ I.image (fun p => ind (USet p.1 p.2)) →
      (∏ a, φ a (n a)) * haf (Wn Ω) n = 0 := by
    intro n hn
    by_contra h0
    have h1 := prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
    have hle : ∀ a, n a ≤ 1 ∧ (n a = 1 → vtx a ∈ T) := by
      intro a
      have h2 := h1 a (mem_univ a)
      simp only [hφ] at h2
      split_ifs at h2 with hT
      · refine ⟨?_, fun _ => hT⟩
        by_contra h3
        exact h2 (by unfold cOne OneFactorizations.ClusterExpansion.one; rw [if_neg h3])
      · have : n a = 0 := by
          by_contra h3
          exact h2 (Pi.single_eq_of_ne h3 _)
        omega
    refine hn (mem_image.2 ⟨(univ.filter fun i => n (s0 i) = 1, univ.filter fun i => n (s1 i) = 1), ?_, ?_⟩)
    · refine mem_product.2 ⟨mem_powerset.2 fun i hi => ?_, mem_powerset.2 fun i hi => ?_⟩
      · have := (hle (s0 i)).2 (mem_filter.1 hi).2
        rwa [vtx_s0] at this
      · have := (hle (s1 i)).2 (mem_filter.1 hi).2
        rwa [vtx_s1] at this
    · funext a
      have := (hle a).1
      induction a using site_ind with
      | h0 i =>
        simp only [ind, mem_U0, mem_filter, mem_univ, true_and]
        split_ifs <;> omega
      | h1 i =>
        simp only [ind, mem_U1, mem_filter, mem_univ, true_and]
        split_ifs <;> omega
  unfold E
  rw [tsum_eq_sum hsupp, sum_image hinj, sum_congr rfl hval]
  unfold PI
  rw [← sum_fiberwise_of_maps_to (g := fun D : Finset (Fin N × Fin N) => (D.image Prod.fst, D.image Prod.snd))
    (t := I)]
  swap
  · intro D hD
    obtain ⟨h, -⟩ := mem_arcsIn.1 hD
    refine mem_product.2 ⟨mem_powerset.2 fun x hx => ?_, mem_powerset.2 fun x hx => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (h q hq).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (h q hq).2
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  rw [mem_powerset] at h1 h2
  unfold MAB
  refine sum_congr ?_ fun _ _ => rfl
  ext D
  rw [mem_filter, mem_filter, mem_arcsIn, mem_arcsIn, Prod.ext_iff]
  constructor
  · rintro ⟨⟨-, hP⟩, e1', e2'⟩
    refine ⟨⟨fun q hq => ⟨h1 ?_, h2 ?_⟩, hP⟩, e1', e2'⟩
    · rw [← e1']; exact mem_image_of_mem _ hq
    · rw [← e2']; exact mem_image_of_mem _ hq
  · rintro ⟨⟨-, hP⟩, e1', e2'⟩
    exact ⟨⟨fun q _ => ⟨mem_univ _, mem_univ _⟩, hP⟩, e1', e2'⟩

/-! ## The representation -/

section rep
variable (Ω K : Matrix (Fin N) (Fin N) ℂ) (Γ : Fin (N + N) → Fin (N + N) → ℂ) (hd : ∀ v, Ω v v = 0)
  (hr : ∀ a, ∑ b, Ω a b = 0) (hc : ∀ b, ∑ a, Ω a b = 0) (hΓs : ∀ a b, Γ a b = Γ b a)
  {δ ρ : ℝ} (hδ : 0 < δ) (hW : Bd (Wn Ω) δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
  (hsolve : ∀ y v : Fin (N + N) → ℂ, (∀ c, y c = ∑ d, Wn Ω c d * (v d - y d)) → ∀ c, y c = ∑ d, Γ c d * v d)

include hd hr hc hΓs hδ hW hρ hρ0 hρ1 hsolve

lemma PI_compl (R : Finset (Fin N)) : PI Ω Rᶜ = mom (Wn Ω) gs 0 * E Γ (phiH us hs univ R 0) := by
  rw [← E_Wn Ω hd]
  set f : Fin (N + N) → ℕ → ℂ := fun a => if vtx a ∈ Rᶜ then cOne else d0 with hf
  have hfh : ∀ a, conv (f a) hs = phiH us hs univ R 0 a := by
    intro a
    unfold phiH
    by_cases h : vtx a ∈ R
    · rw [if_pos h]
      simp only [hf, mem_compl, h, not_true_eq_false, if_false, conv_d0]
    · rw [if_neg h, if_pos (mem_univ _)]
      simp only [hf, mem_compl, h, not_false_eq_true, if_true, conv_one_hs]
  have hf1 : ∀ a, Adm2 ρ (f a) := fun a => by
    simp only [hf]; split_ifs
    exacts [adm2_one' ρ, adm2_d0 ρ]
  have hf2 : ∀ a, Adm2 ρ (conv (f a) hs) := fun a => by
    by_cases h : vtx a ∈ R
    · simp only [hf, mem_compl, h, not_true_eq_false, if_false, conv_d0]
      exact adm2_hs hρ0.le hρ1
    · simp only [hf, mem_compl, h, not_false_eq_true, if_true, conv_one_hs]
      exact adm2_us hρ0.le hρ1
  rw [E_tilt (Wn Ω) Γ (Wn_symm Ω) hΓs (Wn_row_zero hr hc) hδ hW hρ hρ0 hρ1 hsolve f hf1 hf2, funext hfh]

/-- The factor `mom` does not vanish: `PI` of the empty set is `1`. -/
lemma mom_ne_zero : mom (Wn Ω) gs 0 ≠ 0 := by
  have h := PI_compl Ω Γ hd hr hc hΓs hδ hW hρ hρ0 hρ1 hsolve univ
  have one : PI Ω (univ : Finset (Fin N))ᶜ = 1 := by
    have e : arcsIn ((univ : Finset (Fin N))ᶜ) = {∅} := by
      ext D
      rw [mem_arcsIn, mem_singleton, compl_univ]
      constructor
      · rintro ⟨h, -⟩
        exact eq_empty_of_forall_notMem fun q hq => absurd (h q hq).1 (notMem_empty _)
      · rintro rfl
        exact ⟨by simp, by simp, by simp, by simp⟩
    unfold PI
    rw [e, sum_singleton, prod_empty]
  intro h0
  rw [one, h0, zero_mul] at h
  exact one_ne_zero h

lemma repn (hK : (1 - Ω) * (1 + K) = 1) : Lac Ω = (1 - Ω).det * mom (Wn Ω) gs 0 * Xf Γ K univ := by
  set Q : Finset (Fin N) → ℂ := fun R => E Γ (phiH us hs univ R 0) with hQ
  have hPI : ∀ R : Finset (Fin N), PI Ω Rᶜ = mom (Wn Ω) gs 0 * Q R :=
    PI_compl Ω Γ hd hr hc hΓs hδ hW hρ hρ0 hρ1 hsolve
  have hdet : ∀ R : Finset (Fin N), (-1 : ℂ) ^ R.card *
      ((1 - Ω).det * ∑ S ∈ univ.filter (fun S => R ⊆ S), dK K S) = (Matrix.of fun i j : R => -Ω i.1 j.1).det := by
    intro R
    have e : (Matrix.of fun i j : R => -Ω i.1 j.1) = -(Matrix.of fun i j : R => Ω i.1 j.1) := rfl
    rw [e, det_neg, Fintype.card_coe]
    congr 1
    exact sum_det_above Ω K hK R
  have hL : Lac Ω = ∑ R : Finset (Fin N), (Matrix.of fun i j : R => -Ω i.1 j.1).det * PI Ω Rᶜ := (sum_det_PI_arcs Ω hd).symm
  rw [hL]
  have hX : Xf Γ K univ = ∑ R : Finset (Fin N), (-1 : ℂ) ^ R.card * Q R * ∑ S ∈ univ.filter (fun S => R ⊆ S), dK K S := by
    unfold Xf
    simp only [mul_sum, sum_filter]
    rw [powerset_univ, sum_comm' (t' := univ) (s' := fun R => univ.filter fun S => R ⊆ S)]
    · refine sum_congr rfl fun R _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split_ifs
      · simp only [hQ]; ring
      · rw [mul_zero]
    · intro S R
      simp [mem_powerset]
  rw [hX, mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [hPI, ← hdet R]
  ring

end rep

end

end HamBip.Zero
