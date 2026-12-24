module

public import DenseHost.Steps
public import DenseHost.Switch.Spectral
public import DenseHost.Inclusion.Motif

@[expose] public section

/-!
# Tools for the exceptional mass (Sections 9.3 and 10)

Matchings as `1`-factors, the removal of a matching from a factor, the size of `(2n-1)!!`, and the two counting facts
used by the second moment of the new copies of a motif.
-/

namespace DenseHost.Exceptional

open Finset Matrix Equiv OneFactorizations DenseHost.Switch DenseHost.Motifs
open scoped Classical

noncomputable section

variable {N v j g : ℕ}

/-! ## Matchings -/

/-- The graph of an involution without fixed points. -/
def mg (σ : Perm (Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u w => σ u = w

lemma mg_adj {σ : Perm (Fin N)} (hσ : σ ∈ matchings N) {u w : Fin N} : (mg σ).Adj u w ↔ σ u = w := by
  have h : IsMatching σ := (mem_filter.1 hσ).2
  unfold mg
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h1 | h1⟩
    · exact h1
    · rw [← h1, h.2]
  · intro h1
    exact ⟨fun e => h.1 u (h1.trans e.symm), Or.inl h1⟩

/-- The perfect matchings of `K`, as involutions. -/
def pm (K : SimpleGraph (Fin N)) : Finset (Perm (Fin N)) := (matchings N).filter fun σ => ∀ u, K.Adj u (σ u)

lemma mem_pm {σ : Perm (Fin N)} {K : SimpleGraph (Fin N)} : σ ∈ pm K ↔ σ ∈ matchings N ∧ ∀ u, K.Adj u (σ u) := by
  unfold pm
  rw [mem_filter]

lemma card_pm (K : SimpleGraph (Fin N)) : (pm K).card = Z K := by
  unfold pm Z
  congr

lemma mg_le {σ : Perm (Fin N)} {K : SimpleGraph (Fin N)} (hσ : σ ∈ pm K) : mg σ ≤ K := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  intro u w h
  rw [mg_adj h1] at h
  exact h ▸ h2 u

lemma mg_regular {σ : Perm (Fin N)} (hσ : σ ∈ matchings N) : IsRegular (mg σ) 1 := by
  intro u
  rw [card_eq_one]
  refine ⟨σ u, ?_⟩
  ext w
  rw [mem_filter, mem_singleton, mg_adj hσ]
  exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩

lemma mg_injOn {σ τ : Perm (Fin N)} (hσ : σ ∈ matchings N) (hτ : τ ∈ matchings N) (h : mg σ = mg τ) : σ = τ := by
  refine Equiv.ext fun u => ?_
  have h1 : (mg σ).Adj u (σ u) := (mg_adj hσ).2 rfl
  rw [h, mg_adj hτ] at h1
  exact h1.symm

/-- A `1`-regular graph is the graph of a matching. -/
lemma exists_mg {A : SimpleGraph (Fin N)} (hA : IsRegular A 1) : ∃ σ ∈ matchings N, mg σ = A := by
  have h : ∀ u, ∃ w, ∀ x, A.Adj u x ↔ x = w := by
    intro u
    obtain ⟨w, hw⟩ := card_eq_one.1 (hA u)
    refine ⟨w, fun x => ?_⟩
    have := Finset.ext_iff.1 hw x
    simpa using this
  choose f hf using h
  have hadj : ∀ u, A.Adj u (f u) := fun u => (hf u _).2 rfl
  have hinv : ∀ u, f (f u) = u := fun u => ((hf (f u) u).1 (hadj u).symm).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin N), ∀ u, σ u = f u := ⟨⟨f, f, hinv, hinv⟩, fun _ => rfl⟩
  have hm : σ ∈ matchings N := by
    refine mem_filter.2 ⟨mem_univ _, fun u => ?_, fun u => ?_⟩
    · rw [hσ]; exact (hadj u).ne.symm
    · rw [hσ, hσ, hinv]
  refine ⟨σ, hm, ?_⟩
  ext u w
  rw [mg_adj hm, hσ, hf u w]
  exact eq_comm

lemma card_factors_one (K : SimpleGraph (Fin N)) (P : SimpleGraph (Fin N) → Prop) [DecidablePred P] :
    ((factors K 1).filter P).card = ((pm K).filter fun σ => P (mg σ)).card := by
  symm
  refine card_bij (fun σ _ => mg σ) (fun σ hσ => ?_) (fun σ hσ τ hτ h => ?_) fun A hA => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    refine mem_filter.2 ⟨mem_factors.2 ⟨isRegular_iff.1 (mg_regular (mem_filter.1 h1).1), mg_le h1⟩, h2⟩
  · exact mg_injOn (mem_filter.1 (mem_filter.1 hσ).1).1 (mem_filter.1 (mem_filter.1 hτ).1).1 h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hA
    obtain ⟨h3, h4⟩ := mem_factors.1 h1
    obtain ⟨σ, hσ, rfl⟩ := exists_mg (isRegular_iff.2 h3)
    refine ⟨σ, mem_filter.2 ⟨mem_filter.2 ⟨hσ, fun u => h4 ((mg_adj hσ).2 rfl)⟩, h2⟩, rfl⟩

lemma tuples_one (K : SimpleGraph (Fin N)) : tuples K 1 = Z K := by
  rw [← card_pm]
  unfold tuples
  refine card_bij (fun F _ => F 0) (fun F hF => ?_) (fun F _ F' _ h => ?_) fun σ hσ => ?_
  · obtain ⟨-, hp, ha⟩ := mem_filter.1 hF
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hp.1 0⟩, ha 0⟩
  · funext i
    rw [Subsingleton.elim i 0]
    exact h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    refine ⟨fun _ => σ, mem_filter.2 ⟨mem_univ _, ⟨fun _ => (mem_filter.1 h1).2, fun a b h => ?_⟩, fun _ => h2⟩, rfl⟩
    exact absurd (Subsingleton.elim a b) h

/-! ## Removing and adding a matching -/

lemma deg_sdiff {G H : SimpleGraph (Fin N)} (hG : IsRegular G g) (hH : IsRegular H j) (h : H ≤ G) :
    IsRegular (G \ H) (g - j) := by
  intro u
  have e : univ.filter ((G \ H).Adj u) = univ.filter (G.Adj u) \ univ.filter (H.Adj u) := by
    ext w; simp
  have hs : univ.filter (H.Adj u) ⊆ univ.filter (G.Adj u) := fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact h hw
  have h1 := card_sdiff_of_subset hs
  rw [hG u, hH u] at h1
  convert h1 using 2
  convert e

lemma deg_sup {H M : SimpleGraph (Fin N)} (hH : IsRegular H j) (hM : IsRegular M 1) (h : Disjoint H M) :
    IsRegular (H ⊔ M) (j + 1) := by
  intro u
  have e : univ.filter ((H ⊔ M).Adj u) = univ.filter (H.Adj u) ∪ univ.filter (M.Adj u) := by
    ext w; simp
  have hd : Disjoint (univ.filter (H.Adj u)) (univ.filter (M.Adj u)) :=
    disjoint_filter.2 fun w _ h1 h2 => h.le_bot (show (H ⊓ M).Adj u w from ⟨h1, h2⟩)
  have h1 := card_union_of_disjoint hd
  rw [hH u, hM u] at h1
  convert h1 using 2
  convert e

/-- Pairs (factor of degree `i+1`, matching in it) against pairs (factor of degree `i`, matching outside it). -/
lemma sum_switch (G : SimpleGraph (Fin N)) (i : ℕ) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ H ∈ factors G (i + 1), f H * Z H = ∑ H' ∈ factors G i, ∑ σ ∈ pm (G \ H'), f (H' ⊔ mg σ) := by
  have e : ∀ H : SimpleGraph (Fin N), f H * Z H = ∑ _σ ∈ pm H, f H := by
    intro H
    rw [sum_const, card_pm, nsmul_eq_mul, mul_comm]
  simp only [e]
  rw [sum_sigma', sum_sigma']
  have hfacts : ∀ x ∈ (factors G (i + 1)).sigma fun H => pm H,
      x.2 ∈ matchings N ∧ mg x.2 ≤ x.1 ∧ x.1 ≤ G ∧ IsRegular x.1 (i + 1) := by
    rintro ⟨H, σ⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    obtain ⟨h3, h4⟩ := mem_factors.1 h1
    have h2' : σ ∈ pm H := by exact h2
    exact ⟨(mem_pm.1 h2').1, mg_le h2', h4, isRegular_iff.2 h3⟩
  have hfacts' : ∀ y ∈ (factors G i).sigma fun H' => pm (G \ H'),
      y.2 ∈ matchings N ∧ Disjoint y.1 (mg y.2) ∧ mg y.2 ≤ G ∧ y.1 ≤ G ∧ IsRegular y.1 i := by
    rintro ⟨H, σ⟩ hy
    obtain ⟨h1, h2⟩ := mem_sigma.1 hy
    obtain ⟨h3, h4⟩ := mem_factors.1 h1
    have h2' : σ ∈ pm (G \ H) := by exact h2
    have h5 := mg_le h2'
    exact ⟨(mem_pm.1 h2').1, (disjoint_sdiff_self_right (x := H) (y := G)).mono_right h5,
      h5.trans sdiff_le, h4, isRegular_iff.2 h3⟩
  refine sum_bij' (fun x _ => ⟨x.1 \ mg x.2, x.2⟩) (fun y _ => ⟨y.1 ⊔ mg y.2, y.2⟩) (fun x hx => ?_)
    (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hfacts x hx
    have hreg := deg_sdiff h4 (mg_regular h1) h2
    rw [Nat.add_sub_cancel] at hreg
    refine mem_sigma.2 ⟨mem_factors.2 ⟨isRegular_iff.1 hreg, sdiff_le.trans h3⟩, mem_pm.2 ⟨h1, fun u => ?_⟩⟩
    have hm : (mg x.2).Adj u (x.2 u) := (mg_adj h1).2 rfl
    exact ⟨h3 (h2 hm), fun h => h.2 hm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfacts' y hy
    refine mem_sigma.2 ⟨mem_factors.2 ⟨isRegular_iff.1 (deg_sup h5 (mg_regular h1) h2), sup_le h4 h3⟩,
      mem_pm.2 ⟨h1, fun u => Or.inr ((mg_adj h1).2 rfl)⟩⟩
  · obtain ⟨-, h2, -, -⟩ := hfacts x hx
    obtain ⟨H, σ⟩ := x
    simp only [sdiff_sup_cancel h2]
  · obtain ⟨-, h2, -, -, -⟩ := hfacts' y hy
    obtain ⟨H, σ⟩ := y
    simp only [h2.sup_sdiff_cancel_right]
  · obtain ⟨-, h2, -, -⟩ := hfacts x hx
    simp only [sdiff_sup_cancel h2]

/-! ## Norms -/

lemma opNorm_matching {σ : Perm (Fin N)} (hσ : σ ∈ matchings N) : opNorm (DenseHost.adj (mg σ)) ≤ 1 := by
  refine (opNorm_le_iff _ zero_le_one).2 fun x => ?_
  have e : ∀ u, ∑ w, DenseHost.adj (mg σ) u w * x w = x (σ u) := by
    intro u
    unfold DenseHost.adj
    simp only [Matrix.of_apply, mg_adj hσ, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq univ, if_pos (mem_univ _)]
  simp only [e]
  rw [one_pow, one_mul]
  exact (Equiv.sum_comp σ fun w => x w ^ 2).le

lemma opNorm_J (N : ℕ) : opNorm (of fun _ _ : Fin N => (N : ℝ)⁻¹) ≤ 1 := by
  refine (opNorm_le_iff _ zero_le_one).2 fun x => ?_
  simp only [Matrix.of_apply]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, one_mul, ← mul_sum]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := x)
  rw [card_univ, Fintype.card_fin] at h1
  have e : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i, x i) ^ 2 = (∑ i, x i) ^ 2 / N := by
    field_simp
  rw [e, div_le_iff₀ hN, mul_comm]
  exact h1

/-! ## The size of `(2n-1)!!` -/

lemma log_fact_ge (m : ℕ) : (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have h1 := Real.pow_div_factorial_le_exp (m : ℝ) hm.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 := Real.log_le_log (div_pos (pow_pos hm _) hf) h1
  rw [Real.log_div (pow_pos hm _).ne' hf.ne', Real.log_pow, Real.log_exp] at h2
  linarith

lemma log_fact_le {m : ℕ} (hm : 1 ≤ m) : Real.log (m.factorial) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := Stirling.log_stirlingSeq_formula (k + 1)
  have h2 : Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  have h3 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num)]
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_pm_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (2 * n : ℕ) - n - Real.log (2 * n : ℕ) / 2 ≤ Real.log ((matchings (2 * n)).card) := by
  have hc : (matchings (2 * n)).card = (2 * n - 1).doubleFactorial := by
    rw [← SmallBlocks.mOn_univ, Common.card_mOn, if_pos (by simp), card_univ, Fintype.card_fin]
  have hsq : ∀ m : ℕ, (2 * m + 1).factorial ≤ (2 * m + 1).doubleFactorial ^ 2 := by
    intro m
    rw [Nat.factorial_eq_mul_doubleFactorial, sq]
    refine Nat.mul_le_mul_left _ ?_
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.doubleFactorial_add_two,
        show 2 * m + 2 + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two]
      exact Nat.mul_le_mul (by omega) ih
  have h1 := hsq (n - 1)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, ← hc] at h1
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hpm : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast Entropy.card_matchings_pos (by omega)
  have hfac : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have h2 : Real.log ((2 * n).factorial) ≤
      Real.log (2 * n : ℕ) + 2 * Real.log ((matchings (2 * n)).card) := by
    have h3 : (2 * n).factorial ≤ (2 * n) * (matchings (2 * n)).card ^ 2 := by
      rw [hfac]; exact Nat.mul_le_mul_left _ h1
    have h4 : ((2 * n).factorial : ℝ) ≤ (2 * n : ℕ) * ((matchings (2 * n)).card : ℝ) ^ 2 := by exact_mod_cast h3
    have h5 := Real.log_le_log (by exact_mod_cast (2 * n).factorial_pos) h4
    rw [Real.log_mul hNr.ne' (pow_pos hpm 2).ne', Real.log_pow] at h5
    exact_mod_cast h5
  have h6 := log_fact_ge (2 * n)
  have e : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [e] at h6 h2 ⊢
  linarith

/-! ## Two copies of a connected graph -/

/-- Outside a set `A` of vertices a connected graph has at least as many edges as vertices, if `A` is not empty. -/
lemma edges_outside {F : SimpleGraph (Fin v)} (hF : F.Connected) (A : Finset (Fin v)) (hA : A.Nonempty) :
    v - A.card ≤ (F.edgeFinset.filter fun z => ∃ x ∈ z, x ∉ A).card := by
  have hd : ∀ x, ∃ a ∈ A, ∀ b ∈ A, F.dist x a ≤ F.dist x b := fun x => exists_min_image A _ hA
  choose a ha hmin using hd
  have hstep : ∀ x, x ∉ A → ∃ y, F.Adj x y ∧ F.dist y (a y) < F.dist x (a x) := by
    intro x hx
    have hne : x ≠ a x := fun h => hx (h ▸ ha x)
    have hpos : 0 < F.dist x (a x) := hF.pos_dist_of_ne hne
    obtain ⟨p, hp⟩ := hF.exists_walk_length_eq_dist x (a x)
    have key : ∀ t : Fin v, x ≠ t → ∀ (w : F.Walk x t), w.length = F.dist x t →
        ∃ y, F.Adj x y ∧ F.dist y t < F.dist x t := by
      intro t ht w hw
      cases w with
      | nil => exact absurd rfl ht
      | cons h q =>
        refine ⟨_, h, ?_⟩
        rw [SimpleGraph.Walk.length_cons] at hw
        have := SimpleGraph.dist_le q
        omega
    obtain ⟨y, hxy, hy⟩ := key _ hne p hp
    exact ⟨y, hxy, lt_of_le_of_lt (hmin y _ (ha x)) hy⟩
  choose! f hf hlt using hstep
  have h1 : (univ \ A).card ≤ (F.edgeFinset.filter fun z => ∃ x ∈ z, x ∉ A).card := by
    refine card_le_card_of_injOn (fun x => s(x, f x)) (fun x hx => ?_) (fun x hx y hy h => ?_)
    · have hx' : x ∉ A := (mem_sdiff.1 (mem_coe.1 hx)).2
      exact mem_coe.2 (mem_filter.2 ⟨by simpa using hf x hx', x, Sym2.mem_mk_left _ _, hx'⟩)
    · have hx' : x ∉ A := (mem_sdiff.1 (mem_coe.1 hx)).2
      have hy' : y ∉ A := (mem_sdiff.1 (mem_coe.1 hy)).2
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1
      · have l1 := hlt x hx'
        have l2 := hlt y hy'
        rw [h2] at l1
        rw [← h1] at l2
        omega
  rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1

/-- The image of the edges of `F`. -/
def eim (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) : Finset (Sym2 (Fin N)) := F.edgeFinset.image (Sym2.map φ)

lemma card_eim (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) : (eim F φ).card = F.edgeFinset.card :=
  card_image_of_injective _ (Sym2.map.injective φ.injective)

/-- The union of two copies has at least as many edges as vertices. -/
lemma union_edges {F : SimpleGraph (Fin v)} (hF : F.Connected) (hve : v ≤ F.edgeFinset.card) (φ ψ : Fin v ↪ Fin N) :
    (univ.image φ ∪ univ.image ψ).card ≤ (eim F φ ∪ eim F ψ).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin v), A = univ.filter fun b => ψ b ∈ univ.image φ := ⟨_, rfl⟩
  have hmemA : ∀ b, b ∈ A ↔ ψ b ∈ univ.image φ := fun b => by rw [hA, mem_filter, and_iff_right (mem_univ b)]
  set E := F.edgeFinset.filter fun z => ∃ x ∈ z, x ∉ A with hE
  have h1 : (univ.image ψ \ univ.image φ).card = v - A.card := by
    have e : univ.image ψ \ univ.image φ = (univ \ A).image ψ := by
      ext w
      simp only [mem_sdiff, mem_image]
      constructor
      · rintro ⟨⟨b, -, rfl⟩, h⟩
        exact ⟨b, ⟨mem_univ _, fun hb => h (mem_image.1 ((hmemA b).1 hb))⟩, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, mem_univ _, rfl⟩, fun h => hb.2 ((hmemA b).2 (mem_image.2 h))⟩
    rw [e, card_image_of_injective _ ψ.injective, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have h2 : v - A.card ≤ E.card := by
    rcases A.eq_empty_or_nonempty with h | h
    · have : E = F.edgeFinset := by
        refine filter_true_of_mem fun z _ => ?_
        induction z using Sym2.ind with
        | _ a b => exact ⟨a, Sym2.mem_mk_left _ _, by rw [h]; exact notMem_empty _⟩
      rw [h, this]
      simpa using hve
    · exact edges_outside hF A h
  have h3 : Disjoint (eim F φ) (E.image (Sym2.map ψ)) := by
    rw [disjoint_left]
    rintro w hw1 hw2
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw2
    obtain ⟨-, x, hx, hxA⟩ := mem_filter.1 hz
    obtain ⟨z', -, h⟩ := mem_image.1 hw1
    have : ψ x ∈ Sym2.map φ z' := h ▸ Sym2.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
    exact hxA ((hmemA x).2 (mem_image.2 ⟨y, mem_univ _, hy⟩))
  have h4 : (eim F φ).card + E.card ≤ (eim F φ ∪ eim F ψ).card := by
    rw [← card_image_of_injective E (Sym2.map.injective ψ.injective), ← card_union_of_disjoint h3]
    exact card_le_card (union_subset_union le_rfl (image_subset_image (filter_subset _ _)))
  have h5 : (univ.image φ).card = v := by
    rw [card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
  have h6 : (univ.image φ ∪ univ.image ψ).card = v + (v - A.card) := by
    rw [union_comm, ← card_sdiff_add_card, h1, h5, add_comm]
  rw [h6]
  refine le_trans (add_le_add ?_ h2) h4
  rw [card_eim]; exact hve

/-- The sum of `N^(-new vertices)` over all maps is bounded. -/
lemma sum_maps (hN : 0 < N) : ∀ (v : ℕ) (S : Finset (Fin N)),
    ∑ φ : Fin v → Fin N, ((N : ℝ)⁻¹) ^ ((univ.image φ) \ S).card ≤ ((S.card + v : ℕ) : ℝ) ^ v := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro v
  induction v with
  | zero =>
    intro S
    rw [Fintype.sum_unique, pow_zero]
    simp
  | succ v ih =>
    intro S
    rw [← (Fin.consEquiv fun _ : Fin (v + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (x : Fin N) (φ : Fin v → Fin N),
        (univ.image (Fin.cons x φ : Fin (v + 1) → Fin N)) \ S =
          (if x ∈ S then ∅ else {x}) ∪ ((univ.image φ) \ insert x S) := by
      intro x φ
      ext w
      have h1 : w ∈ univ.image (Fin.cons x φ : Fin (v + 1) → Fin N) ↔ w = x ∨ w ∈ univ.image φ := by
        rw [mem_image, mem_image]
        constructor
        · rintro ⟨i, -, rfl⟩
          induction i using Fin.cases with
          | zero => exact Or.inl (Fin.cons_zero _ _)
          | succ i => exact Or.inr ⟨i, mem_univ _, (Fin.cons_succ (α := fun _ => Fin N) x φ i).symm⟩
        · rintro (rfl | ⟨i, -, rfl⟩)
          · exact ⟨0, mem_univ _, Fin.cons_zero _ _⟩
          · exact ⟨i.succ, mem_univ _, Fin.cons_succ (α := fun _ => Fin N) x φ i⟩
      rw [mem_sdiff, h1, mem_union, mem_sdiff, mem_insert]
      by_cases hx : x ∈ S
      · rw [if_pos hx]
        constructor
        · rintro ⟨rfl | h, hw⟩
          · exact absurd hx hw
          · exact Or.inr ⟨h, not_or.2 ⟨fun e => hw (e ▸ hx), hw⟩⟩
        · rintro (h | ⟨h, hw⟩)
          · exact absurd h (notMem_empty _)
          · exact ⟨Or.inr h, (not_or.1 hw).2⟩
      · rw [if_neg hx, mem_singleton]
        constructor
        · rintro ⟨rfl | h, hw⟩
          · exact Or.inl rfl
          · by_cases hwx : w = x
            · exact Or.inl hwx
            · exact Or.inr ⟨h, not_or.2 ⟨hwx, hw⟩⟩
        · rintro (rfl | ⟨h, hw⟩)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr h, (not_or.1 hw).2⟩
    have hx : ∀ x : Fin N, ∑ φ : Fin v → Fin N,
        ((N : ℝ)⁻¹) ^ ((univ.image (Fin.cons x φ : Fin (v + 1) → Fin N)) \ S).card ≤
          (if x ∈ S then 1 else (N : ℝ)⁻¹) * ((S.card + (v + 1) : ℕ) : ℝ) ^ v := by
      intro x
      have hw : ∀ φ : Fin v → Fin N, ((N : ℝ)⁻¹) ^ ((univ.image (Fin.cons x φ : Fin (v + 1) → Fin N)) \ S).card =
          (if x ∈ S then 1 else (N : ℝ)⁻¹) * ((N : ℝ)⁻¹) ^ ((univ.image φ) \ insert x S).card := by
        intro φ
        rw [e, card_union_of_disjoint, pow_add]
        · congr 1
          split_ifs
          · rw [card_empty, pow_zero]
          · rw [card_singleton, pow_one]
        · split_ifs
          · exact disjoint_empty_left _
          · rw [disjoint_singleton_left, mem_sdiff]
            exact fun h => h.2 (mem_insert_self _ _)
      simp only [hw, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ((ih (insert x S)).trans ?_) (by split_ifs <;> positivity)
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ?_) _
      have := card_insert_le x S
      omega
    refine (sum_le_sum fun x _ => hx x).trans ?_
    rw [← sum_mul, pow_succ']
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    have h1 : ∑ x : Fin N, (if x ∈ S then (1 : ℝ) else (N : ℝ)⁻¹) ≤
        ∑ x : Fin N, ((if x ∈ S then (1 : ℝ) else 0) + (N : ℝ)⁻¹) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs
      · exact le_add_of_nonneg_right (inv_nonneg.2 hNr.le)
      · rw [zero_add]
    refine h1.trans ?_
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne']
    have h2 : (univ.filter fun x => x ∈ S) = S := by ext; simp
    rw [h2]
    push_cast
    linarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]

/-- Hence the sum over the pairs of copies of `N^(-vertices)` is bounded. -/
lemma sum_pairs (hN : 0 < N) (v : ℕ) :
    ∑ φ : Fin v ↪ Fin N, ∑ ψ : Fin v ↪ Fin N, ((N : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card ≤
      (v : ℝ) ^ v * ((v + v : ℕ) : ℝ) ^ v := by
  have hi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hemb : ∀ f : (Fin v → Fin N) → ℝ, (∀ x, 0 ≤ f x) → ∑ φ : Fin v ↪ Fin N, f φ ≤ ∑ φ : Fin v → Fin N, f φ := by
    intro f hf
    have h := sum_image (s := (univ : Finset (Fin v ↪ Fin N))) (f := f) (g := fun φ => ⇑φ)
      (fun a _ b _ h => DFunLike.coe_injective h)
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x
  have h1 : ∀ φ : Fin v ↪ Fin N, ∑ ψ : Fin v ↪ Fin N, ((N : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card ≤
      ((N : ℝ)⁻¹) ^ (univ.image φ).card * ((v + v : ℕ) : ℝ) ^ v := by
    intro φ
    have hc : (univ.image φ).card = v := by
      rw [card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
    have e : ∀ ψ : Fin v → Fin N, ((N : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card =
        ((N : ℝ)⁻¹) ^ (univ.image φ).card * ((N : ℝ)⁻¹) ^ (univ.image ψ \ univ.image φ).card := by
      intro ψ
      rw [← pow_add, union_comm, ← card_sdiff_add_card, add_comm]
    refine (hemb (fun ψ => ((N : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card) fun _ => pow_nonneg hi _).trans ?_
    simp only [e, ← mul_sum]
    have h := sum_maps hN v (univ.image φ)
    rw [hc] at h
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hi _)
  refine (sum_le_sum fun φ _ => h1 φ).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  refine (hemb (fun φ => ((N : ℝ)⁻¹) ^ (univ.image φ).card) fun _ => pow_nonneg hi _).trans ?_
  have h := sum_maps hN v ∅
  simpa using h

end

end DenseHost.Exceptional
