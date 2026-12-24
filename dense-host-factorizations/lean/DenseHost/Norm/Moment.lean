module

public import DenseHost.Norm.Tools
public import DenseHost.Reference.Ratio

@[expose] public section

/-!
# The three estimates behind the sparse degrees

Norms after adding or removing a matching, the change of a motif count, and the second moment of the new copies.
-/

namespace DenseHost.Exceptional

open Finset Filter Matrix Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
  DenseHost.Reference
open scoped Classical Topology

noncomputable section

lemma norm_add_matching {n i : ℕ} (H' : SimpleGraph (Fin (2 * n))) {σ : Perm (Fin (2 * n))}
    (hσ : σ ∈ matchings (2 * n)) (hdisj : Disjoint H' (mg σ)) (hi : 1 ≤ i) :
    opNorm (centred (H' ⊔ mg σ) (i + 1)) ≤ opNorm (centred H' i) + 2 * (((i + 1 : ℕ)) : ℝ)⁻¹ := by
  have hir0 : (0 : ℝ) < i := by exact_mod_cast hi
  have e : centred (H' ⊔ mg σ) (i + 1) = ((i : ℝ) / (i + 1 : ℕ)) • centred H' i +
      ((((i + 1 : ℕ)) : ℝ)⁻¹ • DenseHost.adj (mg σ) +
        (-(((i + 1 : ℕ)) : ℝ)⁻¹) • of fun _ _ : Fin (2 * n) => ((2 * n : ℕ) : ℝ)⁻¹) := by
    ext u w
    have hadj : DenseHost.adj (H' ⊔ mg σ) u w = DenseHost.adj H' u w + DenseHost.adj (mg σ) u w := by
      unfold DenseHost.adj
      simp only [Matrix.of_apply, SimpleGraph.sup_adj]
      by_cases h1 : H'.Adj u w
      · have h2 : ¬(mg σ).Adj u w := fun h2 => hdisj.le_bot (show (H' ⊓ mg σ).Adj u w from ⟨h1, h2⟩)
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : (mg σ).Adj u w
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
    simp only [centred, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadj, one_div]
    have h1 : (i : ℝ) ≠ 0 := hir0.ne'
    have h2 : (i : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [e]
  refine (opNorm_add_le _ _).trans (add_le_add ?_ ((opNorm_add_le _ _).trans ?_))
  · rw [opNorm_smul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (opNorm_nonneg _) ?_
    rw [div_le_one (by positivity)]; push_cast; linarith
  · rw [opNorm_smul, opNorm_smul, abs_neg, abs_of_nonneg (by positivity), two_mul ((((i + 1 : ℕ)) : ℝ)⁻¹)]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (opNorm_matching hσ))
      (mul_le_of_le_one_right (by positivity) (opNorm_J _))

lemma norm_sdiff {N g i h : ℕ} (G H' : SimpleGraph (Fin N)) (hle : H' ≤ G) (hig : i ≤ g) (hg : 0 < g) (hh0 : 0 < h)
    (hh : h = g - i) (hi : 0 < i) :
    opNorm (centred (G \ H') h) ≤ (g : ℝ) / h * opNorm (centred G g) + (i : ℝ) / h * opNorm (centred H' i) := by
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
  have hhg : (h : ℝ) = g - i := by rw [hh, Nat.cast_sub hig]
  have e : centred (G \ H') h = ((g : ℝ) / h) • centred G g - ((i : ℝ) / h) • centred H' i := by
    ext u w
    have hadj : DenseHost.adj (G \ H') u w = DenseHost.adj G u w - DenseHost.adj H' u w := by
      unfold DenseHost.adj
      simp only [Matrix.of_apply, SimpleGraph.sdiff_adj]
      by_cases h1 : H'.Adj u w
      · rw [if_neg (fun hc => hc.2 h1), if_pos (hle h1), if_pos h1, sub_self]
      · by_cases h2 : G.Adj u w
        · rw [if_pos ⟨h2, h1⟩, if_pos h2, if_neg h1, sub_zero]
        · rw [if_neg (fun hc => h2 hc.1), if_neg h2, if_neg h1, sub_zero]
    simp only [centred, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hadj]
    have hgi : (g : ℝ) - i ≠ 0 := by rw [← hhg]; exact hhr.ne'
    have hir : (i : ℝ) ≠ 0 := by positivity
    rw [hhg]
    field_simp
    ring
  rw [e, sub_eq_add_neg, ← neg_smul]
  refine (opNorm_add_le _ _).trans_eq ?_
  rw [opNorm_smul, opNorm_smul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

/-- The change of the normalised count of a motif when a matching is added. -/
lemma dev_step {N v g i j : ℕ} (F : SimpleGraph (Fin v)) (G H' M : SimpleGraph (Fin N)) (hi1 : 1 ≤ i) (hig : i ≤ g)
    (hj : j = i + 1) {c1 I B : ℝ} (hio : 0 ≤ iota F) (hIF : iota F ≤ I) (hc1i : 0 ≤ c1⁻¹) (hBdef : B = c1⁻¹ * (1 + I))
    (hinj : inj F G / (g : ℝ) ^ F.edgeFinset.card ≤ c1⁻¹) :
    |Tm F j (H' ⊔ M) - tref F G g j| ≤
      |Tm F i H' - tref F G g i| + ((F.edgeFinset.card : ℝ) * B + c1⁻¹ * I) * (j : ℝ)⁻¹ +
        ((((embs F (H' ⊔ M)).filter fun φ => φ ∉ embs F H').card : ℝ)) / (j : ℝ) ^ F.edgeFinset.card := by
  have hI0 : 0 ≤ I := hio.trans hIF
  have hir1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hir0 : (0 : ℝ) < i := by linarith
  have hij : (i : ℝ) + 1 = j := by exact_mod_cast hj.symm
  have hjr : (1 : ℝ) ≤ j := by linarith
  have hjr0 : (0 : ℝ) < j := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (((embs F (H' ⊔ M)).filter fun φ => φ ∉ embs F H').card : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ Nat.cast_nonneg _
  rw [← hX]
  obtain ⟨e, he⟩ : ∃ e, F.edgeFinset.card = e := ⟨_, rfl⟩
  rw [he]
  have hsplit : inj F (H' ⊔ M) = inj F H' + X := by
    rw [inj_eq, inj_eq, hX]
    have hsub : embs F H' ⊆ embs F (H' ⊔ M) := fun φ hφ =>
      mem_embs.2 fun a b hab => Or.inl (mem_embs.1 hφ a b hab)
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [sdiff_eq_filter] at h1
    rw [← h1]; push_cast; ring
  have hTi : Tm F i H' = inj F H' / (i : ℝ) ^ e := by unfold Tm; rw [← he]
  have hTj : Tm F j (H' ⊔ M) = inj F (H' ⊔ M) / (j : ℝ) ^ e := by
    unfold Tm; rw [← he]
  set lam : ℝ := ((i : ℝ) / j) ^ e with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hjr0]; linarith)
  have hlamb : 1 - lam ≤ e * (j : ℝ)⁻¹ := by
    have h1 := one_add_mul_le_pow (a := -(j : ℝ)⁻¹) (by
      have : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hjr
      linarith) e
    have h2 : 1 + -(j : ℝ)⁻¹ = (i : ℝ) / j := by
      rw [← hij]
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h2, ← hlam] at h1
    linarith
  have hdecomp : Tm F j (H' ⊔ M) = lam * Tm F i H' + (X / (j : ℝ) ^ e) := by
    rw [hTj, hTi, hsplit, add_div, hlam, div_pow]
    have h1 : (i : ℝ) ^ e ≠ 0 := pow_ne_zero _ hir0.ne'
    have h2 : (j : ℝ) ^ e ≠ 0 := pow_ne_zero _ hjr0.ne'
    field_simp
  obtain ⟨α, hα⟩ : ∃ α, α = inj F G / (g : ℝ) ^ F.edgeFinset.card := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; unfold inj; positivity
  have hα1 : α ≤ c1⁻¹ := hα ▸ hinj
  have ht : ∀ k : ℕ, tref F G g k = α * (1 - iota F * (1 / (k : ℝ) - 1 / g)) := fun k => by
    unfold tref; rw [hα]
  have hti : |tref F G g i| ≤ B := by
    have h1 : (0 : ℝ) ≤ 1 / i - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hir0 (by exact_mod_cast hig))
    have h2 : (1 : ℝ) / i - 1 / g ≤ 1 := by
      have q1 : (1 : ℝ) / i ≤ 1 := (div_le_one hir0).2 hir1
      have q2 : (0 : ℝ) ≤ 1 / g := by positivity
      linarith
    have h3 : iota F * (1 / (i : ℝ) - 1 / g) ≤ I := (mul_le_of_le_one_right hio h2).trans hIF
    have h4 : 0 ≤ iota F * (1 / (i : ℝ) - 1 / g) := mul_nonneg hio h1
    rw [ht, abs_mul, abs_of_nonneg hα0, hBdef]
    refine mul_le_mul hα1 ?_ (abs_nonneg _) hc1i
    rw [abs_le]; constructor <;> linarith
  have htij : |tref F G g i - tref F G g j| ≤ c1⁻¹ * I * (j : ℝ)⁻¹ := by
    have h1 : tref F G g i - tref F G g j = -(α * iota F * (1 / (i : ℝ) - 1 / j)) := by
      rw [ht, ht]; ring
    have h2 : (1 : ℝ) / i - 1 / j = 1 / (i * j) := by
      rw [← hij]
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have h3 : (1 : ℝ) / (i * j) ≤ (j : ℝ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hjr0 (le_mul_of_one_le_left hjr0.le hir1)
    rw [h1, abs_neg, h2, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hio,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (i * j))]
    exact mul_le_mul (mul_le_mul hα1 hIF hio hc1i) h3 (by positivity) (mul_nonneg hc1i hI0)
  have e1 : Tm F j (H' ⊔ M) - tref F G g j =
      lam * (Tm F i H' - tref F G g i) + (-((1 - lam) * tref F G g i)) +
        (tref F G g i - tref F G g j) + (X / (j : ℝ) ^ e) := by
    rw [hdecomp]; ring
  rw [e1]
  have p1 : |lam * (Tm F i H' - tref F G g i)| ≤ |Tm F i H' - tref F G g i| := by
    rw [abs_mul, abs_of_nonneg hlam0]; exact mul_le_of_le_one_left (abs_nonneg _) hlam1
  have p2 : |-((1 - lam) * tref F G g i)| ≤ e * (j : ℝ)⁻¹ * B := by
    rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hlam1)]
    exact mul_le_mul hlamb hti (abs_nonneg _) (by positivity)
  have p3 : |(X / (j : ℝ) ^ e)| = (X / (j : ℝ) ^ e) := abs_of_nonneg (by positivity : (0 : ℝ) ≤ X / (j : ℝ) ^ e)
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) htij))
    p3.le).trans_eq ?_
  ring

/-- The second moment of the new copies of a motif, from the two presence bounds. -/
lemma moment_bound {n v e j L : ℕ} (F : SimpleGraph (Fin v)) (hFc : F.Connected) (he : F.edgeFinset.card = e)
    (hve : v ≤ e) (heL : e ≤ L) (he1 : 1 ≤ e) (G : SimpleGraph (Fin (2 * n))) (GS : Finset (SimpleGraph (Fin (2 * n))))
    {C0 A P Sc : ℝ} (hC01 : 1 ≤ C0) (hA : 0 ≤ A) (hP : 0 ≤ P) (hSc : 0 ≤ Sc) (hn : 0 < n) (hjr : (1 : ℝ) ≤ j)
    (hM : ∀ H' ∈ GS, ∀ SM : Finset (Sym2 (Fin (2 * n))), SM.card ≤ 2 * L →
      ∑ σ ∈ pm (G \ H'), (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then (1 : ℝ) else 0) ≤
        (C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P))
    (hO : ∀ So : Finset (Sym2 (Fin (2 * n))), So.card ≤ 2 * L →
      ∑ H' ∈ GS, (if (∀ z ∈ So, z ∈ H'.edgeSet) then (1 : ℝ) else 0) ≤
        (C0 * ((j : ℝ) * ((2 * n : ℕ) : ℝ)⁻¹)) ^ So.card * Sc) :
    ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'),
        ((((embs F (H' ⊔ mg σ)).filter fun φ => φ ∉ embs F H').card : ℝ)) ^ 2 ≤
      (2 ^ (2 * L) * C0 ^ (2 * L) * A * ((v : ℝ) ^ v * ((v + v : ℕ) : ℝ) ^ v)) *
        (j : ℝ) ^ (2 * (e - 1)) * (Sc * P) := by
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  set new : SimpleGraph (Fin (2 * n)) → Perm (Fin (2 * n)) → Finset (Fin v ↪ Fin (2 * n)) :=
    fun H' σ => (embs F (H' ⊔ mg σ)).filter fun φ => φ ∉ embs F H' with hnew
  change ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'), ((new H' σ).card : ℝ) ^ 2 ≤ _
  set Q : ℝ := C0 ^ (2 * L) * A * P * Sc * (j : ℝ) ^ (2 * (e - 1)) with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC00 _) hA) hP) hSc) (by positivity)
  have hpair : ∀ φ ψ : Fin v ↪ Fin (2 * n),
      ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'),
          ((if φ ∈ new H' σ then (1 : ℝ) else 0) * (if ψ ∈ new H' σ then 1 else 0)) ≤
        2 ^ (2 * L) * Q * (((2 * n : ℕ) : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card := by
    intro φ ψ
    set U := eim F φ ∪ eim F ψ with hU
    have hUc : U.card ≤ 2 * L := by
      refine (card_union_le _ _).trans ?_
      rw [card_eim, card_eim, he]; omega
    set T := U.powerset.filter fun SM => (SM ∩ eim F φ).Nonempty ∧ (SM ∩ eim F ψ).Nonempty with hT
    have hnd : ∀ z ∈ U, ¬z.IsDiag := by
      intro z hz
      have key : ∀ χ : Fin v ↪ Fin (2 * n), z ∈ eim F χ → ¬z.IsDiag := by
        intro χ hz
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        induction w using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := by simpa using hw
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact fun h => hab.ne (χ.injective h)
      rcases mem_union.1 hz with h | h
      · exact key φ h
      · exact key ψ h
    have hmem : ∀ (χ : Fin v ↪ Fin (2 * n)) (K : SimpleGraph (Fin (2 * n))),
        χ ∈ embs F K ↔ ∀ z ∈ eim F χ, z ∈ K.edgeSet := by
      intro χ K
      rw [mem_embs]
      constructor
      · intro h z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        induction w using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := by simpa using hw
          exact h a b hab
      · intro h a b hab
        exact h _ (mem_image.2 ⟨s(a, b), by simpa using hab, rfl⟩)
    have hind : ∀ H' ∈ GS, ∀ σ ∈ pm (G \ H'),
        (if φ ∈ new H' σ then (1 : ℝ) else 0) * (if ψ ∈ new H' σ then 1 else 0) ≤
          ∑ SM ∈ T, (if (∀ z ∈ U \ SM, z ∈ H'.edgeSet) then (1 : ℝ) else 0) *
            (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then 1 else 0) := by
      intro H' hH' σ hσ
      have hnn : ∀ SM ∈ T, (0 : ℝ) ≤ (if (∀ z ∈ U \ SM, z ∈ H'.edgeSet) then (1 : ℝ) else 0) *
          (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then 1 else 0) := fun _ _ => by
        split_ifs <;> norm_num
      by_cases hφ : φ ∈ new H' σ
      swap
      · rw [if_neg hφ, zero_mul]; exact sum_nonneg hnn
      by_cases hψ : ψ ∈ new H' σ
      swap
      · rw [if_neg hψ, mul_zero]; exact sum_nonneg hnn
      rw [if_pos hφ, if_pos hψ, one_mul]
      set SM := U.filter fun z => z ∈ (mg σ).edgeSet with hSM
      have hin : ∀ χ : Fin v ↪ Fin (2 * n), χ ∈ new H' σ → eim F χ ⊆ U →
          (SM ∩ eim F χ).Nonempty ∧ ∀ z ∈ eim F χ, z ∈ H'.edgeSet ∨ z ∈ (mg σ).edgeSet := by
        intro χ hχ hsub
        obtain ⟨h1, h2⟩ := mem_filter.1 hχ
        have h3 := (hmem χ _).1 h1
        have h4 : ∀ z ∈ eim F χ, z ∈ H'.edgeSet ∨ z ∈ (mg σ).edgeSet := fun z hz => by
          have := h3 z hz
          rwa [SimpleGraph.edgeSet_sup] at this
        refine ⟨?_, h4⟩
        have h5 : ¬∀ z ∈ eim F χ, z ∈ H'.edgeSet := fun h => h2 ((hmem χ _).2 h)
        simp only [not_forall] at h5
        obtain ⟨z, hz, hz'⟩ := h5
        exact ⟨z, mem_inter.2 ⟨mem_filter.2 ⟨hsub hz, (h4 z hz).resolve_left hz'⟩, hz⟩⟩
      obtain ⟨a1, a2⟩ := hin φ hφ subset_union_left
      obtain ⟨b1, b2⟩ := hin ψ hψ subset_union_right
      have hSMT : SM ∈ T := mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), a1, b1⟩
      refine le_trans ?_ (single_le_sum hnn hSMT)
      rw [if_pos, if_pos, mul_one]
      · exact fun z hz => (mem_filter.1 hz).2
      · intro z hz
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
        have h3 : z ∉ (mg σ).edgeSet := fun h => h2 (mem_filter.2 ⟨h1, h⟩)
        rcases mem_union.1 h1 with h | h
        · exact (a2 z h).resolve_right h3
        · exact (b2 z h).resolve_right h3
    have hSM : ∀ SM ∈ T, ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'),
        ((if (∀ z ∈ U \ SM, z ∈ H'.edgeSet) then (1 : ℝ) else 0) *
          (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then 1 else 0)) ≤
        Q * (((2 * n : ℕ) : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card := by
      intro SM hSMT
      obtain ⟨hSMU, hne1, hne2⟩ := mem_filter.1 hSMT
      rw [mem_powerset] at hSMU
      have hSMc : SM.card ≤ 2 * L := (card_le_card hSMU).trans hUc
      have hSoc : (U \ SM).card ≤ 2 * L := (card_le_card sdiff_subset).trans hUc
      have hsum : SM.card + (U \ SM).card = U.card := by
        rw [add_comm, card_sdiff_add_card_eq_card hSMU]
      have hSo2 : (U \ SM).card ≤ 2 * (e - 1) := by
        have h1 : U \ SM ⊆ (eim F φ \ SM) ∪ (eim F ψ \ SM) := by
          intro z hz
          obtain ⟨h2, h3⟩ := mem_sdiff.1 hz
          rcases mem_union.1 h2 with h | h
          · exact mem_union_left _ (mem_sdiff.2 ⟨h, h3⟩)
          · exact mem_union_right _ (mem_sdiff.2 ⟨h, h3⟩)
        have h4 : ∀ χ : Fin v ↪ Fin (2 * n), (SM ∩ eim F χ).Nonempty →
            (eim F χ \ SM).card ≤ e - 1 := by
          intro χ hne
          have h5 := card_sdiff_add_card_inter (eim F χ) SM
          rw [card_eim, he, inter_comm] at h5
          have := card_pos.2 hne
          omega
        refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
        have := h4 φ hne1
        have := h4 ψ hne2
        omega
      have hMpart : ∀ H' ∈ GS, ∑ σ ∈ pm (G \ H'), (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then (1 : ℝ) else 0) ≤
          (C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P) := fun H' hH' => hM H' hH' SM hSMc
      have hOpart : ∑ H' ∈ GS, (if (∀ z ∈ U \ SM, z ∈ H'.edgeSet) then (1 : ℝ) else 0) ≤
          (C0 * ((j : ℝ) * ((2 * n : ℕ) : ℝ)⁻¹)) ^ (U \ SM).card * Sc := hO (U \ SM) hSoc
      have h1 : ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'),
          ((if (∀ z ∈ U \ SM, z ∈ H'.edgeSet) then (1 : ℝ) else 0) *
            (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then 1 else 0)) ≤
          ((C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P)) *
            ((C0 * ((j : ℝ) * ((2 * n : ℕ) : ℝ)⁻¹)) ^ (U \ SM).card * Sc) := by
        have hm0 : 0 ≤ (C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P) :=
          mul_nonneg (pow_nonneg (mul_nonneg hC00 (inv_nonneg.2 hNr.le)) _) (mul_nonneg hA hP)
        refine le_trans (sum_le_sum fun H' hH' => ?_) ((mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left hOpart hm0))
        rw [← mul_sum, mul_comm ((C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P))]
        exact mul_le_mul_of_nonneg_left (hMpart H' hH') (by split_ifs <;> norm_num)
      refine h1.trans ?_
      have e1 : ((C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * P)) *
          ((C0 * ((j : ℝ) * ((2 * n : ℕ) : ℝ)⁻¹)) ^ (U \ SM).card * Sc) =
          C0 ^ U.card * A * P * Sc * (j : ℝ) ^ (U \ SM).card * (((2 * n : ℕ) : ℝ)⁻¹) ^ U.card := by
        rw [← hsum]
        simp only [mul_pow, pow_add]
        ring
      rw [e1, hQ]
      have hNU : (((2 * n : ℕ) : ℝ)⁻¹) ^ U.card ≤ (((2 * n : ℕ) : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card :=
        pow_le_pow_of_le_one (inv_nonneg.2 hNr.le) (inv_le_one_of_one_le₀ hN1r)
          (union_edges hFc (he ▸ hve) φ ψ)
      have hjp : (j : ℝ) ^ (U \ SM).card ≤ (j : ℝ) ^ (2 * (e - 1)) := pow_le_pow_right₀ hjr hSo2
      have hCU : C0 ^ U.card ≤ C0 ^ (2 * L) := pow_le_pow_right₀ hC01 hUc
      refine mul_le_mul (mul_le_mul ?_ hjp (by positivity) ?_) hNU (pow_nonneg (inv_nonneg.2 hNr.le) _) ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCU hA) hP) (hSc)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC00 _) hA) hP) (hSc)
      · exact hQ ▸ hQ0
    have hTc : (T.card : ℝ) ≤ 2 ^ (2 * L) := by
      have h1 : T.card ≤ 2 ^ (2 * L) := by
        refine (card_filter_le _ _).trans ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right two_pos hUc
      exact_mod_cast h1
    refine (sum_le_sum fun H' hH' => sum_le_sum fun σ hσ => hind H' hH' σ hσ).trans ?_
    have hswap : ∀ f : SimpleGraph (Fin (2 * n)) → Perm (Fin (2 * n)) → Finset (Sym2 (Fin (2 * n))) → ℝ,
        ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'), ∑ SM ∈ T, f H' σ SM =
          ∑ SM ∈ T, ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'), f H' σ SM := by
      intro f
      rw [sum_congr rfl fun H' _ => sum_comm, sum_comm]
    rw [hswap]
    refine (sum_le_sum hSM).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h0 : 0 ≤ Q * (((2 * n : ℕ) : ℝ)⁻¹) ^ (univ.image φ ∪ univ.image ψ).card :=
      mul_nonneg hQ0 (pow_nonneg (inv_nonneg.2 hNr.le) _)
    refine (mul_le_mul_of_nonneg_right hTc h0).trans_eq (by ring)
  have hsq : ∀ H' σ, ((new H' σ).card : ℝ) ^ 2 =
      ∑ φ : Fin v ↪ Fin (2 * n), ∑ ψ : Fin v ↪ Fin (2 * n),
        (if φ ∈ new H' σ then (1 : ℝ) else 0) * (if ψ ∈ new H' σ then 1 else 0) := by
    intro H' σ
    have h1 : ((new H' σ).card : ℝ) =
        ∑ φ : Fin v ↪ Fin (2 * n), (if φ ∈ new H' σ then (1 : ℝ) else 0) := by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rw [sq, h1, sum_mul_sum]
  have hswap : ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'), ((new H' σ).card : ℝ) ^ 2 =
      ∑ φ : Fin v ↪ Fin (2 * n), ∑ ψ : Fin v ↪ Fin (2 * n),
        ∑ H' ∈ GS, ∑ σ ∈ pm (G \ H'),
          (if φ ∈ new H' σ then (1 : ℝ) else 0) * (if ψ ∈ new H' σ then 1 else 0) := by
    simp only [hsq]
    rw [sum_congr rfl fun H' _ => sum_comm, sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_congr rfl fun H' _ => sum_comm, sum_comm]
  rw [hswap]
  refine (sum_le_sum fun φ _ => sum_le_sum fun ψ _ => hpair φ ψ).trans ?_
  simp only [← mul_sum]
  have h1 := sum_pairs (N := 2 * n) (by omega) v
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hQ0)).trans_eq ?_
  rw [hQ]
  ring

end

end DenseHost.Exceptional
