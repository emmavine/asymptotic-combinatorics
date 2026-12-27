module

public import OneFactorizations.Steps
public import OneFactorizations.Common.Matchings

@[expose] public section

/-!
# The polynomial of all matchings and the expansion of `Wpoly`

`rookPoly G p` is `R_B(z) = ∑_S ∏_{e ∈ S} z B_e`, `B = Y / N`, the sum over all matchings of `K_N`.
-/

namespace OneFactorizations

open Finset Filter Equiv Polynomial OneFactorizations.Common
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-- The product over the edges of the matching `σ` of the vertex set `T` of `B_e X`. -/
def rookTerm (G : SimpleGraph (Fin N)) (p : ℝ) (T : Finset (Fin N)) (σ : Perm (Fin N)) : ℝ[X] :=
  ∏ v ∈ T.filter (fun v => v < σ v), C (Ymat G p v (σ v) / N) * X

/-- `R_B`, the sum over all matchings of `K_N`. -/
def rookPoly (G : SimpleGraph (Fin N)) (p : ℝ) : ℝ[X] :=
  ∑ T : Finset (Fin N), ∑ σ ∈ mOn T, rookTerm G p T σ

/-- `R_B` has a holomorphic logarithm of size `o(N)` on a disc of radius `j ^ η`. -/
def RookDisc : Prop :=
  ∃ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBound n j G →
      ∃ f : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η → DifferentiableAt ℂ f z) ∧
        ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η →
          aeval z (rookPoly G (pdens n j)) = Complex.exp (f z) ∧
            ‖f z‖ ≤ ε * ((2 * n : ℕ) : ℝ)

/-- The involution `σ` restricted to an invariant set `T`, the identity outside. -/
def res (σ : Perm (Fin N)) (T : Finset (Fin N)) (h : ∀ v, σ (σ v) = v)
    (hT : ∀ v, σ v ∈ T ↔ v ∈ T) : Perm (Fin N) :=
  Function.Involutive.toPerm (fun v => if v ∈ T then σ v else v) fun v => by
    by_cases hv : v ∈ T
    · simp [hv, (hT v).2 hv, h]
    · simp [hv]

lemma res_apply (σ : Perm (Fin N)) (T : Finset (Fin N)) (h : ∀ v, σ (σ v) = v)
    (hT : ∀ v, σ v ∈ T ↔ v ∈ T) (v : Fin N) : res σ T h hT v = if v ∈ T then σ v else v := rfl

/-- The edges, seen as their smaller ends. -/
def lows (σ : Perm (Fin N)) : Finset (Fin N) := univ.filter fun v => v < σ v

/-- The vertex set of the edges with smaller ends in `S`. -/
def verts (σ : Perm (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) := S ∪ S.image σ

lemma mem_verts {σ : Perm (Fin N)} (h : ∀ v, σ (σ v) = v) {S : Finset (Fin N)} {v : Fin N} :
    v ∈ verts σ S ↔ v ∈ S ∨ σ v ∈ S := by
  rw [verts, mem_union, mem_image]
  refine or_congr_right ⟨?_, fun hv => ⟨_, hv, h v⟩⟩
  rintro ⟨a, ha, rfl⟩
  rwa [h]

lemma verts_inv {σ : Perm (Fin N)} (h : ∀ v, σ (σ v) = v) (S : Finset (Fin N)) (v : Fin N) :
    σ v ∈ verts σ S ↔ v ∈ verts σ S := by
  rw [mem_verts h, mem_verts h, h, or_comm]

lemma filter_verts {σ : Perm (Fin N)} (h : ∀ v, σ (σ v) = v) {S : Finset (Fin N)}
    (hS : S ⊆ lows σ) : (verts σ S).filter (fun v => v < σ v) = S := by
  ext v
  rw [mem_filter, mem_verts h]
  constructor
  · rintro ⟨hv | hv, hlt⟩
    · exact hv
    · have := (mem_filter.1 (hS hv)).2
      rw [h] at this
      exact absurd this (not_lt.2 hlt.le)
  · exact fun hv => ⟨Or.inl hv, (mem_filter.1 (hS hv)).2⟩

lemma verts_filter {T : Finset (Fin N)} {τ : Perm (Fin N)} (hτ : τ ∈ mOn T) :
    verts τ (T.filter fun v => v < τ v) = T := by
  have h := (mem_mOn.1 hτ).1
  ext v
  rw [mem_verts h, mem_filter, mem_filter, h]
  constructor
  · rintro (hv | hv)
    · exact hv.1
    · have := mOn_apply_mem hτ hv.1
      rwa [h] at this
  · intro hv
    rcases lt_or_gt_of_ne (((mem_mOn.1 hτ).2 v).2 hv) with hlt | hlt
    · exact Or.inr ⟨mOn_apply_mem hτ hv, hlt⟩
    · exact Or.inl ⟨hv, hlt⟩

/-- Gluing matchings of `T` and of its complement. -/
lemma glue {T : Finset (Fin N)} {τ ρ : Perm (Fin N)} (hτ : τ ∈ mOn T) (hρ : ρ ∈ mOn Tᶜ)
    (v : Fin N) : (τ * ρ) v = if v ∈ T then τ v else ρ v := by
  have fix : ∀ (U : Finset (Fin N)) (σ : Perm (Fin N)), σ ∈ mOn U → ∀ w, w ∉ U → σ w = w :=
    fun U σ hσ w hw => not_not.1 fun hc => hw (((mem_mOn.1 hσ).2 w).1 hc)
  rw [Perm.mul_apply]
  split_ifs with hv
  · rw [fix _ ρ hρ v (by simpa using hv)]
  · have hv' : v ∈ Tᶜ := by simpa using hv
    exact fix _ τ hτ _ (by simpa using mOn_apply_mem hρ hv')

lemma glue_mem {T : Finset (Fin N)} {τ ρ : Perm (Fin N)} (hτ : τ ∈ mOn T) (hρ : ρ ∈ mOn Tᶜ) :
    τ * ρ ∈ mOn (univ : Finset (Fin N)) := by
  have key : ∀ v, (τ * ρ) ((τ * ρ) v) = v ∧ (τ * ρ) v ≠ v := by
    intro v
    by_cases hv : v ∈ T
    · have hv' : τ v ∈ T := mOn_apply_mem hτ hv
      rw [glue hτ hρ v, if_pos hv, glue hτ hρ, if_pos hv']
      exact ⟨(mem_mOn.1 hτ).1 v, ((mem_mOn.1 hτ).2 v).2 hv⟩
    · have hvc : v ∈ Tᶜ := by simpa using hv
      have hv' : ρ v ∉ T := by simpa using mOn_apply_mem hρ hvc
      rw [glue hτ hρ v, if_neg hv, glue hτ hρ, if_neg hv']
      exact ⟨(mem_mOn.1 hρ).1 v, ((mem_mOn.1 hρ).2 v).2 hvc⟩
  exact mem_mOn.2 ⟨fun v => (key v).1, fun v => by simpa using (key v).2⟩

lemma res_mem {σ : Perm (Fin N)} (hσ : σ ∈ mOn (univ : Finset (Fin N))) {T : Finset (Fin N)}
    (h : ∀ v, σ (σ v) = v) (hT : ∀ v, σ v ∈ T ↔ v ∈ T) : res σ T h hT ∈ mOn T := by
  have hne : ∀ v, σ v ≠ v := fun v => ((mem_mOn.1 hσ).2 v).2 (mem_univ v)
  refine mem_mOn.2 ⟨fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ T
    · simp [res_apply, hv, (hT v).2 hv, h]
    · simp [res_apply, hv]
  · by_cases hv : v ∈ T
    · simp [res_apply, hv, hne v]
    · simp [res_apply, hv]

/-- Pairs (perfect matching, set of its edges) are pairs of matchings of `T` and of `Tᶜ`. -/
lemma sum_split (f : Finset (Fin N) → Perm (Fin N) → ℝ[X])
    (hf : ∀ T σ τ, (∀ v ∈ T, σ v = τ v) → f T σ = f T τ) :
    ∑ σ ∈ mOn (univ : Finset (Fin N)), ∑ S ∈ (lows σ).powerset, f (verts σ S) σ =
      ∑ T : Finset (Fin N), ∑ τ ∈ mOn T, ∑ _ρ ∈ mOn Tᶜ, f T τ := by
  have inv : ∀ σ ∈ mOn (univ : Finset (Fin N)), ∀ v, σ (σ v) = v := fun σ hσ => (mem_mOn.1 hσ).1
  simp only [sum_sigma']
  refine sum_bij'
    (fun x hx => (⟨verts x.1 x.2,
      ⟨res x.1 (verts x.1 x.2) (inv _ (mem_sigma.1 hx).1) (verts_inv (inv _ (mem_sigma.1 hx).1) _),
        res x.1 (verts x.1 x.2)ᶜ (inv _ (mem_sigma.1 hx).1) fun v => by
          rw [mem_compl, mem_compl, verts_inv (inv _ (mem_sigma.1 hx).1)]⟩⟩ :
      Σ _ : Finset (Fin N), Σ _ : Perm (Fin N), Perm (Fin N)))
    (fun y _ => (⟨y.2.1 * y.2.2, y.1.filter fun v => v < y.2.1 v⟩ :
      Σ _ : Perm (Fin N), Finset (Fin N)))
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · have hσ := (mem_sigma.1 hx).1
    exact mem_sigma.2 ⟨mem_univ _, mem_sigma.2
      ⟨res_mem hσ (inv _ hσ) (verts_inv (inv _ hσ) _),
        res_mem hσ (inv _ hσ) fun v => by rw [mem_compl, mem_compl, verts_inv (inv _ hσ)]⟩⟩
  · rw [mem_sigma, mem_sigma] at hy
    obtain ⟨T, τ, ρ⟩ := y
    obtain ⟨-, hτ, hρ⟩ := hy
    refine mem_sigma.2 ⟨glue_mem hτ hρ, mem_powerset.2 fun v hv => ?_⟩
    rw [mem_filter] at hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    dsimp only
    rw [glue hτ hρ, if_pos hv.1]
    exact hv.2
  · obtain ⟨σ, S⟩ := x
    rw [mem_sigma] at hx
    obtain ⟨hσ, hS⟩ := hx
    rw [mem_powerset] at hS
    have h := inv σ hσ
    have e : ∀ v, (res σ (verts σ S) h (verts_inv h S) *
        res σ (verts σ S)ᶜ h (fun v => by rw [mem_compl, mem_compl, verts_inv h])) v = σ v := by
      intro v
      rw [Perm.mul_apply]
      by_cases hv : v ∈ verts σ S
      · simp [res_apply, hv]
      · have hv' : σ v ∉ verts σ S := by rwa [verts_inv h]
        simp [res_apply, hv, hv']
    refine Sigma.ext (Perm.ext e) (heq_of_eq ?_)
    change (verts σ S).filter _ = S
    refine (filter_congr fun v hv => ?_).trans (filter_verts h hS)
    rw [res_apply, if_pos hv]
  · obtain ⟨T, τ, ρ⟩ := y
    rw [mem_sigma, mem_sigma] at hy
    obtain ⟨-, hτ, hρ⟩ := hy
    have hT : verts (τ * ρ) (T.filter fun v => v < τ v) = T := by
      refine Eq.trans ?_ (verts_filter hτ)
      unfold verts
      congr 1
      refine image_congr fun v hv => ?_
      rw [glue hτ hρ, if_pos (mem_filter.1 hv).1]
    have h1 : ∀ v, (if v ∈ T then (τ * ρ) v else v) = τ v := by
      intro v
      split_ifs with hv
      · rw [glue hτ hρ, if_pos hv]
      · exact (not_not.1 fun hc => hv (((mem_mOn.1 hτ).2 v).1 hc)).symm
    have h2 : ∀ v, (if v ∈ Tᶜ then (τ * ρ) v else v) = ρ v := by
      intro v
      split_ifs with hv
      · rw [glue hτ hρ, if_neg (mem_compl.1 hv)]
      · exact (not_not.1 fun hc => hv (((mem_mOn.1 hρ).2 v).1 hc)).symm
    refine Sigma.ext hT (heq_of_eq (Sigma.ext (Perm.ext fun v => ?_)
      (heq_of_eq (Perm.ext fun v => ?_))))
    · change (if v ∈ verts (τ * ρ) _ then (τ * ρ) v else v) = τ v
      simp only [hT]; exact h1 v
    · change (if v ∈ (verts (τ * ρ) _)ᶜ then (τ * ρ) v else v) = ρ v
      simp only [hT]; exact h2 v
  · obtain ⟨σ, S⟩ := x
    have hσ := (mem_sigma.1 hx).1
    refine hf _ _ _ fun v hv => ?_
    change σ v = if v ∈ verts σ S then σ v else v
    rw [if_pos hv]

lemma matchings_eq_mOn : matchings N = mOn (univ : Finset (Fin N)) := by
  ext σ
  rw [mem_mOn, matchings, mem_filter]
  simp only [mem_univ, true_and, iff_true]
  exact and_comm

/-- `W` as a sum over all matchings, each weighted by its number of completions. -/
theorem Wpoly_eq (G : SimpleGraph (Fin N)) (p : ℝ) :
    Wpoly G p = C ((matchings N).card : ℝ)⁻¹ *
      ∑ T : Finset (Fin N), ∑ σ ∈ mOn T,
        C ((mOn Tᶜ).card : ℝ) * ∏ v ∈ T.filter (fun v => v < σ v), C (Ymat G p v (σ v)) * X := by
  unfold Wpoly
  congr 1
  set f : Finset (Fin N) → Perm (Fin N) → ℝ[X] :=
    fun T σ => ∏ v ∈ T.filter (fun v => v < σ v), C (Ymat G p v (σ v)) * X with hf
  have h1 : ∀ σ ∈ mOn (univ : Finset (Fin N)),
      ∏ v ∈ univ.filter (fun v => v < σ v), (1 + C (Ymat G p v (σ v)) * X) =
        ∑ S ∈ (lows σ).powerset, f (verts σ S) σ := by
    intro σ hσ
    change ∏ v ∈ lows σ, _ = _
    rw [prod_one_add]
    refine sum_congr rfl fun S hS => ?_
    simp only [hf]
    rw [filter_verts (mem_mOn.1 hσ).1 (mem_powerset.1 hS)]
  rw [matchings_eq_mOn, sum_congr rfl h1, sum_split f]
  · refine sum_congr rfl fun T _ => sum_congr rfl fun σ _ => ?_
    rw [sum_const, nsmul_eq_mul, map_natCast]
  · intro T σ τ h
    simp only [hf]
    refine prod_congr (filter_congr fun v hv => by rw [h v hv]) fun v hv => ?_
    rw [h v (mem_filter.1 hv).1]

end

end OneFactorizations
