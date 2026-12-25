module

public import BoundedDegree.Local.Polymers.Cluster

@[expose] public section

/-!
# The interpolation identity, the cluster decomposition and the majorant
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory
open scoped Real Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*} [MeasurableSpace S]

/-- Integrals of functions of disjoint sets of coordinates. -/
lemma split_integral (μ : Measure S) [IsFiniteMeasure μ] (h : V → S → ℂ) (p : V → Prop) [DecidablePred p]
    (s0 : S) (M1 M2 : (V → S) → ℂ) (h1 : ∀ x y : V → S, (∀ v, p v → x v = y v) → M1 x = M1 y)
    (h2 : ∀ x y : V → S, (∀ v, ¬p v → x v = y v) → M2 x = M2 y) :
    ∫ x, (∏ v, h v (x v)) * M1 x * M2 x ∂(Measure.pi fun _ => μ)
      = (∫ y : Subtype p → S, (∏ i : Subtype p, h i (y i))
            * M1 (fun v => if hv : p v then y ⟨v, hv⟩ else s0) ∂(Measure.pi fun _ => μ))
        * ∫ z : {v // ¬p v} → S, (∏ i : {v // ¬p v}, h i (z i))
            * M2 (fun v => if hv : p v then s0 else z ⟨v, hv⟩) ∂(Measure.pi fun _ => μ) := by
  have e := measurePreserving_piEquivPiSubtypeProd (α := fun _ : V => S) (fun _ => μ) p
  rw [← integral_prod_mul, ← e.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun v => h v (x v))]
  have a1 : M1 x = M1 (fun v => if hv : p v then x v else s0) :=
    h1 _ _ fun v hv => by simp [hv]
  have a2 : M2 x = M2 (fun v => if hv : p v then s0 else x v) :=
    h2 _ _ fun v hv => by simp [hv]
  rw [a1, a2]
  simp only [dite_eq_ite]
  ring

variable (D : Sys V S)

lemma Sys.nonempty (D : Sys V S) : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.one
  rw [integral_of_isEmpty] at this
  exact zero_ne_one this

lemma Sys.mem_E {A : Finset V} {u v : V} : s(u, v) ∈ D.E A ↔ D.G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp [Sys.E, Sym2.mem_iff]

/-! ## The interpolation identity -/

def Sys.tstep (A X : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V))
    (u v : V) (s : ℝ) : ℂ :=
  Q u v * D.T A (bump n u v) (cut X (cl s) Q) (cutE X (cl s) θ) H
    + if D.G.Adj u v then
        (θ s(u, v) : ℂ) * D.T A n (cut X (cl s) Q)
          (Function.update (cutE X (cl s) θ) s(u, v) 0) (insert s(u, v) H)
      else 0

lemma cut_one (X : Finset V) (Q : V → V → ℂ) : cut X 1 Q = Q := by
  funext u v; unfold cut; split_ifs <;> simp

lemma cutE_one (X : Finset V) (θ : Sym2 V → ℝ) : cutE X 1 θ = θ := by
  funext e; unfold cutE; split_ifs <;> simp

lemma prod_bump (n : V → ℕ) (A : Finset V) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (z : V → ℂ) :
    ∏ w ∈ A, z w ^ bump n u v w = (∏ w ∈ A, z w ^ n w) * z u * z v := by
  unfold bump
  simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq', hu, hv, if_true]

lemma quad_cut (A X : Finset V) (hXA : X ⊆ A) (Q : V → V → ℂ) (hs : ∀ u v, Q u v = Q v u) (z : V → ℂ) (s : ℝ) :
    (1 / 2 : ℂ) * ∑ a ∈ A, ∑ b ∈ A, cut X s Q a b * z a * z b
      = (1 / 2) * (∑ a ∈ A, ∑ b ∈ A, cut X 0 Q a b * z a * z b)
        + s * ∑ u ∈ X, ∑ v ∈ A \ X, Q u v * z u * z v := by
  have key : ∑ a ∈ A, ∑ b ∈ A, cut X s Q a b * z a * z b
      = (∑ a ∈ A, ∑ b ∈ A, cut X 0 Q a b * z a * z b)
        + s * ∑ a ∈ A, ∑ b ∈ A, (if (a ∈ X ↔ b ∈ X) then 0 else Q a b * z a * z b) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold cut
    split_ifs <;> push_cast <;> ring
  have cross : ∑ a ∈ A, ∑ b ∈ A, (if (a ∈ X ↔ b ∈ X) then 0 else Q a b * z a * z b)
      = 2 * ∑ u ∈ X, ∑ v ∈ A \ X, Q u v * z u * z v := by
    have dj : Disjoint X (A \ X) := disjoint_sdiff
    have i1 : ∀ a ∈ X, ∑ b ∈ A, (if (a ∈ X ↔ b ∈ X) then 0 else Q a b * z a * z b)
        = ∑ b ∈ A \ X, Q a b * z a * z b := by
      intro a ha
      rw [sum_ite, sum_const_zero, zero_add]
      refine sum_congr ?_ fun _ _ => rfl
      ext b; simp [ha]
    have i2 : ∀ a ∈ A \ X, ∑ b ∈ A, (if (a ∈ X ↔ b ∈ X) then 0 else Q a b * z a * z b)
        = ∑ b ∈ X, Q a b * z a * z b := by
      intro a ha
      have ha' := (mem_sdiff.1 ha).2
      rw [sum_ite, sum_const_zero, zero_add]
      refine sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [mem_filter, ha', false_iff, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hXA h, h⟩⟩
    have su := sum_union dj (f := fun a => ∑ b ∈ A, (if (a ∈ X ↔ b ∈ X) then 0 else Q a b * z a * z b))
    rw [union_sdiff_of_subset hXA] at su
    rw [su, sum_congr rfl i1, sum_congr rfl i2, two_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs v u]; ring
  rw [key, cross]
  ring

lemma crossing_edges (A X : Finset V) (hXA : X ⊆ A) (F : Sym2 V → ℂ) :
    ∑ e ∈ D.E A, (if Crosses X e then F e else 0)
      = ∑ u ∈ X, ∑ v ∈ A \ X, if D.G.Adj u v then F s(u, v) else 0 := by
  rw [← sum_filter, ← sum_product' X (A \ X) (fun u v => if D.G.Adj u v then F s(u, v) else 0),
    ← sum_filter]
  symm
  refine sum_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun e he => ?_)
    (fun _ _ => rfl)
  · simp only [mem_filter, mem_product, mem_sdiff] at hp ⊢
    exact ⟨D.mem_E.2 ⟨hp.2, hXA hp.1.1, hp.1.2.1⟩, crosses_mk.2 (Or.inl ⟨hp.1.1, hp.1.2.2⟩)⟩
  · simp only [mem_filter, mem_product, mem_sdiff] at hp hq
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1.1) hq.1.2.2
  · induction e using Sym2.ind with
    | _ a b =>
      rw [mem_filter, D.mem_E, crosses_mk] at he
      obtain ⟨⟨adj, ha, hb⟩, h | h⟩ := he
      · exact ⟨(a, b), by simp [h.1, h.2, hb, adj], rfl⟩
      · exact ⟨(b, a), by simp [h.1, h.2, ha, adj.symm], Sym2.eq_swap⟩

lemma Sys.deriv_f (A X : Finset V) (hXA : X ⊆ A) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ)
    (H : Finset (Sym2 V)) (hs : ∀ u v, Q u v = Q v u) (hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X) (x : V → S) (s : ℝ) :
    HasDerivAt (fun s : ℝ => D.f A n (cut X s Q) (cutE X s θ) H x)
      (∑ u ∈ X, ∑ v ∈ A \ X,
        (Q u v * D.f A (bump n u v) (cut X s Q) (cutE X s θ) H x
          + if D.G.Adj u v then (θ s(u, v) : ℂ) * D.f A n (cut X s Q)
              (Function.update (cutE X s θ) s(u, v) 0) (insert s(u, v) H) x else 0)) s := by
  set z : V → ℂ := fun v => D.ζ (x v) with hz
  set C := ∑ u ∈ X, ∑ v ∈ A \ X, Q u v * z u * z v with hC
  set E0 := (1 / 2 : ℂ) * ∑ a ∈ A, ∑ b ∈ A, cut X 0 Q a b * z a * z b with hE0
  set c := (∏ v, D.ρ (x v)) * (∏ v ∈ A, z v ^ n v) with hc
  set h := ∏ e ∈ H, D.R e x with hh
  set P : ℝ → ℂ := fun s => ∏ e ∈ D.E A, (1 + (cutE X s θ e : ℂ) * D.R e x) with hP
  have hE : ∀ s : ℝ, (1 / 2 : ℂ) * ∑ a ∈ A, ∑ b ∈ A, cut X s Q a b * z a * z b = E0 + s * C :=
    fun s => quad_cut A X hXA Q hs z s
  have hf : (fun s : ℝ => D.f A n (cut X s Q) (cutE X s θ) H x)
      = fun s : ℝ => c * cexp (E0 + s * C) * h * P s := by
    funext s
    simp only [Sys.f, hc, hh, hP]
    rw [← hE s]
  set dP : ℂ := ∑ e ∈ D.E A, (if Crosses X e then
    (θ e : ℂ) * D.R e x * ∏ e' ∈ (D.E A).erase e, (1 + (cutE X s θ e' : ℂ) * D.R e' x) else 0) with hdP
  have dP1 : HasDerivAt P dP s := by
    have d1 : ∀ e ∈ D.E A, HasDerivAt (fun s : ℝ => 1 + (cutE X s θ e : ℂ) * D.R e x)
        (if Crosses X e then (θ e : ℂ) * D.R e x else 0) s := by
      intro e _
      unfold cutE
      split_ifs with he
      · have := ((((hasDerivAt_id s).ofReal_comp).mul_const (θ e : ℂ)).mul_const (D.R e x)).const_add 1
        simpa using this
      · exact hasDerivAt_const _ _
    refine (HasDerivAt.fun_finsetProd d1).congr_deriv ?_
    refine sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [smul_eq_mul, mul_comm]
    · rw [smul_zero]
  have dE : HasDerivAt (fun s : ℝ => cexp (E0 + s * C)) (cexp (E0 + s * C) * C) s := by
    have := ((((hasDerivAt_id s).ofReal_comp).mul_const C).const_add E0).cexp
    simpa using this
  rw [hf]
  refine (((dE.const_mul c).mul_const h).mul dP1).congr_deriv ?_
  have hb : ∀ u ∈ X, ∀ v ∈ A \ X, Q u v * D.f A (bump n u v) (cut X s Q) (cutE X s θ) H x
      = c * cexp (E0 + s * C) * h * P s * (Q u v * z u * z v) := by
    intro u hu v hv
    simp only [Sys.f, hc, hh, hP]
    rw [← hE s, prod_bump n A (hXA hu) (mem_sdiff.1 hv).1 (fun w => D.ζ (x w))]
    simp only [hz]
    ring
  have he : ∀ u ∈ X, ∀ v ∈ A \ X, (if D.G.Adj u v then (θ s(u, v) : ℂ) * D.f A n (cut X s Q)
        (Function.update (cutE X s θ) s(u, v) 0) (insert s(u, v) H) x else 0)
      = if D.G.Adj u v then c * cexp (E0 + s * C) * h * ((θ s(u, v) : ℂ) * D.R s(u, v) x
          * ∏ e' ∈ (D.E A).erase s(u, v), (1 + (cutE X s θ e' : ℂ) * D.R e' x)) else 0 := by
    intro u hu v hv
    split_ifs with adj
    swap; · rfl
    have mE : s(u, v) ∈ D.E A := D.mem_E.2 ⟨adj, hXA hu, (mem_sdiff.1 hv).1⟩
    have nH : s(u, v) ∉ H := fun m => (mem_sdiff.1 hv).2 (hH _ m v (by simp))
    have pe : ∏ e ∈ D.E A, (1 + ((Function.update (cutE X s θ) s(u, v) 0 e : ℝ) : ℂ) * D.R e x)
        = ∏ e' ∈ (D.E A).erase s(u, v), (1 + (cutE X s θ e' : ℂ) * D.R e' x) := by
      rw [← mul_prod_erase _ _ mE, Function.update_self, Complex.ofReal_zero, zero_mul, add_zero, one_mul]
      exact prod_congr rfl fun e he => by rw [Function.update_of_ne (ne_of_mem_erase he)]
    simp only [Sys.f, hc, hh]
    rw [pe, prod_insert nH, ← hE s]
    simp only [hz]
    ring
  have R : (∑ u ∈ X, ∑ v ∈ A \ X,
        (Q u v * D.f A (bump n u v) (cut X s Q) (cutE X s θ) H x
          + if D.G.Adj u v then (θ s(u, v) : ℂ) * D.f A n (cut X s Q)
              (Function.update (cutE X s θ) s(u, v) 0) (insert s(u, v) H) x else 0))
      = c * cexp (E0 + s * C) * h * P s * C + c * cexp (E0 + s * C) * h * dP := by
    rw [hdP, crossing_edges D A X hXA]
    generalize cexp (E0 + (s:ℂ) * C) = Z at hb he ⊢
    rw [hC]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [hb u hu v hv, he u hu v hv, mul_ite, mul_zero]
  rw [R]
  ring

lemma Sys.identity {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (A X : Finset V) (hXA : X ⊆ A) (n : V → ℕ)
    (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) (hs : ∀ u v, Q u v = Q v u)
    (hQ : Op δ Q) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X) :
    D.T A n Q θ H = D.T A n (cut X 0 Q) (cutE X 0 θ) H
      + ∑ u ∈ X, ∑ v ∈ A \ X, ∫ s in (0:ℝ)..1, D.tstep A X n Q θ H u v s := by
  -- integrability of the joint integrands
  set ν : Measure (V → S) := Measure.pi fun _ => D.μ with hν
  have joint : ∀ (n' : V → ℕ) (H' : Finset (Sym2 V)) (θ' : ℝ → Sym2 V → ℝ),
      (∀ e, Measurable fun s => θ' s e) → (∀ s e, 0 ≤ θ' s e ∧ θ' s e ≤ 1) →
      Integrable (fun p : ℝ × (V → S) => D.f A n' (cut X (cl p.1) Q) (θ' p.1) H' p.2)
        ((volume.restrict (Set.uIoc (0:ℝ) 1)).prod ν) := by
    intro n' H' θ' mθ bθ
    obtain ⟨C, hC⟩ := D.norm_f_le hδ hδκ A n' H'
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
      rw [Set.uIoc_of_le zero_le_one]; infer_instance
    have g := (integrable_const (1:ℝ) (μ := volume.restrict (Set.uIoc (0:ℝ) 1))).mul_prod
      (D.dom_int.const_mul C)
    refine g.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have mz : ∀ v : V, Measurable fun p : ℝ × (V → S) => D.ζ (p.2 v) := fun v =>
        D.mζ.comp ((measurable_pi_apply v).comp measurable_snd)
      have mr : ∀ v : V, Measurable fun p : ℝ × (V → S) => D.ρ (p.2 v) := fun v =>
        D.mρ.comp ((measurable_pi_apply v).comp measurable_snd)
      have mR : ∀ e, Measurable fun p : ℝ × (V → S) => D.R e p.2 := fun e => (D.mR e).comp measurable_snd
      have mθ' : ∀ e, Measurable fun p : ℝ × (V → S) => θ' p.1 e := fun e => (mθ e).comp measurable_fst
      have mQ : ∀ u v, Measurable fun p : ℝ × (V → S) => cut X (cl p.1) Q u v := fun u v =>
        (continuous_cut X (continuous_cl) (Q := fun _ : ℝ => Q) (fun _ _ => continuous_const) u v).measurable.comp
          measurable_fst
      unfold Sys.f
      fun_prop
    · have := hC _ _ (hQ.cut X (cl_nonneg p.1) (cl_le p.1)) (bθ p.1) p.2
      simpa using this
  have mcut : ∀ e, Measurable fun s => cutE X (cl s) θ e := fun e =>
    (continuous_cutE X continuous_cl (θ := fun _ : ℝ => θ) (fun _ => continuous_const) e).measurable
  have bcut : ∀ s e, 0 ≤ cutE X (cl s) θ e ∧ cutE X (cl s) θ e ≤ 1 := fun s e =>
    cutE_mem (cl_nonneg s) (cl_le s) hθ e
  have mupd : ∀ e0 e, Measurable fun s => Function.update (cutE X (cl s) θ) e0 0 e := by
    intro e0 e
    rcases eq_or_ne e e0 with rfl | hne
    · simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hne]; exact mcut e
  set F : V → V → ℝ × (V → S) → ℂ := fun u v p =>
    Q u v * D.f A (bump n u v) (cut X (cl p.1) Q) (cutE X (cl p.1) θ) H p.2
      + if D.G.Adj u v then (θ s(u, v) : ℂ) * D.f A n (cut X (cl p.1) Q)
          (Function.update (cutE X (cl p.1) θ) s(u, v) 0) (insert s(u, v) H) p.2 else 0 with hF
  have iF : ∀ u v, Integrable (F u v) ((volume.restrict (Set.uIoc (0:ℝ) 1)).prod ν) := by
    intro u v
    refine ((joint _ _ _ mcut bcut).const_mul _).add ?_
    by_cases adj : D.G.Adj u v
    · simp only [if_pos adj]
      exact (joint _ _ _ (mupd _) fun s e => update_mem (bcut s) _ e).const_mul _
    · simp only [if_neg adj]; exact integrable_zero _ _ _
  have sw : ∀ u v, ∫ s in (0:ℝ)..1, D.tstep A X n Q θ H u v s = ∫ x, (∫ s in (0:ℝ)..1, F u v (s, x)) ∂ν := by
    intro u v
    rw [← intervalIntegral_integral_swap (f := fun s x => F u v (s, x)) (iF u v)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have o := hQ.cut X (cl_nonneg s) (cl_le s)
    have i1 := D.integrable_f hδ hδκ A (bump n u v) H o (bcut s)
    simp only [Sys.tstep, hF]
    by_cases adj : D.G.Adj u v
    · have i2 := D.integrable_f hδ hδκ A n (insert s(u, v) H) o (fun e => update_mem (bcut s) s(u, v) e)
      simp only [if_pos adj, Sys.T]
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    · simp only [if_neg adj, add_zero, Sys.T]
      rw [integral_const_mul]
  have ftc : ∀ᵐ x ∂ν, D.f A n Q θ H x = D.f A n (cut X 0 Q) (cutE X 0 θ) H x
      + ∑ u ∈ X, ∑ v ∈ A \ X, ∫ s in (0:ℝ)..1, F u v (s, x) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have cF : ∀ u v, IntervalIntegrable (fun s => F u v (s, x)) volume 0 1 := by
      intro u v
      refine Continuous.intervalIntegrable ?_ _ _
      have cQ : ∀ u' v', Continuous fun s => cut X (cl s) Q u' v' := fun u' v' =>
        continuous_cut X continuous_cl (Q := fun _ : ℝ => Q) (fun _ _ => continuous_const) u' v'
      have c2 : ∀ e, Continuous fun s => cutE X (cl s) θ e := fun e =>
        continuous_cutE X continuous_cl (θ := fun _ : ℝ => θ) (fun _ => continuous_const) e
      have c3 : ∀ e0 e, Continuous fun s => Function.update (cutE X (cl s) θ) e0 0 e := by
        intro e0 e
        rcases eq_or_ne e e0 with rfl | hne
        · simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne hne]; exact c2 e
      simp only [hF]
      refine Continuous.add ?_ ?_
      · unfold Sys.f; fun_prop
      · split_ifs
        · unfold Sys.f; fun_prop
        · exact continuous_const
    have ci : ∀ u ∈ X, IntervalIntegrable (fun s => ∑ v ∈ A \ X, F u v (s, x)) volume 0 1 := fun u _ => by
      have := IntervalIntegrable.sum (A \ X) (fun v _ => cF u v)
      simpa only [Finset.sum_fn] using this
    have ct : IntervalIntegrable (fun s => ∑ u ∈ X, ∑ v ∈ A \ X, F u v (s, x)) volume 0 1 := by
      have := IntervalIntegrable.sum X ci
      simpa only [Finset.sum_fn] using this
    have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => D.f A n (cut X s Q) (cutE X s θ) H x) zero_le_one
      (f' := fun s => ∑ u ∈ X, ∑ v ∈ A \ X, F u v (s, x))
      (HasDerivAt.continuousOn (fun s _ => D.deriv_f A X hXA n Q θ H hs hH x s))
      (fun s hs' => by
        have := D.deriv_f A X hXA n Q θ H hs hH x s
        simpa only [hF, cl_eq hs'.1.le hs'.2.le] using this) ct
    simp only [cut_one, cutE_one] at d
    have e : ∫ s in (0:ℝ)..1, ∑ u ∈ X, ∑ v ∈ A \ X, F u v (s, x)
        = ∑ u ∈ X, ∑ v ∈ A \ X, ∫ s in (0:ℝ)..1, F u v (s, x) := by
      rw [intervalIntegral.integral_finsetSum ci]
      exact sum_congr rfl fun u _ => intervalIntegral.integral_finsetSum fun v _ => cF u v
    rw [e] at d
    rw [d]; ring
  have iI : ∀ u v, Integrable (fun x => ∫ s in (0:ℝ)..1, F u v (s, x)) ν := by
    intro u v
    have := (iF u v).integral_prod_right
    simpa only [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one] using this
  have i0 : Integrable (D.f A n (cut X 0 Q) (cutE X 0 θ) H) ν :=
    D.integrable_f hδ hδκ A n H (hQ.cut X le_rfl zero_le_one) (cutE_mem le_rfl zero_le_one hθ)
  have isum : Integrable (fun x => ∑ u ∈ X, ∑ v ∈ A \ X, ∫ s in (0:ℝ)..1, F u v (s, x)) ν :=
    integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iI u v
  unfold Sys.T
  rw [← hν, integral_congr_ae ftc, integral_add i0 isum]
  congr 1
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iI u v]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ => iI u v]
  exact sum_congr rfl fun v _ => (sw u v).symm

end

end BoundedDegree.Local.Polymers
