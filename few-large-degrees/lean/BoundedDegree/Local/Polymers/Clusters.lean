module

public import BoundedDegree.Local.Polymers.Expand

@[expose] public section

/-!
# The cluster decomposition, the majorant and the hard-core gas
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory
open scoped Real Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*} [MeasurableSpace S]
variable (D : Sys V S)

/-- A state reached from the covariance `Sm`. -/
structure Valid (Sm : V → V → ℂ) (δ : ℝ) (X : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ)
    (H : Finset (Sym2 V)) (lam : V → ℝ) : Prop where
  sym : ∀ u v, Q u v = Q v u
  op : Op δ Q
  out : ∀ u ∉ X, ∀ v ∉ X, Q u v = Sm u v
  cross : ∀ u ∈ X, ∀ v ∉ X, Q u v = lam u * Sm u v
  lam01 : ∀ u ∈ X, 0 ≤ lam u ∧ lam u ≤ 1
  n0 : ∀ v ∉ X, n v = 0
  th : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1
  thout : ∀ u ∉ X, ∀ v ∉ X, θ s(u, v) = 1
  thcross : ∀ u ∈ X, ∀ v ∉ X, θ s(u, v) = lam u
  hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X

def Inv (X : Finset V) (n : V → ℕ) (H : Finset (Sym2 V)) : Prop :=
  ∀ v ∈ X, 1 ≤ n v ∨ ∃ e ∈ H, v ∈ e

def newlam (lam : V → ℝ) (v : V) (s : ℝ) : V → ℝ := fun w => if w = v then 1 else s * lam w

lemma Valid.cov {Sm δ X n Q θ H lam} (h : Valid (V := V) Sm δ X n Q θ H lam) {u v : V} (hu : u ∈ X)
    (hv : v ∉ X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid Sm δ (insert v X) (bump n u v) (cut X s Q) (cutE X s θ) H (newlam lam v s) where
  sym a b := by
    unfold cut
    rw [h.sym a b]
    by_cases c : (a ∈ X ↔ b ∈ X)
    · rw [if_pos c, if_pos c.symm]
    · rw [if_neg c, if_neg fun c' => c c'.symm]
  op := h.op.cut X hs0 hs1
  out a ha b hb := by
    rw [mem_insert, not_or] at ha hb
    unfold cut
    rw [if_pos (by simp [ha.2, hb.2])]
    exact h.out a ha.2 b hb.2
  cross a ha b hb := by
    rw [mem_insert, not_or] at hb
    unfold cut newlam
    rcases mem_insert.1 ha with rfl | ha
    · rw [if_pos (by simp [hv, hb.2]), if_pos rfl, Complex.ofReal_one, one_mul]
      exact h.out a hv b hb.2
    · have : a ≠ v := fun e => hv (e ▸ ha)
      rw [if_neg (by simp [ha, hb.2]), if_neg this, h.cross a ha b hb.2]
      push_cast; ring
  lam01 a ha := by
    unfold newlam
    split_ifs with e
    · exact ⟨zero_le_one, le_rfl⟩
    · have ha' := (mem_insert.1 ha).resolve_left e
      exact ⟨mul_nonneg hs0 (h.lam01 a ha').1, mul_le_one₀ hs1 (h.lam01 a ha').1 (h.lam01 a ha').2⟩
  n0 a ha := by
    rw [mem_insert, not_or] at ha
    have : a ≠ u := fun e => ha.2 (e ▸ hu)
    simp [bump, h.n0 a ha.2, ha.1, this]
  th := cutE_mem hs0 hs1 h.th
  thout a ha b hb := by
    rw [mem_insert, not_or] at ha hb
    unfold cutE
    rw [if_neg (by rw [crosses_mk]; simp [ha.2, hb.2])]
    exact h.thout a ha.2 b hb.2
  thcross a ha b hb := by
    rw [mem_insert, not_or] at hb
    unfold cutE newlam
    rcases mem_insert.1 ha with rfl | ha
    · rw [if_neg (by rw [crosses_mk]; simp [hv, hb.2]), if_pos rfl]
      exact h.thout a hv b hb.2
    · have : a ≠ v := fun e => hv (e ▸ ha)
      rw [if_pos (by rw [crosses_mk]; exact Or.inl ⟨ha, hb.2⟩), if_neg this, h.thcross a ha b hb.2]
  hH e he w hw := mem_insert_of_mem (h.hH e he w hw)

lemma Valid.edge {Sm δ X n Q θ H lam} (h : Valid (V := V) Sm δ X n Q θ H lam) {u v : V} (hu : u ∈ X)
    (hv : v ∉ X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid Sm δ (insert v X) n (cut X s Q) (Function.update (cutE X s θ) s(u, v) 0) (insert s(u, v) H)
      (newlam lam v s) := by
  have c := h.cov hu hv hs0 hs1
  have ne : ∀ a b : V, b ∉ insert v X → s(a, b) ≠ s(u, v) := by
    intro a b hb e
    have : b ∈ s(u, v) := e ▸ Sym2.mem_mk_right a b
    rcases Sym2.mem_iff.1 this with rfl | rfl
    · exact hb (mem_insert_of_mem hu)
    · exact hb (mem_insert_self _ _)
  refine { c with n0 := ?_, th := fun e => update_mem c.th _ e, thout := ?_, thcross := ?_, hH := ?_ }
  · intro a ha
    exact h.n0 a fun m => ha (mem_insert_of_mem m)
  · intro a ha b hb
    rw [Function.update_of_ne (ne a b hb)]
    exact c.thout a ha b hb
  · intro a ha b hb
    rw [Function.update_of_ne (ne a b hb)]
    exact c.thcross a ha b hb
  · intro e he w hw
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact mem_insert_of_mem hu
      · exact mem_insert_self _ _
    · exact mem_insert_of_mem (h.hH e he w hw)

/-- Edge factors depend on the coordinates of the edge only. -/
def Loc : Prop := ∀ (e : Sym2 V) (x y : V → S), (∀ v ∈ e, x v = y v) → D.R e x = D.R e y

/-- The partition function of the whole system restricted to `A`. -/
def Sys.Z (Sm : V → V → ℂ) (A : Finset V) : ℂ := D.T A 0 Sm 1 ∅

lemma Sys.factor (hloc : Loc D) (A X : Finset V) (hXA : X ⊆ A) (n : V → ℕ) (Sm Q : V → V → ℂ)
    (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) (lam : V → ℝ) {δ : ℝ} (h : Valid Sm δ X n Q θ H lam) :
    D.T A n (cut X 0 Q) (cutE X 0 θ) H = D.T X n Q θ H * D.Z Sm (A \ X) := by
  obtain ⟨s0⟩ := D.nonempty
  set p : V → Prop := fun v => v ∈ X with hp
  set M1 : (V → S) → ℂ := fun x => (∏ v ∈ X, D.ζ (x v) ^ n v)
    * cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * D.ζ (x u) * D.ζ (x v))
    * (∏ e ∈ H, D.R e x) * ∏ e ∈ D.E X, (1 + (θ e : ℂ) * D.R e x) with hM1
  set M2 : (V → S) → ℂ := fun x =>
    cexp ((1 / 2) * ∑ u ∈ A \ X, ∑ v ∈ A \ X, Sm u v * D.ζ (x u) * D.ζ (x v))
    * ∏ e ∈ D.E (A \ X), (1 + D.R e x) with hM2
  have d1 : ∀ x y : V → S, (∀ v, p v → x v = y v) → M1 x = M1 y := by
    intro x y hxy
    have rH : ∀ e ∈ H, D.R e x = D.R e y := fun e he =>
      hloc e x y fun v hv => hxy v (h.hH e he v hv)
    have rE : ∀ e ∈ D.E X, D.R e x = D.R e y := fun e he =>
      hloc e x y fun v hv => hxy v ((mem_filter.1 he).2 v hv)
    have r1 : ∏ v ∈ X, D.ζ (x v) ^ n v = ∏ v ∈ X, D.ζ (y v) ^ n v :=
      prod_congr rfl fun v hv => by rw [hxy v hv]
    have r2 : ∑ u ∈ X, ∑ v ∈ X, Q u v * D.ζ (x u) * D.ζ (x v)
        = ∑ u ∈ X, ∑ v ∈ X, Q u v * D.ζ (y u) * D.ζ (y v) :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [hxy u hu, hxy v hv]
    have r3 : ∏ e ∈ H, D.R e x = ∏ e ∈ H, D.R e y := prod_congr rfl rH
    have r4 : ∏ e ∈ D.E X, (1 + (θ e : ℂ) * D.R e x) = ∏ e ∈ D.E X, (1 + (θ e : ℂ) * D.R e y) :=
      prod_congr rfl fun e he => by rw [rE e he]
    simp only [hM1]
    rw [r1, r2, r3, r4]
  have d2 : ∀ x y : V → S, (∀ v, ¬p v → x v = y v) → M2 x = M2 y := by
    intro x y hxy
    have m : ∀ v ∈ A \ X, x v = y v := fun v hv => hxy v (mem_sdiff.1 hv).2
    have rE : ∀ e ∈ D.E (A \ X), D.R e x = D.R e y := fun e he =>
      hloc e x y fun v hv => m v ((mem_filter.1 he).2 v hv)
    have r2 : ∑ u ∈ A \ X, ∑ v ∈ A \ X, Sm u v * D.ζ (x u) * D.ζ (x v)
        = ∑ u ∈ A \ X, ∑ v ∈ A \ X, Sm u v * D.ζ (y u) * D.ζ (y v) :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [m u hu, m v hv]
    have r4 : ∏ e ∈ D.E (A \ X), (1 + D.R e x) = ∏ e ∈ D.E (A \ X), (1 + D.R e y) :=
      prod_congr rfl fun e he => by rw [rE e he]
    simp only [hM2]
    rw [r2, r4]
  have dj : Disjoint X (A \ X) := disjoint_sdiff
  have un : X ∪ A \ X = A := union_sdiff_of_subset hXA
  -- the three integrands
  have f0 : ∀ x, D.f A n (cut X 0 Q) (cutE X 0 θ) H x = (∏ v, D.ρ (x v)) * M1 x * M2 x := by
    intro x
    have a1 : ∏ v ∈ A, D.ζ (x v) ^ n v = ∏ v ∈ X, D.ζ (x v) ^ n v := by
      refine (prod_subset hXA fun v _ hv => ?_).symm
      rw [h.n0 v hv, pow_zero]
    have a2 : ∑ u ∈ A, ∑ v ∈ A, cut X 0 Q u v * D.ζ (x u) * D.ζ (x v)
        = (∑ u ∈ X, ∑ v ∈ X, Q u v * D.ζ (x u) * D.ζ (x v))
          + ∑ u ∈ A \ X, ∑ v ∈ A \ X, Sm u v * D.ζ (x u) * D.ζ (x v) := by
      have su := sum_union dj (f := fun a => ∑ b ∈ A, cut X 0 Q a b * D.ζ (x a) * D.ζ (x b))
      rw [un] at su
      rw [su]
      congr 1
      · refine sum_congr rfl fun u hu => ?_
        refine (sum_subset hXA fun v _ hv => ?_).symm.trans (sum_congr rfl fun v hv => ?_)
        · unfold cut; rw [if_neg (by simp [hu, hv])]; simp
        · unfold cut; rw [if_pos (by simp [hu, hv])]
      · refine sum_congr rfl fun u hu => ?_
        have hu' := (mem_sdiff.1 hu).2
        refine (sum_subset sdiff_subset fun v hvA hv => ?_).symm.trans (sum_congr rfl fun v hv => ?_)
        · have hvX : v ∈ X := by
            by_contra c; exact hv (mem_sdiff.2 ⟨hvA, c⟩)
          unfold cut; rw [if_neg (by simp [hu', hvX])]; simp
        · have hv' := (mem_sdiff.1 hv).2
          unfold cut; rw [if_pos (by simp [hu', hv']), h.out u hu' v hv']
    have a3 : ∏ e ∈ D.E A, (1 + (cutE X 0 θ e : ℂ) * D.R e x)
        = (∏ e ∈ D.E X, (1 + (θ e : ℂ) * D.R e x)) * ∏ e ∈ D.E (A \ X), (1 + D.R e x) := by
      have dE : Disjoint (D.E X) (D.E (A \ X)) := by
        rw [disjoint_left]
        intro e
        induction e using Sym2.ind with
        | _ a b =>
          rw [D.mem_E, D.mem_E]
          rintro ⟨_, ha, _⟩ ⟨_, ha', _⟩
          exact (mem_sdiff.1 ha').2 ha
      have sub : D.E X ∪ D.E (A \ X) ⊆ D.E A := by
        intro e he
        rcases mem_union.1 he with he | he
        · exact mem_filter.2 ⟨(mem_filter.1 he).1, fun w hw => hXA ((mem_filter.1 he).2 w hw)⟩
        · exact mem_filter.2 ⟨(mem_filter.1 he).1, fun w hw => (mem_sdiff.1 ((mem_filter.1 he).2 w hw)).1⟩
      rw [← prod_subset sub, prod_union dE]
      · congr 1
        · refine prod_congr rfl fun e he => ?_
          have : ¬Crosses X e := fun ⟨_, v, hv, hv'⟩ => hv' ((mem_filter.1 he).2 v hv)
          unfold cutE; rw [if_neg this]
        · refine prod_congr rfl fun e he => ?_
          induction e using Sym2.ind with
          | _ a b =>
            rw [D.mem_E] at he
            have ha := (mem_sdiff.1 he.2.1).2
            have hb := (mem_sdiff.1 he.2.2).2
            unfold cutE
            rw [if_neg (by rw [crosses_mk]; simp [ha, hb]), h.thout a ha b hb, Complex.ofReal_one, one_mul]
      · intro e he ne
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_union, D.mem_E, D.mem_E, not_or] at ne
          rw [D.mem_E] at he
          have cr : Crosses X s(a, b) := by
            rw [crosses_mk]
            by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
            · exact absurd ⟨he.1, ha, hb⟩ ne.1
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨hb, ha⟩
            · exact absurd ⟨he.1, mem_sdiff.2 ⟨he.2.1, ha⟩, mem_sdiff.2 ⟨he.2.2, hb⟩⟩ ne.2
          unfold cutE
          rw [if_pos cr, zero_mul, Complex.ofReal_zero, zero_mul, add_zero]
    simp only [Sys.f, hM1, hM2]
    rw [a1, a2, a3, mul_add, Complex.exp_add]
    ring
  have f1 : ∀ x, D.f X n Q θ H x = (∏ v, D.ρ (x v)) * M1 x * 1 := by
    intro x; simp only [Sys.f, hM1]; ring
  have f2 : ∀ x, D.f (A \ X) 0 Sm 1 ∅ x = (∏ v, D.ρ (x v)) * 1 * M2 x := by
    intro x
    simp only [Sys.f, hM2, Pi.zero_apply, pow_zero, prod_const_one, prod_empty, Pi.one_apply,
      Complex.ofReal_one, one_mul, mul_one, mul_assoc]
  have one : ∀ (q : V → Prop) [DecidablePred q],
      ∫ y : Subtype q → S, ∏ i : Subtype q, D.ρ (y i) ∂(Measure.pi fun _ => D.μ) = 1 := by
    intro q _
    rw [integral_fintype_prod_eq_prod (fun _ => D.ρ) (μ := fun _ => D.μ)]
    simp [D.one]
  have c1 : ∀ (y : V → S) (M : (V → S) → ℂ), M = (fun _ => 1) → M y = 1 := fun y M h => by rw [h]
  unfold Sys.Z Sys.T
  simp only [f0, f1, f2]
  rw [split_integral D.μ (fun _ => D.ρ) p s0 M1 M2 d1 d2,
    split_integral D.μ (fun _ => D.ρ) p s0 M1 (fun _ => 1) d1 (fun _ _ _ => rfl),
    split_integral D.μ (fun _ => D.ρ) p s0 (fun _ => 1) M2 (fun _ _ _ => rfl) d2]
  simp only [mul_one, one p, one (fun v => ¬p v), one_mul]

lemma Sys.intble_step {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (B X : Finset V) (n : V → ℕ)
    {Q : V → V → ℂ} {θ : Sym2 V → ℝ} (H : Finset (Sym2 V)) (hQ : Op δ Q)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (u v : V) : IntervalIntegrable (D.step B X n Q θ H u v) volume 0 1 :=
  (D.continuous_step hδ hδκ B X n H hQ hθ u v).intervalIntegrable _ _

lemma sum_growth (X A : Finset V) (F : Finset V → V → ℂ) :
    ∑ B ∈ A.powerset.filter (fun B => X ⊆ B), ∑ v ∈ B \ X, F B v
      = ∑ v ∈ A \ X, ∑ B ∈ A.powerset.filter (fun B => insert v X ⊆ B), F B v := by
  refine sum_comm' fun B v => ?_
  simp only [mem_filter, mem_powerset, mem_sdiff, insert_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3, h2⟩, h1 h3, h4⟩
  · rintro ⟨⟨h1, h3, h2⟩, _, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem Sys.decomposition (hloc : Loc D) {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (Sm : V → V → ℂ)
    (A X : Finset V) (hXA : X ⊆ A) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V))
    (lam : V → ℝ) (h : Valid Sm δ X n Q θ H lam) :
    D.T A n Q θ H = ∑ B ∈ A.powerset.filter (fun B => X ⊆ B), D.K B X n Q θ H * D.Z Sm (A \ B) := by
  induction hk : (A \ X).card using Nat.strong_induction_on generalizing X n Q θ H lam with
  | _ k ih =>
    set F := A.powerset.filter (fun B => X ⊆ B) with hF
    have XF : X ∈ F := mem_filter.2 ⟨mem_powerset.2 hXA, Subset.rfl⟩
    -- each step, by induction
    have st : ∀ u ∈ X, ∀ v ∈ A \ X, ∫ s in (0:ℝ)..1, D.tstep A X n Q θ H u v s
        = ∑ B ∈ A.powerset.filter (fun B => insert v X ⊆ B),
            (∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s) * D.Z Sm (A \ B) := by
      intro u hu v hv
      have hvX := (mem_sdiff.1 hv).2
      have hlt : (A \ insert v X).card < k := by
        rw [← hk]
        refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun c => ?_⟩
        exact (mem_sdiff.1 (c hv)).2 (mem_insert_self _ _)
      have hA : insert v X ⊆ A := insert_subset (mem_sdiff.1 hv).1 hXA
      have e : Set.EqOn (D.tstep A X n Q θ H u v)
          (fun s => ∑ B ∈ A.powerset.filter (fun B => insert v X ⊆ B),
            D.step B X n Q θ H u v s * D.Z Sm (A \ B)) (Set.uIcc 0 1) := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have o1 := h.cov hu hvX (cl_nonneg s) (cl_le s)
        have o2 := h.edge hu hvX (cl_nonneg s) (cl_le s)
        have i1 := ih _ hlt (insert v X) hA _ _ _ _ _ o1 rfl
        have i2 := ih _ hlt (insert v X) hA _ _ _ _ _ o2 rfl
        simp only [Sys.tstep, Sys.step]
        rw [i1, i2, mul_sum]
        by_cases adj : D.G.Adj u v
        · simp only [if_pos adj]
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun B _ => by ring
        · simp only [if_neg adj, add_zero]
          exact sum_congr rfl fun B _ => by ring
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun B _ => intervalIntegral.integral_mul_const _ _
      · exact fun B _ => (D.intble_step hδ hδκ B X n H h.op h.th u v).mul_const _
    rw [D.identity hδ hδκ A X hXA n Q θ H h.sym h.op h.th h.hH, D.factor hloc A X hXA n Sm Q θ H lam h]
    have rhs : ∀ B ∈ F, D.K B X n Q θ H * D.Z Sm (A \ B)
        = (if B = X then D.T X n Q θ H * D.Z Sm (A \ X) else 0)
          + ∑ u ∈ X, ∑ v ∈ B \ X, (∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s) * D.Z Sm (A \ B) := by
      intro B hB
      have XB := (mem_filter.1 hB).2
      by_cases e : B = X
      · subst e
        rw [if_pos rfl, D.K_base Subset.rfl, Finset.sdiff_self]
        simp
      · have nb : ¬B ⊆ X := fun c => e (Subset.antisymm c XB)
        rw [if_neg e, zero_add, D.K_step nb, sum_mul]
        exact sum_congr rfl fun u _ => sum_mul _ _ _
    rw [sum_congr rfl rhs, sum_add_distrib, sum_ite_eq' F X, if_pos XF]
    refine congrArg₂ (· + ·) rfl ?_
    symm
    rw [sum_comm]
    symm
    refine sum_congr rfl fun u hu => ?_
    rw [hF, sum_growth X A fun B v => (∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s) * D.Z Sm (A \ B)]
    exact sum_congr rfl fun v hv => st u hu v hv

/-! ## The majorant -/

/-- What the majorant needs. -/
structure Bounds (D : Sys V S) (Sm : V → V → ℂ) (δ : ℝ) (Φ : ℕ → ℝ) (a q β : ℝ) (j : ℕ) : Prop where
  Φ0 : ∀ n, 0 ≤ Φ n
  a0 : 0 ≤ a
  q0 : 0 ≤ q
  β0 : 0 ≤ β
  step : ∀ n, Φ (n + 1) ≤ (n + 1) * a * Φ n
  row : ∀ u, ∑ v, ‖Sm u v‖ ≤ q
  deg : ∀ u, (univ.filter fun v => D.G.Adj u v).card ≤ j
  base : ∀ X n Q θ H lam, Valid Sm δ X n Q θ H lam → Inv X n H →
    ‖D.T X n Q θ H‖ ≤ β ^ H.card * ∏ v ∈ X, Φ (n v)
  small : 2 * q * a * Φ 1 * Real.exp 3 + 2 * j * β * Φ 0 * Real.exp 1 ≤ 1

def weight (Φ : ℕ → ℝ) (X : Finset V) (n : V → ℕ) (lam : V → ℝ) : ℝ :=
  ∏ v ∈ X, Φ (n v) * Real.exp ((n v + 1) * lam v)

lemma inv_cov {X : Finset V} {n : V → ℕ} {H : Finset (Sym2 V)} {u v : V} (h : ∀ w ∈ X, w ≠ u → 1 ≤ n w ∨ ∃ e ∈ H, w ∈ e) :
    Inv (insert v X) (bump n u v) H := by
  intro w hw
  by_cases hwv : w = v
  · exact Or.inl (by simp [bump, hwv])
  by_cases hwu : w = u
  · exact Or.inl (by simp only [bump, if_pos hwu]; omega)
  rcases h w ((mem_insert.1 hw).resolve_left hwv) hwu with c | c
  · exact Or.inl (by unfold bump; omega)
  · exact Or.inr c

lemma inv_edge {X : Finset V} {n : V → ℕ} {H : Finset (Sym2 V)} {u v : V} (h : ∀ w ∈ X, w ≠ u → 1 ≤ n w ∨ ∃ e ∈ H, w ∈ e) :
    Inv (insert v X) n (insert s(u, v) H) := by
  intro w hw
  by_cases hwv : w = v
  · exact Or.inr ⟨_, mem_insert_self _ _, hwv ▸ Sym2.mem_mk_right _ _⟩
  by_cases hwu : w = u
  · exact Or.inr ⟨_, mem_insert_self _ _, hwu ▸ Sym2.mem_mk_left _ _⟩
  rcases h w ((mem_insert.1 hw).resolve_left hwv) hwu with c | ⟨e, he, m⟩
  · exact Or.inl c
  · exact Or.inr ⟨e, mem_insert_of_mem he, m⟩

lemma norm_int_le {f g : ℝ → ℂ} {φ : ℝ → ℝ} (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f s‖ ≤ φ s)
    (hφ : IntervalIntegrable φ volume 0 1) : ‖∫ s in (0:ℝ)..1, f s‖ ≤ ∫ s in (0:ℝ)..1, φ s :=
  intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun s hs => h s ⟨hs.1.le, hs.2⟩) hφ

/-- The sum over the clusters containing `insert v X`, for one growth step from `u`. -/
lemma Sys.grow_le {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) {Sm : V → V → ℂ} {X : Finset V} {n Q θ H lam}
    (h : Valid Sm δ X n Q θ H lam) {u v : V} (hu : u ∈ X) (hv : v ∉ X) (E1 E2 : ℝ → ℝ)
    (c1 : Continuous E1) (c2 : Continuous E2)
    (b1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
      (2:ℝ) ^ (B \ insert v X).card * ‖D.K B (insert v X) (bump n u v) (cut X s Q) (cutE X s θ) H‖ ≤ E1 s)
    (b2 : D.G.Adj u v → ∀ s ∈ Set.Icc (0:ℝ) 1, ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
      (2:ℝ) ^ (B \ insert v X).card * ‖D.K B (insert v X) n (cut X s Q)
        (Function.update (cutE X s θ) s(u, v) 0) (insert s(u, v) H)‖ ≤ E2 s) :
    ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
        (2:ℝ) ^ (B \ insert v X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
      ≤ lam u * ∫ s in (0:ℝ)..1, (‖Sm u v‖ * E1 s + if D.G.Adj u v then E2 s else 0) := by
  set F := univ.powerset.filter (fun B : Finset V => insert v X ⊆ B) with hF
  have cn : ∀ B ∈ F, Continuous fun s => (2:ℝ) ^ (B \ insert v X).card * ‖D.step B X n Q θ H u v s‖ :=
    fun B _ => continuous_const.mul (D.continuous_step hδ hδκ B X n H h.op h.th u v).norm
  have le1 : ∑ B ∈ F, (2:ℝ) ^ (B \ insert v X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
      ≤ ∫ s in (0:ℝ)..1, ∑ B ∈ F, (2:ℝ) ^ (B \ insert v X).card * ‖D.step B X n Q θ H u v s‖ := by
    rw [intervalIntegral.integral_finsetSum fun B hB => (cn B hB).intervalIntegrable _ _]
    refine sum_le_sum fun B _ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
      (by positivity)
  refine le1.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_finsetSum _ cn).intervalIntegrable _ _) ?_ fun s hs => ?_
  · refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul ((continuous_const.mul c1).add ?_)
    exact c2.if_const _ continuous_const
  have hl := (h.lam01 u hu).1
  have q1 : ‖Q u v‖ = lam u * ‖Sm u v‖ := by
    rw [h.cross u hu v hv, norm_mul, Complex.norm_of_nonneg hl]
  have q2 : ‖(θ s(u, v) : ℂ)‖ = lam u := by
    rw [h.thcross u hu v hv, Complex.norm_of_nonneg hl]
  have each : ∀ B ∈ F, (2:ℝ) ^ (B \ insert v X).card * ‖D.step B X n Q θ H u v s‖
      ≤ lam u * ‖Sm u v‖ * ((2:ℝ) ^ (B \ insert v X).card
            * ‖D.K B (insert v X) (bump n u v) (cut X s Q) (cutE X s θ) H‖)
        + (if D.G.Adj u v then lam u * ((2:ℝ) ^ (B \ insert v X).card
            * ‖D.K B (insert v X) n (cut X s Q) (Function.update (cutE X s θ) s(u, v) 0)
              (insert s(u, v) H)‖) else 0) := by
    intro B _
    unfold Sys.step
    rw [cl_eq hs.1 hs.2]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans (le_of_eq ?_)
    split_ifs
    · rw [norm_mul, norm_mul, q1, q2]; ring
    · rw [norm_mul, q1, norm_zero]; ring
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, ← mul_sum, mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (b1 s hs) (mul_nonneg hl (norm_nonneg _))) ?_
  split_ifs with adj
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (b2 adj s hs) hl
  · simp

lemma norm_K_le {D : Sys V S} {B X : Finset V} (h : ¬B ⊆ X) (n Q θ H) :
    ‖D.K B X n Q θ H‖ ≤ ∑ u ∈ X, ∑ v ∈ B \ X, ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖ := by
  rw [D.K_step h]
  exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => norm_sum_le _ _)

lemma sum_growth' (X A : Finset V) (F : Finset V → V → ℝ) :
    ∑ B ∈ A.powerset.filter (fun B => X ⊆ B), ∑ v ∈ B \ X, F B v
      = ∑ v ∈ A \ X, ∑ B ∈ A.powerset.filter (fun B => insert v X ⊆ B), F B v := by
  refine sum_comm' fun B v => ?_
  simp only [mem_filter, mem_powerset, mem_sdiff, insert_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3, h2⟩, h1 h3, h4⟩
  · rintro ⟨⟨h1, h3, h2⟩, _, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

lemma two_pow_sdiff {B X : Finset V} {v : V} (hv : v ∉ X) (h : insert v X ⊆ B) :
    (2:ℝ) ^ (B \ X).card = 2 * 2 ^ (B \ insert v X).card := by
  have vB : v ∈ B \ X := mem_sdiff.2 ⟨h (mem_insert_self _ _), hv⟩
  rw [sdiff_insert, ← card_erase_add_one vB, pow_succ]
  ring

lemma weight_cov {D : Sys V S} {Sm δ Φ a q β j} (hb : Bounds D Sm δ Φ a q β j) {X : Finset V} {n : V → ℕ}
    {lam : V → ℝ} {u v : V} (hu : u ∈ X) (hv : v ∉ X) (hn : n v = 0) (hl : 0 ≤ lam u ∧ lam u ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    weight Φ (insert v X) (bump n u v) (newlam lam v s)
      ≤ (n u + 1) * a * Φ 1 * Real.exp 3 * (∏ w ∈ X, Φ (n w))
          * Real.exp (s * ∑ w ∈ X, (n w + 1) * lam w) := by
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  have rest : ∀ w ∈ X.erase u, Φ (bump n u v w) * Real.exp ((bump n u v w + 1) * newlam lam v s w)
      = Φ (n w) * Real.exp (s * ((n w + 1) * lam w)) := by
    intro w hw
    have h1 := ne_of_mem_erase hw
    have h2 : w ≠ v := fun e => hv (e ▸ mem_of_mem_erase hw)
    simp only [bump, newlam, if_neg h1, if_neg h2, add_zero]
    congr 2; ring
  have bv : bump n u v v = 1 := by simp [bump, hn, huv.symm]
  have bu : bump n u v u = n u + 1 := by simp [bump, huv]
  have lv : newlam lam v s v = 1 := by simp [newlam]
  have lu : newlam lam v s u = s * lam u := by simp [newlam, huv]
  unfold weight
  rw [prod_insert hv, ← mul_prod_erase X _ hu, prod_congr rfl rest, prod_mul_distrib,
    ← mul_prod_erase X (fun w => Φ (n w)) hu, mul_sum, ← add_sum_erase X _ hu, Real.exp_add,
    Real.exp_sum, bv, bu, lv, lu]
  set P := ∏ w ∈ X.erase u, Φ (n w)
  set E := ∏ w ∈ X.erase u, Real.exp (s * ((n w + 1) * lam w))
  have P0 : 0 ≤ P := prod_nonneg fun _ _ => hb.Φ0 _
  have E0 : 0 ≤ E := prod_nonneg fun _ _ => (Real.exp_pos _).le
  have e1 : Real.exp (((1:ℕ) + 1) * 1) = Real.exp 2 := by norm_num
  have e2 : Real.exp (((n u + 1 : ℕ) + 1) * (s * lam u))
      ≤ Real.exp (s * ((n u + 1) * lam u)) * Real.exp 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : s * lam u ≤ 1 := mul_le_one₀ hs.2 hl.1 hl.2
    push_cast
    nlinarith
  have e3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e1, e3]
  have k := mul_le_mul (hb.step (n u)) e2 (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (by positivity) hb.a0) (hb.Φ0 _))
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (mul_nonneg P0 E0))
    (mul_nonneg (hb.Φ0 1) (Real.exp_pos 2).le)
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

lemma weight_edge {D : Sys V S} {Sm δ Φ a q β j} (hb : Bounds D Sm δ Φ a q β j) {X : Finset V} {n : V → ℕ}
    {lam : V → ℝ} {v : V} (hv : v ∉ X) (hn : n v = 0) {s : ℝ} :
    weight Φ (insert v X) n (newlam lam v s)
      = Φ 0 * Real.exp 1 * (∏ w ∈ X, Φ (n w)) * Real.exp (s * ∑ w ∈ X, (n w + 1) * lam w) := by
  have rest : ∀ w ∈ X, Φ (n w) * Real.exp ((n w + 1) * newlam lam v s w)
      = Φ (n w) * Real.exp (s * ((n w + 1) * lam w)) := by
    intro w hw
    have h2 : w ≠ v := fun e => hv (e ▸ hw)
    simp only [newlam, if_neg h2]
    congr 2; ring
  unfold weight
  rw [prod_insert hv, prod_congr rfl rest, prod_mul_distrib, mul_sum, Real.exp_sum, hn]
  simp only [newlam, if_pos, Nat.cast_zero, zero_add, mul_one]
  ring

lemma integral_exp_line (c : ℝ) : c * ∫ s in (0:ℝ)..1, Real.exp (s * c) = Real.exp c - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have d : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun s => Real.exp (s * c)) (c * Real.exp (s * c)) s := by
    intro s _
    have := ((hasDerivAt_id s).mul_const c).exp
    simpa [mul_comm] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((by fun_prop : Continuous fun s => c * Real.exp (s * c)).intervalIntegrable _ _)]
  simp

theorem Sys.majorant {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) {Sm Φ a q β j} (hb : Bounds D Sm δ Φ a q β j)
    (X : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) (lam : V → ℝ)
    (h : Valid Sm δ X n Q θ H lam) (hi : Inv X n H) :
    ∑ B ∈ univ.powerset.filter (fun B => X ⊆ B), (2:ℝ) ^ (B \ X).card * ‖D.K B X n Q θ H‖
      ≤ β ^ H.card * weight Φ X n lam := by
  induction hk : (univ \ X).card using Nat.strong_induction_on generalizing X n Q θ H lam with
  | _ k ih =>
    set F := univ.powerset.filter (fun B : Finset V => X ⊆ B) with hF
    have XF : X ∈ F := mem_filter.2 ⟨mem_powerset.2 (subset_univ _), Subset.rfl⟩
    set P := ∏ w ∈ X, Φ (n w) with hP
    have P0 : 0 ≤ P := prod_nonneg fun _ _ => hb.Φ0 _
    set Λ := ∑ w ∈ X, ((n w : ℝ) + 1) * lam w with hΛ
    set c := β ^ H.card * P with hc
    have c0 : 0 ≤ c := mul_nonneg (pow_nonneg hb.β0 _) P0
    set I := ∫ s in (0:ℝ)..1, Real.exp (s * Λ) with hI
    have I0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
    have each : ∀ B ∈ F, (2:ℝ) ^ (B \ X).card * ‖D.K B X n Q θ H‖
        ≤ (if B = X then ‖D.T X n Q θ H‖ else 0)
          + ∑ u ∈ X, ∑ v ∈ B \ X, (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖ := by
      intro B hB
      have XB := (mem_filter.1 hB).2
      by_cases e : B = X
      · subst e
        rw [if_pos rfl, D.K_base Subset.rfl]
        simp
      · have nb : ¬B ⊆ X := fun c => e (Subset.antisymm c XB)
        rw [if_neg e, zero_add]
        refine (mul_le_mul_of_nonneg_left (norm_K_le nb n Q θ H) (by positivity)).trans (le_of_eq ?_)
        rw [mul_sum]
        exact sum_congr rfl fun u _ => mul_sum _ _ _
    have one : ∀ u ∈ X, ∑ v ∈ univ \ X, ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
          (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
        ≤ c * (((n u : ℝ) + 1) * lam u) * I := by
      intro u hu
      have hl := h.lam01 u hu
      set k1 := 2 * ((n u : ℝ) + 1) * a * Φ 1 * Real.exp 3 with hk1
      set k2 := 2 * β * Φ 0 * Real.exp 1 with hk2
      have k10 : 0 ≤ k1 := by
        have := hb.a0; have := hb.Φ0 1; positivity
      have k20 : 0 ≤ k2 := by
        have := hb.β0; have := hb.Φ0 0; positivity
      have per : ∀ v ∈ univ \ X, ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
            (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
          ≤ lam u * c * I * (‖Sm u v‖ * k1 + if D.G.Adj u v then k2 else 0) := by
        intro v hv
        have hvX := (mem_sdiff.1 hv).2
        have hlt : (univ \ insert v X).card < k := by
          rw [← hk]
          refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun c => ?_⟩
          exact (mem_sdiff.1 (c hv)).2 (mem_insert_self _ _)
        set E1 : ℝ → ℝ := fun s => c * (((n u : ℝ) + 1) * a * Φ 1 * Real.exp 3) * Real.exp (s * Λ) with hE1
        set E2 : ℝ → ℝ := fun s => c * (β * Φ 0 * Real.exp 1) * Real.exp (s * Λ) with hE2
        have g := D.grow_le hδ hδκ h hu hvX E1 E2 (by fun_prop) (by fun_prop) (fun s hs => by
          have o := h.cov hu hvX hs.1 hs.2
          have i := ih _ hlt _ _ _ _ _ _ o (inv_cov fun w hw _ => hi w hw) rfl
          refine i.trans ?_
          have w := weight_cov hb (lam := lam) hu hvX (h.n0 v hvX) hl hs
          refine (mul_le_mul_of_nonneg_left w (pow_nonneg hb.β0 _)).trans (le_of_eq ?_)
          simp only [hE1, hc, hP, hΛ]; ring) (fun adj s hs => by
          have o := h.edge hu hvX hs.1 hs.2
          have i := ih _ hlt _ _ _ _ _ _ o (inv_edge fun w hw _ => hi w hw) rfl
          have nH : s(u, v) ∉ H := fun m => hvX (h.hH _ m v (Sym2.mem_mk_right _ _))
          rw [weight_edge hb hvX (h.n0 v hvX), card_insert_of_notMem nH, pow_succ] at i
          refine i.trans (le_of_eq ?_)
          simp only [hE2, hc, hP, hΛ]; ring)
        have e2 : ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
              (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
            = 2 * ∑ B ∈ univ.powerset.filter (fun B => insert v X ⊆ B),
              (2:ℝ) ^ (B \ insert v X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖ := by
          rw [mul_sum]
          refine sum_congr rfl fun B hB => ?_
          rw [two_pow_sdiff hvX (mem_filter.1 hB).2, mul_assoc]
        rw [e2]
        refine (mul_le_mul_of_nonneg_left g zero_le_two).trans (le_of_eq ?_)
        have e3 : (∫ s in (0:ℝ)..1, (‖Sm u v‖ * E1 s + if D.G.Adj u v then E2 s else 0))
            = (‖Sm u v‖ * (c * (((n u : ℝ) + 1) * a * Φ 1 * Real.exp 3))
                + if D.G.Adj u v then c * (β * Φ 0 * Real.exp 1) else 0) * I := by
          rw [hI, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [hE1, hE2]
          split_ifs <;> ring
        rw [e3, hk1, hk2]
        split_ifs <;> ring
      refine (sum_le_sum per).trans ?_
      rw [← mul_sum]
      have tot : ∑ v ∈ univ \ X, (‖Sm u v‖ * k1 + if D.G.Adj u v then k2 else 0) ≤ (n u : ℝ) + 1 := by
        rw [sum_add_distrib, ← sum_mul]
        have s1 : ∑ v ∈ univ \ X, ‖Sm u v‖ ≤ q :=
          (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => norm_nonneg _).trans (hb.row u)
        have s2 : ∑ v ∈ univ \ X, (if D.G.Adj u v then k2 else 0) ≤ j * k2 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ k20
          exact_mod_cast (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hb.deg u)
        refine (add_le_add (mul_le_mul_of_nonneg_right s1 k10) s2).trans ?_
        have sm := mul_le_mul_of_nonneg_left hb.small (show (0:ℝ) ≤ (n u : ℝ) + 1 by positivity)
        have nn : (0:ℝ) ≤ n u := Nat.cast_nonneg _
        have z : 0 ≤ (n u : ℝ) * (2 * j * β * Φ 0 * Real.exp 1) := by
          have := hb.β0; have := hb.Φ0 0; positivity
        rw [hk1, hk2]
        nlinarith
      refine (mul_le_mul_of_nonneg_left tot (mul_nonneg (mul_nonneg hl.1 c0) I0)).trans (le_of_eq ?_)
      ring
    have tot : ∑ B ∈ F, ∑ u ∈ X, ∑ v ∈ B \ X,
          (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖
        ≤ c * (Real.exp Λ - 1) := by
      rw [sum_comm]
      have : c * (Real.exp Λ - 1) = ∑ u ∈ X, c * (((n u : ℝ) + 1) * lam u) * I := by
        rw [← integral_exp_line Λ, ← hI, ← sum_mul, ← mul_sum, ← hΛ]
        ring
      rw [this]
      refine sum_le_sum fun u hu => ?_
      rw [hF, sum_growth' X univ fun B v =>
        (2:ℝ) ^ (B \ X).card * ‖∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s‖]
      exact one u hu
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_ite_eq' F X, if_pos XF]
    refine (add_le_add (h.hH |> fun _ => hb.base X n Q θ H lam h hi) tot).trans (le_of_eq ?_)
    have w : weight Φ X n lam = P * Real.exp Λ := by
      unfold weight
      rw [prod_mul_distrib, ← Real.exp_sum]
    rw [w, ← hP, ← hc]
    ring

end

end BoundedDegree.Local.Polymers
