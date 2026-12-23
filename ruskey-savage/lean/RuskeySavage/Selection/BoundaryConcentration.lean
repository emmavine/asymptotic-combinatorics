module

public import RuskeySavage.Selection.Covariances

@[expose] public section

/-!
# Concentration of a signed degree sum by its boundary (the boundary concentration lemma)

For a `GoodLocal` forest weight and alternating signs `σ`, the variance of `∑_{v ∈ S} σ_v deg v` is at most a
quarter of the number of forest edges with exactly one end in `S`. Since a factor on the degrees keeps the
weight `GoodLocal`, this holds under every exponential tilt, hence the sub-Gaussian bound.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Integrating a variance bound -/

lemma mgf_of_var {Ω : Type*} (s : Finset Ω) (w Y : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (h1 : ∑ x ∈ s, w x = 1)
    (h0 : ∑ x ∈ s, w x * Y x = 0) (B : ℝ)
    (hv : ∀ t : ℝ, wcov s (fun x => w x * Real.exp (t * Y x)) Y Y ≤
      B * (∑ x ∈ s, w x * Real.exp (t * Y x)) ^ 2) (t : ℝ) :
    ∑ x ∈ s, w x * Real.exp (t * Y x) ≤ Real.exp (B * t ^ 2 / 2) := by
  set M : ℝ → ℝ := fun t => ∑ x ∈ s, w x * Real.exp (t * Y x) with hM
  set M1 : ℝ → ℝ := fun t => ∑ x ∈ s, w x * Real.exp (t * Y x) * Y x with hM1
  set M2 : ℝ → ℝ := fun t => ∑ x ∈ s, w x * Real.exp (t * Y x) * (Y x * Y x) with hM2
  have Mpos : ∀ t, 0 < M t := by
    intro t
    refine sum_pos' (fun x hx => mul_nonneg (hw x hx) (Real.exp_pos _).le) ?_
    by_contra c
    push Not at c
    have : ∑ x ∈ s, w x = 0 := sum_eq_zero fun x hx => by
      have := c x hx
      have q := le_antisymm (nonpos_of_mul_nonpos_left this (Real.exp_pos _)) (hw x hx)
      exact q
    rw [h1] at this
    exact one_ne_zero this
  have de : ∀ (x : Ω) (t : ℝ), HasDerivAt (fun t => Real.exp (t * Y x)) (Real.exp (t * Y x) * Y x) t := by
    intro x t
    simpa using ((hasDerivAt_id t).mul_const (Y x)).exp
  have dM : ∀ t, HasDerivAt M (M1 t) t := by
    intro t
    refine HasDerivAt.fun_sum fun x _ => ?_
    refine ((de x t).const_mul (w x)).congr_deriv ?_
    ring
  have dM1 : ∀ t, HasDerivAt M1 (M2 t) t := by
    intro t
    refine HasDerivAt.fun_sum fun x _ => ?_
    refine (((de x t).const_mul (w x)).mul_const (Y x)).congr_deriv ?_
    ring
  set g : ℝ → ℝ := fun t => Real.log (M t) - B * t ^ 2 / 2 with hg
  set g1 : ℝ → ℝ := fun t => M1 t / M t - B * t with hg1
  have dsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => B * t ^ 2 / 2) (B * t) t := by
    intro t
    refine (((hasDerivAt_pow 2 t).const_mul B).div_const 2).congr_deriv ?_
    push_cast
    ring
  have dg : ∀ t, HasDerivAt g (g1 t) t := fun t =>
    ((dM t).log (Mpos t).ne').sub (dsq t)
  have dg1 : ∀ t, HasDerivAt g1 ((M2 t * M t - M1 t * M1 t) / M t ^ 2 - B) t := by
    intro t
    have dl : HasDerivAt (fun t : ℝ => B * t) B t := by
      simpa using (hasDerivAt_id t).const_mul B
    exact ((dM1 t).div (dM t) (Mpos t).ne').sub dl
  have anti : Antitone g1 := by
    refine antitone_of_deriv_nonpos (fun t => (dg1 t).differentiableAt) fun t => ?_
    rw [(dg1 t).deriv, sub_nonpos, div_le_iff₀ (pow_pos (Mpos t) 2)]
    have := hv t
    unfold wcov at this
    rw [mul_comm (M2 t)]
    exact this
  have z1 : g1 0 = 0 := by
    have : M1 0 = 0 := by simp [hM1, h0]
    simp [hg1, this]
  have z : g 0 = 0 := by
    have : M 0 = 1 := by simp [hM, h1]
    simp [hg, this]
  have cont : Continuous g := continuous_iff_continuousAt.2 fun t => (dg t).continuousAt
  have key : g t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) cont.continuousOn
          (fun u _ => (dg u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [interior_Ici] at hu
        rw [(dg u).deriv, ← z1]
        exact anti (le_of_lt hu)
      have := this Set.self_mem_Ici ht ht
      rwa [z] at this
    · have : MonotoneOn g (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0) cont.continuousOn
          (fun u _ => (dg u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [interior_Iic] at hu
        rw [(dg u).deriv, ← z1]
        exact anti (le_of_lt hu)
      have := this ht Set.self_mem_Iic ht
      rwa [z] at this
  have : Real.log (M t) ≤ B * t ^ 2 / 2 := by
    have := key
    simp only [hg] at this
    linarith
  calc M t = Real.exp (Real.log (M t)) := (Real.exp_log (Mpos t)).symm
    _ ≤ _ := Real.exp_le_exp.2 this

/-! ## The variance bound -/

lemma wcov_sum_sum {Ω ι κ : Type*} (s : Finset Ω) (w : Ω → ℝ) (I : Finset ι) (J : Finset κ)
    (f : ι → Ω → ℝ) (g : κ → Ω → ℝ) :
    wcov s w (fun x => ∑ i ∈ I, f i x) (fun x => ∑ j ∈ J, g j x) =
      ∑ i ∈ I, ∑ j ∈ J, wcov s w (f i) (g j) := by
  unfold wcov
  simp_rw [sum_sub_distrib]
  congr 1
  · simp_rw [← mul_sum]
    congr 1
    simp_rw [sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  · have e1 : ∑ x ∈ s, w x * ∑ i ∈ I, f i x = ∑ i ∈ I, ∑ x ∈ s, w x * f i x := by
      simp_rw [mul_sum]; rw [sum_comm]
    have e2 : ∑ x ∈ s, w x * ∑ j ∈ J, g j x = ∑ j ∈ J, ∑ x ∈ s, w x * g j x := by
      simp_rw [mul_sum]; rw [sum_comm]
    rw [e1, e2, sum_mul_sum]

lemma wcov_congr {Ω : Type*} {s : Finset Ω} {w f f' g g' : Ω → ℝ} (hf : ∀ x ∈ s, f x = f' x)
    (hg : ∀ x ∈ s, g x = g' x) : wcov s w f g = wcov s w f' g' := by
  unfold wcov
  congr 1
  · exact congrArg _ (sum_congr rfl fun x hx => by rw [hf x hx, hg x hx])
  · exact congrArg₂ _ (sum_congr rfl fun x hx => by rw [hf x hx])
      (sum_congr rfl fun x hx => by rw [hg x hx])

lemma wcov_mul_mul {Ω : Type*} (s : Finset Ω) (w f g : Ω → ℝ) (a b : ℝ) :
    wcov s w (fun x => a * f x) (fun x => b * g x) = a * b * wcov s w f g := by
  unfold wcov
  have e : ∀ (c : ℝ) (h : Ω → ℝ), ∑ x ∈ s, w x * (c * h x) = c * ∑ x ∈ s, w x * h x := by
    intro c h
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x ∈ s, w x * (a * f x * (b * g x)) = a * b * ∑ x ∈ s, w x * (f x * g x) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e, e, e2]; ring

lemma wcov_sub_const {Ω : Type*} (s : Finset Ω) (w f : Ω → ℝ) (c : ℝ) :
    wcov s w (fun x => f x - c) (fun x => f x - c) = wcov s w f f := by
  unfold wcov
  have a1 : ∑ x ∈ s, w x * (f x - c) = (∑ x ∈ s, w x * f x) - c * ∑ x ∈ s, w x := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have a2 : ∑ x ∈ s, w x * ((f x - c) * (f x - c)) =
      (∑ x ∈ s, w x * (f x * f x)) - 2 * c * (∑ x ∈ s, w x * f x) + c ^ 2 * ∑ x ∈ s, w x := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [a1, a2]; ring

/-- The edges of `F` with exactly one end in `S`. -/
def bdry (F : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  F.filter fun e => (∃ a ∈ e, a ∈ S) ∧ ∃ b ∈ e, b ∉ S

/-- The signed degrees of a set of vertices only see the edges with one end in it. -/
lemma signed_dg {F S : Finset (Sym2 V)} {A : Finset V} {σ : V → ℝ} (hS : S ⊆ F) (hl : IsLoopless F) :
    ∑ u ∈ A, σ u * dg F u S = ∑ e ∈ S, ∑ u ∈ A.filter (fun u => u ∈ e), σ u := by
  have : ∀ u, dg F u S = ∑ e ∈ S, if u ∈ e then (1 : ℝ) else 0 := by
    intro u
    unfold dg inc
    rw [sum_boole]
    congr 2
    ext e
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩
  simp_rw [this, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => (sum_filter _ _).symm

lemma signed_edge {σ : V → ℝ} {a b : V} (hab : a ≠ b) (A : Finset V) (hσ : σ b = -σ a) :
    ∑ u ∈ A.filter (fun u => u ∈ s(a, b)), σ u = (if a ∈ A then σ a else 0) - if b ∈ A then σ a else 0 := by
  have : A.filter (fun u => u ∈ s(a, b)) = A.filter (fun u => u = a) ∪ A.filter (fun u => u = b) := by
    ext u; simp [Sym2.mem_iff, and_or_left]
  rw [this, sum_union (by
    refine disjoint_left.2 fun u h1 h2 => hab ?_
    rw [← (mem_filter.1 h1).2, ← (mem_filter.1 h2).2]), filter_eq', filter_eq']
  rw [sub_eq_add_neg]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp [hσ]

/-- Along a path, an edge of the path separates the ends from each other. -/
lemma split_path {F : Finset (Sym2 V)} (hl : IsLoopless F) {a b u w : V} (p : (edgeGraph F).Walk u w)
    (hp : p.IsPath) (d : (edgeGraph F).Dart) (hd : d ∈ p.darts) (ha : d.fst = a) (hb : d.snd = b) :
    Reach (F.erase s(a, b)) u a ∧ Reach (F.erase s(a, b)) b w := by
  have transfer : ∀ {x y : V} (q : (edgeGraph F).Walk x y), s(a, b) ∉ q.edges →
      Reach (F.erase s(a, b)) x y := by
    intro x y q hq
    refine ⟨q.transfer _ fun e he => ?_⟩
    rw [edgeGraph, edgeSet_fromEdgeSet]
    exact ⟨mem_coe.2 (mem_erase.2 ⟨fun c => hq (c ▸ he), walk_mem hl q e he⟩),
      (edgeGraph F).not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  induction p with
  | nil => simp at hd
  | @cons u u1 w hadj p ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.darts_cons, List.mem_cons] at hd
    have nu : ∀ e, u ∈ e → e ∉ p.edges := by
      intro e hu he
      induction e using Sym2.ind with
      | h x y =>
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        · exact hp.2 (p.fst_mem_support_of_mem_edges he)
        · exact hp.2 (p.snd_mem_support_of_mem_edges he)
    rcases hd with rfl | hd
    · simp only at ha hb
      subst ha hb
      exact ⟨Reachable.refl _, transfer p (nu _ (Sym2.mem_mk_left _ _))⟩
    · obtain ⟨h1, h2⟩ := ih hp.1 hd
      have mem : s(a, b) ∈ p.edges := by
        rw [← ha, ← hb]
        exact List.mem_map_of_mem (f := Dart.edge) hd
      have ne : s(u, u1) ≠ s(a, b) := fun c => nu (s(a, b)) (c ▸ Sym2.mem_mk_left _ _) mem
      have m : s(u, u1) ∈ F := walk_mem hl (Walk.cons hadj p) _ (by simp)
      exact ⟨(adj_of_mem (mem_erase.2 ⟨ne, m⟩) hadj.ne).reachable.trans h1, h2⟩

section Var

variable {F : Finset (Sym2 V)} (hl : IsLoopless F) (ha : IsAcyc F) {φ : V → Finset (Sym2 V) → ℝ}
  (hφ : ∀ v T, 0 ≤ φ v T) (hg : ∀ v, GoodLocal (inc F v) (φ v)) (σ : V → ℝ) (σ1 : ∀ v, σ v * σ v = 1)
  (σa : ∀ u v, s(u, v) ∈ F → σ v = -σ u)
include hl ha hφ hg σ1 σa

/-- Different trees are uncorrelated. -/
lemma cov_far {u w : V} (h : ¬ Reach F u w) : wcov F.powerset (gw F φ) (dg F u) (dg F w) = 0 := by
  classical
  have huw : u ≠ w := fun c => h (c ▸ Reachable.refl u)
  set τ : V → ℝ := fun v => if Reach F u v then σ v else -σ v with hτ
  have τ1 : ∀ v, τ v * τ v = 1 := by
    intro v
    simp only [hτ]
    split_ifs
    · exact σ1 v
    · rw [neg_mul_neg]; exact σ1 v
  have τa : ∀ a b, s(a, b) ∈ F → τ b = -τ a := by
    intro a b hab
    have iff : Reach F u a ↔ Reach F u b :=
      ⟨fun r => reach_closed hl hab (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) r,
        fun r => reach_closed hl hab (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) r⟩
    simp only [hτ, iff]
    split_ifs <;> rw [σa a b hab]
  have c1 := deg_cov_nonpos hl ha hφ hg σ σ1 σa huw
  have c2 := deg_cov_nonpos hl ha hφ hg τ τ1 τa huw
  have e : τ u * τ w = -(σ u * σ w) := by
    have a : Reach F u u := Reachable.refl u
    simp only [hτ, if_pos a, if_neg h]; ring
  rw [e, neg_mul] at c2
  have z : σ u * σ w * wcov F.powerset (gw F φ) (dg F u) (dg F w) = 0 := le_antisymm c1 (by linarith)
  have ne : σ u * σ w ≠ 0 := by
    intro c
    have : (σ u * σ w) * (σ u * σ w) = 1 := by
      rw [mul_mul_mul_comm, σ1, σ1, one_mul]
    rw [c, zero_mul] at this
    exact zero_ne_one this
  exact (mul_eq_zero.1 z).resolve_left ne

/-- **Variance of a signed degree sum** (the boundary concentration lemma). -/
theorem var_boundary (S : Finset V) :
    wcov F.powerset (gw F φ) (fun T => ∑ v ∈ S, σ v * dg F v T) (fun T => ∑ v ∈ S, σ v * dg F v T) ≤
      (bdry F S).card / 4 * (∑ T ∈ F.powerset, gw F φ T) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : S = ∅ := Subsingleton.elim _ _
    subst this
    simp [wcov, bdry]
  set s := F.powerset with hs
  set W := gw F φ with hW
  set n : V → V → ℝ := fun u w => -(σ u * σ w * wcov s W (dg F u) (dg F w)) with hn
  have n0 : ∀ u w, u ≠ w → 0 ≤ n u w := fun u w h =>
    neg_nonneg.2 (deg_cov_nonpos hl ha hφ hg σ σ1 σa h)
  have pair : ∀ A B : Finset V, ∑ u ∈ A, ∑ w ∈ B, n u w =
      -wcov s W (fun T => ∑ u ∈ A, σ u * dg F u T) (fun T => ∑ w ∈ B, σ w * dg F w T) := by
    intro A B
    rw [wcov_sum_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [wcov_mul_mul]
  have zero : ∀ T ∈ s, ∑ v, σ v * dg F v T = 0 := by
    intro T hT
    rw [hs, mem_powerset] at hT
    rw [signed_dg hT hl]
    refine sum_eq_zero fun e he => ?_
    have heF := hT he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun c => hl _ heF (Sym2.mk_isDiag_iff.2 c)
      rw [signed_edge hab univ (σa a b heF)]
      simp
  have first : wcov s W (fun T => ∑ v ∈ S, σ v * dg F v T) (fun T => ∑ v ∈ S, σ v * dg F v T) =
      ∑ u ∈ S, ∑ w ∈ Sᶜ, n u w := by
    rw [pair]
    have : ∀ T ∈ s, (∑ v ∈ S, σ v * dg F v T) = (-1) * ∑ w ∈ Sᶜ, σ w * dg F w T := by
      intro T hT
      have := sum_add_sum_compl S fun v => σ v * dg F v T
      rw [zero T hT] at this
      linarith
    conv_lhs => rw [wcov_congr (w := W) (f := fun T => ∑ v ∈ S, σ v * dg F v T)
      (g' := fun T => (-1) * ∑ w ∈ Sᶜ, σ w * dg F w T) (fun _ _ => rfl) this]
    have := wcov_mul_mul s W (fun T => ∑ v ∈ S, σ v * dg F v T) (fun T => ∑ w ∈ Sᶜ, σ w * dg F w T) 1 (-1)
    simp only [one_mul] at this
    rw [this, neg_one_mul]
  -- the ends of a boundary edge and their sides
  have ends : ∀ e ∈ bdry F S, ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S := by
    intro e he
    obtain ⟨-, ⟨a, hae, haS⟩, b, hbe, hbS⟩ := mem_filter.1 he
    have hab : a ≠ b := fun c => hbS (c ▸ haS)
    exact ⟨a, b, (Sym2.mem_and_mem_iff hab).1 ⟨hae, hbe⟩, haS, hbS⟩
  set side : V → Sym2 V → Finset V := fun a e => univ.filter fun u => Reach (F.erase e) a u with hside
  have one : ∀ a b, s(a, b) ∈ F → ∑ u ∈ side a s(a, b), ∑ w ∈ side b s(a, b), n u w ≤
      (∑ T ∈ s, W T) ^ 2 / 4 := by
    intro a b hab
    have hne : a ≠ b := fun c => hl _ hab (Sym2.mk_isDiag_iff.2 c)
    have br := bridge hl ha hab
    have hl' : IsLoopless (F.erase s(a, b)) := fun g hg' => hl g (mem_of_mem_erase hg')
    have val : ∀ (x y : V), x ∈ side x s(a, b) → y ∉ side x s(a, b) → s(x, y) = s(a, b) → σ y = -σ x →
        ∀ T ∈ s, ∑ u ∈ side x s(a, b), σ u * dg F u T = σ x * ie s(a, b) T := by
      intro x y hx hy hxy hσ T hT
      rw [hs, mem_powerset] at hT
      rw [signed_dg hT hl]
      have each : ∀ f ∈ T, ∑ u ∈ (side x s(a, b)).filter (fun u => u ∈ f), σ u =
          if f = s(a, b) then σ x else 0 := by
        intro f hf
        split_ifs with hfe
        · have hxy' : x ≠ y := fun c => hy (c ▸ hx)
          rw [hfe, ← hxy, signed_edge hxy' _ hσ, hxy, if_pos hx, if_neg hy, sub_zero]
        · have hfF := hT hf
          induction f using Sym2.ind with
          | h c d =>
            have hcd : c ≠ d := fun q => hl _ hfF (Sym2.mk_isDiag_iff.2 q)
            have hfe' : s(c, d) ∈ F.erase s(a, b) := mem_erase.2 ⟨hfe, hfF⟩
            have iff : c ∈ side x s(a, b) ↔ d ∈ side x s(a, b) := by
              simp only [hside, mem_filter, mem_univ, true_and]
              exact ⟨fun r => reach_closed hl' hfe' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) r,
                fun r => reach_closed hl' hfe' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) r⟩
            rw [signed_edge hcd _ (σa c d hfF)]
            simp only [iff, sub_self]
      rw [sum_congr rfl each, sum_ite_eq' T s(a, b)]
      unfold ie
      split_ifs <;> simp
    have ina : a ∈ side a s(a, b) := mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
    have inb : b ∈ side b s(a, b) := mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
    have nb' : b ∉ side a s(a, b) := fun h => br (mem_filter.1 h).2
    have na' : a ∉ side b s(a, b) := fun h => br (mem_filter.1 h).2.symm
    have va := val a b ina nb' rfl (σa a b hab)
    have vb := val b a inb na' Sym2.eq_swap (by rw [σa a b hab, neg_neg])
    rw [pair, wcov_congr va vb, wcov_mul_mul, σa a b hab, mul_neg, σ1, neg_one_mul, neg_neg]
    have sq : ∑ T ∈ s, W T * (ie s(a, b) T * ie s(a, b) T) = ∑ T ∈ s, W T * ie s(a, b) T :=
      sum_congr rfl fun T _ => by unfold ie; split_ifs <;> ring
    unfold wcov
    rw [sq]
    nlinarith [sq_nonneg ((∑ T ∈ s, W T) - 2 * ∑ T ∈ s, W T * ie s(a, b) T)]
  -- every correlated pair crosses the boundary
  have cross : ∀ u ∈ S, ∀ w ∈ Sᶜ, n u w ≠ 0 →
      ∃ a b, s(a, b) ∈ bdry F S ∧ a ∈ S ∧ b ∉ S ∧ u ∈ side a s(a, b) ∧ w ∈ side b s(a, b) := by
    intro u hu w hw h
    rw [mem_compl] at hw
    have r : Reach F u w := by
      by_contra c
      apply h
      simp only [hn, hs, hW, cov_far hl ha hφ hg σ σ1 σa c, mul_zero, neg_zero]
    obtain ⟨p, hp⟩ := r.exists_isPath
    obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (S : Set V) (mem_coe.2 hu) (mt mem_coe.1 hw)
    rw [mem_coe] at h1
    rw [mem_coe] at h2
    obtain ⟨r1, r2⟩ := split_path hl p hp d hd rfl rfl
    have m : s(d.fst, d.snd) ∈ F :=
      walk_mem hl p _ (List.mem_map_of_mem (f := Dart.edge) hd)
    refine ⟨d.fst, d.snd, mem_filter.2 ⟨m, ⟨_, Sym2.mem_mk_left _ _, h1⟩, _, Sym2.mem_mk_right _ _, h2⟩,
      h1, h2, mem_filter.2 ⟨mem_univ _, r1.symm⟩, mem_filter.2 ⟨mem_univ _, r2⟩⟩
  choose! a b hab haS hbS using ends
  have inF : ∀ e ∈ bdry F S, e ∈ F := fun e he => (mem_filter.1 he).1
  have cover : ∑ u ∈ S, ∑ w ∈ Sᶜ, n u w ≤
      ∑ e ∈ bdry F S, ∑ u ∈ side (a e) e, ∑ w ∈ side (b e) e, n u w := by
    set m : Sym2 V → V → V → ℝ := fun e u w =>
      if u ∈ side (a e) e ∧ w ∈ side (b e) e then n u w else 0 with hm
    have m0 : ∀ e ∈ bdry F S, ∀ u w, 0 ≤ m e u w := by
      intro e he u w
      simp only [hm]
      split_ifs with c
      · refine n0 u w fun q => ?_
        have br := bridge hl ha (hab e he ▸ inF e he)
        rw [← hab e he] at br
        have r1 := (mem_filter.1 c.1).2
        have r2 := (mem_filter.1 c.2).2
        rw [← q] at r2
        exact br (r1.trans r2.symm)
      · exact le_rfl
    have pt : ∀ u ∈ S, ∀ w ∈ Sᶜ, n u w ≤ ∑ e ∈ bdry F S, m e u w := by
      intro u hu w hw
      rcases eq_or_ne (n u w) 0 with h | h
      · rw [h]; exact sum_nonneg fun e he => m0 e he u w
      obtain ⟨x, y, he, hx, hy, h1, h2⟩ := cross u hu w hw h
      have ea : a s(x, y) = x ∧ b s(x, y) = y := by
        have q := hab _ he
        rcases Sym2.eq_iff.1 q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact ⟨q1.symm, q2.symm⟩
        · exact absurd (q2 ▸ haS _ he) hy
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun e => m e u w) (fun e he => m0 e he u w) he)
      simp only [hm, ea.1, ea.2]
      rw [if_pos ⟨h1, h2⟩]
    calc ∑ u ∈ S, ∑ w ∈ Sᶜ, n u w ≤ ∑ u ∈ S, ∑ w ∈ Sᶜ, ∑ e ∈ bdry F S, m e u w :=
          sum_le_sum fun u hu => sum_le_sum fun w hw => pt u hu w hw
      _ = ∑ e ∈ bdry F S, ∑ u ∈ S, ∑ w ∈ Sᶜ, m e u w := by
          rw [sum_comm' (t' := bdry F S) (s' := fun _ => S) (h := fun _ _ => Iff.rfl) |>.symm]
          simp_rw [sum_comm (s := Sᶜ) (t := bdry F S)]
      _ ≤ _ := by
          refine sum_le_sum fun e he => ?_
          have inner : ∀ u, ∑ w ∈ Sᶜ, m e u w ≤ if u ∈ side (a e) e then ∑ w ∈ side (b e) e, n u w else 0 := by
            intro u
            split_ifs with c
            · have : ∑ w ∈ Sᶜ, m e u w = ∑ w ∈ Sᶜ.filter (fun w => w ∈ side (b e) e), n u w := by
                rw [sum_filter]
                exact sum_congr rfl fun w _ => by simp only [hm, c, true_and]
              rw [this]
              refine sum_le_sum_of_subset_of_nonneg (fun w hw => (mem_filter.1 hw).2) fun w hw _ => ?_
              have := m0 e he u w
              simpa only [hm, if_pos (And.intro c hw)] using this
            · exact le_of_eq (sum_eq_zero fun w _ => by simp only [hm, c, false_and, if_false])
          refine (sum_le_sum fun u _ => inner u).trans ?_
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.1 hu).2) fun u hu _ => ?_
          refine sum_nonneg fun w hw => ?_
          have := m0 e he u w
          simpa only [hm, if_pos (And.intro hu hw)] using this
  rw [first]
  refine cover.trans ?_
  calc ∑ e ∈ bdry F S, ∑ u ∈ side (a e) e, ∑ w ∈ side (b e) e, n u w
      ≤ ∑ _e ∈ bdry F S, (∑ T ∈ s, W T) ^ 2 / 4 := by
        refine sum_le_sum fun e he => ?_
        have q := hab e he
        have := one (a e) (b e) (q ▸ inF e he)
        rwa [← q] at this
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Sub-Gaussian bound by the boundary.** -/
theorem mgf_boundary (S : Finset V) (h1 : ∑ T ∈ F.powerset, gw F φ T = 1) (μ : V → ℝ)
    (hμ : ∀ v, ∑ T ∈ F.powerset, gw F φ T * dg F v T = μ v) (t : ℝ) :
    ∑ T ∈ F.powerset, gw F φ T * Real.exp (t * ∑ v ∈ S, σ v * (dg F v T - μ v)) ≤
      Real.exp (t ^ 2 * (bdry F S).card / 8) := by
  set Y : Finset (Sym2 V) → ℝ := fun T => ∑ v ∈ S, σ v * (dg F v T - μ v) with hY
  have Y0 : ∑ T ∈ F.powerset, gw F φ T * Y T = 0 := by
    simp only [hY, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    have : ∑ T ∈ F.powerset, gw F φ T * (σ v * (dg F v T - μ v)) =
        σ v * (∑ T ∈ F.powerset, gw F φ T * dg F v T) - σ v * μ v * ∑ T ∈ F.powerset, gw F φ T := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [this, hμ, h1]; ring
  have var : ∀ t : ℝ, wcov F.powerset (fun T => gw F φ T * Real.exp (t * Y T)) Y Y ≤
      (bdry F S).card / 4 * (∑ T ∈ F.powerset, gw F φ T * Real.exp (t * Y T)) ^ 2 := by
    intro t
    set g0 : V → ℕ → ℝ := fun v k => if v ∈ S then Real.exp (t * (σ v * ((k : ℝ) - μ v))) else 1 with hg0
    set φ' : V → Finset (Sym2 V) → ℝ := fun v T => φ v T * g0 v T.card with hφ'
    have g00 : ∀ v k, 0 ≤ g0 v k := fun v k => by
      simp only [hg0]; split_ifs
      exacts [(Real.exp_pos _).le, zero_le_one]
    have W' : (fun T => gw F φ T * Real.exp (t * Y T)) = gw F φ' := by
      funext T
      unfold gw
      simp only [hφ', prod_mul_distrib]
      congr 1
      simp only [hg0]
      rw [prod_ite_mem, univ_inter, hY, mul_sum, Real.exp_sum]
      rfl
    have key := var_boundary hl ha (φ := φ') (fun v T => mul_nonneg (hφ v T) (g00 v _))
      (fun v => (hg v).degFactor (g0 v) (g00 v)) σ σ1 σa S
    have shift : wcov F.powerset (gw F φ') Y Y = wcov F.powerset (gw F φ')
        (fun T => ∑ v ∈ S, σ v * dg F v T) (fun T => ∑ v ∈ S, σ v * dg F v T) := by
      have e : Y = fun T => (∑ v ∈ S, σ v * dg F v T) - ∑ v ∈ S, σ v * μ v := by
        funext T
        rw [hY, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [e]
      exact wcov_sub_const _ _ _ _
    rw [W', shift]
    exact key
  refine (mgf_of_var F.powerset (gw F φ) Y (fun T _ => gw_nonneg hφ T) h1 Y0 _ var t).trans
    (le_of_eq ?_)
  congr 1; ring

end Var

end Combined.Draw
