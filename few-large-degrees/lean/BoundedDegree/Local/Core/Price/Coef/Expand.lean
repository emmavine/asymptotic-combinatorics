module

public import BoundedDegree.Local.Core.Price.Coef.Setup

@[expose] public section

/-!
# The Taylor coefficients of `log Hc` and of its derivative in the linear term, as sums of cumulants
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic)
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-- A sum over the edges, as a sum over ordered pairs. -/
lemma sum_edges (H : SimpleGraph (Fin N)) (f : Sym2 (Fin N) → ℂ) :
    ∑ e ∈ H.edgeFinset, f e = (∑ u, ∑ v, if H.Adj u v then f s(u, v) else 0) / 2 := by
  have h1 : ∑ d : H.Dart, f d.edge = ∑ e ∈ H.edgeFinset, f e * 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun d : H.Dart => d.edge) (t := H.edgeFinset)
      (fun d _ => by simp)]
    refine sum_congr rfl fun e he => ?_
    rw [sum_congr rfl (g := fun _ => f e) fun d hd => by rw [(mem_filter.1 hd).2], sum_const,
      H.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he), nsmul_eq_mul, mul_comm,
      Nat.cast_ofNat]
  have h2 : ∑ d : H.Dart, f d.edge = ∑ u, ∑ v, if H.Adj u v then f s(u, v) else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun u v => if H.Adj u v then f s(u, v) else 0),
      ← sum_filter]
    refine sum_bij (fun d _ => d.toProd) (fun d _ => ?_) (fun a _ b _ h => ?_) (fun p hp => ?_)
      (fun d _ => rfl)
    · exact mem_filter.2 ⟨mem_univ _, d.adj⟩
    · exact SimpleGraph.Dart.ext _ _ h
    · exact ⟨⟨p, (mem_filter.1 hp).2⟩, mem_univ _, rfl⟩
  rw [← h2, h1, ← sum_mul]
  ring

variable {L Δ j a : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
  (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

local notation "s" => sys G S j a b x1 hx hd L
local notation "m" => mV S j a x d

/-- The one-pair variable of the non-polynomial part. -/
def y1 (S : Finset (Fin N)) (j a : ℕ) (u v : Fin N) (φ : Fin N → ℝ) : ℂ :=
  obs S j a u (φ u) * obs S j a v (φ v) / j

def yv (S : Finset (Fin N)) (j a : ℕ) (e : Sym2 (Fin N)) (φ : Fin N → ℝ) : ℂ :=
  edgeW (fun v => obs S j a v (φ v)) e / j

/-- The integrand of `Hc` with linear term `0`. -/
def Fint (s0 : Sys N (Al N L)) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ)
    (m0 : Fin N → ℂ) (t : ℂ) (φ : Fin N → ℝ) : ℂ :=
  s0.P φ * cexp (t / 2 * ∑ u, ∑ v, (BC G S j u v : ℂ) * (obs S j a u (φ u) - m0 u)
      * (obs S j a v (φ v) - m0 v))
    * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ)

def Nc (L : ℕ) (u : Fin N) (t : ℂ) : ℂ :=
  ∫ φ, Fint (sys G S j a b x1 hx hd L) G S j a (mV S j a x d) t φ
    * (obs S j a u (φ u) - mV S j a x d u) ∂(Measure.pi fun _ => arc)

lemma rf_eq (t : ℂ) (φ : Fin N → ℝ) :
    ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ)
      = ∏ e ∈ (GC G S).edgeFinset, (1 + t * yv S j a e φ) * cexp (-(t * yv S j a e φ)) := by
  refine prod_congr rfl fun e he => ?_
  unfold Rf
  rw [if_pos he]
  have : yy j a t e φ = t * yv S j a e φ := by
    unfold yy yv
    induction e using Sym2.ind with
    | _ u v =>
      have h : (GC G S).Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have hne : u ≠ v := h.ne
      have hu : u ∉ S := h.2.1
      have hv : v ∉ S := h.2.2
      rw [edgeW_mk _ hne, edgeW_mk _ hne]
      simp only [obs, if_neg hu, if_neg hv]
      ring
  rw [this]
  ring

lemma Hc_single (t : ℂ) (u : Fin N) (z : ℂ) :
    Hc G S j a x d t (Pi.single u z)
      = ∫ φ, Fint s G S j a m t φ * cexp (z * (obs S j a u (φ u) - m u))
          ∂(Measure.pi fun _ => arc) := by
  unfold Hc Fint
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  have h1 : ∑ v, (Pi.single u z : Fin N → ℂ) v * (obs S j a v (φ v) - m v)
      = z * (obs S j a u (φ u) - m u) := by
    rw [sum_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, zero_mul]) (by simp),
      Pi.single_eq_same]
  rw [h1, Complex.exp_add]
  unfold Sys.P
  simp only [sys]
  ring

lemma Hc_zero_eq (t : ℂ) :
    Hc G S j a x d t 0 = ∫ φ, Fint s G S j a m t φ ∂(Measure.pi fun _ => arc) := by
  have h := Hc_single (L := 0) b x1 hx hd t
  unfold Hc Fint
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rfl

/-- The entire functions `∫ Fint * g`. -/
lemma diff_Fint (g : (Fin N → ℝ) → ℂ) (cg : Continuous g) :
    Differentiable ℂ fun t => ∫ φ, Fint s G S j a m t φ * g φ ∂(Measure.pi fun _ => arc) := by
  have co : ∀ v, Continuous fun φ : Fin N → ℝ => obs S j a v (φ v) := fun v =>
    (b.ocont v).comp (continuous_apply v)
  set E := (GC G S).edgeFinset with hE
  set Q : (Fin N → ℝ) → ℂ := fun φ => (∑ u, ∑ v, (BC G S j u v : ℂ) * (obs S j a u (φ u) - m u)
      * (obs S j a v (φ v) - m v)) / 2 - ∑ e ∈ E, yv S j a e φ with hQ
  have cy : ∀ e, Continuous fun φ => yv S j a e φ := by
    intro e
    unfold yv edgeW
    refine Continuous.div_const (continuous_finsetProd _ fun v _ => ?_) _
    split_ifs
    · exact co v
    · exact continuous_const
  have cQ : Continuous Q := by
    refine Continuous.sub (Continuous.div_const ?_ _) (continuous_finsetSum _ fun e _ => cy e)
    exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      (continuous_const.mul ((co u).sub continuous_const)).mul ((co v).sub continuous_const)
  have e : (fun t => ∫ φ, Fint s G S j a m t φ * g φ ∂(Measure.pi fun _ => arc))
      = fun t => ∑ T ∈ E.powerset, t ^ T.card
          * ∫ φ, ((s).P φ * (∏ e ∈ T, yv S j a e φ) * g φ) * cexp (t * Q φ)
            ∂(Measure.pi fun _ => arc) := by
    funext t
    have h1 : ∀ φ, Fint s G S j a m t φ * g φ = ∑ T ∈ E.powerset,
        t ^ T.card * (((s).P φ * (∏ e ∈ T, yv S j a e φ) * g φ) * cexp (t * Q φ)) := by
      intro φ
      unfold Fint
      rw [rf_eq, prod_mul_distrib, ← hE, prod_one_add, ← Complex.exp_sum]
      have h2 : cexp (t * Q φ) = cexp (t / 2 * ∑ u, ∑ v, (BC G S j u v : ℂ)
            * (obs S j a u (φ u) - m u) * (obs S j a v (φ v) - m v))
          * cexp (∑ e ∈ E, -(t * yv S j a e φ)) := by
        rw [← Complex.exp_add, sum_neg_distrib, ← mul_sum, hQ]
        congr 1
        ring
      rw [h2]
      rw [sum_mul, mul_sum, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_mul_distrib, prod_const]
      ring
    simp only [h1]
    have hi : ∀ T ∈ E.powerset, Integrable (fun φ => t ^ T.card
        * (((s).P φ * (∏ e ∈ T, yv S j a e φ) * g φ) * cexp (t * Q φ))) (Measure.pi fun _ => arc) :=
      fun T _ => integrable_cube (continuous_const.mul ((((s).cP.mul
        (continuous_finsetProd _ fun e _ => cy e)).mul cg).mul (continuous_const.mul cQ).cexp))
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun T _ => integral_const_mul _ _
  rw [e]
  refine Differentiable.fun_sum fun T _ => (differentiable_pow _).mul fun t => ?_
  exact (hasDerivAt_intExp (N := N) (((s).cP.mul (continuous_finsetProd _ fun e _ => cy e)).mul cg)
    cQ t).differentiableAt

lemma cFint (t : ℂ) :
    Continuous fun φ => Fint s G S j a m t φ := by
  have co : ∀ v, Continuous fun φ : Fin N → ℝ => obs S j a v (φ v) := fun v =>
    (b.ocont v).comp (continuous_apply v)
  have cy : ∀ e, Continuous fun φ => yv S j a e φ := by
    intro e
    unfold yv edgeW
    refine Continuous.div_const (continuous_finsetProd _ fun v _ => ?_) _
    split_ifs
    · exact co v
    · exact continuous_const
  unfold Fint
  simp only [rf_eq]
  refine ((s).cP.mul (continuous_const.mul ?_).cexp).mul (continuous_finsetProd _ fun e _ =>
    (continuous_const.add (continuous_const.mul (cy e))).mul (continuous_const.mul (cy e)).neg.cexp)
  exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    (continuous_const.mul ((co u).sub continuous_const)).mul ((co v).sub continuous_const)

/-- The remainder of the logarithms of the edge factors. -/
def Rm (L : ℕ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (t : ℂ)
    (φ : Fin N → ℝ) : ℂ :=
  (∑ u, ∑ v, if (GC G S).Adj u v then log (1 + t * y1 S j a u v φ)
      - logTaylor (L + 1) (t * y1 S j a u v φ) else 0) / 2

set_option maxHeartbeats 2000000 in
/-- **The integrand as an exponential.** -/
lemma Fint_eq (hL : 1 ≤ L) (t : ℂ) (ht : ∀ u v φ, ‖t * y1 S j a u v φ‖ ≤ 1 / 2)
    (φ : Fin N → ℝ) :
    Fint s G S j a m t φ = (s).P φ * cexp (Xl G S j m s t φ) * cexp (Rm L G S j a t φ) := by
  unfold Fint
  rw [rf_eq, mul_assoc, mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  have hyv : ∀ u v, (GC G S).Adj u v → yv S j a s(u, v) φ = y1 S j a u v φ := by
    intro u v h
    unfold yv y1
    rw [edgeW_mk _ h.ne]
  have h1 : ∀ e ∈ (GC G S).edgeFinset, (1 + t * yv S j a e φ) * cexp (-(t * yv S j a e φ))
      = cexp (log (1 + t * yv S j a e φ) - t * yv S j a e φ) := by
    intro e he
    have h2 : ‖t * yv S j a e φ‖ ≤ 1 / 2 := by
      induction e using Sym2.ind with
      | _ u v =>
        rw [hyv u v (SimpleGraph.mem_edgeFinset.1 he)]
        exact ht u v φ
    have h3 : 1 + t * yv S j a e φ ≠ 0 := by
      intro h
      have : t * yv S j a e φ = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at h2
      norm_num at h2
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log h3]
  rw [prod_congr rfl h1, ← Complex.exp_sum, sum_edges, ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg cexp ?_
  have hX : Xl G S j m s t φ = ∑ u, ∑ v, (if u ∉ S ∧ v ∉ S then
      (if G.Adj u v then t * (s).η u (φ u) * (s).η v (φ v) / (2 * j)
          + (logTaylor (L + 1) (t * y1 S j a u v φ) - t * y1 S j a u v φ) / 2 else 0)
        - t * (s).η u (φ u) * (s).η v (φ v) / (2 * N) else 0) := by
    unfold Xl
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs with huv hA
    rotate_left 2
    · refine sum_eq_zero fun τ _ => ?_
      have : u ∈ S ∨ v ∈ S := by tauto
      unfold cf
      simp [this]
    all_goals
      have e : ∀ τ : TT L, cf G S j m (τ, (u, v)) * t ^ tk τ * (s).obs (Sum.inl (τ, (u, v))) φ
          = cf G S j m (τ, (u, v)) * t ^ tk τ
            * ((s).η u (φ u) ^ ta τ * (s).η v (φ v) ^ tb τ) := fun τ => by
        rw [obs_inl s rfl]
      have ey : t * ((s).η u (φ u) + m u) * ((s).η v (φ v) + m v) / (j : ℂ) = t * y1 S j a u v φ := by
        have h1 : (s).η u (φ u) + m u = obs S j a u (φ u) := sub_add_cancel _ _
        have h2 : (s).η v (φ v) + m v = obs S j a v (φ v) := sub_add_cancel _ _
        rw [h1, h2]
        unfold y1
        ring
      rw [sum_congr rfl fun τ _ => e τ, pair_sum G S j hL m t u v huv.1 huv.2, ey]
    · rw [if_pos hA]
    · rw [if_neg hA]

  rw [hX]
  unfold Rm
  have hQ : t / 2 * (∑ u, ∑ v, (BC G S j u v : ℂ) * (obs S j a u (φ u) - m u)
      * (obs S j a v (φ v) - m v))
      = ∑ u, ∑ v, t / 2 * ((BC G S j u v : ℂ) * (s).η u (φ u) * (s).η v (φ v)) := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [mul_sum]; rfl
  rw [hQ]
  simp only [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hBC : BC G S j u v = if u ∉ S ∧ v ∉ S then (if G.Adj u v then 1 else 0) / (j : ℝ) - 1 / N
      else 0 := by
    unfold BC ic
    simp only [Matrix.of_apply, SimpleGraph.adjMatrix_apply]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  by_cases huv : u ∉ S ∧ v ∉ S
  swap
  · have hA : ¬(GC G S).Adj u v := fun h => huv h.2
    rw [hBC, if_neg huv, if_neg huv]
    simp [if_neg hA]
  rw [hBC, if_pos huv, if_pos huv]
  by_cases hA : G.Adj u v
  · have hA' : (GC G S).Adj u v := ⟨hA, huv⟩
    rw [if_pos hA, if_pos hA, if_pos hA', if_pos hA', hyv u v hA']
    push_cast
    ring
  · have hA' : ¬(GC G S).Adj u v := fun h => hA h.1
    rw [if_neg hA, if_neg hA, if_neg hA', if_neg hA']
    push_cast
    ring

end

end BoundedDegree.Local.Core.Coef
