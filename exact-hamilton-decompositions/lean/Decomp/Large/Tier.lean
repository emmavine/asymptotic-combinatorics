module

public import Decomp.Large.Near
public import Decomp.Large.Peel
public import Decomp.Place.Host

@[expose] public section

/-!
# One stage of the exhaustion

* `exists_law`: if every weight is at most `0` at some element of a finite family of symmetric matrices, some law on the family has mean `0`.
* `host_of_near`: a graph of polynomial degree close to the host satisfies `IsHost`.
* `half_peel`: for such a graph, a law on the possible rests of degree `2 ⌊t / 2⌋`, whose mean is proportional to the graph.
* `tier`: a graph of large degree close to the host is decomposed in cycles, up to a graph of at most half the degree, still close to the host.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Matrix Realization Decomp.Thin Decomp.Extract Decomp.Sector ArcMarginals

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A centred law** from the condition on all weights (separation of convex sets). -/
lemma exists_law {Ω : Type} [Fintype Ω] (Y : Ω → Matrix V V ℝ) (hY : ∀ ω, (Y ω)ᵀ = Y ω)
    (h : ∀ Λ : V → V → ℝ, (∀ x y, Λ x y = Λ y x) → ∃ ω, ∑ x, ∑ y, Λ x y * Y ω x y ≤ 0) :
    ∃ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ ∑ ω, p ω • Y ω = 0 := by
  classical
  let e : Matrix V V ℝ → V × V → ℝ := fun M z => M z.1 z.2
  set s : Finset (V × V → ℝ) := univ.image fun ω => e (Y ω) with hs
  have mem : (0 : V × V → ℝ) ∈ convexHull ℝ (s : Set (V × V → ℝ)) := by
    by_contra hc
    obtain ⟨f, u, hu1, hu2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (s.finite_toSet.isClosed_convexHull ℝ) hc
    rw [map_zero] at hu2
    have lin : ∀ v : V × V → ℝ, f v = ∑ z, v z * f (Pi.single z 1) := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [show (Pi.single z (v z) : V × V → ℝ) = v z • Pi.single z 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    let L : V → V → ℝ := fun x y => f (Pi.single (x, y) 1)
    obtain ⟨ω, hω⟩ := h (fun x y => -(L x y + L y x)) fun x y => by ring
    have ent : ∀ x y, Y ω x y = Y ω y x := fun x y => by conv_lhs => rw [← hY ω, transpose_apply]
    have h1 : f (e (Y ω)) < 0 := (hu1 _ (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_univ ω))))).trans hu2
    have h2 : f (e (Y ω)) = ∑ x, ∑ y, Y ω x y * L x y := by rw [lin, Fintype.sum_prod_type]
    have h3 : ∑ x, ∑ y, Y ω x y * L y x = ∑ x, ∑ y, Y ω x y * L x y := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ent]
    have h4 : ∑ x, ∑ y, -(L x y + L y x) * Y ω x y = -(∑ x, ∑ y, Y ω x y * L x y + ∑ x, ∑ y, Y ω x y * L y x) := by
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [h4, h3, ← h2] at hω
    linarith
  rw [Finset.mem_convexHull'] at mem
  obtain ⟨c, c0, c1, c2⟩ := mem
  have pre : ∀ v ∈ s, ∃ ω, e (Y ω) = v := fun v hv => by obtain ⟨ω, -, h⟩ := mem_image.1 hv; exact ⟨ω, h⟩
  -- a representative of each value
  obtain ⟨ω₀, -⟩ := h (fun _ _ => 0) fun _ _ => rfl
  let r : (V × V → ℝ) → Ω := fun v => if hv : ∃ ω, e (Y ω) = v then hv.choose else ω₀
  have hr : ∀ v ∈ s, e (Y (r v)) = v := fun v hv => by simp only [r, dif_pos (pre v hv)]; exact (pre v hv).choose_spec
  have fib : ∀ g : Ω → ℝ, ∑ ω, (∑ v ∈ s, if r v = ω then c v else 0) * g ω = ∑ v ∈ s, c v * g (r v) := fun g => by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single (r v) (fun ω _ hω => by rw [if_neg (Ne.symm hω), zero_mul]) (by simp), if_pos rfl]
  refine ⟨fun ω => ∑ v ∈ s, if r v = ω then c v else 0, fun ω => sum_nonneg fun v hv => by split_ifs; exacts [c0 v hv, le_rfl], ?_, ?_⟩
  · have := fib fun _ => 1
    simp only [mul_one] at this
    rw [this, c1]
  · ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [fib fun ω => Y ω x y]
    have h1 := congrFun c2 (x, y)
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1]
    refine sum_congr rfl fun v hv => ?_
    have h2 := congrFun (hr v hv) (x, y)
    rw [← h2]

/-- **The hypotheses of the criterion for a close graph.** -/
lemma host_of_near {a : ℝ} {b w d u : ℕ} {nn : ℕ → ℕ} {G S : SimpleGraph V} {I J : Finset V} {δ A' : ℝ} (hG : IsBigHost a b nn w G d I J) (d0 : 0 < d)
    (hS : S ≤ G) (hSr : IsRegular S u) (u0 : 0 < u) (hδ : 0 ≤ δ) (h : IsNear G d S u δ) (w2 : 2 ≤ w) (hb : 1 ≤ b) (h1 : δ ≤ ((w : ℝ) ^ (b + 1))⁻¹)
    (ha : 0 < a) (ha1 : a < 1) (h2 : 2 ≤ (w : ℝ) ^ (a / 2)) (hu : (u : ℝ) ≤ (w : ℝ) ^ A') : IsHost (a / 2) (b + 1) A' nn w S u I J := by
  have w0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have w2' : (2 : ℝ) ≤ w := by exact_mod_cast w2
  have p := pow_pos w0 b
  refine ⟨hSr, hG.shape.mono hS, ?_, fun E hE A hA B hB hAc hBc => ?_, hu⟩
  · refine Graphs.blockGap_mono (near_gap h hG.shape hG.regular d0 (hG.shape.mono hS) hSr u0 hG.gap) ?_
    have e : (w : ℝ) ^ (-((b : ℝ) + 1)) = ((w : ℝ) ^ (b + 1))⁻¹ := by
      rw [Real.rpow_neg w0.le]; congr 1; exact_mod_cast Real.rpow_natCast (w : ℝ) (b + 1)
    rw [e]
    have h3 : 2 * ((w : ℝ) ^ (b + 1))⁻¹ ≤ ((w : ℝ) ^ b)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
      refine mul_le_of_le_one_right (inv_nonneg.2 p.le) ?_
      rw [← div_eq_mul_inv, div_le_one w0]; exact w2'
    linarith
  · have h3 := near_local h hδ (Real.rpow_nonneg w0.le (-a)) (hG.dispersion E hE A hA B hB hAc hBc)
    have h4 : (w : ℝ) ^ (-a) + δ ≤ (w : ℝ) ^ (-(a / 2)) := by
      have h5 : ((w : ℝ) ^ (b + 1))⁻¹ ≤ (w : ℝ) ^ (-a) := by
        rw [Real.rpow_neg w0.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos w0 _) ?_
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast; have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        linarith
      have h6 : (w : ℝ) ^ (-a) = (w : ℝ) ^ (-(a / 2)) * (w : ℝ) ^ (-(a / 2)) := by rw [← Real.rpow_add w0]; congr 1; ring
      have h7 : (w : ℝ) ^ (-(a / 2)) ≤ 1 / 2 := by
        rw [Real.rpow_neg w0.le, one_div]; exact inv_anti₀ (by norm_num) h2
      have h8 := Real.rpow_nonneg w0.le (-(a / 2))
      nlinarith
    intro f g
    refine (h3 f g).trans ?_
    have h9 : ((w : ℝ) ^ (-a) + δ) ^ 2 ≤ ((w : ℝ) ^ (-(a / 2))) ^ 2 := pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg w0.le _) hδ) h4 2
    have h10 : 0 ≤ ∑ x ∈ A, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h11 : 0 ≤ ∑ y ∈ B, g y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 h10) h11

lemma hostBlk_eq_blk (G : SimpleGraph V) (d : ℕ) (I J : Finset V) : hostBlk G d I J = Place.blk G d I J := by
  funext x y
  unfold hostBlk Place.blk scaled
  rw [walk_adjM]; rfl

/-- **Removing half of the cycles**: a law on the rests, whose mean is proportional to the graph. -/
theorem half_peel (a b A' : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hA : 1 ≤ A') : ∀ nn : ℕ → ℕ, ∃ w₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (t : ℕ) (I J : Finset V), w₀ ≤ scale V → IsHost a b A' nn (scale V) S (2 * t) I J → 2 ≤ t →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (R : Ω → SimpleGraph V) (σ : Ω → Fin (t - t / 2) → Equiv.Perm V) (p : Ω → ℝ),
        (∀ ω, Peeled S (t - t / 2) (t / 2) (σ ω) (R ω)) ∧ (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧
          ∑ ω, p ω • (adjM (R ω) - ((t / 2 : ℕ) / t : ℝ) • adjM S) = 0 := by
  have A0 : 0 < A' := by linarith
  obtain ⟨δ, δ0, hW⟩ := weightedPeeling (Place.ad a A' 1) (b / a) (1 / a) 1 (Place.ad_pos ha hA one_pos) (div_nonneg hb ha.le) (by positivity) zero_le_one
  intro nn
  obtain ⟨n₀, hW⟩ := hW (Place.nnd A' nn)
  obtain ⟨n₁, h1⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop δ0).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (3 : ℝ))
  obtain ⟨w₁, h2⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (max (n₀ : ℝ) n₁))
  obtain ⟨w₂, h3⟩ := card_large 2
  refine ⟨max (max w₁ w₂) (max (nn 0) 1), fun V _ _ S t I J hw H ht => ?_⟩
  classical
  have hV : 2 ≤ Fintype.card V := h3 V ((le_max_right _ _).trans ((le_max_left _ _).trans hw))
  have ne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have w1 : 1 ≤ scale V := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hnn : nn 0 ≤ scale V := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have low := Place.host_deg_low H w1 hV hnn
  have big := h2 _ ((le_max_left _ _).trans ((le_max_left _ _).trans hw))
  simp only [Function.comp] at big
  have n0 : n₀ ≤ 2 * t := by exact_mod_cast ((le_max_left _ _).trans big).trans low
  have n1 : n₁ ≤ 2 * t := by exact_mod_cast ((le_max_right _ _).trans big).trans low
  have sec := Place.host_sector H ha hb hA one_pos w1 hV (Nat.le_ceil _) hnn
  rw [← hostBlk_eq_blk] at sec
  have t0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have q3 : (t : ℝ) ≤ 3 * (t / 2 : ℕ) := by exact_mod_cast (by omega : t ≤ 3 * (t / 2))
  have hd : ((2 * t : ℕ) : ℝ) * ((2 * t : ℕ) : ℝ) ^ (-δ) ≤ 2 * (t / 2 : ℕ) := by
    have h4 := h1 _ n1
    simp only [Function.comp] at h4
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have h5 : (0 : ℝ) ≤ 2 * (t / 2 : ℕ) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    push_cast at h6 ⊢; linarith
  have step := hW (2 * t) n0 V S I J (2 * t) (t / 2) (t - t / 2) H.shape sec (by omega) (by omega) hd
  let Ω := {R : SimpleGraph V // ∃ σ, Peeled S (t - t / 2) (t / 2) σ R}
  have symY : ∀ ω : Ω, (adjM ω.1 - ((t / 2 : ℕ) / t : ℝ) • adjM S)ᵀ = adjM ω.1 - ((t / 2 : ℕ) / t : ℝ) • adjM S := fun ω => by
    rw [transpose_sub, transpose_smul, adjM_symm, adjM_symm]
  have : Finite (SimpleGraph V) := inferInstance
  have fΩ : Fintype Ω := Fintype.ofFinite _
  obtain ⟨p, p0, p1, p2⟩ := exists_law (fun ω : Ω => adjM ω.1 - ((t / 2 : ℕ) / t : ℝ) • adjM S) symY fun Λ hΛ => by
    obtain ⟨σ, R, h4, h5⟩ := step Λ hΛ
    refine ⟨⟨R, σ, h4⟩, ?_⟩
    have e1 : ∑ x, ∑ y, Λ x y * (adjM R - ((t / 2 : ℕ) / t : ℝ) • adjM S) x y = ip Λ R - ((t / 2 : ℕ) / t : ℝ) * ip Λ S := by
      unfold ip
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjM, adjM, Matrix.of_apply, Matrix.of_apply]; ring
    rw [e1, sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ t0]
    push_cast at h5; linarith
  exact ⟨Ω, fΩ, inferInstance, fun ω => ω.1, fun ω => ω.2.choose, p, fun ω => ω.2.choose_spec, p0, p1, p2⟩

end Decomp.Large
