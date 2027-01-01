module

public import BlockLaws.Residues.Progression
public import BlockLaws.Model.Latin
public import BlockLaws.Comparison.Outcome

@[expose] public section

/-!
# Reduction to one ordinary Latin block

All colourings have two labels per axis. The only free coordinate counts
the selected cells. Its covariance matrix has a single entry and the
normal density is the scalar Gaussian used for Poisson summation.
-/

namespace BlockLaws.Residues

open Finset Comparison Real

noncomputable section

variable {n : ℕ} {η : ℝ} {s t u : Sizes 1}

theorem Interior.valid (hs : Interior n η s) (hη : 0 < η) (hn : 0 < n)
    (hx : 1/η ≤ scale n) : Valid n s := by
  refine ⟨le_rfl,hs.1,fun c => ?_⟩
  have hh : scale n ≤ scale n ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (scale_ge hn) (by decide : 1 ≤ 4)
  exact ((div_le_iff₀ hη).mp (hx.trans hh)).trans
    (mul_le_mul_of_nonneg_left (hs.2 c) (by positivity))

theorem axis_bounds (hs : Interior n η s) (hη : 0 < η) (hn : 0 < n)
    (hx : 1/η ≤ scale n) :
    η^2 ≤ axisVariance n s ∧ axisVariance n s ≤ 1 := by
  have hp := (hs.valid hη hn hx).law hn
  have he : 1 - prob n s (some 0) = prob n s none := by
    have hh := hp.2
    rw [Fintype.sum_option,Fintype.sum_unique] at hh
    rw [Fin.default_eq_zero] at hh
    linarith
  rw [axisVariance,he,sq]
  exact ⟨mul_le_mul (hs.2 _) (hs.2 _) hη.le (hp.1 _),
    mul_le_one₀ (hp.le_one _) (hp.1 _) (hp.le_one _)⟩

theorem variance_bounds (hs : Interior n η s) (ht : Interior n η t) (hu : Interior n η u)
    (hη : 0 < η) (hn : 0 < n) (hx : 1/η ≤ scale n) :
    η^6 ≤ variance n s t u ∧ variance n s t u ≤ 1 := by
  obtain ⟨hs₁,hs₂⟩ := axis_bounds hs hη hn hx
  obtain ⟨ht₁,ht₂⟩ := axis_bounds ht hη hn hx
  obtain ⟨hu₁,hu₂⟩ := axis_bounds hu hη hn hx
  have hs₀ := (sq_nonneg _).trans hs₁
  have hp := (sq_nonneg _).trans ht₁
  have hq := (sq_nonneg _).trans hu₁
  unfold variance
  constructor
  · rw [show η^6 = η^2 * η^2 * η^2 by ring]
    gcongr
  · exact mul_le_one₀ (mul_le_one₀ hs₂ hp ht₂) hq hu₂

def reading (Q : Square n) (w : Outcome n 1 1 1) := count Q w.1 w.2.1 w.2.2

theorem residue_eq (Q : Square n) (s t u : Sizes 1) (l : ℕ) (a : ℤ) :
    residue Q s t u l a = inClass (likelihood n s t u) (reading Q) l a :=
  draw_eq n s t u _

theorem free_scalar (Q : Square n) (X Y Z : Paint n 1) :
    free (incidence Q) X Y Z = fun _ => count Q X Y Z := by
  funext b
  rw [Subsingleton.elim b ((0,0,0),0)]
  unfold free table count
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (Q x y) (mem_univ _)]
  · simp [inject,incidence]
  · intro z _ hz
    simp [incidence,Ne.symm hz]

theorem point_scalar (Q : Square n) (s t u : Sizes 1) (y : ℤ) :
    point (incidence Q) s t u (fun _ => y) = fibre (likelihood n s t u) (reading Q) y := by
  rw [point_eq]
  unfold fibre
  congr 1
  funext w
  rw [observe,free_scalar]
  exact propext ⟨fun h => congrFun h default,fun h => funext (fun _ => h)⟩

/-- Gaussian scale on the integer lattice for variance coefficient v. -/
def width (n : ℕ) (v : ℝ) := 2 * π * v * (n:ℝ)^2

local instance : Unique (Block 1 1 1 1) := ⟨inferInstance,fun _ => Subsingleton.elim _ _⟩

theorem det_scalar (hn : 0 < n) (Q : Square n) (s t u : Sizes 1) :
    (V (incidence Q) s t u).det = variance n s t u := by
  rw [Matrix.det_unique,Subsingleton.elim (default : Block 1 1 1 1) ((0,0,0),0)]
  simp [V,covariance,pairCov,incidence_gram Q hn,cov,variance,axisVariance]
  ring

theorem inverse_scalar (hn : 0 < n) (Q : Square n) (s t u : Sizes 1) :
    (V (incidence Q) s t u)⁻¹ default default = (variance n s t u)⁻¹ := by
  rw [← Matrix.det_unique (V (incidence Q) s t u)⁻¹,Matrix.det_nonsing_inv,
    det_scalar hn,Ring.inverse_eq_inv]

theorem radius_scalar (hn : 0 < n) (Q : Square n) (s t u : Sizes 1) (y : ℤ) :
    radiusSq (incidence Q) (fun _ => 1) s t u (fun _ => y) =
      radius (width n (variance n s t u)) (centre n s t u) y := by
  have hm : mean n (fun _ : Fin 1 => 1) s t u default = centre n s t u := by
    rw [Subsingleton.elim (default : Block 1 1 1 1) ((0,0,0),0)]
    simp [mean,centre]
  simp only [radiusSq,dotProduct,Fintype.sum_unique,Matrix.mulVec,
    inverse_scalar hn,deltaVec,hm,radius,width]
  field_simp

theorem reference_scalar (hn : 0 < n) (Q : Square n) (s t u : Sizes 1) (y : ℤ)
    (hv : 0 ≤ variance n s t u) :
    reference (incidence Q) (fun _ => 1) s t u (fun _ => y) =
      gauss (width n (variance n s t u)) (y-centre n s t u) := by
  rw [reference,radius_scalar hn,Fintype.card_unique,pow_one,det_scalar hn,gauss,radius]
  congr 1
  · congr 1
    ring
  · rw [width,sqrt_mul (by positivity : 0 ≤ 2*π*variance n s t u),
      sqrt_sq (Nat.cast_nonneg n),sqrt_mul (by positivity : 0 ≤ 2*π)]
    ring

def correction (n : ℕ) := ((n:ℝ) / ((n:ℝ) - 1))^2

theorem profile_eq (n : ℕ) (s t u : Sizes 1) (l : ℕ) (a : ℤ) :
    profile n s t u l a = theta (correction n * (width n (variance n s t u)/(l:ℝ)^2))
      ((centre n s t u-a)/l) := by
  apply tsum_congr
  intro j
  unfold weight correction width corrected
  congr 2 <;> ring

theorem scalar_law (h : LocalLaw) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ (Q : Square n) (s t u : Sizes 1), Latin Q →
        Valid n s → Valid n t → Valid n u →
        LocalEstimate (likelihood n s t u) (reading Q)
          (width n (variance n s t u)) (centre n s t u)
          (scale n ^ 7) (C / scale n ^ 21) (C * exp (-(c * scale n ^ 14))) := by
  obtain ⟨C,c,hC,hc,N,hN,he⟩ := h 1 zero_lt_one 1 1 1 le_rfl zero_lt_one zero_lt_one le_rfl
  refine ⟨C,c,hC,hc,N,hN,?_⟩
  intro n hn Q s t u hQ hs ht hu
  have hn' : 0 < n := hN.trans hn
  obtain ⟨hv,hp,htail⟩ :=
    he n hn s t u hs ht hu _ _ hQ.bounded hQ.lines (incidence_generates Q)
  rw [det_scalar hn'] at hv
  constructor
  · intro y hy
    have hh := hp (fun _ => y) ((radius_scalar hn' Q s t u y).le.trans hy)
    simpa only [point_scalar,reference_scalar hn' Q s t u y hv.le] using hh.2
  · rw [draw_eq] at htail
    simpa only [one_mul,free_scalar,radius_scalar hn',reading] using htail

end
end BlockLaws.Residues
