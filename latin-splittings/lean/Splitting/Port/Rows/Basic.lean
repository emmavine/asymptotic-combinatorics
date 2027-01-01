module

/- Adapted from ProperPlex/Rows/Basic.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Directions

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {U : Directions b A q w D p}

def site (x : Angles b V) (v : V) := ∑ i, |x i v|
def load (A : E → Finset V) (x : Angles b V) := cellSum A (site x)

theorem site_pos (x : Angles b V) (v : V) : 0 ≤ site x v := sum_nonneg fun _ _ => abs_nonneg _

theorem load_pos (A : E → Finset V) (x : Angles b V) (e : E) : 0 ≤ load A x e :=
  sum_nonneg fun _ _ => site_pos _ _

theorem size_site (x : Angles b V) : ∑ v, site x v = sizeOne x := by
  unfold site sizeOne
  rw [sum_comm]

theorem size_pos (x : Angles b V) : 0 ≤ sizeOne x := by
  rw [← size_site]
  exact sum_nonneg fun _ _ => site_pos _ _

theorem site_abs (x : Angles b V) (i : Free b) (v : V) : |x i v| ≤ site x v :=
  single_le_sum (f := fun j => |x j v|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem site_extend (x : Angles b V) (i : Fin m) (v : V) :
    |extend x i v| ≤ site x v := by
  by_cases hi : i = b
  · subst i; simpa using site_pos x v
  · rw [extend_ne _ hi]
    exact site_abs _ _ _

theorem load_abs (A : E → Finset V) (x : Angles b V) (i : Fin m) (e : E) :
    |cell A x e i| ≤ load A x e := by
  apply (abs_sum_le_sum_abs _ (A e)).trans
  exact sum_le_sum fun v _ => site_extend x i v

theorem load_sum (hr : regular A ρ) (x : Angles b V) :
    ∑ e, load A x e = ρ * sizeOne x := by
  simpa only [load,nsmul_eq_mul,size_site] using hr.full.sum_letters (site x)

theorem mean_bound {t s : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∑ i, s i = 1)
    {z : ℝ} (hz : ∀ i, |t i| ≤ z) : |mean s t| ≤ z := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun i => s i * z) ?_).trans
  · rw [← sum_mul,hs',one_mul]
  · intro i _
    rw [abs_mul,abs_of_nonneg (hs i)]
    exact mul_le_mul_of_nonneg_left (hz i) (hs _)

theorem form_bound (hl : Law A n r ρ α k b D G p)
    {z : ℝ} {e : E} (hz : ∀ i, |cell A x e i| ≤ z) (i : Fin m) :
    |form A p e i x| ≤ 16*z := by
  have he (j) : |radians A x e j| ≤ 8*z := by
    rw [radians,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul (by linarith only [Real.pi_lt_four]) (hz j) (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  exact (add_le_add (he i) (mean_bound (hl.nonneg e) (hl.total e) he)).trans_eq (by ring)

theorem form_load (hl : Law A n r ρ α k b D G p)
    (x : Angles b V) (e : E) (i : Fin m) :
    |form A p e i x| ≤ 16*load A x e :=
  form_bound hl (fun j => load_abs A x j e) i

theorem form_max (ht : triples A) (hl : Law A n r ρ α k b D G p)
    {z : ℝ} (hz : 0 ≤ z) (hx : ∀ i v, |x i v| ≤ z) (e : E) (i : Fin m) :
    |form A p e i x| ≤ 48*z := by
  rw [show 48*z = 16*(3*z) by ring]
  apply form_bound hl _ i
  intro j
  by_cases hj : j = b
  · subst j
    rw [cell_b,abs_zero]
    positivity
  rw [cell,extend_ne _ hj]
  apply (abs_sum_le_sum_abs _ (A e)).trans
  apply (sum_le_sum fun v (_ : v ∈ A e) => hx ⟨j,hj⟩ v).trans
  simp [ht e]

end

end ProperPlex.Covariance
