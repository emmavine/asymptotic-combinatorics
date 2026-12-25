module

public import BoundedDegree.Local.Core.Reduce
public import BoundedDegree.Local.Core.Zones.Bulk
public import BoundedDegree.Local.Core.Polymers.ZCore

@[expose] public section

/-!
# `PCore` from three statements on the recentred integral

`Hc d t h` is the integral of `G[C]` with per-site probability measures, recentred observable
`η = ξ - m`, coupling `t/2 · ηᵀ B η` and linear term `h·η`. The three statements are
`LogCore` (zero-free disc), `CoefCore` (Taylor coefficients) and `ShiftCore` (price of the linear term).
-/

namespace BoundedDegree.Local.Core.Price

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Local BoundedDegree.Local.Boundary
  BoundedDegree.Local.Polymers Filter Matrix
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic BC_herm BC_abs_row)
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-! ## The site data -/

/-- The observable at one site: `ξ` on the kept set, `0` on `S`. -/
def obs (S : Finset (Fin N)) (j a : ℕ) (v : Fin N) (φ : ℝ) : ℂ := if v ∈ S then 0 else Xi j a φ

def psiV (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ) (v : Fin N) : ℂ :=
  ∫ φ, d v φ * cexp (x * obs S j a v φ) ∂arc

def site (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ) (v : Fin N) (φ : ℝ) : ℂ :=
  d v φ * cexp (x * obs S j a v φ) / psiV S j a x d v

def mV (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ) (v : Fin N) : ℂ :=
  ∫ φ, site S j a x d v φ * obs S j a v φ ∂arc

/-- The recentred integral with coupling `t` and linear term `h`. -/
def Hc (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ) (t : ℂ)
    (h : Fin N → ℂ) : ℂ :=
  ∫ φ : Fin N → ℝ, (∏ v, site S j a x d v (φ v))
    * cexp (t / 2 * (∑ u, ∑ v, (BC G S j u v : ℂ) * (obs S j a u (φ u) - mV S j a x d u)
          * (obs S j a v (φ v) - mV S j a x d v))
        + ∑ v, h v * (obs S j a v (φ v) - mV S j a x d v))
    * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ) ∂(Measure.pi fun _ => arc)

/-- The families of site measures that are used: the reference and the boundary ones. -/
def Fam (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (d : Fin N → ℝ → ℂ) : Prop :=
  d = d0 S j a ∨ ∃ l, Adm S a l ∧ d = dB G S j a l

/-! ## The three statements -/

/-- Zero-free disc and logarithm, for every family. -/
def LogCore (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ d, Fam G S j a d → ∀ x : ℝ, |x| ≤ c0 →
      ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (Metric.ball 0 ((j : ℝ) ^ tau0)) ∧ F 0 = 0 ∧
        ∀ t ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0),
          cexp (F t) = Hc G S j a x d t 0 ∧ ‖F t‖ ≤ C * N

/-- Taylor coefficients in `t`: the boundary costs `∑ δ_v / j`, one linear insertion costs `1/j`. -/
def CoefCore (L Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ C ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a,
    Range Δ N j a → ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ x : ℝ, |x| ≤ c0 →
      (∀ l, Adm S a l →
        ∑ n ∈ range L, ‖iteratedDeriv (n + 1) (fun t => log (Hc G S j a x (dB G S j a l) t 0)) 0
            - iteratedDeriv (n + 1) (fun t => log (Hc G S j a x (d0 S j a) t 0)) 0‖ / ((n + 1).factorial : ℝ)
          ≤ C * (∑ v, dlt G S a j l v) / j) ∧
      (∀ d, Fam G S j a d → ∀ u,
        ∑ n ∈ range L, ‖iteratedDeriv (n + 1) (fun t =>
            deriv (fun s : ℂ => Hc G S j a x d t (Pi.single u s)) 0 / Hc G S j a x d t 0) 0‖
              / ((n + 1).factorial : ℝ)
          ≤ C / j)

/-- The price of the linear term at `t = 1`; both directions for small shifts. -/
def ShiftCore (Δ : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ C ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a,
    Range Δ N j a → ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ d, Fam G S j a d →
      ∀ x : ℝ, |x| ≤ c0 →
        (∀ h : Fin N → ℂ, ‖Hc G S j a x d 1 h‖
          ≤ ‖Hc G S j a x d 1 0‖ * Real.exp (C * ((∑ v, ‖h v‖) / j + ∑ v, ‖h v‖ ^ 2))) ∧
        (∀ h : Fin N → ℂ, (∀ v, ‖h v‖ ≤ c) → ‖Hc G S j a x d 1 0‖
          ≤ ‖Hc G S j a x d 1 h‖ * Real.exp (C * ((∑ v, ‖h v‖) / j + ∑ v, ‖h v‖ ^ 2)))

/-! ## Facts on the site measures -/

section Site
variable {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ}

/-- The elementary hypotheses. -/
structure Base (Δ : ℕ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) : Prop where
  a1 : 1 ≤ a
  aΔ : a ≤ Δ
  aj : 4 * a ≤ j
  Δj : 4 * Δ ≤ j
  reg : IsRegular G j
  r2 : ∀ v ∉ S, 2 * rdeg G S v ≤ j

variable (b : Base Δ G S j a)
include b

lemma Base.j0 : (0:ℝ) < j := by
  have h1 := b.a1; have h2 := b.aj
  exact_mod_cast (show 0 < j by omega)

lemma Base.p0 : (0:ℝ) ≤ a / j := by positivity

lemma Base.p2 : (a:ℝ) / j < 1 / 2 := by
  rw [div_lt_iff₀ b.j0]
  have h1 := b.a1; have h2 := b.aj
  have : (2:ℝ) * a < j := by exact_mod_cast (show 2 * a < j by omega)
  linarith

lemma Base.p1 : (a:ℝ) / j ≤ 1 := by have := b.p2; linarith

lemma Base.th {d h : ℕ} (hd : d ≤ j) (hd2 : j ≤ 2 * d) (hh : h ≤ a) :
    1 ≤ KZones.PS Δ * theta (a / j) d h :=
  KZones.theta_lower b.a1 b.aΔ b.aj hd hd2 hh

lemma Base.th0 {d h : ℕ} (hd : d ≤ j) (hd2 : j ≤ 2 * d) (hh : h ≤ a) : 0 < theta (a / j) d h := by
  refine theta_pos ?_ (by have := b.p2; linarith) ?_
  · have := b.a1; have := b.j0; have : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    positivity
  · have := b.aj; omega

/-- Every family consists of normalised local densities. -/
lemma Base.shape {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (v : Fin N) :
    ∃ e h : ℕ, d v = dens (a / j) e h ∧ (e = 0 ∧ h = 0 ∨ e ≤ j ∧ j ≤ 2 * e ∧ h ≤ a) := by
  rcases hd with rfl | ⟨l, -, rfl⟩
  · by_cases hv : v ∈ S
    · exact ⟨0, 0, by simp [d0, hv], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, a, by simp [d0, hv], Or.inr ⟨le_rfl, by omega, le_rfl⟩⟩
  · by_cases hv : v ∈ S
    · exact ⟨0, 0, by simp [dB, hv], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j - rdeg G S v, a - l v, by simp [dB, hv],
        Or.inr ⟨Nat.sub_le _ _, by have := b.r2 v hv; omega, Nat.sub_le _ _⟩⟩

lemma Base.dnorm {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (v : Fin N) (φ : ℝ) :
    ‖d v φ‖ ≤ KZones.PS Δ / (2 * π) := by
  have P1' := KZones.one_le_PS Δ
  obtain ⟨e, h, he, c⟩ := b.shape hd v
  rw [he]
  refine KZones.norm_dens_le b.p0 b.p1 ?_ (by linarith) φ
  rcases c with ⟨rfl, rfl⟩ | ⟨c1, c2, c3⟩
  · have : theta ((a:ℝ) / j) 0 0 = 1 := by simp [theta]
    rw [this, mul_one]; exact P1'
  · exact b.th c1 c2 c3

lemma Base.dcont {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (v : Fin N) : Continuous (d v) := by
  obtain ⟨e, h, he, -⟩ := b.shape hd v
  rw [he]; exact KZones.continuous_dens' _ _

lemma Base.dint {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (v : Fin N) : ∫ φ, d v φ ∂arc = 1 := by
  obtain ⟨e, h, he, c⟩ := b.shape hd v
  rw [he]
  have t0 : 0 < theta (a / j) e h := by
    rcases c with ⟨rfl, rfl⟩ | ⟨c1, c2, c3⟩
    · simp [theta]
    · exact b.th0 c1 c2 c3
  unfold dens
  rw [integral_div, KZones.mass, Complex.ofReal_mul]
  have : (theta (a / j) e h : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Pointwise distance to the reference measure. -/
lemma Base.ddist {l : Fin N → ℕ} (v : Fin N) (φ : ℝ) :
    ‖dB G S j a l v φ - d0 S j a v φ‖ ≤ KZones.PS Δ ^ 2 * dlt G S a j l v := by
  have P1' := KZones.one_le_PS Δ
  unfold dB d0 dlt
  by_cases hv : v ∈ S
  · simp [hv]
  rw [if_neg hv, if_neg hv, if_neg hv]
  set p : ℝ := a / j with hp
  set r := rdeg G S v with hr
  have r2 := b.r2 v hv
  rw [← hr] at r2
  have pr : (a:ℝ) * r / j = p * r := by rw [hp]; ring
  have pr0 : 0 ≤ p * r := mul_nonneg b.p0 (Nat.cast_nonneg _)
  have hl0 : (0:ℝ) ≤ l v := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (l v) with hl | hl
  swap
  · have one : (1:ℝ) ≤ l v := by exact_mod_cast hl
    have n1 : ‖dens p (j - r) (a - l v) φ‖ ≤ KZones.PS Δ / (2 * π) :=
      KZones.norm_dens_le b.p0 b.p1 (b.th (Nat.sub_le _ _) (by omega) (Nat.sub_le _ _)) (by linarith) φ
    have n2 : ‖dens p j a φ‖ ≤ KZones.PS Δ / (2 * π) :=
      KZones.norm_dens_le b.p0 b.p1 (b.th le_rfl (by omega) le_rfl) (by linarith) φ
    have q : KZones.PS Δ / (2 * π) + KZones.PS Δ / (2 * π) ≤ KZones.PS Δ := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      have := Real.pi_gt_three
      nlinarith
    have q2 : KZones.PS Δ ≤ KZones.PS Δ ^ 2 := by nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add n1 n2).trans (q.trans (q2.trans ?_)))
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [pr]; linarith
  rw [hl, Nat.sub_zero, Nat.cast_zero, zero_add, pr]
  set w := denom p (circ φ) with hw
  set D : ℝ → ℂ := fun ψ => denom p (circ ψ) ^ (j - r) * (circ ψ)⁻¹ ^ a with hD
  set t1 := theta p (j - r) a with ht1
  set t2 := theta p j a with ht2
  have T1 : 1 ≤ KZones.PS Δ * t1 := b.th (Nat.sub_le _ _) (by omega) le_rfl
  have T2 : 1 ≤ KZones.PS Δ * t2 := b.th le_rfl (by omega) le_rfl
  have t10 : 0 < t1 := b.th0 (Nat.sub_le _ _) (by omega) le_rfl
  have t20 : 0 < t2 := b.th0 le_rfl (by omega) le_rfl
  have dn : ∀ ψ, ‖D ψ‖ ≤ 1 := by
    intro ψ
    simp only [hD, norm_mul, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one]
    exact pow_le_one₀ (norm_nonneg _) (KZones.norm_denom b.p0 b.p1 ψ)
  have pw : ∀ ψ, ‖denom p (circ ψ) ^ r - 1‖ ≤ 2 * (p * r) := by
    intro ψ
    have n1 := KZones.norm_denom b.p0 b.p1 ψ
    have s : ‖denom p (circ ψ) - 1‖ ≤ 2 * p := by
      have e : denom p (circ ψ) - 1 = (p:ℂ) * (circ ψ - 1) := by unfold denom; push_cast; ring
      rw [e, norm_mul, Complex.norm_of_nonneg b.p0]
      have : ‖circ ψ - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_circ, norm_one]; norm_num)
      have := mul_le_mul_of_nonneg_left this b.p0
      linarith
    have gen : ∀ n : ℕ, ‖denom p (circ ψ) ^ n - 1‖ ≤ n * (2 * p) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : denom p (circ ψ) ^ (n+1) - 1
            = denom p (circ ψ) ^ n * (denom p (circ ψ) - 1) + (denom p (circ ψ) ^ n - 1) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        have := mul_le_mul (pow_le_one₀ (n := n) (norm_nonneg _) n1) s (norm_nonneg _) zero_le_one
        push_cast
        linarith
    refine (gen r).trans_eq (by ring)
  have split : ∀ ψ, denom p (circ ψ) ^ j * (circ ψ)⁻¹ ^ a = denom p (circ ψ) ^ r * D ψ := by
    intro ψ
    simp only [hD]
    rw [← mul_assoc, ← pow_add, show r + (j - r) = j by omega]
  have cD : Continuous D := by
    refine Continuous.mul ?_ ((continuous_circ.inv₀ circ_ne_zero).pow _)
    exact (by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
      Continuous fun φ => denom p (circ φ)).pow _
  have tdiff : |t2 - t1| ≤ 2 * (p * r) := by
    have fin : IsFiniteMeasure arc := by unfold arc; infer_instance
    have i1 : ∫ ψ, D ψ ∂arc = 2 * π * (t1:ℂ) := KZones.mass p (j - r) a
    have i2 : ∫ ψ, denom p (circ ψ) ^ r * D ψ ∂arc = 2 * π * (t2:ℂ) := by
      simp only [← split]; exact KZones.mass p j a
    have integ : ∀ f : ℝ → ℂ, Continuous f → Integrable f arc := fun f hf => by
      unfold arc; exact (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have c2 : Continuous fun ψ => denom p (circ ψ) ^ r * D ψ :=
      ((by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
        Continuous fun φ => denom p (circ φ)).pow _).mul cD
    have e : (2 * π : ℂ) * ((t2:ℂ) - t1) = ∫ ψ, (denom p (circ ψ) ^ r - 1) * D ψ ∂arc := by
      simp only [sub_mul, one_mul]
      rw [integral_sub (integ _ c2) (integ _ cD), i2, i1]; ring
    have bd : ‖∫ ψ, (denom p (circ ψ) ^ r - 1) * D ψ ∂arc‖ ≤ 2 * (p * r) * arc.real Set.univ := by
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ψ => ?_)
      rw [norm_mul]
      exact (mul_le_mul (pw ψ) (dn ψ) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [← e, KZones.arc_univ, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at bd
    have n2 : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_of_nonneg (by positivity)]
    rw [n2] at bd
    have : (0:ℝ) < 2 * π := by positivity
    nlinarith
  have diff : dens p (j - r) a φ - dens p j a φ
      = D φ * ((t2:ℂ) - w ^ r * t1) / (2 * π * t1 * t2) := by
    have e1 : dens p (j - r) a φ = D φ / (2 * π * t1) := by
      unfold dens
      rw [← ht1]
      push_cast [hD]; ring
    have e2 : dens p j a φ = w ^ r * D φ / (2 * π * t2) := by
      unfold dens
      rw [split φ, ← ht2, ← hw]
      push_cast; ring
    have : (t1:ℂ) ≠ 0 := by exact_mod_cast t10.ne'
    have : (t2:ℂ) ≠ 0 := by exact_mod_cast t20.ne'
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [e1, e2]
    field_simp
  have num : ‖(t2:ℂ) - w ^ r * t1‖ ≤ 4 * (p * r) := by
    have e : (t2:ℂ) - w ^ r * t1 = ((t2 - t1 : ℝ) : ℂ) - (w ^ r - 1) * t1 := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_of_nonneg t10.le]
    have t11 : t1 ≤ 1 := by
      have m := KZones.mass p (j - r) a
      have bd : ‖∫ ψ, D ψ ∂arc‖ ≤ 1 * arc.real Set.univ := by
        have fin : IsFiniteMeasure arc := by unfold arc; infer_instance
        exact norm_integral_le_of_norm_le_const (Eventually.of_forall dn)
      simp only [hD] at bd
      rw [m, ← ht1, KZones.arc_univ, show (2 * π : ℂ) * (t1:ℂ) = ((2 * π * t1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity), one_mul] at bd
      have : (0:ℝ) < 2 * π := by positivity
      nlinarith
    have := mul_le_mul (pw φ) t11 t10.le (by positivity)
    rw [← hw] at this
    linarith
  rw [diff, norm_div, norm_mul]
  have den : ‖(2 * π * t1 * t2 : ℂ)‖ = 2 * π * t1 * t2 := by
    rw [show (2 * π * t1 * t2 : ℂ) = ((2 * π * t1 * t2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  rw [den, div_le_iff₀ (by positivity)]
  refine (mul_le_mul (dn φ) num (norm_nonneg _) zero_le_one).trans ?_
  have tt : 1 ≤ KZones.PS Δ ^ 2 * (t1 * t2) := by
    have := one_le_mul_of_one_le_of_one_le T1 T2
    nlinarith
  have := mul_le_mul_of_nonneg_left tt (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * π) pr0)
  have p3 := Real.pi_gt_three
  have q : 4 * (p * r) ≤ 2 * π * (p * r) := mul_le_mul_of_nonneg_right (by linarith) pr0
  nlinarith

lemma Base.ocont (v : Fin N) : Continuous (obs S j a v) := by
  unfold obs
  split_ifs
  · exact continuous_const
  · exact continuous_xi b.p2

lemma Base.ole (v : Fin N) (φ : ℝ) : ‖obs S j a v φ‖ ≤ R0 Δ := by
  unfold obs
  split_ifs
  · simpa using R0_nonneg Δ
  refine (norm_xi_le b.aj (by have := b.a1; have := b.aj; omega) φ).trans ?_
  unfold R0
  have : Real.sqrt a ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by exact_mod_cast b.aΔ)
  linarith

/-- `∫ d₀ ξ = 0`. -/
lemma Base.d0_mean (v : Fin N) : ∫ φ, d0 S j a v φ * obs S j a v φ ∂arc = 0 := by
  unfold d0 obs
  split_ifs with hv
  · simp
  have h1 := b.a1; have h2 := b.aj
  have := mom_one (j := j) (a := a) h1 (by omega)
  unfold mom at this
  simpa [Xi] using this

end Site

/-! ## Constants of the site measures -/

/-- `‖e^{xξ} - 1‖ ≤ E₀ |x|`. -/
def E0 (Δ : ℕ) : ℝ := R0 Δ * Real.exp (R0 Δ)

lemma E0_nonneg (Δ : ℕ) : 0 ≤ E0 Δ := mul_nonneg (R0_nonneg Δ) (Real.exp_pos _).le

section Site2
variable {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} (b : Base Δ G S j a)
  {x : ℝ} (x1 : |x| ≤ 1) (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)
include b x1

lemma Base.exp_sub (v : Fin N) (φ : ℝ) : ‖cexp (x * obs S j a v φ) - 1‖ ≤ E0 Δ * |x| := by
  have n : ‖(x:ℂ) * obs S j a v φ‖ ≤ |x| * R0 Δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b.ole v φ) (abs_nonneg _)
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x:ℂ) * obs S j a v φ) 1
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at h
  refine h.trans ?_
  have n2 : ‖(x:ℂ) * obs S j a v φ‖ ≤ R0 Δ := n.trans (mul_le_of_le_one_left (R0_nonneg Δ) x1)
  refine (mul_le_mul n (Real.exp_le_exp.2 n2) (Real.exp_pos _).le
    (mul_nonneg (abs_nonneg _) (R0_nonneg Δ))).trans_eq ?_
  unfold E0; ring

omit x1 in
lemma Base.int (f : ℝ → ℂ) (hf : Continuous f) : Integrable f arc := by
  unfold arc; exact (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

lemma Base.bnd (f : ℝ → ℂ) (C : ℝ) (hf : ∀ φ, ‖f φ‖ ≤ C) : ‖∫ φ, f φ ∂arc‖ ≤ C * (2 * π) := by
  have fin : IsFiniteMeasure arc := by unfold arc; infer_instance
  rw [← KZones.arc_univ]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall hf)

variable {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)
include hd hx

lemma Base.psi_sub (v : Fin N) : ‖psiV S j a x d v - 1‖ ≤ 1 / 2 := by
  have ce : Continuous fun φ => cexp (x * obs S j a v φ) := (continuous_const.mul (b.ocont v)).cexp
  have e : psiV S j a x d v - 1 = ∫ φ, d v φ * (cexp (x * obs S j a v φ) - 1) ∂arc := by
    unfold psiV
    conv_lhs => rw [← b.dint hd v]
    rw [← integral_sub (b.int (fun φ => d v φ * cexp (x * obs S j a v φ)) ((b.dcont hd v).mul ce))
      (b.int (d v) (b.dcont hd v))]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    ring
  rw [e]
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one (KZones.one_le_PS Δ)
  refine (b.bnd x1 _ (KZones.PS Δ / (2 * π) * (E0 Δ * |x|)) fun φ => ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (b.dnorm hd v φ) (b.exp_sub x1 v φ) (norm_nonneg _) (by positivity)
  · have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    refine le_trans (le_of_eq ?_) hx
    field_simp

lemma Base.psi_ge (v : Fin N) : 1 / 2 ≤ ‖psiV S j a x d v‖ := by
  have h := b.psi_sub x1 hx hd v
  have := norm_sub_norm_le (1:ℂ) (psiV S j a x d v)
  rw [norm_one, norm_sub_rev] at this
  linarith

lemma Base.psi_ne (v : Fin N) : psiV S j a x d v ≠ 0 := by
  have := b.psi_ge x1 hx hd v
  intro h
  rw [h, norm_zero] at this
  norm_num at this

/-- The numerator of the mean. -/
lemma Base.mV_eq (v : Fin N) :
    mV S j a x d v = (∫ φ, d v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc) / psiV S j a x d v := by
  unfold mV site
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  ring

end Site2

section Site3
variable {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} (b : Base Δ G S j a)
  {x : ℝ} (x1 : |x| ≤ 1) (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)
include b x1 hx

/-- The mean of the reference measure is `O(|x|)`. -/
def A0 (Δ : ℕ) : ℝ := 2 * KZones.PS Δ * E0 Δ * R0 Δ

lemma Base.mean0 (v : Fin N) : ‖mV S j a x (d0 S j a) v‖ ≤ A0 Δ * |x| := by
  have hd : Fam G S j a (d0 S j a) := Or.inl rfl
  have ce : Continuous fun φ => cexp (x * obs S j a v φ) := (continuous_const.mul (b.ocont v)).cexp
  have e : ∫ φ, d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc
      = ∫ φ, d0 S j a v φ * (cexp (x * obs S j a v φ) - 1) * obs S j a v φ ∂arc := by
    have i1 : Integrable (fun φ => d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ) arc :=
      b.int _ (((b.dcont hd v).mul ce).mul (b.ocont v))
    have i2 : Integrable (fun φ => d0 S j a v φ * obs S j a v φ) arc :=
      b.int _ ((b.dcont hd v).mul (b.ocont v))
    rw [← sub_zero (∫ φ, d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc), ← b.d0_mean v,
      ← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    ring
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one (KZones.one_le_PS Δ)
  have E00 := E0_nonneg Δ
  have R00 := R0_nonneg Δ
  have num : ‖∫ φ, d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc‖
      ≤ KZones.PS Δ * E0 Δ * R0 Δ * |x| := by
    rw [e]
    refine (b.bnd x1 _ (KZones.PS Δ / (2 * π) * (E0 Δ * |x|) * R0 Δ) fun φ => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (b.dnorm hd v φ) (b.exp_sub x1 v φ) (norm_nonneg _) (by positivity))
        (b.ole v φ) (norm_nonneg _) (by positivity)
    · have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
  rw [b.mV_eq x1 hx hd, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (b.psi_ge x1 hx hd v))]
  refine num.trans ?_
  have h := b.psi_ge x1 hx hd v
  have A00 : 0 ≤ A0 Δ * |x| := by unfold A0; positivity
  have := mul_le_mul_of_nonneg_left h A00
  refine le_trans (le_of_eq ?_) this
  unfold A0; ring

/-- Distance of the normalisations. -/
def A1 (Δ : ℕ) : ℝ := 2 * π * KZones.PS Δ ^ 2 * E0 Δ

lemma Base.psi_diff {l : Fin N → ℕ} (hl : Adm S a l) (v : Fin N) :
    ‖psiV S j a x (dB G S j a l) v - psiV S j a x (d0 S j a) v‖ ≤ A1 Δ * |x| * dlt G S a j l v := by
  have hd : Fam G S j a (dB G S j a l) := Or.inr ⟨l, hl, rfl⟩
  have hd' : Fam G S j a (d0 S j a) := Or.inl rfl
  have ce : Continuous fun φ => cexp (x * obs S j a v φ) := (continuous_const.mul (b.ocont v)).cexp
  have c1 := b.dcont hd v
  have c2 := b.dcont hd' v
  have i1 : Integrable (fun φ => dB G S j a l v φ * cexp (x * obs S j a v φ)) arc := b.int _ (c1.mul ce)
  have i2 : Integrable (fun φ => d0 S j a v φ * cexp (x * obs S j a v φ)) arc := b.int _ (c2.mul ce)
  have zero : ∫ φ, (dB G S j a l v φ - d0 S j a v φ) ∂arc = 0 := by
    rw [integral_sub (b.int _ c1) (b.int _ c2), b.dint hd, b.dint hd', sub_self]
  have e : psiV S j a x (dB G S j a l) v - psiV S j a x (d0 S j a) v
      = ∫ φ, (dB G S j a l v φ - d0 S j a v φ) * (cexp (x * obs S j a v φ) - 1) ∂arc := by
    have i3 : Integrable (fun φ => dB G S j a l v φ - d0 S j a v φ) arc := b.int _ (c1.sub c2)
    have i4 : Integrable (fun φ => dB G S j a l v φ * cexp (x * obs S j a v φ)
        - d0 S j a v φ * cexp (x * obs S j a v φ)) arc := i1.sub i2
    have split : ∀ φ, (dB G S j a l v φ - d0 S j a v φ) * (cexp (x * obs S j a v φ) - 1)
        = (dB G S j a l v φ * cexp (x * obs S j a v φ) - d0 S j a v φ * cexp (x * obs S j a v φ))
          - (dB G S j a l v φ - d0 S j a v φ) := fun φ => by ring
    unfold psiV
    simp only [split]
    rw [integral_sub i4 i3, integral_sub i1 i2, zero, sub_zero]
  rw [e]
  have E00 := E0_nonneg Δ
  have dl0 : 0 ≤ dlt G S a j l v := by unfold dlt; split_ifs <;> positivity
  refine (b.bnd x1 _ (KZones.PS Δ ^ 2 * dlt G S a j l v * (E0 Δ * |x|)) fun φ => ?_).trans (le_of_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (b.ddist v φ) (b.exp_sub x1 v φ) (norm_nonneg _) (by positivity)
  · unfold A1; ring

/-- Distance of the means. -/
def A2 (Δ : ℕ) : ℝ :=
  4 * π * KZones.PS Δ ^ 2 * Real.exp (R0 Δ) * R0 Δ + 2 * A0 Δ * A1 Δ

lemma Base.mean_diff {l : Fin N → ℕ} (hl : Adm S a l) (v : Fin N) :
    ‖mV S j a x (dB G S j a l) v - mV S j a x (d0 S j a) v‖ ≤ A2 Δ * dlt G S a j l v := by
  have hd : Fam G S j a (dB G S j a l) := Or.inr ⟨l, hl, rfl⟩
  have hd' : Fam G S j a (d0 S j a) := Or.inl rfl
  have ce : Continuous fun φ => cexp (x * obs S j a v φ) := (continuous_const.mul (b.ocont v)).cexp
  have c1 := b.dcont hd v
  have c2 := b.dcont hd' v
  have E00 := E0_nonneg Δ
  have R00 := R0_nonneg Δ
  have dl0 : 0 ≤ dlt G S a j l v := by unfold dlt; split_ifs <;> positivity
  set n1 := ∫ φ, dB G S j a l v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc with hn1
  set n0 := ∫ φ, d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ ∂arc with hn0
  set p1 := psiV S j a x (dB G S j a l) v with hp1
  set p0 := psiV S j a x (d0 S j a) v with hp0
  have P1' : p1 ≠ 0 := b.psi_ne x1 hx hd v
  have P0' : p0 ≠ 0 := b.psi_ne x1 hx hd' v
  have nd : ‖n1 - n0‖ ≤ 2 * π * KZones.PS Δ ^ 2 * Real.exp (R0 Δ) * R0 Δ * dlt G S a j l v := by
    have i1 : Integrable (fun φ => dB G S j a l v φ * cexp (x * obs S j a v φ) * obs S j a v φ) arc :=
      b.int _ ((c1.mul ce).mul (b.ocont v))
    have i2 : Integrable (fun φ => d0 S j a v φ * cexp (x * obs S j a v φ) * obs S j a v φ) arc :=
      b.int _ ((c2.mul ce).mul (b.ocont v))
    have e : n1 - n0 = ∫ φ, (dB G S j a l v φ - d0 S j a v φ) * cexp (x * obs S j a v φ)
        * obs S j a v φ ∂arc := by
      rw [hn1, hn0, ← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      ring
    rw [e]
    refine (b.bnd x1 _ (KZones.PS Δ ^ 2 * dlt G S a j l v * Real.exp (R0 Δ) * R0 Δ) fun φ => ?_).trans
      (le_of_eq (by ring))
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (b.ddist v φ) ?_ (norm_nonneg _) (by positivity)) (b.ole v φ)
      (norm_nonneg _) (by positivity)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul x1 (b.ole v φ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have m0 : ‖n0 / p0‖ ≤ A0 Δ := by
    rw [hn0, hp0, ← b.mV_eq x1 hx hd']
    refine (b.mean0 x1 hx v).trans (mul_le_of_le_one_right ?_ x1)
    have : 0 ≤ KZones.PS Δ := le_trans zero_le_one (KZones.one_le_PS Δ)
    unfold A0; positivity
  have pd : ‖p0 - p1‖ ≤ A1 Δ * dlt G S a j l v := by
    rw [norm_sub_rev]
    refine (b.psi_diff x1 hx hl v).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ?_ x1) dl0
    unfold A1; positivity
  have h1 : 1 / 2 ≤ ‖p1‖ := b.psi_ge x1 hx hd v
  have inv : ‖p1⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have e : mV S j a x (dB G S j a l) v - mV S j a x (d0 S j a) v
      = (n1 - n0) * p1⁻¹ + n0 / p0 * (p0 - p1) * p1⁻¹ := by
    rw [b.mV_eq x1 hx hd, b.mV_eq x1 hx hd', ← hn1, ← hn0, ← hp1, ← hp0]
    field_simp
    ring
  rw [e]
  have A00 : 0 ≤ A0 Δ := le_trans (norm_nonneg _) m0
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have t1 := mul_le_mul nd inv (norm_nonneg _) (by positivity)
  have t2 := mul_le_mul (mul_le_mul m0 pd (norm_nonneg _) A00) inv (norm_nonneg _)
    (mul_nonneg A00 (le_trans (norm_nonneg _) pd))
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  unfold A2; ring

end Site3

/-! ## The identity -/

lemma WS_eq {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a : ℕ} {x : ℝ} (d : Fin N → ℝ → ℂ)
    (hψ : ∀ v, psiV S j a x d v ≠ 0) :
    WS G S j a d 1 x = (∏ v, psiV S j a x d v)
      * cexp ((∑ u, ∑ v, (BC G S j u v : ℂ) * mV S j a x d u * mV S j a x d v) / 2)
      * Hc G S j a x d 1 (fun u => ∑ v, (BC G S j u v : ℂ) * mV S j a x d v) := by
  unfold WS Hc
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  set m := mV S j a x d with hm
  set z : Fin N → ℂ := fun v => obs S j a v (φ v) with hz
  have xz : xiS S j a φ = z := rfl
  have oz : ∀ v, obs S j a v (φ v) = z v := fun _ => rfl
  set η : Fin N → ℂ := fun v => z v - m v with hη
  have eη : ∀ v, z v - m v = η v := fun _ => rfl
  set E := ∑ e ∈ (GC G S).edgeFinset, edgeW z e with hE
  -- the quadratic form
  have quad : ∑ u, ∑ v, (BC G S j u v : ℂ) * z u * z v = 2 * E / j - (∑ v, z v) ^ 2 / N := by
    have pt : ∀ u v, (BC G S j u v : ℂ) * z u * z v
        = ((GC G S).adjMatrix ℝ u v : ℂ) * z u * z v / j - z u * z v / N := by
      intro u v
      by_cases hu : u ∈ S
      · have : z u = 0 := by simp [hz, obs, hu]
        simp [this]
      by_cases hv : v ∈ S
      · have : z v = 0 := by simp [hz, obs, hv]
        simp [this]
      have ad : (GC G S).adjMatrix ℝ u v = G.adjMatrix ℝ u v := by
        have : (GC G S).Adj u v ↔ G.Adj u v := ⟨fun h => h.1, fun h => ⟨h, hu, hv⟩⟩
        simp only [SimpleGraph.adjMatrix_apply, this]
      rw [ad]
      simp only [BC, Matrix.of_apply, ic, if_neg hu, if_neg hv, one_mul]
      push_cast; ring
    simp only [pt, sum_sub_distrib, ← sum_div]
    rw [sum_adj, sq, sum_mul_sum]
  have expand : ∑ u, ∑ v, (BC G S j u v : ℂ) * z u * z v
      = (∑ u, ∑ v, (BC G S j u v : ℂ) * m u * m v)
        + (∑ u, ∑ v, (BC G S j u v : ℂ) * η u * η v)
        + 2 * ∑ u, (∑ v, (BC G S j u v : ℂ) * m v) * η u := by
    have e : ∀ u v, (BC G S j u v : ℂ) * z u * z v
        = (BC G S j u v : ℂ) * m u * m v + (BC G S j u v : ℂ) * η u * η v
          + (BC G S j u v : ℂ) * m v * η u + (BC G S j u v : ℂ) * m u * η v := fun u v => by
      simp only [hη]; ring
    have sw : ∑ u, ∑ v, (BC G S j u v : ℂ) * m u * η v = ∑ u, ∑ v, (BC G S j u v : ℂ) * m v * η u := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have : BC G S j v u = BC G S j u v := by
        have := (BC_herm G S j).apply u v
        rwa [star_trivial] at this
      rw [this]
    simp only [e, sum_add_distrib]
    rw [sw]
    simp only [sum_mul]
    ring
  have pR : ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a 1 e φ)
      = (∏ e ∈ (GC G S).edgeFinset, (1 + 1 * edgeW z e / j)) * cexp (-(E / j)) := by
    have one : ∀ e ∈ (GC G S).edgeFinset, 1 + Rf (GC G S) j a 1 e φ
        = (1 + 1 * edgeW z e / j) * cexp (-(edgeW z e / j)) := by
      intro e he
      have ew : edgeW (fun v => Xi j a (φ v)) e = edgeW z e := by
        refine prod_congr rfl fun v _ => ?_
        split_ifs with hv
        · have hvS : v ∉ S := by
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at he
              rcases Sym2.mem_iff.1 hv with rfl | rfl
              · exact he.2.1
              · exact he.2.2
          simp [hz, obs, hvS]
        · rfl
      unfold Rf yy
      rw [if_pos he, ew, one_mul]
      ring
    rw [prod_congr rfl one, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_div]
  have pd : (∏ v, d v (φ v)) * cexp (x * ∑ v, z v)
      = (∏ v, psiV S j a x d v) * ∏ v, site S j a x d v (φ v) := by
    rw [mul_sum, Complex.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    unfold site
    rw [oz, mul_div_cancel₀ _ (hψ v)]
  unfold WSf
  rw [xz]
  simp only [oz, eη]
  rw [pR, sub_eq_add_neg, Complex.exp_add]
  have key : cexp (-(1 / (2 * N) * (∑ v, z v) ^ 2))
      = cexp ((∑ u, ∑ v, (BC G S j u v : ℂ) * m u * m v) / 2)
        * cexp (1 / 2 * (∑ u, ∑ v, (BC G S j u v : ℂ) * η u * η v)
            + ∑ u, (∑ v, (BC G S j u v : ℂ) * m v) * η u)
        * cexp (-(E / j)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (-(1 / 2) : ℂ) * (expand.symm.trans quad)
  rw [key]
  linear_combination (cexp ((∑ u, ∑ v, (BC G S j u v : ℂ) * m u * m v) / 2)
        * cexp (1 / 2 * (∑ u, ∑ v, (BC G S j u v : ℂ) * η u * η v)
            + ∑ u, (∑ v, (BC G S j u v : ℂ) * m v) * η u)
        * cexp (-(E / j))
        * ∏ e ∈ (GC G S).edgeFinset, (1 + 1 * edgeW z e / j)) * pd

/-! ## The matrix -/

section Mat
variable {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} (b : Base Δ G S j a) (hjN : j ≤ N)
include b

def Kb (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (u v : Fin N) : ℝ := |BC G S j u v|

def Mb (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (u v : Fin N) : ℝ :=
  Kb G S j u v + ∑ w, Kb G S j u w * Kb G S j w v

omit b in
lemma Kb_symm (u v : Fin N) : Kb G S j u v = Kb G S j v u := by
  have := (BC_herm G S j).apply v u
  rw [star_trivial] at this
  unfold Kb; rw [this]

omit b in
lemma Kb_nonneg (u v : Fin N) : 0 ≤ Kb G S j u v := abs_nonneg _

include hjN in
lemma Base.Kb_le (u v : Fin N) : Kb G S j u v ≤ 1 / j := by
  have j0 := b.j0
  have N0 : (0:ℝ) < N := lt_of_lt_of_le j0 (by exact_mod_cast hjN)
  have le : (1:ℝ) / N ≤ 1 / j := one_div_le_one_div_of_le j0 (by exact_mod_cast hjN)
  have n0 : (0:ℝ) ≤ 1 / N := by positivity
  have icb : ∀ w : Fin N, 0 ≤ ic S w ∧ ic S w ≤ 1 := by
    intro w; unfold ic; split_ifs <;> norm_num
  have main : |G.adjMatrix ℝ u v / j - 1 / (N:ℝ)| ≤ 1 / j := by
    rw [abs_le, SimpleGraph.adjMatrix_apply]
    split_ifs
    · constructor <;> linarith
    · rw [zero_div]; constructor <;> linarith
  unfold Kb BC
  rw [Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (icb u).1, abs_of_nonneg (icb v).1]
  refine (mul_le_mul (mul_le_one₀ (icb u).2 (icb v).1 (icb v).2) main (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

include hjN in
lemma Base.Kb_row (u : Fin N) : ∑ v, Kb G S j u v ≤ 2 := by
  have h1 := b.a1; have h2 := b.aj
  exact BC_abs_row S b.reg (by omega) (by omega) u

include hjN in
lemma Base.Mb_row (u : Fin N) : ∑ v, Mb G S j u v ≤ 6 := by
  unfold Mb
  rw [sum_add_distrib, sum_comm (f := fun v w => Kb G S j u w * Kb G S j w v)]
  have h : ∑ w, ∑ v, Kb G S j u w * Kb G S j w v ≤ 4 := by
    refine (sum_le_sum fun w _ => ?_).trans (?_ : ∑ w, Kb G S j u w * 2 ≤ 4)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (b.Kb_row hjN w) (Kb_nonneg _ _)
    · rw [← sum_mul]
      have := b.Kb_row hjN u
      linarith
  have := b.Kb_row hjN u
  linarith

include hjN in
lemma Base.Mb_diag (v : Fin N) : Mb G S j v v ≤ 3 / j := by
  have j0 := b.j0
  unfold Mb
  have h : ∑ w, Kb G S j v w * Kb G S j w v ≤ 2 / j := by
    refine (sum_le_sum fun w _ => ?_).trans (?_ : ∑ w, Kb G S j v w * (1 / j) ≤ 2 / j)
    · exact mul_le_mul_of_nonneg_left (b.Kb_le hjN w v) (Kb_nonneg _ _)
    · rw [← sum_mul, div_eq_mul_one_div (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (b.Kb_row hjN v) (by positivity)
  have := b.Kb_le hjN v v
  have e : (3:ℝ) / j = 1 / j + 2 / j := by ring
  linarith

/-- `∑_u rdeg u ≤ j |S|`. -/
lemma Base.sum_rdeg : ∑ u, (rdeg G S u : ℝ) ≤ j * S.card := by
  have key : ∑ u, rdeg G S u ≤ j * S.card := by
    have e : ∀ u, rdeg G S u = ∑ w ∈ S, if G.Adj u w then 1 else 0 := by
      intro u
      unfold rdeg
      rw [card_filter]
      exact sum_congr rfl fun w _ => by simp
    simp only [e]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w _ => ?_
    rw [← card_filter]
    refine le_of_eq ?_
    have d : G.degree w = j := by
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using b.reg w
    rw [← d, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext u
    simp [G.adj_comm]
  exact_mod_cast key

lemma Base.sum_dlt {l : Fin N → ℕ} (hl : Adm S a l) : ∑ v, dlt G S a j l v ≤ 2 * a * S.card := by
  have j0 := b.j0
  have le : ∀ v, dlt G S a j l v ≤ l v + a * rdeg G S v / j := by
    intro v; unfold dlt; split_ifs
    · positivity
    · exact le_rfl
  refine (sum_le_sum fun v _ => le v).trans ?_
  rw [sum_add_distrib, ← sum_div, ← mul_sum]
  have h1 : ∑ v, (l v : ℝ) ≤ a * S.card := by exact_mod_cast hl.2.2.1
  have h2 : (a:ℝ) * (∑ v, (rdeg G S v : ℝ)) / j ≤ a * S.card := by
    rw [div_le_iff₀ j0]
    have := mul_le_mul_of_nonneg_left b.sum_rdeg (Nat.cast_nonneg (α := ℝ) a)
    linarith
  linarith

/-- `B 1_C` on one row. -/
def B1 (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (u : Fin N) : ℝ := ∑ v, BC G S j u v * ic S v

include hjN in
lemma Base.B1_le (u : Fin N) : |B1 G S j u| ≤ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => ?_).trans (b.Kb_row hjN u))
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  unfold ic; split_ifs <;> simp

include hjN in
lemma Base.B1_sum : ∑ u, |B1 G S j u| ≤ 2 * S.card := by
  have j0 := b.j0
  have N0 : (0:ℝ) < N := lt_of_lt_of_le j0 (by exact_mod_cast hjN)
  have le : ∀ u, |B1 G S j u| ≤ (S.card:ℝ) / N + rdeg G S u / j := by
    intro u
    by_cases hu : u ∈ S
    · have : B1 G S j u = 0 := by
        unfold B1 BC ic
        simp [hu]
      rw [this, abs_zero]; positivity
    have e : B1 G S j u = (S.card:ℝ) / N - rdeg G S u / j := by
      have t : ∀ v, BC G S j u v * ic S v = if v ∈ Sᶜ then (if G.Adj u v then 1 else 0) / (j:ℝ) - 1 / N else 0 := by
        intro v
        unfold BC ic
        by_cases hv : v ∈ S
        · simp [hv]
        · simp [hu, hv, SimpleGraph.adjMatrix_apply]
      unfold B1
      simp only [t]
      rw [sum_ite_mem, univ_inter, sum_sub_distrib, ← sum_div, sum_const, sum_boole, nsmul_eq_mul]
      have d : G.degree u = j := by
        simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using b.reg u
      have c1 : (Sᶜ.filter fun v => G.Adj u v).card + rdeg G S u = j := by
        have nf : G.neighborFinset u = univ.filter fun v => G.Adj u v := SimpleGraph.neighborFinset_eq_filter G
        have e1 : (Sᶜ.filter fun v => G.Adj u v) = (G.neighborFinset u).filter fun v => v ∉ S := by
          ext v; simp [nf, and_comm]
        have e2 : rdeg G S u = ((G.neighborFinset u).filter fun v => v ∈ S).card := by
          unfold rdeg
          congr 1
          ext v; simp [nf, and_comm]
        rw [e1, e2, add_comm, card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, d]
      have c2 : (Sᶜ.card : ℝ) = N - S.card := by
        rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
      have c3 : (((Sᶜ.filter fun v => G.Adj u v).card : ℕ) : ℝ) = j - rdeg G S u := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast c1
      rw [c3, c2]
      field_simp
      ring
    rw [e]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine (sum_le_sum fun u _ => le u).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
    mul_div_cancel₀ _ N0.ne']
  have : (∑ u, (rdeg G S u : ℝ)) / j ≤ S.card := by
    rw [div_le_iff₀ j0, mul_comm]; exact b.sum_rdeg
  linarith

end Mat

/-! ## `PCore` -/

set_option maxHeartbeats 2000000 in
/-- **`PCore` from `LogCore`, `CoefCore`, `ShiftCore`.** -/
theorem pCore_of (Δ : ℕ) (hLog : LogCore Δ) (hShift : ShiftCore Δ) (hCoef : ∀ L, CoefCore L Δ) :
    PCore Δ := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 2000 < tau0 * (L + 1) :=
    ⟨20000000000000000, by norm_num [tau0]⟩
  obtain ⟨c1, c10, hLog⟩ := hLog
  obtain ⟨cs, cs0, c2, c20, hShift⟩ := hShift
  obtain ⟨c3, c30, hCoef⟩ := hCoef L
  have P1' := KZones.one_le_PS Δ
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one P1'
  have E00 := E0_nonneg Δ
  have R00 := R0_nonneg Δ
  set A := A0 Δ with hA
  set B := A2 Δ with hB
  set W := A1 Δ with hW
  have A00 : 0 ≤ A := by rw [hA]; unfold A0; positivity
  have W0 : 0 ≤ W := by rw [hW]; unfold A1; positivity
  have B0 : 0 ≤ B := by
    rw [hB]; unfold A2
    have := mul_nonneg A00 W0
    rw [hA, hW] at this
    have : 0 ≤ 4 * π * KZones.PS Δ ^ 2 * Real.exp (R0 Δ) * R0 Δ := by positivity
    nlinarith
  set e1 : ℝ := 1 / (2 * (KZones.PS Δ * E0 Δ + 1)) with he1
  set e2 : ℝ := cs / (2 * A + 1) with he2
  have e10 : 0 < e1 := by have := mul_nonneg P0 E00; positivity
  have e20 : 0 < e2 := by positivity
  refine ⟨min (min (min c1 c2) c3) (min (min e1 e2) 1),
    lt_min (lt_min (lt_min c10 c20) c30) (lt_min (lt_min e10 e20) one_pos), fun c0 c00 hc => ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := hc
  obtain ⟨CL, NL, hLog⟩ := hLog c0 c00 h1
  obtain ⟨CS, CS0, NS, hShift⟩ := hShift c0 c00 h2
  obtain ⟨CC, CC0, NC, hCoef⟩ := hCoef c0 c00 h3
  obtain ⟨NT, hT⟩ := ev_trunc L Δ hL CL (4 * Δ + 4)
  obtain ⟨Nb, hNb⟩ := bN_large (max (4 * Δ + 4) (2 ^ 200))
  have rb : ∀ᶠ j : ℕ in atTop, 2 * ((j:ℝ) ^ (1 - 6 * rho0)) ≤ j := by
    have ev := ev_le 2 (c := 6 * rho0) (ε := 1) (by norm_num [rho0]) one_pos
    refine (ev.and (eventually_ge_atTop 1)).mono fun j hj => ?_
    have j0 : (0:ℝ) < j := by exact_mod_cast hj.2
    have e : (j:ℝ) ^ (1 - 6 * rho0) = (j:ℝ) ^ (-(6 * rho0)) * j := by
      conv_rhs => arg 2; rw [← Real.rpow_one (j:ℝ)]
      rw [← Real.rpow_add j0]; congr 1; ring
    have := mul_le_mul_of_nonneg_right hj.1 j0.le
    rw [e]; linarith
  obtain ⟨J1, hJ1⟩ := eventually_atTop.1 rb
  obtain ⟨Nr, hNr⟩ := bN_large J1
  set Δr : ℝ := (Δ:ℝ) with hΔr
  have Δ0 : 0 ≤ Δr := Nat.cast_nonneg _
  set H1 : ℝ := 2 * A + 4 * B * Δr with hH1
  have H10 : 0 ≤ H1 := by have := mul_nonneg B0 Δ0; positivity
  set CP : ℝ := 4 * W * Δr + (4 * A * B * Δr + B ^ 2 * Δr) + CS * (H1 + 8 * A ^ 2 + 2 * B ^ 2 * Δr)
    + CS * (2 * A + 8 * A ^ 2) + 2 * CC * Δr + 2 + 6 with hCP
  have n1 : 0 ≤ 4 * W * Δr := by positivity
  have n2 : 0 ≤ 4 * A * B * Δr + B ^ 2 * Δr := by
    have := mul_nonneg (mul_nonneg A00 B0) Δ0
    have := mul_nonneg (sq_nonneg B) Δ0
    linarith
  have n3 : 0 ≤ CS * (H1 + 8 * A ^ 2 + 2 * B ^ 2 * Δr) := by
    refine mul_nonneg CS0 ?_
    have := mul_nonneg (sq_nonneg B) Δ0
    have := sq_nonneg A
    linarith
  have n4 : 0 ≤ CS * (2 * A + 8 * A ^ 2) := mul_nonneg CS0 (by have := sq_nonneg A; linarith)
  have n5 : 0 ≤ 2 * CC * Δr := by positivity
  have CP6 : 6 ≤ CP := by rw [hCP]; linarith
  refine ⟨CP, by linarith, max NL (max NS (max NC (max NT (max Nb Nr)))),
    fun N hN j a hr G hG S hcl => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hNL, hNS, hNC, hNT, hNb', hNr'⟩ := hN
  obtain ⟨N00, haj2, hjB, hr2, -⟩ := hT N hNT j a hr
  have hbj := hr.1
  have hjN : j ≤ N := le_trans hr.2.1 (Nat.sub_le _ _)
  have ha1 := hr.2.2.1
  have haΔ := hr.2.2.2.1
  have hj4 : 4 * Δ + 4 ≤ j := by
    have : ((4 * Δ + 4 : ℕ) : ℝ) ≤ j := by push_cast; exact hjB
    exact_mod_cast this
  have rbj := hJ1 j (by exact_mod_cast hNr N hNr' j hbj)
  have base : Base Δ G S j a :=
    { a1 := ha1
      aΔ := haΔ
      aj := by omega
      Δj := by omega
      reg := (mem_filter.1 hG).2
      r2 := fun v hv => by
        have h1 := hcl.deg v hv
        have : (2:ℝ) * rdeg G S v ≤ j := by linarith
        exact_mod_cast this }
  have j0 := base.j0
  have N0 : (0:ℝ) < N := by exact_mod_cast N00
  refine ⟨Mb G S j, fun u v => ?_, fun u v => ?_, fun u => (base.Mb_row hjN u).trans CP6,
    fun v => (base.Mb_diag hjN v).trans (div_le_div_of_nonneg_right (by linarith) j0.le), fun l hl x hx => ?_⟩
  · unfold Mb
    rw [Kb_symm u v]
    congr 1
    exact sum_congr rfl fun w _ => by rw [Kb_symm u w, Kb_symm w v, mul_comm]
  · exact add_nonneg (Kb_nonneg _ _) (sum_nonneg fun w _ => mul_nonneg (Kb_nonneg _ _) (Kb_nonneg _ _))
  have x1 : |x| ≤ 1 := hx.trans h6
  have hxs : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2 := by
    have q := mul_nonneg P0 E00
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (KZones.PS Δ * E0 Δ + 1))).1 (hx.trans h4)
    have := abs_nonneg x
    nlinarith
  have fam1 : Fam G S j a (dB G S j a l) := Or.inr ⟨l, hl, rfl⟩
  have fam0 : Fam G S j a (d0 S j a) := Or.inl rfl
  set δ : Fin N → ℝ := fun v => dlt G S a j l v with hδ
  have δ0 : ∀ v, 0 ≤ δ v := fun v => by
    simp only [hδ]; unfold dlt; split_ifs <;> positivity
  set n : ℝ := (S.card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have sδ : ∑ v, δ v ≤ 2 * Δr * n := by
    refine (base.sum_dlt hl).trans ?_
    have : (a:ℝ) ≤ Δr := by rw [hΔr]; exact_mod_cast haΔ
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have sδ0 : 0 ≤ ∑ v, δ v := sum_nonneg fun v _ => δ0 v
  set mr : ℂ := mm j a x with hmr
  set m1 := mV S j a x (dB G S j a l) with hm1
  set m0 := mV S j a x (d0 S j a) with hm0
  have em0 : ∀ v, m0 v = mr * (ic S v : ℂ) := by
    intro v
    by_cases hv : v ∈ S
    · rw [hm0]; unfold mV obs ic; simp [hv]
    · have : mV S j a x (d0 S j a) v = mm j a x := by
        unfold mV site psiV obs d0 mm rho psi
        simp only [if_neg hv]
        rfl
      rw [hm0, this, hmr]; simp [ic, hv]
  have mrA : ‖mr‖ ≤ A * |x| := by
    by_cases hall : ∀ v : Fin N, v ∈ S
    · -- no kept vertex: use the bound on the reference measure itself
      have e : mr = mV (∅ : Finset (Fin N)) j a x (d0 ∅ j a) ⟨0, by exact_mod_cast N00⟩ := by
        rw [hmr]; unfold mV site psiV obs d0 mm rho psi
        simp only [notMem_empty, if_false]
        rfl
      have base' : Base Δ G ∅ j a :=
        { a1 := ha1, aΔ := haΔ, aj := by omega, Δj := by omega, reg := (mem_filter.1 hG).2
          r2 := fun v _ => by
            have : rdeg G ∅ v = 0 := by unfold rdeg; simp
            omega }
      rw [e]; exact base'.mean0 x1 hxs _
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      have := base.mean0 x1 hxs v
      rw [← hm0, em0 v] at this
      simpa [ic, hv] using this
  set χ : Fin N → ℂ := fun v => m1 v - m0 v with hχ
  have χb : ∀ v, ‖χ v‖ ≤ B * δ v := fun v => base.mean_diff x1 hxs hl v
  have em1 : ∀ v, m1 v = mr * (ic S v : ℂ) + χ v := fun v => by
    simp only [hχ, em0]; ring
  set h1v : Fin N → ℂ := fun u => ∑ v, (BC G S j u v : ℂ) * m1 v with hh1
  set h0v : Fin N → ℂ := fun u => ∑ v, (BC G S j u v : ℂ) * m0 v with hh0
  have nB : ∀ u v, ‖(BC G S j u v : ℂ)‖ = Kb G S j u v := fun u v => by
    rw [Complex.norm_real, Real.norm_eq_abs]; rfl
  have eB1 : ∀ u, ∑ v, (BC G S j u v : ℂ) * (ic S v : ℂ) = (B1 G S j u : ℂ) := fun u => by
    unfold B1; push_cast; rfl
  have eh0 : ∀ u, h0v u = mr * (B1 G S j u : ℂ) := by
    intro u
    simp only [hh0, em0]
    rw [← eB1, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  set Kχ : Fin N → ℂ := fun u => ∑ v, (BC G S j u v : ℂ) * χ v with hKχ
  have eh1 : ∀ u, h1v u = h0v u + Kχ u := by
    intro u
    simp only [hh1, hh0, hKχ, hχ]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  set Kδ : Fin N → ℝ := fun u => ∑ v, Kb G S j u v * δ v with hKδ
  have Kχb : ∀ u, ‖Kχ u‖ ≤ B * Kδ u := by
    intro u
    refine (norm_sum_le _ _).trans ?_
    rw [hKδ, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [norm_mul, nB, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (χb v) (Kb_nonneg _ _)
  have Kδ0 : ∀ u, 0 ≤ Kδ u := fun u => sum_nonneg fun v _ => mul_nonneg (Kb_nonneg _ _) (δ0 v)
  have sKδ : ∑ u, Kδ u ≤ 2 * ∑ v, δ v := by
    simp only [hKδ]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (δ0 v)
    simp only [Kb_symm _ v]
    exact base.Kb_row hjN v
  -- the quadratic forms
  set q1 : ℝ := ∑ u, ∑ v, δ u * Kb G S j u v * δ v with hq1
  set q2 : ℝ := ∑ u, Kδ u ^ 2 with hq2
  have q10 : 0 ≤ q1 := sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (δ0 u) (Kb_nonneg _ _)) (δ0 v)
  have q20 : 0 ≤ q2 := sum_nonneg fun u _ => sq_nonneg _
  have qM : ∑ u, ∑ v, δ u * Mb G S j u v * δ v = q1 + q2 := by
    have e2 : q2 = ∑ u, ∑ v, δ u * (∑ w, Kb G S j u w * Kb G S j w v) * δ v := by
      have l1 : q2 = ∑ w, ∑ u, ∑ v, (Kb G S j w u * δ u) * (Kb G S j w v * δ v) := by
        rw [hq2]
        refine sum_congr rfl fun w _ => ?_
        rw [sq, hKδ, sum_mul_sum]
      rw [l1, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [Kb_symm w u]; ring
    rw [hq1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by unfold Mb; ring
  -- norms of the shifts
  have B1le := base.B1_le hjN
  have B1s := base.B1_sum hjN
  rw [← hn] at B1s
  have sB12 : ∑ u, |B1 G S j u| ^ 2 ≤ 4 * n := by
    have : ∀ u, |B1 G S j u| ^ 2 ≤ 2 * |B1 G S j u| := fun u => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (B1le u) (abs_nonneg _)
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [← mul_sum]; linarith
  have mr0 := norm_nonneg mr
  have mr1 : ‖mr‖ ≤ A := mrA.trans (mul_le_of_le_one_right A00 x1)
  have nh0 : ∀ u, ‖h0v u‖ = ‖mr‖ * |B1 G S j u| := fun u => by
    rw [eh0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have s0a : ∑ u, ‖h0v u‖ ≤ 2 * A * n := by
    simp only [nh0]
    rw [← mul_sum]
    exact (mul_le_mul mr1 B1s (sum_nonneg fun _ _ => abs_nonneg _) A00).trans_eq (by ring)
  have mr2 : ‖mr‖ ^ 2 ≤ A ^ 2 * |x| := by
    have := pow_le_pow_left₀ mr0 mrA 2
    refine this.trans ?_
    rw [mul_pow, sq |x|]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) x1) (sq_nonneg _)
  have s0b : ∑ u, ‖h0v u‖ ^ 2 ≤ 4 * A ^ 2 * (n * |x|) := by
    simp only [nh0, mul_pow]
    rw [← mul_sum]
    refine (mul_le_mul mr2 sB12 (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  have s1a : ∑ u, ‖h1v u‖ ≤ H1 * n := by
    have : ∀ u, ‖h1v u‖ ≤ ‖h0v u‖ + B * Kδ u := fun u => by
      rw [eh1]; exact (norm_add_le _ _).trans (by have := Kχb u; linarith)
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (sKδ.trans (mul_le_mul_of_nonneg_left sδ zero_le_two)) B0
    rw [hH1]
    nlinarith
  have s1b : ∑ u, ‖h1v u‖ ^ 2 ≤ 8 * A ^ 2 * (n * |x|) + 2 * B ^ 2 * q2 := by
    have : ∀ u, ‖h1v u‖ ^ 2 ≤ 2 * ‖h0v u‖ ^ 2 + 2 * B ^ 2 * Kδ u ^ 2 := fun u => by
      have t : ‖h1v u‖ ≤ ‖h0v u‖ + B * Kδ u := by
        rw [eh1]; exact (norm_add_le _ _).trans (by have := Kχb u; linarith)
      have := pow_le_pow_left₀ (norm_nonneg _) t 2
      nlinarith [sq_nonneg (‖h0v u‖ - B * Kδ u)]
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hq2]
    linarith
  -- the normalisations
  have prodψ : ‖∏ v, psiV S j a x (dB G S j a l) v‖
      ≤ ‖∏ v, psiV S j a x (d0 S j a) v‖ * Real.exp (2 * W * |x| * ∑ v, δ v) := by
    rw [norm_prod, norm_prod, mul_sum, Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    have h0 := base.psi_ge x1 hxs fam0 v
    have d := base.psi_diff x1 hxs hl v
    rw [← hW] at d
    have t := norm_sub_norm_le (psiV S j a x (dB G S j a l) v) (psiV S j a x (d0 S j a) v)
    have e := Real.add_one_le_exp (2 * W * |x| * δ v)
    have q : 0 ≤ W * |x| * δ v := mul_nonneg (mul_nonneg W0 (abs_nonneg _)) (δ0 v)
    have m := mul_le_mul_of_nonneg_right h0 q
    have m2 := mul_le_mul_of_nonneg_left e (norm_nonneg (psiV S j a x (d0 S j a) v))
    simp only [hδ] at q m m2 ⊢
    nlinarith
  -- the quadratic term of the means
  have quadm : ‖(∑ u, ∑ v, (BC G S j u v : ℂ) * m1 u * m1 v)
      - ∑ u, ∑ v, (BC G S j u v : ℂ) * m0 u * m0 v‖ ≤ 4 * A * B * |x| * (∑ v, δ v) + B ^ 2 * q1 := by
    have sw : ∑ u, ∑ v, (BC G S j u v : ℂ) * χ u * m0 v = ∑ u, χ u * h0v u := by
      refine sum_congr rfl fun u _ => ?_
      simp only [hh0, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have sw2 : ∑ u, ∑ v, (BC G S j u v : ℂ) * m0 u * χ v = ∑ u, χ u * h0v u := by
      rw [sum_comm, ← sw]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have : BC G S j v u = BC G S j u v := by
        have := (BC_herm G S j).apply u v
        rwa [star_trivial] at this
      rw [this]; ring
    have e : (∑ u, ∑ v, (BC G S j u v : ℂ) * m1 u * m1 v) - ∑ u, ∑ v, (BC G S j u v : ℂ) * m0 u * m0 v
        = 2 * (∑ u, χ u * h0v u) + ∑ u, ∑ v, (BC G S j u v : ℂ) * χ u * χ v := by
      have pt : ∀ u v, (BC G S j u v : ℂ) * m1 u * m1 v = (BC G S j u v : ℂ) * m0 u * m0 v
          + (BC G S j u v : ℂ) * χ u * m0 v + (BC G S j u v : ℂ) * m0 u * χ v
          + (BC G S j u v : ℂ) * χ u * χ v := fun u v => by
        simp only [hχ]; ring
      simp only [pt, sum_add_distrib]
      rw [sw, sw2]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
      have t : ∀ u, ‖χ u * h0v u‖ ≤ B * δ u * (2 * (A * |x|)) := by
        intro u
        rw [norm_mul, nh0]
        refine mul_le_mul (χb u) ?_ (mul_nonneg mr0 (abs_nonneg _)) (mul_nonneg B0 (δ0 u))
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul mrA (B1le u) (abs_nonneg _) (mul_nonneg A00 (abs_nonneg _))
      have := (norm_sum_le univ fun u => χ u * h0v u).trans (sum_le_sum fun u _ => t u)
      rw [← sum_mul, ← mul_sum] at this
      linarith
    · refine (norm_sum_le _ _).trans ?_
      rw [hq1, mul_sum]
      refine sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [norm_mul, norm_mul, nB]
      have := mul_le_mul (mul_le_mul_of_nonneg_left (χb u) (Kb_nonneg (G := G) (S := S) (j := j) u v))
        (χb v) (norm_nonneg _) (mul_nonneg (Kb_nonneg _ _) (mul_nonneg B0 (δ0 u)))
      refine this.trans_eq (by ring)
  -- the three comparisons of `Hc`
  obtain ⟨sh1, -⟩ := hShift N hNS j a hr G hG S hcl _ fam1 x hx
  obtain ⟨-, sh0⟩ := hShift N hNS j a hr G hG S hcl _ fam0 x hx
  have small0 : ∀ v, ‖h0v v‖ ≤ cs := by
    intro v
    rw [nh0]
    refine (mul_le_mul mrA (B1le v) (abs_nonneg _) (mul_nonneg A00 (abs_nonneg _))).trans ?_
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * A + 1)).1 (hx.trans h5)
    have := abs_nonneg x
    nlinarith
  have E1 := sh1 h1v
  have E3 := sh0 h0v small0
  have E2 : ‖Hc G S j a x (dB G S j a l) 1 0‖ ≤ ‖Hc G S j a x (d0 S j a) 1 0‖
      * Real.exp (CC * (∑ v, δ v) / j + 2 * (1 / (N:ℝ) ^ 4)) := by
    have trunc : ∀ d, Fam G S j a d → ∃ F : ℂ, cexp F = Hc G S j a x d 1 0 ∧
        ‖F - ∑ k ∈ range L, iteratedDeriv (k + 1) (fun t => log (Hc G S j a x d t 0)) 0
          / ((k + 1).factorial : ℂ)‖ ≤ 1 / (N:ℝ) ^ 4 := by
      intro d hd
      obtain ⟨F, hdc, hF0, hF⟩ := hLog N hNL j a hr G hG S hcl d hd x hx
      have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_one]; linarith
      refine ⟨F 1, (hF 1 h1mem).1, ?_⟩
      have t := truncationW L (fun t => Hc G S j a x d t 0) hr2 hdc hF0 hF
      have e := (hT N hNT j a hr).2.2.2.2
      rw [one_div]
      exact t.trans e
    obtain ⟨F1, f1, t1⟩ := trunc _ fam1
    obtain ⟨F0, f0, t0⟩ := trunc _ fam0
    have co := (hCoef N hNC j a hr G hG S hcl x hx).1 l hl
    set S1 := ∑ k ∈ range L, iteratedDeriv (k + 1) (fun t => log (Hc G S j a x (dB G S j a l) t 0)) 0
      / ((k + 1).factorial : ℂ) with hS1
    set S0 := ∑ k ∈ range L, iteratedDeriv (k + 1) (fun t => log (Hc G S j a x (d0 S j a) t 0)) 0
      / ((k + 1).factorial : ℂ) with hS0
    have sd : ‖S1 - S0‖ ≤ CC * (∑ v, δ v) / j := by
      rw [hS1, hS0, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun k _ => le_of_eq ?_) co)
      rw [← sub_div, norm_div, Complex.norm_natCast]
    have re : F1.re ≤ F0.re + (CC * (∑ v, δ v) / j + 2 * (1 / (N:ℝ) ^ 4)) := by
      have a1 := (Complex.re_le_norm _).trans t1
      have a2 := (Complex.re_le_norm _).trans ((norm_sub_rev _ _).le.trans t0)
      have a3 := (Complex.re_le_norm _).trans sd
      rw [sub_re] at a1 a2 a3
      linarith
    rw [← f1, ← f0, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 re
  -- assembly
  have W1 := WS_eq (G := G) (x := x) (dB G S j a l) (base.psi_ne x1 hxs fam1)
  have W00 := WS_eq (G := G) (x := x) (d0 S j a) (base.psi_ne x1 hxs fam0)
  rw [← hm1, ← hh1] at W1
  rw [← hm0, ← hh0] at W00
  set Q1 := ∑ u, ∑ v, (BC G S j u v : ℂ) * m1 u * m1 v with hQ1
  set Q0 := ∑ u, ∑ v, (BC G S j u v : ℂ) * m0 u * m0 v with hQ0
  have eQ : ‖cexp (Q1 / 2)‖ ≤ ‖cexp (Q0 / 2)‖
      * Real.exp ((4 * A * B * |x| * (∑ v, δ v) + B ^ 2 * q1) / 2) := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (Complex.re_le_norm _).trans quadm
    rw [sub_re] at this
    have e2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    rw [e2, e2]
    linarith
  set t1 : ℝ := 2 * W * |x| * ∑ v, δ v with ht1
  set t2 : ℝ := (4 * A * B * |x| * (∑ v, δ v) + B ^ 2 * q1) / 2 with ht2
  set t3 : ℝ := CS * ((∑ v, ‖h1v v‖) / j + ∑ v, ‖h1v v‖ ^ 2) with ht3
  set t4 : ℝ := CC * (∑ v, δ v) / j + 2 * (1 / (N:ℝ) ^ 4) with ht4
  set t5 : ℝ := CS * ((∑ v, ‖h0v v‖) / j + ∑ v, ‖h0v v‖ ^ 2) with ht5
  have chain : ‖WS G S j a (dB G S j a l) 1 x‖
      ≤ ‖WS G S j a (d0 S j a) 1 x‖ * Real.exp (t1 + t2 + t3 + t4 + t5) := by
    have H : ‖Hc G S j a x (dB G S j a l) 1 h1v‖
        ≤ ‖Hc G S j a x (d0 S j a) 1 h0v‖ * Real.exp (t3 + t4 + t5) := by
      refine E1.trans ((mul_le_mul_of_nonneg_right
        (E2.trans (mul_le_mul_of_nonneg_right E3 (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [W1, W00, norm_mul, norm_mul, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul prodψ eQ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) H (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))).trans_eq ?_
    rw [show t1 + t2 + t3 + t4 + t5 = t1 + t2 + (t3 + t4 + t5) by ring,
      Real.exp_add (t1 + t2), Real.exp_add t1]
    ring
  refine chain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  change _ ≤ CP * (n * (1 / (j:ℝ) + |x|) + (∑ u, ∑ v, δ u * Mb G S j u v * δ v) / a + 1 / (N:ℝ) ^ 4)
  rw [qM]
  set P : ℝ := n / j with hP
  set X : ℝ := n * |x| with hX
  set Q : ℝ := (q1 + q2) / a with hQ
  set R : ℝ := 1 / (N:ℝ) ^ 4 with hR
  have P00 : 0 ≤ P := div_nonneg n0 (Nat.cast_nonneg _)
  have X0 : 0 ≤ X := mul_nonneg n0 (abs_nonneg _)
  have Q00 : 0 ≤ Q := div_nonneg (add_nonneg q10 q20) (Nat.cast_nonneg _)
  have R000 : 0 ≤ R := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have a0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have aD : (a:ℝ) ≤ Δr := by rw [hΔr]; exact_mod_cast haΔ
  have qQ : q1 + q2 ≤ Δr * Q := by
    have e : q1 + q2 = a * Q := by rw [hQ, mul_div_cancel₀ _ a0.ne']
    rw [e]; exact mul_le_mul_of_nonneg_right aD Q00
  have q1Q : q1 ≤ Δr * Q := le_trans (by linarith) qQ
  have q2Q : q2 ≤ Δr * Q := le_trans (by linarith) qQ
  have sx : |x| * ∑ v, δ v ≤ 2 * Δr * X := by
    have := mul_le_mul_of_nonneg_left sδ (abs_nonneg x)
    rw [hX]; linarith
  have sj : (∑ v, δ v) / j ≤ 2 * Δr * P := by
    rw [hP, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right sδ j0.le
  have b1 : t1 ≤ (4 * W * Δr) * X := by
    have := mul_le_mul_of_nonneg_left sx (show 0 ≤ 2 * W by positivity)
    rw [ht1]; linarith
  have b2 : t2 ≤ (4 * A * B * Δr) * X + (B ^ 2 * Δr) * Q := by
    have c1 := mul_le_mul_of_nonneg_left sx (show 0 ≤ 2 * A * B by positivity)
    have c2 := mul_le_mul_of_nonneg_left q1Q (sq_nonneg B)
    have c3 : 0 ≤ B ^ 2 * (Δr * Q) := mul_nonneg (sq_nonneg _) (mul_nonneg Δ0 Q00)
    rw [ht2]; linarith
  have b3 : t3 ≤ CS * (H1 * P + 8 * A ^ 2 * X + 2 * B ^ 2 * Δr * Q) := by
    rw [ht3]
    refine mul_le_mul_of_nonneg_left ?_ CS0
    have c1 : (∑ v, ‖h1v v‖) / j ≤ H1 * P := by
      rw [hP, ← mul_div_assoc]; exact div_le_div_of_nonneg_right s1a j0.le
    have c2 := mul_le_mul_of_nonneg_left q2Q (show 0 ≤ 2 * B ^ 2 by positivity)
    linarith
  have b5 : t5 ≤ CS * (2 * A * P + 8 * A ^ 2 * X) := by
    rw [ht5]
    refine mul_le_mul_of_nonneg_left ?_ CS0
    have c1 : (∑ v, ‖h0v v‖) / j ≤ 2 * A * P := by
      rw [hP, ← mul_div_assoc]; exact div_le_div_of_nonneg_right s0a j0.le
    have c2 : 4 * A ^ 2 * X ≤ 8 * A ^ 2 * X := by
      have := mul_nonneg (sq_nonneg A) X0; linarith
    linarith
  have b4 : t4 ≤ (2 * CC * Δr) * P + 2 * R := by
    have := mul_le_mul_of_nonneg_left sj CC0
    rw [ht4, mul_div_assoc]; linarith
  have eR : n * (1 / (j:ℝ) + |x|) = P + X := by rw [hP, hX]; ring
  rw [eR]
  set Y : ℝ := P + X + Q + R with hY
  have PY : P ≤ Y := by linarith
  have XY : X ≤ Y := by linarith
  have QY : Q ≤ Y := by linarith
  have RY : R ≤ Y := by linarith
  have Y0 : 0 ≤ Y := by linarith
  have m : ∀ c z : ℝ, 0 ≤ c → z ≤ Y → c * z ≤ c * Y := fun c z hc h => mul_le_mul_of_nonneg_left h hc
  have d1 := b1.trans (m _ _ n1 XY)
  have d2 : t2 ≤ (4 * A * B * Δr + B ^ 2 * Δr) * Y := by
    have u1 := m (4 * A * B * Δr) X (by positivity) XY
    have u2 := m (B ^ 2 * Δr) Q (mul_nonneg (sq_nonneg _) Δ0) QY
    linarith
  have d3 : t3 ≤ CS * (H1 + 8 * A ^ 2 + 2 * B ^ 2 * Δr) * Y := by
    have u1 := m H1 P H10 PY
    have u2 := m (8 * A ^ 2) X (by positivity) XY
    have u3 := m (2 * B ^ 2 * Δr) Q (mul_nonneg (by positivity) Δ0) QY
    refine b3.trans ?_
    rw [mul_assoc CS]
    exact mul_le_mul_of_nonneg_left (by linarith) CS0
  have d5 : t5 ≤ CS * (2 * A + 8 * A ^ 2) * Y := by
    have u1 := m (2 * A) P (by positivity) PY
    have u2 := m (8 * A ^ 2) X (by positivity) XY
    refine b5.trans ?_
    rw [mul_assoc CS]
    exact mul_le_mul_of_nonneg_left (by linarith) CS0
  have d4 : t4 ≤ (2 * CC * Δr + 2) * Y := by
    have u1 := m (2 * CC * Δr) P n5 PY
    have u2 := m 2 R zero_le_two RY
    linarith
  have total : CP * Y = (4 * W * Δr) * Y + (4 * A * B * Δr + B ^ 2 * Δr) * Y
      + CS * (H1 + 8 * A ^ 2 + 2 * B ^ 2 * Δr) * Y + CS * (2 * A + 8 * A ^ 2) * Y
      + (2 * CC * Δr + 2) * Y + 6 * Y := by
    rw [hCP]; ring
  linarith

end

end BoundedDegree.Local.Core.Price
