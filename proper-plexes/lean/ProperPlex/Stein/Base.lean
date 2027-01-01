module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}

/-- A finite collection of real statistics and a probability law.
No Gaussian assumption is made. -/
structure Box (Ω J : Type) where
  S : Finset Ω
  μ : Ω → ℝ
  pos : ∀ ω ∈ S, 0 ≤ μ ω
  total : ∑ ω ∈ S, μ ω = 1
  X : J → Ω → ℝ
  A : J → ℝ
  σ : J → J → ℝ

namespace Box

variable (B : Box Ω J)

def F (ω : Ω) : ℝ := ∑ a, B.A a * (B.X a ω)^3

def D (a : J) (ω : Ω) : ℝ := ∑ b, (3 * B.A b * B.σ a b) * (B.X b ω)^2

def char (x : ℝ) : ℂ := Complex.exp (x * I)

def E (g : Ω → ℂ) : ℂ := ∑ ω ∈ B.S, (B.μ ω : ℂ) * g ω

def T (t : ℝ) (g : Ω → ℝ) : ℂ := B.E fun ω => g ω * char (t * B.F ω)

theorem norm_char (x : ℝ) : ‖char x‖ = 1 := by
  simp [char,Complex.norm_exp]

@[simp] theorem char_zero : char 0 = 1 := by simp [char]

theorem char_add (x y : ℝ) : char (x+y) = char x * char y := by
  simp [char,add_mul,Complex.exp_add]

theorem E_bound {g : Ω → ℂ} {M : ℝ} (h : ∀ ω ∈ B.S, ‖g ω‖ ≤ M) :
    ‖B.E g‖ ≤ M := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ ω ∈ B.S, B.μ ω * M := by
      apply sum_le_sum
      intro ω hω
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (B.pos ω hω)]
      exact mul_le_mul_of_nonneg_left (h ω hω) (B.pos ω hω)
    _ = _ := by rw [← sum_mul,B.total,one_mul]

theorem T_bound (t : ℝ) {g : Ω → ℝ} {M : ℝ} (h : ∀ ω ∈ B.S, |g ω| ≤ M) :
    ‖B.T t g‖ ≤ M := by
  apply B.E_bound
  intro ω hω
  rw [norm_mul, norm_char,mul_one,Complex.norm_real, Real.norm_eq_abs]
  exact h ω hω

@[simp] theorem T_zero (t : ℝ) : B.T t 0 = 0 := by simp [T,E]

@[simp] theorem T_one : B.T 0 1 = 1 := by
  simp [T,E,← Complex.ofReal_sum,B.total]

theorem T_add (t : ℝ) (g h : Ω → ℝ) : B.T t (g+h) = B.T t g + B.T t h := by
  simp [T,E,add_mul,mul_add,sum_add_distrib]

theorem T_scale (t c : ℝ) (g : Ω → ℝ) :
    B.T t (c • g) = (c : ℂ) * B.T t g := by
  simp only [T,E,Pi.smul_apply,smul_eq_mul,ofReal_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem T_sum {ι : Type} (t : ℝ) (s : Finset ι) (g : ι → Ω → ℝ) :
    B.T t (∑ i ∈ s, g i) = ∑ i ∈ s, B.T t (g i) := by
  simp only [T,E,Finset.sum_apply,ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

theorem T_const (t c : ℝ) : B.T t (fun _ => c) = (c : ℂ) * B.T t 1 := by
  simpa [show c • (1 : Ω → ℝ) = fun _ => c by ext; simp] using B.T_scale t c 1

end Box

structure Bounds (B : Box Ω J) (L u v : ℝ) : Prop where
  large : 1 ≤ L
  small : 0 ≤ u
  scale : u ≤ 1
  low : 0 ≤ v
  compare : v ≤ u^2
  xs : ∀ a ω, ω ∈ B.S → |B.X a ω| ≤ u
  coeff : ∀ a, |B.A a| ≤ 1
  entry : ∀ a b, |B.σ a b| ≤ v
  row : ∀ a, ∑ b, |B.σ a b| ≤ L
  symm : ∀ a b, B.σ a b = B.σ b a

variable {B : Box Ω J}

theorem Bounds.nonneg (h : Bounds B L u v) : 0 ≤ L := zero_le_one.trans h.large

def IBP (B : Box Ω J) (t : ℝ) (a : J) (g g' : Ω → ℝ) (err : ℝ) : Prop :=
  ‖B.T t (B.X a * g) - B.T t g' - t * I * B.T t (g * B.D a)‖ ≤ err

structure Relations (B : Box Ω J) (u t : ℝ) : Prop where
  zero : ∀ a, IBP B t a 1 0 (u^3)
  one : ∀ a b, IBP B t a (B.X b) (fun _ => B.σ a b) (u^4)
  two : ∀ a, IBP B t a (B.X a ^ 2) ((2 * B.σ a a) • B.X a) (u^5)
  three : ∀ a b, IBP B t a (B.X a * B.X b ^ 2)
    (B.σ a a • B.X b ^ 2 + (2 * B.σ a b) • (B.X a * B.X b)) (u^6)

end

end ProperPlex.Stein
