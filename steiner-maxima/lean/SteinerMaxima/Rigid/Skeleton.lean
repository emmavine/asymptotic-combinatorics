module

public import SteinerMaxima.Input
public import PerfectCovers.Labels.Statement

@[expose] public section

/-! Reduction of quantitative reconstruction to phase, group and incidence estimates. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Column (n : ℕ) := Fin n → ℂ

def UnitCol {n : ℕ} (f : Column n) : Prop := ∀ i, ‖f i‖ = 1

def dotSum {n : ℕ} (f g : Column n) : ℂ := ∑ i, f i * conj (g i)

def Away {n : ℕ} (f g : Column n) : Prop := ‖dotSum f g‖^2 ≤ (n:ℝ)/10000

def Near {n : ℕ} (δ : ℝ) (f g : Column n) : Prop := Block f g (10000*δ)

structure Scale (d n : ℕ) (δ : ℝ) : Prop where
  dim : d = 3 ∨ d = 4
  size : 100000000 ≤ n
  pos : 0 < δ
  small : δ ≤ 1/100000000000000

variable {d n : ℕ} {δ : ℝ}

theorem Scale.dn (h : Scale d n δ) : d ≤ n := by
  have := h.size
  rcases h.dim with rfl|rfl <;> omega

theorem Scale.npos (h : Scale d n δ) : 0 < (n : ℝ) := by
  have := h.size
  exact_mod_cast (show 0 < n by omega)

theorem Scale.big (h : Scale d n δ) : 100000000 ≤ (n : ℝ) := by
  exact_mod_cast h.size

def Sound (d : ℕ) (E : System n) (M : ℝ) (f : Column n) : Prop :=
  UnitCol f ∧ (n:ℝ)*phaseError d E f ≤ M

structure Packet (d : ℕ) (E : System n) (δ : ℝ)
    {H : Type} [Fintype H] [AddCommGroup H] (s : H → Column n) : Prop where
  many : 99*(n:ℝ) ≤ 100*(Fintype.card H:ℝ)
  few : 100*(Fintype.card H:ℝ) ≤ 101*(n:ℝ)
  sound : ∀ i, Sound d E (4*δ) (s i)
  sep : ∀ i j, i ≠ j → Away (s i) (s j)
  approx : ∀ i j, Block (s (i+j)) (s i * s j) (40000*δ)

variable {G : Type} [AddCommGroup G]

def repeated (a : Fin n → G) :=
  univ.filter fun i => ∃ j, j ≠ i ∧ a j = a i

def errors (E : System n) (a : Fin n → G) (C : G) :=
  E.filter fun B => ∑ i ∈ B, a i ≠ C

structure Labels (d : ℕ) (E : System n) (δ : ℝ)
    [Fintype G] (a : Fin n → G) (C : G) : Prop where
  few : 100*Fintype.card G ≤ 101*n
  rare : 10*(repeated a).card ≤ n
  bad : ((errors E a C).card : ℝ) ≤ 100000000*δ*(n:ℝ)^(d-2)

/-- A large correlation forces the two columns to differ almost by a scalar. -/
def Dichotomy : Prop :=
  ∀ {d n : ℕ} {δ : ℝ}, Scale d n δ → ∀ {E : System n}, IsDesign d E →
    ∀ f g, UnitCol f → UnitCol g →
    (n:ℝ)*phaseError d E (fun i => f i * conj (g i)) ≤ 100*δ →
    Away f g ∨ Near δ f g

def Assemble : Prop :=
  ∀ {d n : ℕ} {δ : ℝ}, Scale d n δ → ∀ {E : System n}, IsDesign d E →
    ∀ {S}, Phases d E δ S →
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H) (s : H → Column n), Packet d E δ s

def Identify : Prop :=
  ∀ {d n : ℕ} {δ : ℝ}, Scale d n δ → ∀ {E : System n}, IsDesign d E →
    ∀ {H : Type} [Fintype H] [AddCommGroup H] {s : H → Column n}, Packet d E δ s →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Fin n → G) (C : G),
      Labels d E δ a C

def Classify : Prop :=
  ∀ {d n p r : ℕ} {o : Bool} {δ : ℝ}, Scale d n δ → Family d p r n o →
    ∀ {E : System n}, IsDesign d E →
    ∀ {G : Type} [AddCommGroup G] [Fintype G] {a : Fin n → G} {C : G},
      Labels d E δ a C →
      ∃ F : System n, Model d p r o F ∧ (E \ F).card ≤ (errors E a C).card

theorem sufficient (split : Dichotomy) (group : Dichotomy → Assemble)
    (labels : Identify) (geometry : Classify) : Reconstruction := by
  intro η hη
  let δ := min (1/100000000000000) (η/100000000)
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,100000000,?_⟩
  intro m hm b p r o hf E hE S hS
  have hd : b = 3 ∨ b = 4 := by
    rcases hf with h|h|h
    · exact .inl h.1
    · exact .inl h.1
    · exact .inr h.1
  have h : Scale b m δ := ⟨hd,hm,hp,min_le_left _ _⟩
  obtain ⟨H,hF,hH,s,hs⟩ := group split h hE hS
  obtain ⟨A,hA,hT,a,C,ha⟩ := labels h hE hs
  obtain ⟨F,hf',he⟩ := geometry h hf hE ha
  refine ⟨F,hf',(Nat.cast_le.mpr he).trans (ha.bad.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (by linarith only [show δ ≤ η/100000000 from min_le_right _ _]) (by positivity)

end

end SteinerMaxima.Rigid
