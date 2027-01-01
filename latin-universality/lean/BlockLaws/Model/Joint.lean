module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Colours
public import BlockLaws.Model.Target
public import BlockLaws.Model.Pairs
public import BlockLaws.Model.Stitch

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {H C b : ℝ}

def event (A : Array3 n D) (u : Sizes k) (x : Block D i j k → ℤ)
    (a : Pairing n i j) (Z : Paint n k) : Prop :=
  Fits u Z ∧ free A a.1 a.2 Z = x

def reader (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (a : Pairing n i j) :=
  observation (slice A (prob n s) (prob n t) a.1 a.2) (prob n u)

def combined (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) (H C : ℝ) :=
  avg (held A s t H C) fun a => mass (iid (prob n u)) (event A u x a)

def marginProb (n : ℕ) (u : Sizes k) := Profile n (prob n u) u

theorem margin_mass (n : ℕ) (u : Sizes k) :
    mass (iid (prob n u)) (Fits (n := n) u) = marginProb n u := by
  classical
  unfold mass marginProb Profile assignments
  rw [sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hz : Fits u Z <;> simp [hz]

theorem margin_mul (hn : 0 < n) (hu : Valid n u) (S : Paint n k → Prop) :
    marginProb n u * mass (uniform n u) S =
      mass (iid (prob n u)) (fun Z => Fits u Z ∧ S Z) := by
  classical
  unfold marginProb mass
  rw [mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : S Z
  · simp [h,profile_uniform hu hn]
  · simp [h]

theorem joint_identity (hn : 0 < n) (hu : Valid n u) (A : Array3 n D)
    (s : Sizes i) (t : Sizes j) (x : Block D i j k → ℤ) :
    marginProb n u * point A s t u x =
      avg (first n s t) fun a => mass (iid (prob n u)) (event A u x a) := by
  rw [first_avg,point,draw]
  unfold event
  simp_rw [← Exposure.mul_avg, margin_mul hn hu]

theorem mass_unit {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p) (S : α → Prop) :
    0 ≤ mass p S ∧ mass p S ≤ 1 := by
  classical
  unfold mass
  constructor
  · refine sum_nonneg fun x _ => ?_
    split
    · exact hp.1 x
    · exact le_rfl
  · refine (sum_le_sum (g:=p) ?_).trans_eq hp.2
    intro x _
    split
    · exact le_rfl
    · exact hp.1 x

/-- Returning the omitted first colours has a uniform additive cost. -/
theorem restore (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A : Array3 n D) (x : Block D i j k → ℤ) (H C : ℝ) :
    0 ≤ marginProb n u * point A s t u x - combined A s t u x H C ∧
    marginProb n u * point A s t u x - combined A s t u x H C ≤ lost A s t H C := by
  rw [joint_identity hn hu, combined,avg,avg,← sum_sub_distrib,lost,← (first_law hn hs ht).2,
    ← sum_sub_distrib]
  simp_rw [← sub_mul]
  have hw (a : Pairing n i j) : 0 ≤ first n s t a - held A s t H C a :=
    sub_nonneg.mpr (held_le hn hs ht a).2
  have hm := (hu.law hn).samples (α := Fin n)
  exact ⟨sum_nonneg fun a _ => mul_nonneg (hw a) (mass_unit hm _).1,
    sum_le_sum fun a _ => mul_le_of_le_one_right (hw a) (mass_unit hm _).2⟩

theorem reader_test (hn : 0 < n) (hu : Valid n u) (h : Lines A l)
    (x : Block D i j k → ℤ) (a : Pairing n i j) (ha : held A s t H C a ≠ 0)
    (Z : Paint n k) :
    Detects (total (reader A s t u a) Z - rawTarget n l s t u x) (event A u x a Z) :=
  joint_test hu hn h (has_held ha).1 (has_held ha).2.1 x Z

end
end BlockLaws.Model
