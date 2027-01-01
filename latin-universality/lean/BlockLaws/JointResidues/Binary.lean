module

public import BlockLaws.JointResidues.Orbit
public import BlockLaws.JointResidues.Statement

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {η : ℝ}

theorem size_two (v : Sizes 1) : ∑ c, v c = v none + v (some 0) := by
  simp [Colour,Fintype.sum_option]

theorem selected (a : Fin i) (hs : (∑ c, s c) = n) :
    s none + s (some a) ≤ n := by
  rw [← hs,Fintype.sum_option]
  exact Nat.add_le_add_left (single_le_sum (f := fun c => s (some c))
    (fun _ _ => Nat.zero_le _) (mem_univ a)) _

theorem binary_sum (a : Fin i) (hs : (∑ c, s c) = n) :
    (∑ c, binary n a s c) = n := by
  have hh := selected a hs
  rw [size_two]
  simp only [binary]
  omega

theorem binary_interior (a : Fin i) (hs : Boxes.Interior n η s) :
    Residues.Interior n η (binary n a s) := by
  refine ⟨binary_sum a hs.1,?_⟩
  rintro (_|c)
  · apply (hs.2 none).trans
    unfold prob
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_sub_of_add_le (selected a hs.1))) (by positivity)
  · exact hs.2 (some a)

theorem reduce_test (a : Fin i) (X : Paint n i) (x : Fin n) :
    reduce a X x = some 0 ↔ X x = some a := by
  simp [reduce]

theorem reduce_fits (a : Fin i)
    (X : Paint n i) (hx : Fits s X) : Fits (binary n a s) (reduce a X) := by
  have ht : countColour (reduce a X) (some 0) = s (some a) := by
    rw [← congrFun hx (some a)]
    simp only [countColour,reduce_test]
  funext c
  cases c with
  | none =>
    have h₁ := count_sum (reduce a X)
    rw [size_two,ht] at h₁
    rw [binary]
    omega
  | some c =>
    rw [Subsingleton.elim c 0]
    exact ht

theorem reduce_avg (a : Fin i) (hs : (∑ c, s c) = n) (f : Paint n 1 → ℝ) :
    avg (uniform n s) (fun X => f (reduce a X)) = avg (uniform n (binary n a s)) f :=
  pushforward hs (binary_sum a hs) (reduce a) (reduce_fits a) (fun _ _ => rfl) f

theorem free_count (Q : Square n) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Block 1 i j k) : free (incidence Q) X Y Z b =
    Residues.count Q (reduce b.1.2.1 X) (reduce b.1.2.2 Y) (reduce b.2 Z) := by
  unfold free table Residues.count
  simp only [inject,reduce_test]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h (z : Fin n) :
      (if X x = some b.1.2.1 ∧ Y y = some b.1.2.2 ∧ Z z = some b.2
        then incidence Q x y z b.1.1 else 0) =
      if Q x y = z then
        (if X x = some b.1.2.1 ∧ Y y = some b.1.2.2 ∧ Z (Q x y) = some b.2
          then 1 else 0) else 0 := by
    by_cases hz : Q x y = z
    · subst z
      simp [incidence]
    · simp [incidence,hz]
  refine Eq.trans (sum_congr rfl fun z _ => h z) ?_
  simp only [sum_ite_eq,mem_univ,if_true]

theorem mass_test {α : Type} [Fintype α] (p : α → ℝ) (E : α → Prop) :
    mass p E = avg p (fun x => Set.indicator {y | E y} (fun _ => 1) x) := by
  classical
  unfold avg mass
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x <;> simp [hx]

theorem reduce_mass (a : Fin i) (hs : (∑ c, s c) = n) (E : Paint n 1 → Prop) :
    mass (uniform n s) (fun X => E (reduce a X)) = mass (uniform n (binary n a s)) E := by
  classical
  rw [mass_test,mass_test,← reduce_avg a hs]
  apply sum_congr rfl
  intro X _
  by_cases hx : E (reduce a X) <;> simp [hx]

theorem reduce_draw (a : Fin i) (b : Fin j) (c : Fin k)
    (hs : (∑ d, s d) = n) (ht : (∑ d, t d) = n) (hu : (∑ d, u d) = n)
    (E : Paint n 1 → Paint n 1 → Paint n 1 → Prop) :
    draw n s t u (fun X Y Z => E (reduce a X) (reduce b Y) (reduce c Z)) =
    draw n (binary n a s) (binary n b t) (binary n c u) E := by
  unfold draw
  simp_rw [reduce_mass c hu]
  rw [← reduce_avg a hs]
  simp_rw [← reduce_avg b ht]

theorem marginal (Q : Square n) (b : Block 1 i j k) (ℓ : ℕ) (r : ℤ)
    (hs : (∑ d, s d) = n) (ht : (∑ d, t d) = n) (hu : (∑ d, u d) = n) :
    draw n s t u (fun X Y Z => r ≡ free (incidence Q) X Y Z b [ZMOD (ℓ:ℤ)]) =
      Residues.residue Q (binary n b.1.2.1 s) (binary n b.1.2.2 t)
        (binary n b.2 u) ℓ r := by
  rw [Residues.residue,← reduce_draw _ _ _ hs ht hu]
  simp_rw [free_count]

end
end BlockLaws.JointResidues
