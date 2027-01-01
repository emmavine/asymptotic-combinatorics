module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Colours
public import BlockLaws.Model.Target

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {H C b : ℝ}

abbrev Pairing (n i j : ℕ) := Paint n i × Paint n j

def first (n : ℕ) (s : Sizes i) (t : Sizes j) (a : Pairing n i j) : ℝ :=
  uniform n s a.1 * uniform n t a.2

def stable (A : Array3 n D) (s : Sizes i) (t : Sizes j) (H C : ℝ)
    (a : Pairing n i j) : Prop :=
  Good A (prob n s) (prob n t) H C a.1 a.2

def held (A : Array3 n D) (s : Sizes i) (t : Sizes j) (H C : ℝ)
    (a : Pairing n i j) : ℝ := by
  classical
  exact if stable A s t H C a then first n s t a else 0

def lost (A : Array3 n D) (s : Sizes i) (t : Sizes j) (H C : ℝ) : ℝ :=
  1 - ∑ a, held A s t H C a

theorem first_law (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) :
    IsLaw (first n s t) := by
  have hp := uniform_law hs hn
  have hq := uniform_law ht hn
  refine ⟨fun a => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [first,← mul_sum,hq.2,mul_one,hp.2]

theorem first_avg (n : ℕ) (s : Sizes i) (t : Sizes j) (f : Pairing n i j → ℝ) :
    avg (first n s t) f =
      avg (uniform n s) fun X => avg (uniform n t) fun Y => f (X,Y) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [avg,first,mul_sum,mul_assoc]

theorem held_le (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (a : Pairing n i j) :
    0 ≤ held A s t H C a ∧ held A s t H C a ≤ first n s t a := by
  classical
  have h := (first_law hn hs ht).1 a
  unfold held
  split <;> simp [h]

theorem held_sum (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) :
    ∑ a, held A s t H C a ≤ 1 :=
  (sum_le_sum fun a _ => (held_le hn hs ht a).2).trans_eq (first_law hn hs ht).2

theorem has_held {a : Pairing n i j} (ha : held A s t H C a ≠ 0) :
    Fits s a.1 ∧ Fits t a.2 ∧ Good A (prob n s) (prob n t) H C a.1 a.2 := by
  classical
  unfold held at ha
  split at ha
  next hg =>
    unfold first at ha
    refine ⟨?_,?_,hg⟩
    · by_contra hx
      exact ha (by rw [mask_uniform _ _ hx,zero_mul])
    · by_contra hy
      exact ha (by rw [mask_uniform _ _ hy,mul_zero])
  · contradiction

theorem first_lost (hn : 0 < n) (hs : Valid n s) (ht : Valid n t)
    (A : Array3 n D) (H C : ℝ) :
    lost A s t H C = avg (uniform n s) fun X =>
      mass (uniform n t) fun Y => ¬ Good A (prob n s) (prob n t) H C X Y := by
  classical
  unfold lost
  rw [← (first_law hn hs ht).2,← sum_sub_distrib,Fintype.sum_prod_type]
  unfold mass avg
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  by_cases hg : Good A (prob n s) (prob n t) H C X Y <;> simp [held,first,stable,hg]

theorem lost_le (hn : 0 < n) (hs : Valid n s) (ht : Valid n t)
    (A : Array3 n D) (H C : ℝ) :
    lost A s t H C ≤ price n i * price n j * avg (iid (prob n s)) fun X =>
      mass (iid (prob n t)) fun Y => ¬ Good A (prob n s) (prob n t) H C X Y := by
  classical
  rw [first_lost hn hs ht]
  unfold avg mass
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun Y _ => ?_
  by_cases hg : Good A (prob n s) (prob n t) H C X Y
  · simp [hg]
  · simp only [if_pos hg]
    calc
      _ ≤ price n i * iid (prob n s) X * (price n j * iid (prob n t) Y) :=
        mul_le_mul (uniform_le hs hn X) (uniform_le ht hn Y)
          ((uniform_law ht hn).1 Y) (mul_nonneg (price_pos _ _).le ((hs.law hn).samples.1 X))
      _ = _ := by ring

end
end BlockLaws.Model
