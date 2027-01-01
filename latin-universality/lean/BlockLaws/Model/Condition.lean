module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Mode

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i}

def price (n i : ℕ) : ℝ := ((n : ℝ) + 1) ^ (i + 1)

theorem price_one (n i : ℕ) : 1 ≤ price n i :=
  one_le_pow₀ (by simp)

theorem price_pos (n i : ℕ) : 0 < price n i :=
  zero_lt_one.trans_le (price_one n i)

theorem profile_sum (p : Colour i → ℝ) (hp : IsLaw p) :
    (∑ v ∈ univ.image (countColour (n := n) (i := i)), Profile n p v) = 1 := by
  rw [← (hp.samples (α := Fin n)).2]
  unfold Profile assignments Fits
  exact sum_fiberwise_of_maps_to (g := countColour) (fun X h => mem_image.mpr ⟨X,h,rfl⟩) _

theorem profile_count (n i : ℕ) :
    ((univ.image (countColour (n := n) (i := i))).card : ℝ) ≤ price n i := by
  let f : Paint n i → (Colour i → Fin (n+1)) :=
    fun X a => ⟨countColour X a, Nat.lt_succ_of_le (count_le X a)⟩
  let g : (Colour i → Fin (n+1)) → Sizes i := fun s a => (s a).val
  have hh : univ.image (countColour (n := n) (i := i)) ⊆ univ.image g := by
    intro v hv
    obtain ⟨X,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨f X,mem_univ _,rfl⟩
  have h := (card_le_card hh).trans (card_image_le (s := univ) (f := g))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have hu : Fintype.card (Colour i) = i+1 := by simp [Colour, Fintype.card_option]
  rw [hu] at h
  unfold price
  exact_mod_cast h

theorem profile_lower (hs : Valid n s) (hn : 0 < n) :
    1 ≤ price n i * Profile n (prob n s) s := by
  let V := univ.image (countColour (n := n) (i := i))
  have hp := hs.law hn
  calc
    _ = ∑ v ∈ V, Profile n (prob n s) v := (profile_sum _ hp).symm
    _ ≤ ∑ _v ∈ V, Profile n (prob n s) s := by
      refine sum_le_sum ?_
      intro v hv
      obtain ⟨X,_,rfl⟩ := mem_image.mp hv
      exact modal hs hn _ (count_sum _)
    _ = V.card * Profile n (prob n s) s := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (profile_count n i) (profile_nonneg hp)

theorem profile_pos (hs : Valid n s) (hn : 0 < n) :
    0 < Profile n (prob n s) s :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (profile_lower hs hn)) (price_pos n i).le

theorem profile_formula (hs : Valid n s) :
    Profile n (prob n s) s =
      (assignments n s).card * ∏ a, prob n s a ^ s a := by
  unfold Profile
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hx => hs.weight_eq (mem_assignments.mp hx)

theorem assignments_pos (hs : Valid n s) (hn : 0 < n) :
    0 < (assignments n s).card := by
  have h := profile_pos hs hn
  rw [profile_formula hs] at h
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0] at h
  simp at h

theorem uniform_law (hs : Valid n s) (hn : 0 < n) : IsLaw (uniform n s) := by
  constructor
  · intro X
    unfold uniform
    split <;> positivity
  · unfold uniform
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((assignments n s).card : ℝ) * (1 / (assignments n s).card) = 1
    have hc := assignments_pos hs hn
    rw [one_div,mul_inv_cancel₀ (by positivity)]

theorem profile_uniform (hs : Valid n s) (hn : 0 < n) (X : Paint n i) :
    Profile n (prob n s) s * uniform n s X =
      if Fits s X then iid (prob n s) X else 0 := by
  unfold uniform
  split
  next hx =>
    rw [profile_formula hs, hs.weight_eq hx]
    have hc := assignments_pos hs hn
    have hc' : (0 : ℝ) < (assignments n s).card := by exact_mod_cast hc
    field_simp
  · rw [mul_zero]

theorem uniform_le (hs : Valid n s) (hn : 0 < n) (X : Paint n i) :
    uniform n s X ≤ price n i * iid (prob n s) X := by
  calc
    _ ≤ (price n i * Profile n (prob n s) s) * uniform n s X :=
      le_mul_of_one_le_left ((uniform_law hs hn).1 X) (profile_lower hs hn)
    _ ≤ _ := by
      rw [mul_assoc,profile_uniform hs hn]
      apply mul_le_mul_of_nonneg_left _ (price_pos n i).le
      split
      · exact le_rfl
      · exact (hs.law hn).samples.1 X

theorem mask_uniform (s : Sizes i) (X : Paint n i) (hx : ¬ Fits s X) :
    uniform n s X = 0 := by simp [uniform,hx]


end
end BlockLaws.Model
