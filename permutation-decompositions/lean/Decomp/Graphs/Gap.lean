module

public import Mathlib
public import Decomp.Host
public import Decomp.Graphs.Action

@[expose] public section

/-!
# The gap of the generalized Johnson graphs

For `1 ≤ s ≤ k` and `k + s < v`, the block of the walk on `J(v,k,s)` has a gap of at least `1 / (8 k²)`. Two subsets which
differ by one exchange have a common neighbour, two subsets differ by at most `k` exchanges, and the averages over the symmetric
group replace the canonical paths.
-/

namespace Decomp.Graphs

open Finset Realization

variable {v k s : ℕ}

lemma walk_johnson (hs : 1 ≤ s) (d : ℕ) (X Y : Subsets v k) :
    walkMatrix (johnson v k s) d X Y = if dis X Y = s then (d : ℝ)⁻¹ else 0 := by
  classical
  rw [walkMatrix]
  simp only [johnson_adj hs]

lemma degree_pos (hsk : s ≤ k) (hsv : k + s ≤ v) : 0 < johnsonDegree v k s :=
  Nat.mul_pos (Nat.choose_pos hsk) (Nat.choose_pos (by omega))

lemma walk_row (hs : 1 ≤ s) (hd : 0 < johnsonDegree v k s) (X : Subsets v k) :
    ∑ Y, walkMatrix (johnson v k s) (johnsonDegree v k s) X Y = 1 := by
  simp only [walk_johnson hs]
  rw [← sum_filter, sum_const, card_dis, nsmul_eq_mul, johnsonDegree]
  exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')

lemma walk_symm (hs : 1 ≤ s) (d : ℕ) (X Y : Subsets v k) :
    walkMatrix (johnson v k s) d X Y = walkMatrix (johnson v k s) d Y X := by
  rw [walk_johnson hs, walk_johnson hs, dis_comm]

lemma walk_col (hs : 1 ≤ s) (hd : 0 < johnsonDegree v k s) (Y : Subsets v k) :
    ∑ X, walkMatrix (johnson v k s) (johnsonDegree v k s) X Y = 1 := by
  simp only [fun X => walk_symm hs (johnsonDegree v k s) X Y]
  exact walk_row hs hd Y

lemma walk_nonneg (G : SimpleGraph (Subsets v k)) (d : ℕ) (X Y : Subsets v k) : 0 ≤ walkMatrix G d X Y := by
  classical
  rw [walkMatrix]
  split_ifs <;> positivity

/-! ## Exchanges -/

/-- Two subsets which differ by one exchange have a common neighbour in `J(v,k,s)`. -/
lemma exists_common (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + s < v) {X X' : Subsets v k} (h : dis X X' = 1) :
    ∃ Y, dis X Y = s ∧ dis X' Y = s := by
  have h1 := dis_add_inter X X'
  have h2 := card_union_add_card_inter X.1 X'.1
  rw [X.2, X'.2] at h2
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (show k - s ≤ (X.1 ∩ X'.1).card by omega)
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show s ≤ ((X.1 ∪ X'.1)ᶜ).card by
    rw [card_compl, Fintype.card_fin]; omega)
  have hBX : ∀ a ∈ B, a ∉ X.1 ∧ a ∉ X'.1 := fun a ha => by
    have := mem_compl.1 (hB ha)
    rw [mem_union] at this
    tauto
  have hd : Disjoint C B := disjoint_left.2 fun a ha hb => (hBX a hb).1 (mem_inter.1 (hC ha)).1
  refine ⟨⟨C ∪ B, by rw [card_union_of_disjoint hd]; omega⟩, ?_, ?_⟩
  · have e : X.1 ∩ (C ∪ B) = C := by
      ext a
      have h3 := hBX a
      have h4 : a ∈ C → _ := fun h => mem_inter.1 (hC h)
      simp only [mem_inter, mem_union]
      tauto
    have h5 := dis_add_inter X ⟨C ∪ B, by rw [card_union_of_disjoint hd]; omega⟩
    simp only [e] at h5
    omega
  · have e : X'.1 ∩ (C ∪ B) = C := by
      ext a
      have h3 := hBX a
      have h4 : a ∈ C → _ := fun h => mem_inter.1 (hC h)
      simp only [mem_inter, mem_union]
      tauto
    have h5 := dis_add_inter X' ⟨C ∪ B, by rw [card_union_of_disjoint hd]; omega⟩
    simp only [e] at h5
    omega

/-- One exchange reduces the distance by one. -/
lemma exists_exchange {i : ℕ} {X X' : Subsets v k} (h : dis X X' = i + 1) : ∃ Z, dis X Z = i ∧ dis Z X' = 1 := by
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (X.1 \ X'.1).card by change 0 < dis X X'; omega)
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (X'.1 \ X.1).card by change 0 < dis X' X; rw [dis_comm]; omega)
  rw [mem_sdiff] at ha hb
  have hab : a ∉ X'.1.erase b := fun h => ha.2 (mem_of_mem_erase h)
  refine ⟨⟨insert a (X'.1.erase b), ?_⟩, ?_, ?_⟩
  · rw [card_insert_of_notMem hab, card_erase_of_mem hb.1, X'.2]
    have := card_pos.2 ⟨b, hb.1⟩
    rw [X'.2] at this
    omega
  · have e : X.1 \ insert a (X'.1.erase b) = (X.1 \ X'.1).erase a := by
      ext c
      simp only [mem_sdiff, mem_insert, mem_erase]
      have : c = b → c ∉ X.1 := by rintro rfl; exact hb.2
      tauto
    rw [dis, e, card_erase_of_mem (mem_sdiff.2 ha)]
    change dis X X' - 1 = i
    omega
  · have e : insert a (X'.1.erase b) \ X'.1 = {a} := by
      ext c
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      have : c = a → c ∉ X'.1 := by rintro rfl; exact ha.2
      tauto
    rw [dis, e, card_singleton]

/-! ## The averages of the squared differences -/

/-- The energy of the block. -/
noncomputable def energy (s : ℕ) (f g : Subsets v k → ℝ) : ℝ :=
  ∑ x, ∑ y, walkMatrix (johnson v k s) (johnsonDegree v k s) x y * (f x - g y) ^ 2

lemma energy_nonneg (f g : Subsets v k → ℝ) : 0 ≤ energy s f g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (walk_nonneg _ _ _ _) (sq_nonneg _)

/-- The average over an edge is the energy. -/
lemma sum_edge (hs : 1 ≤ s) (hd : 0 < johnsonDegree v k s) (f g : Subsets v k → ℝ) {X Y : Subsets v k} (h : dis X Y = s) :
    (v.choose k : ℝ) * ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - g (act σ Y)) ^ 2 = v.factorial * energy s f g := by
  have h1 := sum_act (fun x y => (f x - g y) ^ 2) X Y
  rw [h] at h1
  change ((v.choose k * johnsonDegree v k s : ℕ) : ℝ) * _ = _ at h1
  have hd' : (johnsonDegree v k s : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (∑ x : Subsets v k, ∑ y : Subsets v k, if dis x y = s then (f x - g y) ^ 2 else 0) =
      johnsonDegree v k s * energy s f g := by
    rw [energy, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [walk_johnson hs]
    split_ifs
    · rw [← mul_assoc, mul_inv_cancel₀ hd', one_mul]
    · simp
  rw [h2] at h1
  push_cast at h1
  refine mul_left_cancel₀ hd' ?_
  linear_combination h1

lemma sum_exchange (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + s < v) (f g : Subsets v k → ℝ) {X X' : Subsets v k}
    (h : dis X X' = 1) :
    (v.choose k : ℝ) * ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ X')) ^ 2 ≤ 4 * (v.factorial * energy s f g) := by
  obtain ⟨Y, h1, h2⟩ := exists_common hs hsk hv h
  have hd := degree_pos hsk hv.le
  have h3 := sum_edge hs hd f g h1
  have h4 := sum_edge hs hd f g h2
  have h5 : ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ X')) ^ 2 ≤
      2 * ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - g (act σ Y)) ^ 2 +
        2 * ∑ σ : Equiv.Perm (Fin v), (f (act σ X') - g (act σ Y)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    nlinarith [sq_nonneg (f (act σ X) - g (act σ Y) + (f (act σ X') - g (act σ Y)))]
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (v.choose k))
  linarith

lemma sum_dis (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + s < v) (f g : Subsets v k → ℝ) (i : ℕ) :
    ∀ X X' : Subsets v k, dis X X' = i →
    (v.choose k : ℝ) * ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ X')) ^ 2 ≤
      (i : ℝ) ^ 2 * (4 * (v.factorial * energy s f g)) := by
  induction i with
  | zero =>
    intro X X' h
    rw [dis_eq_zero.1 h]
    simp
  | succ i ih =>
    intro X X' h
    obtain ⟨Z, h1, h2⟩ := exists_exchange h
    have h3 := ih X Z h1
    have h4 := sum_exchange hs hsk hv f g h2
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [dis_eq_zero.1 h1]
      simpa using h4
    have hi : (0 : ℝ) < i := by exact_mod_cast hi
    have h5 : ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ X')) ^ 2 ≤
        (1 + (i : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ Z)) ^ 2 +
          (1 + i) * ∑ σ : Equiv.Perm (Fin v), (f (act σ Z) - f (act σ X')) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun σ _ => ?_
      set a := f (act σ X) - f (act σ Z)
      set b := f (act σ Z) - f (act σ X')
      have e : f (act σ X) - f (act σ X') = a + b := by ring
      have e' : (1 + (i : ℝ)⁻¹) * a ^ 2 + (1 + i) * b ^ 2 - (a + b) ^ 2 = (i : ℝ)⁻¹ * (a - i * b) ^ 2 := by
        field_simp
        ring
      have := mul_nonneg (inv_nonneg.2 hi.le) (sq_nonneg (a - i * b))
      rw [e]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (v.choose k))
    have h7 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + (i : ℝ)⁻¹ by positivity)
    have h8 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + (i : ℝ) by positivity)
    have e : (((i + 1 : ℕ) : ℝ)) ^ 2 * (4 * (v.factorial * energy s f g)) =
        (1 + (i : ℝ)⁻¹) * ((i : ℝ) ^ 2 * (4 * (v.factorial * energy s f g))) +
          (1 + i) * (4 * (v.factorial * energy s f g)) := by
      push_cast
      field_simp
      ring
    rw [e]
    linarith

/-! ## The gap -/

/-- The sum of the squared differences over all pairs. -/
lemma sum_pairs (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + s < v) (f g : Subsets v k → ℝ) :
    ∑ x, ∑ x', (f x - f x') ^ 2 ≤ v.choose k * (4 * k ^ 2 * energy s f g) := by
  have hN : 0 < v.choose k := Nat.choose_pos (by omega)
  rw [← card_subsets] at hN
  obtain ⟨X⟩ := Fintype.card_pos_iff.1 hN
  rw [card_subsets] at hN
  have hN' : (0 : ℝ) < v.choose k := by exact_mod_cast hN
  have hF : (0 : ℝ) < v.factorial := by exact_mod_cast v.factorial_pos
  have hE := energy_nonneg (s := s) f g
  have h1 : (v.choose k : ℝ) * ∑ x' : Subsets v k, ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ x')) ^ 2 ≤
      v.choose k * ((k : ℝ) ^ 2 * (4 * (v.factorial * energy s f g))) := by
    have e : (v.choose k : ℝ) * ((k : ℝ) ^ 2 * (4 * (v.factorial * energy s f g))) =
        ∑ _x' : Subsets v k, (k : ℝ) ^ 2 * (4 * (v.factorial * energy s f g)) := by
      rw [sum_const, card_univ, card_subsets, nsmul_eq_mul]
    rw [mul_sum, e]
    refine sum_le_sum fun x' _ => (sum_dis hs hsk hv f g _ X x' rfl).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast dis_le X x') 2
  have h2 := sum_act_one (fun x => ∑ x', (f x - f x') ^ 2) X
  have h3 : ∑ x' : Subsets v k, ∑ σ : Equiv.Perm (Fin v), (f (act σ X) - f (act σ x')) ^ 2 =
      ∑ σ : Equiv.Perm (Fin v), ∑ x' : Subsets v k, (f (act σ X) - f x') ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => Equiv.sum_comp (actEquiv σ) fun y => (f (act σ X) - f y) ^ 2
  rw [h3, h2] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hF
  ring

/-- **The gap of the block of `J(v,k,s)`**: at least `1 / (8 k²)`. -/
theorem johnson_gap (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + s < v) :
    HasBlockGap (walkMatrix (johnson v k s) (johnsonDegree v k s)) univ univ (8 * (k : ℝ) ^ 2)⁻¹ := by
  intro f g
  have hN : 0 < v.choose k := Nat.choose_pos (by omega)
  have hN' : (0 : ℝ) < v.choose k := by exact_mod_cast hN
  have hd := degree_pos hsk hv.le
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hs.trans hsk
  set m : ℝ := (∑ x, f x) / v.choose k with hm
  refine ⟨m, ?_⟩
  change _ ≤ energy s f g
  set E := energy s f g with hE
  have hE0 : 0 ≤ E := energy_nonneg f g
  set A := ∑ x, (f x - m) ^ 2 with hA
  have hsum : ∑ x, f x = v.choose k * m := by rw [hm]; field_simp
  have hcard : ((univ : Finset (Subsets v k)).card : ℝ) = v.choose k := by rw [card_univ, card_subsets]
  have h1 : ∑ x, ∑ x', (f x - f x') ^ 2 = 2 * v.choose k * A := by
    have e : ∀ x x', (f x - f x') ^ 2 = (f x - m) ^ 2 + (f x' - m) ^ 2 - 2 * (f x - m) * (f x' - m) := by
      intro x x'; ring
    have h0 : ∑ x, (f x - m) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, hsum]; ring
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, h0, hcard, ← hA,
      mul_zero, sum_const_zero]
    ring
  have h2 : A ≤ 2 * k ^ 2 * E := by
    have := sum_pairs hs hsk hv f g
    rw [h1] at this
    refine le_of_mul_le_mul_left ?_ hN'
    linarith
  have h3 : ∑ y, (g y - m) ^ 2 ≤ 2 * E + 2 * A := by
    have e1 : ∑ y, (g y - m) ^ 2 =
        ∑ x, ∑ y, walkMatrix (johnson v k s) (johnsonDegree v k s) x y * (g y - m) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, walk_col hs hd, one_mul]
    have e2 : A = ∑ x, ∑ y, walkMatrix (johnson v k s) (johnsonDegree v k s) x y * (f x - m) ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, walk_row hs hd, one_mul]
    rw [e1, e2, hE, energy, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h4 : (g y - m) ^ 2 ≤ 2 * (f x - g y) ^ 2 + 2 * (f x - m) ^ 2 := by
      nlinarith [sq_nonneg (f x - g y + (f x - m))]
    have := mul_le_mul_of_nonneg_left h4 (walk_nonneg (johnson v k s) (johnsonDegree v k s) x y)
    linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  have h5 : E ≤ k ^ 2 * E := le_mul_of_one_le_left hE0 (one_le_pow₀ hk)
  linarith

end Decomp.Graphs
