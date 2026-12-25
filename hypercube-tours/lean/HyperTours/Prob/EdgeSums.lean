module

public import HyperTours.Prob.Cond

/-!
# Edges of the cube as pairs (even vertex, direction); the norm inequality (4.3)
-/

@[expose] public section

open MeasureTheory Finset Filter

namespace HyperTours

open Cyc

variable {d : ℕ}

abbrev Ev (d : ℕ) := {x : Cube d // isEvenV x}
abbrev Ed (d : ℕ) := Ev d × Fin d

def Ed.src (e : Ed d) : Cube d := e.1.1
def Ed.tgt (e : Ed d) : Cube d := flipAt e.2 e.1.1
def Ed.ed (e : Ed d) : Sym2 (Cube d) := s(e.src, e.tgt)

lemma flipAt_flipAt (i : Fin d) (x : Cube d) : flipAt i (flipAt i x) = x := by
  funext j
  rw [flipAt_apply, flipAt_apply]
  split_ifs <;> simp

lemma flipAt_comm (i j : Fin d) (x : Cube d) : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  simp only [flipAt_apply]
  split_ifs <;> rfl

lemma flipAt_ne (i : Fin d) (x : Cube d) : flipAt i x ≠ x := by
  intro h
  have := congrFun h i
  rw [flipAt_apply, if_pos rfl] at this
  revert this; cases x i <;> simp

lemma flipAt_inj {i j : Fin d} {x : Cube d} (h : flipAt i x = flipAt j x) : i = j := by
  by_contra hne
  have := congrFun h i
  rw [flipAt_apply, flipAt_apply, if_pos rfl, if_neg hne] at this
  revert this; cases x i <;> simp

lemma isEvenV_flipAt (i : Fin d) (x : Cube d) : isEvenV (flipAt i x) ↔ ¬ isEvenV x := by
  unfold isEvenV
  set S := univ.filter fun j => x j = true with hS
  have key : (x i = true ∧ (univ.filter fun j => flipAt i x j = true) = S.erase i)
      ∨ (x i = false ∧ (univ.filter fun j => flipAt i x j = true) = insert i S) := by
    cases hx : x i
    · right
      refine ⟨rfl, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hS, flipAt_apply, hx]
      · simp [hS, flipAt_apply, hj]
    · left
      refine ⟨rfl, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hS, flipAt_apply, hx]
      · simp [hS, flipAt_apply, hj]
  rcases key with ⟨hx, h⟩ | ⟨hx, h⟩
  · have hi : i ∈ S := by simp [hS, hx]
    rw [h, ← card_erase_add_one hi, Nat.even_add_one, not_not]
  · have hi : i ∉ S := by simp [hS, hx]
    rw [h, card_insert_of_notMem hi, Nat.even_add_one]

lemma ed_injective : Function.Injective (Ed.ed (d := d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · have hxy : x = y := Subtype.ext h1
    subst hxy
    exact Prod.ext rfl (flipAt_inj h2)
  · have h3 : isEvenV (flipAt j y.1) := by
      change x.1 = flipAt j y.1 at h1
      rw [← h1]; exact x.2
    exact absurd y.2 ((isEvenV_flipAt _ _).1 h3)

lemma ed_mem (e : Ed d) : e.ed ∈ (Q d).edgeSet := adj_flipAt _ _

lemma esum_eq (F : Cube d → Cube d → ℝ) : esum d F = ∑ e : Ed d, F e.src e.tgt := by
  unfold esum
  rw [Fintype.sum_prod_type]
  exact sum_subtype _ (fun x => by simp) fun x => ∑ i, F x (flipAt i x)

/-- Summing a symmetric function over all vertices counts every edge twice. -/
lemma sum_all_eq (F : Cube d → Cube d → ℝ) (hF : ∀ x y, F x y = F y x) :
    ∑ x, ∑ i, F x (flipAt i x) = 2 * esum d F := by
  have hodd : ∑ x ∈ univ.filter (fun x => ¬ isEvenV (d := d) x), ∑ i, F x (flipAt i x)
      = esum d F := by
    unfold esum
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    refine sum_nbij' (flipAt i) (flipAt i) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => flipAt_flipAt _ _) (fun x _ => flipAt_flipAt _ _) fun x _ => ?_
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, (isEvenV_flipAt _ _).2 hx.2⟩
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, fun h => (isEvenV_flipAt _ _).1 h hx.2⟩
    · rw [flipAt_flipAt, hF]
  rw [← sum_filter_add_sum_filter_not univ (isEvenV (d := d)), hodd, two_mul]
  rfl

lemma card_Ev (hd : 1 ≤ d) : (Fintype.card (Ev d) : ℝ) = 2 ^ d / 2 := by
  have h := sum_all_eq (d := d) (fun _ _ => 1) fun _ _ => rfl
  rw [esum_eq] at h
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool] at h
  push_cast at h
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h' : (2:ℝ) ^ d = 2 * Fintype.card (Ev d) :=
    mul_right_cancel₀ hd0 (by linear_combination h)
  linarith

lemma sum_flip (i : Fin d) (G : Cube d → ℝ) : ∑ x, G (flipAt i x) = ∑ x, G x :=
  Equiv.sum_comp ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩ G

/-- Inequality (4.3): the reserved edges carry a small part of the norm. -/
lemma norm_all (R : Finset (Sym2 (Cube d))) (J : ℕ) (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1)
    (hpar : ∀ e ∈ (Q d).edgeSet, #(parNb e ∩ R) ≤ J) (hd : 3 * J + 5 ≤ d) (f : Cube d → ℝ) :
    ∑ x, ∑ i, |f x - f (flipAt i x)|
      ≤ 3 / 2 * ∑ x, ∑ i, (if s(x, flipAt i x) ∈ R then 0 else |f x - f (flipAt i x)|) := by
  set h : Cube d → Fin d → ℝ := fun x i => |f x - f (flipAt i x)| with hh
  set r : Cube d → Fin d → Prop := fun x i => s(x, flipAt i x) ∈ R with hr
  have hr_dec : ∀ x i, Decidable (r x i) := fun x i =>
    inferInstanceAs (Decidable (s(x, flipAt i x) ∈ R))
  have h0 : ∀ x i, 0 ≤ h x i := fun x i => abs_nonneg _
  set Ao := ∑ x, ∑ i, (if r x i then 0 else h x i) with hAo
  set Ar := ∑ x, ∑ i, (if r x i then h x i else 0) with hAr
  have hsplit : ∑ x, ∑ i, h x i = Ar + Ao := by
    rw [hAr, hAo, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have hAo0 : 0 ≤ Ao := sum_nonneg fun x _ => sum_nonneg fun i _ => by
    split_ifs; exacts [le_rfl, h0 _ _]
  -- at most one reserved edge at a vertex
  have hone : ∀ x, #{i | r x i} ≤ 1 := by
    intro x
    refine card_le_one.2 fun i hi j hj => flipAt_inj (x := x) ?_
    rw [mem_filter] at hi hj
    have := card_le_one.1 (hm x) _ (mem_filter.2 ⟨hi.2, Sym2.mem_mk_left _ _⟩)
      _ (mem_filter.2 ⟨hj.2, Sym2.mem_mk_left _ _⟩)
    exact Sym2.congr_right.1 this
  -- the good directions of a reserved edge
  set G : Cube d → Fin d → Finset (Fin d) := fun x i =>
    univ.filter fun j => j ≠ i ∧ ¬ r (flipAt j x) i with hG
  have hbad : ∀ (x : Cube d) (i : Fin d), #{j | j ≠ i ∧ r (flipAt j x) i} ≤ J := by
    intro x i
    refine le_trans ?_ (hpar s(x, flipAt i x) (adj_flipAt _ _))
    refine card_le_card_of_injOn (fun j => Sym2.map (flipAt j) s(x, flipAt i x))
      (fun j hj => ?_) fun j hj k hk e => ?_
    · rw [mem_coe, mem_filter] at hj
      obtain ⟨-, hji, hjr⟩ := hj
      have e : Sym2.map (flipAt j) s(x, flipAt i x) = s(flipAt j x, flipAt i (flipAt j x)) := by
        rw [Sym2.map_mk, flipAt_comm]
      beta_reduce
      rw [mem_coe, mem_inter, e]
      refine ⟨?_, hjr⟩
      unfold parNb
      refine mem_erase.2 ⟨fun h' => ?_, mem_image.2 ⟨j, mem_univ _, e⟩⟩
      rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact flipAt_ne _ _ h1
      · exact hji (flipAt_inj h1)
    · rw [mem_coe, mem_filter] at hj hk
      simp only [Sym2.map_mk] at e
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact flipAt_inj h1
      · have h2 := congrFun h1 i
        rw [flipAt_apply, flipAt_apply, flipAt_apply, if_neg (Ne.symm hj.2.1),
          if_neg (Ne.symm hk.2.1), if_pos rfl] at h2
        revert h2; cases x i <;> simp
  have hGcard : ∀ x i, d - 1 - J ≤ #(G x i) := by
    intro x i
    have h1 : univ.erase i ⊆ G x i ∪ ({j | j ≠ i ∧ r (flipAt j x) i} : Finset (Fin d)) := by
      intro j hj
      have hji := (mem_erase.1 hj).1
      rw [mem_union, hG, mem_filter, mem_filter]
      by_cases hc : r (flipAt j x) i
      · exact Or.inr ⟨mem_univ _, hji, hc⟩
      · exact Or.inl ⟨mem_univ _, hji, hc⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
    have := hbad x i
    omega
  -- one reserved edge is bounded by the three other sides of the squares
  have hsq : ∀ x i, r x i → ((d - 1 - J : ℕ) : ℝ) * h x i
      ≤ ∑ j, ((if r x j then 0 else h x j)
        + (if r (flipAt i x) j then 0 else h (flipAt i x) j)
        + (if r (flipAt j x) i then h (flipAt j x) i * 0 else
            (if r (flipAt j x) i then 0 else h (flipAt j x) i))) := by
    intro x i hxi
    have hrsym : r (flipAt i x) i := by
      simp only [hr, flipAt_flipAt]
      rw [Sym2.eq_swap]; exact hxi
    have hstep : ∀ j ∈ G x i, h x i ≤ (if r x j then 0 else h x j)
        + (if r (flipAt i x) j then 0 else h (flipAt i x) j)
        + (if r (flipAt j x) i then h (flipAt j x) i * 0 else
            (if r (flipAt j x) i then 0 else h (flipAt j x) i)) := by
      intro j hj
      obtain ⟨-, hji, hjr⟩ := mem_filter.1 hj
      have n1 : ¬ r x j := fun c => hji (card_le_one.1 (hone x) j
        (mem_filter.2 ⟨mem_univ _, c⟩) i (mem_filter.2 ⟨mem_univ _, hxi⟩))
      have n2 : ¬ r (flipAt i x) j := fun c => hji (card_le_one.1 (hone (flipAt i x)) j
        (mem_filter.2 ⟨mem_univ _, c⟩) i (mem_filter.2 ⟨mem_univ _, hrsym⟩))
      rw [if_neg n1, if_neg n2, if_neg hjr, if_neg hjr]
      simp only [hh]
      rw [flipAt_comm j i x]
      set u := f x
      set v := f (flipAt i x)
      set w := f (flipAt j x)
      set z := f (flipAt i (flipAt j x))
      have e : u - v = (u - w) + ((w - z) + (z - v)) := by ring
      rw [e, abs_sub_comm v z]
      have h1 := abs_add_le (u - w) ((w - z) + (z - v))
      have h2 := abs_add_le (w - z) (z - v)
      linarith
    have h1 := card_nsmul_le_sum (G x i) _ (h x i) hstep
    rw [nsmul_eq_mul] at h1
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hGcard x i)) (h0 _ _))
      (h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_))
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split_ifs; exacts [le_rfl, h0 _ _]
    · split_ifs; exacts [le_rfl, h0 _ _]
    · split_ifs; exacts [(mul_zero _).ge, h0 _ _]
  set o : Cube d → Fin d → ℝ := fun x i => if r x i then 0 else h x i with ho
  have o0 : ∀ x i, 0 ≤ o x i := fun x i => by
    simp only [ho]; split_ifs; exacts [le_rfl, h0 _ _]
  have hsum : ((d - 1 - J : ℕ) : ℝ) * Ar ≤ ∑ x, ∑ i, (if r x i then
      ∑ j, (o x j + o (flipAt i x) j + (if r (flipAt j x) i then 0 else o (flipAt j x) i))
      else 0) := by
    rw [hAr, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs with c
    · refine (hsq x i c).trans (sum_le_sum fun j _ => le_of_eq ?_)
      simp only [ho]
      split_ifs <;> simp
    · rw [mul_zero]
  have T1 : ∑ x, ∑ i, (if r x i then ∑ j, o x j else 0) ≤ Ao := by
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (sum_nonneg fun j _ => o0 _ _) (Nat.cast_le_one.2 (hone x))
  have T2 : ∑ x, ∑ i, (if r x i then ∑ j, o (flipAt i x) j else 0) ≤ Ao := by
    have e : ∑ x, ∑ i, (if r x i then ∑ j, o (flipAt i x) j else 0)
        = ∑ x, ∑ i, (if r x i then ∑ j, o x j else 0) := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_flip i (fun x => if r x i then ∑ j, o x j else 0)]
      refine sum_congr rfl fun x _ => ?_
      have : r (flipAt i x) i ↔ r x i := by
        simp only [hr, flipAt_flipAt]
        rw [Sym2.eq_swap]
      simp only [this]
    rw [e]; exact T1
  have T3 : ∑ x, ∑ i, (if r x i then ∑ j, (if r (flipAt j x) i then 0 else o (flipAt j x) i)
      else 0) ≤ J * Ao := by
    have e : ∑ x, ∑ i, (if r x i then ∑ j, (if r (flipAt j x) i then 0 else o (flipAt j x) i)
          else 0)
        = ∑ y, ∑ i, ∑ j, (if r (flipAt j y) i then (if r y i then 0 else o y i) else 0) := by
      have e1 : ∀ x i, (if r x i then ∑ j, (if r (flipAt j x) i then 0 else o (flipAt j x) i)
          else 0) = ∑ j, (if r x i then (if r (flipAt j x) i then 0 else o (flipAt j x) i)
            else 0) := by
        intro x i
        split_ifs <;> simp
      simp only [e1]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_flip j (fun x => if r x i then (if r (flipAt j x) i then 0 else o (flipAt j x) i)
        else 0)]
      simp only [flipAt_flipAt]
    rw [e, hAo, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    change _ ≤ (J:ℝ) * o y i
    by_cases c : r y i
    · simp [c, o0 y i, ho]
    · simp only [if_neg c]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (card_le_card fun j hj => ?_)
        (hbad y i))) (o0 _ _)
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, fun hji => c ?_, hj.2⟩
      subst hji
      have h2 := hj.2
      simp only [hr, flipAt_flipAt] at h2 ⊢
      rwa [Sym2.eq_swap]
  have hfin : ((d - 1 - J : ℕ) : ℝ) * Ar ≤ (2 + J) * Ao := by
    refine hsum.trans ?_
    have e : ∑ x, ∑ i, (if r x i then
          ∑ j, (o x j + o (flipAt i x) j + (if r (flipAt j x) i then 0 else o (flipAt j x) i))
          else 0)
        = ∑ x, ∑ i, (if r x i then ∑ j, o x j else 0)
          + ∑ x, ∑ i, (if r x i then ∑ j, o (flipAt i x) j else 0)
          + ∑ x, ∑ i, (if r x i then
              ∑ j, (if r (flipAt j x) i then 0 else o (flipAt j x) i) else 0) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [sum_add_distrib]
    rw [e]
    linarith [T1, T2, T3]
  have hAr0 : 0 ≤ Ar := sum_nonneg fun x _ => sum_nonneg fun i _ => by
    split_ifs; exacts [h0 _ _, le_rfl]
  have hk : (2 * (2 + J) : ℝ) ≤ ((d - 1 - J : ℕ) : ℝ) := by
    have : 2 * (2 + J) ≤ d - 1 - J := by omega
    exact_mod_cast this
  have h2 : Ar ≤ Ao / 2 := by
    have h3 := (mul_le_mul_of_nonneg_right hk hAr0).trans hfin
    have h4 : (0:ℝ) < 2 + J := by positivity
    have h5 : (2 + J : ℝ) * (2 * Ar) ≤ (2 + J) * Ao := by linear_combination h3
    have := le_of_mul_le_mul_left h5 h4
    linarith
  have hfinal : ∑ x, ∑ i, h x i ≤ 3 / 2 * Ao := by
    rw [hsplit]; linarith
  refine hfinal.trans_eq ?_
  rw [hAo]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  split_ifs <;> first | rfl | contradiction

/-- The norm inequality for the fractional completion. -/
lemma norm_le_flow {P : Params} {R : Finset (Sym2 (Cube d))} {ψ : Sym2 (Cube d) → ℝ}
    (hR : Admissible P d R) (hψ : IsFlow P d R ψ) (hd : 3 * P.J + 5 ≤ d) (f : Cube d → ℝ) :
    ∑ e : Ed d, |f e.src - f e.tgt|
      ≤ 3 * d * ∑ e : Ed d, ψ e.ed * |f e.src - f e.tgt| := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h := norm_all R P.J hR.matching hR.par hd f
  rw [sum_all_eq (fun x y => |f x - f y|) fun x y => abs_sub_comm _ _,
    sum_all_eq (fun x y => if s(x, y) ∈ R then 0 else |f x - f y|)
      fun x y => by rw [Sym2.eq_swap, abs_sub_comm], esum_eq, esum_eq] at h
  have h2 : ∑ e : Ed d, (if s(e.src, e.tgt) ∈ R then 0 else |f e.src - f e.tgt|)
      ≤ 2 * d * ∑ e : Ed d, ψ e.ed * |f e.src - f e.tgt| := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    change (if e.ed ∈ R then 0 else |f e.src - f e.tgt|) ≤ _
    split_ifs with c
    · rw [hψ.zero _ c, zero_mul, mul_zero]
    · have h3 := (hψ.bounds e.ed (ed_mem e) c).1
      rw [div_le_iff₀ (by positivity)] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (f e.src - f e.tgt))
      linear_combination h4
  linarith

lemma flow_nonneg {P : Params} {R : Finset (Sym2 (Cube d))} {ψ : Sym2 (Cube d) → ℝ}
    (hψ : IsFlow P d R ψ) (e : Ed d) : 0 ≤ ψ e.ed := by
  by_cases c : e.ed ∈ R
  · exact (hψ.zero _ c).ge
  · exact le_trans (by positivity) (hψ.bounds e.ed (ed_mem e) c).1

lemma flow_total {P : Params} {R : Finset (Sym2 (Cube d))} {ψ : Sym2 (Cube d) → ℝ}
    (hψ : IsFlow P d R ψ) (hd : 1 ≤ d) : ∑ e : Ed d, ψ e.ed ≤ 2 ^ d := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Ev d, ∑ i, ψ (Ed.ed (x, i)) ≤ 2 := by
    intro x
    change ∑ i, ψ s(x.1, flipAt i x.1) ≤ 2
    rw [hψ.deg]
    split_ifs <;> norm_num
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, card_Ev hd]
  ring

end HyperTours
