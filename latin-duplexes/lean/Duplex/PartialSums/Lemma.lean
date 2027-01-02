module

public import Duplex.Definitions
public import Duplex.PartialSums.Draws

@[expose] public section

/-!
# Partial sums of random entries

The points `S t + b e`, where `S t` is the sum of the first `3 t` draws, are put in `M` boxes. Two points at distinct times in the
same box give a short sum of entries near `b e`.
-/

namespace Duplex.Sums
open Finset
open scoped Classical

variable {κ V G : Type*} [Fintype κ] [AddCommGroup G]

/-- Sum of the draws of index below `3 t`. -/
def partialSum {r : ℕ} (b : κ → G) (x : Fin r → κ) (t : ℕ) : G := ∑ j with j.val < 3 * t, b (x j)

/-- Positions between two times, and one additional position. -/
def between (r t t' : ℕ) : Finset (Option (Fin r)) := insertNone {j | 3 * t ≤ j.val ∧ j.val < 3 * t'}

theorem partialSum_sub {r : ℕ} (b : κ → G) (x : Fin r → κ) {t t' : ℕ} (h : t ≤ t') :
    partialSum b x t' - partialSum b x t = ∑ j with 3 * t ≤ j.val ∧ j.val < 3 * t', b (x j) := by
  unfold partialSum
  rw [sub_eq_iff_eq_add, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [disjoint_left]
    intro j h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

theorem three_le_between {r t t' : ℕ} (h : t < t') (h' : 3 * t' ≤ r) : 3 ≤ #(between r t t') := by
  have h1 : ({none, some ⟨3 * t, by omega⟩, some ⟨3 * t + 1, by omega⟩} : Finset (Option (Fin r))) ⊆ between r t t' := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [between] <;> omega
  refine le_trans ?_ (card_le_card h1)
  rw [card_insert_of_notMem (by simp), card_pair (by simp)]

/-- Pairs of points at the times `t` and `t'` in the same box. -/
noncomputable def meet {r M : ℕ} (b : κ → G) (box : G → Fin M) (x : Fin r → κ) (t t' : ℕ) : ℕ :=
  #{z : κ × κ | box (partialSum b x t + b z.1) = box (partialSum b x t' + b z.2)}

theorem meet_comm {r M : ℕ} (b : κ → G) (box : G → Fin M) (x : Fin r → κ) (t t' : ℕ) :
    meet b box x t t' = meet b box x t' t := by
  refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hz ⊢
    exact hz.symm

variable {letters : κ → Finset V} {b : κ → G} {near : Set G} {M L D w r : ℕ} {box : G → Fin M}

theorem meet_self (hbox : ∀ g h, box g = box h → g - h ∈ near) (hL : ∀ g, #{i | b i - g ∈ near} ≤ L)
    (x : Fin r → κ) (t : ℕ) : meet b box x t t ≤ Fintype.card κ * L := by
  unfold meet
  rw [card_filter, ← univ_product_univ, sum_product_right]
  refine (sum_le_sum (g := fun _ => L) fun e' _ => ?_).trans_eq (by simp)
  rw [← card_filter]
  refine (card_le_card fun e he => ?_).trans (hL (b e'))
  have h1 := hbox _ _ (mem_filter.mp he).2
  rw [add_sub_add_left_eq_sub] at h1
  exact mem_filter.mpr ⟨mem_univ _, h1⟩

/-- The number of collisions between two distinct times, over all draws. -/
theorem sum_meet_le (hκ : 0 < Fintype.card κ) (h0 : ∀ i, (letters i).Nonempty) (h3 : ∀ i, #(letters i) ≤ 3)
    (hbox : ∀ g h, box g = box h → g - h ∈ near) (hL : ∀ g, #{i | b i - g ∈ near} ≤ L)
    (hD : ∀ v, #{i | v ∈ letters i} ≤ D) (W : κ → Finset V) (hW : ∀ e, #(W e) ≤ w)
    (bad : ∀ e, ∀ J : Finset κ, J.Nonempty → #J ≤ r + 1 → (∀ j ∈ J, Disjoint (letters j) (W e)) →
      (J : Set κ).PairwiseDisjoint letters → ∑ j ∈ J, b j - b e ∉ near) {t t' : ℕ} (h : t < t') (h' : 3 * t' ≤ r) :
    ∑ x : Fin r → κ, meet b box x t t' ≤
      L * D * ((r + 1) * w + 3 * (r + 1).choose 2) * Fintype.card κ ^ r := by
  set N := Fintype.card κ
  set P := between r t t'
  have hm : #P ≤ r + 1 := (card_le_univ _).trans (by simp)
  have key : ∀ e, N ^ 2 * #{y : Option (Fin r) → κ | Hits b near P (b e) y} ≤
      L * D * ((r + 1) * w + 3 * (r + 1).choose 2) * N ^ (r + 1) := fun e => by
    have := card_hits_le h0 h3 hL hD (three_le_between h h') hm (b e) (hW e) (bad e)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] at this
    convert this
  have h1 : ∑ x : Fin r → κ, meet b box x t t' ≤ ∑ e, #{y : Option (Fin r) → κ | Hits b near P (b e) y} := by
    unfold meet
    simp only [card_filter]
    rw [sum_congr rfl fun x _ => by rw [← univ_product_univ, sum_product], sum_comm]
    refine sum_le_sum fun e _ => ?_
    rw [← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin r) => κ)).symm.sum_comp, ← univ_product_univ, sum_product_right]
    refine sum_le_sum fun x _ => sum_le_sum fun e' _ => ?_
    split_ifs with h4 h5 h5
    · exact le_rfl
    · refine absurd ?_ h5
      have h6 := hbox _ _ h4.symm
      unfold Hits
      simp only [P, between, sum_insertNone]
      have h7 := partialSum_sub b x h.le
      simp only [Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk]
      rw [← h7]
      convert h6 using 1
      abel
    · exact Nat.zero_le _
    · exact le_rfl
  have h2 : N ^ 2 * ∑ x : Fin r → κ, meet b box x t t' ≤
      N ^ 2 * (L * D * ((r + 1) * w + 3 * (r + 1).choose 2) * N ^ r) :=
    calc _ ≤ N ^ 2 * ∑ e, #{y : Option (Fin r) → κ | Hits b near P (b e) y} := Nat.mul_le_mul_left _ h1
      _ = ∑ e, N ^ 2 * #{y : Option (Fin r) → κ | Hits b near P (b e) y} := mul_sum _ _ _
      _ ≤ ∑ _e : κ, L * D * ((r + 1) * w + 3 * (r + 1).choose 2) * N ^ (r + 1) := sum_le_sum fun e _ => key e
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- The count of all pairs of points in a common box. -/
theorem box_count (hκ : 0 < Fintype.card κ) (h0 : ∀ i, (letters i).Nonempty) (h3 : ∀ i, #(letters i) ≤ 3)
    (hbox : ∀ g h, box g = box h → g - h ∈ near) (hL : ∀ g, #{i | b i - g ∈ near} ≤ L)
    (hD : ∀ v, #{i | v ∈ letters i} ≤ D) (W : κ → Finset V) (hW : ∀ e, #(W e) ≤ w) {q : ℕ} (hq : 0 < q)
    (hr : r = 3 * (q - 1))
    (bad : ∀ e, ∀ J : Finset κ, J.Nonempty → #J ≤ r + 1 → (∀ j ∈ J, Disjoint (letters j) (W e)) →
      (J : Set κ).PairwiseDisjoint letters → ∑ j ∈ J, b j - b e ∉ near) :
    (q * Fintype.card κ) ^ 2 ≤
      M * (q * (Fintype.card κ * L) + q ^ 2 * (L * D * ((r + 1) * w + 3 * (r + 1).choose 2))) := by
  set N := Fintype.card κ
  set Z := L * D * ((r + 1) * w + 3 * (r + 1).choose 2)
  have h1 : ∀ x : Fin r → κ, (q * N) ^ 2 ≤ M * ∑ t : Fin q, ∑ t' : Fin q, meet b box x t t' := fun x => by
    have h2 := card_sq_le fun z : Fin q × κ => box (partialSum b x z.1 + b z.2)
    rw [Fintype.card_prod, Fintype.card_fin] at h2
    refine h2.trans_eq (congrArg _ ?_)
    unfold meet
    simp only [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun t _ => sum_comm
  have h2 : ∀ t t' : Fin q, ∑ x : Fin r → κ, meet b box x t t' ≤ (if t = t' then N * L else Z) * N ^ r := by
    intro t t'
    have ht := t.isLt
    have ht' := t'.isLt
    split_ifs with he
    · subst he
      exact (sum_le_sum fun x _ => meet_self hbox hL x t).trans_eq (by simp [N, mul_comm])
    · rcases lt_or_gt_of_ne (fun h => he (Fin.ext h)) with h | h
      · exact sum_meet_le hκ h0 h3 hbox hL hD W hW bad h (by omega)
      · simp only [meet_comm b box _ (t : ℕ) t']
        exact sum_meet_le hκ h0 h3 hbox hL hD W hW bad h (by omega)
  have h3 : N ^ r * (q * N) ^ 2 ≤ N ^ r * (M * (q * (N * L) + q ^ 2 * Z)) :=
    calc _ = ∑ _x : Fin r → κ, (q * N) ^ 2 := by simp [N]
      _ ≤ ∑ x : Fin r → κ, M * ∑ t : Fin q, ∑ t' : Fin q, meet b box x t t' := sum_le_sum fun x _ => h1 x
      _ = M * ∑ t : Fin q, ∑ t' : Fin q, ∑ x : Fin r → κ, meet b box x t t' := by
        rw [← mul_sum, sum_comm]
        exact congrArg _ (sum_congr rfl fun t _ => sum_comm)
      _ ≤ M * ∑ t : Fin q, ∑ t' : Fin q, (if t = t' then N * L else Z) * N ^ r := by
        gcongr with t _ t' _
        exact h2 t t'
      _ ≤ M * ∑ t : Fin q, ∑ t' : Fin q, ((if t = t' then N * L else 0) + Z) * N ^ r := by
        gcongr
        split_ifs <;> omega
      _ = _ := by
        simp only [← sum_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

end Duplex.Sums

namespace Duplex
open Finset Sums
open scoped Classical

/-- **Partial sums.** -/
theorem partialSums : PartialSums := by
  intro I V G _ _ _ letters b near M₀ L₀ D₀ N q w box hlet _ hbox hL hD hq hN hnum
  by_contra hcon
  obtain ⟨T, hT, hTN⟩ := exists_subset_card_eq (not_lt.mp hcon)
  have hT' : ∀ e : T, ∃ W : Finset V, #W ≤ w ∧ ∀ J : Finset I, J.Nonempty → #J ≤ 3 * (q - 1) + 1 →
      (∀ j ∈ J, Disjoint (letters j) W) → (J : Set I).PairwiseDisjoint letters →
      (∑ j ∈ J, b j) - b e ∉ near := fun e => (mem_filter.mp (hT e.2)).2
  choose W hW hbad using hT'
  have hsub : ∀ (p : I → Prop) [DecidablePred p], #{i : T | p i} ≤ #{i | p i} := fun p _ => by
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  have hc : Fintype.card T = N := by rw [Fintype.card_coe, hTN]
  have main := box_count (κ := T) (letters := fun i => letters i) (b := fun i => b i) (w := w) (hc ▸ hN)
    (fun i => (hlet i).1) (fun i => (hlet i).2) hbox (fun g => (hsub fun i => b i - g ∈ near).trans (hL g))
    (fun v => (hsub fun i => v ∈ letters i).trans (hD v)) W hW (by omega : 0 < q) rfl (fun e J hJ hJc hJW hJd => by
      have := hbad e (J.map (Function.Embedding.subtype _)) (hJ.map) (by rwa [card_map])
        (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_map.mp hj; exact hJW i hi)
        (fun i hi j hj hij => by
          obtain ⟨i, hi', rfl⟩ := mem_map.mp (mem_coe.mp hi)
          obtain ⟨j, hj', rfl⟩ := mem_map.mp (mem_coe.mp hj)
          exact hJd (mem_coe.mpr hi') (mem_coe.mpr hj') fun h => hij (h ▸ rfl))
      rwa [sum_map] at this)
  rw [hc] at main
  have main' : ((q : ℝ) * N) ^ 2 ≤ M₀ * (q * (N * L₀) + q ^ 2 * (L₀ * D₀ *
      ((3 * (q - 1) + 1) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ)))) := by
    have := (Nat.cast_le (α := ℝ)).mpr main
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at this
    exact this
  have hq' : (0 : ℝ) < q := by positivity
  have hN' : (0 : ℝ) < N := by positivity
  refine hnum.not_ge ?_
  generalize (3 * ((q : ℝ) - 1) + 1) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ) = z at main' ⊢
  rw [← mul_le_mul_iff_of_pos_right (by positivity : 0 < ((q : ℝ) * N) ^ 2)]
  refine (one_mul _).trans_le (main'.trans_eq ?_)
  push_cast
  field_simp

end Duplex
