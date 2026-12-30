module

public import Decomp.Thin.Local
public import Decomp.Sector.SlowForms

@[expose] public section

/-!
# The slow functions after the tests

`slow_good`: on the centred slow functions, the energy of `R - Y` is at most `n ^ (-F)` times the energy of `Y`, and
`∑_x H_x ^ 2 ≤ (2 / g + n ^ (-F)) En_Y`, for the final law, except with small probability.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Slicing Realization.Witness Decomp.Sector

noncomputable section

variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] {cls : E → Q} {p : E → ℝ}
  {h0 : ∀ e, 0 ≤ p e} {h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {g : ℝ} {i : α × β → E}

lemma psd_square {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} (c0 : 0 ≤ c) (a : ι → ℝ) : (c • vecMulVec a a).PosSemidef := by
  have := psd_of_quad (A := c • vecMulVec a a) (B := (0 : Matrix ι ι ℝ)) (herm_smul_vec c a) isHermitian_zero fun d => by
    rw [quad_smul_vec, zero_mulVec, dotProduct_zero]; exact mul_nonneg c0 (sq_nonneg _)
  rwa [sub_zero] at this

/-! ## The energies -/

/-- `e_x - e_y`. -/
def edgeVec (e : α × β) : α ⊕ β → ℝ := Pi.single (.inl e.1) 1 - Pi.single (.inr e.2) 1

lemma edgeVec_dot (e : α × β) (u : α ⊕ β → ℝ) : edgeVec e ⬝ᵥ u = u (.inl e.1) - u (.inr e.2) := by
  rw [edgeVec, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]

def X1 (cls : E → Q) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) (e : α × β) (ω : Q → Option E) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  scaled (sel cls Y i ω) g e.1 e.2 • vecMulVec (edgeVec e) (edgeVec e)

lemma X1_qf (e : α × β) (ω : Q → Option E) (u : α ⊕ β → ℝ) :
    qf (X1 cls Y g i e ω) u = scaled (sel cls Y i ω) g e.1 e.2 * (u (.inl e.1) - u (.inr e.2)) ^ 2 := by
  unfold qf X1; rw [quad_smul_vec, edgeVec_dot]

open Classical in
def T1 (Y : α → β → ℝ) (e : α × β) : Finset (α ⊕ β) := if Y e.1 e.2 ≠ 0 then {.inl e.1, .inr e.2} else ∅

open Classical in
def reads1 (cls : E → Q) (Y : α → β → ℝ) (i : α × β → E) (e : α × β) : Finset Q := if Y e.1 e.2 ≠ 0 then {cls (i e)} else ∅

lemma scaled_nonneg {A : α → β → Prop} (g0 : 0 < g) (x : α) (y : β) : 0 ≤ scaled A g x y := by
  unfold scaled ones; split_ifs <;> positivity

lemma scaled_le {A : α → β → Prop} (g1 : 1 ≤ g) (x : α) (y : β) : scaled A g x y ≤ 1 := by
  unfold scaled ones
  split_ifs
  · rw [div_le_one (by linarith)]; exact g1
  · simp

lemma scaled_sel_zero {ω : Q → Option E} {x : α} {y : β} (h : Y x y = 0) : scaled (sel cls Y i ω) g x y = 0 := by
  simp [scaled, ones, sel, h]

lemma near_of (hY : Bistochastic₂ Y) {x : α} {y : β} (h : Y x y ≠ 0) :
    (.inr y : α ⊕ β) ∈ near Y (.inl x) ∧ (.inl x : α ⊕ β) ∈ near Y (.inr y) := by
  have h1 := adj_mem_ball (W := Y) (u := .inl x) (v := .inr y) hY h
  have h2 := adj_mem_ball (W := Y) (u := .inr y) (v := .inl x) hY h
  simp only [ball, pow_one] at h1 h2
  exact ⟨h1, h2⟩

lemma near_self (hY : Bistochastic₂ Y) (z : α ⊕ β) : z ∈ near Y z := by
  have := self_mem_ball hY 1 z
  simpa only [ball, near, pow_one] using this

lemma near_symm (z v : α ⊕ β) : v ∈ near Y z ↔ z ∈ near Y v := by
  have := ball_symm (W := Y) 1 v z
  simpa only [ball, near, pow_one] using this

lemma forms1 (hY : Bistochastic₂ Y) (g1 : 1 ≤ g) {d n : ℕ} {C m : ℝ} (hd : ∀ u, #(near Y u) ≤ d) (C2 : 2 ≤ (n : ℝ) ^ C) (Cd : (d : ℝ) ≤ (n : ℝ) ^ C)
    (hq : ∀ q, (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ m) (Cm : m ≤ (n : ℝ) ^ C) :
    LocalForms C n (choice cls p h0 h1) (X1 cls Y g i) (T1 Y) (reads1 cls Y i) := by
  classical
  refine ⟨fun e ω => psd_square (scaled_nonneg (by linarith) _ _) _, fun e ω ω' h => ?_, ⟨fun e => ?_, fun q => ?_⟩, fun e ω u => ?_, fun e => ?_, fun z => ?_⟩
  · unfold X1
    by_cases hY : Y e.1 e.2 = 0
    · rw [scaled_sel_zero hY, scaled_sel_zero hY]
    · have := h (cls (i e)) (by unfold reads1; rw [if_pos hY]; simp)
      unfold scaled ones sel
      rw [show ω (cls (i (e.1, e.2))) = ω' (cls (i (e.1, e.2))) from this]
  · unfold reads1; split_ifs
    · rw [card_singleton]; push_cast; linarith
    · rw [card_empty]; push_cast; linarith
  · refine le_trans (le_of_eq ?_) ((hq q).trans Cm)
    congr 2
    ext e
    simp only [mem_filter, mem_univ, true_and, reads1]
    by_cases hY : Y e.1 e.2 = 0 <;> simp [hY, eq_comm]
  · rw [X1_qf]
    by_cases hY : Y e.1 e.2 = 0
    · rw [scaled_sel_zero hY, zero_mul]
      exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    · unfold T1
      rw [if_pos hY, sum_pair (by simp)]
      have a1 := scaled_nonneg (A := sel cls Y i ω) (g := g) (by linarith) e.1 e.2
      have a2 := scaled_le (A := sel cls Y i ω) g1 e.1 e.2
      calc _ ≤ 1 * (u (.inl e.1) - u (.inr e.2)) ^ 2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg _)
        _ ≤ 2 * (u (.inl e.1) ^ 2 + u (.inr e.2) ^ 2) := by nlinarith [sq_nonneg (u (.inl e.1) + u (.inr e.2))]
        _ ≤ _ := mul_le_mul_of_nonneg_right C2 (by positivity)
  · unfold T1; split_ifs
    · refine le_trans ?_ C2; exact_mod_cast card_le_two
    · rw [card_empty]; push_cast; linarith
  · refine le_trans ?_ Cd
    refine Nat.cast_le.2 (le_trans ?_ (hd z))
    have mem : ∀ e ∈ univ.filter (fun e => z ∈ T1 Y e), Y e.1 e.2 ≠ 0 ∧ (z = .inl e.1 ∨ z = .inr e.2) := by
      intro e he
      have := (mem_filter.1 he).2
      unfold T1 at this
      by_cases hY : Y e.1 e.2 = 0
      · simp [hY] at this
      · rw [if_pos hY] at this; exact ⟨hY, by simpa using this⟩
    rcases z with x | y
    · refine card_le_card_of_injOn (fun e => .inr e.2) (fun e he => ?_) fun e he e' he' h => ?_
      · obtain ⟨a, b⟩ := mem e he
        have b' : x = e.1 := by simpa using b
        subst b'; exact (near_of hY a).1
      · have b : x = e.1 := by simpa using (mem e he).2
        have b' : x = e'.1 := by simpa using (mem e' he').2
        exact Prod.ext (b.symm.trans b') (Sum.inr_injective h)
    · refine card_le_card_of_injOn (fun e => .inl e.1) (fun e he => ?_) fun e he e' he' h => ?_
      · obtain ⟨a, b⟩ := mem e he
        have b' : y = e.2 := by simpa using b
        subst b'; exact (near_of hY a).2
      · have b : y = e.2 := by simpa using (mem e he).2
        have b' : y = e'.2 := by simpa using (mem e' he').2
        exact Prod.ext (Sum.inl_injective h) (b.symm.trans b')

lemma X1_mean (H : Emb p Y g i) (e : α × β) (u : α ⊕ β → ℝ) :
    (choice cls p h0 h1).expect (fun ω => qf (X1 cls Y g i e ω) u) = Y e.1 e.2 * (u (.inl e.1) - u (.inr e.2)) ^ 2 := by
  have h := dev_mean (cls := cls) (h0 := h0) (h1 := h1) H fun x y => if x = e.1 then (if y = e.2 then 1 else 0) else 0
  have e1 : ∀ ω : Q → Option E, ∑ x, ∑ y, (if x = e.1 then (if y = e.2 then (1 : ℝ) else 0) else 0) * dev cls Y g i ω x y = dev cls Y g i ω e.1 e.2 := by
    intro ω
    rw [sum_eq_single e.1 (fun x _ hx => sum_eq_zero fun y _ => by simp [hx]) (by simp),
      sum_eq_single e.2 (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have h2 : (choice cls p h0 h1).expect (fun ω => dev cls Y g i ω e.1 e.2) = 0 := by
    rw [← h]; exact (choice cls p h0 h1).expect_congr fun ω => (e1 ω).symm
  have h3 : (choice cls p h0 h1).expect (fun ω => scaled (sel cls Y i ω) g e.1 e.2) = Y e.1 e.2 := by
    have : (choice cls p h0 h1).expect (fun ω => dev cls Y g i ω e.1 e.2)
        = (choice cls p h0 h1).expect (fun ω => scaled (sel cls Y i ω) g e.1 e.2) - Y e.1 e.2 := by
      unfold dev; rw [expect_sub', expect_const']
    linarith
  rw [← h3]
  simp only [X1_qf]
  rw [show (fun ω : (choice cls p h0 h1).Outcome => scaled (sel cls Y i ω) g e.1 e.2 * (u (.inl e.1) - u (.inr e.2)) ^ 2)
    = fun ω => (u (.inl e.1) - u (.inr e.2)) ^ 2 * scaled (sel cls Y i ω) g e.1 e.2 from funext fun ω => mul_comm _ _, expect_cmul, mul_comm]

/-! ## The squares `H_x ^ 2` -/

/-- The vector of the linear form `lap M · z`. -/
def lapVec (M : α → β → ℝ) (z : α ⊕ β) : α ⊕ β → ℝ :=
  Sum.elim (fun x => Sum.elim (fun x' => if x' = x then ∑ y, M x y else 0) fun y => -M x y)
    (fun y => Sum.elim (fun x => -M x y) fun y' => if y' = y then ∑ x, M x y else 0) z

lemma lapVec_dot (M : α → β → ℝ) (z : α ⊕ β) (u : α ⊕ β → ℝ) : lapVec M z ⬝ᵥ u = lap M u z := by
  rcases z with x | y
  · simp only [lapVec, lap, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      neg_mul, sum_neg_distrib, mul_sub, sum_sub_distrib, sum_mul]
    ring
  · simp only [lapVec, lap, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      neg_mul, sum_neg_distrib, mul_sub, sum_sub_distrib, sum_mul]
    ring

def X2 (cls : E → Q) (Y : α → β → ℝ) (g : ℝ) (i : α × β → E) (z : α ⊕ β) (ω : Q → Option E) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  (1 : ℝ) • vecMulVec (lapVec (dev cls Y g i ω) z) (lapVec (dev cls Y g i ω) z)

lemma X2_qf (z : α ⊕ β) (ω : Q → Option E) (u : α ⊕ β → ℝ) : qf (X2 cls Y g i z ω) u = lap (dev cls Y g i ω) u z ^ 2 := by
  unfold qf X2; rw [quad_smul_vec, lapVec_dot, one_mul]

/-- The entries at a place. -/
def at' (z : α ⊕ β) (x : α) (y : β) : Prop := .inl x = z ∨ .inr y = z

instance (z : α ⊕ β) (x : α) (y : β) : Decidable (at' z x y) := by unfold at'; infer_instance

lemma lapVec_congr {M M' : α → β → ℝ} {z : α ⊕ β} (h : ∀ x y, at' z x y → M x y = M' x y) : lapVec M z = lapVec M' z := by
  rcases z with x | y
  · have : ∀ y, M x y = M' x y := fun y => h x y (Or.inl rfl)
    simp only [lapVec, Sum.elim_inl, this]
  · have : ∀ x, M x y = M' x y := fun x => h x y (Or.inr rfl)
    simp only [lapVec, Sum.elim_inr, this]

lemma dev_abs (hY : Bistochastic₂ Y) (g1 : 1 ≤ g) (ω : Q → Option E) (x : α) (y : β) : |dev cls Y g i ω x y| ≤ 1 := by
  have a1 := scaled_nonneg (A := sel cls Y i ω) (g := g) (by linarith) x y
  have a2 := scaled_le (A := sel cls Y i ω) g1 x y
  have a3 := hY.nonneg x y
  have a4 : Y x y ≤ 1 := by rw [← hY.row x]; exact single_le_sum (fun y _ => hY.nonneg x y) (mem_univ y)
  exact abs_le.2 ⟨by unfold dev; linarith, by unfold dev; linarith⟩

/-- A crude bound of `H_z ^ 2` by the mass near `z`. -/
lemma local_sq {γ : Type} (N : Finset γ) {d : ℕ} (hN : #N ≤ d) (m u : γ → ℝ) (r S : ℝ) (hm : ∀ y ∈ N, |m y| ≤ 1) (hr : r ^ 2 ≤ S) (hS : ∑ y ∈ N, u y ^ 2 ≤ S) :
    (∑ y ∈ N, m y * (r - u y)) ^ 2 ≤ 2 * d * (d + 1) * S := by
  have S0 : 0 ≤ S := (sq_nonneg r).trans hr
  have hN' : (#N : ℝ) ≤ d := by exact_mod_cast hN
  have h1 := sq_sum_le_card_mul_sum_sq (s := N) (f := fun y => m y * (r - u y))
  have h2 : ∑ y ∈ N, (m y * (r - u y)) ^ 2 ≤ ∑ y ∈ N, (2 * r ^ 2 + 2 * u y ^ 2) := by
    refine sum_le_sum fun y hy => ?_
    have a : m y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hm y hy)
    calc (m y * (r - u y)) ^ 2 = m y ^ 2 * (r - u y) ^ 2 := by ring
      _ ≤ 1 * (r - u y) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg (r + u y)]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h2
  have h3 : ∑ y ∈ N, (m y * (r - u y)) ^ 2 ≤ 2 * (d + 1) * S := by
    have := mul_le_mul hN' (mul_le_mul_of_nonneg_left hr zero_le_two) (by positivity) (Nat.cast_nonneg d)
    nlinarith
  calc _ ≤ _ := h1
    _ ≤ (d : ℝ) * (2 * (d + 1) * S) := mul_le_mul hN' h3 (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

lemma lap_local (hY : Bistochastic₂ Y) (g1 : 1 ≤ g) {d : ℕ} (hd : ∀ u, #(near Y u) ≤ d) (ω : Q → Option E) (z : α ⊕ β) (u : α ⊕ β → ℝ) :
    lap (dev cls Y g i ω) u z ^ 2 ≤ 2 * d * (d + 1) * ∑ v ∈ near Y z, u v ^ 2 := by
  classical
  have hz : u z ^ 2 ≤ ∑ v ∈ near Y z, u v ^ 2 := single_le_sum (f := fun v => u v ^ 2) (fun _ _ => sq_nonneg _) (near_self hY z)
  rcases z with x | y
  · set N := univ.filter fun y => Y x y ≠ 0 with hN
    have sub : N.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ near Y (.inl x) := fun v hv => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hv
      exact (near_of hY (mem_filter.1 hy).2).1
    have e : lap (dev cls Y g i ω) u (.inl x) = ∑ y ∈ N, dev cls Y g i ω x y * (u (.inl x) - u (.inr y)) := by
      simp only [lap, Sum.elim_inl]
      refine (sum_subset (subset_univ N) fun y _ hy => ?_).symm
      rw [dev_zero (by by_contra c; exact hy (mem_filter.2 ⟨mem_univ _, c⟩)), zero_mul]
    rw [e]
    refine local_sq N (by rw [← card_map]; exact (card_le_card sub).trans (hd _)) _ (fun y => u (.inr y)) _ _ (fun y _ => dev_abs hY g1 ω x y) hz ?_
    have := sum_map N ⟨Sum.inr, Sum.inr_injective⟩ fun v : α ⊕ β => u v ^ 2
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  · set N := univ.filter fun x => Y x y ≠ 0 with hN
    have sub : N.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ near Y (.inr y) := fun v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
      exact (near_of hY (mem_filter.1 hx).2).2
    have e : lap (dev cls Y g i ω) u (.inr y) = ∑ x ∈ N, dev cls Y g i ω x y * (u (.inr y) - u (.inl x)) := by
      simp only [lap, Sum.elim_inr]
      refine (sum_subset (subset_univ N) fun x _ hx => ?_).symm
      rw [dev_zero (by by_contra c; exact hx (mem_filter.2 ⟨mem_univ _, c⟩)), zero_mul]
    rw [e]
    refine local_sq N (by rw [← card_map]; exact (card_le_card sub).trans (hd _)) _ (fun x => u (.inl x)) _ _ (fun x _ => dev_abs hY g1 ω x y) hz ?_
    have := sum_map N ⟨Sum.inl, Sum.inl_injective⟩ fun v : α ⊕ β => u v ^ 2
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

lemma forms2 (hY : Bistochastic₂ Y) (g1 : 1 ≤ g) {d n : ℕ} {C m : ℝ} (hd : ∀ u, #(near Y u) ≤ d) (Cd : 2 * (d : ℝ) * (d + 1) ≤ (n : ℝ) ^ C)
    (hq : ∀ q, (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ m) (Cm : m * 2 ≤ (n : ℝ) ^ C) :
    LocalForms C n (choice cls p h0 h1) (X2 cls Y g i) (near Y) (fun z => readsOf cls Y i (at' z)) := by
  classical
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have Cd' : (d : ℝ) ≤ (n : ℝ) ^ C := by nlinarith
  refine ⟨fun z ω => psd_square zero_le_one _, fun z ω ω' h => ?_, ⟨fun z => ?_, fun q => ?_⟩, fun z ω u => ?_, fun z => ?_, fun z => ?_⟩
  · unfold X2
    rw [lapVec_congr fun x y hxy => dev_congr (g := g) (S := at' z) (fun q hq => h q hq) hxy]
  · have h := card_reads (cls := cls) (i := i) hY hd (S := at' z) {z} fun x y h => by
      rcases h with h | h
      · exact Or.inl (mem_singleton.2 h)
      · exact Or.inr (mem_singleton.2 h)
    rw [card_singleton, one_mul] at h
    have h' : (#(readsOf cls Y i (at' z)) : ℝ) ≤ 2 * d := by exact_mod_cast h
    nlinarith
  · have h := sum_reads (cls := cls) (Y := Y) (i := i) (at' (α := α) (β := β)) (fun _ => 1) (fun _ => zero_le_one) q (r := 2) zero_le_two (hq q) fun x y _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : (univ.filter fun z => at' z x y) ⊆ ({.inl x, .inr y} : Finset (α ⊕ β)) := fun z hz => by
        rcases (mem_filter.1 hz).2 with h | h <;> simp [← h]
      exact_mod_cast (card_le_card this).trans card_le_two
    rw [sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans Cm
  · rw [X2_qf]
    exact (lap_local hY g1 hd ω z u).trans (mul_le_mul_of_nonneg_right Cd (sum_nonneg fun _ _ => sq_nonneg _))
  · exact le_trans (by exact_mod_cast hd z) Cd'
  · refine le_trans ?_ Cd'
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (hd z))
    exact (near_symm _ _).1 (mem_filter.1 hv).2

/-- The expectation of `∑ H_z ^ 2`. -/
lemma X2_mean (H : Emb p Y g i) (u : α ⊕ β → ℝ) :
    ∑ z, (choice cls p h0 h1).expect (fun ω => qf (X2 cls Y g i z ω) u) ≤ 2 / g * En Y u := by
  have one : ∀ z, (choice cls p h0 h1).expect (fun ω => qf (X2 cls Y g i z ω) u)
      ≤ (∑ x, ∑ y, Y x y * (if at' z x y then u (.inl x) - u (.inr y) else 0) ^ 2) / g := by
    intro z
    refine le_trans (le_of_eq ((choice cls p h0 h1).expect_congr fun ω => ?_)) (dev_var (cls := cls) (h0 := h0) (h1 := h1) H _)
    rw [X2_qf]
    rcases z with x | y
    · congr 1
      rw [sum_eq_single x (fun x' _ hx => sum_eq_zero fun y _ => by rw [if_neg (by simp [at', hx]), zero_mul]) (by simp)]
      simp only [lap, Sum.elim_inl]
      exact sum_congr rfl fun y _ => by rw [if_pos (show at' (.inl x) x y from Or.inl rfl)]; ring
    · rw [← neg_sq]
      congr 1
      have : ∀ x, ∑ y', (if at' (.inr y : α ⊕ β) x y' then u (.inl x) - u (.inr y') else 0) * dev cls Y g i ω x y'
          = (u (.inl x) - u (.inr y)) * dev cls Y g i ω x y := fun x => by
        rw [sum_eq_single y (fun y' _ hy => by rw [if_neg (by simp [at', hy]), zero_mul]) (by simp), if_pos (show at' (.inr y) x y from Or.inr rfl)]
      rw [sum_congr rfl fun x _ => this x]
      simp only [lap, Sum.elim_inr, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by ring
  refine (sum_le_sum fun z _ => one z).trans (le_of_eq ?_)
  rw [← sum_div, div_mul_eq_mul_div]
  congr 1
  rw [sum_comm]
  unfold En
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_sum_type]
  have a1 : ∑ x' : α, Y x y * (if at' (.inl x' : α ⊕ β) x y then u (.inl x) - u (.inr y) else 0) ^ 2 = Y x y * (u (.inl x) - u (.inr y)) ^ 2 := by
    rw [sum_eq_single x (fun x' _ hx => by rw [if_neg (by simp [at', Ne.symm hx])]; ring) (by simp), if_pos (show at' (.inl x) x y from Or.inl rfl)]
  have a2 : ∑ y' : β, Y x y * (if at' (.inr y' : α ⊕ β) x y then u (.inl x) - u (.inr y) else 0) ^ 2 = Y x y * (u (.inl x) - u (.inr y)) ^ 2 := by
    rw [sum_eq_single y (fun y' _ hy => by rw [if_neg (by simp [at', Ne.symm hy])]; ring) (by simp), if_pos (show at' (.inr y) x y from Or.inr rfl)]
  rw [a1, a2]; ring

/-- **The slow functions after the tests.** -/
theorem slow_good (a B D F c e ρ L' : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F) (hc : 0 ≤ c) (he : 0 ≤ e) (hρ : 0 < ρ)
    (hL' : 0 ≤ L') : ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (E Q : Type) [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] (cls : E → Q) (p : E → ℝ) (h0 : ∀ e, 0 ≤ p e)
      (h1 : ∀ q, ∑ e, (if cls e = q then p e else 0) ≤ 1) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Y : α → β → ℝ) (g : ℝ) (i : α × β → E), IsSector a B D F nn n Y → Emb p Y g i → 1 ≤ g →
      (∀ q, (#(univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ cls (i e) = q) : ℝ) ≤ (n : ℝ) ^ c) →
      ∀ J, PolyLaw e ρ n (choice cls p h0 h1) J →
        finalProb J (fun ω => ¬ ∀ u ∈ slowSpace (placeWalk Y) (1 / 2), ∑ x, u x = 0 →
          |En (dev cls Y g i ω) u| ≤ (n : ℝ) ^ (-F) * En Y u ∧ ∑ z, lap (dev cls Y g i ω) u z ^ 2 ≤ (2 / g + (n : ℝ) ^ (-F)) * En Y u)
          ≤ 2 * (n : ℝ) ^ (-L') := by
  intro nn
  set C := 2 * F + c + 5 with hC
  obtain ⟨n₀, hn₀⟩ := slow_forms a B D F C e ρ F L' ha hB hD hF (by positivity) he hρ hF hL' nn
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((ev_ge 2 (show 0 < a / 8 by linarith)).and (eventually_ge_atTop 2))
  refine ⟨max n₀ n₁, fun n hn E Q _ _ _ _ cls p h0 h1 α β _ _ _ _ Y g i hY H g1 hq J hJ => ?_⟩
  obtain ⟨b1, n2⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have θ : (n : ℝ) ^ (-a / 8) ≤ 1 / 2 := by
    rw [neg_div, Real.rpow_neg r0.le, one_div]
    exact inv_anti₀ two_pos b1
  set d := degN F n with hd
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast one_le_degN F n
  have d2 : (d : ℝ) ≤ (n : ℝ) ^ (F + 1) := degN_le hF n2
  have near' : ∀ u, #(near Y u) ≤ d := fun u => hY.near_card n1 u
  have dbl : ∀ {x y : ℝ}, x + 1 ≤ y → 2 * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := by
    intro x y h
    refine le_trans ?_ (rpow_mono n1 h)
    rw [Real.rpow_add r0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left r2 (rpow_pos n1 x).le
  have Cd : 2 * (d : ℝ) * (d + 1) ≤ (n : ℝ) ^ C := by
    have h1 : (d : ℝ) * d ≤ (n : ℝ) ^ (2 * F + 2) := by
      refine (mul_le_mul d2 d2 (by linarith) (rpow_pos n1 _).le).trans (le_of_eq ?_)
      rw [rpow_mul_rpow n1]; congr 1; ring
    have h2 := dbl (show 2 * F + 2 + 1 ≤ 2 * F + 3 by linarith)
    have h3 := dbl (show 2 * F + 3 + 1 ≤ C by rw [hC]; linarith)
    nlinarith
  have Cm : (n : ℝ) ^ c * 2 ≤ (n : ℝ) ^ C := by
    have := dbl (show c + 1 ≤ C by rw [hC]; linarith)
    linarith
  have F1 := hn₀ n ((le_max_left _ _).trans hn) α β Y hY _ J hJ _ (X1 cls Y g i) (T1 Y) (reads1 cls Y i)
    (forms1 hY.bisto g1 near' (by nlinarith) (by nlinarith) hq (by linarith [rpow_pos n1 c])) (1 / 2) θ (by norm_num)
  have F2 := hn₀ n ((le_max_left _ _).trans hn) α β Y hY _ J hJ _ (X2 cls Y g i) (near Y) (fun z => readsOf cls Y i (at' z))
    (forms2 hY.bisto g1 near' Cd hq Cm) (1 / 2) θ (by norm_num)
  have J0 : ∀ o, 0 ≤ J o := by obtain ⟨_, _, _, _, _, _, R⟩ := hJ; exact R.nonneg
  refine (finalProb_mono J0 fun o _ bad => ?_).trans ((finalProb_or J0 _ _).trans ((add_le_add F1 F2).trans_eq (by ring)))
  by_contra c
  rw [not_or, not_not, not_not] at c
  obtain ⟨c1, c2⟩ := c
  refine bad fun u hu u0 => ⟨?_, ?_⟩
  · have h := c1 u hu u0
    have e1 : ∑ k : α × β, qf (X1 cls Y g i k o.2.1) u - ∑ k : α × β, (choice cls p h0 h1).expect (fun ω => qf (X1 cls Y g i k ω) u) = En (dev cls Y g i o.2.1) u := by
      rw [sum_congr rfl fun k _ => X1_mean H k u, sum_congr rfl fun k _ => X1_qf k o.2.1 u, ← sum_sub_distrib, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold dev; ring
    rwa [e1] at h
  · have h := (abs_le.1 (c2 u hu u0)).2
    have h2 := X2_mean (cls := cls) (h0 := h0) (h1 := h1) H u
    rw [sum_congr rfl fun z _ => X2_qf z o.2.1 u] at h
    rw [add_mul]
    linarith

end

end Decomp.Thin
