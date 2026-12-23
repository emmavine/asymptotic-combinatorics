module

public import RibbonTilings.Process

/-!
# The entropy bound

`log_L_ge`: for every number `r` of cycles of `2 n` steps,
`log L ≥ 2 n r · V`, where `V` is the average entropy gained per step over one cycle.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

/-- Jensen's inequality for the logarithm, in the form used at each step. -/
lemma sum_mul_log_le {ι : Type*} (s : Finset ι) (p r : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i)
    (hr : ∀ i ∈ s, 0 < r i) (h1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * (Real.log (r i) - Real.log (p i)) ≤ Real.log (∑ i ∈ s, r i) := by
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at h1; exact absurd h1 zero_ne_one
    · exact h
  set R := ∑ i ∈ s, r i with hR
  have Rpos : 0 < R := sum_pos hr hne
  have key : ∀ i ∈ s, p i * (Real.log (r i) - Real.log (p i) - Real.log R) ≤ r i / R - p i := by
    intro i hi
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hr i hi) (mul_pos (hp i hi) Rpos))
    rw [Real.log_div (hr i hi).ne' (mul_pos (hp i hi) Rpos).ne',
      Real.log_mul (hp i hi).ne' Rpos.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hp i hi).le
    have e : p i * (r i / (p i * R) - 1) = r i / R - p i := by
      have := (hp i hi).ne'
      have := Rpos.ne'
      field_simp
    rw [e] at h3
    exact le_trans (le_of_eq (by ring)) h3
  have h4 := sum_le_sum key
  have e1 : ∑ i ∈ s, p i * (Real.log (r i) - Real.log (p i) - Real.log R)
      = (∑ i ∈ s, p i * (Real.log (r i) - Real.log (p i))) - Real.log R := by
    simp only [mul_sub _ _ (Real.log R)]
    rw [sum_sub_distrib, ← sum_mul, h1, one_mul]
  have e2 : ∑ i ∈ s, (r i / R - p i) = 0 := by
    rw [sum_sub_distrib, ← sum_div, ← hR, div_self Rpos.ne', h1, sub_self]
  rw [e1, e2] at h4
  linarith

/-! ## The decoder -/

/-- The weight given by the decoder to the bin `b`, when the neighbouring survivors have the bins
`L` and `R`. -/
noncomputable def guess (B : ℕ) (L R : Option ℤ) (b : ℤ) : ℝ :=
  if L = R ∧ L ≠ none then (if L = some b then 1 else 0)
  else (if L = some b then 1 / 3 else 0) + (if R = some b then 1 / 3 else 0) + 1 / (3 * B)

lemma guess_nonneg (B : ℕ) (L R : Option ℤ) (b : ℤ) : 0 ≤ guess B L R b := by
  unfold guess
  split_ifs <;> positivity

lemma sum_guess_le {B : ℕ} (hB : 0 < B) (L R : Option ℤ) :
    ∑ b ∈ Icc (1 : ℤ) B, guess B L R b ≤ 1 := by
  have one : ∀ (X : Option ℤ) (c : ℝ), 0 ≤ c →
      ∑ b ∈ Icc (1 : ℤ) B, (if X = some b then c else 0) ≤ c := by
    intro X c hc
    rcases X with _ | x
    · simp [hc]
    · simp only [Option.some.injEq]
      rw [sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact hc
  unfold guess
  split_ifs with h
  · exact one L 1 zero_le_one
  · rw [sum_add_distrib, sum_add_distrib]
    have h3 : ∑ _b ∈ Icc (1 : ℤ) B, (1 : ℝ) / (3 * B) = 1 / 3 := by
      rw [sum_const, Int.card_Icc, nsmul_eq_mul]
      have : ((B : ℤ) + 1 - 1).toNat = B := by omega
      rw [this]
      have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
      field_simp
    have h1 := one L (1 / 3) (by norm_num)
    have h2 := one R (1 / 3) (by norm_num)
    linarith

variable {n m B : ℕ} {C : Type} [Fintype C] (O : OneColour C m B)

/-- Number of colours other than `a` occupying the bin `b`. -/
def occup (g : ℕ → Bool) (a : Fin n) (Y : Fin n → C) (b : ℤ) : ℕ :=
  (univ.filter fun c => c ≠ a ∧ ∃ i, O.bins (g c.val) (Y c) i = b).card

variable {O}

lemma inbin_eq {g : ℕ → Bool} {Y : Fin n → C} {h} (v : Valid O g Y h) (a : Fin n) (b : ℤ) :
    inbin v a b = occup O g a Y b := by
  unfold inbin occup
  refine card_bij (fun k _ => (surv' v a k).2) (fun k hk => ?_) (fun k hk k' hk' e => ?_)
    (fun c hc => ?_)
  · rw [mem_filter] at hk
    obtain ⟨i, hi⟩ := v.mem ((spos h a).orderEmbOfFin (card_spos v a) k)
    refine mem_filter.2 ⟨mem_univ _, surv'_ne v a k, i, ?_⟩
    rw [← hk.2]; exact hi
  · rw [mem_filter] at hk hk'
    exact surv'_inj v a (Prod.ext (hk.2.trans hk'.2.symm) e)
  · obtain ⟨-, hca, i, hi⟩ := mem_filter.1 hc
    obtain ⟨j, hj⟩ := v.surj c i
    have : j ∈ Set.range ((spos h a).orderEmbOfFin (card_spos v a)) := by
      rw [range_orderEmbOfFin]
      exact (mem_spos a).2 (by rw [hj]; exact hca)
    obtain ⟨k, hk⟩ := this
    have e : surv' v a k = (O.bins (g c.val) (Y c) i, c) := by
      unfold surv'; rw [hk, hj]
    exact ⟨k, mem_filter.2 ⟨mem_univ _, by rw [e]; exact hi⟩, by rw [e]⟩

section Step

variable {g g' : ℕ → Bool} {Y : Fin n → C} {h : Fin (n * m) → ℤ × Fin n} (v : Valid O g Y h)
  (a : Fin n)

/-- Position of the `i`-th letter of colour `a` in the word `w`. -/
noncomputable def letterPos (w : Fin (n * m) → Fin n) (a : Fin n) (i : Fin m) : ℕ :=
  if h : (apos w a).card = m then ((apos w a).orderEmbOfFin h i).val else 0

noncomputable def nbL (w : Fin (n * m) → Fin n) (i : Fin m) : Option ℤ :=
  if h0 : 0 < letterPos w a i - i.val ∧ letterPos w a i - i.val - 1 < n * m - m then
    some (surv' v a ⟨letterPos w a i - i.val - 1, h0.2⟩).1
  else none

noncomputable def nbR (w : Fin (n * m) → Fin n) (i : Fin m) : Option ℤ :=
  if h0 : letterPos w a i - i.val < n * m - m then
    some (surv' v a ⟨letterPos w a i - i.val, h0⟩).1
  else none

/-- The decoder: it guesses the new state `c'` of the active colour from the new word. -/
noncomputable def dec (s : Bool) (w : Fin (n * m) → Fin n) (c' : C) : ℝ :=
  ∏ i, guess B (nbL v a w i) (nbR v a w i) (O.bins s c' i)

lemma dec_nonneg (s : Bool) (w : Fin (n * m) → Fin n) (c' : C) : 0 ≤ dec v a s w c' :=
  prod_nonneg fun _ _ => guess_nonneg _ _ _ _

lemma sum_dec_le (hB : 0 < B) (s : Bool) (w : Fin (n * m) → Fin n) :
    ∑ c', dec v a s w c' ≤ 1 := by
  classical
  set G : Fin m → ℤ → ℝ := fun i b => guess B (nbL v a w i) (nbR v a w i) b with hG
  have G0 : ∀ i b, 0 ≤ G i b := fun i b => guess_nonneg _ _ _ _
  calc ∑ c', dec v a s w c' = ∑ y ∈ univ.image (O.bins s), ∏ i, G i (y i) := by
        rw [sum_image fun x _ y _ e => O.bins_inj s e]
        rfl
    _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin m => Icc (1 : ℤ) B), ∏ i, G i (y i) := by
        refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
          prod_nonneg fun i _ => G0 _ _
        obtain ⟨c', -, rfl⟩ := mem_image.1 hy
        exact Fintype.mem_piFinset.2 fun i => mem_Icc.2 (O.bins_mem _ _ _)
    _ = ∏ i, ∑ b ∈ Icc (1 : ℤ) B, G i b := (prod_univ_sum _ _).symm
    _ ≤ 1 := prod_le_one₀ (fun i _ => sum_nonneg fun b _ => G0 _ _) fun i _ => sum_guess_le hB _ _

variable (y : Fin m → ℤ) (gp : Fin m → ℕ) (hy : StrictMono y)
  (hg : ∀ i, gp i ≤ inbin v a (y i))

/-- The colours of the new word. -/
noncomputable def newcol : Fin (n * m) → Fin n := fun j => (newword v a y gp hy hg j).2

lemma apos_newcol : apos (newcol v a y gp hy hg) a = newset v a y gp hg := by
  ext j
  rw [apos, mem_filter]
  simp only [mem_univ, true_and, newcol]
  constructor
  · intro hj
    by_contra hc
    unfold newword at hj
    rw [dif_neg hc] at hj
    exact surv'_ne v a _ hj
  · intro hj
    obtain ⟨i, -, rfl⟩ := mem_image.1 hj
    rw [newword_npos v a y gp hy hg i]

lemma letterPos_newcol (i : Fin m) :
    letterPos (newcol v a y gp hy hg) a i = before v a y gp i + i.val := by
  have hc : (apos (newcol v a y gp hy hg) a).card = m := by
    rw [apos_newcol, card_newset v a y gp hy hg]
  have e : (fun i => npos v a y gp hg i)
      = (apos (newcol v a y gp hy hg) a).orderEmbOfFin hc := by
    refine orderEmbOfFin_unique hc (fun i => ?_) (npos_strictMono v a y gp hy hg)
    rw [apos_newcol]; exact mem_image_of_mem _ (mem_univ _)
  unfold letterPos
  rw [dif_pos hc, ← congrFun e i]
  rfl

include hy hg in
/-- The decoder succeeds with a probability bounded below, according to the gap which was used. -/
lemma log_guess_ge (hB : 0 < B) (i : Fin m) :
    0 < guess B (nbL v a (newcol v a y gp hy hg) i) (nbR v a (newcol v a y gp hy hg) i) (y i) ∧
    -(Real.log 3 * (if gp i = 0 ∨ gp i = inbin v a (y i) then 1 else 0))
        - Real.log B * (if inbin v a (y i) = 0 then 1 else 0)
      ≤ Real.log (guess B (nbL v a (newcol v a y gp hy hg) i)
          (nbR v a (newcol v a y gp hy hg) i) (y i)) := by
  set c := below v a (y i) with hc
  set d := inbin v a (y i) with hd
  have cd := below_add_inbin_le v a (y i)
  rw [← hc, ← hd] at cd
  have σ : letterPos (newcol v a y gp hy hg) a i - i.val = c + gp i := by
    rw [letterPos_newcol]; unfold before; rw [← hc]; omega
  have lt_iff : ∀ k : Fin (n * m - m), k.val < c ↔ (surv' v a k).1 < y i := fun k =>
    lt_card_filter_iff (surv'_mono v a) (fun b => b < y i) (fun _ _ h1 h2 => lt_of_le_of_lt h1 h2) k
  have le_iff : ∀ k : Fin (n * m - m), k.val < c + d ↔ (surv' v a k).1 ≤ y i := by
    intro k
    have e : (univ.filter fun k => (surv' v a k).1 ≤ y i).card = c + d := by
      rw [hc, hd]; unfold below inbin
      rw [← card_union_of_disjoint, ← filter_or]
      · congr 1
        ext j; simp [le_iff_lt_or_eq]
      · exact disjoint_filter.2 fun k _ h1 h2 => by omega
    rw [← e]
    exact lt_card_filter_iff (surv'_mono v a) (fun b => b ≤ y i) (fun _ _ h1 h2 => h1.trans h2) k
  have eq_of : ∀ k : Fin (n * m - m), c ≤ k.val → k.val < c + d → (surv' v a k).1 = y i := by
    intro k h1 h2
    exact le_antisymm ((le_iff k).1 h2) (not_lt.1 fun h => absurd ((lt_iff k).2 h) (by omega))
  have hgi : gp i ≤ d := hg i
  have L_some : 0 < c + gp i → ∀ h : c + gp i - 1 < n * m - m,
      nbL v a (newcol v a y gp hy hg) i = some (surv' v a ⟨c + gp i - 1, h⟩).1 := by
    intro h1 h2
    unfold nbL
    rw [dif_pos (by rw [σ]; exact ⟨h1, h2⟩)]
    simp only [σ]
  have R_some : ∀ h : c + gp i < n * m - m,
      nbR v a (newcol v a y gp hy hg) i = some (surv' v a ⟨c + gp i, h⟩).1 := by
    intro h1
    unfold nbR
    rw [dif_pos (by rw [σ]; exact h1)]
    simp only [σ]
  set L := nbL v a (newcol v a y gp hy hg) i with hL
  set R := nbR v a (newcol v a y gp hy hg) i with hR
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have lB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB)
  have third : L = some (y i) ∨ R = some (y i) → 1 / 3 ≤ guess B L R (y i) := by
    intro h
    have pos : (0 : ℝ) ≤ 1 / (3 * B) := by positivity
    unfold guess
    by_cases h1 : L = R ∧ L ≠ none
    · rw [if_pos h1]
      have : L = some (y i) := by
        rcases h with h | h
        · exact h
        · exact h1.1.trans h
      rw [if_pos this]; norm_num
    · rw [if_neg h1]
      have z : ∀ (q : Prop) [Decidable q], (0 : ℝ) ≤ if q then 1 / 3 else 0 := by
        intro q _; split_ifs <;> norm_num
      rcases h with h | h
      · rw [if_pos h]
        have := z (R = some (y i))
        linarith
      · rw [if_pos h]
        have := z (L = some (y i))
        linarith
  by_cases hd0 : d = 0
  · have hg0 : gp i = 0 := by omega
    have ne : ¬ (L = R ∧ L ≠ none) := by
      rintro ⟨h1, h2⟩
      have c0 : 0 < c + gp i ∧ c + gp i - 1 < n * m - m := by
        by_contra hc'
        apply h2
        rw [hL]; unfold nbL
        rw [dif_neg (by rw [σ]; exact hc')]
      have c1 : c + gp i < n * m - m := by
        by_contra hc'
        apply h2
        rw [h1, hR]; unfold nbR
        rw [dif_neg (by rw [σ]; exact hc')]
      rw [L_some c0.1 c0.2, R_some c1, Option.some.injEq] at h1
      have a1 := (lt_iff ⟨c + gp i - 1, c0.2⟩).1 (by simp only; omega)
      have a2 : ¬ (surv' v a ⟨c + gp i, c1⟩).1 ≤ y i := fun h => by
        have := (le_iff _).2 h
        simp only at this
        omega
      omega
    have ge : 1 / (3 * (B : ℝ)) ≤ guess B L R (y i) := by
      unfold guess
      rw [if_neg ne]
      have : (0 : ℝ) ≤ if L = some (y i) then 1 / 3 else 0 := by split_ifs <;> norm_num
      have : (0 : ℝ) ≤ if R = some (y i) then 1 / 3 else 0 := by split_ifs <;> norm_num
      linarith
    have Bpos : (0 : ℝ) < B := by exact_mod_cast hB
    have pos : (0 : ℝ) < 1 / (3 * B) := by positivity
    refine ⟨lt_of_lt_of_le pos ge, ?_⟩
    have := Real.log_le_log pos ge
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) Bpos.ne'] at this
    rw [if_pos (Or.inl hg0), if_pos hd0]
    linarith
  · by_cases hend : gp i = 0 ∨ gp i = d
    · have h13 : 1 / 3 ≤ guess B L R (y i) := by
        refine third ?_
        rcases hend with h0 | h0
        · right
          have c1 : c + gp i < n * m - m := by omega
          rw [R_some c1, eq_of _ (by simp only; omega) (by simp only; omega)]
        · left
          have c1 : c + gp i - 1 < n * m - m := by omega
          rw [L_some (by omega) c1, eq_of _ (by simp only; omega) (by simp only; omega)]
      refine ⟨lt_of_lt_of_le (by norm_num) h13, ?_⟩
      have := Real.log_le_log (by norm_num) h13
      rw [one_div, Real.log_inv] at this
      rw [if_pos hend, if_neg hd0]
      linarith
    · have c1 : c + gp i - 1 < n * m - m := by omega
      have c2 : c + gp i < n * m - m := by omega
      have e1 : L = some (y i) := by
        rw [L_some (by omega) c1, eq_of _ (by simp only; omega) (by simp only; omega)]
      have e2 : R = some (y i) := by
        rw [R_some c2, eq_of _ (by simp only; omega) (by simp only; omega)]
      have : guess B L R (y i) = 1 := by
        unfold guess
        rw [e1, e2]; simp
      rw [this, if_neg hend, if_neg hd0]
      exact ⟨one_pos, by simp⟩

end Step

/-! ## Counting the legal histories -/

open Classical in
noncomputable def nexts (d : Bool) (a : ℕ) (w : BWord n m) : Finset (BWord n m) :=
  univ.filter fun w' => Balanced w' ∧ LegalStep d a w w'

/-- Number of legal continuations of `t` steps from the word `w` at time `k`. -/
noncomputable def Nh (δ : ℕ → Bool) : ℕ → ℕ → BWord n m → ℕ
  | 0, _, _ => 1
  | t + 1, k, w => ∑ w' ∈ nexts (δ k) (k % n) w, Nh δ t (k + 1) w'

lemma Nh_le_L (δ : ℕ → Bool) (t : ℕ) (w : BWord n m) (hw : Balanced w) :
    Nh δ t 0 w ≤ L n m δ t := by
  classical
  set HF : ℕ → (t : ℕ) → BWord n m → Finset (Fin (t + 1) → BWord n m) := fun k t w =>
    univ.filter fun h => h 0 = w ∧ (∀ i, Balanced (h i)) ∧
      ∀ i : Fin t, LegalStep (δ (k + i)) ((k + i) % n) (h i.castSucc) (h i.succ) with hHF
  have key : ∀ t k (w : BWord n m), Balanced w → Nh δ t k w ≤ (HF k t w).card := by
    intro t
    induction t with
    | zero =>
      intro k w hw
      refine card_pos.2 ⟨fun _ => w, mem_filter.2 ⟨mem_univ _, rfl, fun _ => hw, fun i => i.elim0⟩⟩
    | succ t ih =>
      intro k w hw
      set S := (nexts (δ k) (k % n) w).biUnion fun w' =>
        (HF (k + 1) t w').image fun h => (Fin.cons w h : Fin (t + 1 + 1) → BWord n m) with hS
      have sub : S ⊆ HF k (t + 1) w := by
        intro x hx
        obtain ⟨w', hw', hx⟩ := mem_biUnion.1 hx
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
        obtain ⟨-, h0, hb, hl⟩ := mem_filter.1 hh
        obtain ⟨-, -, hstep⟩ := mem_filter.1 hw'
        refine mem_filter.2 ⟨mem_univ _, Fin.cons_zero _ _, fun i => ?_, fun i => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hw
          · simpa using hb i
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa [h0] using hstep
          · have := hl i
            have e : k + 1 + (i : ℕ) = k + (i.succ : ℕ) := by rw [Fin.val_succ]; omega
            rw [e] at this
            simpa [← Fin.succ_castSucc] using this
      have card : S.card = ∑ w' ∈ nexts (δ k) (k % n) w, (HF (k + 1) t w').card := by
        rw [hS, card_biUnion]
        · exact sum_congr rfl fun w' _ =>
            card_image_of_injective _ fun y1 y2 e => (Fin.cons_inj.1 e).2
        · intro w1 _ w2 _ hne
          rw [Function.onFun, disjoint_left]
          intro x h1 h2
          obtain ⟨y1, hy1, rfl⟩ := mem_image.1 h1
          obtain ⟨y2, hy2, e⟩ := mem_image.1 h2
          have := (Fin.cons_inj.1 e).2
          subst this
          exact hne ((mem_filter.1 hy1).2.1.symm.trans (mem_filter.1 hy2).2.1)
      refine le_trans ?_ (card_le_card sub)
      rw [card]
      exact sum_le_sum fun w' hw' => ih (k + 1) w' (mem_filter.1 hw').2.1
  refine (key t 0 w hw).trans (card_le_card fun h hh => ?_)
  obtain ⟨-, -, hb, hl⟩ := mem_filter.1 hh
  rw [mem_histories]
  refine ⟨hb, fun i => ?_⟩
  have := hl i
  rwa [Nat.zero_add] at this

/-! ## The entropy of one step -/

section Main

variable (O) (hn : 0 < n)

def act (hn : 0 < n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩

/-- The schedule of the construction. -/
def sched' (n k : ℕ) : Bool := sgn n k (k % n)

/-- The entropy gained at time `k` in the state `Y`. -/
noncomputable def gain (k : ℕ) (Y : Fin n → C) : ℝ :=
  ∑ c', O.P (sched' n k) (Y (act hn k)) c' *
    (-Real.log (O.P (sched' n k) (Y (act hn k)) c') +
      ∑ i, (Real.log (occup O (sgn n k) (act hn k) Y (O.bins (!sched' n k) c' i) + 1)
        - Real.log 3 * (2 / (occup O (sgn n k) (act hn k) Y (O.bins (!sched' n k) c' i) + 1))
        - Real.log B * (if occup O (sgn n k) (act hn k) Y (O.bins (!sched' n k) c' i) = 0
            then 1 else 0)))

noncomputable def total : ℕ → ℕ → (Fin n → C) → ℝ
  | 0, _, _ => 0
  | t + 1, k, Y => gain O hn k Y + ∑ c', O.P (sched' n k) (Y (act hn k)) c' *
      total t (k + 1) (Function.update Y (act hn k) c')

variable {O}

/-- Jensen's inequality over the new state and the gaps. -/
lemma step_bound (hB : 0 < B) (k t : ℕ) (Y : Fin n → C) (h : Fin (n * m) → ℤ × Fin n)
    (v : Valid O (sgn n k) Y h)
    (ih : ∀ (Y' : Fin n → C) h', Valid O (sgn n (k + 1)) Y' h' →
      0 < Nh (sched' n) t (k + 1) (fun j => (h' j).2) ∧
        total O hn t (k + 1) Y' ≤ Real.log (Nh (sched' n) t (k + 1) fun j => (h' j).2)) :
    0 < Nh (sched' n) (t + 1) k (fun j => (h j).2) ∧
      total O hn (t + 1) k Y ≤ Real.log (Nh (sched' n) (t + 1) k fun j => (h j).2) := by
  classical
  set a := act hn k with ha
  set s := sched' n k with hs
  set x := Y a with hx
  have hsa : sgn n k a.val = s := rfl
  set d : C → Fin m → ℕ := fun c' i => inbin v a (O.bins (!s) c' i) with hd
  set Z : Finset (Σ _ : C, Fin m → ℕ) :=
    (univ.filter fun c' => 0 < O.P s x c').sigma fun c' =>
      Fintype.piFinset fun i => range (d c' i + 1) with hZ
  set p : (Σ _ : C, Fin m → ℕ) → ℝ :=
    fun z => O.P s x z.1 * ∏ i, (1 / ((d z.1 i : ℝ) + 1)) with hp
  have dpos : ∀ c' i, (0 : ℝ) < (d c' i : ℝ) + 1 := fun c' i => by positivity
  have gaps : ∀ z ∈ Z, 0 < O.P s x z.1 ∧ ∀ i, z.2 i ≤ inbin v a (O.bins (!s) z.1 i) := by
    intro z hz
    rw [hZ, mem_sigma, mem_filter] at hz
    refine ⟨hz.1.2, fun i => ?_⟩
    have := Fintype.mem_piFinset.1 hz.2 i
    simp only [mem_range, hd] at this
    omega
  set W : (Σ _ : C, Fin m → ℕ) → BWord n m := fun z =>
    if hz : ∀ i, z.2 i ≤ inbin v a (O.bins (!s) z.1 i) then
      newcol v a (O.bins (!s) z.1) z.2 (O.bins_mono _ _) hz
    else fun _ => a with hW
  have Weq : ∀ z ∈ Z, ∀ hz : ∀ i, z.2 i ≤ inbin v a (O.bins (!s) z.1 i),
      W z = newcol v a (O.bins (!s) z.1) z.2 (O.bins_mono _ _) hz := fun z _ hz => dif_pos hz
  have gsucc : ∀ c : Fin n, c ≠ a → sgn n (k + 1) c.val = sgn n k c.val := by
    intro c hc
    rw [sgn_succ hn c.isLt, if_neg]
    exact fun e => hc (Fin.ext e)
  have gact : sgn n (k + 1) a.val = !sgn n k a.val := by
    rw [sgn_succ hn a.isLt, if_pos]
    rfl
  -- every outcome is a legal continuation with a hidden word
  have out : ∀ z ∈ Z, W z ∈ nexts s (k % n) (fun j => (h j).2) ∧
      0 < Nh (sched' n) t (k + 1) (W z) ∧
      total O hn t (k + 1) (Function.update Y a z.1) ≤ Real.log (Nh (sched' n) t (k + 1) (W z)) := by
    intro z hz
    obtain ⟨hP, hgp⟩ := gaps z hz
    have v' := valid_newword (g' := sgn n (k + 1)) v a z.1 z.2 gsucc gact (O.bins_mono _ _) hgp
    have lg := legal_newword (g' := sgn n (k + 1)) v a z.1 z.2 gsucc gact (O.bins (!s) z.1) rfl
      (O.bins_mono _ _) hgp hP
    rw [Weq z hz hgp]
    refine ⟨mem_filter.2 ⟨mem_univ _, v'.balanced, lg⟩, ih _ _ v'⟩
  have pposZ : ∀ z ∈ Z, 0 < p z := fun z hz =>
    mul_pos (gaps z hz).1 (prod_pos fun i _ => one_div_pos.2 (dpos _ _))
  -- sums over the gaps
  have gapsum : ∀ (c' : C), ∑ gp ∈ Fintype.piFinset (fun i => range (d c' i + 1)),
      ∏ i, (1 / ((d c' i : ℝ) + 1)) = 1 := by
    intro c'
    rw [← prod_univ_sum (fun i => range (d c' i + 1)) (fun i _ => 1 / ((d c' i : ℝ) + 1))]
    refine prod_eq_one fun i _ => ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (dpos c' i).ne'
  have gapsum1 : ∀ (c' : C) (i : Fin m) (f : ℕ → ℝ),
      ∑ gp ∈ Fintype.piFinset (fun i => range (d c' i + 1)),
        (∏ i, (1 / ((d c' i : ℝ) + 1))) * f (gp i)
      = (∑ g ∈ range (d c' i + 1), f g) / ((d c' i : ℝ) + 1) := by
    intro c' i f
    set F : Fin m → ℕ → ℝ := fun j g => (1 / ((d c' j : ℝ) + 1)) * if j = i then f g else 1 with hF
    have e : ∀ gp : Fin m → ℕ, (∏ i, (1 / ((d c' i : ℝ) + 1))) * f (gp i) = ∏ j, F j (gp j) := by
      intro gp
      simp only [hF]
      rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => f (gp j)), if_pos (mem_univ _)]
    simp only [e]
    rw [← prod_univ_sum (fun j => range (d c' j + 1)) F, ← mul_prod_erase univ _ (mem_univ i)]
    have rest : ∏ j ∈ univ.erase i, ∑ g ∈ range (d c' j + 1), F j g = 1 := by
      refine prod_eq_one fun j hj => ?_
      simp only [hF, if_neg (ne_of_mem_erase hj), mul_one]
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      exact mul_one_div_cancel (dpos c' j).ne'
    rw [rest, mul_one]
    simp only [hF, if_true]
    rw [← mul_sum, one_div, inv_mul_eq_div]
  have sumZ : ∀ F : C → (Fin m → ℕ) → ℝ, ∑ z ∈ Z, p z * F z.1 z.2
      = ∑ c' ∈ univ.filter (fun c' => 0 < O.P s x c'), O.P s x c' *
        ∑ gp ∈ Fintype.piFinset (fun i => range (d c' i + 1)),
          (∏ i, (1 / ((d c' i : ℝ) + 1))) * F c' gp := by
    intro F
    rw [hZ, sum_sigma]
    refine sum_congr rfl fun c' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun gp _ => by simp only [hp]; ring
  have Ppos : ∀ F : C → ℝ, ∑ c' ∈ univ.filter (fun c' => 0 < O.P s x c'), O.P s x c' * F c'
      = ∑ c', O.P s x c' * F c' := by
    intro F
    refine sum_subset (filter_subset _ _) fun c' _ hc => ?_
    have : O.P s x c' = 0 := le_antisymm
      (not_lt.1 fun h => hc (mem_filter.2 ⟨mem_univ _, h⟩)) (O.P_nonneg _ _ _)
    rw [this, zero_mul]
  have p1 : ∑ z ∈ Z, p z = 1 := by
    have := sumZ fun _ _ => 1
    simp only [mul_one] at this
    rw [this, sum_congr rfl fun c' _ => by rw [gapsum, mul_one]]
    have h1 := Ppos fun _ => 1
    simp only [mul_one] at h1
    rw [h1, O.P_sum]
  -- the decoder
  set r : (Σ _ : C, Fin m → ℕ) → ℝ :=
    fun z => Nh (sched' n) t (k + 1) (W z) * dec v a (!s) (W z) z.1 with hr
  set E : (Σ _ : C, Fin m → ℕ) → ℝ := fun z =>
    ∑ i, (-(Real.log 3 * (if z.2 i = 0 ∨ z.2 i = d z.1 i then 1 else 0))
      - Real.log B * (if d z.1 i = 0 then 1 else 0)) with hE
  have decz : ∀ z ∈ Z, 0 < dec v a (!s) (W z) z.1 ∧
      E z ≤ Real.log (dec v a (!s) (W z) z.1) := by
    intro z hz
    obtain ⟨-, hgp⟩ := gaps z hz
    have key := fun i => log_guess_ge v a (O.bins (!s) z.1) z.2 (O.bins_mono _ _) hgp hB i
    rw [Weq z hz hgp]
    unfold dec
    refine ⟨prod_pos fun i _ => (key i).1, ?_⟩
    rw [Real.log_prod fun i _ => (key i).1.ne']
    exact sum_le_sum fun i _ => (key i).2
  have rpos : ∀ z ∈ Z, 0 < r z := fun z hz =>
    mul_pos (by exact_mod_cast (out z hz).2.1) (decz z hz).1
  have jensen := sum_mul_log_le Z p r pposZ rpos p1
  -- the sum of the weights is at most the number of continuations
  have weights : ∑ z ∈ Z, r z ≤ Nh (sched' n) (t + 1) k (fun j => (h j).2) := by
    have inj : Set.InjOn (fun z => (W z, z.1)) Z := by
      rintro ⟨c1, g1⟩ h1 ⟨c2, g2⟩ h2 e
      obtain ⟨eW, ec⟩ := Prod.mk.inj e
      simp only at ec
      subst ec
      have hg1 := (gaps _ h1).2
      have hg2 := (gaps _ h2).2
      rw [Weq _ h1 hg1, Weq _ h2 hg2] at eW
      have : g1 = g2 := by
        funext i
        have e1 := letterPos_newcol v a (O.bins (!s) c1) g1 (O.bins_mono _ _) hg1 i
        have e2 := letterPos_newcol v a (O.bins (!s) c1) g2 (O.bins_mono _ _) hg2 i
        rw [eW, e2] at e1
        unfold before at e1
        omega
      rw [this]
    have e1 : ∑ z ∈ Z, r z = ∑ q ∈ Z.image (fun z => (W z, z.1)),
        (Nh (sched' n) t (k + 1) q.1 : ℝ) * dec v a (!s) q.1 q.2 := by rw [sum_image inj]
    have sub : Z.image (fun z => (W z, z.1)) ⊆ nexts s (k % n) (fun j => (h j).2) ×ˢ univ := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
      exact mem_product.2 ⟨(out z hz).1, mem_univ _⟩
    rw [e1]
    refine (sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (dec_nonneg _ _ _ _ _)).trans ?_
    rw [sum_product]
    show _ ≤ ((∑ w' ∈ nexts s (k % n) (fun j => (h j).2), Nh (sched' n) t (k + 1) w' : ℕ) : ℝ)
    rw [Nat.cast_sum]
    refine sum_le_sum fun w' _ => ?_
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sum_dec_le v a hB _ _)
  have Zne : Z.Nonempty := by
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · rw [h0, sum_empty] at p1; exact absurd p1 zero_ne_one
    · exact h0
  have rsum : 0 < ∑ z ∈ Z, r z := sum_pos rpos Zne
  have Npos : 0 < Nh (sched' n) (t + 1) k (fun j => (h j).2) := by
    have : (0 : ℝ) < Nh (sched' n) (t + 1) k (fun j => (h j).2) := lt_of_lt_of_le rsum weights
    exact_mod_cast this
  refine ⟨Npos, le_trans ?_ (jensen.trans (Real.log_le_log rsum weights))⟩
  -- it remains to compare the two expectations
  have low : ∑ z ∈ Z, p z * (total O hn t (k + 1) (Function.update Y a z.1) + E z
        - Real.log (p z))
      ≤ ∑ z ∈ Z, p z * (Real.log (r z) - Real.log (p z)) := by
    refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (pposZ z hz).le
    have h1 : Real.log (r z) = Real.log (Nh (sched' n) t (k + 1) (W z))
        + Real.log (dec v a (!s) (W z) z.1) :=
      Real.log_mul (by exact_mod_cast (out z hz).2.1.ne') (decz z hz).1.ne'
    have := (out z hz).2.2
    have := (decz z hz).2
    linarith
  refine le_trans ?_ low
  -- compute the left-hand side
  set G : C → ℝ := fun c' => total O hn t (k + 1) (Function.update Y a c') - Real.log (O.P s x c')
  set H : C → Fin m → ℕ → ℝ := fun c' i g =>
    Real.log ((d c' i : ℝ) + 1) - Real.log 3 * (if g = 0 ∨ g = d c' i then 1 else 0)
      - Real.log B * (if d c' i = 0 then 1 else 0) with hH
  have split : ∀ z ∈ Z, p z * (total O hn t (k + 1) (Function.update Y a z.1) + E z
      - Real.log (p z)) = p z * (G z.1 + ∑ i, H z.1 i (z.2 i)) := by
    intro z hz
    congr 1
    have e : Real.log (p z) = Real.log (O.P s x z.1) - ∑ i, Real.log ((d z.1 i : ℝ) + 1) := by
      simp only [hp]
      rw [Real.log_mul (gaps z hz).1.ne' (prod_pos fun i _ => one_div_pos.2 (dpos _ _)).ne',
        Real.log_prod fun i _ => (one_div_pos.2 (dpos _ _)).ne']
      simp only [one_div, Real.log_inv, sum_neg_distrib, ← sub_eq_add_neg]
    have e2 : ∑ i, H z.1 i (z.2 i) = (∑ i, Real.log ((d z.1 i : ℝ) + 1)) + E z := by
      simp only [hE, hH]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, e2]
    simp only [G]
    ring
  rw [sum_congr rfl split, sumZ fun c' gp => G c' + ∑ i, H c' i (gp i)]
  have total_eq : total O hn (t + 1) k Y
      = ∑ c', O.P s x c' * (total O hn t (k + 1) (Function.update Y a c')
        + (-Real.log (O.P s x c') + ∑ i, (Real.log ((d c' i : ℝ) + 1)
          - Real.log 3 * (2 / ((d c' i : ℝ) + 1))
          - Real.log B * (if d c' i = 0 then 1 else 0)))) := by
    have od : ∀ c' i, occup O (sgn n k) a Y (O.bins (!s) c' i) = d c' i := fun c' i =>
      (inbin_eq v a _).symm
    show gain O hn k Y + ∑ c', O.P s x c' * total O hn t (k + 1) (Function.update Y a c') = _
    unfold gain
    simp only [← ha, ← hs, ← hx, od]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c' _ => by ring
  rw [total_eq, ← Ppos]
  refine sum_le_sum fun c' hc => mul_le_mul_of_nonneg_left ?_ (mem_filter.1 hc).2.le
  have expand : ∑ gp ∈ Fintype.piFinset (fun i => range (d c' i + 1)),
      (∏ i, (1 / ((d c' i : ℝ) + 1))) * (G c' + ∑ i, H c' i (gp i))
      = G c' + ∑ i, (∑ g ∈ range (d c' i + 1), H c' i g) / ((d c' i : ℝ) + 1) := by
    simp only [mul_add, mul_sum]
    rw [sum_add_distrib]
    congr 1
    · rw [← sum_mul, gapsum, one_mul]
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => gapsum1 c' i (H c' i)
  rw [expand]
  have each : ∀ i, Real.log ((d c' i : ℝ) + 1) - Real.log 3 * (2 / ((d c' i : ℝ) + 1))
      - Real.log B * (if d c' i = 0 then 1 else 0)
      ≤ (∑ g ∈ range (d c' i + 1), H c' i g) / ((d c' i : ℝ) + 1) := by
    intro i
    have count : ∑ g ∈ range (d c' i + 1), (if g = 0 ∨ g = d c' i then (1 : ℝ) else 0) ≤ 2 := by
      rw [sum_boole]
      have : (range (d c' i + 1)).filter (fun g => g = 0 ∨ g = d c' i) ⊆ {0, d c' i} := by
        intro g hg
        rw [mem_filter] at hg
        simpa using hg.2
      have := (card_le_card this).trans card_le_two
      exact_mod_cast this
    have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [le_div_iff₀ (dpos c' i)]
    have e : ∑ g ∈ range (d c' i + 1), H c' i g
        = ((d c' i : ℝ) + 1) * (Real.log ((d c' i : ℝ) + 1)
            - Real.log B * (if d c' i = 0 then 1 else 0))
          - Real.log 3 * ∑ g ∈ range (d c' i + 1), (if g = 0 ∨ g = d c' i then (1 : ℝ) else 0) := by
      simp only [hH]
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
        nsmul_eq_mul, ← mul_sum]
      push_cast; ring
    rw [e]
    have c2 : Real.log 3 * (2 / ((d c' i : ℝ) + 1)) * ((d c' i : ℝ) + 1) = Real.log 3 * 2 := by
      have := (dpos c' i).ne'
      field_simp
    have := mul_le_mul_of_nonneg_left count l3
    nlinarith
  have := sum_le_sum fun i (_ : i ∈ univ) => each i
  simp only [G]
  linarith

lemma total_le_log (hB : 0 < B) : ∀ t k (Y : Fin n → C) (h : Fin (n * m) → ℤ × Fin n),
    Valid O (sgn n k) Y h →
    0 < Nh (sched' n) t k (fun j => (h j).2) ∧
      total O hn t k Y ≤ Real.log (Nh (sched' n) t k fun j => (h j).2) := by
  intro t
  induction t with
  | zero => intro k Y h _; simp [Nh, total]
  | succ t ih => intro k Y h v; exact step_bound hn hB k t Y h v fun Y' h' v' => ih (k + 1) Y' h' v'

lemma total_le_log_L (hB : 0 < B) (t : ℕ) (Y : Fin n → C) :
    total O hn t 0 Y ≤ Real.log (L n m (sched' n) t) := by
  obtain ⟨h, v⟩ := exists_valid (O := O) (sgn n 0) Y
  obtain ⟨h1, h2⟩ := total_le_log hn hB t 0 Y h v
  refine h2.trans (Real.log_le_log (by exact_mod_cast h1) ?_)
  exact_mod_cast Nh_le_L _ t _ v.balanced

end Main

end RibbonTilings
