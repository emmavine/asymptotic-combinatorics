module

public import Mathlib

/-!
# Lot B, first part: joint factorial moments and Poisson limits

* `tendsto_poisson`: if the joint factorial moments of finitely many integer variables, on finite uniform spaces, tend to
  those of independent Poisson variables and are geometrically bounded, the joint law converges.
* `urn`: the functional defined by the insertion process of parameter `1/2` on multisets, with its exact Stein identity
  `urn_count` and its factorial moments `urn_desc`.
-/

@[expose] public section


namespace Schedules

open Finset Filter
open scoped Topology Nat

/-! ## Poisson limits -/

/-- Inversion of the factorial moments. -/
theorem indicator_eq_sum (x r : ℕ) :
    (if x = r then (1 : ℝ) else 0) =
      ∑ j ∈ range (x + 1), (-1) ^ j / (r ! * j ! : ℝ) * (x.descFactorial (r + j) : ℝ) := by
  have hr : (r ! : ℝ) ≠ 0 := by positivity
  have e : ∀ j ∈ range (x + 1), (-1) ^ j / (r ! * j ! : ℝ) * (x.descFactorial (r + j) : ℝ) =
      (x.descFactorial r : ℝ) / r ! * ((-1) ^ j * ((x - r).choose j : ℝ)) := by
    intro j _
    have h1 : x.descFactorial (r + j) = (x - r).descFactorial j * x.descFactorial r := by
      have := Nat.descFactorial_mul_descFactorial (n := x) (Nat.le_add_right r j)
      rw [Nat.add_sub_cancel_left] at this
      exact this.symm
    have h2 : (x - r).descFactorial j = j ! * (x - r).choose j := Nat.descFactorial_eq_factorial_mul_choose _ _
    have hj : (j ! : ℝ) ≠ 0 := by positivity
    rw [h1, h2]; push_cast; field_simp
  rw [sum_congr rfl e, ← mul_sum]
  rcases lt_trichotomy x r with h | h | h
  · rw [if_neg h.ne, Nat.descFactorial_of_lt h]; simp
  · subst h
    have h3 : ∑ j ∈ range (x + 1), (-1 : ℝ) ^ j * ((x - x).choose j : ℝ) = 1 := by
      rw [Nat.sub_self, sum_eq_single_of_mem 0 (by simp) fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]; simp]
      simp
    rw [if_pos rfl, h3, Nat.descFactorial_self]; field_simp
  · rw [if_neg h.ne']
    have h3 : ∑ j ∈ range (x + 1), (-1 : ℝ) ^ j * ((x - r).choose j : ℝ) = 0 := by
      rw [← sum_subset (range_mono (by omega : x - r + 1 ≤ x + 1)) fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp]
      have := Int.alternating_sum_range_choose_of_ne (n := x - r) (by omega)
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
    rw [h3, mul_zero]

/-- The probability that a Poisson variable is `r`. -/
noncomputable def poi (lam : ℝ) (r : ℕ) : ℝ := Real.exp (-lam) * lam ^ r / r !

theorem hasSum_poi (lam : ℝ) (r : ℕ) : HasSum (fun j : ℕ => (-1) ^ j / (r ! * j ! : ℝ) * lam ^ (r + j)) (poi lam r) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-lam)).mul_left (lam ^ r / r !)
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : lam ^ r / r ! * Real.exp (-lam) = poi lam r := by unfold poi; ring
  rw [e] at h
  refine h.congr_fun fun j => ?_
  rw [neg_pow lam j, pow_add]; field_simp

/-- **Method of factorial moments**, for finitely many integer variables on finite uniform spaces. -/
theorem tendsto_poisson {Ω : ℕ → Type*} (P : ∀ n, Finset (Ω n)) (X : ∀ n, Ω n → ℕ → ℕ) (s : Finset ℕ) (lam Lam : ℕ → ℝ)
    (hLam : ∀ l, 0 ≤ Lam l)
    (h1 : ∀ t : ℕ → ℕ, Tendsto (fun n => (∑ ω ∈ P n, ∏ l ∈ s, ((X n ω l).descFactorial (t l) : ℝ)) / (P n).card) atTop
      (𝓝 (∏ l ∈ s, lam l ^ t l)))
    (h2 : ∀ (t : ℕ → ℕ) n, (∑ ω ∈ P n, ∏ l ∈ s, ((X n ω l).descFactorial (t l) : ℝ)) / (P n).card ≤ ∏ l ∈ s, Lam l ^ t l)
    (r : ℕ → ℕ) :
    Tendsto (fun n => (((P n).filter fun ω => ∀ l ∈ s, X n ω l = r l).card : ℝ) / (P n).card) atTop
      (𝓝 (∏ l ∈ s, poi (lam l) (r l))) := by
  classical
  -- `s₁`: variables already fixed; the others appear through their factorial moments
  have key : ∀ s₁ : Finset ℕ, s₁ ⊆ s → ∀ t : ℕ → ℕ,
      Tendsto (fun n => (∑ ω ∈ P n, (if ∀ l ∈ s₁, X n ω l = r l then (1 : ℝ) else 0) *
        ∏ l ∈ s \ s₁, ((X n ω l).descFactorial (t l) : ℝ)) / (P n).card) atTop
        (𝓝 ((∏ l ∈ s₁, poi (lam l) (r l)) * ∏ l ∈ s \ s₁, lam l ^ t l)) := by
    intro s₁
    induction s₁ using Finset.induction_on with
    | empty => intro _ t; simpa using h1 t
    | insert a s₁ ha ih =>
      intro hs t
      have has : a ∈ s := hs (mem_insert_self a s₁)
      have hs₁ : s₁ ⊆ s := (subset_insert a s₁).trans hs
      have ih := ih hs₁
      have hmem : a ∈ s \ s₁ := mem_sdiff.2 ⟨has, ha⟩
      have hsd : s \ insert a s₁ = (s \ s₁).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      -- moments with `r a + j` for the variable `a`
      let m : ℕ → ℕ → ℝ := fun n j => (∑ ω ∈ P n, (if ∀ l ∈ s₁, X n ω l = r l then (1 : ℝ) else 0) *
        ∏ l ∈ s \ s₁, ((X n ω l).descFactorial (Function.update t a (r a + j) l) : ℝ)) / (P n).card
      have split : ∀ (w : ℕ → ℕ → ℝ) (j : ℕ), ∏ l ∈ s \ s₁, w l (Function.update t a (r a + j) l) =
          w a (r a + j) * ∏ l ∈ s \ insert a s₁, w l (t l) := by
        intro w j
        rw [hsd, ← mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
      have hm0 : ∀ n j, 0 ≤ m n j := fun n j => by
        refine div_nonneg (sum_nonneg fun ω _ => mul_nonneg ?_ (prod_nonneg fun l _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        split_ifs <;> norm_num
      -- the expansion, for each `n`
      have hexp : ∀ n, (∑ ω ∈ P n, (if ∀ l ∈ insert a s₁, X n ω l = r l then (1 : ℝ) else 0) *
          ∏ l ∈ s \ insert a s₁, ((X n ω l).descFactorial (t l) : ℝ)) / (P n).card =
          ∑' j, (-1) ^ j / ((r a) ! * j ! : ℝ) * m n j := by
        intro n
        set R := (P n).sup (fun ω => X n ω a) + 1 with hR
        have hX : ∀ ω ∈ P n, X n ω a + 1 ≤ R := fun ω hω => Nat.succ_le_succ (le_sup (f := fun ω => X n ω a) hω)
        have hzero : ∀ j ∉ range R, (-1) ^ j / ((r a) ! * j ! : ℝ) * m n j = 0 := by
          intro j hj
          have hj : R ≤ j := by simpa using hj
          have : m n j = 0 := by
            simp only [m]
            rw [sum_eq_zero, zero_div]
            intro ω hω
            rw [split fun l q => ((X n ω l).descFactorial q : ℝ), Nat.descFactorial_of_lt (by have := hX ω hω; omega)]
            simp
          rw [this, mul_zero]
        rw [tsum_eq_sum hzero]
        simp only [m]
        rw [div_eq_mul_inv, sum_mul]
        simp only [div_eq_mul_inv _ ((P n).card : ℝ), mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun ω hω => ?_
        have e1 : (if ∀ l ∈ insert a s₁, X n ω l = r l then (1 : ℝ) else 0) =
            (if ∀ l ∈ s₁, X n ω l = r l then (1 : ℝ) else 0) * if X n ω a = r a then 1 else 0 := by
          by_cases hA : X n ω a = r a <;> by_cases hB : ∀ l ∈ s₁, X n ω l = r l <;> simp [hA, hB]
        have e2 : (if X n ω a = r a then (1 : ℝ) else 0) = ∑ j ∈ range R, (-1) ^ j / ((r a) ! * j ! : ℝ) *
            ((X n ω a).descFactorial (r a + j) : ℝ) := by
          rw [indicator_eq_sum]
          refine sum_subset (range_mono (hX ω hω)) fun j _ hj => ?_
          rw [Nat.descFactorial_of_lt (by have : X n ω a + 1 ≤ j := by simpa using hj
                                          omega)]
          simp
        rw [e1, e2, mul_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [split fun l q => ((X n ω l).descFactorial q : ℝ)]
        ring
      simp only [hexp]
      -- the bound
      have hbound : ∀ n j, ‖(-1) ^ j / ((r a) ! * j ! : ℝ) * m n j‖ ≤
          1 / (r a) ! * Lam a ^ (r a) * (∏ l ∈ s₁, 1) * (∏ l ∈ s \ insert a s₁, Lam l ^ t l) * (Lam a ^ j / j !) := by
        intro n j
        -- drop the indicators
        have h3 : m n j ≤ Lam a ^ (r a + j) * ∏ l ∈ s \ insert a s₁, Lam l ^ t l := by
          let t' : ℕ → ℕ := fun l => if l ∈ s₁ then 0 else Function.update t a (r a + j) l
          have h4 := h2 t' n
          have e3 : ∏ l ∈ s, Lam l ^ t' l = Lam a ^ (r a + j) * ∏ l ∈ s \ insert a s₁, Lam l ^ t l := by
            rw [← split fun l q => Lam l ^ q, ← prod_sdiff hs₁, prod_eq_one (s := s₁) fun l hl => by simp [t', hl], mul_one]
            exact prod_congr rfl fun l hl => by simp only [t', if_neg (mem_sdiff.1 hl).2]
          rw [e3] at h4
          refine le_trans ?_ h4
          refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
          have e4 : ∏ l ∈ s, ((X n ω l).descFactorial (t' l) : ℝ) =
              ∏ l ∈ s \ s₁, ((X n ω l).descFactorial (Function.update t a (r a + j) l) : ℝ) := by
            rw [← prod_sdiff hs₁, prod_eq_one (s := s₁) fun l hl => by simp [t', hl], mul_one]
            exact prod_congr rfl fun l hl => by simp only [t', if_neg (mem_sdiff.1 hl).2]
          rw [e4]
          refine mul_le_of_le_one_left (prod_nonneg fun l _ => Nat.cast_nonneg _) ?_
          split_ifs <;> norm_num
        rw [norm_mul, Real.norm_of_nonneg (hm0 n j), norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (r a) ! * j !)]
        calc _ ≤ 1 / ((r a) ! * j ! : ℝ) * (Lam a ^ (r a + j) * ∏ l ∈ s \ insert a s₁, Lam l ^ t l) := by gcongr
          _ = _ := by rw [pow_add, prod_const_one]; field_simp
      have hsum : Summable fun j : ℕ => 1 / (r a) ! * Lam a ^ (r a) * (∏ l ∈ s₁, 1) *
          (∏ l ∈ s \ insert a s₁, Lam l ^ t l) * (Lam a ^ j / j !) :=
        (Real.summable_pow_div_factorial (Lam a)).mul_left _
      have hlim : ∀ j, Tendsto (fun n => (-1) ^ j / ((r a) ! * j ! : ℝ) * m n j) atTop
          (𝓝 ((-1) ^ j / ((r a) ! * j ! : ℝ) * ((∏ l ∈ s₁, poi (lam l) (r l)) *
            (lam a ^ (r a + j) * ∏ l ∈ s \ insert a s₁, lam l ^ t l)))) := by
        intro j
        have h3 := ih (Function.update t a (r a + j))
        rw [split fun l q => lam l ^ q] at h3
        exact h3.const_mul _
      have hT := tendsto_tsum_of_dominated_convergence hsum hlim (Eventually.of_forall fun n j => hbound n j)
      have hval : ∑' j : ℕ, (-1) ^ j / ((r a) ! * j ! : ℝ) * ((∏ l ∈ s₁, poi (lam l) (r l)) *
          (lam a ^ (r a + j) * ∏ l ∈ s \ insert a s₁, lam l ^ t l)) =
          (∏ l ∈ insert a s₁, poi (lam l) (r l)) * ∏ l ∈ s \ insert a s₁, lam l ^ t l := by
        have h3 := ((hasSum_poi (lam a) (r a)).mul_right
          ((∏ l ∈ s₁, poi (lam l) (r l)) * ∏ l ∈ s \ insert a s₁, lam l ^ t l)).tsum_eq
        rw [prod_insert ha, mul_assoc, ← h3]
        exact tsum_congr fun j => by ring
      rwa [hval] at hT
  have h3 := key s subset_rfl fun _ => 0
  simp only [Finset.sdiff_self, prod_empty, mul_one] at h3
  refine h3.congr fun n => ?_
  rw [sum_boole]

/-! ## The insertion process on multisets -/

/-- One insertion: a new part `1`, or one of the parts `j` becomes `j + 1`, with weight `2 j`. -/
noncomputable def ins (f : Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  f (1 ::ₘ m) + (m.map fun j : ℕ => 2 * (j : ℝ) * f ((j + 1) ::ₘ m.erase j)).sum

/-- Total weight of `f` after `n` insertions. -/
noncomputable def urn : ℕ → (Multiset ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => (2 * n + 1) * urn n (ins f)

theorem ins_add (f g : Multiset ℕ → ℝ) : ins (fun m => f m + g m) = fun m => ins f m + ins g m := by
  funext m
  simp only [ins, mul_add, Multiset.sum_map_add]; ring

theorem ins_mul (c : ℝ) (f : Multiset ℕ → ℝ) : ins (fun m => c * f m) = fun m => c * ins f m := by
  funext m
  have : ∀ j : ℕ, 2 * (j : ℝ) * (c * f ((j + 1) ::ₘ m.erase j)) = c * (2 * j * f ((j + 1) ::ₘ m.erase j)) := fun j => by ring
  simp only [ins, this, Multiset.sum_map_mul_left]; ring

theorem urn_add (n : ℕ) (f g : Multiset ℕ → ℝ) : urn n (fun m => f m + g m) = urn n f + urn n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [urn, ins_add, ih, urn, urn]; ring

theorem urn_mul (n : ℕ) (c : ℝ) (f : Multiset ℕ → ℝ) : urn n (fun m => c * f m) = c * urn n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [urn, ins_mul, ih, urn]; ring

/-- Insertion after the addition of a part `l`. -/
theorem ins_cons (g : Multiset ℕ → ℝ) (l : ℕ) (m : Multiset ℕ) :
    ins g (l ::ₘ m) = ins (fun m => g (l ::ₘ m)) m + 2 * l * g ((l + 1) ::ₘ m) := by
  simp only [ins, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  have e : (m.map fun j : ℕ => 2 * (j : ℝ) * g ((j + 1) ::ₘ (l ::ₘ m).erase j)) =
      m.map fun j : ℕ => 2 * (j : ℝ) * g (l ::ₘ (j + 1) ::ₘ m.erase j) := by
    refine Multiset.map_congr rfl fun j hj => ?_
    have : (l ::ₘ m).erase j = l ::ₘ m.erase j := by
      by_cases h : l = j
      · subst h; rw [Multiset.erase_cons_head, Multiset.cons_erase hj]
      · exact Multiset.erase_cons_tail _ h
    rw [this, Multiset.cons_swap]
  rw [e, Multiset.cons_swap 1 l]; ring

/-- Insertion of the product with a number of parts. -/
theorem ins_count (g : Multiset ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) (m : Multiset ℕ) :
    ins (fun m => (m.count l : ℝ) * g m) m = (m.count l : ℝ) * ins g m
      - 2 * l * ((m.count l : ℝ) * g ((l + 1) ::ₘ m.erase l))
      + (if l = 1 then g (1 ::ₘ m) else 2 * ((l - 1 : ℕ) : ℝ) * ((m.count (l - 1) : ℝ) * g (l ::ₘ m.erase (l - 1)))) := by
  -- sums over the parts equal to a given one
  have hs : ∀ (a : ℕ) (w : ℕ → ℝ), (m.map fun j : ℕ => if j = a then w j else 0).sum = (m.count a : ℝ) * w a := by
    intro a w
    have e : (fun j => if j = a then w j else 0) = fun j => if j = a then w a else 0 := by
      funext j; split_ifs with h
      · rw [h]
      · rfl
    rw [e]
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      by_cases h : b = a
      · simp [h]; ring
      · simp [h, Ne.symm h]
  have hc : ∀ j ∈ m, (((j + 1) ::ₘ m.erase j).count l : ℝ) =
      m.count l - (if j = l then 1 else 0) + if j = l - 1 then 1 else 0 := by
    intro j hj
    rw [Multiset.count_cons]
    have h1 : (l = j + 1) ↔ (j = l - 1) := by omega
    simp only [h1]
    by_cases h : j = l
    · subst h
      have h2 := Multiset.count_pos.2 hj
      rw [Multiset.count_erase_self, if_pos rfl]
      push_cast [Nat.cast_sub h2]; ring
    · rw [Multiset.count_erase_of_ne (Ne.symm h), if_neg h]; push_cast; ring
  have e1 : (m.map fun j : ℕ => 2 * (j : ℝ) * ((((j + 1) ::ₘ m.erase j).count l : ℝ) * g ((j + 1) ::ₘ m.erase j))).sum =
      (m.count l : ℝ) * (m.map fun j : ℕ => 2 * (j : ℝ) * g ((j + 1) ::ₘ m.erase j)).sum
        - (m.map fun j : ℕ => if j = l then 2 * (j : ℝ) * g ((j + 1) ::ₘ m.erase j) else 0).sum
        + (m.map fun j : ℕ => if j = l - 1 then 2 * (j : ℝ) * g ((j + 1) ::ₘ m.erase j) else 0).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub, ← Multiset.sum_map_add]
    refine congrArg _ (Multiset.map_congr rfl fun j hj => ?_)
    rw [hc j hj]; split_ifs <;> ring
  have e2 : ((1 ::ₘ m).count l : ℝ) = m.count l + if l = 1 then 1 else 0 := by
    rw [Multiset.count_cons]; split_ifs <;> simp
  simp only [ins]
  rw [e1, hs l, hs (l - 1), e2]
  by_cases h : l = 1
  · subst h; simp; ring
  · have h3 : l - 1 + 1 = l := by omega
    rw [if_neg h, if_neg h, h3]; ring

/-- **Exact Stein identity** for the number of parts `l`. -/
theorem urn_count (n : ℕ) : ∀ (g : Multiset ℕ → ℝ) (l : ℕ), 1 ≤ l →
    2 * l * urn n (fun m => (m.count l : ℝ) * g m) = ((2 * n).descFactorial (2 * l) : ℝ) * urn (n - l) fun m => g (l ::ₘ m) := by
  induction n with
  | zero =>
    intro g l hl
    rw [Nat.descFactorial_of_lt (by omega)]
    simp [urn]
  | succ n ih =>
    intro g l hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    -- the three contributions
    have h1 := ih (ins g) l hl
    have h2 := ih (fun m => g ((l + 1) ::ₘ m.erase l)) l hl
    simp only [ins_cons, urn_add, urn_mul] at h1
    simp only [Multiset.erase_cons_head] at h2
    have h3 : urn n (fun m => if l = 1 then g (1 ::ₘ m) else
        2 * ((l - 1 : ℕ) : ℝ) * ((m.count (l - 1) : ℝ) * g (l ::ₘ m.erase (l - 1)))) =
        ((2 * n).descFactorial (2 * l - 2) : ℝ) * urn (n + 1 - l) fun m => g (l ::ₘ m) := by
      by_cases h : l = 1
      · subst h; simp
      · simp only [if_neg h]
        have h4 := ih (fun m => g (l ::ₘ m.erase (l - 1))) (l - 1) (by omega)
        simp only [Multiset.erase_cons_head] at h4
        rw [urn_mul, h4, show 2 * (l - 1) = 2 * l - 2 by omega, show n - (l - 1) = n + 1 - l by omega]
    have h4 : urn n (ins fun m => (m.count l : ℝ) * g m) = urn n (fun m => (m.count l : ℝ) * ins g m)
        - 2 * l * urn n (fun m => (m.count l : ℝ) * g ((l + 1) ::ₘ m.erase l))
        + ((2 * n).descFactorial (2 * l - 2) : ℝ) * urn (n + 1 - l) fun m => g (l ::ₘ m) := by
      rw [← h3, ← urn_mul, sub_eq_add_neg, ← neg_one_mul, ← urn_mul, ← urn_add, ← urn_add]
      congr 1
      funext m
      rw [ins_count g hl]; ring
    -- the numerical identity
    have h5 : ((2 * n).descFactorial (2 * l) : ℝ) * urn (n - l) (ins fun m => g (l ::ₘ m)) =
        ((2 * n).descFactorial (2 * l - 2) : ℝ) * (2 * n - 2 * l + 2) * urn (n + 1 - l) fun m => g (l ::ₘ m) := by
      rcases le_or_gt l n with hln | hln
      · have e1 : (2 * n).descFactorial (2 * l) = (2 * n - 2 * l + 1) * ((2 * n - 2 * l + 2) * (2 * n).descFactorial (2 * l - 2)) := by
          rw [show 2 * l = 2 * l - 2 + 1 + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ,
            show 2 * n - (2 * l - 2 + 1) = 2 * n - (2 * l - 2 + 1 + 1) + 1 by omega,
            show 2 * n - (2 * l - 2) = 2 * n - (2 * l - 2 + 1 + 1) + 2 by omega, show 2 * l - 2 + 1 + 1 - 2 = 2 * l - 2 by omega]
        have e2 : n + 1 - l = (n - l) + 1 := by omega
        have e3 : ((2 * n - 2 * l : ℕ) : ℝ) = 2 * n - 2 * l := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e1, e2, urn, Nat.cast_sub hln]
        push_cast [e3]; ring
      · rcases Nat.lt_or_ge (n + 1) l with h6 | h6
        · rw [Nat.descFactorial_of_lt (by omega), Nat.descFactorial_of_lt (by omega)]; simp
        · have : l = n + 1 := by omega
          rw [Nat.descFactorial_of_lt (by omega)]
          subst this; push_cast; ring
    have h6 : ((2 * (n + 1)).descFactorial (2 * l) : ℝ) = (2 * n + 2) * ((2 * n + 1) * (2 * n).descFactorial (2 * l - 2)) := by
      rw [show 2 * l = 2 * l - 2 + 1 + 1 by omega, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.succ_descFactorial_succ,
        Nat.succ_descFactorial_succ, show 2 * l - 2 + 1 + 1 - 2 = 2 * l - 2 by omega]
      push_cast; ring
    rw [urn, h4, h6]
    linear_combination (2 * (n : ℝ) + 1) * h1 - (2 * (n : ℝ) + 1) * (2 * l) * h2 + (2 * (n : ℝ) + 1) * h5

/-! ## Factorial moments of the insertion process -/

theorem urn_sum (n : ℕ) (f : Multiset ℕ → ℝ) : urn n (fun m => (m.sum : ℝ) * f m) = n * urn n f := by
  induction n generalizing f with
  | zero => simp [urn]
  | succ n ih =>
    have e : ins (fun m => (m.sum : ℝ) * f m) = fun m => (m.sum : ℝ) * ins f m + ins f m := by
      funext m
      have h1 : ∀ j ∈ m, 2 * (j : ℝ) * ((((j + 1) ::ₘ m.erase j).sum : ℝ) * f ((j + 1) ::ₘ m.erase j)) =
          (m.sum + 1 : ℝ) * (2 * (j : ℝ) * f ((j + 1) ::ₘ m.erase j)) := by
        intro j hj
        have h2 : ((j + 1) ::ₘ m.erase j).sum = m.sum + 1 := by
          have := congrArg Multiset.sum (Multiset.cons_erase hj)
          rw [Multiset.sum_cons] at this ⊢; omega
        rw [h2]; push_cast; ring
      simp only [ins]
      rw [Multiset.map_congr rfl h1, Multiset.sum_map_mul_left, Multiset.sum_cons]
      push_cast; ring
    rw [urn, e, urn_add, ih, urn]; push_cast; ring

theorem urn_one_succ (n : ℕ) : urn (n + 1) (fun _ => 1) = (2 * n + 1) ^ 2 * urn n fun _ => 1 := by
  have e : ins (fun _ => (1 : ℝ)) = fun m => 2 * ((m.sum : ℝ) * 1) + 1 := by
    funext m
    have : (m.map fun j : ℕ => 2 * (j : ℝ) * 1).sum = 2 * (m.sum : ℝ) := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons]; push_cast; ring
    simp only [ins, this]; ring
  rw [urn, e, urn_add, urn_mul, urn_sum]; ring

theorem urn_one_pos (n : ℕ) : 0 < urn n fun _ => 1 := by
  induction n with
  | zero => simp [urn]
  | succ n ih => rw [urn_one_succ]; positivity

/-- Product of falling factorials of numbers of parts. -/
noncomputable def desc (s : Finset ℕ) (t : ℕ → ℕ) (m : Multiset ℕ) : ℝ := ∏ l ∈ s, ((m.count l).descFactorial (t l) : ℝ)

theorem urn_desc (s : Finset ℕ) (hs : ∀ l ∈ s, 1 ≤ l) : ∀ (N : ℕ) (t : ℕ → ℕ), ∑ l ∈ s, t l = N → ∀ n : ℕ,
    (∏ l ∈ s, (2 * l : ℝ) ^ t l) * urn n (desc s t) =
      ((2 * n).descFactorial (2 * ∑ l ∈ s, l * t l) : ℝ) * urn (n - ∑ l ∈ s, l * t l) fun _ => 1 := by
  classical
  intro N
  induction N with
  | zero =>
    intro t ht n
    have h0 : ∀ l ∈ s, t l = 0 := fun l hl => (sum_eq_zero_iff.1 ht) l hl
    have h1 : ∑ l ∈ s, l * t l = 0 := sum_eq_zero fun l hl => by rw [h0 l hl, mul_zero]
    have h2 : desc s t = fun _ => 1 := by
      funext m; exact prod_eq_one fun l hl => by rw [h0 l hl]; simp
    rw [h1, h2, prod_eq_one fun l hl => by rw [h0 l hl, pow_zero]]; simp
  | succ N ih =>
    intro t ht n
    obtain ⟨a, ha, hta⟩ : ∃ a ∈ s, t a ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [sum_eq_zero hc] at ht; omega
    let t' : ℕ → ℕ := Function.update t a (t a - 1)
    have hta' : t' a + 1 = t a := by simp only [t', Function.update_self]; omega
    have ho : ∀ l ∈ s.erase a, t' l = t l := fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _
    have hN : ∑ l ∈ s, t' l = N := by
      have h5 : ∑ l ∈ s.erase a, t' l = ∑ l ∈ s.erase a, t l := sum_congr rfl ho
      have h6 : t a + ∑ l ∈ s.erase a, t l = ∑ l ∈ s, t l := add_sum_erase s t ha
      have h7 : t' a + ∑ l ∈ s.erase a, t' l = ∑ l ∈ s, t' l := add_sum_erase s t' ha
      omega
    have hS : ∑ l ∈ s, l * t l = a + ∑ l ∈ s, l * t' l := by
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ (fun l => l * t' l) ha, ← hta',
        sum_congr rfl fun l hl => by rw [← ho l hl]]; ring
    let g : Multiset ℕ → ℝ := fun m => ((m.count a - 1).descFactorial (t' a) : ℝ) *
      ∏ l ∈ s.erase a, ((m.count l).descFactorial (t l) : ℝ)
    have hg1 : desc s t = fun m => (m.count a : ℝ) * g m := by
      funext m
      simp only [desc, g]
      rw [← mul_prod_erase _ _ ha, ← hta', ← mul_assoc]
      congr 1
      rcases Nat.eq_zero_or_pos (m.count a) with h | h
      · rw [h]; simp
      · obtain ⟨c, hc⟩ : ∃ c, m.count a = c + 1 := ⟨m.count a - 1, by omega⟩
        rw [hc, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]; push_cast; ring
    have hg2 : (fun m => g (a ::ₘ m)) = desc s t' := by
      funext m
      simp only [desc, g]
      rw [← mul_prod_erase s _ ha, Multiset.count_cons_self, Nat.add_sub_cancel]
      congr 1
      refine prod_congr rfl fun l hl => ?_
      rw [Multiset.count_cons_of_ne (ne_of_mem_erase hl), ho l hl]
    have h1 := urn_count n g a (hs a ha)
    rw [hg2, ← hg1] at h1
    have h2 := ih t' hN (n - a)
    have h3 : ∏ l ∈ s, (2 * l : ℝ) ^ t l = 2 * a * ∏ l ∈ s, (2 * l : ℝ) ^ t' l := by
      rw [← mul_prod_erase _ _ ha, ← mul_prod_erase s (fun l => (2 * l : ℝ) ^ t' l) ha, ← hta', pow_succ,
        prod_congr rfl fun l hl => by rw [← ho l hl]]; ring
    have h4 : (2 * (n - a)).descFactorial (2 * ∑ l ∈ s, l * t' l) * (2 * n).descFactorial (2 * a) =
        (2 * n).descFactorial (2 * ∑ l ∈ s, l * t l) := by
      have := Nat.descFactorial_mul_descFactorial (n := 2 * n) (Nat.le_add_right (2 * a) (2 * ∑ l ∈ s, l * t' l))
      rw [Nat.add_sub_cancel_left] at this
      rw [hS, mul_add, ← this, Nat.mul_sub]
    rw [h3, ← h4, hS, ← Nat.sub_sub]
    push_cast
    calc _ = (∏ l ∈ s, (2 * l : ℝ) ^ t' l) * (2 * a * urn n (desc s t)) := by ring
      _ = ((2 * n).descFactorial (2 * a) : ℝ) * ((∏ l ∈ s, (2 * l : ℝ) ^ t' l) * urn (n - a) (desc s t')) := by
          rw [h1]; ring
      _ = _ := by rw [h2]; ring

/-- Correction factor of the factorial moments. -/
noncomputable def rho (n S : ℕ) : ℝ := ((2 * n).descFactorial (2 * S) : ℝ) * (urn (n - S) fun _ => 1) / urn n fun _ => 1

theorem rho_succ (n S : ℕ) : rho (n + 1) (S + 1) = (2 * n + 2) / (2 * n + 1) * rho n S := by
  have h0 := urn_one_pos n
  unfold rho
  rw [show 2 * (S + 1) = 2 * S + 1 + 1 by ring, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.succ_descFactorial_succ,
    Nat.succ_descFactorial_succ, Nat.add_sub_add_right, urn_one_succ]
  push_cast; field_simp; ring

theorem rho_zero (n : ℕ) : rho n 0 = 1 := by
  unfold rho; simp [(urn_one_pos n).ne']

theorem rho_le (S : ℕ) : ∀ n, rho n S ≤ 2 ^ S := by
  induction S with
  | zero => intro n; rw [rho_zero, pow_zero]
  | succ S ih =>
    intro n
    cases n with
    | zero => unfold rho; rw [Nat.descFactorial_of_lt (by omega)]; simp
    | succ n =>
      rw [rho_succ, pow_succ, mul_comm (2 ^ S : ℝ)]
      have h1 : 0 ≤ rho n S := by
        unfold rho
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (urn_one_pos _).le) (urn_one_pos _).le
      have h2 : (2 * n + 2 : ℝ) / (2 * n + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact mul_le_mul h2 (ih n) h1 (by norm_num)

theorem tendsto_rho (S : ℕ) : Tendsto (fun n => rho n S) atTop (𝓝 1) := by
  induction S with
  | zero => simp only [rho_zero]; exact tendsto_const_nhds
  | succ S ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [rho_succ]
    have h1 : Tendsto (fun n : ℕ => (2 * n + 2 : ℝ) / (2 * n + 1)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => by show n ≤ 2 * n + 1; omega) tendsto_id)
      rw [add_zero] at h2
      refine h2.congr fun n => ?_
      push_cast; field_simp; ring
    simpa using h1.mul ih

/-- Normalised factorial moments. -/
theorem urn_desc_div (s : Finset ℕ) (hs : ∀ l ∈ s, 1 ≤ l) (t : ℕ → ℕ) (n : ℕ) :
    urn n (desc s t) / (urn n fun _ => 1) = (∏ l ∈ s, (1 / (2 * l) : ℝ) ^ t l) * rho n (∑ l ∈ s, l * t l) := by
  have h := urn_desc s hs _ t rfl n
  have h0 : ∏ l ∈ s, (2 * l : ℝ) ^ t l ≠ 0 := prod_ne_zero_iff.2 fun l hl => by
    have : (l : ℝ) ≠ 0 := by have := hs l hl; exact_mod_cast (by omega : l ≠ 0)
    positivity
  have h1 : ∏ l ∈ s, (1 / (2 * l) : ℝ) ^ t l = (∏ l ∈ s, (2 * l : ℝ) ^ t l)⁻¹ := by
    rw [← prod_inv_distrib]; exact prod_congr rfl fun l _ => by rw [one_div, inv_pow]
  unfold rho
  rw [h1, ← h]; field_simp

theorem tendsto_urn_desc (s : Finset ℕ) (hs : ∀ l ∈ s, 1 ≤ l) (t : ℕ → ℕ) :
    Tendsto (fun n => urn n (desc s t) / urn n fun _ => 1) atTop (𝓝 (∏ l ∈ s, (1 / (2 * l) : ℝ) ^ t l)) := by
  simp only [urn_desc_div s hs]
  simpa using (tendsto_rho _).const_mul (∏ l ∈ s, (1 / (2 * l) : ℝ) ^ t l)

theorem urn_desc_le (s : Finset ℕ) (hs : ∀ l ∈ s, 1 ≤ l) (t : ℕ → ℕ) (n : ℕ) :
    urn n (desc s t) / (urn n fun _ => 1) ≤ ∏ l ∈ s, (2 ^ l / (2 * l) : ℝ) ^ t l := by
  rw [urn_desc_div s hs]
  calc _ ≤ (∏ l ∈ s, (1 / (2 * l) : ℝ) ^ t l) * 2 ^ (∑ l ∈ s, l * t l) := by
        gcongr
        exact rho_le _ n
    _ = _ := by
        rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        exact prod_congr rfl fun l _ => by rw [pow_mul, ← mul_pow]; congr 1; ring

end Schedules
