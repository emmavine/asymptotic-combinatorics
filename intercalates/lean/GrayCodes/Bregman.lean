module

public import GrayCodes.Definitions

@[expose] public section

/-!
# Proof of the Brégman bound (`GrayCodes.BregmanBound`)

## Statement proved

For a relation `R : α → β → Prop` between two finite types, `good R` is the set of bijections `σ : α ≃ β` with `R a (σ a)` for
every `a`, `deg R a` is the number of `b` with `R a b`, and `g r = log (r!) / r` (with `g 0 = 0`). We show
(`GrayCodes.Bregman.claim_all`):

  `0 < #(good R) → log #(good R) ≤ ∑ a, g (deg R a)`,

that is, `per A ≤ ∏ᵢ (rᵢ!)^{1/rᵢ}` for the 0-1 matrix of `R`.

## Method

Induction on `|α|` (Schrijver's argument, 1978, in the form presented by Alon and Spencer, *The Probabilistic Method*), written
with logarithms:
* for every row `i`, `s = ∑_{j, R i j} N i j` where `N i j = #{σ ∈ good R | σ i = j}`, and the convexity of `x ↦ x log x`
  (Jensen) gives `s log s ≤ s log rᵢ + ∑_j N i j log N i j = s log rᵢ + ∑_{σ} log N i (σ i)`;
* `N i j` is the number of admissible bijections `α∖{i} ≃ β∖{j}` for the restricted relation, whose degrees are
  `r_k - [R k j]`: the induction hypothesis applies;
* for fixed `σ` and `k`, exactly `r_k - 1` indices `i ≠ k` satisfy `R k (σ i)`;
* the sum simplifies using `r g(r) = log r!` and `log r! = log r + log (r-1)!`.

The passage to `BregmanBound` uses that `g` is increasing (`r! ≤ r^r ≤ (r+1)^r`).
-/

set_option linter.unusedSectionVars false

namespace GrayCodes.Bregman

open Finset

noncomputable def g (r : ℕ) : ℝ := Real.log (r.factorial) / r

lemma mul_g (m : ℕ) : (m : ℝ) * g m = Real.log m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [g]
  · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold g; field_simp

lemma g_le_succ (r : ℕ) : g r ≤ g (r + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [g]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have key : Real.log r.factorial ≤ r * Real.log ((r:ℝ) + 1) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
    have h1 := Nat.factorial_le_pow r
    have h2 : r ^ r ≤ (r + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ r) r
    exact_mod_cast h1.trans h2
  unfold g
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    div_le_div_iff₀ hr' (by positivity)]
  push_cast
  nlinarith

lemma g_mono : Monotone g := monotone_nat_of_le_succ g_le_succ

lemma jensen_aux {ι : Type*} (T : Finset ι) (t : ι → ℝ) (ht : ∀ j ∈ T, 0 ≤ t j)
    (hT : 0 < T.card) (hA : 0 < ∑ j ∈ T, t j) :
    (∑ j ∈ T, t j) * Real.log (∑ j ∈ T, t j) ≤
      (∑ j ∈ T, t j) * Real.log T.card + ∑ j ∈ T, t j * Real.log (t j) := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT
  have h := Real.convexOn_mul_log.map_sum_le (t := T) (w := fun _ => 1 / (T.card : ℝ)) (p := t)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun j hj => ht j hj)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [Real.log_mul (by positivity) hA.ne', one_div, Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_inv_cancel_left₀ hc.ne'] at h'
  nlinarith [h']

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def good (R : α → β → Prop) [DecidableRel R] : Finset (α ≃ β) :=
  univ.filter fun σ => ∀ a, R a (σ a)

def deg (R : α → β → Prop) [DecidableRel R] (a : α) : ℕ := (univ.filter (R a)).card

def N (R : α → β → Prop) [DecidableRel R] (i : α) (j : β) : ℕ :=
  ((good R).filter fun σ => σ i = j).card

lemma mem_good (R : α → β → Prop) [DecidableRel R] (σ : α ≃ β) :
    σ ∈ good R ↔ ∀ a, R a (σ a) := by
  simp [good]

def ext (i : α) (j : β) (τ : {a // a ≠ i} ≃ {b // b ≠ j}) : α ≃ β :=
  (Equiv.optionSubtypeNe i).symm.trans ((Equiv.optionCongr τ).trans (Equiv.optionSubtypeNe j))

lemma ext_self (i : α) (j : β) (τ : {a // a ≠ i} ≃ {b // b ≠ j}) : ext i j τ i = j := by
  simp [ext]

lemma ext_ne (i : α) (j : β) (τ : {a // a ≠ i} ≃ {b // b ≠ j}) (a : α) (h : a ≠ i) :
    ext i j τ a = τ ⟨a, h⟩ := by
  simp [ext, Equiv.optionSubtypeNe_symm_of_ne h]

def res (i : α) (j : β) (σ : α ≃ β) (h : σ i = j) : {a // a ≠ i} ≃ {b // b ≠ j} :=
  σ.subtypeEquiv fun a => by subst h; exact σ.injective.ne_iff.symm

lemma res_apply (i : α) (j : β) (σ : α ≃ β) (h : σ i = j) (a : {a // a ≠ i}) :
    (res i j σ h a : β) = σ a := rfl

lemma card_restrict (R : α → β → Prop) [DecidableRel R] (i : α) (j : β) (hij : R i j) :
    (good (fun (a : {a // a ≠ i}) (b : {b // b ≠ j}) => R a b)).card = N R i j := by
  refine Finset.card_bij' (fun τ _ => ext i j τ)
    (fun σ hσ => res i j σ (Finset.mem_filter.1 hσ).2) ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [mem_good] at hτ
    refine Finset.mem_filter.2 ⟨(mem_good R _).2 fun a => ?_, ext_self i j τ⟩
    by_cases ha : a = i
    · subst ha; rw [ext_self]; exact hij
    · rw [ext_ne i j τ a ha]; exact hτ ⟨a, ha⟩
  · intro σ hσ
    have hσ' := (mem_good R σ).1 (Finset.mem_filter.1 hσ).1
    rw [mem_good]
    intro a; exact hσ' a
  · intro τ hτ
    refine Equiv.ext fun a => Subtype.ext ?_
    rw [res_apply, ext_ne i j τ a.1 a.2]
  · intro σ hσ
    refine Equiv.ext fun a => ?_
    by_cases ha : a = i
    · subst ha; rw [ext_self]; exact ((Finset.mem_filter.1 hσ).2).symm
    · rw [ext_ne i j _ a ha, res_apply]

lemma g_deg_restrict (R : α → β → Prop) [DecidableRel R] (i : α) (j : β) (k : {a // a ≠ i}) :
    g (deg (fun (a : {a // a ≠ i}) (b : {b // b ≠ j}) => R a b) k) =
      if R k j then g (deg R k - 1) else g (deg R k) := by
  have : deg (fun (a : {a // a ≠ i}) (b : {b // b ≠ j}) => R a b) k =
      ((univ.filter (R k)).erase j).card := by
    unfold deg
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext b
    simp [and_comm]
  rw [this, Finset.card_erase_eq_ite]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> rfl

def Claim (n : ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R], Fintype.card α = n → 0 < (good R).card →
      Real.log (good R).card ≤ ∑ a, g (deg R a)

lemma step_restrict {n : ℕ} (IH : Claim n) (R : α → β → Prop) [DecidableRel R]
    (hcard : Fintype.card α = n + 1) (i : α) (j : β) (hij : R i j) (hpos : 0 < N R i j) :
    Real.log (N R i j : ℝ) ≤
      ∑ k ∈ univ.erase i, (if R k j then g (deg R k - 1) else g (deg R k)) := by
  rw [← card_restrict R i j hij] at hpos ⊢
  have hc : Fintype.card {a // a ≠ i} = n := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
    rfl
  refine (IH _ _ (fun (a : {a // a ≠ i}) (b : {b // b ≠ j}) => R a b) hc hpos).trans (le_of_eq ?_)
  rw [Finset.sum_subtype (univ.erase i) (p := fun a => a ≠ i) (by simp)]
  exact Finset.sum_congr rfl fun k _ => g_deg_restrict R i j k

lemma card_eq_sum_N (R : α → β → Prop) [DecidableRel R] (i : α) :
    (good R).card = ∑ j ∈ univ.filter (R i), N R i j :=
  Finset.card_eq_sum_card_fiberwise (f := fun σ : α ≃ β => σ i) fun σ hσ => by
    simpa using (mem_good R σ).1 hσ i

lemma fiber_sum (R : α → β → Prop) [DecidableRel R] (i : α) :
    ∑ j ∈ univ.filter (R i), (N R i j : ℝ) * Real.log (N R i j) =
      ∑ σ ∈ good R, Real.log (N R i (σ i)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := good R) (t := univ.filter (R i))
    (g := fun σ => σ i) (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_good R σ).1 hσ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (N R i j))
    (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

lemma sum_erase_swap {γ : Type} [Fintype γ] [DecidableEq γ] (f : γ → γ → ℝ) :
    ∑ i, ∑ k ∈ univ.erase i, f i k = ∑ k, ∑ i ∈ univ.erase k, f i k := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma inner_sum (R : α → β → Prop) [DecidableRel R] (σ : α ≃ β) (hσ : ∀ a, R a (σ a))
    (k : α) :
    ∑ i ∈ univ.erase k, (if R k (σ i) then g (deg R k - 1) else g (deg R k)) =
      ((Fintype.card β : ℝ) - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial := by
  have hk : (if R k (σ k) then g (deg R k - 1) else g (deg R k)) = g (deg R k - 1) := by
    simp [hσ k]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hk]
  have hre : ∑ i, (if R k (σ i) then g (deg R k - 1) else g (deg R k)) =
      ∑ b, (if R k b then g (deg R k - 1) else g (deg R k)) :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [hre, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset β)) (R k)
  rw [Finset.card_univ] at h1
  have h1' : ((univ.filter (R k)).card : ℝ) + ((univ.filter fun b => ¬ R k b).card : ℝ) =
      Fintype.card β := by exact_mod_cast h1
  have e1 : ((univ.filter (R k)).card : ℝ) = deg R k := rfl
  have hd : 1 ≤ deg R k := Finset.card_pos.mpr ⟨σ k, by simp [hσ k]⟩
  have h2 := mul_g (deg R k - 1)
  rw [Nat.cast_sub hd, Nat.cast_one] at h2
  linear_combination h2 + (g (deg R k)) * h1' - (g (deg R k) - g (deg R k - 1)) * e1

lemma step {n : ℕ} (IH : Claim n) (R : α → β → Prop) [DecidableRel R]
    (hcard : Fintype.card α = n + 1) (hpos : 0 < (good R).card) :
    Real.log (good R).card ≤ ∑ a, g (deg R a) := by
  obtain ⟨σ0, hσ0⟩ := Finset.card_pos.mp hpos
  have hcardβ : Fintype.card β = n + 1 := (Fintype.card_congr σ0).symm.trans hcard
  have hdeg : ∀ k, 0 < deg R k := fun k =>
    Finset.card_pos.mpr ⟨σ0 k, by simp [(mem_good R σ0).1 hσ0 k]⟩
  set s : ℝ := ((good R).card : ℝ) with hs
  have hs0 : 0 < s := by rw [hs]; exact_mod_cast hpos
  -- (1) convexity inequality on each row
  have h1 : ∀ i, s * Real.log s ≤ s * Real.log (deg R i) +
      ∑ σ ∈ good R, Real.log (N R i (σ i)) := by
    intro i
    have hsum : s = ∑ j ∈ univ.filter (R i), (N R i j : ℝ) := by
      rw [hs, card_eq_sum_N R i, Nat.cast_sum]
    rw [← fiber_sum R i, hsum]
    exact jensen_aux _ _ (fun _ _ => Nat.cast_nonneg _) (hdeg i) (by rw [← hsum]; exact hs0)
  -- (2) induction hypothesis
  have h2 : ∀ σ ∈ good R, ∑ i, Real.log (N R i (σ i)) ≤
      ∑ k, (((n:ℝ) + 1 - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial) := by
    intro σ hσ
    have hσ' := (mem_good R σ).1 hσ
    calc ∑ i, Real.log (N R i (σ i))
        ≤ ∑ i, ∑ k ∈ univ.erase i, (if R k (σ i) then g (deg R k - 1) else g (deg R k)) := by
          refine Finset.sum_le_sum fun i _ => step_restrict IH R hcard i (σ i) (hσ' i) ?_
          exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
      _ = ∑ k, ∑ i ∈ univ.erase k, (if R k (σ i) then g (deg R k - 1) else g (deg R k)) :=
          sum_erase_swap (fun i k => if R k (σ i) then g (deg R k - 1) else g (deg R k))
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_sum R σ hσ' k, hcardβ]
          push_cast
          ring
  -- (3) summation over the rows
  have h3 : ((n:ℝ) + 1) * (s * Real.log s) ≤
      s * ∑ k, Real.log (deg R k) +
        s * ∑ k, (((n:ℝ) + 1 - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial) := by
    calc ((n:ℝ) + 1) * (s * Real.log s) = ∑ _i : α, s * Real.log s := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i, (s * Real.log (deg R i) + ∑ σ ∈ good R, Real.log (N R i (σ i))) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = s * ∑ k, Real.log (deg R k) + ∑ σ ∈ good R, ∑ i, Real.log (N R i (σ i)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
      _ ≤ s * ∑ k, Real.log (deg R k) + ∑ _σ ∈ good R,
            ∑ k, (((n:ℝ) + 1 - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial) := by
          exact add_le_add (le_refl _) (Finset.sum_le_sum fun σ hσ => h2 σ hσ)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← hs]
  -- (4) identity, row by row
  have h4 : ∀ k, Real.log (deg R k) +
      (((n:ℝ) + 1 - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial) =
        ((n:ℝ) + 1) * g (deg R k) := by
    intro k
    have hf : Real.log (deg R k).factorial =
        Real.log (deg R k) + Real.log (deg R k - 1).factorial := by
      rw [← Nat.mul_factorial_pred (hdeg k).ne', Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (hdeg k).ne')
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hm := mul_g (deg R k)
    linear_combination -hf - hm
  have h5 : ((n:ℝ) + 1) * (s * Real.log s) ≤ ((n:ℝ) + 1) * (s * ∑ k, g (deg R k)) := by
    calc _ ≤ _ := h3
      _ = s * ∑ k, (Real.log (deg R k) +
            (((n:ℝ) + 1 - deg R k) * g (deg R k) + Real.log (deg R k - 1).factorial)) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
      _ = _ := by
          rw [Finset.sum_congr rfl (fun k _ => h4 k), ← Finset.mul_sum]; ring
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  exact le_of_mul_le_mul_left h6 hs0

theorem claim_all (n : ℕ) : Claim n := by
  induction n with
  | zero =>
    intro α β _ _ _ _ R _ hcard hpos
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have h1 : (good R).card ≤ 1 :=
      Finset.card_le_one.mpr fun a _ b _ => Equiv.ext fun x => isEmptyElim x
    have h2 : (good R).card = 1 := by omega
    simp [h2]
  | succ n IH =>
    intro α β _ _ _ _ R _ hcard hpos
    exact step IH R hcard hpos

end GrayCodes.Bregman

open GrayCodes.Bregman in
/-- **Brégman bound** in the form `GrayCodes.BregmanBound`: if every row of `R` has at most `d` ones (`d > 0`), the number of
permutations `σ` with `R a (σ a)` for every `a` is at most `(d!)^{|α|/d}`. -/
theorem GrayCodes.bregmanBound_proved : GrayCodes.BregmanBound := by
  intro α _ _ R _ d hd hrow
  have hS : (Finset.univ.filter fun σ : Equiv.Perm α => ∀ a, R a (σ a)) = good R := rfl
  rw [hS]
  rcases Nat.eq_zero_or_pos (good R).card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  have hlog := claim_all (Fintype.card α) α α R rfl hpos
  have hle : ∑ a, g (deg R a) ≤ (Fintype.card α : ℝ) * g d := by
    calc ∑ a, g (deg R a) ≤ ∑ _a : α, g d := Finset.sum_le_sum fun a _ => g_mono (hrow a)
      _ = (Fintype.card α : ℝ) * g d := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdpos : (0:ℝ) < ((d.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [← Real.exp_log (by exact_mod_cast hpos : (0:ℝ) < (good R).card),
    Real.rpow_def_of_pos hdpos]
  apply Real.exp_le_exp.mpr
  calc Real.log (good R).card ≤ (Fintype.card α : ℝ) * g d := hlog.trans hle
    _ = Real.log ((d.factorial : ℕ) : ℝ) * ((Fintype.card α : ℝ) / d) := by unfold g; ring
