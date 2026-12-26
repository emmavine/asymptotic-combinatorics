module

public import LatinSeq.Counting.Few
public import LatinSeq.Moments.Step

@[expose] public section

/-!
# A regular graph seen through a perfect matching

A `j`-regular graph `G` with a perfect matching `σ` is written `Kᶜ ⊔ σ`, `K` of degree `n + 1 - j` containing `σ`.

* `sum_transfer`: the change of variables;
* `match_prob`: a uniform perfect matching of a dense regular graph contains `S` with probability `≤ (4/n)^|S|`;
* `nu_bound`: the part of `E Z` carried by a set of graphs, by the Cauchy-Schwarz inequality.
-/

namespace LatinSeq.MeanUpper

open Finset Equiv LatinSeq.Moments
open LatinSeq.Counting (mg inc mem_inc flip_mem regs_card_pos card_regs_compl sum_Z_symm)
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- The perfect matchings of `K`. -/
def PM (K : Bip n) : Finset (Perm (Fin n)) := univ.filter fun σ => ∀ v, K v (σ v)

lemma mem_PM {K : Bip n} {σ : Perm (Fin n)} : σ ∈ PM K ↔ ∀ v, K v (σ v) := by simp [PM]

lemma card_PM (K : Bip n) : (PM K).card = Z K := rfl

/-- The graph `K` is removed and `σ` is put back. -/
def G' (K : Bip n) (σ : Perm (Fin n)) : Bip n := Kᶜ ⊔ mg σ

lemma sum_inc (i : ℕ) (f : Bip n → Perm (Fin n) → ℝ) :
    ∑ p ∈ inc n i, f p.1 p.2 = ∑ G ∈ regs n i, ∑ σ ∈ PM G, f G σ := by
  unfold inc PM
  rw [sum_filter, sum_product]
  exact sum_congr rfl fun G _ => (sum_filter _ _).symm

lemma sum_transfer (hj : 1 ≤ j) (hjn : j ≤ n) (f : Bip n → ℝ) :
    ∑ G ∈ regs n j, (Z G : ℝ) * f G = ∑ K ∈ regs n (n + 1 - j), ∑ σ ∈ PM K, f (G' K σ) := by
  have h2 : n + 1 - j ≤ n := by omega
  have e : n + 1 - (n + 1 - j) = j := by omega
  rw [← sum_inc (n + 1 - j) fun K σ => f (G' K σ)]
  have e1 : ∑ G ∈ regs n j, (Z G : ℝ) * f G = ∑ p ∈ inc n j, f p.1 := by
    rw [sum_inc j fun G _ => f G]
    exact sum_congr rfl fun G _ => by rw [sum_const, nsmul_eq_mul, card_PM]
  rw [e1]
  refine sum_nbij' Counting.flip Counting.flip (fun p hp => (flip_mem hjn hp).1) (fun p hp => ?_)
    (fun p hp => (flip_mem hjn hp).2) (fun p hp => (flip_mem h2 hp).2) fun p hp => ?_
  · have := (flip_mem h2 hp).1
    rwa [e] at this
  · have := (flip_mem hjn hp).2
    exact congrArg f (congrArg Prod.fst this).symm

lemma G'_mem (hj : 1 ≤ j) (hjn : j ≤ n) {K : Bip n} (hK : K ∈ regs n (n + 1 - j)) {σ : Perm (Fin n)}
    (hσ : σ ∈ PM K) : G' K σ ∈ regs n j := by
  have h := (flip_mem (by omega : n + 1 - j ≤ n) (p := (K, σ)) (mem_inc.2 ⟨hK, mem_PM.1 hσ⟩)).1
  rw [show n + 1 - (n + 1 - j) = j by omega] at h
  exact (mem_inc.1 h).1

lemma compl_mem' (hj : 1 ≤ j) (hjn : j ≤ n) {K : Bip n} (hK : K ∈ regs n (n + 1 - j)) : Kᶜ ∈ regs n (j - 1) := by
  have := compl_mem_regs hK
  rwa [show n - (n + 1 - j) = j - 1 by omega] at this

/-- The complement of a uniform regular graph. -/
lemma EL_compl' (hj : 1 ≤ j) (hjn : j ≤ n) (f : Bip n → ℝ) :
    EL n (n + 1 - j) (fun K => f Kᶜ) = EL n (j - 1) f := by
  have hD : n + 1 - j ≤ n := by omega
  have e : n - (n + 1 - j) = j - 1 := by omega
  rw [EL_apply, EL_apply, Emu, Emu, card_regs_compl hD, e]
  congr 1
  refine sum_nbij' (fun K => Kᶜ) (fun K => Kᶜ) (fun K hK => compl_mem' hj hjn hK) (fun G hG => ?_)
    (fun K _ => compl_compl K) (fun K _ => compl_compl K) fun K _ => rfl
  have := compl_mem_regs hG
  rwa [show n - (j - 1) = n + 1 - j by omega] at this

/-! ## Averages over the perfect matchings of a graph -/

/-- The average over the perfect matchings of `K`. -/
def PA (K : Bip n) (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ ∈ PM K, f σ) / Z K

lemma PA_mono {K : Bip n} {f g : Perm (Fin n) → ℝ} (h : ∀ σ ∈ PM K, f σ ≤ g σ) : PA K f ≤ PA K g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma PA_add (K : Bip n) (f g : Perm (Fin n) → ℝ) : PA K (fun σ => f σ + g σ) = PA K f + PA K g := by
  unfold PA; rw [sum_add_distrib, add_div]

lemma PA_mul (K : Bip n) (c : ℝ) (f : Perm (Fin n) → ℝ) : PA K (fun σ => c * f σ) = c * PA K f := by
  unfold PA; rw [← mul_sum, mul_div_assoc]

lemma PA_sum {ι : Type*} (K : Bip n) (s : Finset ι) (f : ι → Perm (Fin n) → ℝ) :
    PA K (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, PA K (f i) := by
  unfold PA; rw [sum_comm, sum_div]

lemma PA_const {K : Bip n} (hK : 0 < Z K) (c : ℝ) : PA K (fun _ => c) = c := by
  have : (Z K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold PA; rw [sum_const, nsmul_eq_mul, card_PM, mul_div_cancel_left₀ _ this]

lemma PA_nonneg {K : Bip n} {f : Perm (Fin n) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ PA K f :=
  div_nonneg (sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

/-- The matching `σ` contains the edges `S`. -/
def Uses (σ : Perm (Fin n)) (S : Finset (Fin n × Fin n)) : Prop := ∀ e ∈ S, σ e.1 = e.2

lemma switch_step {K : Bip n} {D : ℕ} (hK : K ∈ regs n D) (hD : 3 * n ≤ 4 * D) {S : Finset (Fin n × Fin n)}
    {u v : Fin n} (he : (u, v) ∉ S) (hS : 4 * (S.card + 1) ≤ n) :
    (n : ℝ) / 4 * ((PM K).filter fun σ => Uses σ (insert (u, v) S)).card ≤
      ((PM K).filter fun σ => Uses σ S).card := by
  set A := (PM K).filter fun σ => Uses σ (insert (u, v) S) with hA
  set B := (PM K).filter fun σ => Uses σ S with hB
  have hDn : D ≤ n := by
    rw [← (mem_regs.1 hK).1 u]; exact (card_filter_le _ _).trans_eq (by simp)
  -- the possible second edges
  set X : Perm (Fin n) → Finset (Fin n) := fun σ =>
    univ.filter fun x => x ≠ u ∧ x ∉ S.image Prod.fst ∧ K u (σ x) ∧ K x v with hX
  have cX : ∀ σ ∈ A, n ≤ 4 * (X σ).card := by
    intro σ _
    have c1 : (univ.filter fun x => ¬K u (σ x)).card = n - D := by
      have h1 : (univ.filter fun x => K u (σ x)).card = D := by
        rw [← (mem_regs.1 hK).1 u]
        exact card_equiv σ fun x => by rw [mem_filter, mem_filter]; simp
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun x => K u (σ x)
      rw [h1, card_univ, Fintype.card_fin] at h2
      omega
    have c2 : (univ.filter fun x => ¬K x v).card = n - D := by
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun x => K x v
      rw [(mem_regs.1 hK).2 v, card_univ, Fintype.card_fin] at h2
      omega
    have cov : (univ : Finset (Fin n)) ⊆ X σ ∪ (insert u (S.image Prod.fst) ∪
        ((univ.filter fun x => ¬K u (σ x)) ∪ univ.filter fun x => ¬K x v)) := by
      intro x _
      simp only [hX, mem_union, mem_filter, mem_univ, true_and, mem_insert]
      tauto
    have h := card_le_card cov
    rw [card_univ, Fintype.card_fin] at h
    have h3 := card_union_le (X σ) (insert u (S.image Prod.fst) ∪
        ((univ.filter fun x => ¬K u (σ x)) ∪ univ.filter fun x => ¬K x v))
    have h4 := card_union_le (insert u (S.image Prod.fst))
        ((univ.filter fun x => ¬K u (σ x)) ∪ univ.filter fun x => ¬K x v)
    have h5 := card_union_le (univ.filter fun x => ¬K u (σ x)) (univ.filter fun x => ¬K x v)
    have h6 := card_insert_le u (S.image Prod.fst)
    have h7 := card_image_le (s := S) (f := Prod.fst)
    omega
  have inj : (A.sigma X).card ≤ B.card := by
    refine card_le_card_of_injOn (fun q => Counting.sw u q.2 q.1) (fun q hq => ?_) fun q hq q' hq' h => ?_
    · obtain ⟨hσ, hx⟩ := mem_sigma.1 (mem_coe.1 hq)
      obtain ⟨σ, x⟩ := q
      dsimp only at hσ hx ⊢
      obtain ⟨hσK, hσS⟩ := mem_filter.1 hσ
      obtain ⟨-, hxu, hxS, k1, k2⟩ := mem_filter.1 hx
      have huv : σ u = v := hσS (u, v) (mem_insert_self _ _)
      rw [mem_PM] at hσK
      refine mem_coe.2 (mem_filter.2 ⟨mem_PM.2 fun c => ?_, fun e he' => ?_⟩)
      · by_cases c1 : c = u
        · rw [c1, Counting.sw_left]; exact k1
        by_cases c2 : c = x
        · rw [c2, Counting.sw_right, huv]; exact k2
        rw [Counting.sw_ne σ c1 c2]; exact hσK c
      · have h1 := hσS e (mem_insert_of_mem he')
        have n1 : e.1 ≠ u := fun h => he (by
          have : e = (u, v) := Prod.ext h (by rw [← h1, h, huv])
          rwa [← this])
        have n2 : e.1 ≠ x := fun h => hxS (h ▸ mem_image_of_mem _ he')
        rw [Counting.sw_ne σ n1 n2]; exact h1
    · obtain ⟨hσ, hx⟩ := mem_sigma.1 (mem_coe.1 hq)
      obtain ⟨hσ', hx'⟩ := mem_sigma.1 (mem_coe.1 hq')
      obtain ⟨σ, x⟩ := q
      obtain ⟨σ', x'⟩ := q'
      dsimp only at hσ hx hσ' hx' h
      have huv : σ u = v := (mem_filter.1 hσ).2 (u, v) (mem_insert_self _ _)
      have huv' : σ' u = v := (mem_filter.1 hσ').2 (u, v) (mem_insert_self _ _)
      have e1 : Counting.sw u x σ x = v := by rw [Counting.sw_right, huv]
      have e2 : Counting.sw u x σ x' = v := by rw [h, Counting.sw_right, huv']
      obtain rfl : x = x' := (Counting.sw u x σ).injective (e1.trans e2.symm)
      have := congrArg (Counting.sw u x) h
      rw [Counting.sw_sw, Counting.sw_sw] at this
      subst this; rfl
  rw [card_sigma] at inj
  have h1 : A.card * n ≤ ∑ σ ∈ A, 4 * (X σ).card := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum cX
  rw [← mul_sum] at h1
  have h2 : ((A.card * n : ℕ) : ℝ) ≤ ((4 * B.card : ℕ) : ℝ) := by exact_mod_cast h1.trans (Nat.mul_le_mul_left 4 inj)
  push_cast at h2
  linarith

lemma match_prob {K : Bip n} {D : ℕ} (hK : K ∈ regs n D) (hD : 3 * n ≤ 4 * D) (S : Finset (Fin n × Fin n))
    (hS : 4 * S.card ≤ n) : PA K (fun σ => if Uses σ S then 1 else 0) ≤ (4 / (n : ℝ)) ^ S.card := by
  have main : (((PM K).filter fun σ => Uses σ S).card : ℝ) ≤ (4 / (n : ℝ)) ^ S.card * Z K := by
    induction S using Finset.induction with
    | empty =>
      rw [card_empty, pow_zero, one_mul]
      exact_mod_cast card_filter_le _ _
    | insert e S he ih =>
      rw [card_insert_of_notMem he] at hS ⊢
      have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos e.1
      have h1 := (switch_step hK hD (S := S) (u := e.1) (v := e.2) he hS).trans (ih (by omega))
      have h2 : ((filter (fun σ => Uses σ (insert e S)) (PM K)).card : ℝ) =
          4 / n * (n / 4 * (filter (fun σ => Uses σ (insert (e.1, e.2) S)) (PM K)).card) := by
        field_simp
      rw [h2, pow_succ]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      ring
  unfold PA
  rw [sum_boole]
  rcases (Nat.cast_nonneg (α := ℝ) (Z K)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; positivity
  · rwa [div_le_iff₀ h0]

/-! ## The exceptional part of the mean -/

/-- The part of `E Z` carried by the graphs satisfying `Q`. -/
lemma nu_bound (hj : 1 ≤ j) (hjn : j ≤ n) (Q : Bip n → Prop) :
    (EL n j (fun G => (Z G : ℝ) * if Q G then 1 else 0) / zbar n j) ^ 2 ≤
      (1 + relVar n (n + 1 - j)) *
        EL n (n + 1 - j) fun K => PA K fun σ => if Q (G' K σ) then 1 else 0 := by
  set D := n + 1 - j with hD
  have hD1 : 1 ≤ D := by omega
  have hDn : D ≤ n := by omega
  have cj := regs_card_pos hjn
  have cD := regs_card_pos hDn
  have zD : 0 < zbar n D := zbar_pos hD1 hDn
  have zj : 0 < zbar n j := zbar_pos hj hjn
  set r : Bip n → ℝ := fun K => PA K fun σ => if Q (G' K σ) then 1 else 0 with hr
  have r0 : ∀ K, 0 ≤ r K := fun K => PA_nonneg fun σ => by split_ifs <;> norm_num
  have r1 : ∀ K, r K ≤ 1 := by
    intro K
    simp only [hr, PA]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun σ _ => by split_ifs <;> norm_num).trans_eq ?_
    rw [nsmul_eq_mul, mul_one, card_PM]
  -- the ratio, seen from `K`
  have ratio : EL n j (fun G => (Z G : ℝ) * if Q G then 1 else 0) / zbar n j =
      EL n D fun K => (Z K : ℝ) / zbar n D * r K := by
    have a1 : EL n j (fun G => (Z G : ℝ) * if Q G then 1 else 0) * (regs n j).card =
        ∑ K ∈ regs n D, (Z K : ℝ) * r K := by
      rw [EL_apply, Emu, div_mul_cancel₀ _ cj.ne', sum_transfer hj hjn fun G => if Q G then (1 : ℝ) else 0]
      refine sum_congr rfl fun K hK => ?_
      have : (Z K : ℝ) ≠ 0 := by exact_mod_cast (Z_pos_of_regs hK hD1).ne'
      simp only [hr, PA]
      rw [mul_div_cancel₀ _ this]
    have a2 : zbar n j * (regs n j).card = zbar n D * (regs n D).card := by
      unfold zbar Emu
      rw [div_mul_cancel₀ _ cj.ne', div_mul_cancel₀ _ cD.ne']
      exact sum_Z_symm hj hjn
    have a3 : EL n D (fun K => (Z K : ℝ) / zbar n D * r K) * (zbar n D * (regs n D).card) =
        ∑ K ∈ regs n D, (Z K : ℝ) * r K := by
      rw [EL_apply, Emu, sum_congr rfl fun K _ => div_mul_eq_mul_div _ _ _, ← sum_div]
      field_simp
    rw [div_eq_iff zj.ne']
    refine mul_right_cancel₀ cj.ne' ?_
    rw [a1, mul_assoc, a2, a3]
  rw [ratio]
  -- Cauchy-Schwarz
  have cs : (EL n D fun K => (Z K : ℝ) / zbar n D * r K) ^ 2 ≤
      EL n D (fun K => ((Z K : ℝ) / zbar n D) ^ 2) * EL n D fun K => r K ^ 2 := by
    simp only [EL_apply, Emu]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  refine cs.trans (mul_le_mul (le_of_eq ?_) (EL_mono fun K _ => ?_) ?_ ?_)
  · have one : EL n D (fun K => (Z K : ℝ) / zbar n D) = 1 := by
      have : (fun K : Bip n => (Z K : ℝ) / zbar n D) = fun K => (zbar n D)⁻¹ * (Z K : ℝ) := by
        ext K; rw [div_eq_inv_mul]
      rw [this, P_mul]
      exact inv_mul_cancel₀ zD.ne'
    have e : (fun K : Bip n => ((Z K : ℝ) / zbar n D) ^ 2) = fun K =>
        ((Z K : ℝ) / zbar n D - 1) ^ 2 + (2 * ((Z K : ℝ) / zbar n D) + -1) := by ext K; ring
    rw [e, P_add _ (fun K => ((Z K : ℝ) / zbar n D - 1) ^ 2), P_add _ (fun K => 2 * ((Z K : ℝ) / zbar n D)),
      P_mul _ _ fun K => (Z K : ℝ) / zbar n D, one, EL_const hDn]
    unfold relVar
    rw [EL_apply]; ring
  · rw [sq]; exact mul_le_of_le_one_left (r0 K) (r1 K)
  · have := EL_mono (n := n) (j := D) (f := fun _ => 0) (g := fun K => r K ^ 2) fun K _ => sq_nonneg _
    rwa [P_zero] at this
  · have := EL_mono (n := n) (j := D) (f := fun _ => 0) (g := fun K => ((Z K : ℝ) / zbar n D - 1) ^ 2)
      fun K _ => sq_nonneg _
    rw [P_zero, EL_apply] at this
    unfold relVar
    linarith

end

end LatinSeq.MeanUpper
