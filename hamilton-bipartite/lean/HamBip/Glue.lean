module

public import HamBip.Defs

/-!
# The exact identities of the argument, proved

* `hbar_pos`: `y_j > 0` for `2 ≤ j ≤ n`;
* `cover`: a complete list uses all the edges of `K_{n,n}`;
* `EU_eq_avgH`, `EU_rm_eq`: expectations under the uniform law, exchangeability of the pairs;
* `EntU_nonneg`: the relative entropy is nonnegative;
* `entropy_identity`: `Ent + log (D / P) = E log f_b(Γ_b) + ∑ E log (H(Γ_j) / y_j)`.
-/

@[expose] public section

namespace HamBip

open Finset Equiv
open OneFactorizations (Apart)
open LatinSeq (Bip regs Emu IsPartial mem_regs)
open scoped Classical

noncomputable section

variable {n t k m b L j : ℕ}

theorem mem_hp {p : Pr n} : p ∈ hp n ↔ IsHam p.1 p.2 := by simp [hp]

theorem mem_hpIn {G : Bip n} {p : Pr n} : p ∈ hpIn G ↔ IsHam p.1 p.2 ∧ ∀ c s, edg p c s → G c s := by
  rw [hpIn, mem_filter, mem_hp]

theorem mem_full {F : Pre n t L} : F ∈ full n t L ↔ Adm F := by simp [full]

/-! ## Positivity of `y_j` -/

theorem isHam_shift [NeZero n] : IsHam (Equiv.addLeft (0 : Fin n)) (Equiv.addLeft (1 : Fin n)) := by
  intro c d
  have e : (Equiv.addLeft (0 : Fin n))⁻¹ * Equiv.addLeft (1 : Fin n) = Equiv.addLeft (1 : Fin n) := by
    ext x; simp [Perm.mul_apply, Perm.inv_def]
  rw [e]
  have pw : ∀ (i : ℕ) (x : Fin n), ((((Equiv.addLeft (1 : Fin n)) ^ i) x : Fin n) : ℕ) = (i + x) % n := by
    intro i
    induction i with
    | zero => intro x; rw [pow_zero, Perm.one_apply, zero_add, Nat.mod_eq_of_lt x.isLt]
    | succ i ih =>
      intro x
      have one : ((1 : Fin n) : ℕ) = 1 % n := rfl
      rw [pow_succ', Perm.mul_apply, Equiv.coe_addLeft, Fin.val_add, ih, one, ← Nat.add_mod]
      congr 1; omega
  refine ⟨((d + (n - c) : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast]
  refine Fin.ext ?_
  rw [pw, show (d : ℕ) + (n - c) + c = d + n by have := c.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt]

theorem hbar_pos (h2 : 2 ≤ j) (hjn : j ≤ n) : 0 < hbar n j := by
  have : NeZero n := ⟨by omega⟩
  set F : Fin n → Perm (Fin n) := fun i => Equiv.addLeft i with hF
  have part : IsPartial F := fun i j hij c h => hij (by simpa [hF] using h)
  set S : Finset (Fin n) := univ.filter fun i => (i : ℕ) < j with hS
  have cS : S.card = j := by
    rw [hS]
    have := Fin.card_filter_val_lt (n := n) (m := j)
    rw [min_eq_right hjn] at this; exact this
  have reg : LatinSeq.colourGraphOn F S ∈ regs n j := by
    have := LatinSeq.colourGraphOn_mem_regs part S
    rwa [cS] at this
  have one : ((1 : Fin n) : ℕ) = 1 := by
    have : ((1 : Fin n) : ℕ) = 1 % n := rfl
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have mem : ((Equiv.addLeft (0 : Fin n), Equiv.addLeft (1 : Fin n)) : Pr n) ∈ hpIn (LatinSeq.colourGraphOn F S) := by
    refine mem_hpIn.2 ⟨isHam_shift, ?_⟩
    rintro c s (h | h)
    · exact ⟨0, mem_filter.2 ⟨mem_univ _, by rw [Fin.val_zero]; omega⟩, h⟩
    · exact ⟨1, mem_filter.2 ⟨mem_univ _, by rw [one]; omega⟩, h⟩
  unfold hbar Emu
  refine div_pos (sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨_, reg, ?_⟩) (by exact_mod_cast card_pos.2 ⟨_, reg⟩)
  exact_mod_cast card_pos.2 ⟨_, mem⟩

theorem Ph_pos (h : 2 * m ≤ n) : 0 < Ph n m :=
  prod_pos fun i hi => by rw [mem_Icc] at hi; exact hbar_pos (by omega) (by omega)

/-! ## Complete lists -/

theorem Good.apart {P : Fin m → Pr n} (hP : Good P) (i : Fin m) (hn : 2 ≤ n) : Apart (P i).1 (P i).2 :=
  IsHam.apart hn (mem_hp.1 (hP.1 i))

/-- A complete list uses all the edges. -/
theorem cover (h : t + 2 * L = n) {F : Pre n t L} (hF : Adm F) (c s : Fin n) :
    (∃ i, F.1 i c = s) ∨ ∃ j, edg (F.2 j) c s := by
  obtain ⟨h1, h2, h3⟩ := hF
  set f : Fin t ⊕ Fin L × Fin 2 → Fin n := Sum.elim (fun i => F.1 i c) fun q => if q.2 = 0 then (F.2 q.1).1 c else (F.2 q.1).2 c with hf
  have ed : ∀ q : Fin L × Fin 2, edg (F.2 q.1) c (f (.inr q)) := by
    intro q
    simp only [hf, Sum.elim_inr]
    split_ifs
    exacts [.inl rfl, .inr rfl]
  have inj : Function.Injective f := by
    rintro (i | q) (i' | q') e
    · by_contra ne
      exact h1 (fun x => ne (by rw [x])) c e
    · have := ed q'
      rw [← e] at this
      exact absurd this (h3 i q'.1 c)
    · have := ed q
      rw [e] at this
      exact absurd this (h3 i' q.1 c)
    · obtain ⟨j, ε⟩ := q
      obtain ⟨j', ε'⟩ := q'
      have jj : j = j' := by
        by_contra ne
        exact h2.2 j j' ne c _ ⟨ed (j, ε), e ▸ ed (j', ε')⟩
      subst jj
      have ap := h2.apart j (by have := j.isLt; omega) c
      have : ε = ε' := by
        simp only [hf, Sum.elim_inr] at e
        by_contra ne
        have e2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        rcases e2 ε with rfl | rfl <;> rcases e2 ε' with rfl | rfl
        · exact ne rfl
        · simp at e; exact ap e
        · simp at e; exact ap e.symm
        · exact ne rfl
      rw [this]
  have sur : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, ?_⟩).2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := sur s
  rcases x with i | q
  · exact .inl ⟨i, hx⟩
  · exact .inr ⟨q.1, hx ▸ ed q⟩

theorem edg_rm {w : Pre n t k} {p : Pr n} : (∀ c s, edg p c s → rm w c s) ↔
    (∀ i c, ¬edg p c (w.1 i c)) ∧ ∀ i c s, ¬(edg (w.2 i) c s ∧ edg p c s) := by
  constructor
  · intro h
    exact ⟨fun i c e => (h c _ e).1 i rfl, fun i c s e => (h c s e.2).2 i e.1⟩
  · rintro ⟨h1, h2⟩ c s e
    exact ⟨fun i hi => h1 i c (hi ▸ e), fun i hi => h2 i c s ⟨hi, e⟩⟩

theorem good_append {P : Fin k → Pr n} {Q : Fin b → Pr n} :
    Good (Fin.append P Q) ↔ Good P ∧ Good Q ∧ ∀ i j c s, ¬(edg (P i) c s ∧ edg (Q j) c s) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => ?_, fun i j ij c s => ?_⟩, ⟨fun i => ?_, fun i j ij c s => ?_⟩, fun i j c s => ?_⟩
    · simpa using h1 (Fin.castAdd b i)
    · simpa using h2 (Fin.castAdd b i) (Fin.castAdd b j) ((Fin.castAdd_injective k b).ne ij) c s
    · simpa using h1 (Fin.natAdd k i)
    · simpa using h2 (Fin.natAdd k i) (Fin.natAdd k j) ((Fin.natAdd_injective b k).ne ij) c s
    · have ne : Fin.castAdd b i ≠ Fin.natAdd k j := by
        refine Fin.ne_of_val_ne ?_
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := i.isLt; omega
      simpa using h2 _ _ ne c s
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1⟩
    refine ⟨fun i => ?_, fun i j ij c s => ?_⟩
    · induction i using Fin.addCases with
      | left i => simpa using a1 i
      | right i => simpa using b1 i
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simpa using a2 i j (fun e => ij (by rw [e])) c s
        | right j => simpa using c1 i j c s
      | right i =>
        induction j using Fin.addCases with
        | left j => simpa [and_comm] using c1 j i c s
        | right j => simpa using b2 i j (fun e => ij (by rw [e])) c s

theorem adm_append {w : Pre n t k} {Q : Fin b → Pr n} :
    Adm (w.1, Fin.append w.2 Q) ↔ Adm w ∧ Good Q ∧ ∀ j c s, edg (Q j) c s → rm w c s := by
  unfold Adm
  dsimp only
  rw [good_append]
  constructor
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    refine ⟨⟨h1, h2, fun i j c => by simpa using h5 i (Fin.castAdd b j) c⟩, h3, fun j => edg_rm.2 ⟨fun i c => ?_, fun i c s => h4 i j c s⟩⟩
    simpa using h5 i (Fin.natAdd k j) c
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨h1, ⟨h2, h4, fun i j c s => (edg_rm.1 (h5 j)).2 i c s⟩, fun i j c => ?_⟩
    induction j using Fin.addCases with
    | left j => simpa using h3 i j c
    | right j => simpa using (edg_rm.1 (h5 j)).1 i c

/-- The completions of a prefix by `b` further pairs. -/
def compl (w : Pre n t k) (b : ℕ) : Finset (Fin b → Pr n) := univ.filter fun Q => Adm (w.1, Fin.append w.2 Q)

/-- `HC` of the remaining graph counts the completions. -/
theorem HC_rm (h : t + 2 * (k + b) = n) {w : Pre n t k} (hw : Adm w) : HC b (rm w) = (compl w b).card := by
  unfold HC compl
  congr 1
  ext Q
  simp only [mem_filter, mem_univ, true_and, adm_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hw, h1, fun j c s e => (h2 c s).2 ⟨j, e⟩⟩
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, fun c s => ⟨fun r => ?_, fun ⟨j, e⟩ => h2 j c s e⟩⟩
    have all : Adm (w.1, Fin.append w.2 Q) := adm_append.2 ⟨hw, h1, h2⟩
    rcases cover h all c s with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd hi (r.1 i)
    · induction i using Fin.addCases with
      | left i => exact absurd (by simpa using hi) (r.2 i)
      | right j => exact ⟨j, by simpa using hi⟩

theorem sum_compl (g : Pre n t (k + b) → ℝ) :
    ∑ w : Pre n t k, ∑ Q ∈ compl w b, g (w.1, Fin.append w.2 Q) = ∑ F ∈ full n t (k + b), g F := by
  simp only [compl, full, sum_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  rw [← (Fin.appendEquiv k b).sum_comp (fun P => if Adm ((μ, P) : Pre n t (k + b)) then g (μ, P) else 0), Fintype.sum_prod_type]
  rfl

theorem pU_eq (h : t + 2 * L = n) (hL : k + b = L) (w : Pre n t k) : pU L w = ((compl w b).card : ℝ) / (full n t L).card := by
  subst hL
  unfold pU
  split_ifs with hw
  · rw [Nat.add_sub_cancel_left, HC_rm h hw]
  · have : compl w b = ∅ := filter_eq_empty_iff.2 fun Q _ hQ => hw (adm_append.1 hQ).1
    simp [this]

theorem pU_nonneg (w : Pre n t k) : 0 ≤ pU L w := by
  unfold pU; split_ifs
  · positivity
  · exact le_rfl

/-- The expectation of a function of the prefix is an average over the complete lists. -/
theorem EU_eq_avgH (h : t + 2 * (k + b) = n) (g : Pre n t k → ℝ) :
    EU (k + b) g = avgH n t (k + b) fun F => g (F.1, F.2 ∘ Fin.castAdd b) := by
  unfold EU avgH
  rw [← sum_compl (k := k) (b := b), sum_div]
  refine sum_congr rfl fun w _ => ?_
  have : ∀ Q : Fin b → Pr n, Fin.append w.2 Q ∘ Fin.castAdd b = w.2 := fun Q => funext fun i => by simp
  simp only [this, sum_const, nsmul_eq_mul]
  rw [pU_eq h rfl]; ring

theorem avgH_const (h : (full n t L).Nonempty) (c : ℝ) : avgH n t L (fun _ => c) = c := by
  unfold avgH
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast h.card_pos.ne'

theorem sum_pU (h : t + 2 * L = n) (hk : k ≤ L) (ne : (full n t L).Nonempty) : ∑ w : Pre n t k, pU L w = 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := EU_eq_avgH (k := k) (b := b) h (fun _ => (1 : ℝ))
  rw [avgH_const ne] at h1
  simpa [EU] using h1

/-! ## The random construction -/

theorem qU_nonneg (w : Pre n t k) : 0 ≤ qU w := by
  unfold qU; split_ifs
  · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  · exact le_rfl

theorem adm_snoc {μ : Fin t → Perm (Fin n)} {P : Fin k → Pr n} {x : Pr n} :
    Adm ((μ, Fin.snoc (α := fun _ => Pr n) P x) : Pre n t (k + 1)) ↔ Adm ((μ, P) : Pre n t k) ∧ x ∈ hpIn (rm ((μ, P) : Pre n t k)) := by
  have h : Fin.snoc (α := fun _ => Pr n) P x = Fin.append P fun _ : Fin 1 => x := by rw [Fin.append_right_eq_snoc]
  rw [h]
  refine (adm_append (w := ((μ, P) : Pre n t k))).trans (and_congr_right fun _ => ?_)
  rw [mem_hpIn]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨mem_hp.1 (h1.1 0), h2 0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun _ => mem_hp.2 h1, fun i j ij => absurd (Subsingleton.elim i j) ij⟩, fun _ => h2⟩

theorem cut_snoc_castSucc (μ : Fin t → Perm (Fin n)) (P : Fin k → Pr n) (x : Pr n) (i : Fin k) :
    cut ((μ, Fin.snoc (α := fun _ => Pr n) P x) : Pre n t (k + 1)) i.castSucc = cut ((μ, P) : Pre n t k) i := by
  refine Prod.ext rfl (funext fun a => ?_)
  have e : Fin.castLE (i.castSucc).isLt.le a = (Fin.castLE i.isLt.le a).castSucc := by ext; simp
  change Fin.snoc (α := fun _ => Pr n) P x (Fin.castLE _ a) = P (Fin.castLE _ a)
  rw [e, Fin.snoc_castSucc]

theorem cut_snoc_last (μ : Fin t → Perm (Fin n)) (P : Fin k → Pr n) (x : Pr n) :
    cut ((μ, Fin.snoc (α := fun _ => Pr n) P x) : Pre n t (k + 1)) (Fin.last k) = (μ, P) := by
  refine Prod.ext rfl (funext fun a => ?_)
  have e : Fin.castLE (Fin.last k).isLt.le a = Fin.castSucc (n := k) a := by ext; simp
  change Fin.snoc (α := fun _ => Pr n) P x (Fin.castLE _ a) = P a
  rw [e, Fin.snoc_castSucc]

theorem qU_snoc (μ : Fin t → Perm (Fin n)) (P : Fin k → Pr n) (x : Pr n) :
    qU ((μ, Fin.snoc (α := fun _ => Pr n) P x) : Pre n t (k + 1)) =
      qU ((μ, P) : Pre n t k) * if x ∈ hpIn (rm ((μ, P) : Pre n t k)) then (HP (rm ((μ, P) : Pre n t k)) : ℝ)⁻¹ else 0 := by
  by_cases hw : Adm ((μ, P) : Pre n t k)
  · by_cases hx : x ∈ hpIn (rm ((μ, P) : Pre n t k))
    · unfold qU
      rw [if_pos (adm_snoc.2 ⟨hw, hx⟩), if_pos hw, if_pos hx, Fin.prod_univ_castSucc, cut_snoc_last, mul_assoc]
      congr 2
      exact prod_congr rfl fun i _ => by rw [cut_snoc_castSucc]
    · unfold qU
      rw [if_neg fun h => hx (adm_snoc.1 h).2, if_neg hx, mul_zero]
  · unfold qU
    rw [if_neg fun h => hw (adm_snoc.1 h).1, if_neg hw, zero_mul]

/-- `Q` has a total mass at most one. -/
theorem sum_qU_le : ∀ k, ∑ w : Pre n t k, qU w ≤ 1 := by
  intro k
  rw [Fintype.sum_prod_type]
  have f0 : (0 : ℝ) < (n.factorial : ℝ) ^ t := by positivity
  induction k with
  | zero =>
    have e : ∀ μ : Fin t → Perm (Fin n), ∑ P : Fin 0 → Pr n, qU ((μ, P) : Pre n t 0) ≤ ((n.factorial : ℝ) ^ t)⁻¹ := by
      intro μ
      rw [Fintype.sum_unique]
      unfold qU
      split_ifs
      · simp
      · positivity
    refine (sum_le_sum fun μ _ => e μ).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    push_cast; exact mul_inv_cancel₀ f0.ne'
  | succ k ih =>
    refine le_trans (sum_le_sum fun μ _ => ?_) ih
    rw [LatinSeq.sum_snoc]
    refine sum_le_sum fun P _ => ?_
    simp only [qU_snoc]
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_right (qU_nonneg _) mul_inv_le_one

/-- A prefix of a complete list has a positive probability. -/
theorem qU_pos_of_pU_pos (h : t + 2 * L = n) (hk : k ≤ L) {w : Pre n t k} (hw : 0 < pU L w) : Adm w ∧ 0 < qU w ∧ ∀ i, 0 < HP (rm (cut w i)) := by
  have hA : Adm w := by by_contra hc; simp [pU, hc] at hw
  have pos : ∀ i, 0 < HP (rm (cut w i)) := by
    intro i
    refine card_pos.2 ⟨w.2 i, mem_hpIn.2 ⟨mem_hp.1 (hA.2.1.1 i), edg_rm.2 ⟨fun a c => hA.2.2 a i c, fun a c s => ?_⟩⟩⟩
    refine hA.2.1.2 _ i (Fin.ne_of_val_ne ?_) c s
    have := a.isLt
    rw [Fin.val_castLE]; omega
  refine ⟨hA, ?_, pos⟩
  unfold qU
  rw [if_pos hA]
  exact mul_pos (by positivity) (prod_pos fun i _ => inv_pos.2 (by exact_mod_cast pos i))

/-- The relative entropy is nonnegative. -/
theorem EntU_nonneg (h : t + 2 * L = n) (hk : k ≤ L) : 0 ≤ EntU n t L k := by
  by_cases ne : (full n t L).Nonempty
  · have h1 : ∑ w : Pre n t k, (pU L w - qU w) ≤ EntU n t L k := by
      refine sum_le_sum fun w _ => ?_
      rcases (pU_nonneg (L := L) w).lt_or_eq with hp | hp
      · have hq := (qU_pos_of_pU_pos h hk hp).2.1
        have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
        have e : Real.log (pU L w / qU w) = -Real.log (qU w / pU L w) := by rw [← Real.log_inv, inv_div]
        rw [e]
        have : pU L w * (qU w / pU L w - 1) = qU w - pU L w := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
      · rw [← hp]; simpa using qU_nonneg w
    rw [sum_sub_distrib, sum_pU h hk ne] at h1
    linarith [sum_qU_le (n := n) (t := t) k]
  · have e : full n t L = ∅ := not_nonempty_iff_eq_empty.1 ne
    have z : ∀ w : Pre n t k, pU L w = 0 := fun w => by unfold pU; rw [e]; simp
    unfold EntU
    simp [z]

/-! ## The entropy identity -/

theorem Ph_split (hL : k + b = L) : Ph n L = Ph n b * ∏ i : Fin k, hbar n (2 * (L - i)) := by
  have e : b + k = L := by omega
  have := OneFactorizations.prod_Icc_split (fun i => hbar n (2 * i)) b k
  rw [e] at this
  exact this

theorem entropy_identity (h : t + 2 * L = n) (hL : k + b = L) (ne : (full n t L).Nonempty) :
    EntU n t L k + Real.log ((full n t L).card / ((n.factorial : ℝ) ^ t * Ph n L)) =
      EU L (fun w : Pre n t k => Real.log (gf n b (rm w))) +
      ∑ i : Fin k, EU L (fun w : Pre n t k => Real.log (HP (rm (cut w i)) / hbar n (2 * (L - i)))) := by
  have hD : (0 : ℝ) < (full n t L).card := by exact_mod_cast ne.card_pos
  have hf : (0 : ℝ) < (n.factorial : ℝ) ^ t := by positivity
  have hPL : 0 < Ph n L := Ph_pos (by omega)
  have hPb : 0 < Ph n b := Ph_pos (by omega)
  have hz : ∀ i : Fin k, 0 < hbar n (2 * (L - i)) := fun i => hbar_pos (by have := i.isLt; omega) (by omega)
  have hsplit := Ph_split (n := n) hL
  have hsum := sum_pU h (show k ≤ L by omega) ne
  unfold EntU EU
  rw [sum_comm, ← sum_add_distrib]
  set c := Real.log ((full n t L).card / ((n.factorial : ℝ) ^ t * Ph n L)) with hc
  have : c = ∑ w : Pre n t k, pU L w * c := by rw [← sum_mul, hsum, one_mul]
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rcases (pU_nonneg (L := L) w).lt_or_eq with hp | hp
  swap
  · simp [← hp]
  rw [← mul_sum, ← mul_add, ← mul_add]
  congr 1
  obtain ⟨hw, hq, hH⟩ := qU_pos_of_pU_pos h (show k ≤ L by omega) hp
  have hm : L - k = b := by omega
  have hpS : pU L w = (HC b (rm w) : ℝ) / (full n t L).card := by unfold pU; rw [if_pos hw, hm]
  have hCb : (0 : ℝ) < HC b (rm w) := by
    rw [hpS] at hp
    rcases div_pos_iff.1 hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hH' : ∀ i : Fin k, (0 : ℝ) < HP (rm (cut w i)) := fun i => by exact_mod_cast hH i
  have hqW : Real.log (qU w) = -Real.log ((n.factorial : ℝ) ^ t) - ∑ i : Fin k, Real.log (HP (rm (cut w i))) := by
    unfold qU
    rw [if_pos hw, Real.log_mul (inv_pos.2 hf).ne' (prod_pos fun i _ => inv_pos.2 (hH' i)).ne', Real.log_inv,
      Real.log_prod fun i _ => (inv_pos.2 (hH' i)).ne']
    simp only [Real.log_inv, sum_neg_distrib]; ring
  have hzsum : ∑ i : Fin k, Real.log (HP (rm (cut w i)) / hbar n (2 * (L - i))) =
      (∑ i : Fin k, Real.log (HP (rm (cut w i)))) - ∑ i : Fin k, Real.log (hbar n (2 * (L - i))) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => Real.log_div (hH' i).ne' (hz i).ne'
  unfold gf
  dsimp only
  rw [Real.log_div hp.ne' hq.ne', hqW, hzsum, hc, hpS, Real.log_div hCb.ne' hD.ne', Real.log_div hD.ne' (mul_pos hf hPL).ne',
    Real.log_div hCb.ne' hPb.ne', Real.log_mul hf.ne' hPL.ne', hsplit,
    Real.log_mul hPb.ne' (prod_pos fun i _ => hz i).ne', Real.log_prod fun i _ => (hz i).ne']
  ring

/-! ## Exchangeability of the pairs -/

theorem Good.comp {P : Fin L → Pr n} (hP : Good P) (e : Fin k → Fin L) (he : Function.Injective e) : Good (P ∘ e) :=
  ⟨fun i => hP.1 (e i), fun i j ij => hP.2 (e i) (e j) (he.ne ij)⟩

theorem sum_full_perm (π : Perm (Fin L)) (g : Pre n t L → ℝ) :
    ∑ F ∈ full n t L, g (F.1, F.2 ∘ π) = ∑ F ∈ full n t L, g F := by
  have key : ∀ (π : Perm (Fin L)) (F : Pre n t L), Adm F → Adm ((F.1, F.2 ∘ π) : Pre n t L) := fun π F hF =>
    ⟨hF.1, hF.2.1.comp π π.injective, fun i j c => hF.2.2 i (π j) c⟩
  refine sum_nbij' (fun F => (F.1, F.2 ∘ π)) (fun F => (F.1, F.2 ∘ π.symm)) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => ?_) (fun F _ => ?_) (fun F _ => rfl)
  · exact mem_full.2 (key π F (mem_full.1 hF))
  · exact mem_full.2 (key π.symm F (mem_full.1 hF))
  · refine Prod.ext rfl (funext fun i => ?_); simp
  · refine Prod.ext rfl (funext fun i => ?_); simp

theorem uni_comp (P : Fin L → Pr n) (π : Perm (Fin L)) (S : Finset (Fin L)) : uni (P ∘ π) S = uni P (S.map π.toEmbedding) := by
  funext c s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨π i, mem_map.2 ⟨i, hi, rfl⟩, h⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact ⟨j, hj, h⟩

theorem sum_uni_eq (g : Bip n → ℝ) {S T : Finset (Fin L)} (h : S.card = T.card) :
    ∑ F ∈ full n t L, g (uni F.2 S) = ∑ F ∈ full n t L, g (uni F.2 T) := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Finset.equivOfCardEq h
  let π : Perm (Fin L) := e.extendSubtype
  have hπ : S.map π.toEmbedding = T := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  rw [← hπ, ← sum_full_perm π (fun F => g (uni F.2 S))]
  exact sum_congr rfl fun F _ => by rw [uni_comp]

theorem avgH_uni (g : Bip n → ℝ) (T : Finset (Fin L)) :
    avgH n t L (fun F => g (uni F.2 T)) = avgH n t L fun F => avgSubH T.card F.2 g := by
  unfold avgH avgSubH
  congr 1
  rw [← sum_div, sum_comm]
  have hT : T ∈ powersetCard T.card (univ : Finset (Fin L)) := mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  have : ∀ S ∈ powersetCard T.card (univ : Finset (Fin L)),
      ∑ F ∈ full n t L, g (uni F.2 S) = ∑ F ∈ full n t L, g (uni F.2 T) :=
    fun S hS => sum_uni_eq g (mem_powersetCard.1 hS).2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 ⟨_, hT⟩).ne'

/-- The remaining graph after `i` pairs of a complete list is the union of the other pairs. -/
theorem rm_eq_uni (h : t + 2 * L = n) {F : Pre n t L} (hF : Adm F) (i : ℕ) (hi : i ≤ L) :
    rm ((F.1, fun a : Fin i => F.2 (Fin.castLE hi a)) : Pre n t i) = uni F.2 (univ.filter fun a : Fin L => i ≤ a.val) := by
  funext c s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases cover h hF c s with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact absurd ha (h1 a)
    · refine ⟨a, mem_filter.2 ⟨mem_univ _, ?_⟩, ha⟩
      by_contra hc
      exact h2 ⟨a.val, by omega⟩ ha
  · rintro ⟨a, ha, he⟩
    refine ⟨fun x hx => hF.2.2 x a c (hx ▸ he), fun x hx => ?_⟩
    refine hF.2.1.2 (Fin.castLE hi x) a (Fin.ne_of_val_ne ?_) c s ⟨hx, he⟩
    have := (mem_filter.1 ha).2
    have := x.isLt
    simp only [Fin.val_castLE]; omega

/-- `E_U g(Γ_{2(L-i)}) = E_F E_{|S| = L-i} g(union of S)`. -/
theorem EU_rm_eq (h : t + 2 * (k + b) = n) (g : Bip n → ℝ) (i : Fin k) :
    EU (k + b) (fun w : Pre n t k => g (rm (cut w i))) = avgH n t (k + b) fun F => avgSubH (k + b - i) F.2 g := by
  rw [EU_eq_avgH h, ← OneFactorizations.card_filter_le_val (k + b) i, ← avgH_uni]
  unfold avgH
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hi : i.val ≤ k + b := by have := i.isLt; omega
  have e : cut ((F.1, F.2 ∘ Fin.castAdd b) : Pre n t k) i = (F.1, fun a : Fin i => F.2 (Fin.castLE hi a)) := by
    refine Prod.ext rfl (funext fun a => ?_)
    exact congrArg F.2 (Fin.ext (by simp))
  dsimp only
  rw [e, rm_eq_uni h (mem_full.1 hF) i.val hi]

/-- The union of a nonempty set of pairs contains a Hamiltonian pair. -/
theorem HP_uni_pos {P : Fin L → Pr n} (hP : Good P) {S : Finset (Fin L)} (hS : S.Nonempty) : 0 < HP (uni P S) := by
  obtain ⟨i, hi⟩ := hS
  exact card_pos.2 ⟨P i, mem_hpIn.2 ⟨mem_hp.1 (hP.1 i), fun c s e => ⟨i, hi, e⟩⟩⟩

end

end HamBip
