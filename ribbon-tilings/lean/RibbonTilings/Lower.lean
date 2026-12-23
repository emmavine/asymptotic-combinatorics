module

public import RibbonTilings.Histories

/-!
# Lower bounds for `τ_n`

* `le_tau_of_histories` : exponentially many legal histories give a lower bound for `τ_n`.
* `logb_le_tau` : `log₂ ((n + 1) / 2) ≤ τ_n`.
-/

@[expose] public section

open scoped Real Topology
open Finset Filter

namespace RibbonTilings

/-- Any exponential rate of legal histories is a lower bound for `τ_n log 2`. -/
theorem le_tau_of_histories {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (c : ℝ)
    (h : ∃ᶠ t : ℕ in atTop, ∃ δ : ℕ → Bool, Real.exp (c * m * t) ≤ L n m δ t) :
    c ≤ tau n * Real.log 2 := by
  by_contra hc
  push Not at hc
  set B : ℝ := ((Fintype.card (BWord n m) ^ 2 : ℕ) : ℝ) with hB
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have large : ∀ᶠ t : ℕ in atTop,
      tau n * Real.log 2 * (m * n) + Real.log B < (c - tau n * Real.log 2) * m * t := by
    have : Tendsto (fun t : ℕ => (c - tau n * Real.log 2) * m * t) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (sub_pos.2 hc) hm')
    exact this.eventually_gt_atTop _
  obtain ⟨t, ⟨δ, hL⟩, ht⟩ := (h.and_eventually large).exists
  have hLpos : 0 < L n m δ t := by
    have : (0 : ℝ) < L n m δ t := lt_of_lt_of_le (Real.exp_pos _) hL
    exact_mod_cast this
  obtain ⟨R, hR, hle⟩ := exists_region hn hm δ t hLpos
  have hT : 0 < tilingCount n R := by
    by_contra h0
    rw [Nat.le_zero.1 (not_lt.1 h0), mul_zero] at hle
    omega
  have hRne : R.Nonempty := by
    rw [← card_pos, hR]
    exact Nat.mul_pos hn (Nat.mul_pos hm (by omega))
  have hBpos : 0 < B := by
    have : 0 < Fintype.card (BWord n m) := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hn⟩⟩
    rw [hB]; exact_mod_cast pow_pos this 2
  have hTr : (0 : ℝ) < tilingCount n R := by exact_mod_cast hT
  have h1 : c * m * t ≤ Real.log B + Real.log (tilingCount n R) := by
    have : Real.exp (c * m * t) ≤ B * tilingCount n R := by
      refine hL.trans ?_
      rw [hB]; exact_mod_cast hle
    have h2 := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp, Real.log_mul hBpos.ne' hTr.ne'] at h2
  have h2 : entropyPerTile n R ≤ tau n :=
    le_csSup (bddAbove_regionValues n hn) ⟨R, hRne, hT, rfl⟩
  have h3 : Real.log (tilingCount n R) ≤ tau n * Real.log 2 * (m * (n + t)) := by
    have e : (R.card : ℝ) / n = m * (n + t) := by
      rw [hR]; push_cast; field_simp
    unfold entropyPerTile Real.logb at h2
    rw [e, div_le_iff₀ (by positivity), div_le_iff₀ l2] at h2
    exact h2.trans_eq (by ring)
  nlinarith

/-! ## One ribbon of each colour: `n + 1` choices per step -/

section Single

variable {p t : ℕ} (c : Fin t → Fin (p + 2))

/-- The choice made at step `i`. -/
def choice (i : ℕ) : Fin (p + 2) := if h : i < t then c ⟨i, h⟩ else 0

/-- The new position of the active letter. -/
def newPos (q : Fin (p + 1)) (x : Fin (p + 2)) : Fin (p + 1) :=
  if h : x.val ≤ q.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

def moveLetter (q j : Fin (p + 1)) : Equiv.Perm (Fin (p + 1)) :=
  (finSuccEquiv' j).trans (finSuccEquiv' q).symm

/-- The word after `i` steps, as a permutation. -/
def perm : ℕ → Equiv.Perm (Fin (p + 1))
  | 0 => Equiv.refl _
  | i + 1 =>
    let q := (perm i).symm ⟨i % (p + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    (moveLetter q (newPos q (choice c i))).trans (perm i)

def pos (i : ℕ) : Fin (p + 1) := (perm c i).symm ⟨i % (p + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def sched (i : ℕ) : Bool := decide ((pos c i).val < (choice c i).val)

def hist (i : Fin (t + 1)) : BWord (p + 1) 1 := fun j => perm c i (Fin.cast (mul_one _) j)

lemma perm_succ (i : ℕ) :
    perm c (i + 1) = (moveLetter (pos c i) (newPos (pos c i) (choice c i))).trans (perm c i) := rfl

lemma isHistory_hist : IsHistory (sched c) t (hist c) := by
  constructor
  · intro i r
    have : (univ.filter fun j => hist c i j = r) = {Fin.cast (mul_one _).symm ((perm c i).symm r)} := by
      ext j
      rw [mem_filter, mem_singleton]
      unfold hist
      constructor
      · rintro ⟨-, h⟩
        rw [← h, Equiv.symm_apply_apply]
        exact Fin.ext rfl
      · rintro rfl
        refine ⟨mem_univ _, ?_⟩
        simp
    rw [this, card_singleton]
  · intro i
    set q := pos c i with hq
    set j := newPos q (choice c i) with hj
    set e : Fin ((p + 1) * 1) ≃ Fin (p + 1) := finCongr (mul_one _) with he
    set F : Fin (p + 1) → Fin (p + 1) := fun x => (moveLetter q j).symm x with hF
    refine ⟨fun x => e.symm (F (e x)), fun x _ => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have : hist c i.succ (e.symm (F (e x))) = hist c i.castSucc x := by
        unfold hist
        have e1 : Fin.cast (mul_one (p + 1)) (e.symm (F (e x))) = F (e x) := Fin.ext rfl
        have e2 : Fin.cast (mul_one (p + 1)) x = e x := Fin.ext rfl
        rw [e1, e2, Fin.val_succ, perm_succ, Fin.val_castSucc, Equiv.trans_apply, ← hq, ← hj, hF,
          Equiv.apply_symm_apply]
      rw [this]
    all_goals
      have ne : ∀ x, (hist c i.castSucc x).val ≠ i.val % (p + 1) → e x ≠ q := by
        intro x hx h
        apply hx
        have e2 : hist c i.castSucc x = perm c i (e x) := rfl
        rw [e2, h, hq]
        unfold pos
        rw [Equiv.apply_symm_apply]
      have Fs : ∀ k, F (q.succAbove k) = j.succAbove k := by
        intro k
        simp [hF, moveLetter]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne x hx)
      have hx1 : x.val = (q.succAbove k).val := by rw [hk]; rfl
      have hx2 : (e.symm (F (e x))).val = (j.succAbove k).val := by
        rw [← hk, Fs]; rfl
      rw [hx1, hx2]
      have sv : ∀ a : Fin (p + 1), (a.succAbove k).val = if k.val < a.val then k.val else k.val + 1 := by
        intro a
        unfold Fin.succAbove
        simp only [Fin.lt_def, Fin.val_castSucc]
        split_ifs <;> simp
      rw [sv, sv]
      have hs : sched c i = decide (q.val < (choice c i).val) := rfl
      have hjv : j.val = if (choice c i).val ≤ q.val then (choice c i).val
          else (choice c i).val - 1 := by
        rw [hj]; unfold newPos; split_ifs <;> rfl
      rw [hs]
      by_cases hc : q.val < (choice c i).val
      · rw [decide_eq_true hc, if_neg (not_le.2 hc)] at *
        simp only [if_true]
        split_ifs <;> omega
      · rw [decide_eq_false hc]
        rw [if_pos (not_lt.1 hc)] at hjv
        simp only [Bool.false_eq_true, if_false]
        split_ifs <;> omega
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne x hx)
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (ne y hy)
      have h1 : q.succAbove k < q.succAbove l := by
        rw [hk, hl]; exact hxy
      have h2 : j.succAbove k < j.succAbove l :=
        Fin.strictMono_succAbove j ((Fin.strictMono_succAbove q).lt_iff_lt.1 h1)
      show e.symm (F (e x)) < e.symm (F (e y))
      rw [← hk, ← hl, Fs, Fs]
      exact h2

/-- There are at least `(n + 1) ^ t` pairs (schedule, legal history) with `n = p + 1`. -/
lemma pow_le_sum_L (p t : ℕ) :
    (p + 2) ^ t ≤ ∑ d : Fin t → Bool,
      L (p + 1) 1 (fun i => if h : i < t then d ⟨i, h⟩ else false) t := by
  set ext : (Fin t → Bool) → ℕ → Bool := fun d i => if h : i < t then d ⟨i, h⟩ else false with hext
  set d0 : (Fin t → Fin (p + 2)) → (Fin t → Bool) := fun c i => sched c i with hd0
  have hist_mem : ∀ c : Fin t → Fin (p + 2), hist c ∈ histories (p + 1) 1 (ext (d0 c)) t := by
    intro c
    rw [mem_histories]
    have h := isHistory_hist c
    refine ⟨h.1, fun i => ?_⟩
    have : ext (d0 c) i = sched c i := by simp [hext, hd0, i.isLt]
    rw [this]; exact h.2 i
  set g : (Fin t → Fin (p + 2)) → Σ _ : Fin t → Bool, (Fin (t + 1) → BWord (p + 1) 1) :=
    fun c => ⟨d0 c, hist c⟩ with hg
  have inj : Function.Injective g := by
    intro c c' h
    simp only [hg, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨hd, hh⟩ := h
    have pm : ∀ i ≤ t, perm c i = perm c' i := by
      intro i hi
      ext1 x
      have := congrFun (congrFun hh ⟨i, by omega⟩) (Fin.cast (mul_one _).symm x)
      simpa [hist] using this
    funext i
    have h0 := pm i (by omega)
    have h1 := pm (i + 1) (by omega)
    have q : pos c i = pos c' i := by unfold pos; rw [h0]
    rw [perm_succ, perm_succ, ← h0, ← q] at h1
    have h2 : moveLetter (pos c i) (newPos (pos c i) (choice c i))
        = moveLetter (pos c i) (newPos (pos c i) (choice c' i)) := by
      ext1 x
      exact (perm c i).injective (by simpa using congrArg (fun e : Equiv.Perm _ => e x) h1)
    have jeq : newPos (pos c i) (choice c i) = newPos (pos c i) (choice c' i) := by
      have := congrArg (fun e : Equiv.Perm _ => e.symm (pos c i)) h2
      simpa [moveLetter] using this
    have s : sched c i = sched c' i := congrFun hd i
    unfold sched at s
    rw [← q] at s
    have c1 : choice c i = c i := dif_pos i.isLt
    have c2 : choice c' i = c' i := dif_pos i.isLt
    rw [c1, c2] at s jeq
    have jv := congrArg Fin.val jeq
    unfold newPos at jv
    rw [decide_eq_decide] at s
    apply Fin.ext
    split_ifs at jv <;> simp only at jv <;> omega
  have := card_le_card_of_injOn g (s := univ)
    (t := univ.sigma fun d => histories (p + 1) 1 (ext d) t)
    (fun c _ => mem_sigma.2 ⟨mem_univ _, hist_mem c⟩) inj.injOn
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_sigma] at this
  exact this

end Single

lemma exists_schedule {n : ℕ} (hn : 0 < n) (t : ℕ) :
    ∃ δ : ℕ → Bool, (((n : ℝ) + 1) / 2) ^ t ≤ L n 1 δ t := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have h := pow_le_sum_L p t
  obtain ⟨d, -, hd⟩ := exists_max_image (univ : Finset (Fin t → Bool))
    (fun d => L (p + 1) 1 (fun i => if h : i < t then d ⟨i, h⟩ else false) t) univ_nonempty
  refine ⟨fun i => if h : i < t then d ⟨i, h⟩ else false, ?_⟩
  have h2 : (p + 2) ^ t ≤ 2 ^ t * L (p + 1) 1 (fun i => if h : i < t then d ⟨i, h⟩ else false) t := by
    refine h.trans ((sum_le_card_nsmul _ _ _ hd).trans_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  have h3 : (((p + 1 : ℕ) : ℝ) + 1) = ((p + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [h3, div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast h2

lemma frequently_single {n : ℕ} (hn : 0 < n) :
    ∃ᶠ t : ℕ in atTop, ∃ δ : ℕ → Bool,
      Real.exp (Real.log (((n : ℝ) + 1) / 2) * (1 : ℕ) * t) ≤ L n 1 δ t := by
  refine Frequently.of_forall fun t => ?_
  obtain ⟨δ, h⟩ := exists_schedule hn t
  refine ⟨δ, le_trans (le_of_eq ?_) h⟩
  rw [Nat.cast_one, mul_one, mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- **Lower bound.** `log₂ ((n + 1) / 2) ≤ τ_n`. -/
theorem logb_le_tau (n : ℕ) (hn : 0 < n) : Real.logb 2 (((n : ℝ) + 1) / 2) ≤ tau n := by
  have h := le_tau_of_histories hn one_pos _ (frequently_single hn)
  unfold Real.logb
  rwa [div_le_iff₀ (Real.log_pos one_lt_two)]

end RibbonTilings
