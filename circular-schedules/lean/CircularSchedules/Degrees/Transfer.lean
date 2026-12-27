module

public import CircularSchedules.Degrees.Lemma6
public import Schedules.LotFTransfer
public import Sequential.Main

/-!
# Proposition 7, probabilistic part

* `transfer`: an event on `ℓ` rounds which has probability `≤ e^(-s)` for the sequential construction has probability
  `≤ (H + log 2) / s` for a uniform factorization, whatever the numbers of the rounds (relative entropy and exchangeability);
* `chernoff_up`, `chernoff_down`: concentration of the number of compatible rounds in the sequential construction.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv Sequential Schedules Kernel Filter Real
open scoped Classical Topology

noncomputable section

variable {N t ℓ : ℕ}

/-! ## The sequential construction, one round at a time -/

lemma seqLaw_nonneg (σ : Fin t → Perm (Fin N)) : 0 ≤ seqLaw N t σ := by
  unfold seqLaw
  split_ifs
  · exact prod_nonneg fun i _ => inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

lemma available_card (σ : Fin t → Perm (Fin N)) (i : Fin t) :
    available σ i = (univ.filter fun τ : Perm (Fin N) => IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v).card := by
  unfold available
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma available_snoc_castSucc (ρ : Fin t → Perm (Fin N)) (a : Perm (Fin N)) (i : Fin t) :
    available (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) i.castSucc = available ρ i := by
  rw [available_card, available_card]
  congr 1
  refine filter_congr fun τ _ => and_congr_right fun _ => ?_
  constructor
  · intro h j hj v
    have := h j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj) v
    rwa [Fin.snoc_castSucc] at this
  · intro h j hj v
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.2 (Fin.le_last _))
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact h j (Fin.castSucc_lt_castSucc_iff.1 hj) v

lemma available_snoc_last (ρ : Fin t → Perm (Fin N)) (a : Perm (Fin N)) :
    available (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) (Fin.last t) = (Seq.nxt ρ).card := by
  rw [available_card]
  unfold Seq.nxt
  congr 1
  refine filter_congr fun τ _ => and_congr_right fun _ => ?_
  constructor
  · intro h j v
    have := h j.castSucc (Fin.castSucc_lt_last j) v
    rwa [Fin.snoc_castSucc] at this
  · intro h j hj v
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => rw [Fin.snoc_castSucc]; exact h j v

lemma seqLaw_snoc (ρ : Fin t → Perm (Fin N)) (a : Perm (Fin N)) :
    seqLaw N (t + 1) (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) =
      seqLaw N t ρ * if a ∈ Seq.nxt ρ then ((Seq.nxt ρ).card : ℝ)⁻¹ else 0 := by
  unfold seqLaw
  by_cases h : IsSchedule ρ ∧ a ∈ Seq.nxt ρ
  · rw [if_pos (Seq.sched_snoc'.2 h), if_pos h.1, if_pos h.2, Fin.prod_univ_castSucc, available_snoc_last]
    simp only [available_snoc_castSucc]
  · rw [if_neg (fun q => h (Seq.sched_snoc'.1 q))]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ h
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

lemma sum_snoc (f : (Fin (t + 1) → Perm (Fin N)) → ℝ) :
    ∑ σ, f σ = ∑ ρ : Fin t → Perm (Fin N), ∑ a, f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (t + 1) => Perm (Fin N)) f, Fintype.sum_prod_type, sum_comm]
  rfl

/-- One more round multiplies the mean by at most `b`. -/
lemma seq_step (f : (Fin (t + 1) → Perm (Fin N)) → ℝ) (g : (Fin t → Perm (Fin N)) → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (g0 : ∀ ρ, 0 ≤ g ρ)
    (h : ∀ ρ, IsSchedule ρ → ∑ a ∈ Seq.nxt ρ, f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) ≤
      b * g ρ * (Seq.nxt ρ).card) :
    ∑ σ, seqLaw N (t + 1) σ * f σ ≤ b * ∑ ρ, seqLaw N t ρ * g ρ := by
  rw [sum_snoc, mul_sum]
  refine sum_le_sum fun ρ _ => ?_
  have e : ∑ a, seqLaw N (t + 1) (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) * f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) =
      seqLaw N t ρ * (((Seq.nxt ρ).card : ℝ)⁻¹ * ∑ a ∈ Seq.nxt ρ, f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a)) := by
    simp only [seqLaw_snoc, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  by_cases hρ : IsSchedule ρ
  swap
  · have : seqLaw N t ρ = 0 := if_neg hρ
    rw [this, zero_mul, zero_mul, mul_zero]
  have key : ((Seq.nxt ρ).card : ℝ)⁻¹ * ∑ a ∈ Seq.nxt ρ, f (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) ≤ b * g ρ := by
    rcases (Nat.cast_nonneg (α := ℝ) (Seq.nxt ρ).card).eq_or_lt with c | c
    · rw [← c, inv_zero, zero_mul]; exact mul_nonneg hb (g0 ρ)
    rw [inv_mul_le_iff₀ c, mul_comm ((Seq.nxt ρ).card : ℝ)]
    exact h ρ hρ
  refine (mul_le_mul_of_nonneg_left key (seqLaw_nonneg ρ)).trans (le_of_eq (by ring))

lemma sum_seqLaw_le (g : (Fin ℓ → Perm (Fin N)) → ℝ) (g0 : ∀ τ, 0 ≤ g τ) : ∀ d,
    ∑ σ : Fin (ℓ + d) → Perm (Fin N), seqLaw N (ℓ + d) σ * g (fun i => σ (Fin.castAdd d i)) ≤
      ∑ τ, seqLaw N ℓ τ * g τ := by
  intro d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine le_trans ?_ ih
    have := seq_step (N := N) (t := ℓ + d) (fun σ => g fun i => σ (Fin.castAdd (d + 1) i))
      (fun ρ => g fun i => ρ (Fin.castAdd d i)) 1 zero_le_one (fun _ => g0 _) fun ρ _ => by
        have e : ∀ a, (fun i => (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) (Fin.castAdd (d + 1) i)) =
            fun i => ρ (Fin.castAdd d i) := fun a => by
          funext i
          have : Fin.castAdd (d + 1) i = (Fin.castAdd d i).castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        simp only [e, sum_const, nsmul_eq_mul]
        exact le_of_eq (by ring)
    rwa [one_mul] at this

lemma sum_seqLaw_le_one : ∀ t, ∑ σ : Fin t → Perm (Fin N), seqLaw N t σ ≤ 1 := by
  intro t
  have h := sum_seqLaw_le (N := N) (ℓ := 0) (fun _ => 1) (fun _ => zero_le_one) t
  simp only [mul_one] at h
  have e : ∀ t' (_ : t' = 0 + t), ∑ σ : Fin t' → Perm (Fin N), seqLaw N t' σ =
      ∑ σ : Fin (0 + t) → Perm (Fin N), seqLaw N (0 + t) σ := fun t' ht => by subst ht; rfl
  rw [e t (by omega)]
  refine h.trans (le_of_eq ?_)
  have : ∀ τ : Fin 0 → Perm (Fin N), seqLaw N 0 τ = 1 := fun τ => by
    unfold seqLaw
    rw [if_pos (Seq.sched_zero τ)]
    simp
  rw [sum_congr rfl fun τ _ => this τ]
  simp

/-! ## Relative entropy -/

lemma seqLaw_pos_of_uniform (ht : t ≤ N - 1) (σ : Fin t → Perm (Fin N)) (h : 0 < uniformLaw N t σ) :
    0 < seqLaw N t σ := by
  rw [uniformLaw_eq_card ht] at h
  have : ((factorizations N).filter fun F => (fun i : Fin t => Schedules.ext F i) = σ).Nonempty := by
    rw [← card_pos]
    by_contra c
    rw [Nat.eq_zero_of_not_pos c, Nat.cast_zero, zero_div] at h
    exact lt_irrefl _ h
  obtain ⟨F, hF⟩ := this
  obtain ⟨hF, e⟩ := mem_filter.1 hF
  have hF := mem_factorizations.1 hF
  have σi : ∀ i : Fin t, σ i = F ⟨i, by omega⟩ := fun i => by
    rw [← e]; exact Schedules.ext_of_lt F (by omega)
  have hs : IsSchedule σ := by
    refine ⟨fun i => σi i ▸ hF.1 _, fun i j hij v q => ?_⟩
    rw [σi i, σi j] at q
    obtain ⟨k, -, uniq⟩ := hF.2 v (F ⟨i, by omega⟩ v) (hF.1 _ |>.1 v).symm
    have a := uniq ⟨i, by omega⟩ rfl
    have b := uniq ⟨j, by omega⟩ q.symm
    exact hij (Fin.ext (by have := congrArg Fin.val (a.trans b.symm); simpa using this))
  unfold seqLaw
  rw [if_pos hs]
  refine prod_pos fun i _ => inv_pos.2 (Nat.cast_pos.2 ?_)
  rw [available_card, card_pos]
  exact ⟨σ i, mem_filter.2 ⟨mem_univ _, hs.1 i, fun j hj v => hs.2 i j hj.ne' v⟩⟩

lemma prob_eq_sum (ht : t ≤ N - 1) (E : (Fin t → Perm (Fin N)) → Prop) :
    prob N (fun F => E fun i : Fin t => Schedules.ext F i) = ∑ σ, uniformLaw N t σ * if E σ then 1 else 0 := by
  have h := sum_uniformLaw (N := N) ht fun σ => if E σ then (1:ℝ) else 0
  simp only [smul_eq_mul] at h
  rw [h]
  unfold EU prob
  rw [smul_eq_mul, sum_boole, inv_mul_eq_div]

/-- **Transfer** for the first `ℓ` rounds. -/
lemma transfer_first {d : ℕ} (hne : (factorizations N).Nonempty) (hd : ℓ + d ≤ N - 1) (E : (Fin ℓ → Perm (Fin N)) → Prop)
    {s : ℝ} (hs : 0 < s) (hQ : ∑ τ, seqLaw N ℓ τ * (if E τ then 1 else 0) ≤ exp (-s)) :
    prob N (fun F => E fun i : Fin ℓ => Schedules.ext F i) ≤ (relEnt N (ℓ + d) + log 2) / s := by
  set T := ℓ + d with hT
  set f : (Fin T → Perm (Fin N)) → ℝ := fun σ => if E (fun i => σ (Fin.castAdd d i)) then 1 else 0 with hf
  have e1 : prob N (fun F => E fun i : Fin ℓ => Schedules.ext F i) = ∑ σ, uniformLaw N T σ * f σ := by
    have h := prob_eq_sum (N := N) (t := T) hd fun σ => E fun i => σ (Fin.castAdd d i)
    exact h
  have f0 : ∀ σ, 0 ≤ f σ := fun σ => by simp only [hf]; split_ifs <;> norm_num
  have U0 : ∀ σ, 0 ≤ uniformLaw N T σ := fun σ => uniformLaw_nonneg N T σ
  have Qf : ∑ σ, seqLaw N T σ * exp (s * f σ) ≤ 2 := by
    have h1 : ∀ σ, seqLaw N T σ * exp (s * f σ) ≤ seqLaw N T σ + exp s * (seqLaw N T σ * f σ) := fun σ => by
      have q := seqLaw_nonneg σ
      simp only [hf]
      split_ifs
      · rw [mul_one, mul_one, mul_comm (exp s)]; linarith
      · rw [mul_zero, exp_zero, mul_one, mul_zero, mul_zero, add_zero]
    refine (sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have h2 := sum_seqLaw_le (N := N) (ℓ := ℓ) (fun τ => if E τ then (1:ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num) d
    have h3 : exp s * ∑ σ, seqLaw N T σ * f σ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (h2.trans hQ) (exp_pos _).le).trans (le_of_eq ?_)
      rw [← exp_add, add_neg_cancel, exp_zero]
    linarith [sum_seqLaw_le_one (N := N) T]
  have dv : ∀ σ, s * (uniformLaw N T σ * f σ) ≤ uniformLaw N T σ * log (uniformLaw N T σ / seqLaw N T σ) +
      (seqLaw N T σ * exp (s * f σ) / 2 - uniformLaw N T σ) + uniformLaw N T σ * log 2 := fun σ => by
    rcases (U0 σ).eq_or_lt with h | h
    · rw [← h]
      have := mul_nonneg (seqLaw_nonneg σ) (exp_pos (s * f σ)).le
      simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero]
      linarith
    have q := seqLaw_pos_of_uniform hd σ h
    set U := uniformLaw N T σ
    set Q := seqLaw N T σ
    have y0 : 0 < Q * exp (s * f σ) / (2 * U) := by positivity
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos y0) h.le
    rw [log_div (mul_pos q (exp_pos _)).ne' (mul_pos two_pos h).ne', log_mul q.ne' (exp_pos _).ne', log_exp,
      log_mul two_ne_zero h.ne'] at l
    have e2 : U * (Q * exp (s * f σ) / (2 * U) - 1) = Q * exp (s * f σ) / 2 - U := by
      have := h.ne'; field_simp
    rw [e2] at l
    rw [log_div h.ne' q.ne']
    linarith
  have S := sum_le_sum (s := univ) fun σ _ => dv σ
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
    sum_uniformLaw_one hd hne] at S
  rw [e1, le_div_iff₀ hs, mul_comm]
  have : relEnt N T = ∑ σ, uniformLaw N T σ * log (uniformLaw N T σ / seqLaw N T σ) := rfl
  rw [this]
  linarith

/-- **Transfer** for any `ℓ` rounds (the rounds are exchangeable). -/
theorem transfer {d : ℕ} (hne : (factorizations N).Nonempty) (hd : ℓ + d ≤ N - 1) (κ : Fin ℓ → Fin (N - 1))
    (hκ : Function.Injective κ) (E : (Fin ℓ → Perm (Fin N)) → Prop) {s : ℝ} (hs : 0 < s)
    (hQ : ∑ τ, seqLaw N ℓ τ * (if E τ then 1 else 0) ≤ exp (-s)) :
    prob N (fun F => E fun i => F (κ i)) ≤ (relEnt N (ℓ + d) + log 2) / s := by
  refine le_trans (le_of_eq ?_) (transfer_first hne hd E hs hQ)
  have hl : ℓ ≤ N - 1 := by omega
  obtain ⟨κπ, hκπ⟩ : ∃ κπ : Perm (Fin (N - 1)), ∀ i : Fin ℓ, κπ (Fin.castLE hl i) = κ i := by
    obtain ⟨κπ, h⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hl) κ (Fin.castLE_injective hl) hκ
    exact ⟨κπ, h⟩
  have key : ∀ P : (Fin (N - 1) → Perm (Fin N)) → Prop, prob N P = EU N fun F => if P F then (1:ℝ) else 0 := fun P => by
    unfold EU prob
    rw [smul_eq_mul, sum_boole, inv_mul_eq_div]
  rw [key, key, ← EU_comp_perm κπ (fun F => if E (fun i : Fin ℓ => Schedules.ext F i) then (1:ℝ) else 0)]
  congr 1
  funext F
  have e : (fun i : Fin ℓ => Schedules.ext (F ∘ κπ) i) = fun i => F (κ i) := by
    funext i
    rw [Schedules.ext_of_lt (F ∘ κπ) (by omega : (i:ℕ) < N - 1), Function.comp_apply, ← hκπ i]
    rfl
  rw [e]

lemma relEnt_nonneg (hne : (factorizations N).Nonempty) (hd : t ≤ N - 1) : 0 ≤ relEnt N t := by
  have key : ∀ σ : Fin t → Perm (Fin N), uniformLaw N t σ - seqLaw N t σ ≤
      uniformLaw N t σ * log (uniformLaw N t σ / seqLaw N t σ) := fun σ => by
    rcases (uniformLaw_nonneg N t σ).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_sub]
      exact neg_nonpos.2 (seqLaw_nonneg σ)
    have q := seqLaw_pos_of_uniform hd σ h
    have l := one_sub_inv_le_log_of_pos (div_pos h q)
    have := mul_le_mul_of_nonneg_left l h.le
    refine le_trans (le_of_eq ?_) this
    rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ h.ne']
  have S := sum_le_sum (s := univ) fun σ _ => key σ
  rw [sum_sub_distrib, sum_uniformLaw_one hd hne] at S
  have q1 := sum_seqLaw_le_one (N := N) t
  unfold relEnt
  linarith

/-! ## Concentration of the number of compatible rounds -/

/-- The number of rounds, from the `b`-th on, which form one cycle with the `g`-th. -/
def cnt (g b : ℕ) (σ : Fin t → Perm (Fin N)) : ℕ :=
  (univ.filter fun k : Fin t => b ≤ (k:ℕ) ∧ ∃ h : g < t, con (σ ⟨g, h⟩) (σ k)).card

lemma cnt_snoc {g b : ℕ} (hg : g < b) (ρ : Fin t → Perm (Fin N)) (a : Perm (Fin N)) :
    cnt g b (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) =
      cnt g b ρ + if b ≤ t ∧ ∃ h : g < t, con (ρ ⟨g, h⟩) a then 1 else 0 := by
  have at_g : ∀ h : g < t, (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) ⟨g, by omega⟩ = ρ ⟨g, h⟩ := fun h =>
    Fin.snoc_castSucc (α := fun _ => Perm (Fin N)) a ρ ⟨g, h⟩
  unfold cnt
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    refine if_congr ?_ rfl rfl
    rw [Fin.snoc_castSucc, Fin.val_castSucc]
    refine and_congr_right fun hk => ?_
    have gt : g < t := by have := k.2; omega
    constructor
    · rintro ⟨_, c⟩
      rw [at_g gt] at c; exact ⟨gt, c⟩
    · rintro ⟨_, c⟩
      exact ⟨by omega, by rw [at_g gt]; exact c⟩
  · refine if_congr ?_ rfl rfl
    rw [Fin.snoc_last, Fin.val_last]
    refine and_congr_right fun hk => ?_
    have gt : g < t := by omega
    constructor
    · rintro ⟨_, c⟩
      rw [at_g gt] at c; exact ⟨gt, c⟩
    · rintro ⟨_, c⟩
      exact ⟨by omega, by rw [at_g gt]; exact c⟩

/-- Exponential moment: each new round is compatible with probability in `[lo, hi]`, up to time `M`. -/
lemma mgf {g b M : ℕ} (hg : g < b) (s p : ℝ) (hp : 0 ≤ 1 + p * (exp s - 1))
    (h : ∀ m < M, ∀ ρ : Fin m → Perm (Fin N), IsSchedule ρ → ∀ i : Fin m,
      (((Seq.nxt ρ).filter fun a => con (ρ i) a).card : ℝ) * (exp s - 1) ≤ p * (Seq.nxt ρ).card * (exp s - 1)) :
    ∀ t ≤ M, ∑ σ : Fin t → Perm (Fin N), seqLaw N t σ * exp (s * cnt g b σ) ≤
      (1 + p * (exp s - 1)) ^ (t - b) := by
  intro t
  induction t with
  | zero =>
    intro _
    have e : ∀ σ : Fin 0 → Perm (Fin N), cnt g b σ = 0 := fun σ => by simp [cnt]
    simp only [e, Nat.cast_zero, mul_zero, exp_zero, mul_one, zero_tsub, pow_zero]
    exact sum_seqLaw_le_one 0
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    set F := 1 + p * (exp s - 1) with hF
    set β : ℝ := if b ≤ t then F else 1 with hβ
    have β0 : 0 ≤ β := by
      simp only [hβ]; split_ifs
      · exact hp
      · exact zero_le_one
    have pw : β * F ^ (t - b) = F ^ (t + 1 - b) := by
      simp only [hβ]
      split_ifs with q
      · rw [show t + 1 - b = (t - b) + 1 by omega, pow_succ']
      · rw [show t + 1 - b = 0 by omega, show t - b = 0 by omega, one_mul]
    refine le_trans (seq_step _ (fun ρ => exp (s * cnt g b ρ)) β β0 (fun _ => (exp_pos _).le) fun ρ hρ => ?_) ?_
    swap
    · exact (mul_le_mul_of_nonneg_left ih β0).trans (le_of_eq pw)
    simp only [cnt_snoc hg, Nat.cast_add, mul_add, exp_add]
    rw [← mul_sum, mul_comm β, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    by_cases q : b ≤ t
    swap
    · simp only [hβ, q, false_and, if_false, Nat.cast_zero, mul_zero, exp_zero, sum_const, nsmul_eq_mul, mul_one, one_mul,
        le_refl]
    have gt : g < t := by omega
    have e : ∀ a, exp (s * ((if b ≤ t ∧ ∃ h : g < t, con (ρ ⟨g, h⟩) a then 1 else 0 : ℕ) : ℝ)) =
        1 + (exp s - 1) * if con (ρ ⟨g, gt⟩) a then 1 else 0 := fun a => by
      have : (b ≤ t ∧ ∃ h : g < t, con (ρ ⟨g, h⟩) a) ↔ con (ρ ⟨g, gt⟩) a :=
        ⟨fun ⟨_, _, c⟩ => c, fun c => ⟨q, gt, c⟩⟩
      simp only [this]
      split_ifs
      · rw [Nat.cast_one, mul_one, mul_one]; ring
      · rw [Nat.cast_zero, mul_zero, mul_zero, add_zero, exp_zero]
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
    simp only [hβ, q, if_true, hF]
    have := h t (by omega) ρ hρ ⟨g, gt⟩
    nlinarith

/-- Markov's inequality for the exponential moment. -/
lemma tail {g b M : ℕ} (hg : g < b) (s p a : ℝ) (hp : 0 ≤ 1 + p * (exp s - 1))
    (h : ∀ m < M, ∀ ρ : Fin m → Perm (Fin N), IsSchedule ρ → ∀ i : Fin m,
      (((Seq.nxt ρ).filter fun a => con (ρ i) a).card : ℝ) * (exp s - 1) ≤ p * (Seq.nxt ρ).card * (exp s - 1))
    (E : (Fin M → Perm (Fin N)) → Prop) (hE : ∀ σ, E σ → s * a ≤ s * cnt g b σ) :
    ∑ σ, seqLaw N M σ * (if E σ then 1 else 0) ≤ (1 + p * (exp s - 1)) ^ (M - b) * exp (-(s * a)) := by
  have m := mgf (N := N) hg s p hp h M le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (seqLaw_nonneg σ)
  split_ifs with q
  · rw [← exp_add]
    exact one_le_exp (by linarith [hE σ q])
  · positivity

end
end CircularSchedules.Degrees
