module

public import RuskeySavage.Levels.Walk.TwoTargetsCore

@[expose] public section

/-!
# The bridge lemma: the walk conditioned by its two ends

`bridge A b x y` is the law of the bridge on the sequences `(x₀, …, x_b)`: the product of the transitions, divided by
`P^b(x, y)`, on the sequences from `x` to `y`.

* `lem_demi`: it is a probability, and each half, read from its own end, is dominated up to a factor `8` by the
  unconditioned walk.
* `bridge_two`: joint law of two instants, both read from the same end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset Combined Combined.Skel Combined.Mix
open Classical

variable {ι : Type} [Fintype ι] (A : ι → ι → ℝ)

/-! ## Sums over the walks -/

/-- Put `x` before the sequence `ω`. -/
def cons (x : ι) (ω : ℕ → ι) : ℕ → ι
  | 0 => x
  | s + 1 => ω s

/-- Sum of `F` over the walks of `b` steps from `x`, weighted by the transitions. -/
def walkSum : ℕ → ((ℕ → ι) → ℝ) → ι → ℝ
  | 0, F, x => F fun _ => x
  | b + 1, F, x => ∑ y, A x y * walkSum b (fun ω => F (cons x ω)) y

/-- Product of the transitions along a sequence. -/
def pathW {b : ℕ} (ω : Fin (b + 1) → ι) : ℝ := ∏ s : Fin b, A (ω s.castSucc) (ω s.succ)

/-- A finite sequence, continued by its last value. -/
def ex {b : ℕ} (ω : Fin (b + 1) → ι) (s : ℕ) : ι := ω ⟨min s b, by omega⟩

lemma ex_cons {b : ℕ} (x : ι) (ω : Fin (b + 1) → ι) :
    ex (Fin.cons x ω : Fin (b + 1 + 1) → ι) = cons x (ex ω) := by
  funext s
  cases s with
  | zero =>
    show (Fin.cons x ω : Fin (b + 1 + 1) → ι) ⟨min 0 (b + 1), _⟩ = x
    have : (⟨min 0 (b + 1), by omega⟩ : Fin (b + 1 + 1)) = 0 := by ext; simp
    rw [this, Fin.cons_zero]
  | succ s =>
    show (Fin.cons x ω : Fin (b + 1 + 1) → ι) ⟨min (s + 1) (b + 1), _⟩ = ω ⟨min s b, _⟩
    have : (⟨min (s + 1) (b + 1), by omega⟩ : Fin (b + 1 + 1)) = Fin.succ ⟨min s b, by omega⟩ := by
      ext; simp
    rw [this, Fin.cons_succ]

lemma pathW_cons {b : ℕ} (x : ι) (ω : Fin (b + 1) → ι) :
    pathW A (Fin.cons x ω : Fin (b + 1 + 1) → ι) = A x (ω 0) * pathW A ω := by
  unfold pathW
  rw [Fin.prod_univ_succ]
  congr 1

/-- The finite sums over sequences are the recursive sums. -/
lemma sum_pathW (b : ℕ) (F : (ℕ → ι) → ℝ) (x : ι) :
    ∑ ω : Fin (b + 1) → ι, (if ω 0 = x then pathW A ω * F (ex ω) else 0) = walkSum A b F x := by
  induction b generalizing F x with
  | zero =>
    rw [sum_eq_single fun _ => x]
    · rw [if_pos rfl]
      show (∏ s : Fin 0, _) * _ = _
      rw [Fin.prod_univ_zero, one_mul]; rfl
    · intro ω _ h
      refine if_neg fun h0 => h ?_
      funext s; rw [show s = 0 from Fin.ext (by omega)]; exact h0
    · exact fun h => absurd (mem_univ _) h
  | succ b ih =>
    rw [← (Fin.consEquiv fun _ : Fin (b + 1 + 1) => ι).sum_comp, Fintype.sum_prod_type,
      sum_eq_single x]
    · show _ = ∑ y, A x y * walkSum A b (fun ω => F (cons x ω)) y
      simp only [← ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_eq_single (ω 0)]
      · rw [if_pos rfl]
        show (if (Fin.cons x ω : Fin (b + 1 + 1) → ι) 0 = x then
          pathW A (Fin.cons x ω : Fin (b + 1 + 1) → ι) * F (ex (Fin.cons x ω : Fin (b + 1 + 1) → ι)) else 0) = _
        rw [Fin.cons_zero, if_pos rfl, pathW_cons, ex_cons]; ring
      · intro y _ hy; rw [if_neg hy.symm, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    · intro z _ hz
      refine sum_eq_zero fun ω _ => ?_
      show (if (Fin.cons z ω : Fin (b + 1 + 1) → ι) 0 = x then _ else (0 : ℝ)) = 0
      rw [Fin.cons_zero, if_neg hz]
    · exact fun h => absurd (mem_univ _) h

lemma walkSum_const (b : ℕ) (c : ℝ) (F : (ℕ → ι) → ℝ) (x : ι) :
    walkSum A b (fun ω => c * F ω) x = c * walkSum A b F x := by
  induction b generalizing F x with
  | zero => rfl
  | succ b ih =>
    show ∑ y, A x y * walkSum A b (fun ω => c * F (cons x ω)) y = c * ∑ y, _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [ih fun ω => F (cons x ω)]; ring

/-- The first value of the sequence is the start. -/
lemma walkSum_head (b : ℕ) (G : ι → (ℕ → ι) → ℝ) (x : ι) :
    walkSum A b (fun ω => G (ω 0) ω) x = walkSum A b (G x) x := by
  cases b <;> rfl

/-- Only the sequences from the start matter. -/
lemma walkSum_congr (b : ℕ) {F F' : (ℕ → ι) → ℝ} {x : ι} (h : ∀ ω, ω 0 = x → F ω = F' ω) :
    walkSum A b F x = walkSum A b F' x := by
  cases b with
  | zero => exact h _ rfl
  | succ b =>
    exact sum_congr rfl fun y _ => by
      congr 2; funext ω; exact h _ rfl

/-- Markov property. -/
lemma walkSum_shift (s r : ℕ) (K : (ℕ → ι) → ℝ) (x : ι) :
    walkSum A (s + r) (fun ω => K fun i => ω (s + i)) x = iterP A s (walkSum A r K) x := by
  induction s generalizing x with
  | zero => simp only [Nat.zero_add]; rfl
  | succ s ih =>
    rw [show s + 1 + r = (s + r) + 1 by omega]
    show ∑ y, A x y * walkSum A (s + r) (fun ω => K fun i => cons x ω (s + 1 + i)) y =
      ∑ y, A x y * iterP A s (walkSum A r K) y
    refine sum_congr rfl fun y _ => ?_
    rw [← ih y]
    congr 2
    funext ω
    congr 1
    funext i
    rw [show s + 1 + i = (s + i) + 1 by omega]; rfl

lemma walkSum_last (r : ℕ) (w y : ι) :
    walkSum A r (fun ω => if ω r = y then 1 else 0) w = powM A r w y := by
  have h := walkSum_shift A r 0 (fun ω => if ω 0 = y then 1 else 0) w
  rw [Nat.add_zero] at h
  have h2 : (fun ω : ℕ → ι => if ω r = y then (1 : ℝ) else 0) =
      fun ω => (fun ω : ℕ → ι => if ω 0 = y then (1 : ℝ) else 0) fun i => ω (r + i) := rfl
  rw [h2, h]
  unfold powM
  congr 1
  funext v
  show (if v = y then (1 : ℝ) else 0) = indS {y} v
  unfold indS; simp only [mem_singleton]

/-- Two instants of the same walk, with the last value prescribed. -/
lemma walkSum_two (τ q r : ℕ) (ψ : ι → ι → ℝ) (x y : ι) :
    walkSum A (τ + (q + r)) (fun ω => ψ (ω τ) (ω (τ + q)) * if ω (τ + (q + r)) = y then 1 else 0) x =
      iterP A τ (fun v => iterP A q (fun w => ψ v w * powM A r w y) v) x := by
  have h1 := walkSum_shift A τ (q + r)
    (fun ω => ψ (ω 0) (ω q) * if ω (q + r) = y then 1 else 0) x
  refine h1.trans ?_
  congr 1
  funext v
  rw [walkSum_head A (q + r) (fun v ω => ψ v (ω q) * if ω (q + r) = y then 1 else 0) v]
  have h2 := walkSum_shift A q r (fun ω => ψ v (ω 0) * if ω r = y then 1 else 0) v
  refine h2.trans ?_
  congr 1
  funext w
  rw [walkSum_head A r (fun w ω => ψ v w * if ω r = y then 1 else 0) w, walkSum_const, walkSum_last]

/-- A prescribed beginning. -/
lemma walkSum_start (m r : ℕ) (v : ℕ → ι) (y : ι) :
    walkSum A (m + r) (fun ω => if (∀ s ≤ m, ω s = v s) ∧ ω (m + r) = y then 1 else 0) (v 0) =
      (∏ s ∈ range m, A (v s) (v (s + 1))) * powM A r (v m) y := by
  induction m generalizing v with
  | zero =>
    rw [prod_range_zero, one_mul, ← walkSum_last, Nat.zero_add]
    refine walkSum_congr A r fun ω h0 => if_congr ⟨fun h => h.2, fun h => ⟨fun s hs => ?_, h⟩⟩ rfl rfl
    rw [Nat.le_zero.1 hs]; exact h0
  | succ m ih =>
    rw [show m + 1 + r = (m + r) + 1 by omega]
    show ∑ y', A (v 0) y' * walkSum A (m + r) (fun ω => if (∀ s ≤ m + 1, cons (v 0) ω s = v s) ∧
      ω (m + r) = y then 1 else 0) y' = _
    have h1 : ∀ y', walkSum A (m + r) (fun ω => if (∀ s ≤ m + 1, cons (v 0) ω s = v s) ∧
        ω (m + r) = y then 1 else 0) y' = if y' = v 1 then
          (∏ s ∈ range m, A (v (s + 1)) (v (s + 1 + 1))) * powM A r (v (m + 1)) y else 0 := by
      intro y'
      have e : ∀ ω : ℕ → ι, (∀ s ≤ m + 1, cons (v 0) ω s = v s) ↔ ∀ s ≤ m, ω s = v (s + 1) := fun ω =>
        ⟨fun h s hs => h (s + 1) (by omega), fun h s hs => by
          cases s with
          | zero => rfl
          | succ s => exact h s (by omega)⟩
      simp only [e]
      by_cases hy : y' = v 1
      · rw [if_pos hy, hy]; exact ih fun s => v (s + 1)
      · rw [if_neg hy]
        have h2 := walkSum_const A (m + r) 0 (fun _ => 0) y'
        refine (walkSum_congr A (m + r) (F' := fun _ => 0 * 0) fun ω h0 => ?_).trans (h2.trans (zero_mul _))
        rw [mul_zero, if_neg fun h => hy (h0.symm.trans (h.1 0 (Nat.zero_le _)))]
    simp only [h1, mul_ite, mul_zero]
    rw [sum_ite_eq' univ (v 1), if_pos (mem_univ _), prod_range_succ']
    ring

/-! ## The bridge -/

/-- **The bridge**: law of the walk of `b` steps conditioned to go from `x` to `y`. -/
noncomputable def bridge (b : ℕ) (x y : ι) (ω : Fin (b + 1) → ι) : ℝ :=
  if ω 0 = x ∧ ω (Fin.last b) = y then pathW A ω / powM A b x y else 0

lemma ex_last {b : ℕ} (ω : Fin (b + 1) → ι) : ex ω b = ω (Fin.last b) := by
  unfold ex; congr 1; ext; simp

/-- Means for the bridge. -/
lemma bridge_mean (b : ℕ) (x y : ι) (F : (ℕ → ι) → ℝ) :
    ∑ ω, bridge A b x y ω * F (ex ω) =
      walkSum A b (fun ω => F ω * if ω b = y then 1 else 0) x / powM A b x y := by
  rw [← sum_pathW, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [ex_last]
  unfold bridge
  by_cases h1 : ω 0 = x
  · by_cases h2 : ω (Fin.last b) = y
    · simp only [h1, h2, and_self, if_true, mul_one]; ring
    · simp [h2]
  · simp [h1]

variable {A}

lemma bridge_nonneg (hA : ∀ x y, 0 ≤ A x y) (b : ℕ) (x y : ι) (ω : Fin (b + 1) → ι) :
    0 ≤ bridge A b x y ω := by
  unfold bridge
  split_ifs
  · exact div_nonneg (prod_nonneg fun s _ => hA _ _) (it_nonneg hA (fun v => indS_nonneg _ v) b x)
  · exact le_rfl

lemma bridge_sum {b : ℕ} {x y : ι} (h : powM A b x y ≠ 0) : ∑ ω, bridge A b x y ω = 1 := by
  have h1 := bridge_mean A b x y fun _ => 1
  simp only [mul_one, one_mul] at h1
  rw [h1, walkSum_last, div_self h]

/-- A sequence of positive probability starts at `x`, ends at `y` and uses allowed steps. -/
lemma bridge_ne {b : ℕ} {x y : ι} {ω : Fin (b + 1) → ι} (h : bridge A b x y ω ≠ 0) :
    ex ω 0 = x ∧ ex ω b = y ∧ ∀ s < b, A (ex ω s) (ex ω (s + 1)) ≠ 0 := by
  unfold bridge at h
  split_ifs at h with h1
  · refine ⟨?_, by rw [ex_last]; exact h1.2, fun s hs h0 => h ?_⟩
    · rw [← h1.1]; unfold ex; exact congrArg ω (Fin.ext (by simp))
    · have h2 : pathW A ω = 0 := by
        refine prod_eq_zero (mem_univ ⟨s, hs⟩) ?_
        have e1 : ex ω s = ω (Fin.castSucc ⟨s, hs⟩) := by
          unfold ex; congr 1; ext; simp; omega
        have e2 : ex ω (s + 1) = ω (Fin.succ ⟨s, hs⟩) := by
          unfold ex; congr 1; ext; simp; omega
        rw [← e1, ← e2]; exact h0
      rw [h2, zero_div]
  · exact absurd rfl h

/-- Reversed sequence. -/
def rv {b : ℕ} (ω : Fin (b + 1) → ι) : Fin (b + 1) → ι := fun s => ω s.rev

lemma rv_rv {b : ℕ} (ω : Fin (b + 1) → ι) : rv (rv ω) = ω := by
  funext s; show ω s.rev.rev = _; rw [Fin.rev_rev]

lemma ex_rv {b : ℕ} (ω : Fin (b + 1) → ι) {s : ℕ} (hs : s ≤ b) : ex (rv ω) s = ex ω (b - s) := by
  unfold ex rv; congr 1; ext; simp only [Fin.val_rev]; omega

lemma bridge_rv (b : ℕ) (x y : ι) (ω : Fin (b + 1) → ι) :
    bridge (fun x y => A y x) b y x (rv ω) = bridge A b x y ω := by
  unfold bridge
  have e1 : rv ω 0 = ω (Fin.last b) := by unfold rv; rw [Fin.rev_zero]
  have e2 : rv ω (Fin.last b) = ω 0 := by unfold rv; rw [Fin.rev_last]
  have e3 : pathW (fun x y => A y x) (rv ω) = pathW A ω := by
    unfold pathW
    rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun s _ => ?_
    show A (ω (Fin.rev (Fin.succ (Fin.revPerm s)))) (ω (Fin.rev (Fin.castSucc (Fin.revPerm s)))) = _
    rw [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  rw [e1, e2, e3, powM_rev]
  exact if_congr and_comm rfl rfl

/-- Reading the walk from the arrival exchanges the walk and the reversed walk. -/
lemma sum_bridge_rv (b : ℕ) (x y : ι) (F : (Fin (b + 1) → ι) → ℝ) :
    ∑ ω, bridge A b x y ω * F (rv ω) = ∑ ω, bridge (fun x y => A y x) b y x ω * F ω := by
  let e : (Fin (b + 1) → ι) ≃ (Fin (b + 1) → ι) := ⟨rv, rv, rv_rv, rv_rv⟩
  rw [← e.sum_comp fun ω => bridge (fun x y => A y x) b y x ω * F ω]
  exact sum_congr rfl fun ω _ => by
    show _ = bridge (fun x y => A y x) b y x (rv ω) * F (rv ω)
    rw [bridge_rv]

/-! ## Domination -/

/-- The walk (`e = true`) or the reversed walk. -/
def dir (A : ι → ι → ℝ) (e : Bool) : ι → ι → ℝ := if e then A else fun x y => A y x

/-- Position after `τ` steps read from the end `e` (`true`: the start, `false`: the arrival). -/
def pos {b : ℕ} (e : Bool) (ω : Fin (b + 1) → ι) (τ : ℕ) : ι := if e then ex ω τ else ex (rv ω) τ

section Dom

variable {l T b : ℕ} {x y : ι}

lemma ratio (hl : 0 < l) {p r : ℝ} (hr : r ≤ 2 / l) (hp : 1 / (4 * (l : ℝ)) ≤ p) : r / p ≤ 8 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  rw [div_le_iff₀ hp0]
  have h1 : (2 : ℝ) / l = 8 * (1 / (4 * l)) := by field_simp; norm_num
  linarith

/-- Joint law of two instants read from the start. -/
lemma bridge_two_fwd (hA : ∀ x y, 0 ≤ A x y) (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM A b x y) {ψ : ι → ι → ℝ} (hψ : ∀ v w, 0 ≤ ψ v w) {τ q : ℕ}
    (hτ : τ + q + T ≤ b) :
    ∑ ω, bridge A b x y ω * ψ (ex ω τ) (ex ω (τ + q)) ≤
      8 * iterP A τ (fun v => iterP A q (ψ v) v) x := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hp0 : 0 < powM A b x y := lt_of_lt_of_le (by positivity) hadm
  obtain ⟨r, rfl⟩ : ∃ r, b = τ + (q + r) := ⟨b - τ - q, by omega⟩
  have h := bridge_mean A (τ + (q + r)) x y fun ω => ψ (ω τ) (ω (τ + q))
  rw [h, walkSum_two, div_le_iff₀ hp0]
  have h1 : iterP A τ (fun v => iterP A q (fun w => ψ v w * powM A r w y) v) x ≤
      2 / l * iterP A τ (fun v => iterP A q (ψ v) v) x := by
    rw [← it_smul]
    refine it_mono hA (fun v => ?_) τ x
    rw [← it_smul]
    refine it_mono hA (fun w => ?_) q v
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax r (by omega) w y) (hψ v w)
  refine h1.trans ?_
  have h2 : 0 ≤ iterP A τ (fun v => iterP A q (ψ v) v) x :=
    it_nonneg hA (fun v => it_nonneg hA (hψ v) q v) τ x
  have h3 : (2 : ℝ) / l ≤ 8 * powM A (τ + (q + r)) x y := by
    have e : (2 : ℝ) / l = 8 * (1 / (4 * l)) := by field_simp; norm_num
    linarith
  nlinarith

/-- **Joint law of two instants**, read from the end `e`, both at least `T` steps before the other end. -/
theorem bridge_two (hA : ∀ x y, 0 ≤ A x y) (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM A b x y) {ψ : ι → ι → ℝ} (hψ : ∀ v w, 0 ≤ ψ v w) (e : Bool) {τ q : ℕ}
    (hτ : τ + q + T ≤ b) :
    ∑ ω, bridge A b x y ω * ψ (pos e ω τ) (pos e ω (τ + q)) ≤
      8 * iterP (dir A e) τ (fun v => iterP (dir A e) q (ψ v) v) (if e then x else y) := by
  cases e
  · have h := sum_bridge_rv (A := A) b x y fun ω => ψ (ex ω τ) (ex ω (τ + q))
    refine (le_of_eq h).trans ?_
    exact bridge_two_fwd (fun x y => hA y x) hl (fun s hs x y => by rw [powM_rev]; exact hmax s hs y x)
      (by rw [powM_rev]; exact hadm) hψ hτ
  · exact bridge_two_fwd hA hl hmax hadm hψ hτ

/-- Law of one instant. -/
theorem bridge_one (hA : ∀ x y, 0 ≤ A x y) (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM A b x y) {φ : ι → ℝ} (hφ : ∀ v, 0 ≤ φ v) (e : Bool) {τ : ℕ}
    (hτ : τ + T ≤ b) :
    ∑ ω, bridge A b x y ω * φ (pos e ω τ) ≤ 8 * iterP (dir A e) τ φ (if e then x else y) :=
  bridge_two hA hl hmax hadm (ψ := fun v _ => φ v) (fun v _ => hφ v) e (q := 0) (by omega)

/-- First half, sequence by sequence. -/
lemma half_fwd (hA : ∀ x y, 0 ≤ A x y) (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM A b x y) {m : ℕ} (hm : m + T ≤ b) (v : ℕ → ι) (hv : v 0 = x) :
    ∑ ω, (if ∀ s ≤ m, ex ω s = v s then bridge A b x y ω else 0) ≤
      8 * ∏ s ∈ range m, A (v s) (v (s + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = m + r := ⟨b - m, by omega⟩
  subst hv
  have h1 : ∑ ω, (if ∀ s ≤ m, ex ω s = v s then bridge A (m + r) (v 0) y ω else 0) =
      ∑ ω, bridge A (m + r) (v 0) y ω * (fun ω : ℕ → ι => if ∀ s ≤ m, ω s = v s then (1 : ℝ) else 0) (ex ω) :=
    sum_congr rfl fun ω _ => by simp only [mul_ite, mul_one, mul_zero]
  have h2 := walkSum_start A m r v y
  have h3 : (fun ω : ℕ → ι => (if ∀ s ≤ m, ω s = v s then (1 : ℝ) else 0) * if ω (m + r) = y then 1 else 0) =
      fun ω => if (∀ s ≤ m, ω s = v s) ∧ ω (m + r) = y then 1 else 0 := by
    funext ω; rw [ite_and]; split_ifs <;> simp
  rw [h1]
  refine (le_of_eq (bridge_mean A (m + r) (v 0) y
    fun ω => if ∀ s ≤ m, ω s = v s then (1 : ℝ) else 0)).trans ?_
  rw [h3, h2, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (ratio hl (hmax r (by omega) _ _) hadm)
    (prod_nonneg fun s _ => hA _ _)

/-- **The bridge lemma.** The first half has `⌊b/2⌋` steps, the second one, read from the arrival, the others. -/
theorem lem_demi (hA : ∀ x y, 0 ≤ A x y) (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l)
    (hb : 2 * T ≤ b) (hadm : 1 / (4 * (l : ℝ)) ≤ powM A b x y) :
    (∀ ω, 0 ≤ bridge A b x y ω) ∧ ∑ ω, bridge A b x y ω = 1 ∧
      (∀ ω, bridge A b x y ω ≠ 0 → ex ω 0 = x ∧ ex ω b = y ∧ ∀ s < b, A (ex ω s) (ex ω (s + 1)) ≠ 0) ∧
      T ≤ b / 2 ∧ T ≤ b - b / 2 ∧
      (∀ v : ℕ → ι, v 0 = x → ∑ ω, (if ∀ s ≤ b / 2, ex ω s = v s then bridge A b x y ω else 0) ≤
        8 * ∏ s ∈ range (b / 2), A (v s) (v (s + 1))) ∧
      ∀ v : ℕ → ι, v 0 = y → ∑ ω, (if ∀ s ≤ b - b / 2, ex ω (b - s) = v s then bridge A b x y ω else 0) ≤
        8 * ∏ s ∈ range (b - b / 2), A (v (s + 1)) (v s) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hp0 : 0 < powM A b x y := lt_of_lt_of_le (by positivity) hadm
  refine ⟨bridge_nonneg hA b x y, bridge_sum hp0.ne', fun ω h => bridge_ne h, by omega, by omega,
    fun v hv => half_fwd hA hl hmax hadm (by omega) v hv, fun v hv => ?_⟩
  have h := half_fwd (A := fun x y => A y x) (b := b) (x := y) (y := x) (m := b - b / 2) (T := T)
    (fun x y => hA y x) hl (fun s hs x y => by rw [powM_rev]; exact hmax s hs y x)
    (by rw [powM_rev]; exact hadm) (by omega) v hv
  refine le_trans (le_of_eq ?_) h
  have h2 := sum_bridge_rv (A := A) b x y fun ω => if ∀ s ≤ b - b / 2, ex ω s = v s then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun ω _ => if_congr ?_ rfl rfl
  exact forall_congr' fun s => forall_congr' fun hs => by rw [ex_rv ω (by omega)]

end Dom

end Combined.Paths
