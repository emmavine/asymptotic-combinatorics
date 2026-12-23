module

public import RuskeySavage.Selection.GlobalLaw
public import RuskeySavage.Selection.IntervalEntropy

@[expose] public section

/-!
# Paying the closures: an exponential supermartingale under the interval law

`f i` is the weight realised at position `i` (a successful test times a predictable weight, divided by its
bound): it lies in `[0, 1]`, vanishes on the waiting letter, and reads the positions up to `i` in the reading
order. `payR` (rightward, `isO`) and `payL` (leftward, `isE`) say that, outside an event of mass `exp (-z)`, the
realised total is at most `2 (e - 1)` times the total of the local expectations, plus `z`.
The factor `2` is the interval theorem (`law_boundL`, `law_boundR`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Local expectation of `f` at the position `i`, for the local letter probabilities `p`. -/
noncomputable def locExp (p f : (Fin N → A) → ℝ) (i : Fin N) (ω : Fin N → A) : ℝ :=
  ∑ g, p (Function.update ω i g) * f (Function.update ω i g)

/-- The positions of rank below `m`. -/
def below (rk : Fin N → ℕ) (m : ℕ) : Finset (Fin N) := univ.filter fun i => rk i < m

/-- The generic supermartingale, along a reading order `rk`. -/
theorem supermg {mu : (Fin N → A) → ℝ} (mu0 : ∀ ω, 0 ≤ mu ω) (mu1 : ∑ ω, mu ω = 1)
    (rk : Fin N → ℕ) (rk_inj : Function.Injective rk) (rk_lt : ∀ i, rk i < N)
    (p f : Fin N → (Fin N → A) → ℝ) (p0 : ∀ i ω, 0 ≤ p i ω)
    (f0 : ∀ i ω, 0 ≤ f i ω) (f1 : ∀ i ω, f i ω ≤ 1) (fz : ∀ i ω, ω i = 0 → f i ω = 0)
    (fdep : ∀ i, Dep (insert i (below rk (rk i))) (f i))
    (wdep : ∀ i, Dep (below rk (rk i)) (locExp (p i) (f i) i))
    (bound : ∀ i ω, ω i ≠ 0 → f i ω ≠ 0 →
      marg (insert i (below rk (rk i))) mu ω ≤ 2 * p i ω * marg (below rk (rk i)) mu ω) :
    ∑ ω, mu ω * Real.exp (∑ i, (f i ω - 2 * (Real.exp 1 - 1) * locExp (p i) (f i) i ω)) ≤ 1 := by
  classical
  set c := 2 * (Real.exp 1 - 1) with hc
  have e1 : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp 1; linarith
  set h : Fin N → (Fin N → A) → ℝ := fun i ω => f i ω - c * locExp (p i) (f i) i ω with hh
  have step : ∀ m, m ≤ N → ∑ ω, mu ω * Real.exp (∑ i ∈ below rk m, h i ω) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have : below rk 0 = ∅ := filter_false_of_mem fun i _ => Nat.not_lt_zero _
      simp [this, mu1]
    | succ m ih =>
      intro hm
      refine le_trans ?_ (ih (by omega))
      -- the position of rank `m`
      obtain ⟨i, hi⟩ : ∃ i : Fin N, rk i = m := by
        set r : Fin N → Fin N := fun i => ⟨rk i, rk_lt i⟩ with hr
        have inj : Function.Injective r := fun a b e => rk_inj (congrArg Fin.val e)
        obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 inj ⟨m, by omega⟩
        exact ⟨i, congrArg Fin.val hi⟩
      set T := below rk m with hT
      have iT : i ∉ T := by
        rw [hT, below, mem_filter]
        exact fun c => by omega
      have succ : below rk (m + 1) = insert i T := by
        ext j
        simp only [below, mem_insert, mem_filter, mem_univ, true_and, hT]
        constructor
        · intro a
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · exact Or.inr a
          · exact Or.inl (rk_inj (a.trans hi.symm))
        · rintro (rfl | a)
          · omega
          · omega
      have belowdep : ∀ j ∈ T, insert j (below rk (rk j)) ⊆ T := by
        intro j hj k hk
        have rj : rk j < m := (mem_filter.1 hj).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_insert.1 hk with rfl | hk
        · exact rj
        · exact lt_trans (mem_filter.1 hk).2 rj
      have hdep : ∀ j ∈ T, Dep T (h j) := by
        intro j hj ω ω' e
        have a := fdep j ω ω' fun k hk => e k (belowdep j hj hk)
        have b := wdep j ω ω' fun k hk => e k (belowdep j hj (mem_insert_of_mem hk))
        simp only [hh, a, b]
      set G : (Fin N → A) → ℝ := fun ω => Real.exp (∑ j ∈ T, h j ω) with hG
      have Gdep : Dep T G := fun ω ω' e => by
        simp only [hG]
        rw [sum_congr rfl fun j hj => hdep j hj ω ω' e]
      have Ti : insert i (below rk (rk i)) = insert i T := by rw [hi]
      have Wi : Dep T (locExp (p i) (f i) i) := by rw [hT, ← hi]; exact wdep i
      have total : Dep (insert i T) (fun ω => G ω * Real.exp (h i ω)) := by
        intro ω ω' e
        have a := Gdep ω ω' fun k hk => e k (mem_insert_of_mem hk)
        have b := fdep i ω ω' (Ti ▸ e)
        have d := Wi ω ω' fun k hk => e k (mem_insert_of_mem hk)
        simp only [a, hh, b, d]
      have lhs : ∀ ω, mu ω * Real.exp (∑ j ∈ below rk (m + 1), h j ω) =
          mu ω * (G ω * Real.exp (h i ω)) := by
        intro ω
        rw [succ, sum_insert iT, Real.exp_add, mul_comm (Real.exp (h i ω))]
      rw [sum_congr rfl fun ω _ => lhs ω, sum_extend iT mu0 total]
      refine sum_le_sum fun ω _ => ?_
      change _ ≤ mu ω * G ω
      rcases (mu0 ω).eq_or_lt with z | z
      · rw [← z, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (mu0 ω)
      set P : A → ℝ := fun x => marg (insert i T) mu (Function.update ω i x) / marg T mu ω with hP
      have mpos : 0 < marg T mu ω := lt_of_lt_of_le z (self_le_marg _ mu0 _)
      have P0 : ∀ x, 0 ≤ P x := fun x => div_nonneg (marg_nonneg _ mu0 _) mpos.le
      have P1 : ∑ x, P x = 1 := by
        simp only [hP]
        rw [← sum_div, sum_marg_update iT, div_self mpos.ne']
      set v := locExp (p i) (f i) i ω with hv
      have val : ∀ x, G (Function.update ω i x) * Real.exp (h i (Function.update ω i x)) =
          G ω * Real.exp (-(c * v)) * Real.exp (f i (Function.update ω i x)) := by
        intro x
        have a : G (Function.update ω i x) = G ω := Gdep.update iT ω x
        have b : locExp (p i) (f i) i (Function.update ω i x) = v := Wi.update iT ω x
        rw [a]
        simp only [hh]
        rw [b, sub_eq_neg_add, Real.exp_add, hc]
        ring_nf
      have mean : ∑ x, P x * Real.exp (f i (Function.update ω i x)) ≤ Real.exp (c * v) := by
        have each : ∀ x, P x * Real.exp (f i (Function.update ω i x)) ≤
            P x + 2 * (Real.exp 1 - 1) *
              (p i (Function.update ω i x) * f i (Function.update ω i x)) := by
          intro x
          set y := f i (Function.update ω i x) with hy
          have y0 : 0 ≤ y := f0 _ _
          have conv : Real.exp y ≤ 1 + (Real.exp 1 - 1) * y := by
            have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1)
              (show 0 ≤ 1 - y by linarith [f1 i (Function.update ω i x)]) y0 (by ring)
            simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at this
            linarith
          refine (mul_le_mul_of_nonneg_left conv (P0 x)).trans ?_
          have key : P x * y ≤ 2 * (p i (Function.update ω i x) * y) := by
            rcases eq_or_ne y 0 with q | q
            · rw [q, mul_zero, mul_zero, mul_zero]
            have x0 : x ≠ 0 := by
              intro c'
              exact q (fz i _ (by rw [c', Function.update_self]))
            have b := bound i (Function.update ω i x) (by rw [Function.update_self]; exact x0) q
            have dT : marg T mu (Function.update ω i x) = marg T mu ω :=
              (marg_dep T mu).update iT ω x
            rw [hi, ← hT, dT] at b
            have : P x ≤ 2 * p i (Function.update ω i x) := by
              simp only [hP]
              rw [div_le_iff₀ mpos]
              exact b
            have := mul_le_mul_of_nonneg_right this y0
            linarith
          have := mul_le_mul_of_nonneg_left key e1
          nlinarith
        refine (sum_le_sum fun x _ => each x).trans ?_
        rw [sum_add_distrib, P1, ← mul_sum]
        have := Real.add_one_le_exp (c * v)
        rw [hc] at this ⊢
        rw [hv] at this ⊢
        unfold locExp at this ⊢
        linarith
      change ∑ x, P x * (G (Function.update ω i x) * Real.exp (h i (Function.update ω i x))) ≤ G ω
      have G0 : 0 ≤ G ω := (Real.exp_pos _).le
      calc ∑ x, P x * (G (Function.update ω i x) * Real.exp (h i (Function.update ω i x)))
          = G ω * Real.exp (-(c * v)) * ∑ x, P x * Real.exp (f i (Function.update ω i x)) := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ => by rw [val x]; ring
        _ ≤ G ω * Real.exp (-(c * v)) * Real.exp (c * v) :=
            mul_le_mul_of_nonneg_left mean (mul_nonneg G0 (Real.exp_pos _).le)
        _ = G ω := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have all : below rk N = univ := filter_true_of_mem fun i _ => rk_lt i
  have := step N le_rfl
  rwa [all] at this

/-- Markov's inequality for the supermartingale. -/
lemma tail {mu : (Fin N → A) → ℝ} (mu0 : ∀ ω, 0 ≤ mu ω) {Z : (Fin N → A) → ℝ}
    (h : ∑ ω, mu ω * Real.exp (Z ω) ≤ 1) (z : ℝ) :
    ∑ ω, mu ω * (if z ≤ Z ω then 1 else 0) ≤ Real.exp (-z) := by
  have : ∀ ω, mu ω * (if z ≤ Z ω then 1 else 0) ≤ Real.exp (-z) * (mu ω * Real.exp (Z ω)) := by
    intro ω
    have e : Real.exp (-z) * (mu ω * Real.exp (Z ω)) = mu ω * Real.exp (Z ω - z) := by
      rw [sub_eq_neg_add, Real.exp_add]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mu0 ω)
    split_ifs with c
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  refine (sum_le_sum fun ω _ => this ω).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

namespace IData

variable {D : IData N A}

/-- **Payment along the rightward reading** (`isO` positions, tests read the past). -/
theorem payR (h : D.Good) (f : Fin N → (Fin N → A) → ℝ) (f0 : ∀ i ω, 0 ≤ f i ω) (f1 : ∀ i ω, f i ω ≤ 1)
    (fz : ∀ i ω, ω i = 0 → f i ω = 0) (fO : ∀ i ω, f i ω ≠ 0 → D.isO i)
    (fdep : ∀ i, Dep (ivl 0 (i.val + 1)) (f i))
    (wdep : ∀ i, Dep (ivl 0 i.val) (locExp (D.pL i) (f i) i)) (z : ℝ) :
    ∑ ω, D.law ω * (if z ≤ ∑ i, (f i ω - 2 * (Real.exp 1 - 1) * locExp (D.pL i) (f i) i ω)
        then 1 else 0) ≤ Real.exp (-z) := by
  have bel : ∀ i : Fin N, below (N := N) (fun j => j.val) i.val = ivl 0 i.val := by
    intro i; ext j; simp [below]
  have ins : ∀ i : Fin N, insert i (ivl (N := N) 0 i.val) = ivl 0 (i.val + 1) := fun i =>
    ivl_insert_right i rfl (Nat.zero_le _)
  refine tail (law_nonneg h) (supermg (law_nonneg h) (law_sum h) (fun i => i.val) Fin.val_injective
    Fin.isLt D.pL f (fun i ω => pL_nonneg h i ω) f0 f1 fz (fun i => ?_) (fun i => ?_) ?_) z
  · rw [bel, ins]; exact fdep i
  · rw [bel]; exact wdep i
  · intro i ω hω hf
    rw [bel, ins]
    exact law_boundL h (fO i ω hf) hω (Nat.zero_le _)

/-- **Payment along the leftward reading** (`isE` positions, tests read the positions on the right). -/
theorem payL (h : D.Good) (f : Fin N → (Fin N → A) → ℝ) (f0 : ∀ i ω, 0 ≤ f i ω) (f1 : ∀ i ω, f i ω ≤ 1)
    (fz : ∀ i ω, ω i = 0 → f i ω = 0) (fE : ∀ i ω, f i ω ≠ 0 → D.isE i)
    (fdep : ∀ i, Dep (ivl i.val N) (f i))
    (wdep : ∀ i, Dep (ivl (i.val + 1) N) (locExp (D.pR i) (f i) i)) (z : ℝ) :
    ∑ ω, D.law ω * (if z ≤ ∑ i, (f i ω - 2 * (Real.exp 1 - 1) * locExp (D.pR i) (f i) i ω)
        then 1 else 0) ≤ Real.exp (-z) := by
  have bel : ∀ i : Fin N, below (N := N) (fun j => N - 1 - j.val) (N - 1 - i.val) = ivl (i.val + 1) N := by
    intro i; ext j
    have := i.isLt
    have := j.isLt
    simp only [below, mem_filter, mem_univ, true_and, mem_ivl]; omega
  have ins : ∀ i : Fin N, insert i (ivl (N := N) (i.val + 1) N) = ivl i.val N := fun i =>
    ivl_insert_left i rfl i.isLt
  refine tail (law_nonneg h) (supermg (law_nonneg h) (law_sum h) (fun i => N - 1 - i.val)
    (fun a b e => ?_) (fun i => ?_) D.pR f (fun i ω => pR_nonneg h i ω) f0 f1 fz (fun i => ?_)
    (fun i => ?_) ?_) z
  · refine Fin.ext ?_
    have e' : N - 1 - a.val = N - 1 - b.val := e
    have := a.isLt
    have := b.isLt
    omega
  · have := i.isLt; omega
  · rw [bel, ins]; exact fdep i
  · rw [bel]; exact wdep i
  · intro i ω hω hf
    rw [bel, ins]
    exact law_boundR h (fE i ω hf) hω (bEnd_le_card i) le_rfl

end IData

end Combined.Draw
