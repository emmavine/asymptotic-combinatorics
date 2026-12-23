module

public import RuskeySavage.Selection.GlobalLaw
public import RuskeySavage.Selection.Lists.MirrorLaw
public import RuskeySavage.Selection.IntervalEntropy

@[expose] public section

/-!
# Exponential moments at exact positions

A position which is in no forbidden pair and which starts its block in the reading order keeps the law it has
under `Pi`, knowing everything already read (`law_exactL`, `law_exactR`). Hence, if each increment has
exponential moment at most one under `Pi` alone, knowing the past, so has the sum under `law` (`certL`,
`certR`). This is the certificate bound across the levels, with predictable weights.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- The positions of rank below `m`. -/
private def bel (rk : Fin N → ℕ) (m : ℕ) : Finset (Fin N) := univ.filter fun i => rk i < m

/-- Supermartingale along a reading order, for increments at positions of exact conditional law. -/
theorem supermg_exact {mu : (Fin N → A) → ℝ} (mu0 : ∀ ω, 0 ≤ mu ω) (mu1 : ∑ ω, mu ω = 1)
    (rk : Fin N → ℕ) (rk_inj : Function.Injective rk) (rk_lt : ∀ i, rk i < N)
    (h p : Fin N → (Fin N → A) → ℝ) (T : Fin N → Finset (Fin N))
    (hT : ∀ i j, j ∈ T i ↔ rk j < rk i) (hdep : ∀ i, Dep (insert i (T i)) (h i))
    (step : ∀ i, (∀ ω, h i ω = 0) ∨
      ((∀ ω, marg (insert i (T i)) mu ω = p i ω * marg (T i) mu ω) ∧
        ∀ ω, ∑ x, p i (Function.update ω i x) * Real.exp (h i (Function.update ω i x)) ≤ 1)) :
    ∑ ω, mu ω * Real.exp (∑ i, h i ω) ≤ 1 := by
  classical
  have main : ∀ m, m ≤ N → ∑ ω, mu ω * Real.exp (∑ i ∈ bel rk m, h i ω) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have : bel rk 0 = ∅ := filter_false_of_mem fun i _ => Nat.not_lt_zero _
      simp [this, mu1]
    | succ m ih =>
      intro hm
      refine le_trans ?_ (ih (by omega))
      obtain ⟨i, hi⟩ : ∃ i : Fin N, rk i = m := by
        set r : Fin N → Fin N := fun i => ⟨rk i, rk_lt i⟩ with hr
        have inj : Function.Injective r := fun a b e => rk_inj (congrArg Fin.val e)
        obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 inj ⟨m, by omega⟩
        exact ⟨i, congrArg Fin.val hi⟩
      have Ti : T i = bel rk m := by
        ext j
        rw [hT, hi]
        simp [bel]
      set U := bel rk m with hU
      have iU : i ∉ U := by
        rw [hU, bel, mem_filter]
        exact fun c => by omega
      have succ : bel rk (m + 1) = insert i U := by
        ext j
        simp only [bel, mem_insert, mem_filter, mem_univ, true_and, hU]
        constructor
        · intro a
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · exact Or.inr a
          · exact Or.inl (rk_inj (a.trans hi.symm))
        · rintro (rfl | a)
          · omega
          · omega
      have hd : ∀ j ∈ U, Dep U (h j) := by
        intro j hj
        refine (hdep j).mono fun q hq => ?_
        have rj : rk j < m := (mem_filter.1 hj).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        · exact rj
        · exact lt_trans ((hT _ _).1 hq) rj
      set G : (Fin N → A) → ℝ := fun ω => Real.exp (∑ j ∈ U, h j ω) with hG
      have Gdep : Dep U G := fun ω ω' e => by
        simp only [hG]
        rw [sum_congr rfl fun j hj => hd j hj ω ω' e]
      have total : Dep (insert i U) (fun ω => G ω * Real.exp (h i ω)) := by
        intro ω ω' e
        have a := Gdep ω ω' fun q hq => e q (mem_insert_of_mem hq)
        have b := hdep i ω ω' (Ti.symm ▸ e)
        simp only [a, b]
      have lhs : ∀ ω, mu ω * Real.exp (∑ j ∈ bel rk (m + 1), h j ω) = mu ω * (G ω * Real.exp (h i ω)) := by
        intro ω
        rw [succ, sum_insert iU, Real.exp_add, mul_comm (Real.exp (h i ω))]
      rw [sum_congr rfl fun ω _ => lhs ω, sum_extend iU mu0 total]
      refine sum_le_sum fun ω _ => ?_
      change _ ≤ mu ω * G ω
      rcases (mu0 ω).eq_or_lt with z | z
      · rw [← z, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (mu0 ω)
      have mpos : 0 < marg U mu ω := lt_of_lt_of_le z (self_le_marg _ mu0 _)
      have val : ∀ x, G (Function.update ω i x) = G ω := fun x => Gdep.update iU ω x
      have G0 : 0 ≤ G ω := (Real.exp_pos _).le
      rcases step i with z0 | ⟨ex, mg⟩
      · have P1 : ∑ x, marg (insert i U) mu (Function.update ω i x) / marg U mu ω = 1 := by
          rw [← sum_div, sum_marg_update iU, div_self mpos.ne']
        refine le_of_eq ?_
        calc ∑ x, marg (insert i U) mu (Function.update ω i x) / marg U mu ω *
              (G (Function.update ω i x) * Real.exp (h i (Function.update ω i x)))
            = ∑ x, marg (insert i U) mu (Function.update ω i x) / marg U mu ω * G ω :=
              sum_congr rfl fun x _ => by rw [val, z0, Real.exp_zero, mul_one]
          _ = G ω := by rw [← sum_mul, P1, one_mul]
      · have P : ∀ x, marg (insert i U) mu (Function.update ω i x) / marg U mu ω =
            p i (Function.update ω i x) := by
          intro x
          have e := ex (Function.update ω i x)
          rw [Ti] at e
          have dU : marg U mu (Function.update ω i x) = marg U mu ω := (marg_dep U mu).update iU ω x
          rw [e, dU, mul_div_assoc, div_self mpos.ne', mul_one]
        calc ∑ x, marg (insert i U) mu (Function.update ω i x) / marg U mu ω *
              (G (Function.update ω i x) * Real.exp (h i (Function.update ω i x)))
            = G ω * ∑ x, p i (Function.update ω i x) * Real.exp (h i (Function.update ω i x)) := by
              rw [mul_sum]
              exact sum_congr rfl fun x _ => by rw [P, val]; ring
          _ ≤ G ω * 1 := mul_le_mul_of_nonneg_left (mg ω) G0
          _ = G ω := mul_one _
  have all : bel rk N = univ := filter_true_of_mem fun i _ => rk_lt i
  have := main N le_rfl
  rwa [all] at this

namespace IData

variable {D : IData N A}

/-- Exact positions of the rightward reading: the first position of a block. -/
theorem certL (h : D.Good) (inc : Fin N → (Fin N → A) → ℝ)
    (hdep : ∀ i, Dep (ivl 0 (i.val + 1)) (inc i))
    (hz : ∀ i, (∀ ω, inc i ω = 0) ∨ (i.val = D.bStart i ∧ (∀ i' ω, D.G i' i ω = ∅) ∧
      ∀ ω, ∑ σ, D.Pi σ * Real.exp (inc i (Function.update ω i (σ i))) ≤ 1)) :
    ∑ ω, D.law ω * Real.exp (∑ i, inc i ω) ≤ 1 := by
  classical
  have ins : ∀ i : Fin N, insert i (ivl (N := N) 0 i.val) = ivl 0 (i.val + 1) := fun i =>
    ivl_insert_right i rfl (Nat.zero_le _)
  refine supermg_exact (law_nonneg h) (law_sum h) (fun i => i.val) Fin.val_injective Fin.isLt inc D.pL
    (fun i => ivl 0 i.val) (fun i j => by simp) (fun i => by rw [ins]; exact hdep i) fun i => ?_
  rcases hz i with z | ⟨st, hG, mg⟩
  · exact Or.inl z
  refine Or.inr ⟨fun ω => ?_, fun ω => ?_⟩
  · rw [ins]; exact law_exactL h hG ω (Nat.zero_le _)
  have pl : ∀ x, D.pL i (Function.update ω i x) = ∑ σ, if σ i = x then D.Pi σ else 0 := by
    intro x
    have e : ivl (N := N) i.val (i.val + 1) = {i} := by
      ext q; simp only [mem_ivl, mem_singleton, Fin.ext_iff]; omega
    unfold pL
    rw [← st, e, ivl_self, marg_empty, h.Pi_sum, div_one]
    unfold marg
    refine sum_congr rfl fun σ _ => ?_
    simp [Function.update_self]
  refine le_trans (le_of_eq ?_) (mg ω)
  simp only [pl, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq univ (σ i), if_pos (mem_univ _)]

/-- Exact positions of the leftward reading: the last position of a block. -/
theorem certR (h : D.Good) (inc : Fin N → (Fin N → A) → ℝ)
    (hdep : ∀ i, Dep (ivl i.val N) (inc i))
    (hz : ∀ i, (∀ ω, inc i ω = 0) ∨ (D.bEnd i = i.val + 1 ∧ (∀ i' ω, D.G i i' ω = ∅) ∧
      ∀ ω, ∑ σ, D.Pi σ * Real.exp (inc i (Function.update ω i (σ i))) ≤ 1)) :
    ∑ ω, D.law ω * Real.exp (∑ i, inc i ω) ≤ 1 := by
  classical
  have ins : ∀ i : Fin N, insert i (ivl (N := N) (i.val + 1) N) = ivl i.val N := fun i =>
    ivl_insert_left i rfl i.isLt
  refine supermg_exact (law_nonneg h) (law_sum h) (fun i => N - 1 - i.val) (fun a b e => ?_) (fun i => ?_)
    inc D.pR (fun i => ivl (i.val + 1) N) (fun i j => ?_) (fun i => by rw [ins]; exact hdep i) fun i => ?_
  · refine Fin.ext ?_
    have e' : N - 1 - a.val = N - 1 - b.val := e
    have := a.isLt
    have := b.isLt
    omega
  · have := i.isLt; omega
  · have := i.isLt
    have := j.isLt
    simp only [mem_ivl]; omega
  rcases hz i with z | ⟨st, hG, mg⟩
  · exact Or.inl z
  refine Or.inr ⟨fun ω => ?_, fun ω => ?_⟩
  · rw [ins]; exact law_exactR h hG ω (bEnd_le_card i) le_rfl
  have pr : ∀ x, D.pR i (Function.update ω i x) = ∑ σ, if σ i = x then D.Pi σ else 0 := by
    intro x
    have e : ivl (N := N) i.val (i.val + 1) = {i} := by
      ext q; simp only [mem_ivl, mem_singleton, Fin.ext_iff]; omega
    unfold pR
    rw [st, e, ivl_self, marg_empty, h.Pi_sum, div_one]
    unfold marg
    refine sum_congr rfl fun σ _ => ?_
    simp [Function.update_self]
  refine le_trans (le_of_eq ?_) (mg ω)
  simp only [pr, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq univ (σ i), if_pos (mem_univ _)]

end IData

end Combined.Draw
