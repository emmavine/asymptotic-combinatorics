module

public import RuskeySavage.Selection.TreeLaw

@[expose] public section

/-!
# Readings whose selection has the tree law

`ReadingsCore` asks for readings whose selection has the tree law (`sel`), with the statements about the unresolved
vertices, (T4) and (T6). The marginals, the degrees, the support, and the two concentration statements (concentration in one
rank, concentration by the boundary) are derived here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- What is needed for one datum, once the tree law is available. -/
structure ReadingsCore (c C K : ℝ) (M : Finset (Sym2 (V n))) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ)
    (BB : Finset (Sym2 (V n))) where
  N : ℕ
  A : Type
  fin : Fintype A
  dec : DecidableEq A
  zero : Zero A
  D : IData N A
  good : D.Good
  out : (Fin N → A) → DrawState n
  lv : V n → ℕ
  lv_mem : ∀ v, lv v ∈ univ.image D.blk
  /-- an edge of the forest does not leave its level -/
  lv_edge : ∀ u v, s(u, v) ∈ wsupp x → lv u = lv v
  dep_deg : ∀ v, Dep (univ.filter fun p => D.blk p = lv v) (fun ω => deg (out ω).1 v)
  dep_late : ∀ v, Dep (univ.filter fun p => D.blk p = lv v) (fun ω => v ∈ (out ω).2)
  dep_edge : ∀ e, ∃ r ∈ univ.image D.blk,
    Dep (univ.filter fun p => D.blk p = r) (fun ω => e ∈ (out ω).1)
  /-- the parent edges (rooting of the trees) -/
  par : V n → Sym2 (V n)
  par_ok : ParentOK x par
  /-- the selection has the tree law -/
  sel : ∀ h : Finset (Sym2 (V n)) → ℝ,
    ∑ ω, D.Pi ω * h (out ω).1 = ∑ S ∈ (wsupp x).powerset, treeW x par S * h S
  late_pos : ∀ ω, D.Possible ω → (out ω).2 ⊆ holes M ∪ specialEnds M k
  late : ∀ ω, D.Possible ω → ∀ t ∈ (out ω).2, deg (M ∪ (out ω).1) t = 2 ∧ 0 < deg (out ω).1 t
  late_marg : ∀ v, ∑ ω, D.Pi ω * (if v ∈ (out ω).2 then (1 : ℝ) else 0) ≤ lateP n
  late_mgf : ∀ (U : Finset (V n)) (r : ℕ),
    ∑ ω, D.Pi ω * Real.exp (2 * (((out ω).2 ∩ U.filter (fun v => lv v = r)).card : ℝ)) ≤
      Real.exp (K * (U.filter (fun v => lv v = r)).card * lateP n)
  cycles : ∀ ω, 0 < D.law ω → CyclesHit (M ∪ (out ω).1) (out ω).2
  lists : ∀ L ⊆ freeE M, (∀ v, deg L v ≤ 1) → L.Nonempty →
    ∀ y : Sym2 (V n) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → ∀ z : ℝ, 0 < z →
      ∑ ω, D.law ω * (if ∑ e ∈ L \ (chords M (out ω).1 (out ω).2 ∩ BB),
            y e * prodEnds (ellOf M (out ω).1 Y) e < (1 - C * zetaP n) * ∑ e ∈ L, y e - z
          then (1 : ℝ) else 0) ≤
        C * Real.exp (-c * qP n ^ 4 * z ^ 2 / L.card)

/-- Every selection datum has readings whose selection has the tree law. -/
def ReadingsCoreExist : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧ ∃ n₁ : ℕ,
    ∀ n ≥ n₁, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      Nonempty (ReadingsCore c C K M k x Y BB)

/-- The fields of `Readings` provided by the tree law. -/
theorem readings_of_core {c C K : ℝ} (hD : DrawData B₀ M o k x Y BB)
    (R : ReadingsCore c C K M k x Y BB) : Nonempty (Readings c C K M k x Y BB) := by
  classical
  letI := R.fin
  letI := R.dec
  letI := R.zero
  have good := R.good
  have par_ok := R.par_ok
  -- a state of positive mass has a selection of positive mass
  have pos : ∀ σ, 0 < R.D.Pi σ → (R.out σ).1 ⊆ wsupp x ∧ treeW x R.par (R.out σ).1 ≠ 0 := by
    intro σ hσ
    have key := R.sel (fun S => if S = (R.out σ).1 then (1 : ℝ) else 0)
    have l : 0 < ∑ ω, R.D.Pi ω * (if (R.out ω).1 = (R.out σ).1 then (1 : ℝ) else 0) := by
      refine lt_of_lt_of_le hσ (le_trans (le_of_eq ?_) (single_le_sum
        (f := fun ω => R.D.Pi ω * (if (R.out ω).1 = (R.out σ).1 then (1 : ℝ) else 0))
        (fun ω _ => mul_nonneg (good.Pi_nonneg ω) (by split_ifs <;> norm_num)) (mem_univ σ)))
      simp
    rw [key] at l
    simp only [mul_ite, mul_one, mul_zero] at l
    rw [sum_ite_eq' (wsupp x).powerset (R.out σ).1] at l
    split_ifs at l with h
    · exact ⟨mem_powerset.1 h, l.ne'⟩
    · exact absurd l (lt_irrefl 0)
  have witness : ∀ ω, R.D.Possible ω → ∀ r ∈ univ.image R.D.blk,
      ∃ σ, (∀ i ∈ univ.filter (fun p => R.D.blk p = r), σ i = ω i) ∧ 0 < R.D.Pi σ := by
    intro ω hω r hr
    obtain ⟨i, -, hi⟩ := mem_image.1 hr
    have h := hω i
    unfold marg at h
    obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    split_ifs at hσ with q
    · refine ⟨σ, fun j hj => q j ?_, (good.Pi_nonneg σ).lt_of_ne' hσ⟩
      unfold IData.blockOf
      rw [hi]; exact hj
    · exact absurd rfl hσ
  set SA : Finset (V n) → ℕ → Finset (V n) := fun A r =>
    (univ.filter fun v => balCoeff A v ≠ 0).filter fun v => R.lv v = r with hSA
  have disj : ∀ (A : Finset (V n)), ∀ r ∈ univ.image R.D.blk, ∀ r' ∈ univ.image R.D.blk, r ≠ r' →
      Disjoint (bdry (wsupp x) (SA A r)) (bdry (wsupp x) (SA A r')) := by
    intro A r _ r' _ hne
    refine disjoint_left.2 fun e h1 h2 => hne ?_
    obtain ⟨heF, ⟨a, hae, ha⟩, -⟩ := mem_filter.1 h1
    obtain ⟨-, ⟨b, hbe, hb⟩, -⟩ := mem_filter.1 h2
    have ea := (mem_filter.1 ha).2
    have eb := (mem_filter.1 hb).2
    rcases eq_or_ne a b with h | h
    · rw [← ea, ← eb, h]
    · have : e = s(a, b) := (Sym2.mem_and_mem_iff h).1 ⟨hae, hbe⟩
      rw [← ea, ← eb]; exact R.lv_edge a b (this ▸ heF)
  exact ⟨{
    N := R.N, A := R.A, fin := R.fin, dec := R.dec, zero := R.zero
    D := R.D, good := R.good, out := R.out, lv := R.lv, lv_mem := R.lv_mem
    dep_deg := R.dep_deg, dep_late := R.dep_late, dep_edge := R.dep_edge
    sub := by
      intro ω hω e he
      obtain ⟨r, hr, d⟩ := R.dep_edge e
      obtain ⟨σ, ag, hσ⟩ := witness ω hω r hr
      exact (pos σ hσ).1 (Eq.mpr (d σ ω ag) he)
    deg_le := by
      intro ω hω v
      obtain ⟨σ, ag, hσ⟩ := witness ω hω (R.lv v) (R.lv_mem v)
      have e : deg (R.out σ).1 v = deg (R.out ω).1 v := R.dep_deg v σ ω ag
      rw [← e]
      exact treeW_deg hD par_ok (pos σ hσ).1 (pos σ hσ).2 v
    late_pos := R.late_pos, late := R.late
    marginal := by
      intro e _
      rw [R.sel (fun S => if e ∈ S then (1 : ℝ) else 0)]
      exact treeW_marg hD par_ok e
    mgf := by
      intro a r
      rw [R.sel (fun S => Real.exp (∑ v ∈ univ.filter (fun v => R.lv v = r),
        a v * ((deg S v : ℝ) - wdeg x v)))]
      set a' : V n → ℝ := fun v => if R.lv v = r then a v else 0 with ha'
      have e : ∀ S ∈ (wsupp x).powerset,
          ∑ v ∈ univ.filter (fun v => R.lv v = r), a v * ((deg S v : ℝ) - wdeg x v) =
            ∑ v, a' v * (dg (wsupp x) v S - wdeg x v) := by
        intro S hS
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        simp only [ha', ite_mul, zero_mul, dg_deg hD par_ok (mem_powerset.1 hS)]
      rw [sum_congr rfl fun S hS => by rw [e S hS]]
      refine (treeW_mgf hD par_ok a').trans (Real.exp_le_exp.2 ?_)
      rw [sum_filter]
      refine sum_le_sum fun v _ => ?_
      simp only [ha']
      split_ifs
      · have := sq_nonneg (a v); linarith
      · norm_num
    nb := fun A r => (bdry (wsupp x) (SA A r)).card
    nb_le := by
      intro A
      rw [← card_biUnion (disj A)]
      unfold innerCount
      refine card_le_card fun e he => ?_
      obtain ⟨r, -, h⟩ := mem_biUnion.1 he
      obtain ⟨heF, ⟨a, hae, ha⟩, b, hbe, hb⟩ := mem_filter.1 h
      have hf := supp_free hD heF
      refine mem_filter.2 ⟨hf, ?_⟩
      have hab : a ≠ b := fun c => hb (c ▸ ha)
      have es : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hae, hbe⟩
      subst es
      have hlv : R.lv b = r := (R.lv_edge a b heF).symm.trans (mem_filter.1 ha).2
      have ca : balCoeff A a ≠ 0 := (mem_filter.1 (mem_filter.1 ha).1).2
      have cb : balCoeff A b = 0 := by
        by_contra c
        exact hb (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, c⟩, hlv⟩)
      have sg := Combined.sgn_adj (mem_freeE.1 hf).1
      have iff : a ∈ A ↔ b ∈ A := by
        unfold sgn at sg
        unfold balCoeff at ca cb
        by_cases pa : IsEvenV a <;> by_cases pb : IsEvenV b
        · rw [if_pos pa, if_pos pb] at sg; norm_num at sg
        · rw [if_pos pa] at ca
          rw [if_neg pb] at cb
          split_ifs at ca cb with h1 h2 <;> simp_all
        · rw [if_neg pa] at ca
          rw [if_pos pb] at cb
          split_ifs at ca cb with h1 h2 <;> simp_all
        · rw [if_neg pa, if_neg pb] at sg; norm_num at sg
      by_cases q : a ∈ A
      · refine Or.inl fun v hv => ?_
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        exacts [q, iff.1 q]
      · refine Or.inr fun v hv => ?_
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        exacts [q, fun c => q (iff.2 c)]
    bal := by
      intro A t r
      rw [R.sel (fun S => Real.exp (t * ∑ v ∈ univ.filter (fun v => R.lv v = r),
        balCoeff A v * ((deg S v : ℝ) - wdeg x v)))]
      have e : ∀ S ∈ (wsupp x).powerset,
          ∑ v ∈ univ.filter (fun v => R.lv v = r), balCoeff A v * ((deg S v : ℝ) - wdeg x v) =
            ∑ v ∈ SA A r, sgn v * (dg (wsupp x) v S - wdeg x v) := by
        intro S hS
        have c : ∀ v, balCoeff A v = if balCoeff A v ≠ 0 then sgn v else 0 := by
          intro v
          unfold balCoeff sgn
          split_ifs <;> simp_all
        simp only [hSA]
        rw [filter_comm, sum_filter (s := univ.filter fun v => R.lv v = r)]
        refine sum_congr rfl fun v _ => ?_
        conv_lhs => rw [c v]
        rw [ite_mul, zero_mul, dg_deg hD par_ok (mem_powerset.1 hS)]
      rw [sum_congr rfl fun S hS => by rw [e S hS]]
      refine (treeW_bal hD par_ok (SA A r) t).trans (Real.exp_le_exp.2 ?_)
      have : 0 ≤ t ^ 2 * ((bdry (wsupp x) (SA A r)).card : ℝ) := by positivity
      linarith
    late_marg := R.late_marg, late_mgf := R.late_mgf, cycles := R.cycles, lists := R.lists }⟩

theorem readingsExist_of (H : ReadingsCoreExist) : ReadingsExist := by
  intro B₀ hB
  obtain ⟨c, C, K, hc, hC, hK, n₁, h⟩ := H B₀ hB
  refine ⟨c, C, K, hc, hC, hK, n₁, fun n hn M o k x Y BB hD => ?_⟩
  obtain ⟨R⟩ := h n hn M o k x Y BB hD
  exact readings_of_core hD R

/-- **Reduction of `InterfaceT`** to the smaller statement. -/
theorem interfaceT_of_core (H : ReadingsCoreExist) : InterfaceT := interfaceT_of (readingsExist_of H)

/-! ## A realisation with one block -/

end Combined.Draw
