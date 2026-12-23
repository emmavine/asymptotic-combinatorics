module

public import RibbonTilings.Laws

/-!
# The motion of one colour

An abstract description of what the entropy argument needs, and its construction from the
eigenvectors of `Laws.lean`. The sign `true` is the sign `+` of the article.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

structure OneColour (C : Type) [Fintype C] (m B : ℕ) where
  law : Bool → C → ℝ
  P : Bool → C → C → ℝ
  bins : Bool → C → Fin m → ℤ
  σ : ℝ
  σ_pos : 0 < σ
  law_pos : ∀ s c, 0 < law s c
  law_sum : ∀ s, ∑ c, law s c = 1
  P_nonneg : ∀ s c c', 0 ≤ P s c c'
  P_sum : ∀ s c, ∑ c', P s c c' = 1
  balance : ∀ s c c', law s c * P s c c' = law (!s) c' * P (!s) c' c
  product : ∀ s c c', 0 < P s c c' → P s c c' * P (!s) c' c = (σ ^ 2)⁻¹
  bins_mono : ∀ s c, StrictMono (bins s c)
  bins_mem : ∀ s c i, 1 ≤ bins s c i ∧ bins s c i ≤ B
  bins_inj : ∀ s, Function.Injective (bins s)
  interlace : ∀ s c c', 0 < P s c c' →
    (∀ i, bins true (if s then c else c') i < bins false (if s then c' else c) i ∧
      ∀ j, i < j → bins false (if s then c' else c) i < bins true (if s then c else c') j)

theorem exists_oneColour (N m : ℕ) (h : m ≤ N) :
    ∃ O : OneColour (Cf N m) m (N + m), O.σ = sig N m := by
  classical
  obtain ⟨a, b, ha, hb, e1, e2⟩ := exists_eigen (N := N) (m := m) h
  have hne : Nonempty (Cf N m) := by
    refine ⟨⟨fun i => (i : ℕ) + 1, mem_cset.2 ⟨fun i => ⟨by omega, ?_⟩, fun i j hij => ?_⟩⟩⟩
    · have := i.isLt; omega
    · rw [Fin.lt_def] at hij; simp only; omega
  have hσ := sig_pos (N := N) (m := m) h
  set σ := sig N m with hσd
  set vec : Bool → Cf N m → ℝ := fun s => if s then a else b with hvec
  set K : Bool → Cf N m → Cf N m → Prop :=
    fun s c c' => if s then Il c.1 c'.1 else Il c'.1 c.1 with hK
  have vpos : ∀ s c, 0 < vec s c := by
    intro s c; cases s <;> simp [hvec, ha, hb]
  have eig : ∀ s c, ∑ c', (if K s c c' then vec (!s) c' else 0) = σ * vec s c := by
    intro s c
    cases s
    · simpa [hK, hvec] using e2 c
    · simpa [hK, hvec] using e1 c
  have Ksymm : ∀ s c c', K s c c' ↔ K (!s) c' c := by
    intro s c c'; cases s <;> simp [hK]
  set Z := ∑ c, a c ^ 2 with hZ
  have Zpos : 0 < Z := sum_pos (fun c _ => pow_pos (ha c) 2) univ_nonempty
  have Zb : ∑ c, b c ^ 2 = Z := by
    have h1 : ∑ x, a x * ∑ y, (if Il x.1 y.1 then b y else 0) = σ * Z := by
      rw [hZ, mul_sum]
      exact sum_congr rfl fun x _ => by rw [e1]; ring
    have h2 : ∑ x, a x * ∑ y, (if Il x.1 y.1 then b y else 0) = σ * ∑ y, b y ^ 2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have : ∑ x, a x * (if Il x.1 y.1 then b y else 0)
          = b y * ∑ x, (if Il x.1 y.1 then a x else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [this, e2]; ring
    exact mul_left_cancel₀ hσ.ne' (h2.symm.trans h1)
  have vsum : ∀ s, ∑ c, vec s c ^ 2 = Z := by
    intro s; cases s
    · simpa [hvec] using Zb
    · simp [hvec, hZ]
  set law : Bool → Cf N m → ℝ := fun s c => vec s c ^ 2 / Z with hlaw
  set P : Bool → Cf N m → Cf N m → ℝ :=
    fun s c c' => if K s c c' then vec (!s) c' / (σ * vec s c) else 0 with hP
  have Ppos : ∀ s c c', 0 < P s c c' → K s c c' := by
    intro s c c' h
    by_contra hk
    simp only [hP, if_neg hk, lt_self_iff_false] at h
  set bins : Bool → Cf N m → Fin m → ℤ :=
    fun s c i => c.1 i + (i : ℕ) + (if s then 0 else 1) with hbins
  refine ⟨{
    law := law, P := P, bins := bins, σ := σ, σ_pos := hσ
    law_pos := fun s c => div_pos (pow_pos (vpos s c) 2) Zpos
    law_sum := fun s => by
      simp only [hlaw]; rw [← sum_div, vsum, div_self Zpos.ne']
    P_nonneg := fun s c c' => by
      simp only [hP]
      split_ifs
      · exact div_nonneg (vpos _ _).le (mul_nonneg hσ.le (vpos _ _).le)
      · exact le_rfl
    P_sum := fun s c => by
      have : ∀ c', P s c c' = (if K s c c' then vec (!s) c' else 0) / (σ * vec s c) := by
        intro c'; simp only [hP]; split_ifs <;> simp
      simp only [this]
      rw [← sum_div, eig, div_self (mul_pos hσ (vpos s c)).ne']
    balance := fun s c c' => by
      simp only [hlaw, hP, Bool.not_not]
      by_cases hk : K s c c'
      · rw [if_pos hk, if_pos ((Ksymm s c c').1 hk)]
        have h1 := (vpos s c).ne'
        have h2 := (vpos (!s) c').ne'
        have h3 := hσ.ne'
        field_simp
      · rw [if_neg hk, if_neg fun h => hk ((Ksymm s c c').2 h), mul_zero, mul_zero]
    product := fun s c c' h => by
      have hk := Ppos s c c' h
      simp only [hP, Bool.not_not, if_pos hk, if_pos ((Ksymm s c c').1 hk)]
      have h1 := (vpos s c).ne'
      have h2 := (vpos (!s) c').ne'
      have h3 := hσ.ne'
      field_simp
    bins_mono := fun s c i j hij => by
      have := (mem_cset.1 c.2).2 hij
      rw [Fin.lt_def] at hij
      simp only [hbins]; omega
    bins_mem := fun s c i => by
      have := (mem_cset.1 c.2).1 i
      have := i.isLt
      simp only [hbins]
      split_ifs <;> push_cast <;> omega
    bins_inj := fun s c c' h => by
      apply Subtype.ext
      funext i
      have := congrFun h i
      simp only [hbins, add_left_inj] at this
      exact this
    interlace := fun s c c' h i => by
      have hk := Ppos s c c' h
      have il : Il (if s then c else c').1 (if s then c' else c).1 := by
        cases s <;> simpa [hK] using hk
      obtain ⟨h1, h2⟩ := il i
      simp only [hbins, Bool.false_eq_true, if_false, if_true, add_zero]
      refine ⟨by omega, fun j hij => ?_⟩
      have := h2 j hij
      rw [Fin.lt_def] at hij
      omega }, rfl⟩

namespace OneColour

variable {C : Type} [Fintype C] {m B : ℕ} (O : OneColour C m B)

lemma stationary (s : Bool) (c' : C) : ∑ c, O.law s c * O.P s c c' = O.law (!s) c' := by
  simp_rw [O.balance s]
  rw [← mul_sum, O.P_sum, mul_one]

/-- Entropy of one transition from the sign `s`. -/
noncomputable def ent (s : Bool) : ℝ :=
  ∑ c, O.law s c * ∑ c', O.P s c c' * -Real.log (O.P s c c')

lemma ent_add : O.ent true + O.ent false = 2 * Real.log O.σ := by
  have e : O.ent false = ∑ c, O.law true c * ∑ c', O.P true c c' * -Real.log (O.P false c' c) := by
    unfold ent
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
    have := O.balance false c' c
    rw [Bool.not_false] at this
    rw [← mul_assoc, ← mul_assoc, this]
  rw [e]
  unfold ent
  rw [← sum_add_distrib]
  have : ∀ c, O.law true c * ∑ c', O.P true c c' * -Real.log (O.P true c c')
      + O.law true c * ∑ c', O.P true c c' * -Real.log (O.P false c' c)
      = O.law true c * (2 * Real.log O.σ) := by
    intro c
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    have : ∀ c', O.P true c c' * -Real.log (O.P true c c')
        + O.P true c c' * -Real.log (O.P false c' c) = O.P true c c' * (2 * Real.log O.σ) := by
      intro c'
      rcases (O.P_nonneg true c c').lt_or_eq with h | h
      · have hp := O.product true c c' h
        rw [Bool.not_true] at hp
        have h2 : 0 < O.P false c' c := by
          refine lt_of_le_of_ne (O.P_nonneg _ _ _) fun h0 => ?_
          rw [← h0, mul_zero] at hp
          exact (inv_pos.2 (pow_pos O.σ_pos 2)).ne' hp.symm
        rw [← mul_add, ← neg_add, ← Real.log_mul h.ne' h2.ne', hp, Real.log_inv, neg_neg,
          Real.log_pow]
        push_cast; ring
      · simp [← h]
    simp only [this]
    rw [← sum_mul, O.P_sum, one_mul]
  simp only [this]
  rw [← sum_mul, O.law_sum, one_mul]

end OneColour

end RibbonTilings
