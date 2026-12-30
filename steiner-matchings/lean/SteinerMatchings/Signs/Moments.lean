module

public import SteinerMatchings.Signs.Rounding

@[expose] public section

/-! A recurrence for products of signs on any proper slot set. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η : ℝ} {q : Word d n → ℝ} {σ : Fin n → ℝ}

/-- The product moment for a prescribed set of slots. -/
def moment (q : Word d n → ℝ) (σ : Fin n → ℝ) (s : Finset (Fin d)) : ℝ :=
  av q (entry σ s)

theorem entry_insert (a : Fin d) (s : Finset (Fin d)) (ha : a ∉ s) (x : Word d n) :
    entry σ (insert a s) x = entry σ s x * σ (x a) := by
  rw [entry, prod_insert ha, mul_comm, entry]

theorem entry_erase (hu : ∀ z, |σ z| = 1) (a : Fin d) (s : Finset (Fin d)) (ha : a ∈ s)
    (x : Word d n) : entry σ s x * σ (x a) = entry σ (s.erase a) x := by
  rw [entry, ← prod_erase_mul _ _ ha, mul_assoc, sign_mul (hu _), mul_one]
  rfl

theorem entry_pair (σ ρ : Fin n → ℝ) (s : Finset (Fin d)) (x : Word d n) :
    entry (fun z => σ z * ρ z) s x = entry σ s x * entry ρ s x := by
  simp only [entry, prod_mul_distrib]

theorem moment_one (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1) (s : Finset (Fin d)) :
    |moment q σ s| ≤ 1 := by
  apply (abs_av_le hq (entry σ s)).trans_eq
  simp only [entry_unit hu, av_const hq]

theorem moment_empty (hq : DistinctLaw q) : moment q σ ∅ = 1 := by
  unfold moment
  have he : entry σ (∅ : Finset (Fin d)) = fun _ => 1 := by funext; simp [entry]
  rw [he, av_const hq]

theorem moment_step (hq : DistinctLaw q) (hn : d ≤ n) (hu : ∀ z, |σ z| = 1)
    (a : Fin d) (s : Finset (Fin d)) (ha : a ∉ s) (hs : s.card + 1 < d) :
    ((n : ℝ) - s.card) * moment q σ (insert a s) =
      (∑ z, σ z) * moment q σ s - ∑ b ∈ s, moment q σ (s.erase b) := by
  have he := draw (RingHom.id ℝ) hq hn s a ha hs (entry σ s)
    (fun x y h => prod_congr rfl fun b hb => congrArg σ (h b hb)) σ
  have hf : entry σ (insert a s) = fun x => entry σ s x * σ (x a) :=
    funext (entry_insert a s ha)
  have hg (x : Word d n) :
      entry σ s x * ((∑ z, σ z) - ∑ b ∈ s, σ (x b)) =
      (∑ z, σ z) * entry σ s x - ∑ b ∈ s, entry σ (s.erase b) x := by
    rw [mul_sub, mul_comm (entry σ s x) (∑ z, σ z), mul_sum]
    congr 1
    exact sum_congr rfl fun b hb => entry_erase hu b s hb x
  simp only [RingHom.id_apply, hg] at he
  unfold moment
  rw [hf, ← av_mul q (∑ z, σ z), ← av_sum, ← av_sub]
  exact he

theorem moment_two (hq : DistinctLaw q) (hn : d ≤ n) (hd : 4 ≤ d)
    (hu : ∀ z, |σ z| = 1) (hz : ∑ z, σ z = 0)
    (a b : Fin d) (hab : a ≠ b) :
    ((n : ℝ) - 1) * moment q σ {a, b} = -1 := by
  have he := moment_step hq hn hu a {b} (by simpa using hab) (by simp; omega)
  simpa [hz, moment_empty hq] using he

theorem moment_step_bound (h : Scale d n τ η) (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1)
    (a : Fin d) (s : Finset (Fin d)) (ha : a ∉ s) (hs : s.card + 1 < d) :
    (n : ℝ) * |moment q σ (insert a s)| ≤
      2 * (|∑ z, σ z| * |moment q σ s| + ∑ b ∈ s, |moment q σ (s.erase b)|) := by
  have hcard : (s.card : ℝ) ≤ d := by exact_mod_cast (show s.card ≤ d by omega)
  have hn : (0 : ℝ) ≤ (n : ℝ) - s.card := by linarith [h.twice]
  have he := congrArg (fun z : ℝ => |z|) (moment_step hq h.dn hu a s ha hs)
  simp only [abs_mul, abs_of_nonneg hn] at he
  have hb : ((n : ℝ) - s.card) * |moment q σ (insert a s)| ≤
      |∑ z, σ z| * |moment q σ s| + ∑ b ∈ s, |moment q σ (s.erase b)| := by
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add_right (abs_sum_le_sum_abs _ _) _
  have hx : (n : ℝ) ≤ 2 * ((n : ℝ) - s.card) := by linarith [h.twice]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num))

theorem moment_short (h : Scale d n τ η) (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1)
    (hm : |∑ z, σ z| ≤ 4 * τ * n) (s : Finset (Fin d)) (hne : 0 < s.card) (hs : s.card < d) :
    (d : ℝ) * |moment q σ s| ≤ 1 / 100 := by
  obtain ⟨a, ha⟩ := card_pos.mp hne
  let t := s.erase a
  have ht : t.card + 1 = s.card := card_erase_add_one ha
  have htd : (t.card : ℝ) ≤ d := by exact_mod_cast (show t.card ≤ d by omega)
  have hb := moment_step_bound h hq hu a t (notMem_erase _ _) (by omega)
  rw [show insert a t = s from insert_erase ha] at hb
  have hc : ∑ b ∈ t, |moment q σ (t.erase b)| ≤ (d : ℝ) := by
    apply (sum_le_sum (s := t) (fun b _ => moment_one hq hu (t.erase b))).trans
    simpa using htd
  have hd := (mul_le_of_le_one_right (abs_nonneg (∑ z, σ z)) (moment_one hq hu t)).trans hm
  have he : (n : ℝ) * |moment q σ s| ≤ 2 * (4 * τ * n + d) := by linarith
  apply le_of_mul_le_mul_left _ h.npos
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he h.dpos.le).trans
  linarith [mul_le_mul_of_nonneg_right h.dtau h.npos.le,
    mul_le_mul_of_nonneg_right h.small h.npos.le, mul_le_mul_of_nonneg_left h.wide (sq_nonneg (d : ℝ)),
    h.npos]

theorem moment_long (h : Scale d n τ η) (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1)
    (hm : |∑ z, σ z| ≤ 4 * τ * n) (s : Finset (Fin d)) (hne : 3 ≤ s.card) (hs : s.card < d) :
    (n : ℝ) * |moment q σ s| ≤ 2 * (|∑ z, σ z| / 100 + 1 / 100) := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  let t := s.erase a
  have ht : t.card + 1 = s.card := card_erase_add_one ha
  have htd : (t.card : ℝ) ≤ d := by exact_mod_cast (show t.card ≤ d by omega)
  have hb := moment_step_bound h hq hu a t (notMem_erase _ _) (by omega)
  rw [show insert a t = s from insert_erase ha] at hb
  have hc : ∑ b ∈ t, |moment q σ (t.erase b)| ≤ (1 : ℝ) / 100 := by
    apply le_of_mul_le_mul_left _ h.dpos
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ t, (1 : ℝ) / 100 := by
        apply sum_le_sum
        intro b hbt
        have := card_erase_add_one hbt
        exact moment_short h hq hu hm _ (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right htd (by norm_num)
  have hd : |moment q σ t| ≤ 1 / 100 := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (by linarith [h.d4] : (1 : ℝ) ≤ d)).trans
    exact moment_short h hq hu hm _ (by omega) (by omega)
  apply hb.trans
  linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (∑ z, σ z))]

theorem moment_balanced (h : Scale d n τ η) (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1)
    (hz : ∑ z, σ z = 0) (s : Finset (Fin d)) (hne : 3 ≤ s.card) (hs : s.card < d) :
    (n : ℝ) * |moment q σ s| ≤ 1 / 50 := by
  have hm : |∑ z, σ z| ≤ 4 * τ * n := by
    rw [hz, abs_zero]
    have := h.pos
    positivity
  have hh := moment_long h hq hu hm s hne hs
  rw [hz, abs_zero] at hh
  linarith

end

end SteinerMatchings.Signs
