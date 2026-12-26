module

public import Groups.Steps
public import Groups.Rect.List

/-!
# `StepRect`

With `L = n^(1 - α/3) (log n)²`, one integer `A = ⌈M L⌉` bounds all the numbers of uses, and `K A < |X|` for `n` large because
`|X| ≥ n / (log n)²` and `L (log n)² / n = n^(-α/3) (log n)⁴ → 0`.
-/

@[expose] public section

namespace Groups.RectProof

open Finset Filter
open scoped Topology

/-- `n^(1 - α/3) (log n)⁴` is small with respect to `n`. -/
lemma small_Lr {α : ℝ} (hα : 0 < α) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ κ * Lr α n * Real.log n ^ 2 ≤ n := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show 0 < α / 3 by positivity)).bound (inv_pos.2 hκ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 3] with n hn h3
  refine ⟨h3, ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have e4 : Real.log n ^ (4 : ℝ) = Real.log n ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg l0 _), Real.norm_of_nonneg (Real.rpow_nonneg n0.le _), e4,
    inv_mul_eq_div, le_div_iff₀ hκ] at hn
  have e : (n : ℝ) ^ (1 - α / 3) * (n : ℝ) ^ (α / 3) = n := by
    rw [← Real.rpow_add n0, sub_add_cancel, Real.rpow_one]
  calc κ * Lr α n * Real.log n ^ 2 = (n : ℝ) ^ (1 - α / 3) * (Real.log n ^ 4 * κ) := by unfold Lr; ring
    _ ≤ (n : ℝ) ^ (1 - α / 3) * (n : ℝ) ^ (α / 3) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = n := e

theorem stepRect : StepRect := by
  intro sparse α hα hα1
  obtain ⟨C0, n₁, hsp⟩ := sparse α hα hα1
  set M : ℝ := |C0| + 1 with hM
  have M1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg C0]
  have MC : C0 ≤ M := by rw [hM]; linarith [le_abs_self C0]
  set c : ℕ := ⌈M⌉₊ with hc
  have cM : M ≤ c := Nat.le_ceil M
  set κ : ℝ := (200 + 40 * (c : ℝ)) * (2 * M) + 1 with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (small_Lr hα κ κ0)
  refine ⟨(30 + 5 * (c : ℝ)) * (2 * M) + 2 * (c + 1), max n₁ n₂, ?_⟩
  intro J X _ _ _ _ sg Φ hn hXJ hJX hsg hΦ
  obtain ⟨n3, hsm⟩ := hn₂ _ ((le_max_right _ _).trans hn)
  obtain ⟨F, Y, _, _, _, _, l, l1, l2, l3, l4, l5, l6, l7⟩ := hsp J X sg ((le_max_left _ _).trans hn) hXJ hJX hsg
  set n : ℕ := Fintype.card J with hnJ
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have lg : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast n3
    linarith [Real.exp_one_lt_d9]
  set L : ℝ := Lr α n with hL
  have pow1 : (n : ℝ) ^ (1 - α) ≤ L := by
    have h1 : (n : ℝ) ^ (1 - α) ≤ (n : ℝ) ^ (1 - α / 3) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    refine h1.trans ?_
    rw [hL]; unfold Lr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ lg)
  have L1 : 1 ≤ L := (Real.one_le_rpow n1 (by linarith)).trans pow1
  have L0 : 0 < L := by linarith
  set A : ℕ := ⌈M * L⌉₊ with hA
  have AL : M * L ≤ A := Nat.le_ceil _
  have AU : (A : ℝ) ≤ 2 * M * L := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ M * L by positivity)).le
    have h2 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le M1 L1
    linarith
  have CL : C0 * L ≤ A := (mul_le_mul_of_nonneg_right MC L0.le).trans AL
  have LA : L ≤ A := (le_mul_of_one_le_left L0.le M1).trans AL
  have inp : Input sg Φ l c A := by
    refine ⟨l1, l3, fun p => ?_, fun a => ?_, fun s => ?_, ?_, fun i => ?_, fun x => ?_, fun i => ?_, fun x => ?_, hΦ.out, ?_,
      ?_, hXJ⟩
    · exact_mod_cast (l4 p).trans (MC.trans cM)
    · exact_mod_cast (l5 a).trans CL
    · exact_mod_cast (l6 s).trans CL
    · have h1 : (n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2 ≤ L * L := by
        have e : L * L = (n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2 * Real.log n ^ 2 := by
          have e1 : (n : ℝ) ^ (2 - 2 * α / 3) = (n : ℝ) ^ (1 - α / 3) * (n : ℝ) ^ (1 - α / 3) := by
            rw [← Real.rpow_add n0]; congr 1; ring
          rw [hL, e1]; unfold Lr; ring
        rw [e]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ lg)
      have h2 : (l.card : ℝ) ≤ A * A := by
        calc (l.card : ℝ) ≤ C0 * ((n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2) := l7
          _ ≤ M * ((n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2) := mul_le_mul_of_nonneg_right MC (by positivity)
          _ ≤ M * (L * L) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (M * L) * L := by ring
          _ ≤ A * A := mul_le_mul AL LA L0.le (Nat.cast_nonneg _)
      exact_mod_cast h2
    · exact_mod_cast (hsg.row i).trans (pow1.trans LA)
    · exact_mod_cast (hsg.col x).trans (pow1.trans LA)
    · exact_mod_cast (hΦ.row i).trans (pow1.trans LA)
    · exact_mod_cast (hΦ.col x).trans (pow1.trans LA)
    · exact_mod_cast L1.trans LA
    · have h1 : κ * L ≤ Fintype.card X := by
        have h2 := hsm.trans hJX
        exact le_of_mul_le_mul_right h2 (by positivity)
      have h2 : ((200 + 40 * c : ℕ) : ℝ) * A < Fintype.card X := by
        push_cast
        have h3 := mul_le_mul_of_nonneg_left AU (show (0 : ℝ) ≤ 200 + 40 * c by positivity)
        have e : κ * L = (200 + 40 * (c : ℝ)) * (2 * M * L) + L := by rw [hκ]; ring
        linarith
      exact_mod_cast h2
  obtain ⟨D⟩ := inp.exists_data
  -- the counts for one sign
  have us : ∀ p, uses (D.list l) p ≤ 2 * (c + 1) := by
    intro p
    have h1 := D.list_uses inp true p
    have h2 := D.list_uses inp false p
    have h3 : (D.list l).filter (fun r => r.Pos p ∨ r.Neg p) ⊆
        ((D.list l).filter fun ρ => Sgn ρ true p) ∪ (D.list l).filter fun ρ => Sgn ρ false p := by
      intro r hr
      obtain ⟨h4, h5 | h5⟩ := mem_filter.1 hr
      exacts [mem_union_left _ (mem_filter.2 ⟨h4, h5⟩), mem_union_right _ (mem_filter.2 ⟨h4, h5⟩)]
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    unfold uses
    omega
  have k0 : (0 : ℝ) ≤ 2 * ((c : ℝ) + 1) := by positivity
  have k1 : (0 : ℝ) ≤ (30 + 5 * (c : ℝ)) * (2 * M) := by positivity
  have bound : ∀ m : ℕ, m ≤ (30 + 5 * c) * A → (m : ℝ) ≤ ((30 + 5 * (c : ℝ)) * (2 * M) + 2 * (c + 1)) * L := by
    intro m hm
    have h1 : (m : ℝ) ≤ (30 + 5 * (c : ℝ)) * A := by exact_mod_cast hm
    have h2 := mul_le_mul_of_nonneg_left AU (show (0 : ℝ) ≤ 30 + 5 * c by positivity)
    have h3 := mul_nonneg k0 L0.le
    calc (m : ℝ) ≤ (30 + 5 * (c : ℝ)) * (2 * M * L) := h1.trans h2
      _ ≤ _ := by linarith
  refine ⟨D.list l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 hρ
    exact D.fin_ok inp hr hv
  · intro E hE hz
    obtain ⟨S, hS, hcl, hsum⟩ := l2 E hE hz
    refine ⟨D.list S, biUnion_subset_biUnion_of_subset_left _ hS, fun p => ⟨?_, ?_⟩, D.list_sum inp hS hsum⟩
    · exact (card_le_card fun r hr => mem_filter.2 ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2⟩).trans
        (D.list_clean inp hS hcl true p)
    · exact (card_le_card fun r hr => mem_filter.2 ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2⟩).trans
        (D.list_clean inp hS hcl false p)
  · intro ρ hρ p
    obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 hρ
    exact ⟨fun h => D.fin_sign inp hr hv true h, fun h => D.fin_sign inp hr hv false h⟩
  · intro p
    have h1 : (uses (D.list l) p : ℝ) ≤ 2 * ((c : ℝ) + 1) := by exact_mod_cast us p
    linarith
  · intro p j
    constructor
    · exact (card_le_card fun r hr => mem_filter.2 ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2⟩).trans
        (D.list_partner inp true p j)
    · exact (card_le_card fun r hr => mem_filter.2 ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2⟩).trans
        (D.list_partner inp false p j)
  · intro i
    refine bound _ ((D.list_row inp i).trans (Nat.mul_le_mul_right _ (by omega)))
  · intro x
    exact bound _ (D.list_col inp x)

end Groups.RectProof
