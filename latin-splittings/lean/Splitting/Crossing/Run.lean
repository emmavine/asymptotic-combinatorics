module

public import Splitting.Crossing.Total
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Truncation of the jumps at the first uncharged cut -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

variable {n : ℕ} [NeZero n]

/-- Cuts after u that belong to S, up to the first that does not. -/
theorem exists_run (S : Finset (ZMod n)) (hS : S.card < n) (u : ZMod n) :
    ∃ k : ℕ, k ≤ S.card ∧ k < n ∧ (∀ m < k, u + 1 + (m : ZMod n) ∈ S) ∧
      u + 1 + (k : ZMod n) ∉ S := by
  have hex : ∃ s, s ∉ S := by
    by_contra! h
    have : S = univ := eq_univ_of_forall h
    rw [this, card_univ, ZMod.card] at hS
    exact lt_irrefl _ hS
  obtain ⟨s, hs⟩ := hex
  have hm : u + 1 + (((s - u - 1).val : ℕ) : ZMod n) ∉ S := by
    rw [ZMod.natCast_zmod_val, show u + 1 + (s - u - 1) = s by ring]
    exact hs
  have hP : ∃ k : ℕ, u + 1 + (k : ZMod n) ∉ S := ⟨_, hm⟩
  have hlt : Nat.find hP < n := (Nat.find_min' hP hm).trans_lt (ZMod.val_lt _)
  have hall : ∀ m < Nat.find hP, u + 1 + (m : ZMod n) ∈ S :=
    fun m h => not_not.mp (Nat.find_min hP h)
  refine ⟨Nat.find hP, ?_, hlt, hall, Nat.find_spec hP⟩
  have := card_le_card_of_injOn (s := range (Nat.find hP)) (t := S)
    (fun m : ℕ => u + 1 + (m : ZMod n)) (fun m h => hall m (mem_range.mp h)) (by
      intro x hx y hy he
      have hx' := mem_range.mp hx
      have hy' := mem_range.mp hy
      have := congrArg ZMod.val (add_left_cancel he)
      rwa [ZMod.val_natCast_of_lt (hx'.trans hlt), ZMod.val_natCast_of_lt (hy'.trans hlt)] at this)
  simpa using this

/-- A negative jump crosses each of the next cuts. -/
theorem cr_step {u : ZMod n} {j : ℤ} {m : ℕ} (hm : (m : ℤ) < -j) (hn : m < n) :
    cr u j (u + 1 + (m : ZMod n)) ≤ -1 := by
  have h := cr_mul u j (u + 1 + (m : ZMod n))
  have h₁ : u - (u + 1 + (m : ZMod n)) = -(m : ZMod n) - 1 := by ring
  have h₂ := val_reflect (m : ZMod n)
  rw [ZMod.val_natCast_of_lt hn] at h₂
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j - 1 - m by omega)
  have h₃ : u - (j : ZMod n) - (u + 1 + (m : ZMod n)) = (a : ZMod n) := by
    have : ((-j - 1 - m : ℤ) : ZMod n) = ((a : ℤ) : ZMod n) := congrArg _ ha
    push_cast at this
    rw [← this]
    ring
  rw [h₁, h₂, h₃] at h
  have h₄ : ((a : ZMod n).val : ℤ) ≤ a := by
    rw [ZMod.val_natCast]
    exact_mod_cast Nat.mod_le a n
  have h₅ : (n : ℤ) * cr u j (u + 1 + (m : ZMod n)) ≤ n * (-1) := by
    rw [h]
    linarith
  exact le_of_mul_le_mul_left h₅ (pos (n := n))

namespace Labels

variable {E : Type} [Fintype E] {d : Labels E n} {a b c : Fin 3} {R K μ T l m h ν : ℕ}

variable (d) in
/-- The sum of the parts, kept between zero and the jump. -/
def cut (R : ℕ) (e : E) : ℤ :=
  if 0 ≤ d.j e then min (d.parts R e) (d.j e) else max (d.parts R e) (d.j e)

theorem parts_nonneg {e : E} (he : 0 ≤ d.j e) : 0 ≤ d.parts R e :=
  add_nonneg (add_nonneg (d.part_nonneg he) (d.part_nonneg he)) (d.part_nonneg he)

theorem parts_nonpos {e : E} (he : d.j e ≤ 0) : d.parts R e ≤ 0 :=
  add_nonpos (add_nonpos (d.part_nonpos he) (d.part_nonpos he)) (d.part_nonpos he)

theorem cut_nonneg {e : E} (he : 0 ≤ d.j e) : 0 ≤ d.cut R e ∧ d.cut R e ≤ d.j e := by
  rw [cut, if_pos he]
  exact ⟨le_min (parts_nonneg he) he, min_le_right _ _⟩

theorem cut_neg {e : E} (he : d.j e < 0) : d.j e ≤ d.cut R e ∧ d.cut R e ≤ 0 := by
  rw [cut, if_neg (not_le.mpr he)]
  exact ⟨le_max_right _ _, max_le (parts_nonpos he.le) he.le⟩

theorem cut_abs (e : E) : |d.parts R e - d.cut R e| ≤ |d.parts R e| ∧
    |d.cut R e| ≤ |d.parts R e| := by
  rcases le_or_gt 0 (d.j e) with he | he
  · have h₁ := parts_nonneg (R := R) he
    have h₂ := (cut_nonneg (R := R) he).1
    have h₃ : d.cut R e ≤ d.parts R e := by
      rw [cut, if_pos he]
      exact min_le_left _ _
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, h₃⟩
  · have h₁ := parts_nonpos (R := R) he.le
    have h₂ := (cut_neg (R := R) he).2
    have h₃ : d.parts R e ≤ d.cut R e := by
      rw [cut, if_neg (not_le.mpr he)]
      exact le_max_left _ _
    rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith⟩

theorem parts_abs (e : E) :
    |d.parts R e| ≤ |d.part R 0 e| + |d.part R 1 e| + |d.part R 2 e| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- With a single nonzero part nothing is cut. -/
theorem cut_single {e : E} (i : Fin 3) (h : d.parts R e = d.part R i e) :
    d.parts R e - d.cut R e = 0 := by
  have h₁ := d.part_abs (R := R) (a := i) e
  rw [← h] at h₁
  rcases le_or_gt 0 (d.j e) with he | he
  · have h₂ := parts_nonneg (R := R) he
    rw [abs_of_nonneg h₂, abs_of_nonneg he] at h₁
    rw [cut, if_pos he, min_eq_left h₁, sub_self]
  · have h₂ := parts_nonpos (R := R) he.le
    rw [abs_of_nonpos h₂, abs_of_neg he] at h₁
    rw [cut, if_neg (not_le.mpr he), max_eq_left (by linarith), sub_self]

theorem Sizes.cut_error (hs : d.Sizes R K μ T l m h ν) :
    (l : ℤ) * ∑ e, |d.parts R e - d.cut R e| ≤ 9 * waste n R K l m := by
  classical
  let N (e : E) : ℤ := |d.part R 0 e| + |d.part R 1 e| + |d.part R 2 e|
  have N0 (e : E) : 0 ≤ N e := by positivity
  let F (a b : Fin 3) : Finset E := univ.filter fun e => d.part R a e ≠ 0 ∧ d.part R b e ≠ 0
  have pair {a b : Fin 3} (hab : a ≠ b) : (l : ℤ) * ∑ e ∈ F a b, N e ≤ 3 * waste n R K l m := by
    simp only [N, sum_add_distrib]
    have h₀ := hs.double hab 0
    have h₁ := hs.double hab 1
    have h₂ := hs.double hab 2
    linarith
  have point (e : E) : |d.parts R e - d.cut R e| ≤ (if e ∈ F 0 1 then N e else 0) +
      (if e ∈ F 0 2 then N e else 0) + if e ∈ F 1 2 then N e else 0 := by
    have hz := N0 e
    have big : |d.parts R e - d.cut R e| ≤ N e := (cut_abs e).1.trans (parts_abs e)
    simp only [F, mem_filter, mem_univ, true_and]
    by_cases p₀ : d.part R 0 e = 0 <;> by_cases p₁ : d.part R 1 e = 0 <;>
      by_cases p₂ : d.part R 2 e = 0
    · rw [cut_single 0 (by simp [parts, p₀, p₁, p₂])]
      simp [p₀, p₁, p₂]
    · rw [cut_single 2 (by simp [parts, p₀, p₁])]
      simp [p₀, p₁, p₂]
    · rw [cut_single 1 (by simp [parts, p₀, p₂])]
      simp [p₀, p₁, p₂]
    · simpa [p₀, p₁, p₂] using big
    · rw [cut_single 0 (by simp [parts, p₁, p₂])]
      simp [p₀, p₁, p₂]
    · simpa [p₀, p₁, p₂] using big
    · simpa [p₀, p₁, p₂] using big
    · simp only [p₀, p₁, p₂, not_false_eq_true, and_self, ne_eq, if_true]
      linarith
  have total : ∑ e, |d.parts R e - d.cut R e| ≤
      (∑ e ∈ F 0 1, N e) + (∑ e ∈ F 0 2, N e) + ∑ e ∈ F 1 2, N e := by
    refine (sum_le_sum fun e _ => point e).trans_eq ?_
    simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
  have h₁ := mul_le_mul_of_nonneg_left total (show (0 : ℤ) ≤ l by positivity)
  have h₂ := pair (show (0 : Fin 3) ≠ 1 by decide)
  have h₃ := pair (show (0 : Fin 3) ≠ 2 by decide)
  have h₄ := pair (show (1 : Fin 3) ≠ 2 by decide)
  linarith

theorem Sizes.cut_total (hs : d.Sizes R K μ T l m h ν) :
    (l : ℤ) * |2 * (∑ e, d.cut R e) - 3 * (n * d.J)| ≤
      3 * (l * (h * K)) + 30 * waste n R K l m := by
  have h₁ := hs.total
  have h₂ := hs.cut_error
  have e₁ : 2 * (∑ e, d.cut R e) - 3 * (n * d.J) =
      (2 * (∑ e, d.parts R e) - 3 * (n * d.J)) -
        2 * ∑ e, (d.parts R e - d.cut R e) := by
    rw [sum_sub_distrib]
    ring
  have h₃ : |2 * (∑ e, d.cut R e) - 3 * (n * d.J)| ≤
      |2 * (∑ e, d.parts R e) - 3 * (n * d.J)| + 2 * ∑ e, |d.parts R e - d.cut R e| := by
    rw [e₁]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℤ) ≤ l by positivity)
  linarith

/-- Length of the initial run of charged cuts at each letter, and what it controls. -/
theorem runs (d : Labels E n) (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (hRK : R * K < n) :
    ∃ k : Fin 3 → Fin n → ℕ, (∀ i v, k i v ≤ R * K) ∧
      (∀ i v, R * (univ.filter fun e => d.p i e = v ∧ d.j e < -(k i v : ℤ)).card < n) ∧
      ∀ e, d.j e < 0 → d.cut R e ≠ d.j e → d.cut R e ≤ -∑ i, (k i (d.p i e) : ℤ) := by
  have hc (i : Fin 3) := d.charged_card hK R i
  choose k hk₁ hk₂ hk₃ hk₄ using fun i v =>
    exists_run (d.charged R i) ((hc i).trans_lt hRK) (d.ψ i v)
  have bound (i : Fin 3) (e : E) (he : d.j e < 0) (t : ℕ) (h₁ : t ≤ k i (d.p i e))
      (h₂ : (t : ℤ) ≤ -d.j e) : d.part R i e ≤ -(t : ℤ) := by
    let f (m : ℕ) : ZMod n := d.ψ i (d.p i e) + 1 + (m : ZMod n)
    have inj : Set.InjOn f (range t) := by
      intro x hx y hy hh
      have hx' := (mem_range.mp hx).trans_le h₁
      have hy' := (mem_range.mp hy).trans_le h₁
      have := congrArg ZMod.val (add_left_cancel hh)
      rwa [ZMod.val_natCast_of_lt (hx'.trans (hk₂ _ _)),
        ZMod.val_natCast_of_lt (hy'.trans (hk₂ _ _))] at this
    have hsub : (range t).image f ⊆ d.charged R i := by
      intro s hs
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hs
      exact hk₃ _ _ m ((mem_range.mp hm).trans_le h₁)
    calc
      _ ≤ ∑ s ∈ (range t).image f, d.at_ i e s :=
        by
          rw [part, ← sum_sdiff hsub]
          have := sum_nonpos fun s (_ : s ∈ d.charged R i \ (range t).image f) =>
            cr_nonpos he.le (d.ψ i (d.p i e)) s
          change ∑ s ∈ _, d.at_ i e s ≤ 0 at this
          linarith
      _ = ∑ m ∈ range t, d.at_ i e (f m) := sum_image inj
      _ ≤ ∑ _m ∈ range t, (-1 : ℤ) := by
        refine sum_le_sum fun m hm => cr_step ?_ ?_
        · have := mem_range.mp hm
          omega
        · exact ((mem_range.mp hm).trans_le h₁).trans (hk₂ _ _)
      _ = _ := by simp
  refine ⟨k, fun i v => (hk₁ i v).trans (hc i), fun i v => ?_, fun e he hne => ?_⟩
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left R (card_le_card ?_))
      (d.not_charged (hk₄ i v))
    intro e he
    obtain ⟨_, rfl, hj⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have := cr_step (u := d.ψ i (d.p i e)) (j := d.j e) (m := k i (d.p i e)) (by omega)
      (hk₂ _ _)
    change cr _ _ _ ≠ 0
    omega
  · have hcut : d.cut R e = d.parts R e := by
      rw [cut, if_neg (not_le.mpr he)] at hne ⊢
      rcases max_choice (d.parts R e) (d.j e) with h | h
      · exact h
      · exact absurd h hne
    have hgt : d.j e < d.parts R e := by
      rw [← hcut]
      exact lt_of_le_of_ne (cut_neg he).1 (Ne.symm hne)
    have each (i : Fin 3) : d.part R i e ≤ -(k i (d.p i e) : ℤ) := by
      by_cases h₁ : (k i (d.p i e) : ℤ) ≤ -d.j e
      · exact bound i e he _ le_rfl h₁
      · exfalso
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d.j e by omega)
        have h₂ := bound i e he t (by omega) (by omega)
        have n₀ := d.part_nonpos (R := R) (a := 0) he.le
        have n₁ := d.part_nonpos (R := R) (a := 1) he.le
        have n₂ := d.part_nonpos (R := R) (a := 2) he.le
        unfold parts at hgt
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h₂ <;> omega
    rw [hcut, Fin.sum_univ_three, parts]
    have h₀ := each 0
    have h₁ := each 1
    have h₂ := each 2
    linarith

theorem cut_size (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (e : E) :
    |d.cut R e| ≤ 3 * ((R * K : ℕ) * (K + 1)) := by
  have hj : |d.j e| ≤ n * K := by
    refine (single_le_sum (f := fun e => |d.j e|) (fun _ _ => abs_nonneg _) (mem_univ e)).trans ?_
    exact_mod_cast hK
  have each (i : Fin 3) : |d.part R i e| ≤ (R * K : ℕ) * (K + 1) := by
    apply le_of_mul_le_mul_left _ (pos (n := n))
    refine (d.part_turns hK R i e).trans ?_
    calc
      _ ≤ ((R * K : ℕ) : ℤ) * (n * K + n) := by gcongr
      _ = _ := by ring
  have h₁ := (cut_abs (d := d) (R := R) e).2
  have h₂ := parts_abs (d := d) (R := R) e
  have h₃ := each 0
  have h₄ := each 1
  have h₅ := each 2
  linarith

end Labels

end Splitting.Crossing
