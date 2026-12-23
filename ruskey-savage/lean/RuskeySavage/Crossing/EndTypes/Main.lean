module

public import RuskeySavage.Crossing.EndTypes.ContractedLinks

@[expose] public section

/-!
# The four types of paths, with two regions

`2 k` couples at mutual distance larger than `2 r` are chosen, `k = ⌈2^n n^{-C}⌉`, `C = 4 r + 4`, where `r` is the
radius of `Combined.Lev.contract`. Half of them are contracted in each region.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Ty

open Finset SimpleGraph RuskeySavage Combined.Lev Filter Topology

variable {n : ℕ}

/-- Lower thresholds on the numbers of rows. -/
lemma wiring_mono {a B t₁ t₄ u₁ u₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
    {A : V n → Finset (V n)} (h : Wiring a B t₁ t₄ M o P W Prot priv A) (h1 : u₁ ≤ t₁) (h4 : u₄ ≤ t₄) :
    Wiring a B u₁ u₄ M o P W Prot priv A :=
  { h with
    A_card := fun x => h1.trans (h.A_card x)
    list2 := fun i x hg => h1.trans (h.list2 i x hg)
    list3 := fun x i i' hne hi hi' => h1.trans (h.list3 x i i' hne hi hi')
    list4 := fun j i hi => h4.trans (h.list4 j i hi) }

/-- Numerical conditions, `r` being the radius of `contract`. -/
structure TyNum (c c' : ℝ) (r n : ℕ) : Prop where
  large : 2 ≤ n
  one : 1 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-(4 * r + 4 : ℝ))
  couples : 16 * (n : ℝ) ^ (-4 : ℝ) ≤ c * (n : ℝ) ^ (-(1 / 5) : ℝ)
  rows : (n : ℝ) ^ (3 / 5 : ℝ) + 12 ≤ c' * (n : ℝ) ^ (7 / 10 : ℝ)
  lists4 : (n : ℝ) ^ (-3 : ℝ) + 64 * (n : ℝ) ^ (-4 : ℝ) ≤ c' * (n : ℝ) ^ (-(1 / 5) : ℝ)

lemma eventually_tyNum {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, TyNum c c' r n := by
  filter_upwards [eventually_ge_atTop 2, Mk.ev_two (4 * r + 4),
    eventually_rpow_le (c := c / 16) (α := -4) (β := -(1 / 5)) (by positivity) (by norm_num),
    eventually_rpow_le (c := c' / 2) (α := 3 / 5) (β := 7 / 10) (by positivity) (by norm_num),
    eventually_rpow_le (c := c' / 24) (α := 0) (β := 7 / 10) (by positivity) (by norm_num),
    eventually_rpow_le (c := c' / 2) (α := -3) (β := -(1 / 5)) (by positivity) (by norm_num),
    eventually_rpow_le (c := c' / 128) (α := -4) (β := -(1 / 5)) (by positivity) (by norm_num)]
    with n g1 g2 g3 g4 g5 g6 g7
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_zero] at g5
  refine ⟨g1, ?_, by linarith, by linarith, by linarith⟩
  calc (1 : ℝ) = (n : ℝ) ^ (4 * r + 4 : ℝ) * (n : ℝ) ^ (-(4 * r + 4 : ℝ)) := by
        rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right (g2.trans Mk.two_half_le_pow) (by positivity)

lemma two_regSize (s : Fin n) : 2 * regSize (some s) = 2 ^ n := by
  have h1 : (hdirs (some s)).card = n - 1 := by
    have : hdirs (some s) = univ.erase s := by ext i; simp [hdirs, eq_comm]
    rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
  unfold regSize
  rw [h1, ← pow_succ']; congr 1; have := s.2; omega

end Combined.Proofs.Ty

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs Proofs.Ty Lev

/-- **The four types of paths**: the hypothesis `StepTypes` of the main proof. -/
theorem stepTypes : StepTypes := by
  classical
  intro a B ha _ _
  obtain ⟨r, -, hr⟩ := Lev.contract a B 0 ha le_rfl
  obtain ⟨n₁, hr⟩ := hr 4 (by norm_num)
  refine ⟨4 * r + 4, by positivity, fun c c' hc hc' => ?_⟩
  obtain ⟨n₂, h₂⟩ := Filter.eventually_atTop.1 (eventually_tyNum hc hc' r)
  refine ⟨max n₁ n₂, fun n hn M s U K P W Prot priv A hM ho hMk hW hR => ?_⟩
  have hN := h₂ n ((le_max_right _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hN.large
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hD := coupleData hMk hW hR
  set C : ℝ := 4 * r + 4 with hC
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set x : ℝ := (2 : ℝ) ^ n * (n : ℝ) ^ (-C) with hx
  have hx1 : 1 ≤ x := hN.one
  set k : ℕ := ⌈x⌉₊ with hk
  have hkx : x ≤ k := Nat.le_ceil x
  have hk2 : (k : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    linarith
  have hxle : x ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-4 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hC]; linarith)) (by positivity)
  -- enough couples
  have hK : 2 * k * (4 * (n + 1) ^ (2 * r)) ≤ K.card := by
    have h1 : ((n : ℝ) + 1) ^ (2 * r) ≤ (n : ℝ) ^ (4 * r : ℝ) := by
      calc ((n : ℝ) + 1) ^ (2 * r) ≤ ((n : ℝ) ^ 2) ^ (2 * r) :=
            pow_le_pow_left₀ (by linarith) (by nlinarith) _
        _ = (n : ℝ) ^ ((4 * r : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]; congr 1; ring
        _ = _ := by push_cast; rfl
    have h2 : x * (n : ℝ) ^ (4 * r : ℝ) = (2 : ℝ) ^ n * (n : ℝ) ^ (-4 : ℝ) := by
      rw [hx, mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hC]; ring
    have h3 : (2 * k * (4 * ((n : ℝ) + 1) ^ (2 * r)) : ℝ) ≤ K.card := by
      calc (2 * k * (4 * ((n : ℝ) + 1) ^ (2 * r)) : ℝ) ≤ 2 * (2 * x) * (4 * (n : ℝ) ^ (4 * r : ℝ)) := by
            gcongr
        _ = (2 : ℝ) ^ n * (16 * (n : ℝ) ^ (-4 : ℝ)) := by linear_combination 16 * h2
        _ ≤ (2 : ℝ) ^ n * (c * (n : ℝ) ^ (-(1 / 5) : ℝ)) :=
            mul_le_mul_of_nonneg_left hN.couples (by positivity)
        _ = c * 2 ^ n * (n : ℝ) ^ (-(1 / 5) : ℝ) := by ring
        _ ≤ _ := hMk.two_card s rfl
    exact_mod_cast h3
  obtain ⟨S, hSK, hSc, hfar⟩ := hD.exists_far (2 * r) (2 * k) hK
  obtain ⟨K₀, hK₀, hK₀c⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
  set K₁ := S \ K₀ with hK₁
  have hK₁c : K₁.card = k := by rw [hK₁, card_sdiff_of_subset hK₀]; omega
  have hun : K₀ ∪ K₁ = S := union_sdiff_of_subset hK₀
  have h₀ : K₀ ⊆ K := hK₀.trans hSK
  have h₁ : K₁ ⊆ K := sdiff_subset.trans hSK
  have h01 : Disjoint K₀ K₁ := disjoint_sdiff
  have hrest : k ≤ (K \ (K₀ ∪ K₁)).card := by
    rw [hun, card_sdiff_of_subset hSK, hSc]
    have h4 : 1 ≤ (n + 1) ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
    have h5 : 2 * k * 4 ≤ 2 * k * (4 * (n + 1) ^ (2 * r)) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the contraction
  have hTc := touched_Klk hD h₀ h₁ (r := r) (by rw [hun]; exact hfar)
  have hT4 : ((Tch s (K₀ ∪ K₁)).card : ℝ) ≤ 8 * k := by
    have h6 : (Tch s (K₀ ∪ K₁)).card ≤ (K₀ ∪ K₁).card * 4 :=
      card_biUnion_le_card_mul _ _ _ fun κ _ => card_le_four
    rw [hun, hSc] at h6
    rw [hun]
    exact_mod_cast (by omega : (Tch s S).card ≤ 8 * k)
  have hreg : (2 : ℝ) ^ n = 2 * regSize (some s) := by exact_mod_cast (two_regSize s).symm
  have hreg0 : (0 : ℝ) ≤ regSize (some s) := Nat.cast_nonneg _
  have hp : ∀ q : ℝ, 0 < (n : ℝ) ^ q := fun q => Real.rpow_pos_of_pos hn0 q
  have hL4 := mul_le_mul_of_nonneg_left hN.lists4 hreg0
  obtain ⟨W', hW', -⟩ := hr n ((le_max_left _ _).trans hn) _ _ M (some s) P W Prot priv A (Klk s K₀ K₁) ∅
    (Tch s (K₀ ∪ K₁)) hM.1.2 (by linarith [hN.rows, hp (3 / 5)]) (by
      have h7 := mul_nonneg hreg0 (hp (-3)).le
      have h8 := mul_nonneg hreg0 (hp (-4)).le
      linarith) hW (links_Klk hD h₀ h₁ h01) (weight_Klk hD h₀ h₁) hTc (by simp)
  refine ⟨newP P (Klk s K₀ K₁), subset_union_left, manyTypes_new hD h₀ h₁ h01 hW.forest hTc
    (by rw [hK₀c]; exact hkx) (by rw [hK₁c]; exact hkx) (hkx.trans (by exact_mod_cast hrest)),
    W', Prot \ Tch s (K₀ ∪ K₁), priv, fun x => A x \ Tch s (K₀ ∪ K₁), ?_⟩
  refine wiring_mono hW' ?_ ?_
  · push_cast; linarith [hN.rows]
  · have h9 : 2 * ((Tch s (K₀ ∪ K₁)).card : ℝ) ≤ 64 * (regSize (some s) * (n : ℝ) ^ (-4 : ℝ)) := by
      rw [hreg] at hxle; linarith
    linarith

end Combined
