module

public import Intercalates.Assembly.Transfer
public import Schedules.Blocks
public import Schedules.Limit

@[expose] public section

/-!
# Blocks of rows

The `n` rows are cut into `K` blocks: the block `a` is made of the rows `a, a + K, a + 2 K, ...`. `blockS K F x y` counts
the intercalates with one row in each of the blocks `x ≤ y`; their sum is the total number (`sum_blockS`). `stepA`: by
exchangeability and `transfer`, `Proposition12` describes the joint law, under the uniform law, of the counts of any few
blocks.
-/

namespace Intercalates.Assembly

open Finset Equiv Filter
open Schedules (sz lt_sz sum_blocks sum_sz two_mul_sum_rel exists_placement sum_orderEmb blockStart blockStart_add_le)
open scoped Topology

variable {n : ℕ}

theorem rowX_comm (σ τ : Perm (Fin n)) : rowX σ τ = rowX τ σ := by
  unfold rowX
  congr 1
  refine filter_congr fun p _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩

/-- Intercalates with one row in the block `x` and one in the block `y` (for `x ≤ y`; each pair of rows once). -/
def blockS (K : ℕ) (F : Fin n → Perm (Fin n)) (x y : Fin K) : ℕ :=
  ∑ i ∈ range (sz K n x), ∑ k ∈ range (sz K n y),
    if x < y ∨ i < k then rowX (ext F (x + i * K)) (ext F (y + k * K)) else 0

theorem numIntercalates_eq (F : Fin n → Perm (Fin n)) : numIntercalates F =
    ∑ c ∈ range n, ∑ c' ∈ range n, if c < c' then rowX (ext F c) (ext F c') else 0 := by
  have h : numIntercalates F = ∑ i : Fin n, ∑ k : Fin n, if i < k then rowX (F i) (F k) else 0 := by
    unfold numIntercalates rowX
    rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [card_filter]
      exact sum_congr rfl fun q _ => by simp only [h, true_and]
    · exact sum_eq_zero fun q _ => if_neg fun hq => h hq.1
  rw [h, ← Fin.sum_univ_eq_sum_range fun c => ∑ c' ∈ range n, if c < c' then rowX (ext F c) (ext F c') else 0]
  refine sum_congr rfl fun c _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun c' => if (c : ℕ) < c' then rowX (ext F c) (ext F c') else 0]
  refine sum_congr rfl fun c' _ => ?_
  rw [ext_of_lt F c.2, ext_of_lt F c'.2]
  rfl

/-- The total number is the sum over the pairs of blocks. -/
theorem sum_blockS {K : ℕ} (hK : 0 < K) (F : Fin n → Perm (Fin n)) :
    numIntercalates F = ∑ x : Fin K, ∑ y : Fin K, if x ≤ y then blockS K F x y else 0 := by
  let g : ℕ → ℕ → ℕ := fun c c' => rowX (ext F c) (ext F c')
  let R : ℕ → ℕ → Prop := fun c c' => c % K < c' % K ∨ (c % K = c' % K ∧ c / K < c' / K)
  have hR : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  have e1 := two_mul_sum_rel (range n) g (fun _ _ => rowX_comm _ _) (fun c c' => c < c')
    (fun a b h => by omega) fun a b h => by omega
  have e2 := two_mul_sum_rel (range n) g (fun _ _ => rowX_comm _ _) R (fun a b h => by simp only [R] at *; omega)
    (fun a b h => by
      simp only [R]
      by_contra hc
      have h1 : a % K = b % K := by omega
      have h2 : a / K = b / K := by omega
      exact h (by rw [← Nat.div_add_mod a K, ← Nat.div_add_mod b K, h1, h2]))
  have e3 : ∑ a ∈ range n, ∑ b ∈ range n, (if R a b then g a b else 0) =
      ∑ x : Fin K, ∑ y : Fin K, if x ≤ y then blockS K F x y else 0 := by
    rw [sum_blocks hK]
    refine sum_congr rfl fun x _ => ?_
    simp only [sum_blocks hK n fun b => if R _ b then g _ b else 0]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have h1 : ∀ i k : ℕ, R (x + i * K) (y + k * K) ↔ x ≤ y ∧ (x < y ∨ i < k) := by
      intro i k
      simp only [R]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.2,
        Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt x.2, zero_add, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt y.2,
        zero_add, Fin.le_def, Fin.lt_def]
      omega
    split_ifs with hxy
    · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      simp only [h1, hxy, true_and, g]
    · refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
      rw [if_neg fun h => hxy ((h1 i k).1 h).1]
  rw [numIntercalates_eq, ← e3]
  exact Nat.eq_of_mul_eq_mul_left two_pos (e1.trans e2.symm)

/-- The counts of the blocks `e 0 < e 1 < ...` are those of the first blocks, after a permutation of the rows. -/
theorem exists_perm_blockStat {K l : ℕ} (hK : 0 < K) (e : Fin l ↪o Fin K) (hT : ∑ a, sz K n (e a) ≤ n) :
    ∃ ρ : Perm (Fin n), ∀ (F : Fin n → Perm (Fin n)) (a b : Fin l),
      blockStat (rounds (∑ a, sz K n (e a)) (F ∘ ρ)) (fun a => sz K n (e a)) a b = blockS K F (e a) (e b) := by
  obtain ⟨ρ, hρ⟩ := exists_placement (fun a => sz K n (e a)) hT (fun a i => e a + i * K)
    (fun a i hi => (lt_sz (e a).2).1 hi) (fun a i b k _ _ h => by
      have h1 := congrArg (· % K) h
      have h2 := congrArg (· / K) h
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e a).2, Nat.mod_eq_of_lt (e b).2] at h1
      simp only [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (e a).2, Nat.div_eq_of_lt (e b).2, zero_add] at h2
      exact ⟨e.injective (Fin.ext h1), h2⟩)
  refine ⟨ρ, fun F a b => ?_⟩
  have key : ∀ a i, i < sz K n (e a) →
      row (rounds (∑ a, sz K n (e a)) (F ∘ ρ)) (blockStart (fun a => sz K n (e a)) a + i) = ext F (e a + i * K) := by
    intro a i hi
    obtain ⟨h1, h2⟩ := hρ a i hi
    have h3 := blockStart_add_le (fun a => sz K n (e a)) a
    rw [row, getD_rounds (by omega), ext_of_lt _ h1, ext_of_lt F ((lt_sz (e a).2).1 hi)]
    exact congrArg F (Fin.ext h2)
  unfold blockStat blockS
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  rw [key a i (mem_range.1 hi), key b k (mem_range.1 hk)]
  simp only [e.lt_iff_lt]

/-! ## The sizes of the blocks -/

theorem sz_mul_le {K a : ℕ} (ha : a < K) : sz K n a * K ≤ n + K := by
  unfold Schedules.sz
  exact (Nat.div_mul_le_self _ _).trans (by omega)

theorem le_sz_mul {K a : ℕ} (ha : a < K) : n ≤ sz K n a * K + 2 * K := by
  unfold Schedules.sz
  have h1 := Nat.div_add_mod (n + K - 1 - a) K
  have h2 := Nat.mod_lt (n + K - 1 - a) (by omega : 0 < K)
  rw [mul_comm] at h1
  omega

theorem tendsto_sz {K a : ℕ} (ha : a < K) : Tendsto (fun n : ℕ => (sz K n a : ℝ) / n) atTop (𝓝 (1 / K)) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h0 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  have h1 : Tendsto (fun n : ℕ => 1 / (K : ℝ) - 2 / n) atTop (𝓝 (1 / K)) := by simpa using h0.const_sub (1 / (K : ℝ))
  have h2 : Tendsto (fun n : ℕ => 1 / (K : ℝ) + 2 / n) atTop (𝓝 (1 / K)) := by simpa using h0.const_add (1 / (K : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : (n : ℝ) ≤ sz K n a * K + 2 * K := by exact_mod_cast le_sz_mul (n := n) ha
    rw [le_div_iff₀ hn']
    have e : (1 / (K : ℝ) - 2 / n) * n = (n - 2 * K) / K := by field_simp
    rw [e, div_le_iff₀ hK]; linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : (sz K n a * K : ℝ) ≤ n + K := by exact_mod_cast sz_mul_le (n := n) ha
    rw [div_le_iff₀ hn']
    have e : (1 / (K : ℝ) + 2 / n) * n = (n + 2 * K) / K := by field_simp
    rw [e, le_div_iff₀ hK]; linarith

/-! ## The joint law of a few blocks -/

/-- The conclusion of `Proposition12`, with its constant. -/
def Prop12With (C : ℝ) : Prop :=
  ∀ (l : ℕ) (x : Fin l → ℝ) (ℓ : ℕ → Fin l → ℕ), (∀ a, 0 < x a) →
    (∀ n, 1000 * ∑ a, ℓ n a ≤ n) →
    (∀ a, Tendsto (fun n => (ℓ n a : ℝ) / n) atTop (𝓝 (x a))) →
    ∃ c : ℕ → Fin l → Fin l → ℝ,
      (∀ lam : Fin l → Fin l → ℝ,
        Tendsto (fun n => (qKern n).E (∑ a, ℓ n a)
          (fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
            lam a b * (((blockStat h (ℓ n) a b : ℝ) - c n a b) / n)) : ℝ))) [])
          atTop (𝓝 (Complex.exp (-(((∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * blockVar x a b) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin l, a ≤ b →
        |c n a b - blockMain (ℓ n) a b| ≤ C * ((ℓ n a : ℝ) * ℓ n b * (∑ a', ℓ n a' : ℕ) / (n : ℝ) ^ 2) + ε * n

theorem prop12_iff : Proposition12 ↔ ∃ C, Prop12With C := Iff.rfl

/-- Variance of a pair of blocks. -/
noncomputable def bvar (K : ℕ) (x y : Fin K) : ℝ := blockVar (fun _ => 1 / (K : ℝ)) x y

/-- Main term of the centring of a pair of blocks. -/
noncomputable def bmain (K n : ℕ) (x y : Fin K) : ℝ := blockMain (fun a : Fin K => sz K n a) x y

/-- **Few blocks, anywhere, under the uniform law.** -/
theorem stepA {C : ℝ} (hC : Prop12With C) (hTV : LatinSeq.TheoremTVLinear) {K : ℕ} (hK : 0 < K) (J : Finset (Fin K))
    (hJ : 1000 * J.card < K) :
    ∃ c : ℕ → Fin K → Fin K → ℝ,
      (∀ lam : Fin K → Fin K → ℝ,
        Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
            lam x y * (((blockS K F x y : ℝ) - c n x y) / n) else 0 : ℝ) : ℂ)))
          atTop (𝓝 (Complex.exp (-(((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then lam x y ^ 2 * bvar K x y else 0) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, ∀ y ∈ J, x ≤ y →
        |c n x y - bmain K n x y| ≤ (|C| * J.card * 8 / K ^ 3 + ε) * n := by
  classical
  set e := J.orderEmbOfFin rfl with he
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  -- the sizes, corrected for small `n`
  let ℓ₀ : ℕ → Fin J.card → ℕ := fun n a => sz K n (e a)
  let ℓ : ℕ → Fin J.card → ℕ := fun n a => if 1000 * ∑ a, ℓ₀ n a ≤ n then ℓ₀ n a else 0
  have hgood : ∀ᶠ n in atTop, 1000 * ∑ a, ℓ₀ n a ≤ n := by
    filter_upwards [eventually_ge_atTop (1000 * J.card * K)] with n hn
    have h1 : (∑ a, ℓ₀ n a) * K ≤ J.card * (n + K) := by
      rw [sum_mul]
      calc _ ≤ ∑ _a : Fin J.card, (n + K) := sum_le_sum fun a _ => sz_mul_le (e a).2
        _ = _ := by simp
    have h2 : 1000 * (∑ a, ℓ₀ n a) * K ≤ n * K := by
      calc _ = 1000 * ((∑ a, ℓ₀ n a) * K) := by ring
        _ ≤ 1000 * (J.card * (n + K)) := by gcongr
        _ = (1000 * J.card) * n + 1000 * J.card * K := by ring
        _ ≤ (1000 * J.card) * n + n := by omega
        _ = (1000 * J.card + 1) * n := by ring
        _ ≤ K * n := by gcongr; omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 hK
  have hℓ : ∀ᶠ n in atTop, ℓ n = ℓ₀ n := by
    filter_upwards [hgood] with n hn
    funext a; exact if_pos hn
  obtain ⟨c, hc1, hc2⟩ := hC J.card (fun _ => 1 / (K : ℝ)) ℓ (fun _ => by positivity)
    (fun n => by
      by_cases h : 1000 * ∑ a, ℓ₀ n a ≤ n
      · simp only [ℓ, if_pos h]; exact h
      · simp only [ℓ, if_neg h, sum_const_zero, mul_zero]; exact Nat.zero_le _)
    (fun a => (tendsto_sz (e a).2).congr' (by filter_upwards [hℓ] with n hn; rw [hn]))
  -- the centrings, indexed by the blocks
  let c' : ℕ → Fin K → Fin K → ℝ := fun n x y =>
    Function.extend (fun p : Fin J.card × Fin J.card => (e p.1, e p.2)) (fun p => c n p.1 p.2) 0 (x, y)
  have hinj : Function.Injective fun p : Fin J.card × Fin J.card => (e p.1, e p.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  have hc' : ∀ n a b, c' n (e a) (e b) = c n a b := fun n a b => hinj.extend_apply _ _ (a, b)
  refine ⟨c', fun lam => ?_, fun ε hε => ?_⟩
  · have h1 := hc1 fun a b => lam (e a) (e b)
    have evar : ∑ a, ∑ b ∈ Ici a, lam (e a) (e b) ^ 2 * blockVar (fun _ : Fin J.card => 1 / (K : ℝ)) a b =
        ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then lam x y ^ 2 * bvar K x y else 0 := by
      rw [← sum_orderEmb J fun x y => lam x y ^ 2 * bvar K x y]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [bvar, blockVar, EmbeddingLike.apply_eq_iff_eq, he]
    rw [evar] at h1
    refine tendsto_of_tendsto_of_dist h1 ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := transfer hTV (half_pos hε)
    filter_upwards [hℓ, hgood, eventually_ge_atTop n₀] with n hn hg hnn
    have hT : ∑ a, ℓ₀ n a ≤ n := by omega
    obtain ⟨ρ, hρ⟩ := exists_perm_blockStat (n := n) hK e hT
    let f : List (Perm (Fin n)) → ℂ := fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
      lam (e a) (e b) * (((blockStat h (ℓ₀ n) a b : ℝ) - c n a b) / n)) : ℝ))
    have h2 := hn₀ n hnn (∑ a, ℓ₀ n a) (by omega) f fun h => (Complex.norm_exp_I_mul_ofReal _).le
    rw [← EU_comp_perm ρ] at h2
    have e1 : ∀ F : Fin n → Perm (Fin n), f (rounds (∑ a, ℓ₀ n a) (F ∘ ρ)) =
        Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
            lam x y * (((blockS K F x y : ℝ) - c' n x y) / n) else 0 : ℝ) : ℂ)) := by
      intro F
      rw [← sum_orderEmb J fun x y => lam x y * (((blockS K F x y : ℝ) - c' n x y) / n)]
      simp only [f, ℓ₀]
      simp only [hρ, ← he, hc']
    simp only [e1] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, hn]
    exact h2.trans_lt (by linarith)
  · obtain ⟨n₀, hn₀⟩ := hc2 ε hε
    filter_upwards [hℓ, eventually_ge_atTop (max n₀ (max K 1))] with n hn hnn x hx y hy hxy
    obtain ⟨a, rfl⟩ : ∃ a, e a = x := by
      have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
      exact this
    obtain ⟨b, rfl⟩ : ∃ b, e b = y := by
      have : y ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hy
      exact this
    have h1 := hn₀ n (by omega) a b (e.le_iff_le.1 hxy)
    rw [hn] at h1
    have e1 : blockMain (ℓ₀ n) a b = bmain K n (e a) (e b) := by
      simp only [bmain, blockMain, ℓ₀, EmbeddingLike.apply_eq_iff_eq]
    rw [e1] at h1
    rw [hc']
    refine h1.trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
    have hs : ∀ a, (ℓ₀ n a : ℝ) ≤ 2 * n / K := by
      intro a
      have h2 : (sz K n (e a) * K : ℝ) ≤ n + K := by exact_mod_cast sz_mul_le (n := n) (e a).2
      rw [le_div_iff₀ hKR]
      simp only [ℓ₀]; linarith
    have hsum : ((∑ a', ℓ₀ n a' : ℕ) : ℝ) ≤ J.card * (2 * n / K) := by
      push_cast
      calc _ ≤ ∑ _a : Fin J.card, 2 * (n : ℝ) / K := sum_le_sum fun a _ => hs a
        _ = _ := by simp
    have h3 : (ℓ₀ n a : ℝ) * ℓ₀ n b * (∑ a', ℓ₀ n a' : ℕ) / (n : ℝ) ^ 2 ≤ J.card * 8 / K ^ 3 * n := by
      calc _ ≤ (2 * (n : ℝ) / K) * (2 * (n : ℝ) / K) * (J.card * (2 * (n : ℝ) / K)) / (n : ℝ) ^ 2 := by
            have h5 := hs a
            have h6 := hs b
            gcongr
        _ = (J.card : ℝ) * 8 / K ^ 3 * n := by field_simp; ring
    have h4 : 0 ≤ (ℓ₀ n a : ℝ) * ℓ₀ n b * (∑ a', ℓ₀ n a' : ℕ) / (n : ℝ) ^ 2 := by positivity
    calc _ ≤ |C| * (J.card * 8 / K ^ 3 * n) + ε * n := by
          refine add_le_add ?_ le_rfl
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) h4).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
      _ = _ := by ring

end Intercalates.Assembly
