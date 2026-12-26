module

public import Schedules.LotFTransfer

/-!
# Lot F, third part: blocks of colours

The `D = N - 1` colours are cut into `K` blocks: the block `a` is made of the colours `a, a + K, a + 2 K, ...`.
`blockS K F x y` counts the bichromatic 4-cycles with one colour in each of the blocks `x ≤ y`; their sum is the total
number (`sum_blockS`).  `stepA`: by exchangeability and `transfer`, `Proposition12` describes the joint law, under the
uniform law, of the counts of any few blocks.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

variable {N : ℕ}

theorem fourCycles_comm (σ τ : Perm (Fin N)) : fourCycles σ τ = fourCycles τ σ := by
  unfold fourCycles
  congr 1
  refine filter_congr fun W _ => forall₂_congr fun v _ => and_comm

/-! ## The two orders on the pairs of colours -/

theorem two_mul_sum_rel (s : Finset ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ a b, g a b = g b a) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (h1 : ∀ a b, R a b → ¬ R b a) (h2 : ∀ a b, a ≠ b → R a b ∨ R b a) :
    2 * ∑ a ∈ s, ∑ b ∈ s, (if R a b then g a b else 0) = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then g a b else 0 := by
  rw [two_mul]
  conv_lhs => rw [add_comm]; lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    have : ¬ R a a := fun h => h1 a a h h
    simp [this]
  · rcases h2 a b hab with h | h
    · simp [h, h1 a b h, hab]
    · simp [h, h1 b a h, hab, hg b a]

/-! ## Blocks -/

/-- Number of colours `a, a + K, a + 2 K, ...` below `D`. -/
def sz (K D a : ℕ) : ℕ := (D + K - 1 - a) / K

theorem lt_sz {K D a i : ℕ} (ha : a < K) : i < sz K D a ↔ a + i * K < D := by
  unfold sz
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]
  omega

theorem sz_mul_le {K n a : ℕ} (ha : a < K) : sz K (2 * n - 1) a * K ≤ 2 * n + K := by
  unfold sz
  exact (Nat.div_mul_le_self _ _).trans (by omega)

theorem le_sz_mul {K n a : ℕ} (ha : a < K) : 2 * n ≤ sz K (2 * n - 1) a * K + 2 * K := by
  unfold sz
  have h1 := Nat.div_add_mod (2 * n - 1 + K - 1 - a) K
  have h2 := Nat.mod_lt (2 * n - 1 + K - 1 - a) (by omega : 0 < K)
  rw [mul_comm] at h1
  omega

theorem sum_blocks {M : Type*} [AddCommMonoid M] {K : ℕ} (hK : 0 < K) (D : ℕ) (φ : ℕ → M) :
    ∑ c ∈ range D, φ c = ∑ a : Fin K, ∑ i ∈ range (sz K D a), φ (a + i * K) := by
  rw [sum_sigma']
  refine sum_nbij' (fun c => ⟨⟨c % K, Nat.mod_lt c hK⟩, c / K⟩) (fun p => p.1 + p.2 * K) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => ?_) (fun p hp => ?_) fun c _ => ?_
  · rw [mem_sigma, mem_range, lt_sz (Nat.mod_lt c hK)]
    exact ⟨mem_univ _, by rw [mul_comm, Nat.mod_add_div]; exact mem_range.1 hc⟩
  · rw [mem_sigma, mem_range, lt_sz p.1.2] at hp
    exact mem_range.2 hp.2
  · dsimp only; rw [mul_comm, Nat.mod_add_div]
  · obtain ⟨a, i⟩ := p
    have h1 : ((a : ℕ) + i * K) % K = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
    have h2 : ((a : ℕ) + i * K) / K = i := by rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt a.2, zero_add]
    simp only [h1, h2]
  · dsimp only; rw [mul_comm, Nat.mod_add_div]

theorem sum_sz {K : ℕ} (hK : 0 < K) (D : ℕ) : ∑ a : Fin K, sz K D a = D := by
  have h := sum_blocks hK D fun _ => 1
  simpa using h.symm

/-- Bichromatic 4-cycles with one colour in the block `x` and one in the block `y` (for `x ≤ y`; each pair once). -/
def blockS (K : ℕ) (F : Fin (N - 1) → Perm (Fin N)) (x y : Fin K) : ℕ :=
  ∑ i ∈ range (sz K (N - 1) x), ∑ k ∈ range (sz K (N - 1) y),
    if x < y ∨ i < k then fourCycles (ext F (x + i * K)) (ext F (y + k * K)) else 0

theorem bichromatic_eq (F : Fin (N - 1) → Perm (Fin N)) : bichromaticFourCycles F =
    ∑ c ∈ range (N - 1), ∑ c' ∈ range (N - 1), if c < c' then fourCycles (ext F c) (ext F c') else 0 := by
  unfold bichromaticFourCycles
  rw [sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun c =>
    ∑ c' ∈ range (N - 1), if c < c' then fourCycles (ext F c) (ext F c') else 0]
  refine sum_congr rfl fun c _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun c' => if (c : ℕ) < c' then fourCycles (ext F c) (ext F c') else 0]
  refine sum_congr rfl fun c' _ => ?_
  rw [ext_of_lt F c.2, ext_of_lt F c'.2]
  rfl

/-- The total number is the sum over the pairs of blocks. -/
theorem sum_blockS {K : ℕ} (hK : 0 < K) (F : Fin (N - 1) → Perm (Fin N)) :
    bichromaticFourCycles F = ∑ x : Fin K, ∑ y : Fin K, if x ≤ y then blockS K F x y else 0 := by
  let g : ℕ → ℕ → ℕ := fun c c' => fourCycles (ext F c) (ext F c')
  let R : ℕ → ℕ → Prop := fun c c' => c % K < c' % K ∨ (c % K = c' % K ∧ c / K < c' / K)
  have hR : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  have e1 := two_mul_sum_rel (range (N - 1)) g (fun _ _ => fourCycles_comm _ _) (fun c c' => c < c')
    (fun a b h => by omega) fun a b h => by omega
  have e2 := two_mul_sum_rel (range (N - 1)) g (fun _ _ => fourCycles_comm _ _) R (fun a b h => by simp only [R] at *; omega)
    (fun a b h => by
      simp only [R]
      by_contra hc
      have h1 : a % K = b % K := by omega
      have h2 : a / K = b / K := by omega
      exact h (by rw [← Nat.div_add_mod a K, ← Nat.div_add_mod b K, h1, h2]))
  have e3 : ∑ a ∈ range (N - 1), ∑ b ∈ range (N - 1), (if R a b then g a b else 0) =
      ∑ x : Fin K, ∑ y : Fin K, if x ≤ y then blockS K F x y else 0 := by
    rw [sum_blocks hK]
    refine sum_congr rfl fun x _ => ?_
    simp only [sum_blocks hK (N - 1) fun b => if R _ b then g _ b else 0]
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
  rw [bichromatic_eq, ← e3]
  exact Nat.eq_of_mul_eq_mul_left two_pos (e1.trans e2.symm)

/-! ## Placing a few blocks at the beginning -/

/-- Any two injective tuples are exchanged by a permutation. -/
theorem exists_perm_comp {κ I : Type*} [Fintype κ] [Fintype I] [DecidableEq I] (p q : κ ↪ I) :
    ∃ π : Perm I, ∀ k, π (p k) = q k := by
  classical
  let e : {x // x ∈ Set.range p} ≃ {x // x ∈ Set.range q} :=
    (Equiv.ofInjective p p.injective).symm.trans (Equiv.ofInjective q q.injective)
  refine ⟨e.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self k)]
  simp [e, Equiv.ofInjective_symm_apply]

theorem blockStart_add_le {l : ℕ} (ℓ : Fin l → ℕ) (a : Fin l) : blockStart ℓ a + ℓ a ≤ ∑ b, ℓ b := by
  have h : blockStart ℓ a + ℓ a = ∑ b ∈ insert a (Iio a), ℓ b := by
    rw [sum_insert (by simp), add_comm]; rfl
  rw [h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem blockStart_add_le_of_lt {l : ℕ} (ℓ : Fin l → ℕ) {a b : Fin l} (h : a < b) :
    blockStart ℓ a + ℓ a ≤ blockStart ℓ b := by
  have e : blockStart ℓ a + ℓ a = ∑ b ∈ insert a (Iio a), ℓ b := by
    rw [sum_insert (by simp), add_comm]; rfl
  rw [e]
  refine sum_le_sum_of_subset fun c hc => ?_
  rcases mem_insert.1 hc with rfl | hc
  · exact mem_Iio.2 h
  · exact mem_Iio.2 ((mem_Iio.1 hc).trans h)

theorem exists_placement {D l : ℕ} (ℓ : Fin l → ℕ) (hT : ∑ a, ℓ a ≤ D) (φ : Fin l → ℕ → ℕ)
    (hφ : ∀ a i, i < ℓ a → φ a i < D)
    (hinj : ∀ a i b k, i < ℓ a → k < ℓ b → φ a i = φ b k → a = b ∧ i = k) :
    ∃ ρ : Perm (Fin D), ∀ a i, i < ℓ a → ∃ h : blockStart ℓ a + i < D, (ρ ⟨blockStart ℓ a + i, h⟩ : ℕ) = φ a i := by
  have hb : ∀ a i, i < ℓ a → blockStart ℓ a + i < D := fun a i hi => by
    have := blockStart_add_le ℓ a; omega
  let p : (Σ a : Fin l, Fin (ℓ a)) ↪ Fin D := ⟨fun z => ⟨blockStart ℓ z.1 + z.2, hb _ _ z.2.2⟩, by
    rintro ⟨a, i⟩ ⟨b, k⟩ e
    have e : blockStart ℓ a + i = blockStart ℓ b + k := congrArg Fin.val e
    have hi := i.2
    have hk := k.2
    rcases lt_trichotomy a b with h | h | h
    · have := blockStart_add_le_of_lt ℓ h; omega
    · subst h
      have : i = k := Fin.ext (by omega)
      rw [this]
    · have := blockStart_add_le_of_lt ℓ h; omega⟩
  let q : (Σ a : Fin l, Fin (ℓ a)) ↪ Fin D := ⟨fun z => ⟨φ z.1 z.2, hφ _ _ z.2.2⟩, by
    rintro ⟨a, i⟩ ⟨b, k⟩ e
    obtain ⟨h1, h2⟩ := hinj a i b k i.2 k.2 (congrArg Fin.val e)
    subst h1
    have : i = k := Fin.ext h2
    rw [this]⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_comp p q
  exact ⟨ρ, fun a i hi => ⟨hb a i hi, congrArg Fin.val (hρ ⟨a, ⟨i, hi⟩⟩)⟩⟩

/-- The counts of the blocks `e 0 < e 1 < ...` are those of the first blocks, after a permutation of the colours. -/
theorem exists_perm_blockStat {K l : ℕ} (hK : 0 < K) (e : Fin l ↪o Fin K)
    (hT : ∑ a, sz K (N - 1) (e a) ≤ N - 1) :
    ∃ ρ : Perm (Fin (N - 1)), ∀ (F : Fin (N - 1) → Perm (Fin N)) (a b : Fin l),
      blockStat (rounds (∑ a, sz K (N - 1) (e a)) (F ∘ ρ)) (fun a => sz K (N - 1) (e a)) a b = blockS K F (e a) (e b) := by
  obtain ⟨ρ, hρ⟩ := exists_placement (fun a => sz K (N - 1) (e a)) hT (fun a i => e a + i * K)
    (fun a i hi => (lt_sz (e a).2).1 hi) (fun a i b k _ _ h => by
      have h1 := congrArg (· % K) h
      have h2 := congrArg (· / K) h
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e a).2, Nat.mod_eq_of_lt (e b).2] at h1
      simp only [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (e a).2, Nat.div_eq_of_lt (e b).2, zero_add] at h2
      exact ⟨e.injective (Fin.ext h1), h2⟩)
  refine ⟨ρ, fun F a b => ?_⟩
  have key : ∀ a i, i < sz K (N - 1) (e a) →
      (rounds (∑ a, sz K (N - 1) (e a)) (F ∘ ρ)).getD (blockStart (fun a => sz K (N - 1) (e a)) a + i) 1 =
        ext F (e a + i * K) := by
    intro a i hi
    obtain ⟨h1, h2⟩ := hρ a i hi
    have h3 := blockStart_add_le (fun a => sz K (N - 1) (e a)) a
    rw [getD_rounds (by omega), ext_of_lt _ h1, ext_of_lt F ((lt_sz (e a).2).1 hi)]
    exact congrArg F (Fin.ext h2)
  unfold blockStat blockS
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  rw [key a i (mem_range.1 hi), key b k (mem_range.1 hk)]
  simp only [e.lt_iff_lt]

/-! ## The joint law of a few blocks -/

theorem sum_orderEmb {K : ℕ} (J : Finset (Fin K)) (G : Fin K → Fin K → ℝ) :
    ∑ a : Fin J.card, ∑ b ∈ Ici a, G (J.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b) =
      ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then G x y else 0 := by
  have e : ∀ h : Fin K → ℝ, ∑ x ∈ J, h x = ∑ a : Fin J.card, h (J.orderEmbOfFin rfl a) := by
    intro h
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ J rfl]
    exact sum_image fun a _ b _ hab => (J.orderEmbOfFin rfl).injective hab
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [e]
  simp only [OrderEmbedding.le_iff_le]
  rw [← sum_filter]
  exact sum_congr (by ext b; simp) fun _ _ => rfl

theorem tendsto_sz {K a : ℕ} (ha : a < K) :
    Tendsto (fun n : ℕ => (sz K (2 * n - 1) a : ℝ) / (2 * n : ℕ)) atTop (𝓝 (1 / K)) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 1 / (K : ℝ) - 1 / n) atTop (𝓝 (1 / K)) := by simpa using h0.const_sub (1 / (K : ℝ))
  have h2 : Tendsto (fun n : ℕ => 1 / (K : ℝ) + 1 / n) atTop (𝓝 (1 / K)) := by simpa using h0.const_add (1 / (K : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : (2 * n : ℝ) ≤ sz K (2 * n - 1) a * K + 2 * K := by exact_mod_cast le_sz_mul (n := n) ha
    rw [le_div_iff₀ (by push_cast; positivity)]
    push_cast
    have e : (1 / (K : ℝ) - 1 / n) * (2 * n) = (2 * n - 2 * K) / K := by field_simp
    rw [e, div_le_iff₀ hK]; linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : (sz K (2 * n - 1) a * K : ℝ) ≤ 2 * n + K := by exact_mod_cast sz_mul_le (n := n) ha
    rw [div_le_iff₀ (by push_cast; positivity)]
    push_cast
    have e : (1 / (K : ℝ) + 1 / n) * (2 * n) = (2 * n + 2 * K) / K := by field_simp
    rw [e, le_div_iff₀ hK]; linarith

/-- The conclusion of `Proposition12`, with its constant. -/
def Prop12With (C : ℝ) : Prop :=
  ∀ (l : ℕ) (x : Fin l → ℝ) (ℓ : ℕ → Fin l → ℕ), (∀ a, 0 < x a) →
    (∀ n, 1000 * ∑ a, ℓ n a ≤ 2 * n) →
    (∀ a, Tendsto (fun n => (ℓ n a : ℝ) / (2 * n : ℕ)) atTop (𝓝 (x a))) →
    ∃ c : ℕ → Fin l → Fin l → ℝ,
      (∀ lam : Fin l → Fin l → ℝ,
        Tendsto (fun n => (qKern (2 * n)).E (∑ a, ℓ n a)
          (fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
            lam a b * (((blockStat h (ℓ n) a b : ℝ) - c n a b) / (2 * n : ℕ))) : ℝ))) [])
          atTop (𝓝 (Complex.exp (-(((∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * blockVar x a b) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin l, a ≤ b →
        |c n a b - blockMain (2 * n) (ℓ n) a b| ≤
          C * ((ℓ n a : ℝ) * ℓ n b * (∑ a', ℓ n a' : ℕ) / (2 * n : ℕ) ^ 2) + ε * (2 * n : ℕ)

theorem prop12_iff : Proposition12 ↔ ∃ C, Prop12With C := Iff.rfl

/-- Variance of a pair of blocks. -/
noncomputable def bvar (K : ℕ) (x y : Fin K) : ℝ := blockVar (fun _ => 1 / (K : ℝ)) x y

/-- Main term of the centring of a pair of blocks. -/
noncomputable def bmain (K n : ℕ) (x y : Fin K) : ℝ := blockMain (2 * n) (fun a : Fin K => sz K (2 * n - 1) a) x y

/-- **Few blocks, anywhere, under the uniform law.** -/
theorem stepA {C : ℝ} (hC : Prop12With C) {K : ℕ} (hK : 0 < K) (J : Finset (Fin K)) (hJ : 1000 * J.card < K) :
    ∃ c : ℕ → Fin K → Fin K → ℝ,
      (∀ lam : Fin K → Fin K → ℝ,
        Tendsto (fun n => EU (2 * n) fun F => Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
            lam x y * (((blockS K F x y : ℝ) - c n x y) / (2 * n : ℕ)) else 0 : ℝ) : ℂ)))
          atTop (𝓝 (Complex.exp (-(((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then lam x y ^ 2 * bvar K x y else 0) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, ∀ y ∈ J, x ≤ y →
        |c n x y - bmain K n x y| ≤ (|C| * J.card * 16 / K ^ 3 + 2 * ε) * n := by
  classical
  set e := J.orderEmbOfFin rfl with he
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  -- the sizes, corrected for small `n`
  let ℓ₀ : ℕ → Fin J.card → ℕ := fun n a => sz K (2 * n - 1) (e a)
  let ℓ : ℕ → Fin J.card → ℕ := fun n a => if 1000 * ∑ a, ℓ₀ n a ≤ 2 * n then ℓ₀ n a else 0
  have hgood : ∀ᶠ n in atTop, 1000 * ∑ a, ℓ₀ n a ≤ 2 * n := by
    filter_upwards [eventually_ge_atTop (500 * J.card * K)] with n hn
    have h1 : (∑ a, ℓ₀ n a) * K ≤ J.card * (2 * n + K) := by
      rw [sum_mul]
      calc _ ≤ ∑ _a : Fin J.card, (2 * n + K) := sum_le_sum fun a _ => sz_mul_le (e a).2
        _ = _ := by simp
    have h2 : 1000 * (∑ a, ℓ₀ n a) * K ≤ 2 * n * K := by
      calc _ = 1000 * ((∑ a, ℓ₀ n a) * K) := by ring
        _ ≤ 1000 * (J.card * (2 * n + K)) := by gcongr
        _ = (1000 * J.card) * (2 * n) + 1000 * J.card * K := by ring
        _ ≤ (1000 * J.card) * (2 * n) + 2 * n := by
            have : 1000 * J.card * K = 2 * (500 * J.card * K) := by ring
            omega
        _ = (1000 * J.card + 1) * (2 * n) := by ring
        _ ≤ K * (2 * n) := by gcongr; omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 hK
  have hℓ : ∀ᶠ n in atTop, ℓ n = ℓ₀ n := by
    filter_upwards [hgood] with n hn
    funext a; exact if_pos hn
  obtain ⟨c, hc1, hc2⟩ := hC J.card (fun _ => 1 / (K : ℝ)) ℓ (fun _ => by positivity)
    (fun n => by
      by_cases h : 1000 * ∑ a, ℓ₀ n a ≤ 2 * n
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
    obtain ⟨n₀, hn₀⟩ := transfer (half_pos hε)
    filter_upwards [hℓ, hgood, eventually_ge_atTop (max n₀ 1)] with n hn hg hnn
    obtain ⟨-, ht⟩ := hn₀ n (by omega)
    have hT : ∑ a, ℓ₀ n a ≤ 2 * n - 1 := by omega
    obtain ⟨ρ, hρ⟩ := exists_perm_blockStat (N := 2 * n) hK e hT
    let f : List (Perm (Fin (2 * n))) → ℂ := fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
      lam (e a) (e b) * (((blockStat h (ℓ₀ n) a b : ℝ) - c n a b) / (2 * n : ℕ))) : ℝ))
    have h2 := ht (∑ a, ℓ₀ n a) (by omega) f fun h => (Complex.norm_exp_I_mul_ofReal _).le
    rw [← EU_comp_perm ρ] at h2
    have e1 : ∀ F : Fin (2 * n - 1) → Perm (Fin (2 * n)), f (rounds (∑ a, ℓ₀ n a) (F ∘ ρ)) =
        Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
            lam x y * (((blockS K F x y : ℝ) - c' n x y) / (2 * n : ℕ)) else 0 : ℝ) : ℂ)) := by
      intro F
      rw [← sum_orderEmb J fun x y => lam x y * (((blockS K F x y : ℝ) - c' n x y) / (2 * n : ℕ))]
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
    have e1 : blockMain (2 * n) (ℓ₀ n) a b = bmain K n (e a) (e b) := by
      simp only [bmain, blockMain, ℓ₀, EmbeddingLike.apply_eq_iff_eq]
    rw [e1] at h1
    rw [hc']
    refine h1.trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
    have hs : ∀ a, (ℓ₀ n a : ℝ) ≤ 4 * n / K := by
      intro a
      have h2 : (sz K (2 * n - 1) (e a) * K : ℝ) ≤ 2 * n + K := by exact_mod_cast sz_mul_le (n := n) (e a).2
      rw [le_div_iff₀ hKR]
      simp only [ℓ₀]; linarith
    have hsum : ((∑ a', ℓ₀ n a' : ℕ) : ℝ) ≤ J.card * (4 * n / K) := by
      push_cast
      calc _ ≤ ∑ _a : Fin J.card, 4 * (n : ℝ) / K := sum_le_sum fun a _ => hs a
        _ = _ := by simp
    have h3 : (ℓ₀ n a : ℝ) * ℓ₀ n b * (∑ a', ℓ₀ n a' : ℕ) / (2 * n : ℕ) ^ 2 ≤ J.card * 16 / K ^ 3 * n := by
      calc _ ≤ (4 * (n : ℝ) / K) * (4 * (n : ℝ) / K) * (J.card * (4 * (n : ℝ) / K)) / ((2 * n : ℕ) : ℝ) ^ 2 := by
            have h5 := hs a
            have h6 := hs b
            gcongr
        _ = (J.card : ℝ) * 16 / K ^ 3 * n := by push_cast; field_simp; ring
    have h4 : 0 ≤ (ℓ₀ n a : ℝ) * ℓ₀ n b * (∑ a', ℓ₀ n a' : ℕ) / (2 * n : ℕ) ^ 2 := by positivity
    calc _ ≤ |C| * (J.card * 16 / K ^ 3 * n) + ε * (2 * n : ℕ) := by
          refine add_le_add ?_ le_rfl
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) h4).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
      _ = _ := by push_cast; ring

end Schedules
