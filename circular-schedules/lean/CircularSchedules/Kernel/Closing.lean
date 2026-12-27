module

public import CircularSchedules.Kernel.Main
public import CircularSchedules.Kernel.Quad

/-!
# The kernel without prescribed edges

`|∑ (kk σ τ - pp n) f σ g τ| ≤ (2 √(pp n) / n) |Ω| ‖f‖ ‖g‖`: the second singular value is `O(n^(-3/4))` times the first one.
-/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential Mult
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- All perfect matchings. -/
abbrev Om0 (n : ℕ) : Finset (Perm (Fin (2 * n))) := Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))

lemma mem_Om0 {σ : Perm (Fin (2 * n))} : σ ∈ Om0 n ↔ IsMatching σ := by simp [mem_Om]

lemma cj_swap_fix {N : ℕ} {σ : Perm (Fin N)} (h : IsMatching σ) (c : Fin N) : cj (swap c (σ c)) σ = σ := by
  unfold cj
  rw [mul_inv_eq_iff_eq_mul, mul_swap_eq_swap_mul, h.2, swap_comm]

/-- `(a b)(x y)` fixes the matching if `ax` and `by` are edges. -/
lemma cj_swap_two {N : ℕ} {σ : Perm (Fin N)} (h : IsMatching σ) {a b : Fin N} (hab : a ≠ b) (h1 : σ a ≠ b) :
    cj (swap a b) (cj (swap (σ a) (σ b)) σ) = σ := by
  have n1 := h.1 a
  have n2 := h.1 b
  have n3 : σ b ≠ a := fun q => h1 (by rw [← q, h.2])
  have n4 : σ a ≠ σ b := fun q => hab (σ.injective q)
  have e : cj (swap a b) (cj (swap (σ a) (σ b)) σ) = cj (swap a b * swap (σ a) (σ b)) σ := by unfold cj; group
  rw [e]
  unfold cj
  rw [mul_inv_eq_iff_eq_mul]
  have m1 : σ * swap a b = swap (σ a) (σ b) * σ := mul_swap_eq_swap_mul _ _ _
  have m2 : σ * swap (σ a) (σ b) = swap a b * σ := by rw [mul_swap_eq_swap_mul, h.2, h.2]
  have m3 : swap a b * swap (σ a) (σ b) = swap (σ a) (σ b) * swap a b := by
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne n1 h1, swap_apply_of_ne_of_ne n3 n2]
  rw [m3, mul_assoc, ← m2, ← mul_assoc, ← m1, mul_assoc, m3]

lemma sum_kk_empty (hn : 2 ≤ n) {σ : Perm (Fin (2 * n))} (hσ : IsMatching σ) : ∑ τ ∈ Om0 n, kk σ τ = rr n 0 := by
  rw [sum_kk, rc_empty hn rfl hσ]; simp [rr]

/-- **The kernel is very close to its mean.** -/
theorem closing (hn : 16 ≤ n) (f g : Perm (Fin (2 * n)) → ℝ) :
    |∑ σ ∈ Om0 n, ∑ τ ∈ Om0 n, (kk σ τ - pp n) * f σ * g τ| ≤
      2 * Real.sqrt (pp n) / n * (Om0 n).card * (Real.sqrt (∑ σ ∈ Om0 n, f σ ^ 2) * Real.sqrt (∑ τ ∈ Om0 n, g τ ^ 2)) := by
  rcases (Om0 n).eq_empty_or_nonempty with e | ne
  · simp [e]
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 := pp_pos ne
  have O0 : (0 : ℝ) < (Om0 n).card := by exact_mod_cast card_pos.2 ne
  have hr : (rr n 0 : ℝ) = pp n * (Om0 n).card := (div_mul_cancel₀ _ O0.ne').symm
  have hT0 : vt (∅ : Finset (Fin (2 * n) × Fin (2 * n))) ⊆ ∅ := by simp [vt_empty]
  let _ := actOm (N := 2 * n) hT0
  let k : Om0 n → Om0 n → ℝ := fun y z => kk y.1 z.1
  have hk : ∀ (g : Perm {v : Fin (2 * n) // v ∉ (∅ : Finset (Fin (2 * n)))}) (y z : Om0 n), k (g • y) (g • z) = k y z := by
    intro g y z
    change kk (cj _ y.1) (cj _ z.1) = kk y.1 z.1
    unfold kk; rw [con_cj]
  have cU : Fintype.card {v : Fin (2 * n) // v ∉ (∅ : Finset (Fin (2 * n)))} = 2 * n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  have fix : ∀ (z : Om0 n) (a b : {v : Fin (2 * n) // v ∉ (∅ : Finset (Fin (2 * n)))}), a ≠ b → swap a b • z = z ∨
      ∃ v : Fin 4 × Bool → {v : Fin (2 * n) // v ∉ (∅ : Finset (Fin (2 * n)))}, Function.Injective v ∧
      v (0, false) = a ∧ v (0, true) = b ∧ swap a b • swap (v (1, false)) (v (1, true)) • z = z ∧
      swap (v (2, false)) (v (2, true)) • z = z ∧ swap (v (3, false)) (v (3, true)) • z = z := by
    intro z a b hab
    have hz := (mem_Om.1 z.2).1
    have hab' : a.1 ≠ b.1 := fun q => hab (Subtype.ext q)
    by_cases h1 : z.1 a.1 = b.1
    · left
      refine Subtype.ext ?_
      rw [smul_val hT0, ofSubtype_swap, ← h1]
      exact cj_swap_fix hz _
    right
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a.1, b.1, z.1 a.1, z.1 b.1} : Finset (Fin (2 * n))) := by
      by_contra h
      push Not at h
      have := (card_le_card fun x _ => h x : (univ : Finset (Fin (2 * n))).card ≤ _).trans card_le_four
      rw [card_univ, Fintype.card_fin] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a.1, b.1, z.1 a.1, z.1 b.1} ∪ {c, z.1 c} : Finset (Fin (2 * n))) := by
      by_contra h
      push Not at h
      have := (card_le_card fun x _ => h x : (univ : Finset (Fin (2 * n))).card ≤ _).trans
        ((card_union_le _ _).trans (add_le_add card_le_four card_le_two))
      rw [card_univ, Fintype.card_fin] at this; omega
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hc hd
    obtain ⟨c1, c2, c3, c4⟩ := hc
    obtain ⟨⟨d1, d2, d3, d4⟩, d5, d6⟩ := hd
    let w : Fin 4 × Bool → Fin (2 * n) := fun x =>
      ![if x.2 then b.1 else a.1, if x.2 then z.1 b.1 else z.1 a.1, if x.2 then z.1 c else c, if x.2 then z.1 d else d] x.1
    have inv := hz.2
    have nf := hz.1
    have sw : ∀ {x y}, z.1 x = y → z.1 y = x := fun h => by rw [← h, inv]
    have wi : Function.Injective w := by
      have k1 : z.1 a.1 ≠ z.1 b.1 := fun q => hab' (z.1.injective q)
      have k2 : z.1 b.1 ≠ a.1 := fun q => h1 (sw q)
      have k3 : z.1 c ≠ a.1 := fun q => c3 (sw q).symm
      have k4 : z.1 c ≠ b.1 := fun q => c4 (sw q).symm
      have k5 : z.1 c ≠ z.1 a.1 := fun q => c1 (z.1.injective q)
      have k6 : z.1 c ≠ z.1 b.1 := fun q => c2 (z.1.injective q)
      have k7 : z.1 d ≠ a.1 := fun q => d3 (sw q).symm
      have k8 : z.1 d ≠ b.1 := fun q => d4 (sw q).symm
      have k9 : z.1 d ≠ z.1 a.1 := fun q => d1 (z.1.injective q)
      have k10 : z.1 d ≠ z.1 b.1 := fun q => d2 (z.1.injective q)
      have k11 : z.1 d ≠ c := fun q => d6 (sw q).symm
      have k12 : z.1 d ≠ z.1 c := fun q => d5 (z.1.injective q)
      have na := nf a.1; have nb := nf b.1; have nc := nf c; have nd := nf d
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      fin_cases i <;> fin_cases j <;> cases x <;> cases y <;> simp [w] at hxy ⊢ <;>
        first
          | exact absurd hxy (by assumption)
          | exact absurd hxy.symm (by assumption)
          | exact absurd (congrArg Subtype.val hxy) hab'
          | exact absurd (congrArg Subtype.val hxy).symm hab'
    refine ⟨fun x => ⟨w x, by simp⟩, fun x y q => wi (congrArg Subtype.val q), Subtype.ext rfl, Subtype.ext rfl, ?_, ?_, ?_⟩
    · refine Subtype.ext ?_
      rw [smul_val hT0, smul_val hT0, ofSubtype_swap, ofSubtype_swap]
      exact cj_swap_two hz hab' h1
    · refine Subtype.ext ?_
      rw [smul_val hT0, ofSubtype_swap]; exact cj_swap_fix hz c
    · refine Subtype.ext ?_
      rw [smul_val hT0, ofSubtype_swap]; exact cj_swap_fix hz d
  -- the function minus its mean
  let F : Om0 n → ℝ := fun y => f y.1
  let G : Om0 n → ℝ := fun y => g y.1
  set μ : ℝ := (∑ z, G z) / (Om0 n).card with hμ
  let G₁ : Om0 n → ℝ := fun z => G z - μ
  have cO : (Fintype.card (Om0 n) : ℝ) = (Om0 n).card := by rw [Fintype.card_coe]
  have o : Orth {v : Fin (2 * n) // v ∉ (∅ : Finset (Fin (2 * n)))} G₁ := by
    intro φ hφ
    obtain ⟨σ₀, h₀⟩ := ne
    have cst : ∀ z, φ z = φ ⟨σ₀, h₀⟩ := fun z =>
      const_gen (X := ∅) hT0 φ hφ z ⟨σ₀, h₀⟩ (fun x hx => absurd hx (notMem_empty x))
        (fun x hx => absurd hx (notMem_empty x))
    unfold ip
    rw [sum_congr rfl fun z _ => by rw [cst z], ← mul_sum]
    have : ∑ z, G₁ z = 0 := by
      simp only [G₁]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, cO, hμ]; field_simp; ring
    rw [this, mul_zero]
  have rows : ∀ y : Om0 n, ∑ z, k y z = pp n * (Om0 n).card := fun y => by
    simp only [k]
    rw [sum_coe_sort (Om0 n) fun z => kk y.1 z, sum_kk_empty (by omega) (mem_Om.1 y.2).1, hr]
  have k2 : ∑ y, ∑ z, k y z ^ 2 = pp n * (Om0 n).card ^ 2 := by
    have : ∀ y z, k y z ^ 2 = k y z := fun y z => by simp only [k, kk]; split_ifs <;> norm_num
    simp only [this, rows]
    rw [sum_const, card_univ, nsmul_eq_mul, cO]; ring
  have ob := orth_bound_quad (h := n) (k := k) hk (by omega) (by rw [cU]) fix o
  rw [k2] at ob
  have ch : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have q0 : 0 ≤ q k G₁ := sum_nonneg fun _ _ => sq_nonneg _
  have g1 : ip G₁ G₁ ≤ ip G G := by
    have : ip G₁ G₁ = ip G G - μ ^ 2 * (Om0 n).card := by
      unfold ip
      have e : ∀ z, G₁ z * G₁ z = G z * G z - 2 * μ * G z + μ ^ 2 := fun z => by simp only [G₁]; ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, cO]
      have : ∑ z, G z = μ * (Om0 n).card := by rw [hμ]; field_simp
      rw [this]; ring
    rw [this]; nlinarith [mul_nonneg (sq_nonneg μ) O0.le]
  have nG : ip G G = ∑ τ ∈ Om0 n, g τ ^ 2 := by rw [ip_sq, sum_coe_sort (Om0 n) fun y => g y ^ 2]
  have nF : ∑ y, F y ^ 2 = ∑ τ ∈ Om0 n, f τ ^ 2 := sum_coe_sort (Om0 n) fun y => f y ^ 2
  have sp : Real.sqrt (pp n) ^ 2 = pp n := Real.sq_sqrt p0.le
  have sg0 : 0 ≤ ∑ τ ∈ Om0 n, g τ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have qb : q k G₁ ≤ (2 * Real.sqrt (pp n) / n * (Om0 n).card * Real.sqrt (∑ τ ∈ Om0 n, g τ ^ 2)) ^ 2 := by
    have h1 : (n : ℝ) ^ 2 / 4 * q k G₁ ≤ pp n * (Om0 n).card ^ 2 * ∑ τ ∈ Om0 n, g τ ^ 2 := by
      calc _ ≤ (n.choose 2 : ℝ) * q k G₁ := mul_le_mul_of_nonneg_right ch q0
        _ ≤ _ := ob
        _ ≤ _ := mul_le_mul_of_nonneg_left (g1.trans (le_of_eq nG)) (by positivity)
    have h2 : (n : ℝ) ^ 2 / 4 * (2 * Real.sqrt (pp n) / n * (Om0 n).card * Real.sqrt (∑ τ ∈ Om0 n, g τ ^ 2)) ^ 2 =
        pp n * (Om0 n).card ^ 2 * ∑ τ ∈ Om0 n, g τ ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, sp, Real.sq_sqrt sg0]; field_simp; ring
    rw [← h2] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have e : ∑ σ ∈ Om0 n, ∑ τ ∈ Om0 n, (kk σ τ - pp n) * f σ * g τ = ∑ y, F y * ∑ z, k y z * G₁ z := by
    rw [← sum_coe_sort (Om0 n) fun σ => ∑ τ ∈ Om0 n, (kk σ τ - pp n) * f σ * g τ]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_coe_sort (Om0 n) fun τ => (kk y.1 τ - pp n) * f y.1 * g τ]
    have s1 : ∑ z, k y z * G₁ z = ∑ z, k y z * G z - μ * (pp n * (Om0 n).card) := by
      rw [← rows y, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by simp only [G₁]; ring
    have s2 : μ * (Om0 n).card = ∑ z, G z := by rw [hμ]; field_simp
    rw [s1, show μ * (pp n * (Om0 n).card) = pp n * (μ * (Om0 n).card) by ring, s2, mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun z _ => by simp only [F, G, k]; ring
  rw [e]
  refine (cs univ F _ (Real.sqrt_nonneg _) (by positivity) (by rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), nF]) qb).trans
    (le_of_eq (by rw [nF]; ring))

end
end CircularSchedules.Kernel
