module

public import HamBip.Dec.Chain
public import LatinSeq.Counting.Scale

/-!
# `Decoupling`

Independence of the pairs of rows, consequences of `Typical`, and the limits. The scale is `a = n^(1/200)`: `m ≤ a`, `ℓ = ⌊a^20⌋`,
`Δ` of order `a^180`, and the exceptional events have probability `exp (-a^160 / 4)`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv Filter
open LatinSeq (cell Atypical bsize)
open LatinSeq.SmallBlock (cells Tup mem_cells fiber_le)
open LatinSeq.Counting (As As_nonneg As_pow As_pow_twenty tendsto_As bsize_le_As)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-! ## Independence -/

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; by_cases h : P <;> by_cases h' : Q <;> simp [h, h']

theorem cellP_ind (Q : Tup (cells π) (cells ψ) → Prop) : cellP π ψ Q = (∑ g, ind (Q g)) / Fintype.card (Tup (cells π) (cells ψ)) := by
  rw [sum_ind]; rfl

/-- Two properties which depend on disjoint sets of cells. -/
theorem indep (D : Finset (Ce (2 * m))) (P Q : Tup (cells π) (cells ψ) → Prop) (hP : ∀ g g', (∀ c ∈ D, g c = g' c) → (P g ↔ P g'))
    (hQ : ∀ g g', (∀ c ∉ D, g c = g' c) → (Q g ↔ Q g')) :
    (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) * ∑ g, ind (P g ∧ Q g) = (∑ g, ind (P g)) * ∑ g, ind (Q g) := by
  have p1 : ∀ g g', P (mix D g g') ↔ P g := fun g g' => hP _ _ fun c hc => if_pos hc
  have q1 : ∀ g g', Q (mix D g g') ↔ Q g' := fun g g' => hQ _ _ fun c hc => if_neg hc
  have mm : ∀ g g' : Tup (cells π) (cells ψ), mix D (mix D g g') (mix D g' g) = g := by
    intro g g'; funext c; unfold mix; split_ifs <;> rfl
  let Θ : Perm (Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ)) :=
    ⟨fun q => (mix D q.1 q.2, mix D q.2 q.1), fun q => (mix D q.1 q.2, mix D q.2 q.1), fun q => Prod.ext (mm _ _) (mm _ _),
      fun q => Prod.ext (mm _ _) (mm _ _)⟩
  have h := Equiv.sum_comp Θ fun q => ind (P q.1 ∧ Q q.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have e : ∀ g g', ind (P (Θ (g, g')).1 ∧ Q (Θ (g, g')).1) = ind (P g) * ind (Q g') := by
    intro g g'
    rw [← ind_and]
    exact ind_congr (and_congr (p1 g g') (q1 g g'))
  simp only [e, sum_const, card_univ, nsmul_eq_mul] at h
  rw [sum_mul_sum, h, mul_sum]

/-- The property of a family of disjoint sets of cells. -/
theorem indep_all (hN : 0 < Fintype.card (Tup (cells π) (cells ψ))) (D : Fin m → Finset (Ce (2 * m))) (hD : ∀ a b, a ≠ b → Disjoint (D a) (D b))
    (P : Fin m → Tup (cells π) (cells ψ) → Prop) (hP : ∀ a g g', (∀ c ∈ D a, g c = g' c) → (P a g ↔ P a g')) (s : Finset (Fin m)) :
    (∑ g, ind (∀ a ∈ s, P a g)) / Fintype.card (Tup (cells π) (cells ψ)) = ∏ a ∈ s, cellP π ψ (P a) := by
  have N0 : (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  induction s using Finset.induction_on with
  | empty =>
    have : ∀ g, ind (∀ a ∈ (∅ : Finset (Fin m)), P a g) = 1 := fun g => ind_pos fun a ha => absurd ha (notMem_empty a)
    simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one, prod_empty]
    exact div_self N0
  | insert a s ha ih =>
    rw [prod_insert ha, ← ih, cellP_ind]
    have h := indep (D a) (P a) (fun g => ∀ b ∈ s, P b g) (hP a) fun g g' hg => by
      refine forall₂_congr fun b hb => hP b g g' fun c hc => hg c fun hc' => ?_
      exact disjoint_left.1 (hD a b fun e => ha (e ▸ hb)) hc' hc
    have e : ∀ g, ind (∀ b ∈ insert a s, P b g) = ind (P a g ∧ ∀ b ∈ s, P b g) := fun g => ind_congr (forall_mem_insert _ _ _)
    rw [sum_congr rfl fun g _ => e g, div_mul_div_comm, ← h]
    field_simp

theorem NN_empty (hN : 0 < Fintype.card (Tup (cells π) (cells ψ))) : NN π ψ ∅ =
    ((∏ a, cellP π ψ (RowH a)) * ∏ a, cellP π ψ (ColH a)) * (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) ^ 2 := by
  have N0 : (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have r := indep_all hN (fun a => (RL (π := π) (ψ := ψ) a).all) (fun a b hab => disjoint_left.2 fun c h1 h2 =>
    hab ((mem_RL'.1 h1).symm.trans (mem_RL'.1 h2))) (fun a => RowH a) (fun a g g' h => by rw [rowH_iff, rowH_iff]; exact ham_congr _ h) univ
  have c := indep_all hN (fun a => (CL (π := π) (ψ := ψ) a).all) (fun a b hab => disjoint_left.2 fun c h1 h2 =>
    hab ((mem_CL'.1 h1).symm.trans (mem_CL'.1 h2))) (fun a => ColH a) (fun a g g' h => by rw [colH_iff, colH_iff]; exact ham_congr _ h) univ
  rw [← r, ← c]
  have e : ∀ τ τ' : Tup (cells π) (cells ψ), ind (ZU ∅ τ τ') = ind (∀ a ∈ univ, RowH a τ) * ind (∀ a ∈ univ, ColH a τ') := by
    intro τ τ'
    have h1 : mix ∅ τ τ' = τ' := funext fun c => if_neg (notMem_empty c)
    have h2 : (∀ a ∈ univ, RowH a τ) ↔ ∀ a, (RL (π := π) (ψ := ψ) a).Ham τ := by simp only [mem_univ, true_implies, rowH_iff]
    have h3 : (∀ a ∈ univ, ColH a τ') ↔ ∀ a, (CL (π := π) (ψ := ψ) a).Ham τ' := by simp only [mem_univ, true_implies, colH_iff]
    rw [ind_congr h2, ind_congr h3]
    unfold ZU ind
    rw [h1]
    by_cases x : ∀ a, (RL (π := π) (ψ := ψ) a).Ham τ <;> by_cases y : ∀ a, (CL (π := π) (ψ := ψ) a).Ham τ' <;> simp [x, y]
  unfold NN
  rw [sum_congr rfl fun τ _ => sum_congr rfl fun τ' _ => e τ τ', ← sum_mul_sum]
  field_simp

theorem NN_univ : NN π ψ univ = (∑ g : Tup (cells π) (cells ψ), ind ((∀ a, RowH a g) ∧ ∀ a, ColH a g)) *
    Fintype.card (Tup (cells π) (cells ψ)) := by
  have e : ∀ τ τ' : Tup (cells π) (cells ψ), ind (ZU univ τ τ') = ind ((∀ a, RowH a τ) ∧ ∀ a, ColH a τ) := by
    intro τ τ'
    refine ind_congr ?_
    have h1 : mix univ τ τ' = τ := funext fun c => if_pos (mem_univ c)
    unfold ZU; rw [h1]; simp only [rowH_iff, colH_iff]
  unfold NN
  simp only [e, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, mul_comm]

/-! ## Typical profiles -/

/-- The sizes of the cells and of the intersections, with relative error `η`. -/
def Sz (η : ℝ) (π : Fin n → Perm (Fin (2 * m))) : Prop :=
  (∀ c : Ce (2 * m), |((cells π c).card : ℝ) - n / (2 * m : ℕ)| ≤ η * (n / (2 * m : ℕ))) ∧
    ∀ c d : Ce (2 * m), (ofLex c).1 ≠ (ofLex d).1 → (ofLex c).2 ≠ (ofLex d).2 →
      |((cells π c ∩ cells π d).card : ℝ) - n / ((2 * m : ℕ) * ((2 * m : ℕ) - 1))| ≤ η * (n / ((2 * m : ℕ) * ((2 * m : ℕ) - 1)))

theorem sz_of {C : ℝ} (hm : 1 ≤ m) (h : ¬Atypical C π) : Sz (|C| * (n : ℝ) ^ (-(1 / 10 : ℝ))) π := by
  unfold Atypical at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have k1 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have x0 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have mono : ∀ q : ℝ, 0 ≤ q → C * (n : ℝ) ^ (-(1 / 10 : ℝ)) * q ≤ |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) * q := fun q hq =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) x0) hq
  refine ⟨fun c => (h1 _ _).trans (mono _ (by positivity)), fun c d a b => (h2 _ _ _ _ a b).trans (mono _ ?_)⟩
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))

/-- **The direct coincidences are not too many.** -/
theorem direct {η : ℝ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : ∀ c, (cells ψ c).card = (cells π c).card) (h1 : Sz η π) (h2 : Sz η ψ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) {Δ₀ : ℝ} (hΔ : 0 < Δ₀) (β : Ce (2 * m)) (U : Finset (Ce (2 * m)))
    (hs : 1 / ((2 * m : ℕ) - 1 : ℝ) ^ 2 * (cells π β).card + 8 * η * n + Δ₀ ≤ n) :
    ((univ.filter fun τ : Tup (cells π) (cells ψ) => 1 / ((2 * m : ℕ) - 1 : ℝ) ^ 2 * (cells π β).card + (8 * η * n + Δ₀) ≤
      ((Dr β U τ).card : ℝ)).card : ℝ) ≤ Real.exp (-(Δ₀ ^ 2 / (4 * n))) * Fintype.card (Tup (cells π) (cells ψ)) := by
  set k : ℝ := ((2 * m : ℕ) : ℝ) with hk
  have k4 : 4 ≤ k := by rw [hk]; exact_mod_cast (by omega : 4 ≤ 2 * m)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set θ : ℝ := 1 / (k - 1) ^ 2 with hθ
  set κ : ℝ := ((cells π β).card : ℝ) with hκ
  set c := st β with hcd
  set A : Finset {x // x ∈ cells π c} := univ.filter fun x => x.1 ∈ cells π β with hA
  set B : Finset {y // y ∈ cells ψ c} := univ.filter fun y => y.1 ∈ cells ψ β with hB
  have dr : ∀ τ : Tup (cells π) (cells ψ), (Dr β U τ).card ≤ (A.filter fun x => τ c x ∈ B).card := by
    intro τ
    refine card_le_card_of_forall_subsingleton (fun x x' => x = x'.1) (fun x hx => ?_) fun x' _ x hx y hy => by
      have a1 : x = x'.1 := hx.2
      have a2 : y = x'.1 := hy.2
      rw [a1, a2]
    obtain ⟨_, h3, h4, h5⟩ := (mem_filter.1 hx).2
    exact ⟨⟨x, h4⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, h5⟩⟩, rfl⟩
  -- the sizes
  set q : ℝ := n / (k * (k - 1)) with hq
  have q0 : 0 ≤ q := by have : 0 ≤ k - 1 := by linarith
                        positivity
  have k10 : 0 < k - 1 := by linarith
  have nq : (n : ℝ) / k = (k - 1) * q := by rw [hq]; field_simp
  have qn : q ≤ n := by
    rw [hq, div_le_iff₀ (by nlinarith)]; nlinarith
  have cA : (A.card : ℝ) ≤ (1 + η) * q := by
    have e : A.card ≤ (cells π β ∩ cells π c).card :=
      card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_inter.2 ⟨(mem_filter.1 hx).2, x.2⟩)) Subtype.val_injective.injOn
    have := (abs_le.1 (h1.2 β c (sw_ne _).symm (sw_ne _).symm)).2
    have e' : (A.card : ℝ) ≤ (cells π β ∩ cells π c).card := by exact_mod_cast e
    rw [← hk, ← hq] at this; linarith
  have cB : (B.card : ℝ) ≤ (1 + η) * q := by
    have e : B.card ≤ (cells ψ β ∩ cells ψ c).card :=
      card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_inter.2 ⟨(mem_filter.1 hx).2, x.2⟩)) Subtype.val_injective.injOn
    have := (abs_le.1 (h2.2 β c (sw_ne _).symm (sw_ne _).symm)).2
    have e' : (B.card : ℝ) ≤ (cells ψ β ∩ cells ψ c).card := by exact_mod_cast e
    rw [← hk, ← hq] at this; linarith
  have cκ : (1 - η) * ((k - 1) * q) ≤ κ := by
    have := (abs_le.1 (h1.1 β)).1
    rw [← hk, ← hκ, nq] at this; linarith
  have cY : (1 - η) * ((k - 1) * q) ≤ (Fintype.card {y // y ∈ cells ψ c} : ℝ) := by
    have := (abs_le.1 (h2.1 c)).1
    rw [← hk, nq] at this; rw [Fintype.card_coe]; linarith
  have Y0 : 0 < Fintype.card {y // y ∈ cells ψ c} := by
    have q1 : 0 < q := by rw [hq]; positivity
    have : (0 : ℝ) < Fintype.card {y // y ∈ cells ψ c} := lt_of_lt_of_le (by have : 0 < 1 - η := by linarith
                                                                             positivity) cY
    exact_mod_cast this
  have θκ : (1 - η) * q / (k - 1) ≤ θ * κ := by
    have : θ * ((1 - η) * ((k - 1) * q)) = (1 - η) * q / (k - 1) := by rw [hθ]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left cκ (by rw [hθ]; positivity)
  have main : (A.card : ℝ) * B.card ≤ (θ * κ + 8 * η * n) * Fintype.card {y // y ∈ cells ψ c} := by
    have x1 : (A.card : ℝ) * B.card ≤ ((1 + η) * q) * ((1 + η) * q) := mul_le_mul cA cB (Nat.cast_nonneg _) (by positivity)
    have x2 : ((1 - η) * q / (k - 1) + 8 * η * q) * ((1 - η) * ((k - 1) * q)) ≤ (θ * κ + 8 * η * n) * Fintype.card {y // y ∈ cells ψ c} := by
      have h1η : 0 ≤ 1 - η := by linarith
      refine mul_le_mul (add_le_add θκ (mul_le_mul_of_nonneg_left qn (by positivity))) cY (by positivity) ?_
      rw [hθ]; positivity
    have x3 : ((1 - η) * q / (k - 1) + 8 * η * q) * ((1 - η) * ((k - 1) * q)) = (1 - η) ^ 2 * q ^ 2 + 8 * η * (1 - η) * (k - 1) * q ^ 2 := by
      field_simp
    have x4 : 4 * η * q ^ 2 ≤ 8 * η * (1 - η) * (k - 1) * q ^ 2 := by
      have : 4 * η ≤ 8 * η * (1 - η) * (k - 1) := by
        have y1 : 1 / 2 ≤ (1 - η) * (k - 1) := by nlinarith
        calc 4 * η = 8 * η * (1 / 2) := by ring
          _ ≤ 8 * η * ((1 - η) * (k - 1)) := mul_le_mul_of_nonneg_left y1 (by positivity)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right this (sq_nonneg q)
    nlinarith
  have tl := tail (X := {x // x ∈ cells π c}) B Y0 A n0 main (by rw [hθ]; positivity) hΔ.le hs
  -- the fibre of the cell `c`
  have fb := fiber_le (S := cells π) (T := cells ψ) (b := c)
    (P := fun τ => θ * κ + (8 * η * n + Δ₀) ≤ ((Dr β U τ).card : ℝ)) (Q := fun _ => True) (r := Real.exp (-(Δ₀ ^ 2 / (4 * n)))) fun τ => by
      refine le_trans ?_ (tl.trans (le_of_eq ?_))
      · refine Nat.cast_le.2 (card_le_card fun σ hσ => mem_filter.2 ⟨mem_univ _, ?_⟩)
        have h3 := (mem_filter.1 hσ).2
        have h4 := dr (Function.update τ c σ)
        rw [Function.update_self] at h4
        have h5 : ((Dr β U (Function.update τ c σ)).card : ℝ) ≤ (A.filter fun x => σ x ∈ B).card := by exact_mod_cast h4
        linarith
      · rw [filter_true_of_mem fun _ _ => trivial, card_univ]
  rw [filter_true_of_mem fun _ _ => trivial, card_univ] at fb
  exact fb

/-- Two crossed cells have two common symbols. -/
theorem two_common {η : ℝ} (hm : 1 ≤ m) (h2 : Sz η ψ) (hη : η ≤ 1 / 2) (hs : (16 : ℝ) * (m : ℝ) ^ 2 ≤ n) (β γ : Ce (2 * m)) (a : (ofLex γ).1 ≠ (ofLex β).1)
    (b : (ofLex γ).2 ≠ (ofLex β).2) : ∃ y₁ y₂, y₁ ≠ y₂ ∧ (y₁ ∈ cells ψ β ∧ y₂ ∈ cells ψ β) ∧ y₁ ∈ cells ψ γ ∧ y₂ ∈ cells ψ γ := by
  have h := (abs_le.1 (h2.2 β γ a.symm b.symm)).1
  set k : ℝ := ((2 * m : ℕ) : ℝ) with hk
  have mk : k = 2 * m := by rw [hk]; push_cast; ring
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have q2 : 4 ≤ (n : ℝ) / (k * (k - 1)) := by
    rw [le_div_iff₀ (by rw [mk]; nlinarith), mk]; nlinarith
  have : (1 : ℝ) < (cells ψ β ∩ cells ψ γ).card := by nlinarith
  obtain ⟨y₁, h1, y₂, h3, ne⟩ := one_lt_card.1 (by exact_mod_cast this : 1 < (cells ψ β ∩ cells ψ γ).card)
  obtain ⟨p1, p2⟩ := mem_inter.1 h1
  obtain ⟨p3, p4⟩ := mem_inter.1 h3
  exact ⟨y₁, y₂, ne, ⟨p1, p3⟩, p2, p4⟩

/-- `rowPH ≥ 2 / (3 n)`. -/
theorem rowPH_lower (hm : 2 ≤ m) (hn : 1 ≤ n) : 2 / (3 * n : ℝ) ≤ rowPH n (2 * m) := by
  unfold rowPH
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k4 : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
  set j : ℝ := ((2 * m : ℕ) : ℝ) - 1 with hj
  have j3 : 3 ≤ j := by linarith
  have cj : ((2 * m - 1 : ℕ) : ℝ) = j := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : -2 ≤ -(1 / j ^ 2) := by
    have : 1 / j ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have h2 := one_add_mul_le_pow h1 (2 * m - 1)
  rw [cj] at h2
  have h3 : j * -(1 / j ^ 2) = -(1 / j) := by field_simp
  have h4 : 1 / j ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) j3
  rw [h3] at h2
  have h5 : 2 / 3 ≤ (1 - 1 / j ^ 2) ^ (2 * m - 1) := by
    have : (1 + -(1 / j ^ 2)) = 1 - 1 / j ^ 2 := by ring
    rw [this] at h2; linarith
  calc 2 / (3 * n : ℝ) = 1 / n * (2 / 3) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end

end HamBip.Dec
