module

public import HamBip.Ratio
public import HamBip.Steps
public import LatinSeq.SmallBlock.Main

/-!
# Lists of pairs

* `sum_HC`, `sum_HC_sq`: the first two moments of `HC m G`; `tw_le`: the pairs of lists with the same union are families of bijections of
  cells whose pairs of rows and of columns are Hamiltonian, without common edge;
* `low_lists`, `X_bounds`: the number of the lists, and `N_{2m} y_2 y_4 ⋯ y_{2m}`, from `AvoidH`.
-/

@[expose] public section

namespace HamBip.Block

open Finset Equiv
open LatinSeq (Bip regs Emu IsPartial cell colourGraph colourGraph_apply colourGraph_mem_regs compl_mem_regs facts mem_facts)
open LatinSeq.Counting (regs_card_pos)
open LatinSeq.SmallBlock (cells Tup mem_cells GoodM twin Has)
open scoped Classical

noncomputable section

variable {n m : ℕ}

/-- The union of a list. -/
def un (P : Fin m → Pr n) : Bip n := uni P univ

theorem un_rows (P : Fin m → Pr n) : un P = colourGraph (rows P) := by
  funext c s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, -, h⟩
    exact (colourGraph_apply _ _ _).2 (edg_rows h)
  · intro h
    obtain ⟨i, rfl⟩ := (colourGraph_apply _ _ _).1 h
    obtain ⟨j, hj⟩ := rows_edg (P := P) (i := i) (c := c)
    exact ⟨j, mem_univ _, hj⟩

theorem un_mem (hn : 2 ≤ n) {P : Fin m → Pr n} (hP : P ∈ lists n m) : un P ∈ regs n (2 * m) := by
  rw [un_rows]; exact colourGraph_mem_regs (rows_partial hn hP)

theorem HC_eq (G : Bip n) : HC m G = ((lists n m).filter fun P => un P = G).card := by
  unfold HC
  congr 1
  ext P
  rw [mem_filter, mem_filter, mem_lists, and_iff_right (mem_univ _)]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext c s
    refine propext ⟨?_, fun q => ?_⟩
    · rintro ⟨i, -, e⟩; exact (h c s).2 ⟨i, e⟩
    · obtain ⟨i, e⟩ := (h c s).1 q; exact ⟨i, mem_univ _, e⟩
  · rintro rfl c s
    exact ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, mem_univ _, e⟩⟩

theorem sum_HC (hn : 2 ≤ n) : ∑ G ∈ regs n (2 * m), HC m G = (lists n m).card := by
  simp only [HC_eq]
  exact (card_eq_sum_card_fiberwise fun P hP => un_mem hn hP).symm

/-- The pairs of lists with the same union. -/
def tw (n m : ℕ) : Finset ((Fin m → Pr n) × (Fin m → Pr n)) := (lists n m ×ˢ lists n m).filter fun p => un p.1 = un p.2

theorem sum_HC_sq (hn : 2 ≤ n) : ∑ G ∈ regs n (2 * m), HC m G ^ 2 = (tw n m).card := by
  have h : (tw n m).card = ∑ G ∈ regs n (2 * m), ((tw n m).filter fun p => un p.1 = G).card :=
    card_eq_sum_card_fiberwise fun p hp => un_mem hn (mem_product.1 (mem_filter.1 hp).1).1
  rw [h]
  refine sum_congr rfl fun G _ => ?_
  have : (tw n m).filter (fun p => un p.1 = G) = ((lists n m).filter fun F => un F = G) ×ˢ ((lists n m).filter fun F => un F = G) := by
    ext ⟨F, F'⟩
    simp only [tw, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [this, card_product, HC_eq, sq]

/-! ## The cells -/

/-- Two partial Latin squares with the same union come from a family of bijections of cells. -/
theorem twin_profile {k : ℕ} {F F' : Fin k → Perm (Fin n)} (hF : IsPartial F) (hF' : IsPartial F') (hG : colourGraph F = colourGraph F') :
    ∃ (π ρ : Fin n → Perm (Fin k)) (g : Tup (cells π) (cells ρ)), g ∈ GoodM π ρ ∧ (∀ i, rowM g i = F i) ∧ ∀ j, colM g j = F' j := by
  have ex : ∀ v i, ∃ j, F' j v = F i v := fun v i => (colourGraph_apply F' _ _).1 (hG ▸ (colourGraph_apply F _ _).2 ⟨i, rfl⟩)
  choose g hg using ex
  have ginj : ∀ v, Function.Injective (g v) := by
    intro v i i' h
    by_contra hne
    exact hF hne v (by rw [← hg v i, ← hg v i', h])
  let π : Fin n → Perm (Fin k) := fun v => Equiv.ofBijective (g v) (Finite.injective_iff_bijective.1 (ginj v))
  have hπa : ∀ v i, F' (π v i) v = F i v := hg
  have rinj : ∀ y, Function.Injective fun i => π ((F i).symm y) i := by
    intro y i i' h
    dsimp only at h
    have h1 := hπa ((F i).symm y) i
    have h2 := hπa ((F i').symm y) i'
    rw [apply_symm_apply] at h1 h2
    rw [h] at h1
    have h3 : (F i).symm y = (F i').symm y := (F' _).injective (h1.trans h2.symm)
    by_contra hne
    refine hF hne ((F i).symm y) ?_
    rw [apply_symm_apply, h3, apply_symm_apply]
  let ρ : Fin n → Perm (Fin k) := fun y => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (rinj y))
  have hρa : ∀ y i, ρ y i = π ((F i).symm y) i := fun y i => rfl
  let τ : Tup (cells π) (cells ρ) := fun c =>
    { toFun := fun v => ⟨F (ofLex c).1 v.1, mem_cells.2 (by rw [hρa, symm_apply_apply]; exact mem_cells.1 v.2)⟩
      invFun := fun w => ⟨(F (ofLex c).1).symm w.1, mem_cells.2 (by have := mem_cells.1 w.2; rwa [hρa] at this)⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun w => Subtype.ext (by simp) }
  have τa : ∀ c v, (τ c v : Fin n) = F (ofLex c).1 v.1 := fun c v => rfl
  refine ⟨π, ρ, τ, mem_filter.2 ⟨mem_univ _, ?_⟩, fun i => Equiv.ext fun u => rfl, fun j => Equiv.ext fun u => ?_⟩
  · rintro a c hac x y ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
    rw [τa] at e1 e2
    dsimp only at h1 h2 e1 e2
    have h3 : (ofLex a).1 = (ofLex c).1 := by
      by_contra hne
      exact hF hne x (e1.trans e2.symm)
    have h4 : (ofLex a).2 = (ofLex c).2 := by rw [← mem_cells.1 h1, ← mem_cells.1 h2, h3]
    exact hac.ne (ofLex.injective (Prod.ext h3 h4))
  · change F ((π u).symm j) u = F' j u
    rw [← hπa, apply_symm_apply]

theorem rows_ix (P : Fin m → Pr n) (a : Fin m) : rows P (ix a 0) = (P a).1 ∧ rows P (ix a 1) = (P a).2 := by
  have e0 : ∀ ε : Fin 2, (⟨((ix a ε : Fin (2 * m)) : ℕ) / 2, by have := (ix a ε).isLt; omega⟩ : Fin m) = a := fun ε => by
    refine Fin.ext ?_
    have h : ((ix a ε : Fin (2 * m)) : ℕ) = 2 * a + ε := rfl
    have := ε.isLt
    simp only [h]; omega
  have h0 : ((ix a 0 : Fin (2 * m)) : ℕ) % 2 = 0 := by
    have h : ((ix a 0 : Fin (2 * m)) : ℕ) = 2 * a := rfl
    omega
  have h1 : ¬((ix a 1 : Fin (2 * m)) : ℕ) % 2 = 0 := by
    have h : ((ix a 1 : Fin (2 * m)) : ℕ) = 2 * a + 1 := rfl
    omega
  unfold rows
  rw [if_pos h0, if_neg h1, e0, e0]
  exact ⟨rfl, rfl⟩

/-- The families of bijections with Hamiltonian pairs and without common edge. -/
def GH (π ρ : Fin n → Perm (Fin (2 * m))) : Finset (Tup (cells π) (cells ρ)) :=
  univ.filter fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ

theorem tw_le (hn : 2 ≤ n) : (tw n m).card ≤ ∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), (GH π ρ).card := by
  let S : Finset (Σ p : (Fin n → Perm (Fin (2 * m))) × (Fin n → Perm (Fin (2 * m))), Tup (cells p.1) (cells p.2)) := univ.sigma fun p => GH p.1 p.2
  let Ψ : (Σ p : (Fin n → Perm (Fin (2 * m))) × (Fin n → Perm (Fin (2 * m))), Tup (cells p.1) (cells p.2)) → (Fin m → Pr n) × (Fin m → Pr n) :=
    fun z => (fun a => (rowM z.2 (ix a 0), rowM z.2 (ix a 1)), fun a => (colM z.2 (ix a 0), colM z.2 (ix a 1)))
  have sub : tw n m ⊆ S.image Ψ := by
    rintro ⟨P, P'⟩ hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨hP, hP'⟩ := mem_product.1 h1
    dsimp only at h2 hP hP'
    rw [un_rows, un_rows] at h2
    obtain ⟨π, ρ, g, hg, hr, hc⟩ := twin_profile (rows_partial hn hP) (rows_partial hn hP') h2
    refine mem_image.2 ⟨⟨(π, ρ), g⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨fun a => ?_, fun a => ?_⟩, hg⟩⟩, ?_⟩
    · unfold RowH
      rw [hr, hr, (rows_ix P a).1, (rows_ix P a).2]
      exact mem_hp.1 ((mem_lists.1 hP).1 a)
    · unfold ColH
      rw [hc, hc, (rows_ix P' a).1, (rows_ix P' a).2]
      exact mem_hp.1 ((mem_lists.1 hP').1 a)
    · refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
      · change (rowM g (ix a 0), rowM g (ix a 1)) = P a
        rw [hr, hr, (rows_ix P a).1, (rows_ix P a).2]
      · change (colM g (ix a 0), colM g (ix a 1)) = P' a
        rw [hc, hc, (rows_ix P' a).1, (rows_ix P' a).2]
  refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_sigma, ← univ_product_univ, sum_product]

/-! ## The number of the lists -/

theorem lists_succ (n m : ℕ) : ((lists n (m + 1)).card : ℝ) = ∑ P ∈ lists n m, (HP ((un P)ᶜ) : ℝ) := by
  have adm : ∀ {k : ℕ} (P : Fin k → Pr n), P ∈ lists n k ↔ Adm ((Fin.elim0, P) : Pre n 0 k) := by
    intro k P
    rw [mem_lists]
    exact ⟨fun h => ⟨fun i => i.elim0, h, fun i => i.elim0⟩, fun h => h.2.1⟩
  have rmc : ∀ P : Fin m → Pr n, rm ((Fin.elim0, P) : Pre n 0 m) = (un P)ᶜ := by
    intro P
    funext c s
    refine propext ⟨fun h q => ?_, fun h => ⟨fun i => i.elim0, fun i q => h ⟨i, mem_univ _, q⟩⟩⟩
    obtain ⟨i, -, e⟩ := q
    exact h.2 i e
  have c1 : ((lists n (m + 1)).card : ℝ) = ∑ P : Fin (m + 1) → Pr n, if P ∈ lists n (m + 1) then (1 : ℝ) else 0 := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [c1, LatinSeq.sum_snoc]
  have c2 : ∀ (P : Fin m → Pr n) (x : Pr n), (if Fin.snoc (α := fun _ => Pr n) P x ∈ lists n (m + 1) then (1 : ℝ) else 0) =
      if P ∈ lists n m then (if x ∈ hpIn ((un P)ᶜ) then 1 else 0) else 0 := by
    intro P x
    have h : Fin.snoc (α := fun _ => Pr n) P x ∈ lists n (m + 1) ↔ P ∈ lists n m ∧ x ∈ hpIn ((un P)ᶜ) := by rw [adm, adm_snoc, rmc, ← adm]
    by_cases a : P ∈ lists n m <;> by_cases b : x ∈ hpIn ((un P)ᶜ) <;> simp only [h, a, b, and_self, and_false, false_and, if_true, if_false]
  simp only [c2]
  rw [← sum_filter_add_sum_filter_not univ (fun P => P ∈ lists n m), sum_eq_zero (s := univ.filter fun P => ¬P ∈ lists n m), add_zero,
    filter_mem_eq_inter, univ_inter]
  · refine sum_congr rfl fun P hP => ?_
    simp only [if_pos hP]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]; rfl
  · intro P hP
    exact sum_eq_zero fun x _ => if_neg (mem_filter.1 hP).2

/-- `n! (n-1)!`. -/
def Yn (n : ℕ) : ℝ := n.factorial * (n - 1).factorial

theorem Yn_pos (n : ℕ) : 0 < Yn n := by unfold Yn; positivity

/-- The bounds of `AvoidH` up to `2 M` rows, with one error `e`. -/
structure Av (n M : ℕ) (e : ℝ) : Prop where
  h2 : 2 ≤ n
  hM : 2 * M ≤ n
  low : ∀ i < M, ∀ G ∈ regs n (n - 2 * i), Yn n * Real.exp (-(4 * i) - e) ≤ HP G
  up : ∀ i < M, ∀ G ∈ regs n (n - 2 * i), (HP G : ℝ) ≤ Yn n * Real.exp (-(4 * i) + e)

theorem ex_step (y x e : ℝ) (m : ℕ) : y ^ m * Real.exp (-(2 * m * (m - 1)) + m * e) * (y * Real.exp (-(4 * m) + e)) =
    y ^ (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) + ((m + 1 : ℕ) : ℝ) * e) := by
  have : Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) + ((m + 1 : ℕ) : ℝ) * e) =
      Real.exp (-(2 * m * (m - 1)) + m * e) * Real.exp (-(4 * m) + e) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [this, pow_succ]; ring

theorem low_lists {M : ℕ} {e : ℝ} (H : Av n M e) : ∀ m ≤ M, Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) ≤ (lists n m).card := by
  intro m
  induction m with
  | zero =>
    intro _
    have : lists n 0 = univ := by
      ext P; simp only [mem_lists, mem_univ, iff_true]
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [this]; simp
  | succ m ih =>
    intro hm
    rw [lists_succ, ← ex_step _ 0]
    have y0 := Yn_pos n
    calc _ ≤ (lists n m).card * (Yn n * Real.exp (-(4 * m) + -e)) := mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = ∑ P ∈ lists n m, Yn n * Real.exp (-(4 * m) + -e) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun P hP => by
          have := H.low m (by omega) _ (compl_mem_regs (un_mem H.h2 hP))
          rwa [sub_eq_add_neg] at this

/-- `N_{2m} y_2 y_4 ⋯ y_{2m}`. -/
def Xm (n m : ℕ) : ℝ := (regs n (2 * m)).card * Ph n m

theorem Xm_succ (hm : 2 * (m + 1) ≤ n) : Xm n (m + 1) = Xm n m * hbar n (n - 2 * m) := by
  have h := hbar_step (n := n) (j := 2 * (m + 1)) (by omega) hm
  rw [show n + 2 - 2 * (m + 1) = n - 2 * m by omega, show 2 * (m + 1) - 2 = 2 * m by omega] at h
  unfold Xm Ph
  rw [prod_Icc_succ_top (by omega)]
  linear_combination (∏ i ∈ Icc 1 m, hbar n (2 * i)) * h

theorem Xm_zero (hn : 2 ≤ n) : Xm n 0 = 1 := by
  unfold Xm Ph
  rw [LatinSeq.Counting.card_regs_compl (by omega), Nat.mul_zero, Nat.sub_zero, LatinSeq.Lower.regs_top]; simp

theorem X_bounds {M : ℕ} {e : ℝ} (H : Av n M e) : ∀ m ≤ M, Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) ≤ Xm n m ∧
    Xm n m ≤ Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * e) := by
  intro m
  induction m with
  | zero => intro _; rw [Xm_zero H.h2]; simp
  | succ m ih =>
    intro hm
    have hM := H.hM
    obtain ⟨i1, i2⟩ := ih (by omega)
    have y0 := Yn_pos n
    have N0 := regs_card_pos (n := n) (j := n - 2 * m) (by omega)
    have b1 : Yn n * Real.exp (-(4 * m) + -e) ≤ hbar n (n - 2 * m) := by
      unfold hbar Emu
      rw [le_div_iff₀ N0, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun G hG => by have := H.low m (by omega) G hG; rwa [sub_eq_add_neg] at this
    have b2 : hbar n (n - 2 * m) ≤ Yn n * Real.exp (-(4 * m) + e) := by
      unfold hbar Emu
      rw [div_le_iff₀ N0]
      refine (sum_le_sum fun G hG => H.up m (by omega) G hG).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [Xm_succ (by omega), ← ex_step _ 0, ← ex_step _ 0]
    have x0 : 0 ≤ Yn n ^ m * Real.exp (-(2 * m * (m - 1)) + m * (-e)) := by positivity
    exact ⟨mul_le_mul i1 b1 (by positivity) (x0.trans i1), mul_le_mul i2 b2 (le_trans (by positivity) b1) (by positivity)⟩

end

end HamBip.Block
