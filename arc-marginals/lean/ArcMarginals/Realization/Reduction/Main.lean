module

public import ArcMarginals.Realization.Reduction.Blocks
public import ArcMarginals.Realization.Reduction.Loops
public import ArcMarginals.Realization.Couplings.Corollaries
public import ArcMarginals.Realization.SlicingEstimates.Main

@[expose] public section

/-!
# Reduction to one cyclic class
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Reduction

open Finset Filter Topology Function

/-! ## Monotonicity in the error term -/

lemma sectorLaw_mono {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]
    {D ε ε' L : ℝ} {n : ℕ} {V : ρ → χ → ℝ} {ν : (ρ ≃ χ) → ℝ} (V0 : ∀ u v, 0 ≤ V u v) (h : ε ≤ ε')
    (s : SectorLaw D ε L n V ν) : SectorLaw D ε' L n V ν :=
  { nonneg := s.nonneg
    sum_one := s.sum_one
    supp := s.supp
    marginal := fun u v => (s.marginal u v).trans (mul_le_mul_of_nonneg_right h (V0 u v))
    density := fun g => (s.density g).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
      (prod_nonneg fun _ _ => V0 _ _))
    conc := s.conc }

lemma approxLaw_mono {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {C C' ε ε' : ℝ} {W : V → V → ℝ}
    {cls : V → ZMod r} {π : Equiv.Perm V → ℝ} (W0 : ∀ u v, 0 ≤ W u v) (hC : C ≤ C') (h : ε ≤ ε')
    (s : ApproxLaw C ε W cls π) : ApproxLaw C' ε' W cls π :=
  { law := s.law
    thin := fun σ hσ i f g => (s.thin σ hσ i f g).trans (mul_le_mul_of_nonneg_right hC
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (W0 _ _) (sq_nonneg _)))
    marginal := fun x y => (s.marginal x y).trans (mul_le_mul_of_nonneg_right h (W0 x y))
    density := fun σ => (s.density σ).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
        linarith))
      (prod_nonneg fun _ _ => W0 _ _)) }

/-! ## Finite laws -/

lemma prob_mono {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ν ω) {E F : Ω → Prop}
    (h : ∀ ω, E ω → F ω) : prob ν E ≤ prob ν F := by
  unfold prob
  refine sum_le_sum fun ω _ => ?_
  by_cases c : E ω
  · rw [if_pos c, if_pos (h ω c)]
  · rw [if_neg c]; split_ifs; exacts [h0 ω, le_rfl]

lemma prob_nonneg' {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ν ω) (E : Ω → Prop) :
    0 ≤ prob ν E :=
  sum_nonneg fun ω _ => by split_ifs; exacts [h0 ω, le_rfl]

lemma prob_add_not {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (E : Ω → Prop) :
    prob ν E + prob ν (fun ω => ¬ E ω) = ∑ ω, ν ω := by
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by by_cases c : E ω <;> simp [c]

lemma prob_le_and_add {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ν ω) (E G : Ω → Prop) :
    prob ν E ≤ prob ν (fun ω => G ω ∧ E ω) + prob ν (fun ω => ¬ G ω) := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := h0 ω
  by_cases c : E ω <;> by_cases d : G ω <;> simp [c, d, this]

lemma prob_union {Ω κ : Type} [Fintype Ω] [Fintype κ] (ν : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ν ω)
    (E : κ → Ω → Prop) (F G : Ω → Prop) (h : ∀ ω, G ω → (∃ i, E i ω) ∨ F ω) :
    prob ν G ≤ ∑ i, prob ν (E i) + prob ν F := by
  classical
  unfold prob
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have nn : ∀ i, 0 ≤ if E i ω then ν ω else 0 := fun i => by split_ifs; exacts [h0 ω, le_rfl]
  have nnF : 0 ≤ if F ω then ν ω else 0 := by split_ifs; exacts [h0 ω, le_rfl]
  by_cases c : G ω
  · rw [if_pos c]
    rcases h ω c with ⟨i, hi⟩ | hF
    · have := single_le_sum (f := fun i => if E i ω then ν ω else 0) (fun i _ => nn i) (mem_univ i)
      rw [if_pos hi] at this
      linarith
    · rw [if_pos hF]
      linarith [sum_nonneg (s := univ) fun i _ => nn i]
  · rw [if_neg c]
    linarith [sum_nonneg (s := univ) fun i _ => nn i]

/-! ## Several classes -/

set_option maxHeartbeats 4000000 in
theorem many_classes {a B D C1 C₀ εs ε1 ε L : ℝ} {nn : ℕ → ℕ} {n J : ℕ}
    (ha : 0 < a) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hC20 : 20 ≤ C₀) (hC1 : 2 * C1 ≤ C₀)
    (es0 : 0 ≤ εs) (es1 : εs ≤ 1) (e10 : 0 ≤ ε1) (e11 : ε1 ≤ 1)
    (hε : εs + 2 * ε1 + 44 * (n : ℝ) ^ (-a) + 3 / n ≤ ε)
    (hn : 3 ≤ n) (hnD : 2 * D + 1 ≤ n) (hna2 : 2 ≤ (n : ℝ) ^ (a / 2)) (hna : (n : ℝ) ^ (-a) ≤ 1 / 60)
    (hnn0 : nn 0 ≤ n) (hnn1 : nn 1 ≤ n) (hnnJ : nn ⌈(D + 1) * J⌉₊ ≤ n) (h4 : 4 ^ (J + 1) ≤ n)
    (hJ : L + B + 1 ≤ a * J)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (W : V → V → ℝ) (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (cls : V → ZMod r) (hW : Admissible a B D nn n W r cls)
    (sectors : ∀ (ρ χ : Type) [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (S : ρ → χ → ℝ),
      SectorData a B D 1 nn n S → ∃ ν, SectorLaw D εs L n S ν)
    (one : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (W' : V' → V' → ℝ) (cls' : V' → ZMod 1),
      Admissible (a / 2) (B + 1) (D + 1) nn n W' 1 cls' → ∃ π, ApproxLaw C1 ε1 W' cls' π) :
    ∃ π, ApproxLaw C₀ ε W cls π := by
  classical
  haveI : Fact (1 < r) := ⟨hr⟩
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have na0 : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg hn0.le _
  have hcard : ∀ i j : ZMod r, Fintype.card (Cl cls i) = Fintype.card (Cl cls j) := card_cl hW
  set m := Fintype.card (Cl cls (0 : ZMod r)) with hm
  have hnm : n ≤ m := card_large hW hn ha hnn1 0
  have hN : Fintype.card V = r * m := card_total hW 0
  have W0' : ∀ x y, 0 ≤ W x y := hW.bisto.nonneg
  have msize : (m : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
    have h := (bl_data hW (by omega) 0 (0 + 1) rfl).size
    rw [← hm] at h
    have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    calc (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log m0).symm
      _ ≤ _ := Real.exp_le_exp.2 h
  -- the laws of the matchings
  have hν : ∀ i j : ZMod r, j = i + 1 → ∃ ν, SectorLaw D εs L n (Bl cls W i j) ν := fun i j hij =>
    sectors _ _ _ (bl_data hW (by omega) i j hij)
  choose ν hν using fun i : Idx r => hν i.1 (i.1 + 1) rfl
  set ρ : Matchings cls → ℝ := fun h => ∏ i, ν i (h i) with hρ
  have ρ0 : ∀ h, 0 ≤ ρ h := fun h => prod_nonneg fun i _ => (hν i).nonneg _
  have ρ1 : ∑ h, ρ h = 1 := sum_prod_law ν fun i => (hν i).sum_one
  have split := prob_prod_split ν fun i => (hν i).sum_one
  -- the events
  set β : ℝ := Real.exp (-(n : ℝ) ^ (D + 2)) with hβ
  set Thn : (i : Idx r) → (Cl cls i.1 ≃ Cl cls (i.1 + 1)) → Prop := fun i g =>
    ∀ (f : Cl cls i.1 → ℝ) (f' : Cl cls (i.1 + 1) → ℝ),
      ∑ u, (f u - f' (g u)) ^ 2 ≤ 20 * QW (Bl cls W i.1 (i.1 + 1)) f f' with hThn
  set Light : Matchings cls → Prop := fun h =>
    ∀ (f : Cl cls (0 : ZMod r) → ℝ) (g : Cl cls (1 : ZMod r) → ℝ),
      ∑ x, W x.1 ((tau hcard h).symm x).1 * (f x - g ((tau hcard h).symm x)) ^ 2
        ≤ 20 * (n : ℝ) ^ (-a) * QW (Bl cls W 0 1) f g with hLight
  set Good : Matchings cls → Prop := fun h => (∀ i, Thn i (h i)) ∧ Light h with hGood
  have h01 : (1 : ZMod r) = 0 + 1 := (zero_add 1).symm
  have thin_fail : ∀ i : Idx r, prob ρ (fun h => ¬ Thn i (h i)) ≤ β := by
    intro i
    have hbl := bl_data hW (by omega) i.1 (i.1 + 1) rfl
    have key : prob (ν i) (fun g => ¬ Thn i g) ≤ β := by
      have h := energy_fail (bl_bisto hW i.1 (i.1 + 1) rfl) (J := J) hD0 hbl.gap hbl.dispersed
        (by rw [hcard i.1 0]; exact msize) (hcard _ _) (by omega) hnnJ h4 hJ (hν i)
        (fun u _ => u) (fun _ v => v) (fun _ _ => 1) (κ := 1) one_pos (fun _ _ => zero_le_one)
        (fun _ _ => le_rfl) (fun F _ => by simp only [one_mul]; exact le_rfl)
        (fun g => ⟨injective_id, g.injective⟩)
      refine le_trans (prob_mono _ (hν i).nonneg ?_) h
      intro g hg c
      refine hg fun f f' => ?_
      have := c f f'
      simpa only [one_mul, mul_one] using this
    change prob (fun h : Matchings cls => ∏ i : Idx r, ν i (h i)) _ ≤ β
    rw [split i]
    refine le_trans (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq ?_) key) (ρ0 h)) ?_
    · simp only [update_self]
    · rw [← sum_mul, ρ1, one_mul]
  -- the last matching
  have h10 : (-1 : ZMod r) ≠ 0 := neg_ne_zero.2 one_ne_zero
  set last : Idx r := ⟨-1, h10⟩ with hlast
  have hr2 : r - 2 < r := by omega
  have hcast : ((r - 2 : ℕ) : ZMod r) + 1 = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have : ((r - 2 + 1 + 1 : ℕ) : ZMod r) = 0 := by
      rw [show r - 2 + 1 + 1 = r by omega]; exact ZMod.natCast_self r
    push_cast at this; exact this
  set σ : Matchings cls → (Cl cls (1 : ZMod r) ≃ Cl cls (-1 : ZMod r)) := fun h =>
    comp hcard h (r - 2) hr2 (-1) hcast with hσ
  set κc : Cl cls ((-1 : ZMod r) + 1) ≃ Cl cls (0 : ZMod r) :=
    Equiv.subtypeEquivRight (fun y => by rw [neg_add_cancel]) with hκ
  have κv : ∀ z, (κc z).1 = z.1 := fun z => rfl
  have tau_eq : ∀ h y, tau hcard h y = κc (h last (σ h y)) := by
    intro h y
    refine Subtype.ext ?_
    rw [κv]
    change (step h)^[r - 1] y.1 = _
    rw [show r - 1 = r - 2 + 1 by omega, iterate_succ_apply']
    exact step_eq h last (σ h y)
  have σdep : ∀ h (a' : Cl cls last.1 ≃ Cl cls (last.1 + 1)), σ (update h last a') = σ h := by
    intro h a'
    refine Equiv.ext fun y => Subtype.ext ?_
    change (step (update h last a'))^[r - 2] y.1 = (step h)^[r - 2] y.1
    have : ∀ k ≤ r - 2, (step (update h last a'))^[k] y.1 = (step h)^[k] y.1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
        have h1 := cls_iter h y k (by omega)
        have h2 : cls ((step h)^[k] y.1) ≠ 0 := by rw [h1]; exact natCast_succ_ne k (by omega)
        have h3 : cls ((step h)^[k] y.1) ≠ -1 := by
          rw [h1]
          intro c
          have : ((k + 1 + 1 : ℕ) : ZMod r) = 0 := by
            push_cast; rw [c]; ring
          rw [ZMod.natCast_eq_zero_iff] at this
          exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
        rw [step_eq (update h last a') ⟨_, h2⟩ ⟨_, rfl⟩, step_eq h ⟨_, h2⟩ ⟨_, rfl⟩,
          update_of_ne (fun c => h3 (congrArg Subtype.val c))]
    exact this _ le_rfl
  -- the loops are light
  have hbl1 := bl_data hW (by omega) (-1 : ZMod r) (-1 + 1) rfl
  have hbl0 := bl_data hW (by omega) (0 : ZMod r) 1 h01
  have entry : ∀ x y, W x y ≤ (n : ℝ) ^ (-a) := entry_le hW hnn0
  have light_fail : prob ρ (fun h => ¬ Light h) ≤ β := by
    change prob (fun h : Matchings cls => ∏ i : Idx r, ν i (h i)) _ ≤ β
    rw [split last]
    refine le_trans (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (?_ : _ ≤ β) (ρ0 h)) ?_
    swap
    · rw [← sum_mul, ρ1, one_mul]
    have na1 : (0 : ℝ) < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hn0 _
    have hE := energy_fail (bl_bisto hW 0 1 h01) (J := J) hD0 hbl0.gap hbl0.dispersed msize (hcard _ _)
      (by omega) hnnJ h4 hJ (V := Bl cls W (-1) (-1 + 1)) (ν := ν last) (hν last)
      (fun _ v => κc v) (fun u _ => (σ h).symm u) (fun u v => W (κc v).1 ((σ h).symm u).1)
      (κ := (n : ℝ) ^ (-a)) na1 (fun _ _ => W0' _ _) (fun _ _ => entry _ _)
      (fun F hF => by
        have h1 : ∀ u v, Bl cls W (-1) (-1 + 1) u v * (W (κc v).1 ((σ h).symm u).1 * F (κc v) ((σ h).symm u))
            ≤ (n : ℝ) ^ (-a) * (W (κc v).1 ((σ h).symm u).1 * F (κc v) ((σ h).symm u)) := fun u v =>
          mul_le_mul_of_nonneg_right (entry _ _) (mul_nonneg (W0' _ _) (hF _ _))
        refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v).trans (le_of_eq ?_)
        simp only [← mul_sum]
        congr 1
        calc ∑ u, ∑ v, W (κc v).1 ((σ h).symm u).1 * F (κc v) ((σ h).symm u)
            = ∑ u, ∑ x, W x.1 ((σ h).symm u).1 * F x ((σ h).symm u) := sum_congr rfl fun u _ =>
              Equiv.sum_comp κc (fun x => W x.1 ((σ h).symm u).1 * F x ((σ h).symm u))
          _ = ∑ y, ∑ x, W x.1 y.1 * F x y :=
              Equiv.sum_comp (σ h).symm (fun y => ∑ x, W x.1 y.1 * F x y)
          _ = ∑ x, ∑ y, Bl cls W 0 1 x y * F x y := by rw [sum_comm]; rfl)
      (fun g => ⟨κc.injective.comp g.injective, (σ h).symm.injective⟩)
    refine le_trans (prob_mono _ (hν last).nonneg ?_) hE
    intro a' ha' c
    refine ha' fun f g => ?_
    have h1 := c f g
    set φ : Cl cls (-1 : ZMod r) ≃ Cl cls (0 : ZMod r) := a'.trans κc with hφ
    have ex : ∀ x, (tau hcard (update h last a')).symm x = (σ h).symm (φ.symm x) := by
      intro x
      rw [Equiv.symm_apply_eq, tau_eq, σdep, update_self, Equiv.apply_symm_apply]
      exact (φ.apply_symm_apply x).symm
    simp only [ex]
    rw [← Equiv.sum_comp φ]
    simp only [Equiv.symm_apply_apply]
    exact h1
  have bad : prob ρ (fun h => ¬ Good h) ≤ (r : ℝ) * β := by
    refine (prob_union ρ ρ0 (fun (i : Idx r) h => ¬ Thn i (h i)) (fun h => ¬ Light h) _ fun h hg => ?_).trans ?_
    · by_cases c : ∀ i, Thn i (h i)
      · exact Or.inr fun l => hg ⟨c, l⟩
      · exact Or.inl (not_forall.1 c)
    have hIdx : Fintype.card (Idx r) = r - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
    have h1 : ∑ i : Idx r, prob ρ (fun h => ¬ Thn i (h i)) ≤ ((r - 1 : ℕ) : ℝ) * β := by
      refine (sum_le_sum fun i _ => thin_fail i).trans_eq ?_
      rw [sum_const, card_univ, hIdx, nsmul_eq_mul]
    have h2 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h2] at h1
    linarith
  have rβ : (r : ℝ) * β ≤ (n : ℝ) ^ (-(D + 1)) := by
    have h1 : (r : ℝ) * β ≤ (n : ℝ) ^ D * β := mul_le_mul_of_nonneg_right hW.r_le (Real.exp_pos _).le
    refine h1.trans ?_
    rw [Real.rpow_neg hn0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn0 _), mul_right_comm,
      ← Real.rpow_add hn0, hβ, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    rw [Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.2 ?_
    have l1 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ (D + 2) := by
      rw [← sq, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
    have h3 := mul_le_mul l1 (show D + (D + 1) ≤ n by linarith) (by linarith) hn0.le
    linarith
  set Z := prob ρ Good with hZ
  have Zbad : 1 - (r : ℝ) * β ≤ Z := by
    have := prob_add_not ρ Good
    rw [ρ1] at this
    linarith
  have small : (r : ℝ) * β ≤ 1 / n := by
    refine rβ.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have inv3 : (1 : ℝ) / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hnR
  have Zhalf : 1 / 2 ≤ Z := by linarith
  have Zpos : 0 < Z := by linarith
  -- the reduced problems
  set θ : ℝ := 20 * (n : ℝ) ^ (-a) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 / 3 := by rw [hθ]; linarith
  have red : ∀ h, ∃ (W' : Cl cls (0 : ZMod r) → Cl cls (1 : ZMod r) → ℝ)
      (πr : Equiv.Perm (Cl cls (0 : ZMod r)) → ℝ) (η : ℝ), Good h →
      (0 ≤ η ∧ η ≤ 2 * θ ∧ η ≤ 1 / 2) ∧
      (∀ x, W' x ((tau hcard h).symm x) = 0) ∧
      (∀ x y, y ≠ (tau hcard h).symm x → (1 - η) * W x.1 y.1 ≤ W' x y ∧ W' x y ≤ (1 + η) * W x.1 y.1) ∧
      (∀ x y, 0 ≤ W' x y) ∧
      ApproxLaw C1 ε1 (fun x z => W' x ((tau hcard h).symm z)) (fun _ => (0 : ZMod 1)) πr := by
    intro h
    by_cases hg : Good h
    swap
    · exact ⟨0, 0, 0, fun c => absurd c hg⟩
    obtain ⟨W', hW', loop, η, η0, η2, η1, close⟩ := remove_loops (bl_bisto hW 0 1 h01) (tau hcard h).symm
      θ0 θ1 hg.2
    have hadm := reduced_admissible (a := a) (B := B) (D := D) (nn := nn) (n := n) (tau hcard h).symm
      (bl_bisto hW 0 1 h01) hW' loop η0 η1 θ0 θ1 close hg.2 hn hna2 hD0
      (by
        have := hbl0.size
        exact this)
      hbl0.gap (fun x y hxy => hW.floor _ _ hxy)
      (fun C hC S T hS hT => by
        have := hbl0.dispersed.localNorm C hC S T hS hT
        rwa [one_mul] at this)
    obtain ⟨πr, hπ⟩ := one _ _ _ hadm
    exact ⟨W', πr, η, fun _ => ⟨⟨η0, η2, η1⟩, loop, close, hW'.nonneg, hπ⟩⟩
  choose W' πr η red using red
  -- the joint law
  set Φ : Matchings cls × Equiv.Perm (Cl cls (0 : ZMod r)) → Equiv.Perm V := fun p =>
    glue (tau hcard p.1).symm p.1 p.2 with hΦ
  set Jt : Matchings cls × Equiv.Perm (Cl cls (0 : ZMod r)) → ℝ := fun p =>
    if Good p.1 then ρ p.1 / Z * πr p.1 p.2 else 0 with hJt
  have J0 : ∀ p, 0 ≤ Jt p := by
    intro p
    simp only [hJt]
    split_ifs with c
    · exact mul_nonneg (div_nonneg (ρ0 _) Zpos.le) ((red p.1 c).2.2.2.2.law.nonneg _)
    · exact le_rfl
  set π : Equiv.Perm V → ℝ := fun s => prob Jt (fun p => Φ p = s) with hπ
  have push : ∀ E : Equiv.Perm V → Prop, prob π E = prob Jt (fun p => E (Φ p)) := by
    intro E
    have h1 : ∀ s, (if E s then π s else 0) = ∑ p, if Φ p = s then (if E (Φ p) then Jt p else 0) else 0 := by
      intro s
      simp only [hπ, prob]
      by_cases c : E s
      · rw [if_pos c]
        refine sum_congr rfl fun p _ => ?_
        by_cases d : Φ p = s
        · rw [if_pos d, if_pos d, if_pos (d ▸ c)]
        · rw [if_neg d, if_neg d]
      · rw [if_neg c]
        refine (sum_eq_zero fun p _ => ?_).symm
        by_cases d : Φ p = s
        · rw [if_pos d, if_neg (d ▸ c)]
        · rw [if_neg d]
    unfold prob
    change ∑ s, (if E s then π s else 0) = _
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  have joint : ∀ E : Matchings cls × Equiv.Perm (Cl cls (0 : ZMod r)) → Prop, prob Jt E =
      ∑ h, if Good h then ρ h / Z * prob (πr h) (fun s => E (h, s)) else 0 := by
    intro E
    unfold prob
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => ?_
    by_cases c : Good h
    · rw [if_pos c, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [hJt, if_pos c]
      split_ifs <;> simp
    · rw [if_neg c]
      refine sum_eq_zero fun s _ => ?_
      simp only [hJt, if_neg c, ite_self]
  have goodsum : ∑ h, (if Good h then ρ h / Z else 0) = 1 := by
    have : ∀ h, (if Good h then ρ h / Z else 0) = (if Good h then ρ h else 0) / Z := fun h => by
      split_ifs <;> simp
    simp only [this]
    rw [← sum_div]
    have e : (∑ h, if Good h then ρ h else 0) = Z := by
      rw [hZ]; unfold prob; exact sum_congr rfl fun h _ => by split_ifs <;> rfl
    rw [e, div_self Zpos.ne']
  have πtot : ∑ s, π s = 1 := by
    have h1 := push (fun _ => True)
    rw [joint] at h1
    have h2 : prob π (fun _ => True) = ∑ s, π s := by simp [prob]
    rw [h2] at h1
    rw [h1, ← goodsum]
    refine sum_congr rfl fun h _ => ?_
    by_cases c : Good h
    · have : prob (πr h) (fun _ => True) = 1 := by
        rw [← (red h c).2.2.2.2.law.sum_one]; simp [prob]
      rw [if_pos c, if_pos c, this, mul_one]
    · rw [if_neg c, if_neg c]
  have exJ : ∀ s, π s ≠ 0 → ∃ p, Φ p = s ∧ Jt p ≠ 0 := by
    intro s hs
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hs
    by_cases c : Φ p = s
    · rw [if_pos c] at hp; exact ⟨p, c, hp⟩
    · rw [if_neg c] at hp; exact absurd rfl hp
  have ofJ : ∀ p, Jt p ≠ 0 → Good p.1 ∧ ρ p.1 ≠ 0 ∧ πr p.1 p.2 ≠ 0 := by
    intro p hp
    by_cases c : Good p.1
    · simp only [hJt, if_pos c] at hp
      refine ⟨c, fun h0 => hp ?_, fun h0 => hp ?_⟩
      · rw [h0, zero_div, zero_mul]
      · rw [h0, mul_zero]
    · simp only [hJt, if_neg c] at hp; exact absurd rfl hp
  have νne : ∀ h : Matchings cls, ρ h ≠ 0 → ∀ i, ν i (h i) ≠ 0 := fun h hh i c =>
    hh (prod_eq_zero (mem_univ i) c)
  have supp : ∀ s, π s ≠ 0 → IsCircuit s ∧ OnSupport W s := by
    intro s hs
    obtain ⟨⟨h, Ht⟩, rfl, hp⟩ := exJ s hs
    obtain ⟨hg, hρh, hπr⟩ := ofJ _ hp
    obtain ⟨⟨η0, -, -⟩, loop, close, W'0, law⟩ := red h hg
    have hc := law.law.supp Ht hπr
    refine ⟨glue_circuit hcard h Ht hc.1, fun x => ?_⟩
    change W x (glue (tau hcard h).symm h Ht x) ≠ 0
    by_cases hx : cls x = 0
    · have e1 := glue_zero (tau hcard h).symm h Ht ⟨x, hx⟩
      rw [e1]
      intro h0
      have h1 := hc.2 ⟨x, hx⟩
      apply h1
      have h2 : (tau hcard h).symm (Ht ⟨x, hx⟩) ≠ (tau hcard h).symm ⟨x, hx⟩ :=
        fun c => h1 (by
          change W' h ⟨x, hx⟩ ((tau hcard h).symm (Ht ⟨x, hx⟩)) = 0
          rw [c]; exact loop _)
      have h3 := (close _ _ h2).2
      rw [h0, mul_zero] at h3
      exact le_antisymm h3 (W'0 _ _)
    · have e1 := glue_other (tau hcard h).symm h Ht ⟨cls x, hx⟩ ⟨x, rfl⟩
      rw [e1]
      exact (hν ⟨cls x, hx⟩).supp _ (νne h hρh _) ⟨x, rfl⟩
  refine ⟨π, ⟨⟨fun s => prob_nonneg' Jt J0 _, πtot, supp⟩, fun s hs i f g => ?_, fun x y => ?_,
    fun s => ?_⟩⟩
  · -- thinness
    obtain ⟨⟨h, Ht⟩, rfl, hp⟩ := exJ s hs
    obtain ⟨hg, hρh, hπr⟩ := ofJ _ hp
    obtain ⟨⟨η0, η2, η1⟩, loop, close, W'0, law⟩ := red h hg
    have Q0 : 0 ≤ ∑ x ∈ classOf cls i, ∑ y, W x y * (f x - g y) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (W0' _ _) (sq_nonneg _)
    have QWeq : ∀ j : ZMod r, j = i + 1 →
        QW (Bl cls W i j) (fun u => f u.1) (fun v => g v.1)
          = ∑ x ∈ classOf cls i, ∑ y, W x y * (f x - g y) ^ 2 := by
      intro j hj
      rw [← sum_cl i (fun x => ∑ y, W x y * (f x - g y) ^ 2)]
      refine sum_congr rfl fun u _ => ?_
      refine sum_cl_supp j (fun y => W u.1 y * (f u.1 - g y) ^ 2) fun y hy => ?_
      rw [hW.step _ _ (left_ne_zero_of_mul hy), u.2, hj]
    rw [← sum_cl i (fun x => (f x - g (Φ (h, Ht) x)) ^ 2)]
    by_cases hi : i = 0
    swap
    · have h1 := hg.1 ⟨i, hi⟩ (fun u => f u.1) (fun v => g v.1)
      rw [QWeq (i + 1) rfl] at h1
      have h2 : ∑ u : Cl cls i, (f u.1 - g (Φ (h, Ht) u.1)) ^ 2
          = ∑ u : Cl cls i, (f u.1 - g (h ⟨i, hi⟩ u).1) ^ 2 :=
        sum_congr rfl fun u _ => by
          rw [show Φ (h, Ht) u.1 = (h ⟨i, hi⟩ u).1 from glue_other (tau hcard h).symm h Ht ⟨i, hi⟩ u]
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_right hC20 Q0)
    subst hi
    have h1 := law.thin Ht hπr 0 (fun u => f u.1) (fun z => g ((tau hcard h).symm z).1)
    have cl1 : classOf (fun _ : Cl cls (0 : ZMod r) => (0 : ZMod 1)) 0 = univ :=
      filter_true_of_mem fun _ _ => rfl
    rw [cl1] at h1
    have h2 : ∑ u : Cl cls (0 : ZMod r), (f u.1 - g (Φ (h, Ht) u.1)) ^ 2
        = ∑ u : Cl cls (0 : ZMod r), (f u.1 - g ((tau hcard h).symm (Ht u)).1) ^ 2 :=
      sum_congr rfl fun u _ => by
        rw [show Φ (h, Ht) u.1 = ((tau hcard h).symm (Ht u)).1 from glue_zero (tau hcard h).symm h Ht u]
    rw [h2]
    have h3 : ∑ x : Cl cls (0 : ZMod r), ∑ z, W' h x ((tau hcard h).symm z) *
          (f x.1 - g ((tau hcard h).symm z).1) ^ 2
        ≤ (1 + η h) * QW (Bl cls W 0 1) (fun u => f u.1) (fun v => g v.1) := by
      unfold QW
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [Equiv.sum_comp (tau hcard h).symm (fun y => W' h x y * (f x.1 - g y.1) ^ 2), mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases eq_or_ne y ((tau hcard h).symm x) with c | c
      · rw [c, loop]; exact mul_nonneg (by linarith) (W0' _ _)
      · exact (close x y c).2
    rw [QWeq 1 h01] at h3
    set Q := ∑ x ∈ classOf cls (0 : ZMod r), ∑ y, W x y * (f x - g y) ^ 2 with hQ
    set S := ∑ x : Cl cls (0 : ZMod r), ∑ z, W' h x ((tau hcard h).symm z) *
      (f x.1 - g ((tau hcard h).symm z).1) ^ 2 with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (W'0 _ _) (sq_nonneg _)
    refine h1.trans ?_
    rcases le_total C1 0 with c | c
    · exact (mul_nonpos_of_nonpos_of_nonneg c S0).trans (mul_nonneg (by linarith) Q0)
    · have h4' : (1 + η h) * Q ≤ 2 * Q := mul_le_mul_of_nonneg_right (by linarith) Q0
      refine (mul_le_mul_of_nonneg_left (h3.trans h4') c).trans ?_
      rw [← mul_assoc, mul_comm C1 2]
      exact mul_le_mul_of_nonneg_right hC1 Q0
  · -- marginals
    have ε0 : 0 ≤ ε := by
      have : (0 : ℝ) ≤ 3 / n := by positivity
      linarith
    have m0 : marg π x y = prob Jt (fun p => Φ p x = y) := push (fun s => s x = y)
    by_cases hxy : W x y = 0
    · have : marg π x y = 0 := by
        refine sum_eq_zero fun s _ => ?_
        split_ifs with c
        swap
        · rfl
        by_contra hs
        exact (supp s hs).2 x (by rw [c]; exact hxy)
      rw [this, hxy, sub_zero, abs_zero, mul_zero]
    have hW0 : 0 < W x y := lt_of_le_of_ne (W0' _ _) (Ne.symm hxy)
    have hcy := hW.step _ _ hxy
    rw [m0, joint]
    have key : |(∑ h, if Good h then ρ h / Z * prob (πr h) (fun s => Φ (h, s) x = y) else 0) - W x y|
        ≤ (εs + 2 * ε1 + 44 * (n : ℝ) ^ (-a) + 3 / n) * W x y := by
      have e3 : (0 : ℝ) ≤ 3 / n := by positivity
      by_cases hx : cls x = 0
      swap
      · set i : Idx r := ⟨cls x, hx⟩ with hi
        set u : Cl cls i.1 := ⟨x, rfl⟩ with hu
        set v : Cl cls (i.1 + 1) := ⟨y, hcy⟩ with hv
        have ev : ∀ h : Matchings cls, ∀ s, (Φ (h, s) x = y) = (h i u = v) := by
          intro h s
          rw [show Φ (h, s) x = (h i u).1 from glue_other (tau hcard h).symm h s i u]
          exact propext ⟨fun c => Subtype.ext c, fun c => congrArg Subtype.val c⟩
        have S : (∑ h, if Good h then ρ h / Z * prob (πr h) (fun s => Φ (h, s) x = y) else 0)
            = prob ρ (fun h => Good h ∧ h i u = v) / Z := by
          unfold prob
          rw [sum_div]
          refine sum_congr rfl fun h _ => ?_
          by_cases c : Good h
          · rw [if_pos c]
            have tot : prob (πr h) (fun _ => True) = 1 := by
              rw [← (red h c).2.2.2.2.law.sum_one]; simp [prob]
            by_cases d : h i u = v
            · have e : (fun s => Φ (h, s) x = y) = fun _ => True := funext fun s => by
                rw [ev h s]; exact eq_true d
              change ρ h / Z * prob (πr h) (fun s => Φ (h, s) x = y) = _
              rw [e, tot, if_pos ⟨c, d⟩, mul_one]
            · have e : (fun s => Φ (h, s) x = y) = fun _ => False := funext fun s => by
                rw [ev h s]; exact eq_false d
              have zero : prob (πr h) (fun _ => False) = 0 := by simp [prob]
              change ρ h / Z * prob (πr h) (fun s => Φ (h, s) x = y) = _
              rw [e, zero, if_neg (fun f => d f.2), mul_zero, zero_div]
          · rw [if_neg c, if_neg (fun e => c e.1), zero_div]
        have P0 : prob ρ (fun h => h i u = v) = prob (ν i) (fun g => g u = v) := by
          change prob (fun h : Matchings cls => ∏ i : Idx r, ν i (h i)) _ = _
          rw [split i]
          simp only [update_self]
          rw [← sum_mul]
          change (∑ h, ρ h) * _ = _
          rw [ρ1, one_mul]
        have mg := (hν i).marginal u v
        rw [← P0] at mg
        change |_ - W x y| ≤ εs * W x y at mg
        set P := prob ρ (fun h => h i u = v) with hP
        set P' := prob ρ (fun h => Good h ∧ h i u = v) with hP'
        have le1 : P' ≤ P := prob_mono ρ ρ0 fun h c => c.2
        have le2 : P ≤ P' + (r : ℝ) * β := (prob_le_and_add ρ ρ0 _ Good).trans (add_le_add_right bad _)
        have P'0 : 0 ≤ P' := prob_nonneg' ρ ρ0 _
        have Z1 : Z ≤ 1 := by
          have h1 := prob_add_not ρ Good
          rw [ρ1] at h1
          have := prob_nonneg' ρ ρ0 (fun h => ¬ Good h)
          linarith
        rw [S]
        have hb : (r : ℝ) * β ≤ W x y / n := by
          refine rβ.trans ?_
          have e1 : (n : ℝ) ^ (-(D + 1)) = (n : ℝ) ^ (-D) / n := by
            rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one, div_eq_mul_inv]
          rw [e1]
          exact div_le_div_of_nonneg_right (hW.floor _ _ hxy) hn0.le
        have W1 : W x y ≤ 1 / 60 := (entry x y).trans hna
        have mg' := abs_le.1 mg
        have hsW : εs * W x y ≤ 1 / 60 := by
          have := mul_le_mul es1 W1 hW0.le zero_le_one
          linarith
        have rβ0 : 0 ≤ (r : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        have up : P' / Z ≤ P + 2 * ((r : ℝ) * β) := by
          rw [div_le_iff₀ Zpos]
          have h1 : (P + 2 * ((r : ℝ) * β)) * (1 - (r : ℝ) * β) ≤ (P + 2 * ((r : ℝ) * β)) * Z :=
            mul_le_mul_of_nonneg_left Zbad (by linarith)
          have h2 : (r : ℝ) * β * (P + 2 * ((r : ℝ) * β)) ≤ (r : ℝ) * β * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [small.trans inv3]) rβ0
          linarith
        have lo : P - (r : ℝ) * β ≤ P' / Z := by
          have : P' ≤ P' / Z := by
            rw [le_div_iff₀ Zpos]
            exact mul_le_of_le_one_right P'0 Z1
          linarith
        have h3 : 2 * ((r : ℝ) * β) ≤ 3 / n * W x y := by
          have : 3 / (n : ℝ) * W x y = 3 * (W x y / n) := by ring
          rw [this]
          have : 0 ≤ W x y / n := div_nonneg hW0.le hn0.le
          linarith
        have h5 : 0 ≤ (2 * ε1 + 44 * (n : ℝ) ^ (-a)) * W x y := mul_nonneg (by linarith) hW0.le
        rw [abs_le]
        constructor <;> linarith
      · set u : Cl cls (0 : ZMod r) := ⟨x, hx⟩ with hu
        set v : Cl cls (1 : ZMod r) := ⟨y, by rw [hcy, hx, zero_add]⟩ with hv
        set Lp : Matchings cls → Prop := fun h => (tau hcard h).symm u = v with hLp
        have PL : prob ρ Lp ≤ 2 * (n : ℝ) ^ (-a) := by
          change prob (fun h : Matchings cls => ∏ i : Idx r, ν i (h i)) _ ≤ _
          rw [split last]
          refine le_trans (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
            (?_ : _ ≤ 2 * (n : ℝ) ^ (-a)) (ρ0 h)) ?_
          swap
          · rw [← sum_mul, ρ1, one_mul]
          have ev : ∀ a', Lp (update h last a') → a' (σ h v) = κc.symm u := by
            intro a' c
            have c' : (tau hcard (update h last a')).symm u = v := c
            rw [Equiv.symm_apply_eq, tau_eq, σdep, update_self] at c'
            rw [c', Equiv.symm_apply_apply]
          refine (prob_mono _ (hν last).nonneg ev).trans ?_
          have mg := abs_le.1 ((hν last).marginal (σ h v) (κc.symm u))
          have h1 : Bl cls W (-1) (-1 + 1) (σ h v) (κc.symm u) ≤ (n : ℝ) ^ (-a) := entry _ _
          have h2 : 0 ≤ Bl cls W (-1) (-1 + 1) (σ h v) (κc.symm u) := W0' _ _
          have h3 := mul_le_mul es1 h1 h2 zero_le_one
          linarith [mg.2]
        set t : ℝ := (∑ h, if Good h ∧ Lp h then ρ h / Z else 0) with ht
        have t0 : 0 ≤ t := sum_nonneg fun h _ => by
          split_ifs; exacts [div_nonneg (ρ0 _) Zpos.le, le_rfl]
        have tle : t ≤ 4 * (n : ℝ) ^ (-a) := by
          have h1 : t ≤ prob ρ Lp / Z := by
            unfold prob
            rw [sum_div]
            refine sum_le_sum fun h _ => ?_
            by_cases c : Good h ∧ Lp h
            · rw [if_pos c, if_pos c.2]
            · rw [if_neg c]
              refine div_nonneg ?_ Zpos.le
              split_ifs; exacts [ρ0 _, le_rfl]
          refine h1.trans ?_
          rw [div_le_iff₀ Zpos]
          have := mul_le_mul_of_nonneg_left Zhalf (show 0 ≤ 4 * (n : ℝ) ^ (-a) by positivity)
          linarith
        set ηb : ℝ := 40 * (n : ℝ) ^ (-a) with hηb
        have ηb0 : 0 ≤ ηb := by positivity
        have ηb1 : ηb ≤ 1 := by rw [hηb]; linarith
        have one_h : ∀ h, Good h →
            (¬ Lp h → (1 - ε1) * (1 - ηb) * W x y ≤ prob (πr h) (fun s => Φ (h, s) x = y)) ∧
            prob (πr h) (fun s => Φ (h, s) x = y) ≤ (1 + ε1) * (1 + ηb) * W x y := by
          intro h c
          obtain ⟨⟨η0, η2, η1⟩, loop, close, W'0, law⟩ := red h c
          have ηη : η h ≤ ηb := by rw [hηb]; rw [hθ] at η2; linarith
          set z := tau hcard h v with hz
          have ez : (tau hcard h).symm z = v := Equiv.symm_apply_apply _ _
          have ev : prob (πr h) (fun s => Φ (h, s) x = y) = marg (πr h) u z := by
            have : (fun s : Equiv.Perm (Cl cls (0 : ZMod r)) => Φ (h, s) x = y) = fun s => s u = z := by
              funext s
              rw [show Φ (h, s) x = ((tau hcard h).symm (s u)).1 from glue_zero (tau hcard h).symm h s u]
              refine propext ⟨fun d => ?_, fun d => ?_⟩
              · have d' : (tau hcard h).symm (s u) = v := Subtype.ext d
                rw [Equiv.symm_apply_eq] at d'
                exact d'
              · rw [d, ez]
            rw [this]; rfl
          have mg := abs_le.1 (law.marginal u z)
          simp only [ez] at mg
          have W'le : W' h u v ≤ (1 + ηb) * W x y := by
            rcases eq_or_ne v ((tau hcard h).symm u) with d | d
            · rw [d, loop]; exact mul_nonneg (by linarith) hW0.le
            · exact (close u v d).2.trans (mul_le_mul_of_nonneg_right (by linarith) hW0.le)
          rw [ev]
          constructor
          · intro nl
            have d : v ≠ (tau hcard h).symm u := fun d => nl d.symm
            have h1 : (1 - ηb) * W x y ≤ W' h u v :=
              (mul_le_mul_of_nonneg_right (by linarith) hW0.le).trans (close u v d).1
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - ε1 by linarith)
            rw [mul_assoc]
            linarith [mg.1]
          · have h2 := mul_le_mul_of_nonneg_left W'le (show 0 ≤ 1 + ε1 by linarith)
            rw [mul_assoc]
            linarith [mg.2]
        set M := (∑ h, if Good h then ρ h / Z * prob (πr h) (fun s => Φ (h, s) x = y) else 0) with hM
        have up : M ≤ (1 + ε1) * (1 + ηb) * W x y := by
          have h1 : M ≤ ∑ h, (if Good h then ρ h / Z else 0) * ((1 + ε1) * (1 + ηb) * W x y) := by
            refine sum_le_sum fun h _ => ?_
            by_cases c : Good h
            · rw [if_pos c, if_pos c]
              exact mul_le_mul_of_nonneg_left (one_h h c).2 (div_nonneg (ρ0 _) Zpos.le)
            · rw [if_neg c, if_neg c, zero_mul]
          rwa [← sum_mul, goodsum, one_mul] at h1
        have lo : (1 - ε1) * (1 - ηb) * W x y * (1 - t) ≤ M := by
          have e1 : 1 - t = ∑ h, ((if Good h then ρ h / Z else 0) - if Good h ∧ Lp h then ρ h / Z else 0) := by
            rw [sum_sub_distrib, goodsum]
          rw [e1, mul_sum]
          refine sum_le_sum fun h _ => ?_
          by_cases c : Good h
          swap
          · rw [if_neg c, if_neg (fun e => c e.1), if_neg c, sub_zero, mul_zero]
          by_cases d : Lp h
          · rw [if_pos c, if_pos ⟨c, d⟩, sub_self, mul_zero, if_pos c]
            exact mul_nonneg (div_nonneg (ρ0 _) Zpos.le) (prob_nonneg' _ (red h c).2.2.2.2.law.nonneg _)
          · rw [if_pos c, if_neg (fun e => d e.2), sub_zero, if_pos c, mul_comm]
            exact mul_le_mul_of_nonneg_left ((one_h h c).1 d) (div_nonneg (ρ0 _) Zpos.le)
        have W0'' := hW0.le
        have lo' : (1 - ε1 - ηb - t) * W x y ≤ M := by
          refine le_trans ?_ lo
          have h1 : 1 - ε1 - ηb ≤ (1 - ε1) * (1 - ηb) := by
            have := mul_nonneg e10 ηb0; nlinarith
          have h2 : (1 - ε1) * (1 - ηb) ≤ 1 := by
            have := mul_le_mul (show 1 - ε1 ≤ 1 by linarith) (show 1 - ηb ≤ 1 by linarith)
              (by linarith) zero_le_one
            linarith
          have t1 : t ≤ 1 := by linarith
          have h3 : 1 - ε1 - ηb - t ≤ (1 - ε1) * (1 - ηb) * (1 - t) := by
            have := mul_le_mul_of_nonneg_right h2 t0
            nlinarith
          have := mul_le_mul_of_nonneg_right h3 W0''
          linarith
        have up' : M ≤ (1 + 2 * ε1 + ηb) * W x y := by
          refine up.trans (mul_le_mul_of_nonneg_right ?_ W0'')
          have := mul_le_mul_of_nonneg_left ηb1 e10
          nlinarith
        have h5 : 0 ≤ (εs + 3 / n) * W x y := mul_nonneg (by linarith) W0''
        have h6 := mul_le_mul_of_nonneg_right tle W0''
        have h7 : 0 ≤ ε1 * W x y := mul_nonneg e10 W0''
        have h8 : 0 ≤ (n : ℝ) ^ (-a) * W x y := mul_nonneg na0 W0''
        rw [abs_le]
        rw [hηb] at lo' up'
        constructor <;> linarith
    exact key.trans (mul_le_mul_of_nonneg_right hε hW0.le)
  · -- density
    have wt0 : 0 ≤ weight W s := prod_nonneg fun _ _ => W0' _ _
    by_cases hs : π s = 0
    · rw [hs]; exact mul_nonneg (Real.exp_pos _).le wt0
    obtain ⟨⟨h, Ht⟩, rfl, hp⟩ := exJ s hs
    obtain ⟨hg, hρh, hπr⟩ := ofJ _ hp
    obtain ⟨⟨η0, η2, η1⟩, loop, close, W'0, law⟩ := red h hg
    have single : π (Φ (h, Ht)) = Jt (h, Ht) := by
      simp only [hπ]
      unfold prob
      rw [sum_eq_single (h, Ht)]
      · rw [if_pos rfl]
      · intro p _ hne
        rw [if_neg]
        intro c
        obtain ⟨e1, e2⟩ := glue_injective2 (tau hcard p.1).symm (tau hcard h).symm p.1 h p.2 Ht
          (fun e => by rw [e]) c
        exact hne (Prod.ext e1 e2)
      · intro c; exact absurd (mem_univ _) c
    rw [single]
    have Jv : Jt (h, Ht) = ρ h / Z * πr h Ht := by simp only [hJt, if_pos hg]
    rw [Jv]
    set wb : Idx r → ℝ := fun i => ∏ u, Bl cls W i.1 (i.1 + 1) u (h i u) with hwb
    set w0 : ℝ := ∏ u : Cl cls (0 : ZMod r), W u.1 ((tau hcard h).symm (Ht u)).1 with hw0
    have wb0 : ∀ i, 0 ≤ wb i := fun i => prod_nonneg fun _ _ => W0' _ _
    have w00 : 0 ≤ w0 := prod_nonneg fun _ _ => W0' _ _
    have weq : weight W (Φ (h, Ht)) = w0 * ∏ i, wb i := by
      unfold weight
      rw [← Fintype.prod_fiberwise cls,
        Fintype.prod_eq_mul_prod_subtype_ne (fun i => ∏ u : Cl cls i, W u.1 (Φ (h, Ht) u.1)) 0]
      congr 1
      · exact prod_congr rfl fun u _ => by
          rw [show Φ (h, Ht) u.1 = ((tau hcard h).symm (Ht u)).1 from glue_zero (tau hcard h).symm h Ht u]
      · refine prod_congr rfl fun i _ => prod_congr rfl fun u _ => ?_
        rw [show Φ (h, Ht) u.1 = (h i u).1 from glue_other (tau hcard h).symm h Ht i u]
        rfl
    have d1 : ρ h ≤ Real.exp (((r - 1 : ℕ) : ℝ) * ((1 + εs) * m)) * ∏ i, wb i := by
      have hIdx : Fintype.card (Idx r) = r - 1 := by
        rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
      have e1 : ∏ i : Idx r, (Real.exp ((1 + εs) * m) * wb i)
          = Real.exp (((r - 1 : ℕ) : ℝ) * ((1 + εs) * m)) * ∏ i, wb i := by
        rw [prod_mul_distrib, prod_const, card_univ, hIdx, ← Real.exp_nat_mul]
      rw [← e1]
      refine prod_le_prod₀ (fun i _ => (hν i).nonneg _) fun i _ => ?_
      have := (hν i).density (h i)
      rwa [hcard i.1 0] at this
    have d2 : πr h Ht ≤ Real.exp ((1 + ε1) * m) * (Real.exp (η h * m) * w0) := by
      have h1 := law.density Ht
      rw [← hm] at h1
      rw [show (1 + ε1) * (m : ℝ) = m + ε1 * m by ring]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have e1 : Real.exp (η h * m) * w0
          = ∏ u : Cl cls (0 : ZMod r), (Real.exp (η h) * W u.1 ((tau hcard h).symm (Ht u)).1) := by
        rw [prod_mul_distrib, prod_const, card_univ, ← hm, ← Real.exp_nat_mul, mul_comm (η h)]
      rw [e1]
      refine prod_le_prod₀ (fun _ _ => W'0 _ _) fun u _ => ?_
      have h2 : W' h u ((tau hcard h).symm (Ht u)) ≤ (1 + η h) * W u.1 ((tau hcard h).symm (Ht u)).1 := by
        rcases eq_or_ne ((tau hcard h).symm (Ht u)) ((tau hcard h).symm u) with c | c
        · rw [c, loop]; exact mul_nonneg (by linarith) (W0' _ _)
        · exact (close _ _ c).2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (W0' _ _))
      have := Real.add_one_le_exp (η h); linarith
    have d3 : ρ h / Z ≤ Real.exp 1 * ρ h := by
      rw [div_le_iff₀ Zpos]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have := mul_le_mul h1 Zhalf (by norm_num) (Real.exp_pos 1).le
      have := mul_le_mul_of_nonneg_right this (ρ0 h)
      linarith
    have πr0 := law.law.nonneg Ht
    have prod0 : 0 ≤ ∏ i, wb i := prod_nonneg fun i _ => wb0 i
    refine (mul_le_mul (d3.trans (mul_le_mul_of_nonneg_left d1 (Real.exp_pos 1).le)) d2 πr0
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le prod0))).trans ?_
    rw [weq]
    have coll : Real.exp 1 * (Real.exp (((r - 1 : ℕ) : ℝ) * ((1 + εs) * m)) * ∏ i, wb i) *
          (Real.exp ((1 + ε1) * m) * (Real.exp (η h * m) * w0))
        = Real.exp (1 + ((r - 1 : ℕ) : ℝ) * ((1 + εs) * m) + (1 + ε1) * m + η h * m) * (w0 * ∏ i, wb i) := by
      simp only [Real.exp_add]; ring
    rw [coll]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mul_nonneg w00 prod0)
    have r1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have NR : (Fintype.card V : ℝ) = r * m := by rw [hN, Nat.cast_mul]
    rw [r1, NR]
    have mR : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have rR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have mrm : (m : ℝ) ≤ r * m := le_mul_of_one_le_left m0 (by linarith)
    have ηle : η h ≤ 40 * (n : ℝ) ^ (-a) := by rw [hθ] at η2; linarith
    have one_le : (1 : ℝ) ≤ 3 / n * (r * m) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
      linarith
    have t1 : ((r : ℝ) - 1) * (εs * m) ≤ εs * (r * m) := by
      have := mul_nonneg es0 m0; nlinarith
    have t2 := mul_le_mul_of_nonneg_left mrm e10
    have t3 := (mul_le_mul_of_nonneg_right ηle m0).trans
      (mul_le_mul_of_nonneg_left mrm (show 0 ≤ 40 * (n : ℝ) ^ (-a) by positivity))
    have t4 := mul_le_mul_of_nonneg_right hε (show (0 : ℝ) ≤ r * m by positivity)
    have t5 : 0 ≤ (ε1 + 4 * (n : ℝ) ^ (-a)) * (r * m) := mul_nonneg (by linarith) (by positivity)
    linarith

/-- **`StepReduction`**. -/
theorem stepReduction : StepReduction := by
  intro hSC hOne a B D ha ha1 hB hD
  obtain ⟨C0, h0⟩ := hOne a B D ha ha1 hB hD
  obtain ⟨C1, h1⟩ := hOne (a / 2) (B + 1) (D + 1) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨max 20 (max (2 * C1) C0), fun nn => ?_⟩
  obtain ⟨n0, ε0, hε0, h0⟩ := h0 nn
  obtain ⟨n1, ε1, hε1, h1⟩ := h1 nn
  obtain ⟨εs, hεs, L, ns, hs⟩ := sector_laws hSC ha ha1 hB hD nn
  set J : ℕ := ⌈(L + B + 1) / a⌉₊ with hJd
  have hJ : L + B + 1 ≤ a * J := by
    have := Nat.le_ceil ((L + B + 1) / a)
    rw [div_le_iff₀ ha] at this
    linarith
  set ε : ℕ → ℝ := fun n => |εs n| + 2 * |ε1 n| + 44 * (n : ℝ) ^ (-a) + 3 / n + |ε0 n| with hε
  have hna : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 3
    have := ((((hεs.abs).add (hε1.abs.const_mul 2)).add (hna.const_mul 44)).add h3).add hε0.abs
    simpa [hε] using this
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, n0 ≤ n ∧ n1 ≤ n ∧ ns ≤ n ∧ 3 ≤ n ∧ 2 * D + 1 ≤ (n : ℝ) ∧
      2 ≤ (n : ℝ) ^ (a / 2) ∧ (n : ℝ) ^ (-a) ≤ 1 / 60 ∧ nn 0 ≤ n ∧ nn 1 ≤ n ∧
      nn ⌈(D + 1) * J⌉₊ ≤ n ∧ 4 ^ (J + 1) ≤ n ∧ |εs n| ≤ 1 ∧ |ε1 n| ≤ 1 := by
    have a1 : ∀ᶠ n : ℕ in atTop, |εs n| ≤ 1 :=
      (show Tendsto (fun n => |εs n|) atTop (𝓝 0) by simpa using hεs.abs).eventually_le_const one_pos
    have a2 : ∀ᶠ n : ℕ in atTop, |ε1 n| ≤ 1 :=
      (show Tendsto (fun n => |ε1 n|) atTop (𝓝 0) by simpa using hε1.abs).eventually_le_const one_pos
    filter_upwards [eventually_ge_atTop n0, eventually_ge_atTop n1, eventually_ge_atTop ns,
      eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * D + 1),
      hpow.eventually_ge_atTop 2, hna.eventually_le_const (show (0 : ℝ) < 1 / 60 by norm_num),
      eventually_ge_atTop (nn 0), eventually_ge_atTop (nn 1), eventually_ge_atTop (nn ⌈(D + 1) * J⌉₊),
      eventually_ge_atTop (4 ^ (J + 1)), a1, a2] with n b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ε, hεt, fun n hn V _ _ W r cls hW => ?_⟩
  obtain ⟨c0, c1, cs, c3, cD, c2, ca, cnn0, cnn1, cnnJ, c4, ces, ce1⟩ := hN n hn
  have W0 := hW.bisto.nonneg
  have npos : (0 : ℝ) ≤ 44 * (n : ℝ) ^ (-a) + 3 / n := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have εge : ε0 n ≤ ε n := by
    simp only [hε]
    have := le_abs_self (ε0 n)
    linarith [abs_nonneg (εs n), abs_nonneg (ε1 n)]
  rcases isEmpty_or_nonempty V with hV | hV
  · have one : Fintype.card (Equiv.Perm V) = 1 := by
      rw [Fintype.card_perm, Fintype.card_eq_zero]; rfl
    refine ⟨fun _ => 1, ⟨⟨fun _ => zero_le_one, ?_, fun σ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩,
      fun σ _ i f g => ?_, fun x => isEmptyElim x, fun σ => ?_⟩⟩
    · rw [sum_const, card_univ, one, one_smul]
    · have e : classOf cls i = ∅ := Finset.eq_empty_of_isEmpty _
      rw [e, sum_empty, sum_empty, mul_zero]
    · have e : weight W σ = 1 := by
        unfold weight
        rw [Finset.eq_empty_of_isEmpty (univ : Finset V), prod_empty]
      rw [e, Fintype.card_eq_zero]
      simp
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨π, hπ⟩ := h0 n c0 V W cls hW
    exact ⟨π, approxLaw_mono W0 (le_trans (le_max_right _ _) (le_max_right _ _)) εge hπ⟩
  have hr : 2 ≤ r := by
    have := hW.r_pos; omega
  haveI : NeZero r := ⟨by omega⟩
  refine many_classes (C1 := C1) (εs := |εs n|) (ε1 := |ε1 n|) (L := L) (J := J) ha hB hD (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg _) ces (abs_nonneg _) ce1 ?_
    c3 cD c2 ca cnn0 cnn1 cnnJ c4 hJ V W r hr cls hW (fun ρ χ _ _ _ _ S hS => ?_)
    (fun V' _ _ W' cls' hW' => ?_)
  · simp only [hε]; linarith [abs_nonneg (ε0 n)]
  · obtain ⟨ν, hν⟩ := hs n cs ρ χ S hS
    exact ⟨ν, sectorLaw_mono hS.bisto.nonneg (le_abs_self _) hν⟩
  · obtain ⟨π, hπ⟩ := h1 n c1 V' W' cls' hW'
    exact ⟨π, approxLaw_mono hW'.bisto.nonneg le_rfl (le_abs_self _) hπ⟩

/-- The chain with the slicing, the couplings and the reduction proved: only the system step and the
one-class step remain. -/
theorem realization_of_system_and_oneClass (hSys : StepSystemAssembly) (hOne : StepOneClass) :
    RealizationTheorem :=
  realization_of_remaining_steps Realization.Slicing.stepSlicing hSys hOne stepReduction

end Realization.Reduction
