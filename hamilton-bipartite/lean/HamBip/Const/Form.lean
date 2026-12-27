module

public import HamBip.Const.Sums

/-!
# The means of the two Taylor polynomials

* `cl_sup`: `cl R + cl R' ≤ i + cl (R ⊔ R')`;
* `PA_taylorH`, `PA_taylor`: the means of `TaylorH` and of `LatinSeq.Ptaylor` are polynomials in `n / j`, up to `O(n⁻²)`.
-/

@[expose] public section

namespace HamBip.Const

open Finset Polynomial Filter
open LatinSeq (Bip regs Emu pdens Ymat CentredMoments Ptaylor Wpoly bsize comps Pat)
open LatinSeq.Moments
open OneFactorizations.Cumulants (cl qm qm_eq qm_surj)
open scoped Classical Topology

noncomputable section

/-! ## The number of the classes -/

section classes
variable {i : ℕ}

/-- The functions which are constant on the classes. -/
def Fn (R : Setoid (Fin i)) : Submodule ℝ (Fin i → ℝ) where
  carrier := {f | ∀ a b, R a b → f a = f b}
  add_mem' h h' a b hab := by simp only [Pi.add_apply]; rw [h a b hab, h' a b hab]
  zero_mem' _ _ _ := rfl
  smul_mem' c f h a b hab := by simp only [Pi.smul_apply]; rw [h a b hab]

theorem finrank_Fn (R : Setoid (Fin i)) : Module.finrank ℝ (Fn R) = cl R := by
  let e : Fn R ≃ₗ[ℝ] (Quotient R → ℝ) :=
    { toFun := fun f => Quotient.lift f.1 fun a b h => f.2 a b h
      map_add' := fun f g => by funext x; induction x using Quotient.inductionOn; rfl
      map_smul' := fun c f => by funext x; induction x using Quotient.inductionOn; rfl
      invFun := fun g => ⟨fun a => g (Quotient.mk R a), fun a b h => congrArg g (Quotient.sound h)⟩
      left_inv := fun f => Subtype.ext (funext fun a => rfl)
      right_inv := fun g => by funext x; induction x using Quotient.inductionOn; rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]; rfl

theorem cl_sup (R R' : Setoid (Fin i)) : cl R + cl R' ≤ i + cl (R ⊔ R') := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Fn R) (Fn R')
  have h1 : Fn R ⊓ Fn R' ≤ Fn (R ⊔ R') := by
    intro f hf a b hab
    have : R ⊔ R' ≤ Setoid.ker f := sup_le (fun a b h => hf.1 a b h) fun a b h => hf.2 a b h
    exact this hab
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_le (Fn R ⊔ Fn R')
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  rw [finrank_Fn, finrank_Fn] at h
  rw [finrank_Fn] at h2
  omega

theorem cl_pos (hi : 1 ≤ i) (R : Setoid (Fin i)) : 1 ≤ cl R := Fintype.card_pos_iff.2 ⟨Quotient.mk R ⟨0, hi⟩⟩

/-- There are at least as many components. -/
theorem cl_le_comps (R R' : Setoid (Fin i)) : cl (R ⊔ R') ≤ comps (LatinSeq.Tpl.FE R R' univ) := by
  set H := LatinSeq.Tpl.FE R R' univ with hH
  -- a class for every vertex
  let f : Fin (cl R) ⊕ Fin (cl R') → Quotient (R ⊔ R') := Sum.elim (fun x => Quotient.mk _ (qm_surj R x).choose) fun y => Quotient.mk _ (qm_surj R' y).choose
  have f1 : ∀ e, f (.inl (qm R e)) = Quotient.mk _ e := fun e => Quotient.sound (by
    have : R (qm_surj R (qm R e)).choose e := qm_eq.1 (qm_surj R (qm R e)).choose_spec
    exact (le_sup_left : R ≤ R ⊔ R') this)
  have f2 : ∀ e, f (.inr (qm R' e)) = Quotient.mk _ e := fun e => Quotient.sound (by
    have : R' (qm_surj R' (qm R' e)).choose e := qm_eq.1 (qm_surj R' (qm R' e)).choose_spec
    exact (le_sup_right : R' ≤ R ⊔ R') this)
  have adj : ∀ x y, H.graph.Adj x y → f x = f y := by
    intro x y h
    have h := (SimpleGraph.fromRel_adj _ _ _).1 h
    rcases h.2 with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ <;> obtain ⟨a, _, rfl⟩ := mem_image.1 he
    · dsimp only; rw [f1, f2]
    · dsimp only; rw [f1, f2]
  have reach : ∀ x y, H.graph.Reachable x y → f x = f y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (adj _ _ h).trans ih
  let F : H.graph.ConnectedComponent → Quotient (R ⊔ R') := SimpleGraph.ConnectedComponent.lift f fun x y w _ => reach x y ⟨w⟩
  have sF : Function.Surjective F := by
    intro q
    induction q using Quotient.inductionOn with
    | _ e => exact ⟨H.graph.connectedComponentMk (.inl (qm R e)), f1 e⟩
  unfold cl comps
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective F sF

end classes

/-! ## The property, for all large `n` -/

def PA (g : ℕ → ℕ → ℝ) : Prop := ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Ap 4 d C n (g n)

theorem PA.add {g g' : ℕ → ℕ → ℝ} (h : PA g) (h' : PA g') : PA fun n j => g n j + g' n j := by
  obtain ⟨d, C, hC, h⟩ := h
  obtain ⟨d', C', hC', h'⟩ := h'
  refine ⟨max d d', C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [h, h'] with n h h' using h.add h'

theorem PA.zero : PA fun _ _ => 0 :=
  ⟨0, 0, le_rfl, Eventually.of_forall fun n => ⟨0, by rw [natDegree_zero], fun k => by simp, fun j _ _ => by simp⟩⟩

theorem PA.sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℕ → ℝ) (h : ∀ a ∈ s, PA (g a)) : PA fun n j => ∑ a ∈ s, g a n j := by
  induction s using Finset.induction_on with
  | empty => simpa using PA.zero
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))
    refine Eq.mp (congrArg PA ?_) this
    funext n j; rw [sum_insert ha]

theorem PA.congr {g g' : ℕ → ℕ → ℝ} (h : PA g) (e : ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 4 * j → j ≤ n → g' n j = g n j) : PA g' := by
  obtain ⟨d, C, hC, h⟩ := h
  refine ⟨d, C, hC, ?_⟩
  filter_upwards [h, e] with n h e using h.congr e

theorem PA.smul (c : ℝ) {g : ℕ → ℕ → ℝ} (h : PA g) : PA fun n j => c * g n j := by
  obtain ⟨d, C, hC, h⟩ := h
  refine ⟨d, |c| * C, by positivity, ?_⟩
  filter_upwards [h] with n h using h.smul c

/-! ## The two Taylor polynomials -/

theorem Emu_sum {n j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Bip n → ℝ) : Emu n j (fun G => ∑ a ∈ s, f a G) = ∑ a ∈ s, Emu n j (f a) :=
  P_sum (EL n j) s f

theorem Emu_mul {n j : ℕ} (c : ℝ) (f : Bip n → ℝ) : Emu n j (fun G => c * f G) = c * Emu n j f := P_mul (EL n j) c f

theorem PA_taylorH (cm : CentredMoments) (hT : TaylorFormH) (L : ℕ) : PA fun n j => Emu n j (TaylorH L n j) := by
  -- one coefficient
  have one : ∀ i ∈ Icc 1 L, PA fun n j => Emu n j fun G => iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial := by
    intro i hi
    have hi1 := (mem_Icc.1 hi).1
    obtain ⟨c, hc, hf⟩ := hT i hi1
    have big : PA fun n j => ∑ R : Setoid (Fin i), ∑ R' : Setoid (Fin i), c R R' n * Emu n j fun G => Su n j (qm R) (qm R') G := by
      refine PA.sum _ _ fun R _ => PA.sum _ _ fun R' _ => ?_
      obtain ⟨K, hK, h⟩ := hc R R'
      refine sums cm hi1 (qm R) (qm R') (qm_surj R) (qm_surj R') (c R R') hK ?_ ?_
      · filter_upwards [h, eventually_ge_atTop 1] with n h hn
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1 (cl_sup R R')) (abs_nonneg _)).trans h
      · filter_upwards [h, eventually_ge_atTop 1] with n h hn
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : |c R R' n| * (n : ℝ) ^ (i + 1) ≤ K * n :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1 (Nat.add_le_add_left (cl_pos hi1 _) i)) (abs_nonneg _)).trans h
        rw [pow_succ, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 (by linarith)
    refine big.congr ?_
    filter_upwards [hf, LatinSeq.eventually_mul_bsize_le 4] with n hf hb j h1 h2
    have e : ∀ G ∈ regs n j, iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial =
        ∑ R : Setoid (Fin i), ∑ R' : Setoid (Fin i), c R R' n * Su n j (qm R) (qm R') G := fun G hG => hf j (by omega) h2 G hG
    rw [← EL_apply, EL_congr e, EL_apply, Emu_sum]
    refine sum_congr rfl fun R _ => ?_
    rw [Emu_sum]
    exact sum_congr rfl fun R' _ => Emu_mul _ _
  refine (PA.sum (Icc 1 L) _ one).congr (Eventually.of_forall fun n j _ _ => ?_)
  exact Emu_sum _ _

theorem PA_taylor (cm : CentredMoments) (L : ℕ) : PA fun n j => Emu n j (Ptaylor L n j) := by
  have one : ∀ i ∈ Icc 1 L, PA fun n j => Emu n j fun G => iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial := by
    intro i hi
    have hi1 := (mem_Icc.1 hi).1
    set c : Setoid (Fin i) → Setoid (Fin i) → ℕ → ℝ := fun R R' n => (i.factorial : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ i * LatinSeq.Tpl.kap n R R' with hc
    have big : PA fun n j => ∑ R : Setoid (Fin i), ∑ R' : Setoid (Fin i), c R R' n * Emu n j fun G => Su n j (qm R) (qm R') G := by
      refine PA.sum _ _ fun R _ => PA.sum _ _ fun R' _ => ?_
      obtain ⟨K, hK, h⟩ := LatinSeq.Tpl.kap_bound hi1 R R'
      have f1 : (i.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)
      have f0 : (0 : ℝ) ≤ (i.factorial : ℝ)⁻¹ := by positivity
      -- the size of the scalar
      have sz : ∀ᶠ n : ℕ in atTop, |c R R' n| * (n : ℝ) ^ (i + comps (LatinSeq.Tpl.FE R R' univ)) ≤ K * n := by
        filter_upwards [h, eventually_ge_atTop 1] with n h hn
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have n0 : (n : ℝ) ≠ 0 := by linarith
        have χ1 := (cl_pos hi1 (R ⊔ R')).trans (cl_le_comps R R')
        obtain ⟨χ, hχ⟩ : ∃ χ, comps (LatinSeq.Tpl.FE R R' univ) = χ + 1 := ⟨_, (Nat.sub_add_cancel χ1).symm⟩
        rw [hχ, Nat.add_sub_cancel] at h
        rw [hχ, hc]
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg f0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ i)]
        have e : ((n : ℝ)⁻¹) ^ i * (n : ℝ) ^ (i + (χ + 1)) = (n : ℝ) ^ (χ + 1) := by
          rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ n0, one_pow, one_mul]
        have e2 : ((n : ℝ)⁻¹) ^ χ * (n : ℝ) ^ (χ + 1) = n := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ n0, one_pow, one_mul]
        calc (i.factorial : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ i * |LatinSeq.Tpl.kap n R R'| * (n : ℝ) ^ (i + (χ + 1)) =
            (i.factorial : ℝ)⁻¹ * (|LatinSeq.Tpl.kap n R R'| * (((n : ℝ)⁻¹) ^ i * (n : ℝ) ^ (i + (χ + 1)))) := by ring
          _ ≤ 1 * (K * ((n : ℝ)⁻¹) ^ χ * (n : ℝ) ^ (χ + 1)) := by
              rw [e]
              exact mul_le_mul f1 (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity) zero_le_one
          _ = K * n := by rw [one_mul, mul_assoc, e2]
      refine sums cm hi1 (qm R) (qm R') (qm_surj R) (qm_surj R') (c R R') hK ?_ ?_
      · filter_upwards [sz, eventually_ge_atTop 1] with n h hn
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1 ((cl_sup R R').trans (Nat.add_le_add_left (cl_le_comps R R') i))) (abs_nonneg _)).trans h
      · filter_upwards [sz, eventually_ge_atTop 1] with n h hn
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : |c R R' n| * (n : ℝ) ^ (i + 1) ≤ K * n :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1 (Nat.add_le_add_left ((cl_pos hi1 _).trans (cl_le_comps R R')) i)) (abs_nonneg _)).trans h
        rw [pow_succ, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 (by linarith)
    refine big.congr ?_
    filter_upwards [eventually_ge_atTop (max i 1)] with n hn j h1 h2
    have hni : i ≤ n := (le_max_left _ _).trans hn
    have n0 : 0 < n := (le_max_right _ _).trans hn
    have e : ∀ G ∈ regs n j, iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial =
        ∑ R : Setoid (Fin i), ∑ R' : Setoid (Fin i), c R R' n * Su n j (qm R) (qm R') G := by
      intro G _
      rw [LatinSeq.Tpl.taylor_term G j n0 hni hi1, Fintype.sum_prod_type]
      refine sum_congr rfl fun R _ => sum_congr rfl fun R' _ => ?_
      unfold Su
      rw [LatinSeq.Tpl.sum_prod_Y, mul_sum]
      refine sum_congr rfl fun E _ => ?_
      unfold LatinSeq.Tpl.coef
      rw [hc]; ring
    rw [← EL_apply, EL_congr e, EL_apply, Emu_sum]
    refine sum_congr rfl fun R _ => ?_
    rw [Emu_sum]
    exact sum_congr rfl fun R' _ => Emu_mul _ _
  refine (PA.sum (Icc 1 L) _ one).congr (Eventually.of_forall fun n j _ _ => ?_)
  exact Emu_sum _ _

end

end HamBip.Const
