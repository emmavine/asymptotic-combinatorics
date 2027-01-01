module

/- Adapted from ProperPlex/Classes/Packing.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Control

/-! # Packing the classes using one quotient per free colour -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Controlled

open Finset OnLevel

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M : ℕ} [NeZero M] {α K : ℝ} {b : Fin m}
    {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {S : Finset (Domain b V M)}

/-- For each free coordinate choose one point in each coordinate class. -/
def choices (S : Finset (Domain b V M)) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (i : Free b) := representatives S (component n A Γ i) (fun _ => 0)

variable (h : Controlled A Γ n r S α K)
include h

theorem coordinate_count (i : Free b) :
    (Fintype.card ↥(choices S n A Γ i) : ℝ) ≤
      Real.exp (phaseLogC (classLog α K) * Real.log n ^ 2) := by
  let T := choices S n A Γ i
  let f := fun _a : Domain b V M => (0 : ℝ)
  have hf : ∀ a, f 0 ≤ f a := fun _ => le_rfl
  refine h.bounds.log (classLog_one α h.large) (class_log_order h.scale h.order)
    (fun a : T => angles a.val i) ?_ ?_
  · intro a
    have ha := ((h.coordinate i).representative f hf a.property).1
    exact (h.energy_le _ ha i).trans (class_logarithmic α h.large h.log_hi)
  · intro a u hne hc
    exact hne (Subtype.ext ((h.coordinate i).separated f hf a.property u.property hc))

/-- The tuple of chosen representatives determines the joint class. -/
theorem encode (f : Domain b V M → ℝ) (hf : ∀ x, f 0 ≤ f x) :
    (representatives S (together n A Γ) f).card ≤
      ∏ i : Free b, Fintype.card ↥(choices S n A Γ i) := by
  let T := representatives S (together n A Γ) f
  let z := fun _a : Domain b V M => (0 : ℝ)
  have hz : ∀ a, z 0 ≤ z a := fun _ => le_rfl
  have inside (a : T) : a.val ∈ S := (h.all_coordinates.representative f hf a.property).1
  let code (a : T) (i : Free b) : ↥(choices S n A Γ i) :=
    ⟨project S (component n A Γ i) z a.val, mem_image_of_mem _ (inside a)⟩
  have hinj : Function.Injective code := by
    intro a u hau
    refine Subtype.ext (h.all_coordinates.separated f hf a.property u.property (fun i => ?_))
    obtain ⟨ha, ha', _⟩ := (h.coordinate i).project_spec z hz (inside a)
    obtain ⟨_, hu', _⟩ := (h.coordinate i).project_spec z hz (inside u)
    have he : project S (component n A Γ i) z a.val = project S (component n A Γ i) z u.val :=
      congrArg Subtype.val (congrFun hau i)
    rw [← he] at hu'
    exact (h.coordinate i).trans (inside a) ha (inside u)
      ((h.coordinate i).symm ha (inside a) ha') hu'
  have hc := Fintype.card_le_of_injective code hinj
  rwa [Fintype.card_coe, Fintype.card_pi] at hc

theorem count (f : Domain b V M → ℝ) (hf : ∀ x, f 0 ≤ f x) :
    ((representatives S (together n A Γ) f).card : ℝ) ≤
      Real.exp (classC α m K * (r : ℝ) ^ 2) := by
  have hh := h.encode f hf
  let D := phaseLogC (classLog α K)
  have hp : 0 < D := phaseLogC_pos (classLog_one α h.large)
  have hl := Phases.log_lower ((phaseOrder_le_phaseLogOrder _).trans
    (class_log_order h.scale h.order))
  have hs : Real.log n ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hl) h.log_lo 2
  calc
    _ ≤ ∏ i : Free b, (Fintype.card ↥(choices S n A Γ i) : ℝ) := by exact_mod_cast hh
    _ ≤ ∏ _i : Free b, Real.exp (D * Real.log n ^ 2) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h.coordinate_count i)
    _ = Real.exp (((Fintype.card (Free b) : ℝ) * D) * Real.log n ^ 2) := by
      rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      have hm : (Fintype.card (Free b) : ℝ) ≤ m := by
        rw [free_card]
        exact_mod_cast Nat.sub_le m 1
      have hu := (mul_le_mul_of_nonneg_right hm hp.le).trans (classC_count α m h.large)
      exact Real.exp_le_exp.mpr (mul_le_mul hu hs (sq_nonneg _) (classC_pos α m h.large).le)

end ProperPlex.Fourier.Controlled

end
