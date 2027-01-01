module

public import BlockLaws.High.ColumnMean
public import BlockLaws.High.Oscillation
public import BlockLaws.Exposure.McDiarmid

@[expose] public section

/-!
# Bounded differences for the two successive exposures

At each stage an average bounded by one is controlled on the event
where the exposed quantity reaches half of a known lower mean bound.
-/

namespace BlockLaws.High

open Finset Exposure Real

noncomputable section

section Threshold

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {p : β → ℝ}

theorem avg_cut (hp : IsLaw p) (f : β → ℝ) (bad : β → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ X, f X ≤ 1) (hg : ∀ X, ¬bad X → f X ≤ b) :
    avg p f ≤ mass p bad + b := by
  classical
  have he : avg p (fun X => if bad X then 1 else 0) = mass p bad := by
    unfold avg mass
    apply sum_congr rfl
    intro X _
    by_cases h : bad X <;> simp [h]
  refine (avg_mono hp (g := fun X => (if bad X then 1 else 0) + b) ?_).trans_eq ?_
  · intro X
    by_cases h : bad X
    · rw [if_pos h]
      exact (hf X).trans (le_add_of_nonneg_right hb)
    · rw [if_neg h,zero_add]
      exact hg X h
  · rw [avg_add, he, avg_const hp]

theorem avg_expose (hp : IsLaw p) (f g : (α → β) → ℝ) (d : α → ℝ) {V t b : ℝ}
    (hV : 0 < V) (ht : 0 < t) (hb : 0 ≤ b)
    (hd : ∀ a (X Y : α → β), (∀ w, w ≠ a → X w = Y w) → |g X - g Y| ≤ d a)
    (hv : (∑ a, (d a)^2) ≤ V) (hm : 2*t ≤ avg (iid p) g)
    (hf : ∀ X, f X ≤ 1) (hg : ∀ X, t ≤ g X → f X ≤ b) :
    avg (iid p) f ≤ 2 * exp (-(t^2 / (2*V))) + b := by
  have he := mcdiarmid hp g d hd hv hV ht
  refine le_trans (avg_cut (iid_law α hp) f _ hb hf ?_) (add_le_add_left he b)
  intro X hx
  apply hg
  have hh := lt_of_not_ge hx
  linarith [neg_le_abs (g X - avg (iid p) g)]

end Threshold

variable {n D i j l : ℕ} {u h L δ : ℝ} {A : Array3 n D} {v : Mark D}
    {T : Pair D i j → ℝ} {q : Colour j → ℝ} {p : Colour i → ℝ}
    {S : Finset (Fin n)} {a : Fin i} {b : Fin j}

theorem active_lower (hp : IsLaw p) (hp' : ∀ c, 1 ≤ h * p c) (hh : 1 ≤ h)
    (hδ : 0 < δ) (a : Fin i)
    (hs : (l:ℝ) * (δ * n / 2) ≤ ∑ x ∈ S, reward A v S x) :
    2 * (activeLevel δ * l * n / h^2) ≤ avg (iid (joint p)) (activeWeight A v S a) := by
  rw [activeWeight_mean S a A v hp]
  refine le_trans ?_ (mul_le_mul (atom_pair_lower hh hp' _ _) hs (by positivity)
    (mul_nonneg (hp.1 _) (hp.1 _)))
  unfold activeLevel
  exact le_of_eq (by ring)

theorem row_exponent (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hn : 0 < (n:ℝ)) (δ : ℝ) :
    -((activeLevel δ * l * n / h^2)^2 / (2 * ((l:ℝ) * (L*n)^2))) =
      -rowRate L δ * l / h^4 := by
  have hℓ : 0 < (l:ℝ) := by positivity
  have hL' : 0 < L := by linarith
  have hh' : 0 < h := by linarith
  unfold rowRate
  field_simp

theorem row_exposure (hL : 1 ≤ L) (hδ : 0 < δ) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hn : 0 < (n:ℝ)) (hp : IsLaw p) (hp' : ∀ c, 1 ≤ h * p c)
    (hA : Bounded A L) (hv : v ≠ 0) (a : Fin i)
    (hs : S.card = l) (hi : (l:ℝ) * (δ * n / 2) ≤ ∑ x ∈ S, reward A v S x)
    (f : Pairing n i → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ R, f R ≤ 1) (hg : ∀ R, activeLevel δ * l * n / h^2 ≤
      activeWeight A v S a R → f R ≤ B) :
    avg (iid (joint p)) f ≤ 2 * exp (-rowRate L δ * l / h^4) + B := by
  have ha := activeLevel_pos hδ
  rw [← row_exponent hL hh hl hn δ]
  refine avg_expose (joint_law hp) f (activeWeight A v S a)
    (fun x => if x ∈ S then L*n else 0) (by positivity) (by positivity) hB
    (fun x R U he => activeWeight_change S a R hA hv x U he) ?_
    (active_lower hp hp' hh hδ a hi) hf hg
  simp only [ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),sum_ite_mem_eq, sum_const,
    nsmul_eq_mul,hs]
  exact le_rfl

theorem col_exponent (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hu : 0 < u)
    (hn : 0 < (n:ℝ)) (δ : ℝ) :
    -((meanLevel L δ * n * scaleLoss l u / (2*h^4))^2 /
       (2 * ((n:ℝ) * (change L * l * scaleLoss l u)^2))) =
      -colRate L δ * n / ((l:ℝ)^2 * h^8) := by
  have hℓ : 0 < (l:ℝ) := by positivity
  have hh' : 0 < h := by linarith
  have hk := change_pos hL
  have hm := scaleLoss_pos hl hu
  unfold colRate
  field_simp
  ring

theorem exp_loss_le_one (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (Y : Paint n j) (h : ℝ) :
    exp (-coupledLoss A T S R Y / (8*h^2)) ≤ 1 := by
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (coupledLoss_nn _ _ _ _ _)) (by positivity))

theorem column_exposure (hL : 1 ≤ L) (hδ : 0 < δ) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hu : 0 < u) (hn : 0 < (n:ℝ)) (hq : IsLaw q) (hq' : ∀ c, 1 ≤ h * q c)
    (hA : Bounded A L) (hT : ∀ e, |T e| ≤ u) (hv : v ≠ 0)
    (hsep : 2 * gap L * u^2 ≤ 1 - cos (markPhase v (fun d => T (d,a,b))))
    (hs : S.card = l) {R : Pairing n i}
    (hr : activeLevel δ * l * n / h^2 ≤ activeWeight A v S a R) :
    avg (iid q) (fun Y => exp (-coupledLoss A T S R Y / (8*h^2))) ≤
      2 * exp (-colRate L δ * n / ((l:ℝ)^2 * h^8)) +
      exp (-decayRate L δ * n * scaleLoss l u / h^6) := by
  have hmean := coupled_mean hL hh hl hu hq hq' hv hsep hA hs hr
  have hk := change_pos hL
  have hm := scaleLoss_pos hl hu
  have ha := meanLevel_pos hL hδ
  rw [← col_exponent hL hh hl hu hn δ]
  refine avg_expose hq _ (coupledLoss A T S R)
    (fun _ => change L * l * scaleLoss l u) (by positivity) (by positivity)
    (exp_pos _).le (fun y Y U he => coupled_change hL hu hT hA hs R y he)
    (by simp) (le_trans (le_of_eq (by ring)) hmean)
    (fun Y => exp_loss_le_one _ _ _ _ _ _) ?_
  intro Y hY
  rw [exp_le_exp]
  refine (div_le_div_of_nonneg_right (neg_le_neg hY) (by positivity)).trans_eq ?_
  unfold decayRate
  ring

end
end BlockLaws.High
