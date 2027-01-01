module

public import Splitting.Assemble

@[expose] public section

/-! # Simultaneous law with no large colour -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w m : ℕ} {C : ℝ}

/-- Keep the other colours and give the complement to b. -/
def fill (b : Fin m) (f : Fin m → E → ℝ) (e : E) (i : Fin m) : ℝ :=
  if i = b then 1 - ∑ j ∈ univ.erase b, f j e else f i e

theorem fill_ne {b i : Fin m} (hi : i ≠ b) (f : Fin m → E → ℝ) (e : E) :
    fill b f e i = f i e := if_neg hi

theorem fill_b (b : Fin m) (f : Fin m → E → ℝ) (e : E) :
    fill b f e b = 1 - ∑ i ∈ univ.erase b, f i e := if_pos rfl

theorem fill_total (b : Fin m) (f : Fin m → E → ℝ) (e : E) :
    ∑ i, fill b f e i = 1 := by
  rw [← add_sum_erase _ _ (mem_univ b), fill_b,
    sum_congr rfl (fun i hi => fill_ne (mem_erase.mp hi).1 f e), sub_add_cancel]

theorem fill_stars {k : Fin m → ℕ} (hreg : regular A ρ) (hs : ∑ i, k i = ρ)
    {f : Fin m → E → ℝ} (hf : ∀ i v, starSum A (f i) v = (k i : ℝ)) (b i : Fin m) (v : V) :
    starSum A (fun e => fill b f e i) v = (k i : ℝ) := by
  by_cases hi : i = b
  · subst i
    simp only [starSum, fill_b, sum_sub_distrib, sum_const, hreg v, nsmul_eq_mul, mul_one]
    rw [sum_comm]
    have h : (∑ i ∈ univ.erase b, ∑ e ∈ star A v, f i e) =
        ∑ i ∈ univ.erase b, (k i : ℝ) := sum_congr rfl fun i _ => hf i v
    rw [h, ← hs, Nat.cast_sum, ← add_sum_erase _ _ (mem_univ b), add_sub_cancel_right]
  · simpa only [fill_ne hi] using hf i v

/-- Range of the blended weight. -/
theorem blend_bounds (hs : Scale n r) (hg : Geometry A n ρ q w) {ok : ℕ → Prop}
    {Γ : Gauges A ok} {s : Stage V E r} (h : s.Valid C n q A Γ) {W : E → ℝ}
    (hW : Balanced A n ρ q w s W) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (∀ e ∈ active A s.X, l * (1 / 2 - 75 / (r : ℝ) ^ 3) ≤
        blend A q w ρ (retained A s.X s.B) W l e ∧
      blend A q w ρ (retained A s.X s.B) W l e ≤ 1 + l / 2 + 76 / (r : ℝ) ^ 3) ∧
    ∀ e ∈ retained A s.X s.B,
      |blend A q w ρ (retained A s.X s.B) W l e - 1| ≤ 76 / (r : ℝ) ^ 3 := by
  have hρ := hg.degree_pos hs.n_pos
  have hρ' : (ρ : ℝ) ≠ 0 := by positivity
  have hr : (0 : ℝ) < r := by exact_mod_cast hs.r_pos
  have t0 : 0 < 1 / (r : ℝ) ^ 3 := by positivity
  have e75 : 75 / (r : ℝ) ^ 3 = 75 * (1 / (r : ℝ) ^ 3) := by ring
  have e76 : 76 / (r : ℝ) ^ 3 = 76 * (1 / (r : ℝ) ^ 3) := by ring
  rw [e75, e76]
  have mean (e : E) (he : e ∈ active A s.X) :
      |meanWeight A q w ρ (retained A s.X s.B) e - factor A s.X s.B e / 2| ≤
        75 * (1 / (r : ℝ) ^ 3) := by
    have := mean_bound hs hg h le_rfl e he
    rwa [div_self hρ', mul_one, e75] at this
  constructor
  · intro e he
    obtain ⟨m₁, m₂⟩ := abs_le.mp (mean e he)
    obtain ⟨f₁, f₂⟩ := active_factor hg.three s.B he
    have w₁ := hW.nonneg e
    have w₂ := hW.upper e
    unfold blend
    constructor
    · have h₁ : 0 ≤ (1 - l) * W e := mul_nonneg (by linarith) w₁
      have h₂ := mul_le_mul_of_nonneg_left (show 1 / 2 - 75 * (1 / (r : ℝ) ^ 3) ≤
        meanWeight A q w ρ (retained A s.X s.B) e by linarith) h0
      linarith
    · have h₁ := mul_le_mul_of_nonneg_left w₂ (show 0 ≤ 1 - l by linarith)
      have h₂ := mul_le_mul_of_nonneg_left (show meanWeight A q w ρ (retained A s.X s.B) e ≤
        3 / 2 + 75 * (1 / (r : ℝ) ^ 3) by linarith) h0
      nlinarith
  · intro e he
    obtain ⟨m₁, m₂⟩ := abs_le.mp (mean e (retained_active hg.three _ _ he))
    rw [retained_factor hg.three he] at m₁ m₂
    obtain ⟨w₁, w₂⟩ := abs_le.mp (hW.near e he)
    unfold blend
    rw [abs_le]
    constructor <;> nlinarith

theorem assembly : Assembly := by
  intro α hα
  set a := min α 1 with hadef
  have a0 : 0 < a := lt_min hα one_pos
  have a1 : a ≤ 1 := min_le_right _ _
  have aα : a ≤ α := min_le_left _ _
  have asq : a ^ 2 ≤ a := by nlinarith
  have asq0 : 0 < a ^ 2 := by positivity
  refine ⟨a ^ 2 / 8, by positivity, by linarith, fun m hm η hη => ?_⟩
  refine ⟨max (colorOrder (a ^ 2 / 8) m η) ⌈1000 * ((m : ℝ) + 1) / a ^ 2⌉₊, ?_⟩
  intro V E _ _ _ _ A n r ρ q w ok Γ C s W k hs hr hc hg h0 har hF hW hk
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  have hρ := hg.degree_pos hs.n_pos
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hβ : 0 < a ^ 2 / 8 := by positivity
  let b : Fin m := ⟨0, by omega⟩
  have hkβ : Sizes (a ^ 2 / 8) ρ ok k := ⟨hk.1, fun i =>
    ⟨(mul_le_mul_of_nonneg_right (by linarith) hρ'.le).trans (hk.2 i).1, (hk.2 i).2⟩⟩
  have hu := Colors.budget hs hβ hη hr₁
  have r0 : (0 : ℝ) < r := by exact_mod_cast hs.r_pos
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hs.r_pos
  set t := 1 / (r : ℝ) ^ 3 with ht
  have t0 : 0 < t := by positivity
  have hmt : 1000 * ((m : ℝ) + 1) * t ≤ a ^ 2 := by
    have h₁ := (div_le_iff₀ asq0).mp (Nat.ceil_le.mp hr₂)
    have h₂ : (r : ℝ) ≤ (r : ℝ) ^ 3 := le_self_pow₀ r1 (by decide)
    rw [ht, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have tm : (m : ℝ) * t ≤ a ^ 2 / 1000 := by nlinarith
  have tt : t ≤ a ^ 2 / 1000 := by nlinarith [mul_nonneg m0 t0.le]
  let G := retained A s.X s.B
  choose f f₁ f₂ f₃ f₄ using fun i => colour hs hc hg har hF hW (a / 4) (hk.2 i).2
  obtain ⟨range, near⟩ := blend_bounds hs hg hF.toValid hW (l := a / 4) (by positivity)
    (by linarith)
  let κ (i : Fin m) : ℝ := (k i : ℝ) / ρ
  have κa (i) : a ≤ κ i := by
    rw [le_div_iff₀ hρ']
    exact (mul_le_mul_of_nonneg_right aα hρ'.le).trans (hk.2 i).1
  have κ0 (i) : 0 ≤ κ i := a0.le.trans (κa i)
  have κsum : κ b + ∑ i ∈ univ.erase b, κ i = 1 := by
    rw [add_sum_erase _ _ (mem_univ b)]
    exact Colors.shares_sum hkβ hρ
  have κrest : 0 ≤ ∑ i ∈ univ.erase b, κ i := sum_nonneg fun i _ => κ0 i
  have κ1 (i) : κ i ≤ 1 :=
    (single_le_sum (f := κ) (fun j _ => κ0 j) (mem_univ i)).trans_eq (Colors.shares_sum hkβ hρ)
  have e75 : 75 / (r : ℝ) ^ 3 = 75 * t := by rw [ht]; ring
  have e76 : 76 / (r : ℝ) ^ 3 = 76 * t := by rw [ht]; ring
  have cards : ((univ.erase b).card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ (univ.erase b)).trans_eq (Fintype.card_fin m)
  have low (e : E) (he : e ∈ active A s.X) (i : Fin m) : a ^ 2 / 8 / 4 ≤ fill b f e i := by
    by_cases hi : i = b
    · subst hi
      rw [fill_b]
      have step (i : Fin m) : f i e ≤ κ i * (1 + a / 8 + 76 * t) + t := by
        have h₁ := (abs_le.mp (f₃ i e)).2
        have h₂ := (range e he).2
        rw [e76] at h₂
        have h₃ := mul_le_mul_of_nonneg_left h₂ (κ0 i)
        change f i e - κ i * _ ≤ t at h₁
        nlinarith
      have h₁ : ∑ i ∈ univ.erase b, f i e ≤
          (∑ i ∈ univ.erase b, κ i) * (1 + a / 8 + 76 * t) + m * t := by
        refine (sum_le_sum fun i _ => step i).trans ?_
        rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right cards t0.le) _
      have h₂ : ∑ i ∈ univ.erase b, κ i ≤ 1 - a := by linarith [κa b]
      have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1 + a / 8 + 76 * t by positivity)
      nlinarith
    · rw [fill_ne hi]
      have h₁ := (abs_le.mp (f₃ i e)).1
      have h₂ := (range e he).1
      rw [e75] at h₂
      change -t ≤ f i e - κ i * _ at h₁
      have h₃ : a / 4 * (3 / 8) ≤ blend A q w ρ G W (a / 4) e := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h₂
        linarith
      have h₄ := mul_le_mul (κa i) h₃ (by positivity) (κ0 i)
      nlinarith
  have hlaw : Law A n r ρ (a ^ 2 / 8) k b (active A s.X) G (fill b f) := {
    nonneg := fun e i => by
      by_cases he : e ∈ active A s.X
      · exact le_trans (by positivity) (low e he i)
      · by_cases hi : i = b <;> simp [fill, hi, f₂ _ e he]
    total := fill_total b f
    lower := low
    zero := fun e he i hi => (fill_ne hi f e).trans (f₂ i e he)
    stars := fill_stars hg.reg hk.1 f₁ b
    typical := by
      have one (i : Fin m) (e : E) (he : e ∈ G) : |f i e - κ i| ≤ 100 / (r : ℝ) ^ 3 := by
        have h₁ := f₃ i e
        have h₂ := near e he
        rw [e76] at h₂
        have h₃ : |κ i * blend A q w ρ G W (a / 4) e - κ i| ≤ 76 * t := by
          rw [show κ i * blend A q w ρ G W (a / 4) e - κ i =
            κ i * (blend A q w ρ G W (a / 4) e - 1) by ring, abs_mul, abs_of_nonneg (κ0 i)]
          exact (mul_le_mul (κ1 i) h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h₄ := abs_sub_le (f i e) (κ i * blend A q w ρ G W (a / 4) e) (κ i)
        change |f i e - κ i * _| ≤ t at h₁
        rw [show 100 / (r : ℝ) ^ 3 = 100 * t by rw [ht]; ring]
        linarith
      intro e he i
      by_cases hi : i = b
      · subst hi
        have h : fill b f e b - κ b = -(∑ j ∈ univ.erase b, (f j e - κ j)) := by
          rw [fill_b, sum_sub_distrib]
          linarith
        change |fill b f e b - κ b| ≤ _
        rw [h, abs_neg]
        exact (abs_sum_le_sum_abs _ _).trans
          ((sum_le_sum fun j _ => one j e he).trans (Colors.error_sum b r))
      · rw [fill_ne hi]
        exact (one i e he).trans (Colors.one_error b r)
    phases := fun i hi φ hφ => by simpa only [fill_ne hi] using f₄ i φ hφ }
  exact ⟨s.X, G, common hs hc hg hF h0, b, fill b f, hlaw, Colors.price (a ^ 2 / 8) η G,
    Colors.pointwise hβ hη hkβ hρ hu hlaw,
    Colors.total_price hβ hs hg (common hs hc hg hF h0) hu⟩

end Splitting

end
