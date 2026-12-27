module

public import HamRows.Trace.Forms

/-!
# Lemma 5.2 (a), (c) of the article (`TraceMoments`)
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates Intercalates.Cov

variable {n : ℕ} {h : List (Perm (Fin n))}

/-! ## Expectations of forms in the centred indicators -/

theorem red (f : Fin n × Fin n → ℝ) (σ : Perm (Fin n)) :
    ∑ a, f a * ce h a σ = ∑ a ∈ edges (hostG h), f a * me ((n : ℝ) - h.length) a σ := by
  unfold edges
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold ce
  split_ifs <;> ring

theorem red2 (u : Fin n × Fin n → Fin n × Fin n → ℝ) (σ : Perm (Fin n)) : ∑ a, ∑ b, u a b * (ce h a σ * ce h b σ) =
    ∑ a ∈ edges (hostG h), ∑ b ∈ edges (hostG h), u a b * (me ((n : ℝ) - h.length) a σ * me ((n : ℝ) - h.length) b σ) := by
  have e : ∀ a, ∑ b, u a b * (ce h a σ * ce h b σ) = (∑ b ∈ edges (hostG h), u a b * me ((n : ℝ) - h.length) b σ) * ce h a σ := by
    intro a
    rw [← red, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl fun a _ => e a, red]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ => by ring

theorem red3 (u : Fin n × Fin n → Fin n × Fin n → Fin n × Fin n → ℝ) (σ : Perm (Fin n)) :
    ∑ a, ∑ b, ∑ c, u a b c * (ce h a σ * ce h b σ * ce h c σ) =
    ∑ a ∈ edges (hostG h), ∑ b ∈ edges (hostG h), ∑ c ∈ edges (hostG h),
      u a b c * (me ((n : ℝ) - h.length) a σ * me ((n : ℝ) - h.length) b σ * me ((n : ℝ) - h.length) c σ) := by
  have e : ∀ a b, ∑ c, u a b c * (ce h a σ * ce h b σ * ce h c σ) =
      (∑ c ∈ edges (hostG h), u a b c * me ((n : ℝ) - h.length) c σ) * (ce h a σ * ce h b σ) := by
    intro a b
    rw [← red, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b, red2]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun c _ => by ring

section
variable {Cm R b : ℝ} (n0 : (0 : ℝ) < n) (Cm0 : 0 ≤ Cm) (lem : Lists h ((n : ℝ) - h.length) Cm R)
include n0 Cm0 lem

theorem lin (b0 : 0 ≤ b) {w : Fin n × Fin n → ℝ} (hw : ∀ e, |w e| ≤ b) : |ex (hostG h) (fun σ => ∑ e, w e * ce h e σ)| ≤ b * Cm := by
  simp only [red]
  rw [ex_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ e ∈ edges (hostG h), |ex (hostG h) (fun σ => w e * me ((n : ℝ) - h.length) e σ)| ≤ b * (Cm / (n : ℝ) ^ 2) := by
    intro e he
    rw [ex_const_mul, abs_mul]
    exact mul_le_mul (hw e) (sig1 lem he) (abs_nonneg _) b0
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h1 := card_le_univ (edges (hostG h))
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  have h2 : ((edges (hostG h)).card : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem quad (b0 : 0 ≤ b) {u : Fin n × Fin n → Fin n × Fin n → ℝ} (hu : ∀ e f, |u e f| ≤ b) :
    |ex (hostG h) (fun σ => ∑ x, ∑ y, u x y * (ce h x σ * ce h y σ))| ≤ b * (Cm * (55 ^ 2 * n)) := by
  simp only [red2]
  rw [ex_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sig2 n0 Cm0 lem) b0)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [ex_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [ex_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hu x y) (abs_nonneg _)

theorem cub (b0 : 0 ≤ b) {u : Fin n × Fin n → Fin n × Fin n → Fin n × Fin n → ℝ} (hu : ∀ e f g, |u e f g| ≤ b) :
    |ex (hostG h) (fun σ => ∑ x, ∑ y, ∑ z, u x y z * (ce h x σ * ce h y σ * ce h z σ))| ≤ b * (Cm * (55 ^ 3 * (n : ℝ) ^ 2)) := by
  simp only [red3]
  rw [ex_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sig3 n0 Cm0 lem) b0)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [ex_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [ex_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [ex_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hu x y z) (abs_nonneg _)

theorem linsq (b0 : 0 ≤ b) {w : Fin n × Fin n → ℝ} (hw : ∀ e, |w e| ≤ b) :
    ex (hostG h) (fun σ => (∑ e, w e * ce h e σ) ^ 2) ≤ b ^ 2 * (Cm * (55 ^ 2 * n)) := by
  have e : (fun σ => (∑ e, w e * ce h e σ) ^ 2) = fun σ => ∑ x, ∑ y, (w x * w y) * (ce h x σ * ce h y σ) := by
    funext σ
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  refine (le_abs_self _).trans (quad n0 Cm0 lem (sq_nonneg b) fun x y => ?_)
  rw [abs_mul, sq]
  exact mul_le_mul (hw x) (hw y) (abs_nonneg _) b0

theorem quart (R1 : 1 ≤ R) {u : Fin n × Fin n → Fin n × Fin n → ℝ} (hu : ∀ e f, |u e f| ≤ 1) :
    ex (hostG h) (fun σ => (∑ x, ∑ y, u x y * (ce h x σ * ce h y σ)) ^ 2) ≤ Cm * (55 ^ 4 * ((n : ℝ) ^ 2 * R)) := by
  have e : (fun σ => (∑ x, ∑ y, u x y * (ce h x σ * ce h y σ)) ^ 2) = fun σ =>
      ∑ x ∈ edges (hostG h), ∑ y ∈ edges (hostG h), ∑ z ∈ edges (hostG h), ∑ w ∈ edges (hostG h), (u x y * u z w) *
        (me ((n : ℝ) - h.length) x σ * me ((n : ℝ) - h.length) y σ * (me ((n : ℝ) - h.length) z σ * me ((n : ℝ) - h.length) w σ)) := by
    funext σ
    rw [red2, sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by ring
  rw [e]
  refine le_trans ?_ (sig4 n0 Cm0 R1 lem)
  rw [ex_sum]
  refine sum_le_sum fun x _ => ?_
  rw [ex_sum]
  refine sum_le_sum fun y _ => ?_
  rw [ex_sum]
  refine sum_le_sum fun z _ => ?_
  rw [ex_sum]
  refine sum_le_sum fun w _ => ?_
  rw [ex_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hu x y) (abs_nonneg _) (hu z w))

end

/-! ## The entries of `P`, `P A°`, `P²` -/

section
variable {C : ℝ} (hh : Rect h) (hn : 0 < n) (ht : 1000 * h.length ≤ n) (C0 : 0 < C) (sp : Spec C h)
include hh hn ht

theorem half : (n : ℝ) / 2 ≤ (n : ℝ) - h.length := by
  have : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  linarith

theorem norm_row (c : Fin n) : Spectre.norm2 (fun s => Ac h c s) ≤ √n := by
  unfold Spectre.norm2
  refine Real.sqrt_le_sqrt ((sum_le_sum fun s _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Nrm.abs_Ac hh hn (by omega) c s)

theorem norm_col (s : Fin n) : Spectre.norm2 (fun c => Ac h c s) ≤ √n := by
  unfold Spectre.norm2
  refine Real.sqrt_le_sqrt ((sum_le_sum fun c _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Nrm.abs_Ac hh hn (by omega) c s)

theorem abs_PP (c d : Fin n) : |PP h c d| ≤ 2 := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj := half hh hn ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  unfold PP
  rw [abs_div, abs_of_pos j0, div_le_iff₀ j0]
  have : |∑ s, Ac h c s * Ac h d s| ≤ n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans (le_of_eq (by simp)))
    rw [abs_mul]
    exact mul_le_one₀ (Nrm.abs_Ac hh hn (by omega) c s) (abs_nonneg _) (Nrm.abs_Ac hh hn (by omega) d s)
  linarith

include C0 sp

theorem abs_PA (c s : Fin n) : |(PP h * AA h) c s| ≤ 2 * C * √n := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj := half hh hn ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  have e : (PP h * AA h) c s = (∑ d, ∑ s', Ac h d s * Ac h d s' * Ac h c s') / ((n : ℝ) - h.length) := by
    rw [Matrix.mul_apply, sum_div]
    refine sum_congr rfl fun d _ => ?_
    unfold PP AA
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl fun s' _ => by ring
  rw [e, abs_div, abs_of_pos j0, div_le_iff₀ j0]
  have a := sp (fun d => Ac h d s) (fun s' => Ac h c s')
  have q : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  have b := mul_le_mul (norm_col hh hn ht s) (norm_row hh hn ht c) (Det.norm2_nonneg _) (Real.sqrt_nonneg _)
  rw [q] at b
  have p : 0 ≤ C * √n := by positivity
  calc _ ≤ C * √n * (Spectre.norm2 (fun d => Ac h d s) * Spectre.norm2 fun s' => Ac h c s') := a
    _ ≤ C * √n * n := mul_le_mul_of_nonneg_left b p
    _ ≤ C * √n * (2 * ((n : ℝ) - h.length)) := mul_le_mul_of_nonneg_left (by linarith) p
    _ = _ := by ring

/-- The rows of `P`. -/
theorem row_PP (c : Fin n) : ∑ d, PP h c d ^ 2 ≤ 4 * C ^ 2 := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj := half hh hn ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = fun d => ∑ s, Ac h c s * Ac h d s := ⟨_, rfl⟩
  have a := sp v (fun s => Ac h c s)
  have e : ∑ d, ∑ s, v d * Ac h d s * Ac h c s = Spectre.norm2 v ^ 2 := by
    rw [Det.norm2_sq]
    refine sum_congr rfl fun d _ => ?_
    rw [sq]
    nth_rw 3 [hv]
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [e] at a
  have q : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  have v0 := Det.norm2_nonneg v
  have b : Spectre.norm2 v ≤ C * n := by
    have h1 := (le_abs_self _).trans a
    have h2 : C * √n * (Spectre.norm2 v * Spectre.norm2 fun s => Ac h c s) ≤ C * √n * (Spectre.norm2 v * √n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_row hh hn ht c) v0) (by positivity)
    have h3 : Spectre.norm2 v * Spectre.norm2 v ≤ C * n * Spectre.norm2 v := by
      calc _ = Spectre.norm2 v ^ 2 := by ring
        _ ≤ C * √n * (Spectre.norm2 v * √n) := h1.trans h2
        _ = C * (√n * √n) * Spectre.norm2 v := by ring
        _ = _ := by rw [q]
    rcases v0.eq_or_lt with z | z
    · rw [← z]; positivity
    · exact le_of_mul_le_mul_right h3 z
  have e2 : ∑ d, PP h c d ^ 2 = Spectre.norm2 v ^ 2 / ((n : ℝ) - h.length) ^ 2 := by
    rw [Det.norm2_sq, sum_div]
    refine sum_congr rfl fun d _ => ?_
    unfold PP
    rw [div_pow, hv]
  rw [e2, div_le_iff₀ (by positivity)]
  calc Spectre.norm2 v ^ 2 ≤ (C * n) ^ 2 := pow_le_pow_left₀ v0 b 2
    _ ≤ (C * (2 * ((n : ℝ) - h.length))) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) C0.le) 2
    _ = _ := by ring

theorem abs_P2 (c d : Fin n) : |(PP h * PP h) c d| ≤ 4 * C ^ 2 := by
  have sym : ∀ e, PP h e d = PP h d e := fun e => by
    unfold PP; congr 1; exact sum_congr rfl fun s _ => mul_comm _ _
  rw [Matrix.mul_apply]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun e => PP h c e) (fun e => PP h e d)
  have r1 := row_PP hh hn ht C0 sp c
  have r2 := row_PP hh hn ht C0 sp d
  simp only [← sym] at r2
  refine abs_le_of_sq_le_sq (cs.trans ?_) (by positivity)
  rw [sq (4 * C ^ 2)]
  exact mul_le_mul r1 r2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem abs_P2A (c s : Fin n) : |(PP h * PP h * AA h) c s| ≤ 4 * C ^ 2 * n := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 4 * C ^ 2) fun d _ => ?_).trans (le_of_eq (by simp; ring)))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Nrm.abs_Ac hh hn (by omega) d s)).trans (abs_P2 hh hn ht C0 sp c d)

theorem tr_P2 : |(PP h * PP h).trace| ≤ 4 * C ^ 2 * n :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 4 * C ^ 2) fun d _ => abs_P2 hh hn ht C0 sp d d).trans (le_of_eq (by simp; ring)))

theorem tr_P3 : |(PP h * (PP h * PP h)).trace| ≤ 8 * C ^ 2 * (n : ℝ) ^ 2 := by
  have row : ∀ c, |(PP h * (PP h * PP h)) c c| ≤ 8 * C ^ 2 * n := by
    intro c
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * (4 * C ^ 2)) fun d _ => ?_).trans (le_of_eq (by simp; ring)))
    rw [abs_mul]
    exact mul_le_mul (abs_PP hh hn ht c d) (abs_P2 hh hn ht C0 sp d c) (abs_nonneg _) (by norm_num)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => row d).trans (le_of_eq (by simp; ring)))

end

/-! ## The lemma -/

theorem traceMoments : TraceMoments := by
  intro C₁ C0
  obtain ⟨Cm, Cm0, n₀, L⟩ := lists
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = 4 * C₁ ^ 2 + 2 * (2 * C₁ * Cm) + Cm * 55 ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : ℝ, K = 8 * C₁ ^ 2 + 3 * (4 * C₁ ^ 2 * Cm) + 3 * (2 * C₁ * (Cm * 55 ^ 2)) + Cm * 55 ^ 3 := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K : ℝ, K = 3 * (4 * C₁ ^ 2) ^ 2 + 12 * ((2 * C₁) ^ 2 * (Cm * 55 ^ 2)) + 3 * (Cm * 55 ^ 4) := ⟨_, rfl⟩
  have K10 : 0 ≤ K1 := by rw [hK1]; positivity
  have K20 : 0 ≤ K2 := by rw [hK2]; positivity
  have K30 : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3, max n₀ 1, fun n hn h hh ht sp => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨La, Lr⟩ := L n ((le_max_left _ _).trans hn) h hh ht
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect hh) (by omega)
  have s1 : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left n0.le]; exact le_self_pow₀ n1 (by norm_num)
  have ss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have PA := abs_PA hh hn1 ht C0 sp
  have A1 := fun c s => Nrm.abs_Ac hh hn1 (by omega) c s
  have PA0 : 0 ≤ 2 * C₁ * √(n : ℝ) := by positivity
  have u1 : ∀ a b : Fin n × Fin n, |AA h b.1 a.2 * AA h a.1 b.2| ≤ 1 := fun a b => by
    rw [abs_mul]; exact mul_le_one₀ (A1 _ _) (abs_nonneg _) (A1 _ _)
  -- first moments of the linear and quadratic parts
  have l2 := lin n0 Cm0 La PA0 (w := fun e => (PP h * AA h) e.1 e.2) fun e => PA e.1 e.2
  have q2 := quad n0 Cm0 La zero_le_one (u := fun a b => AA h b.1 a.2 * AA h a.1 b.2) u1
  refine ⟨?_, ?_, fun reg => ?_⟩
  · rw [ex_congr fun σ hσ => Tr_two hh hn1 hσ, ex_add, ex_sub, ex_const ne, ex_const_mul]
    have p := tr_P2 hh hn1 ht C0 sp
    have h1 : |ex (hostG h) (fun σ => ∑ e : Fin n × Fin n, (PP h * AA h) e.1 e.2 * ce h e σ)| ≤ 2 * C₁ * Cm * n := by
      refine l2.trans ?_
      calc 2 * C₁ * √n * Cm = 2 * C₁ * Cm * √n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by positivity)
    have key : K1 * n ≤ (K1 + K2 + K3) * n := mul_le_mul_of_nonneg_right (by linarith) n0.le
    refine le_trans ?_ key
    rw [hK1]
    rw [abs_le] at p h1 q2 ⊢
    constructor <;> nlinarith
  · rw [ex_congr fun σ hσ => Tr_three hh hn1 hσ, ex_add, ex_sub, ex_add, ex_const ne, ex_const_mul, ex_const_mul]
    have p := tr_P3 hh hn1 ht C0 sp
    have nn : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ n1 (by norm_num)
    have h1 := lin n0 Cm0 La (b := 4 * C₁ ^ 2 * n) (by positivity) (w := fun e => (PP h * PP h * AA h) e.1 e.2)
      fun e => abs_P2A hh hn1 ht C0 sp e.1 e.2
    have h1' : |ex (hostG h) (fun σ => ∑ e : Fin n × Fin n, (PP h * PP h * AA h) e.1 e.2 * ce h e σ)| ≤ 4 * C₁ ^ 2 * Cm * (n : ℝ) ^ 2 := by
      refine h1.trans ?_
      calc 4 * C₁ ^ 2 * n * Cm = 4 * C₁ ^ 2 * Cm * n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left nn (by positivity)
    have h2 := quad n0 Cm0 La PA0 (u := fun a b => (PP h * AA h) b.1 a.2 * AA h a.1 b.2) fun a b => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (A1 _ _)).trans (PA _ _)
    have h2' : |ex (hostG h) (fun σ => ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, (PP h * AA h) b.1 a.2 * AA h a.1 b.2 * (ce h a σ * ce h b σ))| ≤
        2 * C₁ * (Cm * 55 ^ 2) * (n : ℝ) ^ 2 := by
      refine h2.trans ?_
      calc 2 * C₁ * √n * (Cm * (55 ^ 2 * n)) = 2 * C₁ * (Cm * 55 ^ 2) * (√n * n) := by ring
        _ ≤ 2 * C₁ * (Cm * 55 ^ 2) * (n * n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 n0.le) (by positivity)
        _ = _ := by ring
    have h3 := cub n0 Cm0 La zero_le_one (u := fun a b c => AA h c.1 a.2 * AA h a.1 b.2 * AA h b.1 c.2) fun a b c => by
      rw [abs_mul, abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (A1 _ _) (abs_nonneg _) (A1 _ _)) (abs_nonneg _) (A1 _ _)
    have key : K2 * (n : ℝ) ^ 2 ≤ (K1 + K2 + K3) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine le_trans ?_ key
    rw [hK2]
    rw [abs_le] at p h1' h2' h3 ⊢
    constructor <;> linarith
  · have Lr := Lr reg
    obtain ⟨R1, RN⟩ := Rn_bd hn1
    have pw : (n : ℝ) ^ 2 * Rn n = (n : ℝ) ^ (13 / 5 : ℝ) := by
      unfold Rn
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add n0]; norm_num
    have l := linsq n0 Cm0 Lr PA0 (w := fun e => (PP h * AA h) e.1 e.2) fun e => PA e.1 e.2
    have q := quart n0 Cm0 Lr R1 (u := fun a b => AA h b.1 a.2 * AA h a.1 b.2) u1
    have p := tr_P2 hh hn1 ht C0 sp
    have p2 : (PP h * PP h).trace ^ 2 ≤ (4 * C₁ ^ 2 * n) ^ 2 := sq_le_sq' (abs_le.1 p).1 (abs_le.1 p).2
    have bound : ∀ σ ∈ matchings (hostG h), Tr 2 h σ ^ 2 ≤ (3 * (PP h * PP h).trace ^ 2 +
        12 * (∑ e : Fin n × Fin n, (PP h * AA h) e.1 e.2 * ce h e σ) ^ 2) +
          3 * (∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, AA h b.1 a.2 * AA h a.1 b.2 * (ce h a σ * ce h b σ)) ^ 2 := by
      intro σ hσ
      rw [Tr_two hh hn1 hσ]
      generalize (PP h * PP h).trace = x
      generalize ∑ e : Fin n × Fin n, (PP h * AA h) e.1 e.2 * ce h e σ = y
      generalize ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, AA h b.1 a.2 * AA h a.1 b.2 * (ce h a σ * ce h b σ) = z
      nlinarith [sq_nonneg (x + 2 * y), sq_nonneg (x - z), sq_nonneg (2 * y + z)]
    refine (ex_mono bound).trans ?_
    rw [ex_add, ex_add, ex_const ne, ex_const_mul, ex_const_mul, ← pw]
    have nn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Rn n := le_mul_of_one_le_right (sq_nonneg _) R1
    have key : K3 * ((n : ℝ) ^ 2 * Rn n) ≤ (K1 + K2 + K3) * ((n : ℝ) ^ 2 * Rn n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine le_trans ?_ key
    have a1 : (4 * C₁ ^ 2 * n) ^ 2 ≤ (4 * C₁ ^ 2) ^ 2 * ((n : ℝ) ^ 2 * Rn n) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left nn (by positivity)
    have a2 : (2 * C₁ * √n) ^ 2 * (Cm * (55 ^ 2 * n)) ≤ (2 * C₁) ^ 2 * (Cm * 55 ^ 2) * ((n : ℝ) ^ 2 * Rn n) := by
      calc _ = (2 * C₁) ^ 2 * (Cm * 55 ^ 2) * (√(n : ℝ) ^ 2 * n) := by ring
        _ = (2 * C₁) ^ 2 * (Cm * 55 ^ 2) * (n : ℝ) ^ 2 := by rw [ss]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left nn (by positivity)
    rw [hK3]
    linarith

end HamRows.Trc
