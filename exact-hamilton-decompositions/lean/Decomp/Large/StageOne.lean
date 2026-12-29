module

public import Decomp.Large.Union

@[expose] public section

/-!
# The reservoir, first stage

The sizes (`Sz`), and the choice of the copies, completed to a regular graph `K₁` (`stage_one`).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator

lemma small_pow {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1 / 10000) (k : ℕ) (hk : 1 ≤ k) : y ^ k ≤ 1 / 10000 := by
  calc y ^ k ≤ y ^ 1 := pow_le_pow_of_le_one y0.le (by linarith) hk
    _ ≤ _ := by rw [pow_one]; exact y1

/-- A graph of positive degree has a vertex in `I`. -/
lemma side_nonempty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {I J : Finset V} (hS : Shape G I J) (hG : IsRegular G d) (d0 : 0 < d) : I.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rcases hS.mem v with h | h
  · exact ⟨v, h⟩
  · obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hG v]; exact d0)
    exact ⟨y, (hS.side (show G.Adj v y from hy).symm).2 h⟩

/-- A bound for the size of the pattern; the statement avoids any computation with the number of vertices. -/
lemma exists_size (P : Type) [Fintype P] : ∃ κ : ℕ, (∀ s : Finset (P × P), #s ≤ κ) ∧ ∀ z : ℝ, 16 * (κ : ℝ) ≤ z → 16 * (Fintype.card P : ℝ) ^ 2 ≤ z := by
  refine ⟨Fintype.card P ^ 2, fun s => ?_, fun z hz => ?_⟩
  · rw [pow_two, ← Fintype.card_prod]; exact card_le_univ _
  · push_cast at hz; exact hz

/-- The relations between the sizes: `x = w`, `y = 1 / w`, `γ` is the gap, `c` the number of copies at each vertex, `κ` bounds the size of the pattern. -/
structure Sz (κ θ c d : ℕ) (x y γ : ℝ) : Prop where
  x0 : 0 < x
  y0 : 0 < y
  xy : x * y = 1
  y1 : y ≤ 1 / 10000
  κy : (2 * κ + 8) * y ≤ 1 / 100
  xκ : 1000 * ((κ : ℝ) + 10) ≤ x
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  F1 : (c : ℝ) * γ ^ 2 * y ^ 20 = x ^ θ
  xθ : 1 ≤ x ^ θ
  dF : (c : ℝ) ≤ d * γ ^ 2 * y ^ 30
  c0 : 0 < c
  d0 : 0 < d

namespace Sz

variable {κ θ c d : ℕ} {x y γ : ℝ} (h : Sz κ θ c d x y γ)

include h

lemma F1' : (1 : ℝ) ≤ c * γ ^ 2 * y ^ 20 := by rw [h.F1]; exact h.xθ

lemma cr0 : (0 : ℝ) < c := by exact_mod_cast h.c0

lemma dr0 : (0 : ℝ) < d := by exact_mod_cast h.d0

lemma γ2 : γ ^ 2 ≤ γ := by nlinarith [h.γ0, h.γ1]

lemma ypos (k : ℕ) : 0 < y ^ k := pow_pos h.y0 k

lemma yp (k : ℕ) (hk : 1 ≤ k) : y ^ k ≤ 1 / 10000 := small_pow h.y0 h.y1 k hk

lemma dF' : (c : ℝ) ≤ d * γ * y ^ 30 := h.dF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.γ2 h.dr0.le) (h.ypos 30).le)

lemma dF'' : (c : ℝ) ≤ d * y ^ 30 := h.dF'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.dr0.le h.γ1) (h.ypos 30).le)

lemma xc' : x ≤ c * γ ^ 2 * y ^ 19 := by
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * (c * γ ^ 2 * y ^ 20) := mul_le_mul_of_nonneg_left h.F1' h.x0.le
    _ = c * γ ^ 2 * y ^ 19 * (x * y) := by ring
    _ = _ := by rw [h.xy, mul_one]

lemma xc : x ≤ c * y ^ 19 := h.xc'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.cr0.le (h.γ2.trans h.γ1)) (h.ypos 19).le)

lemma κy1 : κ * y ≤ 1 / 1000 := by
  have h1 := mul_le_mul_of_nonneg_right h.xκ h.y0.le
  rw [h.xy] at h1
  nlinarith [h.y0]

lemma c1 : (1 : ℝ) ≤ c := by exact_mod_cast h.c0

lemma cd1 : (c : ℝ) ≤ d * (1 / 10000) := h.dF''.trans (mul_le_mul_of_nonneg_left (h.yp 30 (by norm_num)) h.dr0.le)

/-- Graphs of degree at most a constant times `c` are small. -/
lemma small {m : ℕ} (hm : (m : ℝ) ≤ (2 * κ + 8) * c) : (m : ℝ) ≤ d / 10 ∧ m < d ∧ 2 * m / (d - m : ℕ) ≤ γ * y ^ 2 / 10 := by
  have dr0 := h.dr0
  have γ0 := h.γ0
  have ypos := h.ypos
  have h1 : (m : ℝ) ≤ d * γ * y ^ 29 := by
    calc (m : ℝ) ≤ (2 * κ + 8) * c := hm
      _ ≤ (2 * κ + 8) * (d * γ * y ^ 30) := mul_le_mul_of_nonneg_left h.dF' (by positivity)
      _ = d * γ * y ^ 29 * ((2 * κ + 8) * y) := by ring
      _ ≤ d * γ * y ^ 29 * 1 := mul_le_mul_of_nonneg_left (by linarith [h.κy]) (mul_nonneg (by positivity) (ypos 29).le)
      _ = _ := mul_one _
  have h3 : (m : ℝ) ≤ d / 10 := by
    have : d * γ * y ^ 29 ≤ d * 1 * (1 / 10000) := mul_le_mul (mul_le_mul_of_nonneg_left h.γ1 dr0.le) (h.yp 29 (by norm_num)) (ypos 29).le (by positivity)
    linarith
  have h4 : m < d := by
    have : (m : ℝ) < d := by linarith
    exact_mod_cast this
  refine ⟨h3, h4, ?_⟩
  rw [Nat.cast_sub h4.le, div_le_iff₀ (by linarith)]
  have p2 := ypos 2
  have h5 : d * γ * y ^ 29 = d * (γ * y ^ 2) * y ^ 27 := by ring
  have h6 : d * (γ * y ^ 2) * y ^ 27 ≤ d * (γ * y ^ 2) * (1 / 10000) := mul_le_mul_of_nonneg_left (h.yp 27 (by norm_num)) (by positivity)
  have h7 : γ * y ^ 2 / 10 * (d * (9 / 10)) ≤ γ * y ^ 2 / 10 * (d - m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : 0 < d * (γ * y ^ 2) := by positivity
  linarith

end Sz

set_option maxHeartbeats 1600000 in
/-- **First stage**: the copies, completed to a regular graph. -/
theorem stage_one {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {κ θ c d w rb : ℕ} {y γ : ℝ} {G : SimpleGraph V} {I J : Finset V} {ν : (Vertex → V) → ℝ}
    (H : Sz κ θ c d w y γ) (hκ : ∀ s : Finset (Vertex × Vertex), #s ≤ κ) (hκ' : ∀ z : ℝ, 16 * (κ : ℝ) ≤ z → 16 * (Fintype.card Vertex : ℝ) ^ 2 ≤ z)
    (hN2 : (2 * Fintype.card V : ℝ) ≤ Real.exp w) (hS : Shape G I J) (hr : IsRegular G d) (gapG : HasBlockGap (walkMatrix G d) I J γ) (hν : ExactLaw (γ * y ^ 20) G d I J ν)
    (rbr : (rb : ℝ) = c * y ^ 2) :
    ∃ (Arr : Finset (Vertex × Vertex)) (side : Vertex → Finset V) (Φ : Fin (#I * c) → Vertex → V) (K₁ : SimpleGraph V) (kk : ℕ), Pat d I J (γ * y ^ 20) ν Arr side ∧
      Family #I c d w (γ * y ^ 20) (γ * y ^ 5) Arr side ν G Φ ∧ K₁ ≤ G ∧ IsRegular K₁ kk ∧ (∀ j, ∀ a ∈ Arr, K₁.Adj (Φ j a.1) (Φ j a.2)) ∧ 0 < (#Arr : ℝ) ∧
      #Arr * (c : ℝ) ≤ kk ∧ (kk : ℝ) ≤ 2 * (κ + 1) * c ∧ ∀ S ⊆ I, ∀ T ⊆ J, ∀ β : ℝ, 0 ≤ β → LocalNormLE (walkMatrix G d) S T β → ∀ f g : V → ℝ,
        ∑ x ∈ S, ∑ y ∈ T, ones K₁.Adj x y * (|f x| * |g y|) ≤
          (2 * √(2 * (#Arr * (2 * c * β + 2 * w)) * (2 * #Arr * c)) + 2 * rb) * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  set x : ℝ := (w : ℝ) with hx
  have x0 := H.x0
  have y0 := H.y0
  have xy := H.xy
  have y1 := H.y1
  have γ0 := H.γ0
  have γ1 := H.γ1
  have γ2 := H.γ2
  have F1 := H.F1
  have F1' := H.F1'
  have dF := H.dF
  have dF' := H.dF'
  have dF'' := H.dF''
  have c0 := H.c0
  have d0 := H.d0
  have cr0 := H.cr0
  have dr0 := H.dr0
  have c1 := H.c1
  have cd1 := H.cd1
  have xc := H.xc
  have yp := H.yp
  have ypos := H.ypos
  have κy1 := H.κy1
  have κ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have w1 : 1 ≤ w := by
    have : (1 : ℝ) ≤ w := by linarith [H.xκ]
    exact_mod_cast this
  have hI := side_nonempty hS hr d0
  have hI0 : 0 < #I := card_pos.2 hI
  -- the pattern
  obtain ⟨Arr, side, P⟩ := exists_pat hS hI hν
  have hcIJ : #I = #J := by
    obtain ⟨α, hα⟩ := P.nonempty
    rw [← (P.one α hα).2, P.card]
  have adjA : ∀ φ, ν φ ≠ 0 → ∀ α ∈ Arr, G.Adj (φ α.1) (φ α.2) := fun φ h α hα => (P.arc α hα).elim (fun h' => hν.edge φ h _ _ h') fun h' => (hν.edge φ h _ _ h').symm
  have n0 : 0 < #Arr := card_pos.2 P.nonempty
  have nκ : (#Arr : ℝ) ≤ κ := by
    exact_mod_cast hκ Arr
  set n : ℝ := (#Arr : ℝ) with hn
  have nr0 : 0 < n := by rw [hn]; exact_mod_cast n0
  have ny : n * y ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right nκ y0.le).trans κy1
  have ny0 : 0 < n * y := by positivity
  set ε := γ * y ^ 5 with hε
  have e0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 10000 := by
    calc γ * y ^ 5 ≤ 1 * y ^ 5 := mul_le_mul_of_nonneg_right γ1 (ypos 5).le
      _ ≤ _ := by rw [one_mul]; exact yp 5 (by norm_num)
  set τ := γ * y ^ 20 with hτ
  have τ0 : 0 < τ := by positivity
  have cd : (c : ℝ) / d ≤ γ * y ^ 30 := by rw [div_le_iff₀ dr0]; linarith
  -- the copies
  obtain ⟨Φ, hF⟩ := copies (w := w) (c := c) P.law adjA P.card P.nonempty hI0 d0 τ0 hN2 (by
      refine hκ' _ ?_
      have := Real.add_one_le_exp x
      linarith [H.xκ]) e0 (by linarith) (by
      rw [hε]
      calc x ≤ c * γ ^ 2 * y ^ 19 := H.xc'
        _ ≤ c * γ ^ 2 * y ^ 10 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one y0.le (by linarith) (by norm_num)) (by positivity)
        _ = _ := by ring) (by
      rw [← hn, hε, hτ]
      have h1 : 2 * n ^ 2 * (4 * (c / d) + 2 * x * (γ * y ^ 20)) ≤ 2 * n ^ 2 * (4 * (γ * y ^ 30) + 2 * x * (γ * y ^ 20)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      have h2 : 2 * n ^ 2 * (4 * (γ * y ^ 30) + 2 * x * (γ * y ^ 20)) = γ * y ^ 5 * ((n * y) ^ 2 * (8 * y ^ 23 + 4 * (x * y) * y ^ 12)) := by ring
      rw [h2, xy]
      have h3 : (n * y) ^ 2 ≤ 1 := by nlinarith
      have h4 := yp 23 (by norm_num)
      have h5 := yp 12 (by norm_num)
      have h6 : (n * y) ^ 2 * (8 * y ^ 23 + 4 * 1 * y ^ 12) ≤ 1 * (1 / 2) := mul_le_mul h3 (by linarith) (by positivity) zero_le_one
      calc _ ≤ γ * y ^ 5 * (1 * (1 / 2)) := mul_le_mul_of_nonneg_left h6 e0.le
        _ = _ := by ring)
  have sqdw : 6 * √(d * x) ≤ d * γ * y ^ 3 := by
    have h1 : √(d * x) ≤ d * γ * y ^ 3 / 6 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : (1 : ℝ) ≤ d * γ ^ 2 * y ^ 30 := c1.trans dF
      have h3 : 36 * y ^ 23 ≤ 1 := by linarith [yp 23 (by norm_num)]
      have h4 : 36 ≤ d * γ ^ 2 * y ^ 7 := by
        have h5 : d * γ ^ 2 * y ^ 7 * (36 * y ^ 23) ≤ d * γ ^ 2 * y ^ 7 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith
      have h6 : 36 * x ≤ d * γ ^ 2 * y ^ 6 := by
        calc 36 * x ≤ d * γ ^ 2 * y ^ 7 * x := mul_le_mul_of_nonneg_right h4 x0.le
          _ = d * γ ^ 2 * y ^ 6 * (x * y) := by ring
          _ = _ := by rw [xy, mul_one]
      have h7 := mul_le_mul_of_nonneg_left h6 dr0.le
      calc (d : ℝ) * x = d * (36 * x) / 36 := by ring
        _ ≤ d * (d * γ ^ 2 * y ^ 6) / 36 := div_le_div_of_nonneg_right h7 (by norm_num)
        _ = _ := by ring
    linarith
  have dγ0 : 0 < d * γ := by positivity
  obtain ⟨B, μ, hB⟩ : ∃ B μ, Base G d I J B μ (d * γ / 4) (6 * √(d * w)) := by
    rcases hS with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · obtain ⟨B, hB⟩ := base_one (a := 0) hr gapG w1 d0 hN2 (by
        have h3 := yp 3 (by norm_num)
        have h4 : d * γ * y ^ 3 ≤ d * γ * (1 / 10000) := mul_le_mul_of_nonneg_left h3 dγ0.le
        linarith)
      exact ⟨B, 2, hB⟩
    · obtain ⟨B, hB⟩ := base_two (er := 6 * √(d * w)) hr h1 h2 gapG γ0.le (by positivity) d0
      exact ⟨B, 1, hB⟩
  have μ1 : (1 : ℝ) ≤ μ := by rcases hB.mu with h | h <;> rw [h] <;> norm_num
  have μ2 : (μ : ℝ) ≤ 2 := by rcases hB.mu with h | h <;> rw [h] <;> norm_num
  have rb0 : (0 : ℝ) < rb := by rw [rbr]; positivity
  have rbc : (rb : ℝ) ≤ c := by rw [rbr]; exact mul_le_of_le_one_right cr0.le (by linarith [yp 2 (by norm_num)])
  obtain ⟨K₁, k1, k2, k3, k4⟩ := core (rb := rb) hB P.law P.one P.anti hcIJ hν.injective adjA hF n0 c0 w1 (by linarith) d0 (by positivity)
    (by have : (4 * rb : ℝ) ≤ d := by linarith
        exact_mod_cast this)
    (by
      rw [← hn]
      have h1 : 64 * n * y ^ 30 ≤ 1 := by
        have : 64 * n * y ^ 30 = 64 * (n * y) * y ^ 29 := by ring
        rw [this]; nlinarith [yp 29 (by norm_num), ypos 29]
      have h2 : 16 * (n * c) ≤ 16 * n * (d * γ * y ^ 30) := by have := mul_le_mul_of_nonneg_left dF' (by positivity : 0 ≤ 16 * n)
                                                               linarith
      have h3 := mul_le_mul_of_nonneg_left h1 dγ0.le
      linarith)
    (by
      rw [← hn]
      have h1 : 5 * n * ε * c = rb * γ * (5 * (n * y) * y ^ 2) := by rw [rbr, hε]; ring
      have h2 : rb * μ / d * (6 * √(d * w) + 4 * n * c) ≤ rb * μ / d * (d * γ * y ^ 3 + 4 * n * (d * γ * y ^ 30)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left dF' (by positivity : 0 ≤ 4 * n)
        linarith
      have h3 : rb * μ / d * (d * γ * y ^ 3 + 4 * n * (d * γ * y ^ 30)) = rb * γ * (μ * (y ^ 3 + 4 * (n * y) * y ^ 29)) := by field_simp
      have h4 : rb * μ / d * (d * γ / 4) / 4 = rb * γ * (μ / 16) := by field_simp; ring
      rw [h1, h4]
      refine (add_le_add_right h2 _).trans ?_
      rw [h3, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a1 : 5 * (n * y) * y ^ 2 ≤ 1 / 100 := by nlinarith [yp 2 (by norm_num), ypos 2]
      have a2 : y ^ 3 + 4 * (n * y) * y ^ 29 ≤ 1 / 100 := by nlinarith [yp 3 (by norm_num), yp 29 (by norm_num), ypos 29]
      nlinarith)
    (by
      rw [← hn]
      have h1 : 5 * n * ε * c = rb * (γ * (5 * (n * y) * y ^ 2)) := by rw [rbr, hε]; ring
      rw [h1]
      refine mul_le_of_le_one_right rb0.le ?_
      have a1 : 5 * (n * y) * y ^ 2 ≤ 1 / 100 := by nlinarith [yp 2 (by norm_num), ypos 2]
      have a2 : 0 ≤ 5 * (n * y) * y ^ 2 := by positivity
      nlinarith)
  set kk := μ * (#Arr * c + rb) with hkk
  have kkr : (kk : ℝ) = μ * (n * c + rb) := by rw [hkk]; push_cast; ring
  have kk1 : n * c ≤ kk := by rw [kkr]; nlinarith [mul_pos nr0 cr0]
  have kk2 : (kk : ℝ) ≤ 2 * (κ + 1) * c := by
    rw [kkr]
    have h1 : n * c + rb ≤ (κ + 1) * c := by nlinarith
    have h2 : 0 ≤ n * c + rb := by positivity
    nlinarith
  exact ⟨Arr, side, Φ, K₁, kk, P, hF, k1, k2, k3, nr0, kk1, kk2, k4⟩

end Decomp.Large
