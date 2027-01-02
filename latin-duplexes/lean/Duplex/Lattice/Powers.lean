module

public import Duplex.Lattice.Plane
public import Duplex.Scales.Exponents

@[expose] public section

/-!
# The same statements with powers of `n`

`Stage` contains the frame of a layer and the list, with the exponents. The atoms of the probabilities are at most `n ^ (v - 1)`, the
exceptional cells of the hot letters are at most `n ^ (2 - c)`, with `c` small against `γ`, and `J` is a constant which depends on `c`.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense Scales

noncomputable section

variable {n : ℕ}

/-- The maximum of the lifts of the list. -/
def height (E : Exps) (n : ℕ) : ℝ := n ^ᵣ (-(E.s₀ / 5))

structure Stage (F : Frame n) (E : Exps) (η Q c v : ℝ) (J : ℕ) (hot : Finset (Letter n)) (ρ : Cell n → ℝ) (g : ℝ)
    (φ : ℕ → Phase n) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Prop where
  large : Large η Q n
  margin : 1000 * η ≤ E.p
  valid : F.Valid ρ g (n ^ᵣ v)
  v_nonneg : 0 ≤ v
  hot : Hot F.L hot F.C (n ^ᵣ (-c))
  c_le : c ≤ E.γ / 2
  steps : 1 ≤ J * (c - η)
  const₁ : 10 ^ 13 * (J : ℝ) ≤ Q
  const₂ : 8 * 12 ^ J ≤ Q
  const₃ : 1000 * boundP g ≤ Q
  chain : Chain F.L F.C (height E n) φ δ p

namespace Stage

variable {F : Frame n} {E : Exps} {η Q c v g s : ℝ} {J : ℕ} {hot : Finset (Letter n)} {ρ : Cell n → ℝ} {φ : ℕ → Phase n}
  {δ : ℕ → Cell n → ℝ} {p : ℕ}

variable (h : Stage F E η Q c v J hot ρ g φ δ p)
include h

theorem J_pos : 0 < J := Nat.pos_of_ne_zero fun h0 => by
  have := h.steps
  rw [h0] at this
  norm_num at this

theorem J_one : (1 : ℝ) ≤ J := by exact_mod_cast h.J_pos

theorem Q_large : 10 ^ 13 ≤ Q := le_trans (by nlinarith [h.J_one]) h.const₁

theorem count_ok : (10 ^ 13 * J * n ^ᵣ (-c)) ^ J * n ≤ 1 := steps_ok h.large h.const₁ h.steps

theorem isLift : ∀ j < p, IsLift F.L F.C (φ j) (δ j) := fun j hj => .of_lift (h.chain.lift j hj)

/-- **The list has less than `4 log n` phases.** -/
theorem length : (p : ℝ) < 4 * Real.log n := by
  have h1 := h.margin
  have h2 := h.c_le
  exact h.chain.length_lt h.large (by expo E) h.hot (h.large.pos _).le (h.large.mono (by expo E)) h.const₁ h.const₂ h.steps

theorem length_le : (p : ℝ) ≤ 4 * n ^ᵣ η := by linarith [h.length, h.large.log]

theorem length_power : (p : ℝ) ≤ n ^ᵣ (2 * η) :=
  h.length_le.trans (h.large.absorb (by linarith [h.Q_large]) (by linarith))

/-- The sizes needed by the tests, on any domain where the list has small lifts. -/
theorem sized {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p) : Sized C₀ δ p (Scales.tiny n) where
  two := by
    have h1 := h.margin
    have h2 := h.large.two.trans (h.large.mono (show η ≤ 1 by expo E))
    rw [← h.large.self] at h2
    exact_mod_cast h2
  len := by
    have h1 := h.margin
    have h2 := h.large.absorb (C := 4) (a := η) (b := 1) (by linarith [h.Q_large]) (by expo E)
    rw [← h.large.self] at h2
    have h3 : (p : ℝ) + 1 ≤ n := by linarith [h.length, h.large.log]
    exact_mod_cast h3
  pos := h.large.tiny_pos
  tiny := by
    refine (h.large.tiny_le_length h.length).trans_eq ?_
    rw [h.large.npow, one_div, h.large.inv]
    congr 1
    push_cast
    ring
  le j hj e he := ((hC.lift j hj).le e he).trans (h.large.pow_le_one (by expo E))

/-- **No short vector**: a lift of norm at most `n ^ (-2)` is additive on the domain. -/
theorem norm_min {θ : Phase n} {z : Cell n → ℝ} (hz : IsLift F.L F.C θ z) (hr : qnorm F.L F.C z ≤ 1 / n ^ 2) :
    qnorm F.L F.C z = 0 := by
  have hη := h.margin
  have hc := h.c_le
  have hn := h.large.n_pos
  have h1 : ((⌊n ^ᵣ (3 / 2)⌋₊ : ℕ) : ℝ) * (1 / n ^ 2) ≤ n ^ᵣ (-(1 / 2)) := by
    have h2 : (1 : ℝ) / n ^ 2 = n ^ᵣ (-2) := by rw [h.large.npow, one_div, h.large.inv]; push_cast; rfl
    rw [h2]
    exact h.large.le_mul (Nat.floor_le (h.large.pos _).le) le_rfl (h.large.pos _).le (by norm_num)
  refine h.valid.norm_min h.hot h.J_pos h.count_ok (r := 1 / n ^ 2) (K := ⌊n ^ᵣ (3 / 2)⌋₊) ?_ (h1.trans ?_) (h1.trans ?_) hz hr
  · have h2 := h.large.absorb (a := 1) (b := 1 + η) h.const₂ le_rfl
    rw [← h.large.self] at h2
    exact h2.trans (h.large.ge_floor le_rfl (by expo E) (by expo E))
  · rw [one_div (100 : ℝ)]
    exact h.large.le_inv_const (by linarith [h.Q_large]) (by norm_num) (by expo E)
  · rw [← power_split h.large]
    exact h.large.mono (by expo E)

theorem lattice_min (a : Fin p → ℤ) (ha : qnorm F.L F.C (icomb δ p a) ≤ 1 / n ^ 2) : qnorm F.L F.C (icomb δ p a) = 0 :=
  h.norm_min (Frame.icomb_lift h.isLift a) ha

/-- **The section in norm one.** -/
theorem sect_one (z : Cell n → ℝ) : norm₁ F.C (F.sect z) ≤ n ^ᵣ (v + η) * qnorm F.L F.C z := by
  refine (h.valid.sect_one (h.large.pos _).le z).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  have h1 := h.large.one_le_pow h.v_nonneg
  have h2 := h.valid.dense.boundP_pos
  calc _ ≤ 2 * boundP g * n ^ᵣ v := by nlinarith
    _ ≤ _ := h.large.absorb (by linarith [h.const₃]) le_rfl

/-- **The maximum**, for all the real combinations of the list. -/
theorem sup {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p) (T : Test F.L C₀ δ p (Scales.tiny n))
    (hk : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C) (x : Fin p → ℝ) (e : Cell n) :
    |F.sect (comb δ p x) e| ≤ n ^ᵣ (-1 - s + 3 * η) * qnorm F.L F.C (comb δ p x) := by
  refine (T.sup_le h.valid (h.sized hC) (h.large.pos _).le hk hT h.lattice_min x e).trans
    (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  have h2 := h.valid.dense.boundP_pos
  refine h.large.le_mul (a := 3 * η) ?_ le_rfl (h.large.pos _).le (by linarith)
  exact h.large.le_mul (a := η) (b := 2 * η) (le_trans (by linarith [h.const₃]) h.large.const) h.length_power
    (Nat.cast_nonneg _) (by linarith)

/-- The maximum, for the small members of the lattice. -/
theorem small_sup {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p) (T : Test F.L C₀ δ p (Scales.tiny n))
    (hk : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C) (a : Fin p → ℤ)
    (ha : qnorm F.L F.C (icomb δ p a) ≤ n ^ᵣ (1 + E.γ)) (e : Cell n) :
    |F.sect (icomb δ p a) e| ≤ n ^ᵣ (E.γ - s + 3 * η) :=
  (h.sup hC T hk hT _ e).trans (h.large.le_mul le_rfl ha (apply_nonneg _ _) (by linarith))

/-- **At the last layer the dimension is at most two.** -/
theorem finrank_le_two {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p) (T : Test F.L C₀ δ p (Scales.tiny n))
    (hs : 0.34 ≤ s) (hk : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C) :
    Module.finrank ℝ (F.plane δ p (n ^ᵣ (1 + E.γ))) ≤ 2 := by
  have hη := h.margin
  have hc := h.c_le
  have h1 : 3 * (((⌊n ^ᵣ (s - 2 * E.γ)⌋₊ : ℕ) : ℝ) * n ^ᵣ (E.γ - s + 3 * η)) ≤ n ^ᵣ (-E.γ + 4 * η) :=
    h.large.le_const_mul (a := -E.γ + 3 * η) (by linarith [h.Q_large])
      (h.large.le_mul (Nat.floor_le (h.large.pos _).le) le_rfl (h.large.pos _).le (by linarith))
      (mul_nonneg (Nat.cast_nonneg _) (h.large.pos _).le) (by linarith)
  refine h.valid.finrank_le_two h.hot h.J_pos h.count_ok h.isLift (h.large.pos _).le
    (fun a ha e _ => h.small_sup hC T hk hT a ha e) (h1.trans ?_) (h1.trans (h.large.mono (by expo E))) ?_
  · rw [one_div (100 : ℝ)]
    exact h.large.le_inv_const (by linarith [h.Q_large]) (by norm_num) (by expo E)
  · have h2 := h.large.absorb (a := 1) (b := 1 + η) h.const₂ le_rfl
    rw [← h.large.self] at h2
    have h3 : n ^ᵣ (s - 2 * E.γ - η) ≤ ((⌊n ^ᵣ (s - 2 * E.γ)⌋₊ : ℕ) : ℝ) :=
      h.large.ge_floor le_rfl (by expo E) (by linarith)
    have h4 : n ^ᵣ (1 + 2 * η) ≤ ((⌊n ^ᵣ (s - 2 * E.γ)⌋₊ : ℕ) : ℝ) ^ 3 := h.large.ge_pow 3 h3 (by expo E)
    have h5 : 2 * n ^ᵣ (1 + η) ≤ n ^ᵣ (1 + 2 * η) := by
      have := mul_le_mul_of_nonneg_right h.large.two (h.large.pos (1 + η)).le
      rw [h.large.mul] at this
      exact this.trans_eq (by congr 1; ring)
    linarith [h.large.pos (1 + η)]

/-- **Generators** of the plane and of its lattice. -/
theorem generators (hd : Module.finrank ℝ (F.plane δ p (n ^ᵣ (1 + E.γ))) ≤ 2) :
    ∃ d ≤ 2, ∃ a : Fin d → Fin p → ℤ, LinearIndependent ℝ (fun j => F.sect (icomb δ p (a j))) ∧
      Submodule.span ℝ (Set.range fun j => F.sect (icomb δ p (a j))) = F.plane δ p (n ^ᵣ (1 + E.γ)) ∧
      (∀ j, 1 / n ^ 2 < qnorm F.L F.C (icomb δ p (a j)) ∧ qnorm F.L F.C (icomb δ p (a j)) ≤ 2 * n ^ᵣ (1 + E.γ)) ∧
      (∀ (c : Fin d → ℝ) (j), |c j| * qnorm F.L F.C (icomb δ p (a j)) ≤
        3 * qnorm F.L F.C (∑ i, c i • F.sect (icomb δ p (a i)))) ∧
      ∀ b : Fin p → ℤ, F.sect (icomb δ p b) ∈ F.plane δ p (n ^ᵣ (1 + E.γ)) →
        ∃ m : Fin d → ℤ, F.sect (icomb δ p b) = ∑ i, (m i : ℝ) • F.sect (icomb δ p (a i)) :=
  h.valid.exists_generators (by have := h.large.n_pos; positivity) h.lattice_min (h.large.pos _).le hd

/-- **Number of signatures**: the exact phases, times the lengths of the multiples of the generators which stay small. -/
theorem signatures {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p) (T : Test F.L C₀ δ p (Scales.tiny n))
    (hs : E.s₀ ≤ s) (hk : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C) {d : ℕ} (hd : d ≤ 2) (a : Fin d → Fin p → ℤ)
    (hli : LinearIndependent ℝ fun j => F.sect (icomb δ p (a j)))
    (ha : ∀ j, qnorm F.L F.C (icomb δ p (a j)) ≤ 2 * n ^ᵣ (1 + E.γ)) {x y : Letter n} (hx : x ∈ F.act ∪ F.sup)
    (hy : y ∈ F.act ∪ F.sup) (hxy : x.1 ≠ y.1) :
    (Nat.card (exactGroup F.L (F.act ∪ F.sup) F.C x y) : ℝ) *
      ∏ j, (n ^ᵣ (1 + s - 2 * E.γ) / qnorm F.L F.C (icomb δ p (a j))) ≤ n ^ᵣ (1 + 2 * η) := by
  have hη := h.margin
  have hc := h.c_le
  have hQ := h.Q_large
  let t (j : Fin d) : ℝ := qnorm F.L F.C (icomb δ p (a j))
  have ht0 (j : Fin d) : 0 < t j := by
    refine lt_of_le_of_ne (apply_nonneg _ _) fun h0 => hli.ne_zero j (h.valid.sect_eq_zero.mpr h0.symm)
  let N (j : Fin d) : ℕ := ⌊n ^ᵣ (1 + s - 2 * E.γ) / t j⌋₊
  have h1 (j : Fin d) : 1 ≤ n ^ᵣ (1 + s - 2 * E.γ) / t j := by
    rw [le_div_iff₀ (ht0 j), one_mul]
    exact (ha j).trans (h.large.absorb (by linarith) (by expo E))
  have h2 (j : Fin d) : n ^ᵣ (1 + s - 2 * E.γ) / t j ≤ 2 * N j := by
    have h3 := Nat.lt_floor_add_one (n ^ᵣ (1 + s - 2 * E.γ) / t j)
    have h4 : (1 : ℝ) ≤ N j := by exact_mod_cast Nat.le_floor (by simpa using h1 j)
    change _ < (N j : ℝ) + 1 at h3
    linarith
  have h3 (j : Fin d) : N j * (n ^ᵣ (-1 - s + 3 * η) * t j) ≤ n ^ᵣ (-2 * E.γ + 3 * η) := by
    calc _ ≤ n ^ᵣ (1 + s - 2 * E.γ) / t j * (n ^ᵣ (-1 - s + 3 * η) * t j) := by
          have := h.large.pos (-1 - s + 3 * η)
          have := ht0 j
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith [h1 j])) (by positivity)
      _ = n ^ᵣ (1 + s - 2 * E.γ) * n ^ᵣ (-1 - s + 3 * η) := by
          have := (ht0 j).ne'
          field_simp
      _ = _ := by rw [h.large.mul]; congr 1; ring
  have h4 : ∑ j, N j * (n ^ᵣ (-1 - s + 3 * η) * t j) ≤ n ^ᵣ (-E.γ) := by
    refine h.large.le_sum_const (a := -2 * E.γ + 3 * η) ?_ (fun j _ => h3 j) (by expo E)
    rw [card_univ, Fintype.card_fin]
    have : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith
  have h5 := h.valid.box_count h.hot h.J_pos h.count_ok hx hy hxy
    (θ := fun j => F.corr (Frame.iword φ p (a j)) (icomb δ p (a j))) (z := fun j => F.sect (icomb δ p (a j)))
    (fun j => h.valid.corr_lift (Frame.icomb_lift h.isLift _)) (by simpa only [h.valid.sect_sect] using hli)
    (M := fun j => n ^ᵣ (-1 - s + 3 * η) * t j) (fun j e _ => h.sup hC T hk hT _ e) N
    (h4.trans (by
      rw [one_div (100 : ℝ)]
      exact h.large.le_inv_const (by linarith) (by norm_num) (by expo E)))
    (h4.trans (h.large.mono (by expo E))) fun j => mul_nonneg (h.large.pos _).le (ht0 j).le
  have h6 : ∏ j, (n ^ᵣ (1 + s - 2 * E.γ) / t j) ≤ 4 * ∏ j, (N j : ℝ) := by
    calc _ ≤ ∏ j, (2 * (N j : ℝ)) := Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (h1 j)) fun j _ => h2 j
      _ = 2 ^ d * ∏ j, (N j : ℝ) := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd).trans_eq (by norm_num)
  have h7 := h.large.absorb (a := 1) (b := 1 + η) h.const₂ le_rfl
  rw [← h.large.self] at h7
  calc _ ≤ (Nat.card (exactGroup F.L (F.act ∪ F.sup) F.C x y) : ℝ) * (4 * ∏ j, (N j : ℝ)) :=
        mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
    _ = 4 * ((Nat.card (exactGroup F.L (F.act ∪ F.sup) F.C x y) : ℝ) * ∏ j, (N j : ℝ)) := by ring
    _ ≤ 4 * n ^ᵣ (1 + η) := mul_le_mul_of_nonneg_left (h5.trans h7) (by norm_num)
    _ ≤ _ := h.large.absorb (by linarith) (by linarith)

/-- **The corrected list**: lifts given by the section, small corrections, and the value zero at the letters without cells. -/
theorem corrected {j : ℕ} (hj : j < p) :
    Lift F.L F.C (n ^ᵣ (-(E.s₀ / 6))) (F.corr (φ j) (δ j)) (F.sect (δ j)) ∧
      (∀ y ∈ F.act ∪ F.sup, ‖F.corr (φ j) (δ j) y - φ j y‖ ≤ n ^ᵣ (-(E.s₀ / 6))) ∧
      ∀ y ∉ F.act ∪ F.sup, F.corr (φ j) (δ j) y = 0 := by
  have hη := h.margin
  have hl := h.chain.lift j hj
  have h0 := h.valid.dense.boundP_pos
  have h1 : 4 * boundP g * height E n ≤ n ^ᵣ (-(E.s₀ / 6)) := h.large.absorb (by linarith [h.const₃]) (by expo E)
  have h2 : 0 ≤ height E n := (h.large.pos _).le
  refine ⟨(h.valid.corr_lift (.of_lift hl)).small fun e _ => (h.valid.sect_sup h2 hl.le e).trans h1, fun y hy => ?_,
    fun y hy => Frame.corr_off hy _ _⟩
  refine (h.valid.corr_near h2 hl.le hy _).trans (le_trans ?_ h1)
  nlinarith

end Stage

end

end Duplex.Lattice
