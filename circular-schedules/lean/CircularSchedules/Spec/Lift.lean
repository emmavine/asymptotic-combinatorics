module

public import CircularSchedules.Spec.Sample

/-! # What a random sample of the vertices sees -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Matrix

section Det
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Test vectors against injective closed walks.** -/
theorem tests_le {A : Matrix V V ℝ} (hs : ∀ u v, A u v = A v u) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (hd : ∀ u, A u u = 0)
    {Δ η d ρ : ℝ} (r : ℕ) (hΔ : 0 < Δ) (hrow : ∀ u, ∑ v, A u v ≤ Δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (num : (Fintype.card V : ℝ) * ((2 * r + 4 : ℝ) ^ 2 * Δ / η) ^ (r + 2) ≤ d ^ (2 * r + 4)) {x y : V → ℝ}
    (hx : ∑ u, x u ^ 2 ≤ 1) (hy : ∑ u, y u ^ 2 ≤ 1) (hρ : |∑ u, x u * y u| ≤ ρ) :
    (1 - η) * (qf A x ^ (2 * r + 4) + qf A y ^ (2 * r + 4)) ≤
      (1 + ρ) * (∑ w : Fin (2 * r + 4) → V, (if Function.Injective w then cyc A w else 0) + η * d ^ (2 * r + 4)) := by
  have herm : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact hs j i
  obtain ⟨l, P, D⟩ := exists_dec herm
  have h0 : ∀ u v, 0 ≤ A u v := fun u v => by rcases h01 u v with q | q <;> rw [q]; exact zero_le_one
  have sq2 : ∀ u, (A ^ 2) u u ≤ Δ := fun u => by
    rw [sq, Matrix.mul_apply]
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (hrow u)
    rw [← hs u v]; rcases h01 u v with q | q <;> rw [q] <;> norm_num
  have t1 := D.trace_le_inj h0 hd sq2 hΔ.le r
  set C : ℝ := (2 * r + 4 : ℝ) ^ 2 with hC
  have C0 : 0 < C := by positivity
  set T := C * Δ / η with hT
  have T0 : 0 < T := by positivity
  have t2 := D.trace_lower r (Real.sqrt_pos.2 T0)
  have e2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt T0.le
  have e3 : Real.sqrt T ^ (2 * r + 2) = T ^ (r + 1) := by rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul, e2]
  rw [e2, e3] at t2
  set X := (A ^ (2 * r + 4)).trace
  set I := ∑ w : Fin (2 * r + 4) → V, (if Function.Injective w then cyc A w else 0)
  have CT : C * Δ = η * T := by rw [hT]; field_simp
  have b1 : C * (Δ * (A ^ (2 * r + 2)).trace) ≤ η * X + η * d ^ (2 * r + 4) := by
    calc _ = η * T * (A ^ (2 * r + 2)).trace := by rw [← CT]; ring
      _ ≤ η * T * (X / T + Fintype.card V * T ^ (r + 1)) := mul_le_mul_of_nonneg_left t2 (by positivity)
      _ = η * X + η * (Fintype.card V * T ^ (r + 2)) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left num hη.le) _
  have b2 : (1 - η) * X ≤ I + η * d ^ (2 * r + 4) := by linarith
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have ev : Even (2 * r + 4) := ⟨r + 2, by ring⟩
  have t3 := D.two_tests (2 * r + 4) ev (by omega) hx hy hρ
  calc _ ≤ (1 - η) * ((1 + ρ) * X) := mul_le_mul_of_nonneg_left t3 (by linarith)
    _ = (1 + ρ) * ((1 - η) * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by linarith)

end Det

variable {V : Type*} [Fintype V] [DecidableEq V] {l : ℕ} {A : V → V → ℝ} {δ : ℝ}

/-- The hypotheses on the big graph. -/
structure Big (A : V → V → ℝ) (δ : ℝ) : Prop where
  symm : ∀ a b, A a b = A b a
  zero_one : ∀ a b, A a b = 0 ∨ A a b = 1
  diag : ∀ a, A a a = 0
  deg : ∀ a, ∑ b, A a b ≤ 2 * δ
  pos : 0 < δ

lemma Big.nonneg (h : Big A δ) (a b : V) : 0 ≤ A a b := by rcases h.zero_one a b with q | q <;> rw [q]; exact zero_le_one
lemma Big.sq (h : Big A δ) (a b : V) : A a b ^ 2 = A a b := by rcases h.zero_one a b with q | q <;> rw [q] <;> norm_num

lemma P2_ge {D : ℕ} (hl : 4 ≤ l) (h : l ≤ D) : (l / D : ℝ) ^ 2 / 2 ≤ Pk D l 2 := by
  obtain ⟨-, -, -, -, e⟩ := Pk_vals h hl
  rw [e]
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have D1 : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 1)
  have : (l / D : ℝ) / 2 ≤ ((l - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) D1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have h1 : (4 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : (l : ℝ) ≤ D := by exact_mod_cast h
    push_cast; nlinarith
  calc _ = (l / D : ℝ) * ((l / D : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- **The number of edges of the sample.** -/
theorem edges (B : Big A δ) (hl : 4 ≤ l) (h : l ≤ Fintype.card V) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 2)
    (lo : ∀ a, (1 - η) * δ ≤ ∑ b, A a b) (qd : 1 ≤ (l / Fintype.card V : ℝ) * δ) :
    Ex V l (fun S => if qS A S ≤ (1 - η) ^ 2 * (Pk (Fintype.card V) l 2 * (Fintype.card V * δ)) then 1 else 0) ≤ 1280 / (η ^ 2 * l) := by
  set D := Fintype.card V with hD
  set q : ℝ := l / D with hq
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have l0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have q0 : 0 < q := by positivity
  have δ0 := B.pos
  obtain ⟨-, p2, p3, -, -⟩ := Pk_vals h hl
  have p2' := P2_ge hl h
  rw [← hq] at p2 p3 p2'
  have P0 : 0 < Pk D l 2 := lt_of_lt_of_le (by positivity) p2'
  have totA : tot A = ∑ a, ∑ b, A a b := by unfold tot; rw [Fintype.sum_prod_type]
  have t1 : (1 - η) * (D * δ) ≤ tot A := by
    rw [totA]
    calc _ = ∑ _a : V, (1 - η) * δ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun a _ => lo a
  have hR : ∑ a, (∑ b, |A a b|) ^ 2 ≤ D * (2 * δ) ^ 2 := by
    calc _ ≤ ∑ _a : V, (2 * δ) ^ 2 := sum_le_sum fun a _ => by
          have e : ∑ b, |A a b| = ∑ b, A a b := sum_congr rfl fun b _ => abs_of_nonneg (B.nonneg a b)
          rw [e]; exact pow_le_pow_left₀ (sum_nonneg fun b _ => B.nonneg a b) (B.deg a) 2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hW : ∑ a, ∑ b, A a b ^ 2 ≤ D * (2 * δ) := by
    calc _ ≤ ∑ _a : V, 2 * δ := sum_le_sum fun a _ => by simp only [B.sq]; exact B.deg a
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have var := Ex_qS_var hl h B.diag B.symm hR hW
  rw [← hD] at var
  have T0 : 0 < D * δ := by positivity
  have T1 : D * δ / 2 ≤ tot A := by nlinarith
  set t := (η * (Pk D l 2 * tot A)) ^ 2 with ht
  have t0 : 0 < t := by have : 0 < tot A := by linarith
                        positivity
  have mk := markov (V := V) (l := l) (f := fun S => (qS A S - Pk D l 2 * tot A) ^ 2) (fun S => sq_nonneg _) t0
  refine (Ex_mono fun S _ => ?_).trans (mk.trans ?_)
  · -- the event is contained in the deviation
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have h3 : (1 - η) ^ 2 * (Pk D l 2 * (D * δ)) ≤ (1 - η) * (Pk D l 2 * tot A) := by
        calc _ = (1 - η) * (Pk D l 2 * ((1 - η) * (D * δ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 P0.le) (by linarith)
      have h4 : η * (Pk D l 2 * tot A) ≤ Pk D l 2 * tot A - qS A S := by linarith
      have h5 : 0 ≤ η * (Pk D l 2 * tot A) := by have : 0 < tot A := by linarith
                                                 positivity
      calc t ≤ (Pk D l 2 * tot A - qS A S) ^ 2 := pow_le_pow_left₀ h5 h4 2
        _ = _ := by ring
    · exact zero_le_one
    · exact le_rfl
  · rw [div_le_div_iff₀ t0 (by positivity)]
    have a1 : Ex V l (fun S => (qS A S - Pk D l 2 * tot A) ^ 2) ≤ 16 * q ^ 3 * D * δ ^ 2 + 4 * q ^ 2 * D * δ := by
      refine var.trans ?_
      calc _ ≤ 4 * q ^ 3 * (D * (2 * δ) ^ 2) + 2 * q ^ 2 * (D * (2 * δ)) := by gcongr
        _ = _ := by ring
    have a2 : 4 * q ^ 2 * D * δ ≤ 4 * q ^ 3 * D * δ ^ 2 := by
      calc _ = 4 * q ^ 2 * D * δ * 1 := by ring
        _ ≤ 4 * q ^ 2 * D * δ * (q * δ) := mul_le_mul_of_nonneg_left qd (by positivity)
        _ = _ := by ring
    have a3 : (η * (q ^ 2 / 2 * (D * δ / 2))) ^ 2 ≤ t := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul p2' T1 (by positivity) P0.le) η0.le
    have ql : q * D = l := by rw [hq]; field_simp
    calc _ ≤ (20 * q ^ 3 * D * δ ^ 2) * (η ^ 2 * l) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 320 * (η * (q ^ 2 / 2 * (D * δ / 2))) ^ 2 := by rw [← ql]; ring
      _ ≤ 1280 * t := by nlinarith [sq_nonneg (η * (q ^ 2 / 2 * (D * δ / 2)))]

/-- **A bad direction is seen by most samples.** -/
theorem direction (B : Big A δ) (hl : 4 ≤ l) (h : l ≤ Fintype.card V) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (qd : 8192 / θ ^ 2 ≤ (l / Fintype.card V : ℝ) * δ) {g : V → ℝ} (g0 : ∑ a, g a = 0) (g1 : ∑ a, g a ^ 2 ≤ 1)
    (hg : θ * δ ≤ |∑ a, ∑ b, A a b * g a * g b|) :
    Ex V l (fun S => if ∑ a ∈ S, g a ^ 2 ≤ 8 * (l / Fintype.card V) ∧ (∑ a ∈ S, g a) ^ 2 ≤ 16 * (l / Fintype.card V) ∧
      Pk (Fintype.card V) l 2 * (θ * δ) / 2 ≤ |qS (fun a b => A a b * g a * g b) S| then 0 else 1) ≤ 1 / 4 := by
  set D := Fintype.card V with hD
  set q : ℝ := l / D with hq
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have l0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have q0 : 0 < q := by positivity
  have δ0 := B.pos
  obtain ⟨p1, p2, p3, -, -⟩ := Pk_vals h hl
  have p2' := P2_ge hl h
  rw [← hq] at p1 p2 p3 p2'
  have P0 : 0 < Pk D l 2 := lt_of_lt_of_le (by positivity) p2'
  let w : V → V → ℝ := fun a b => A a b * g a * g b
  have w0 : ∀ a, w a a = 0 := fun a => by simp only [w, B.diag]; ring
  have ws : ∀ a b, w a b = w b a := fun a b => by simp only [w]; rw [B.symm]; ring
  have totw : tot w = ∑ a, ∑ b, A a b * g a * g b := by unfold tot; rw [Fintype.sum_prod_type]
  have hR : ∑ a, (∑ b, |w a b|) ^ 2 ≤ 2 * δ := by
    have e : ∀ a b, |w a b| = |g a| * (A a b * |g b|) := fun a b => by
      simp only [w]; rw [abs_mul, abs_mul, abs_of_nonneg (B.nonneg a b)]; ring
    calc _ ≤ ∑ a, g a ^ 2 * (2 * δ) := sum_le_sum fun a _ => by
          simp only [e]
          rw [← mul_sum, mul_pow, sq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc _ ≤ (∑ b, A a b ^ 2) * ∑ b, |g b| ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
            _ ≤ (2 * δ) * 1 := by
              refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
              · simp only [B.sq]; exact B.deg a
              · simp only [sq_abs]; exact g1
            _ = _ := mul_one _
      _ = (∑ a, g a ^ 2) * (2 * δ) := by rw [sum_mul]
      _ ≤ 1 * (2 * δ) := mul_le_mul_of_nonneg_right g1 (by linarith)
      _ = _ := one_mul _
  have hW : ∑ a, ∑ b, w a b ^ 2 ≤ 1 := by
    calc _ ≤ ∑ a, ∑ b, g a ^ 2 * g b ^ 2 := sum_le_sum fun a _ => sum_le_sum fun b _ => by
          simp only [w]
          rw [mul_pow, mul_pow, B.sq]
          have : A a b ≤ 1 := by rcases B.zero_one a b with k | k <;> rw [k]; exact zero_le_one
          nlinarith [mul_nonneg (sq_nonneg (g a)) (sq_nonneg (g b))]
      _ = (∑ a, g a ^ 2) * ∑ b, g b ^ 2 := by rw [sum_mul_sum]
      _ ≤ 1 := mul_le_one₀ g1 (sum_nonneg fun _ _ => sq_nonneg _) g1
  have var := Ex_qS_var hl h w0 ws hR hW
  rw [← hD] at var
  set s := (Pk D l 2 * (θ * δ) / 2) ^ 2 with hs
  have s0 : 0 < s := by positivity
  have m1 := markov (V := V) (l := l) (f := fun S => ∑ a ∈ S, g a ^ 2) (fun S => sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity : 0 < 8 * q)
  have m2 := markov (V := V) (l := l) (f := fun S => (∑ a ∈ S, g a) ^ 2) (fun S => sq_nonneg _) (by positivity : 0 < 16 * q)
  have m3 := markov (V := V) (l := l) (f := fun S => (qS w S - Pk D l 2 * tot w) ^ 2) (fun S => sq_nonneg _) s0
  have b1 : Ex V l (fun S => ∑ a ∈ S, g a ^ 2) / (8 * q) ≤ 1 / 8 := by
    rw [Ex_lin (by omega), ← hD, p1, div_le_iff₀ (by positivity)]
    calc _ ≤ q * 1 := mul_le_mul_of_nonneg_left g1 q0.le
      _ = _ := by ring
  have b2 : Ex V l (fun S => (∑ a ∈ S, g a) ^ 2) / (16 * q) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    refine (Ex_lin_sq (by omega) g0).trans ?_
    rw [← hD, p1]
    calc _ ≤ q * 1 := mul_le_mul_of_nonneg_left g1 q0.le
      _ = _ := by ring
  have b3 : Ex V l (fun S => (qS w S - Pk D l 2 * tot w) ^ 2) / s ≤ 1 / 16 := by
    rw [div_le_iff₀ s0]
    refine var.trans ?_
    have y1 : 8192 ≤ q * δ * θ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at qd
    have y2 : 8192 ≤ q * δ := by
      have : θ ^ 2 ≤ 1 := pow_le_one₀ θ0.le θ1
      have : q * δ * θ ^ 2 ≤ q * δ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have a3 : (q ^ 2 / 2 * (θ * δ) / 2) ^ 2 ≤ s := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := mul_le_mul_of_nonneg_right p2' (by positivity : 0 ≤ θ * δ)
      linarith
    have c1 : 8 * q ^ 3 * δ ≤ q ^ 4 * θ ^ 2 * δ ^ 2 / 1024 := by
      have : 0 ≤ q ^ 3 * δ := by positivity
      calc _ = q ^ 3 * δ * 8192 / 1024 := by ring
        _ ≤ q ^ 3 * δ * (q * δ * θ ^ 2) / 1024 := by gcongr
        _ = _ := by ring
    have c2 : 2 * q ^ 2 ≤ q ^ 4 * θ ^ 2 * δ ^ 2 / 1024 := by
      have h1 : (2048 : ℝ) ≤ (q * δ * θ ^ 2) * (q * δ) := by nlinarith
      calc _ = q ^ 2 * 2048 / 1024 := by ring
        _ ≤ q ^ 2 * ((q * δ * θ ^ 2) * (q * δ)) / 1024 := by gcongr
        _ = _ := by ring
    calc _ ≤ 4 * q ^ 3 * (2 * δ) + 2 * q ^ 2 * 1 := by gcongr
      _ ≤ 1 / 16 * (q ^ 2 / 2 * (θ * δ) / 2) ^ 2 := by
          have : 1 / 16 * (q ^ 2 / 2 * (θ * δ) / 2) ^ 2 = q ^ 4 * θ ^ 2 * δ ^ 2 / 256 := by ring
          rw [this]; have : 0 ≤ q ^ 4 * θ ^ 2 * δ ^ 2 := by positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left a3 (by norm_num)
  have pt : ∀ S : Finset V, (if ∑ a ∈ S, g a ^ 2 ≤ 8 * q ∧ (∑ a ∈ S, g a) ^ 2 ≤ 16 * q ∧
      Pk D l 2 * (θ * δ) / 2 ≤ |qS (fun a b => A a b * g a * g b) S| then (0 : ℝ) else 1) ≤
      (if 8 * q ≤ ∑ a ∈ S, g a ^ 2 then 1 else 0) + ((if 16 * q ≤ (∑ a ∈ S, g a) ^ 2 then 1 else 0) +
        if s ≤ (qS w S - Pk D l 2 * tot w) ^ 2 then 1 else 0) := by
    intro S
    have n1 : (0 : ℝ) ≤ if 8 * q ≤ ∑ a ∈ S, g a ^ 2 then 1 else 0 := by split_ifs <;> norm_num
    have n2 : (0 : ℝ) ≤ if 16 * q ≤ (∑ a ∈ S, g a) ^ 2 then 1 else 0 := by split_ifs <;> norm_num
    have n3 : (0 : ℝ) ≤ if s ≤ (qS w S - Pk D l 2 * tot w) ^ 2 then 1 else 0 := by split_ifs <;> norm_num
    by_cases hc : ∑ a ∈ S, g a ^ 2 ≤ 8 * q ∧ (∑ a ∈ S, g a) ^ 2 ≤ 16 * q ∧
      Pk D l 2 * (θ * δ) / 2 ≤ |qS (fun a b => A a b * g a * g b) S|
    · rw [if_pos hc]; linarith
    rw [if_neg hc]
    rw [not_and_or, not_and_or, not_le, not_le, not_le] at hc
    rcases hc with hc | hc | hc
    · rw [if_pos hc.le]; linarith
    · rw [if_pos hc.le]; linarith
    · have : s ≤ (qS w S - Pk D l 2 * tot w) ^ 2 := by
        have h1 : Pk D l 2 * (θ * δ) ≤ |Pk D l 2 * tot w| := by
          rw [abs_mul, abs_of_pos P0, totw]; exact mul_le_mul_of_nonneg_left hg P0.le
        have h2 : |Pk D l 2 * tot w| ≤ |qS w S - Pk D l 2 * tot w| + |qS w S| := by
          have := abs_sub_abs_le_abs_sub (Pk D l 2 * tot w) (qS w S)
          rw [abs_sub_comm] at this; linarith
        have h3 : |qS w S| < Pk D l 2 * (θ * δ) / 2 := hc
        have h4 : Pk D l 2 * (θ * δ) / 2 ≤ |qS w S - Pk D l 2 * tot w| := by linarith
        rw [← sq_abs (qS w S - _)]
        exact pow_le_pow_left₀ (by positivity) h4 2
      rw [if_pos this]; linarith
  refine (Ex_mono fun S _ => pt S).trans ?_
  rw [Ex_add, Ex_add]
  linarith

end CircularSchedules.Spec
