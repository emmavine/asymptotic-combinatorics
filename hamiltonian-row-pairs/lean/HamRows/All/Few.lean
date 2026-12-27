module

public import HamRows.All.Blocks

/-!
# Few blocks

`few`: a linear combination of the centred numbers of Hamiltonian pairs of the classes, with few nonzero coefficients, is asymptotically
Gaussian. The rows of the classes concerned are brought to the first places by a permutation; they are at most `κ n`.
-/

@[expose] public section

namespace HamRows.All

open Finset Equiv Intercalates Filter HamRows.Squares
open Intercalates.Assembly (EU rounds ext_of_lt EU_comp_perm EU_const getD_rounds)
open scoped Topology

noncomputable section

variable {n K : ℕ}

/-- The centred indicator. -/
def hF (n : ℕ) (F : Fin n → Perm (Fin n)) (i j : Fin n) : ℝ := hamI (F i) (F j) - Real.exp 1 / n

/-- The normalised centred number of Hamiltonian pairs of the class `p`. -/
def Yp (K m n : ℕ) (p : Fin (K + 1) × Fin (K + 1)) (F : Fin n → Perm (Fin n)) : ℝ :=
  (√(muRows m n))⁻¹ * psum (act n m) fun i j => if cl K i j = p then hF n F i j else 0

theorem comb (m : ℕ) (lam : Fin (K + 1) × Fin (K + 1) → ℝ) (F : Fin n → Perm (Fin n)) :
    ∑ p, lam p * Yp K m n p F = (√(muRows m n))⁻¹ * psum (act n m) fun i j => lam (cl K i j) * hF n F i j := by
  unfold Yp
  have e : ∀ p, lam p * ((√(muRows m n))⁻¹ * psum (act n m) fun i j => if cl K i j = p then hF n F i j else 0) =
      (√(muRows m n))⁻¹ * psum (act n m) fun i j => lam p * if cl K i j = p then hF n F i j else 0 := fun p => by rw [psum_mul]; ring
  simp only [e, ← mul_sum]
  rw [← psum_sum]
  congr 1
  refine psum_congr fun i _ j _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]

/-! ## The rows in the first places -/

theorem exists_front (S : Finset (Fin n)) : ∃ ρ : Perm (Fin n), ∀ r (h : r < S.card) (h' : r < n), ρ ⟨r, h'⟩ = S.orderEmbOfFin rfl ⟨r, h⟩ := by
  have le : S.card ≤ n := by have := card_le_univ S; rwa [Fintype.card_fin] at this
  obtain ⟨ρ, hρ⟩ := Schedules.exists_perm_comp (Fin.castLEEmb le) (S.orderEmbOfFin rfl).toEmbedding
  exact ⟨ρ, fun r h h' => hρ ⟨r, h⟩⟩

theorem row_rounds {M : ℕ} (hM : M ≤ n) (F : Fin n → Perm (Fin n)) {r : ℕ} (hr : r < M) : row (rounds M F) r = F ⟨r, by omega⟩ := by
  unfold row; rw [getD_rounds hr, ext_of_lt]

/-- The centred sum for the first rows is the sum over the pairs of `S`. -/
theorem statL_front (S : Finset (Fin n)) {ρ : Perm (Fin n)} (hρ : ∀ r (h : r < S.card) (h' : r < n), ρ ⟨r, h'⟩ = S.orderEmbOfFin rfl ⟨r, h⟩)
    (g : Fin n → Fin n → ℝ) (F : Fin n → Perm (Fin n)) :
    statL (pull S g) (rounds S.card (F ∘ ρ)) = psum S fun i j => g i j * hF n F i j := by
  have le : S.card ≤ n := by have := card_le_univ S; rwa [Fintype.card_fin] at this
  rw [psum_pull]
  unfold statL
  rw [Assembly.length_rounds]
  refine sum_congr rfl fun s hs => sum_congr rfl fun r hr => ?_
  have hs := mem_range.1 hs
  have hr := mem_range.1 hr
  rw [row_rounds le _ (by omega), row_rounds le _ hs, Function.comp_apply, Function.comp_apply, hρ r (by omega), hρ s hs]
  unfold pull
  rw [dif_pos ⟨by omega, hs⟩, dif_pos ⟨by omega, hs⟩]
  rfl

theorem Vu_front (S : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    Vu (pull S g) S.card n = Real.exp 1 / n * psum S fun i j => g i j ^ 2 := by
  rw [psum_pull]
  unfold Vu
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
  unfold pull
  split_ifs <;> simp

/-! ## The size -/

/-- The active rows whose class is in `J`. -/
def Sj (K n m : ℕ) (J : Finset (Fin (K + 1))) : Finset (Fin n) := (act n m).filter fun i => cls K i ∈ J

theorem card_Sj {m : ℕ} (hm : m ≤ n) (J : Finset (Fin (K + 1))) : ((Sj K n m J).card : ℝ) ≤ J.card * (n / (K + 1) + 1) := by
  have e : (Sj K n m J).card = ∑ a ∈ J, nc n m a := by
    unfold Sj nc
    refine (card_eq_sum_card_fiberwise (f := cls K) (t := J) fun i hi => (mem_filter.1 (mem_coe.1 hi)).2).trans ?_
    refine sum_congr rfl fun a ha => congrArg card ?_
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact ha⟩, h.2⟩⟩
  rw [e, Nat.cast_sum]
  refine (sum_le_sum fun a _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul]))
  have := (abs_le.1 (nc_close (K := K) hm a)).2
  have : (m : ℝ) / (K + 1) ≤ n / (K + 1) := div_le_div_of_nonneg_right (Nat.cast_le.2 hm) (by positivity)
  linarith

/-! ## The limit -/

theorem few {κ : ℝ} (hκ : 0 < κ) (FR : FirstRowsAt κ) {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (hμ : Tendsto (fun n => muRows (m n) n) atTop atTop)
    (s : Finset (Fin (K + 1) × Fin (K + 1))) (hs : 4 * (s.card : ℝ) ≤ κ * (K + 1)) (lam : Fin (K + 1) × Fin (K + 1) → ℝ)
    (hlam : ∀ p ∉ s, lam p = 0) :
    Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (∑ p, lam p * Yp K (m n) n p F : ℝ))) atTop
      (𝓝 (Complex.exp (-(((∑ p, lam p ^ 2 * vb K p) / 2 : ℝ) : ℂ)))) := by
  classical
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  set T := ∑ p, lam p ^ 2 * vb K p with hT
  have T0 : 0 ≤ T := sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (vb_nonneg p)
  rcases T0.eq_or_lt with z | Tpos
  · -- all the coefficients of the classes vanish
    have zero : ∀ p : Fin (K + 1) × Fin (K + 1), p.1 ≤ p.2 → lam p = 0 := by
      intro p hp
      have h1 := (sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (sq_nonneg (lam p)) (vb_nonneg p)).1 z.symm p (mem_univ _)
      have v0 : vb K p ≠ 0 := by
        unfold vb
        rcases hp.lt_or_eq with q | q
        · rw [if_pos q]; positivity
        · rw [if_neg (by rw [q]; exact lt_irrefl _), if_pos q]; positivity
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right v0)
    have y0 : ∀ n F, ∑ p, lam p * Yp K (m n) n p F = 0 := fun n F => by
      rw [comb]
      have : psum (act n (m n)) (fun i j => lam (cl K i j) * hF n F i j) = 0 :=
        sum_eq_zero fun i _ => sum_eq_zero fun j _ => by dsimp only; rw [zero _ (show (cl K i j).1 ≤ (cl K i j).2 from min_le_max)]; simp
      rw [this, mul_zero]
    simp only [y0, ← z]
    simp [EU_const]
  -- scaling of the coefficients
  set Λ := 1 + ∑ p, |lam p| with hΛ
  have Λ0 : 0 < Λ := by have : 0 ≤ ∑ p, |lam p| := sum_nonneg fun _ _ => abs_nonneg _; linarith
  set a : Fin (K + 1) × Fin (K + 1) → ℝ := fun p => lam p / Λ with ha
  have a1 : ∀ p, |a p| ≤ 1 := fun p => by
    rw [ha]; dsimp only
    rw [abs_div, abs_of_pos Λ0, div_le_one Λ0]
    have := single_le_sum (f := fun p => |lam p|) (fun _ _ => abs_nonneg _) (mem_univ p)
    linarith
  -- the rows
  set J : Finset (Fin (K + 1)) := s.image Prod.fst ∪ s.image Prod.snd with hJ
  have cJ : (J.card : ℝ) ≤ 2 * s.card := by
    have h1 : J.card ≤ s.card + s.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have : (J.card : ℝ) ≤ (s.card + s.card : ℕ) := Nat.cast_le.2 h1
    push_cast at this; linarith
  set S : ∀ n, Finset (Fin n) := fun n => Sj K n (m n) J with hS
  set g : ∀ n, Fin n → Fin n → ℝ := fun n i j => a (cl K i j) with hg
  have SA : ∀ n, S n ⊆ act n (m n) := fun n => filter_subset _ _
  have gz : ∀ n i j, i ∈ act n (m n) → j ∈ act n (m n) → ¬(i ∈ S n ∧ j ∈ S n) → g n i j = 0 := by
    intro n i j hi hj h
    have key : ∀ i : Fin n, i ∈ act n (m n) → i ∉ S n → cls K i ∉ J := fun i hi h c => h (mem_filter.2 ⟨hi, c⟩)
    have out : cls K i ∉ J ∨ cls K j ∉ J := (not_and_or.1 h).imp (key i hi) (key j hj)
    have z : lam (cl K i j) = 0 := hlam _ fun q => by
      have q1 : min (cls K i) (cls K j) ∈ J := mem_union_left _ (mem_image.2 ⟨_, q, rfl⟩)
      have q2 : max (cls K i) (cls K j) ∈ J := mem_union_right _ (mem_image.2 ⟨_, q, rfl⟩)
      rcases le_total (cls K i) (cls K j) with c | c
      · rw [min_eq_left c] at q1; rw [max_eq_right c] at q2
        exact out.elim (fun o => o q1) fun o => o q2
      · rw [min_eq_right c] at q1; rw [max_eq_left c] at q2
        exact out.elim (fun o => o q2) fun o => o q1
    rw [hg, ha]; dsimp only
    rw [z, zero_div]
  -- sums over the active rows and over `S`
  have red : ∀ n (f : Fin n → Fin n → ℝ), psum (act n (m n)) (fun i j => g n i j * f i j) = psum (S n) fun i j => g n i j * f i j := by
    intro n f
    have c : psum (act n (m n)) (fun i j => g n i j * f i j) =
        psum (act n (m n)) fun i j => if i ∈ S n ∧ j ∈ S n then g n i j * f i j else 0 := psum_congr fun i hi j hj => by
      split_ifs with q
      · rfl
      · rw [gz n i j hi hj q, zero_mul]
    rw [c, psum_subset (SA n) fun i j h => if_neg fun q => h.elim (fun o => o q.1) fun o => o q.2]
    exact psum_congr fun i hi j hj => if_pos ⟨hi, hj⟩
  -- the number of active rows tends to infinity
  have mx : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hμ.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have mn : (m n : ℝ) ≤ n := Nat.cast_le.2 (hm n)
    have m0 : (0 : ℝ) ≤ m n := Nat.cast_nonneg _
    unfold muRows
    rw [div_div, div_le_iff₀ (by positivity)]
    have e2 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 1 * (m n : ℝ) ^ 2 ≤ 4 * (m n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      _ = 4 * m n * m n := by ring
      _ ≤ 4 * m n * n := mul_le_mul_of_nonneg_left mn (by positivity)
      _ = m n * (2 * n * 2) := by ring
  -- the variance
  set V : ℕ → ℝ := fun n => Real.exp 1 / n * psum (S n) (fun i j => g n i j ^ 2) with hV
  have ratio : Tendsto (fun n => V n / muRows (m n) n) atTop (𝓝 (T / Λ ^ 2)) := by
    have lim : Tendsto (fun n => ∑ p, a p ^ 2 * (2 * Np n (m n) p / (m n : ℝ) ^ 2)) atTop (𝓝 (∑ p, a p ^ 2 * vb K p)) :=
      tendsto_finsetSum _ fun p _ => (tendsto_Np hm mx p).const_mul _
    have e : ∑ p, a p ^ 2 * vb K p = T / Λ ^ 2 := by
      rw [hT, sum_div]
      exact sum_congr rfl fun p _ => by rw [ha]; dsimp only; rw [div_pow]; ring
    rw [e] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, mx.eventually_gt_atTop 0] with n hn mp
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have c : psum (S n) (fun i j => g n i j ^ 2) = ∑ p, a p ^ 2 * Np n (m n) p := by
      rw [← psum_cls (m n) fun p => a p ^ 2]
      simp only [sq]
      exact (red n (g n)).symm
    rw [hV]; dsimp only
    rw [c]
    unfold muRows
    have r : Real.exp 1 / n * (∑ p, a p ^ 2 * Np n (m n) p) / (Real.exp 1 * (m n : ℝ) ^ 2 / (2 * n)) =
        2 / (m n : ℝ) ^ 2 * ∑ p, a p ^ 2 * Np n (m n) p := by field_simp
    rw [r, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have TL : 0 < T / Λ ^ 2 := by positivity
  have μ0 : ∀ᶠ n in atTop, 0 < muRows (m n) n := hμ.eventually_gt_atTop 0
  have Vlow : ∀ᶠ n in atTop, T / Λ ^ 2 / 2 * muRows (m n) n ≤ V n := by
    filter_upwards [(tendsto_order.1 ratio).1 (T / Λ ^ 2 / 2) (by linarith), μ0] with n h1 h2
    exact ((lt_div_iff₀ h2).1 h1).le
  have V0 : ∀ᶠ n in atTop, 0 < V n := by
    filter_upwards [Vlow, μ0] with n h1 h2
    exact lt_of_lt_of_le (by positivity) h1
  have VT : Tendsto V atTop atTop := tendsto_atTop_mono' atTop Vlow (hμ.const_mul_atTop (by positivity))
  -- the sequences of Proposition 6.1
  set M : ℕ → ℕ := fun n => if K + 1 ≤ n then (S n).card else 0 with hM
  have Mg : ∀ᶠ n in atTop, M n = (S n).card := by
    filter_upwards [eventually_ge_atTop (K + 1)] with n hn using if_pos hn
  have k0 : (0 : ℝ) < K + 1 := by positivity
  have h1 : ∀ n, (M n : ℝ) ≤ κ * n := by
    intro n
    rw [hM]; dsimp only
    split_ifs with q
    · have nK : (K : ℝ) + 1 ≤ n := by exact_mod_cast q
      refine (card_Sj (hm n) J).trans ?_
      have x1 : 1 ≤ (n : ℝ) / (K + 1) := by rw [le_div_iff₀ k0]; linarith
      calc (J.card : ℝ) * (n / (K + 1) + 1) ≤ 2 * s.card * (2 * (n / (K + 1))) := by gcongr; linarith
        _ = 4 * s.card * (n / (K + 1)) := by ring
        _ ≤ κ * (K + 1) * (n / (K + 1)) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = κ * n := by field_simp
    · simp; positivity
  have h2 : ∀ n, Coef (pull (S n) (g n)) := by
    intro n r t
    unfold pull
    split_ifs
    · exact a1 _
    · simp
  have Vq : ∀ᶠ n in atTop, Vu (pull (S n) (g n)) (M n) n = V n := by
    filter_upwards [Mg] with n hn
    rw [hn, Vu_front]
  have SM : ∀ n, ((S n).card : ℝ) ≤ m n := fun n => Nat.cast_le.2 ((card_le_card (SA n)).trans (card_act _))
  set c₁ := T / Λ ^ 2 / 2 * (Real.exp 1 / 2) with hc₁
  have c₁0 : 0 < c₁ := by positivity
  have h3 : ∀ᶠ n : ℕ in atTop, c₁ * (M n : ℝ) ^ 2 / n ≤ Vu (pull (S n) (g n)) (M n) n := by
    filter_upwards [Mg, Vq, Vlow, eventually_ge_atTop 1] with n q1 q2 q3 q4
    have n0 : (0 : ℝ) < n := by exact_mod_cast q4
    rw [q2, q1]
    refine le_trans ?_ q3
    have e : T / Λ ^ 2 / 2 * muRows (m n) n = c₁ * (m n : ℝ) ^ 2 / n := by unfold muRows; rw [hc₁]; field_simp
    rw [e]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) (SM n) 2
    gcongr
  have h4 : Tendsto (fun n : ℕ => (M n : ℝ) ^ 2 / n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (VT.atTop_div_const e0)
    filter_upwards [Mg, eventually_ge_atTop 1] with n q1 q2
    have n0 : (0 : ℝ) < n := by exact_mod_cast q2
    have b : psum (S n) (fun i j => g n i j ^ 2) ≤ ((S n).card : ℝ) ^ 2 := by
      unfold psum
      calc _ ≤ ∑ _i ∈ S n, ∑ _j ∈ S n, (1 : ℝ) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            split_ifs
            · exact (sq_le_one_iff_abs_le_one _).2 (a1 _)
            · norm_num
        _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one]; ring
    rw [q1, div_le_div_iff₀ e0 n0, hV]; dsimp only
    calc Real.exp 1 / n * psum (S n) (fun i j => g n i j ^ 2) * n = psum (S n) (fun i j => g n i j ^ 2) * Real.exp 1 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right b e0.le
  have main := (FR M (fun n => pull (S n) (g n)) c₁ c₁0 h1 h2 h3 h4).1
  -- the rows of `S` come first
  choose ρ hρ using fun n => exists_front (S n)
  set Z : ∀ n, (Fin n → Perm (Fin n)) → ℝ := fun n F =>
    statL (pull (S n) (g n)) (rounds (M n) (F ∘ ρ n)) / √(Vu (pull (S n) (g n)) (M n) n) with hZ
  have hZc : ∀ v : ℝ, Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (v * Z n F : ℝ))) atTop
      (𝓝 (Complex.exp (-((v ^ 2 / 2 : ℝ) : ℂ)))) := by
    intro v
    refine (main v).congr fun n => ?_
    exact (EU_comp_perm (ρ n) fun F => Complex.exp (Complex.I * (v * (statL (pull (S n) (g n)) (rounds (M n) F) /
      √(Vu (pull (S n) (g n)) (M n) n)) : ℝ))).symm
  have ht : Tendsto (fun n => Λ * √(V n / muRows (m n) n)) atTop (𝓝 (√T)) := by
    have := (ratio.sqrt).const_mul Λ
    rwa [Real.sqrt_div T0, Real.sqrt_sq Λ0.le, mul_div_cancel₀ _ Λ0.ne'] at this
  have fin := exp_scale hZc ht
  rw [Real.sq_sqrt T0] at fin
  refine fin.congr' ?_
  filter_upwards [Mg, Vq, V0, μ0] with n q1 q2 q3 q4
  refine congrArg (EU n) (funext fun F => ?_)
  refine congrArg (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) ?_
  have st : statL (pull (S n) (g n)) (rounds (M n) (F ∘ ρ n)) = psum (S n) fun i j => g n i j * hF n F i j := by
    rw [q1]; exact statL_front (S n) (hρ n) (g n) F
  have lr : psum (act n (m n)) (fun i j => lam (cl K i j) * hF n F i j) = Λ * psum (S n) fun i j => g n i j * hF n F i j := by
    rw [← red n (hF n F), ← psum_mul]
    refine psum_congr fun i _ j _ => ?_
    rw [hg, ha]; dsimp only
    field_simp
  rw [comb, lr, hZ]; dsimp only
  rw [st, q2, Real.sqrt_div q3.le]
  have w1 : √(V n) ≠ 0 := (Real.sqrt_pos.2 q3).ne'
  field_simp

end

end HamRows.All
