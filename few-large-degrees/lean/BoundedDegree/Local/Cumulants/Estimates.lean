module

public import BoundedDegree.Local.Cumulants.Terms

@[expose] public section

/-!
# The derivatives `S_r` at `0`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

/-! ## Calculus of approximations -/

/-- `x = x0 + O(t)`, everything bounded by `B`. -/
def Ap (B t x x0 : ℝ) : Prop := |x - x0| ≤ B * t ∧ |x| ≤ B ∧ |x0| ≤ B

namespace Ap

variable {B B' t x x0 y y0 : ℝ}

lemma nonneg (h : Ap B t x x0) : 0 ≤ B := (abs_nonneg _).trans h.2.1

lemma const (ht : 0 ≤ t) (c : ℝ) : Ap |c| t c c :=
  ⟨by rw [sub_self, abs_zero]; positivity, le_rfl, le_rfl⟩

lemma add (h : Ap B t x x0) (h' : Ap B' t y y0) : Ap (B + B') t (x + y) (x0 + y0) := by
  refine ⟨?_, (abs_add_le _ _).trans (add_le_add h.2.1 h'.2.1),
    (abs_add_le _ _).trans (add_le_add h.2.2 h'.2.2)⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.1 h'.1)

lemma sub (h : Ap B t x x0) (h' : Ap B' t y y0) : Ap (B + B') t (x - y) (x0 - y0) := by
  refine ⟨?_, (abs_sub _ _).trans (add_le_add h.2.1 h'.2.1),
    (abs_sub _ _).trans (add_le_add h.2.2 h'.2.2)⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add h.1 h'.1)

lemma mul (h : Ap B t x x0) (h' : Ap B' t y y0) : Ap (2 * B * B') t (x * y) (x0 * y0) := by
  have hB := h.nonneg
  have hB' := h'.nonneg
  have h2 : B * B' ≤ 2 * B * B' := by nlinarith [mul_nonneg hB hB']
  refine ⟨?_, ?_, ?_⟩
  · have e : x * y - x0 * y0 = (x - x0) * y + x0 * (y - y0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul h.1 h'.2.1 (abs_nonneg _) ((abs_nonneg _).trans h.1))
      (mul_le_mul h.2.2 h'.1 (abs_nonneg _) hB)).trans (le_of_eq (by ring))
  · rw [abs_mul]; exact (mul_le_mul h.2.1 h'.2.1 (abs_nonneg _) hB).trans h2
  · rw [abs_mul]; exact (mul_le_mul h.2.2 h'.2.2 (abs_nonneg _) hB).trans h2

end Ap

/-! ## Summing the terms -/

/-- From term estimates to an estimate of the double sum. -/
lemma sum_err (L : ℕ) (E M : ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n v, 0 < n → n ≤ L → v ≤ 2 * n → ‖E n v - M n v‖ ≤ B) :
    ‖∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹ * ∑ v ∈ range (2 * (k + 1) + 1), E (k + 1) v
      - ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹ * ∑ v ∈ range (2 * (k + 1) + 1), M (k + 1) v‖
      ≤ L * (2 * L + 1) * B := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (2 * (L : ℝ) + 1) * B) fun k hk => ?_).trans (le_of_eq ?_)
  swap
  · rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [mem_range] at hk
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : (((k + 1).factorial : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (k + 1).factorial_pos)
  refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => B) fun v hv => ?_).trans ?_
  · rw [mem_range] at hv
    exact h _ _ (Nat.succ_pos k) hk (by omega)
  rw [sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast (show 2 * (k + 1) + 1 ≤ 2 * L + 1 by omega)

/-- A main term supported on `n ≤ 4`. -/
lemma sum_main (hL : 4 ≤ L) (M : ℕ → ℕ → ℂ) (h : ∀ n v, 4 < n → M n v = 0) :
    ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹ * ∑ v ∈ range (2 * (k + 1) + 1), M (k + 1) v
      = ∑ k ∈ range 4, ((k + 1).factorial : ℂ)⁻¹ * ∑ v ∈ range (2 * (k + 1) + 1), M (k + 1) v := by
  refine (sum_subset (range_mono hL) fun k _ hk => ?_).symm
  rw [mem_range, not_lt] at hk
  rw [sum_eq_zero fun v _ => h _ _ (by omega), mul_zero]

/-! ## Exact terms -/

lemma Ev_zero (h : ∀ (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v), Function.Surjective s →
    ∀ b : Fin r → Fin v, kap (mu j a 0) (items τ s b) = 0) : Ev G j a n r v 0 = 0 := by
  unfold Ev Tv
  rw [sum_eq_zero fun τ _ => ?_, mul_zero]
  refine sum_eq_zero fun s hs => ?_
  rw [sum_eq_zero fun b _ => h τ s (mem_filter.1 hs).2 b, zero_mul, zero_mul]

lemma Ev_vanish (h : Ctx Δ N j a G K R) (hn : 0 < n) (hv : n + 1 < v ∨ 2 * n + r < 2 * v) :
    Ev G j a n r v 0 = 0 := by
  refine Ev_zero fun τ s hs b => ?_
  by_contra hk
  obtain ⟨_, _, _, h1, h2⟩ := supp h hs hk hn
  omega

/-- The derivatives of a constant-weight term, from a closed formula near `0`. -/
lemma tv_derivs (h : Ctx Δ N j a G K R) (hn : 0 < n) (c : ℂ) (f f' : ℂ → ℂ) (f'' : ℂ)
    (h0 : ∀ x : ℂ, ‖x‖ < R → Tv j a N n 0 v x (fun _ _ => c) = f x)
    (h1 : ∀ x : ℂ, ‖x‖ < R → HasDerivAt f (f' x) x) (h2 : HasDerivAt f' f'' 0) :
    Tv j a N n 1 v 0 (fun _ _ => c) = f' 0 ∧ Tv j a N n 2 v 0 (fun _ _ => c) = f'' := by
  have hb : ∀ x : ℂ, ‖x‖ < R → Metric.ball (0 : ℂ) R ∈ nhds x := fun x hx =>
    Metric.isOpen_ball.mem_nhds (by simpa using hx)
  have key : ∀ x : ℂ, ‖x‖ < R → Tv j a N n 1 v x (fun _ _ => c) = f' x := by
    intro x hx
    have hψ := (h.mom x hx.le).2.1
    have d := hasDerivAt_Tv (N := N) (v := v) (r := 0) h.p_lt hψ hn (fun _ _ => c)
    refine d.unique ((h1 x hx).congr_of_eventuallyEq ?_)
    filter_upwards [hb x hx] with y hy
    exact h0 y (by simpa using hy)
  have h00 : ‖(0 : ℂ)‖ < R := by simpa using h.hR
  refine ⟨key 0 h00, ?_⟩
  have d := hasDerivAt_Tv (N := N) (v := v) (r := 1) h.p_lt h.psi0_ne hn (fun _ _ => c)
  refine d.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [hb 0 h00] with y hy
  exact key y (by simpa using hy)

/-- If the merged cumulant vanishes identically, so do all derivatives. -/
lemma tv_derivs_zero (h : Ctx Δ N j a G K R) (hn : 0 < n) (hv : 0 < v) (h2 : n + 2 < 2 * v) (c : ℂ) :
    Tv j a N n 0 v 0 (fun _ _ => c) = 0 ∧ Tv j a N n 1 v 0 (fun _ _ => c) = 0
      ∧ Tv j a N n 2 v 0 (fun _ _ => c) = 0 := by
  have h0 : ∀ x : ℂ, ‖x‖ ≤ R → Tv j a N n 0 v x (fun _ _ => c) = 0 := fun x hx => by
    have hψ := (h.mom x hx).2.1
    rw [Tv_const hψ hn, Emg_zero (mu_zero hψ) hn hv h2, mul_zero]
  refine ⟨h0 0 h.zero_mem, ?_⟩
  exact tv_derivs h hn c (fun _ => 0) (fun _ => 0) 0 (fun x hx => h0 x hx.le)
    (fun x _ => hasDerivAt_const x 0) (hasDerivAt_const _ _)

/-- The derivatives of the two cycle terms `n = v = 1, 2`. -/
lemma cyc1 (h : Ctx Δ N j a G K R) (c : ℝ) :
    Tv j a N 1 1 1 0 (fun _ _ => (c : ℂ)) = ((-(c / 2) * m3 j a : ℝ) : ℂ)
    ∧ Tv j a N 1 2 1 0 (fun _ _ => (c : ℂ)) = ((-(c / 2) * (m4 j a - m2 j ^ 2) : ℝ) : ℂ) := by
  have d := fun (x : ℂ) (hx : ‖x‖ ≤ R) (q : ℕ) =>
    hasDerivAt_mu' (j := j) (a := a) h.p_lt (h.mom x hx).2.1 q
  have key := tv_derivs (v := 1) (N := N) h one_pos (c : ℂ)
    (fun x => -((c : ℂ) / 2) * mu j a x 2)
    (fun x => -((c : ℂ) / 2) * (mu j a x 3 - mu j a x 2 * mu j a x 1))
    (-((c : ℂ) / 2) * ((mu j a 0 4 - mu j a 0 3 * mu j a 0 1)
      - ((mu j a 0 3 - mu j a 0 2 * mu j a 0 1) * mu j a 0 1
        + mu j a 0 2 * (mu j a 0 2 - mu j a 0 1 * mu j a 0 1))))
    (fun x hx => by
      have hψ := (h.mom x hx.le).2.1
      rw [Tv_const hψ one_pos, E11, Nat.factorial_one, Nat.cast_one]
      ring)
    (fun x hx => (d x hx.le 2).const_mul _)
    (((d 0 h.zero_mem 3).sub ((d 0 h.zero_mem 2).mul (d 0 h.zero_mem 1))).const_mul _)
  rw [key.1, key.2, h.mu1, h.mu2, h.mu3, h.mu4]
  constructor <;> push_cast <;> ring

lemma cyc2 (h : Ctx Δ N j a G K R) (c : ℝ) :
    Tv j a N 2 1 2 0 (fun _ _ => (c : ℂ)) = ((-c * (m2 j * m3 j a) : ℝ) : ℂ)
    ∧ Tv j a N 2 2 2 0 (fun _ _ => (c : ℂ))
      = ((-c * (m3 j a ^ 2 + m2 j * (m4 j a - m2 j ^ 2)) : ℝ) : ℂ) := by
  have d := fun (x : ℂ) (hx : ‖x‖ ≤ R) (q : ℕ) =>
    hasDerivAt_mu' (j := j) (a := a) h.p_lt (h.mom x hx).2.1 q
  have key := tv_derivs (v := 2) (N := N) h two_pos (c : ℂ)
    (fun x => -((c : ℂ) / 2) * (mu j a x 2 * mu j a x 2))
    (fun x => -(c : ℂ) * (mu j a x 2 * (mu j a x 3 - mu j a x 2 * mu j a x 1)))
    (-(c : ℂ) * ((mu j a 0 3 - mu j a 0 2 * mu j a 0 1) * (mu j a 0 3 - mu j a 0 2 * mu j a 0 1)
      + mu j a 0 2 * ((mu j a 0 4 - mu j a 0 3 * mu j a 0 1)
        - ((mu j a 0 3 - mu j a 0 2 * mu j a 0 1) * mu j a 0 1
          + mu j a 0 2 * (mu j a 0 2 - mu j a 0 1 * mu j a 0 1)))))
    (fun x hx => by
      have hψ := (h.mom x hx.le).2.1
      rw [Tv_const hψ two_pos, E22 (mu_zero hψ)]
      simp [Nat.factorial]
      ring)
    (fun x hx => (((d x hx.le 2).mul (d x hx.le 2)).const_mul _).congr_deriv (by ring))
    (((d 0 h.zero_mem 2).mul ((d 0 h.zero_mem 3).sub
      ((d 0 h.zero_mem 2).mul (d 0 h.zero_mem 1)))).const_mul _)
  rw [key.1, key.2, h.mu1, h.mu2, h.mu3, h.mu4]
  constructor <;> push_cast <;> ring

/-- A term is a constant-weight term up to the error of the weight. -/
lemma Ev_near (h : Ctx Δ N j a G K R) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n) (c : ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v,
      kap (mu j a 0) (items τ s b) ≠ 0 → ‖(NT G j n v τ s : ℂ) - c‖ ≤ M) :
    ‖Ev G j a n r v 0 - Tv j a N n r v 0 (fun _ _ => c)‖ ≤ Wm K Δ L * M := by
  unfold Ev
  rw [Tv_sub]
  exact Tv_le h hn hr hv h.zero_mem _ hM hU

/-- `n = v`, `r ≤ 2`: the weight is `c = (N)_n / N^n` up to `Dev + CL / j`. -/
lemma NT_cycle (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hr : r ≤ 2)
    {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin n} (hs : Function.Surjective s)
    {b : Fin r → Fin n} (hk : kap (mu j a 0) (items τ s b) ≠ 0) :
    ‖(NT G j n n τ s : ℂ) - (cf N n n : ℂ)‖ ≤ devL L N j G + CL L / j := by
  have hj := h.jpos
  obtain ⟨hl, _, _, _, _⟩ := supp h hs hk hn0
  have hA := adjInj_of_kap h.mu1 hs hk (by omega)
  have hu := apairs_card hA
  have hk' := ncst_le τ
  have hz : (if n = n - 1 then 1 else 0) = 0 := if_neg (by omega)
  have h1 := dev_supp (L := L) h hs hk hn0 hn (by rw [hz, hu]; omega)
  rw [hz, pow_zero, one_mul] at h1
  have h2 := Nt_near h hl hA hn
  have h3 : cf N n n ≤ 1 := by
    have := cf_le (N := N) (n := n) (v := n) (by have := h.N5; omega) le_rfl
    simpa using this
  have h4 : cf N n n * (CL L / j) ≤ CL L / j :=
    mul_le_of_le_one_left (div_nonneg (zero_le_one.trans (one_le_CL L)) hj.le) h3
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub_le _ (Nt N j τ s) _).trans (add_le_add h1 (h2.trans h4))

/-! ## The sum of the trees, `n = 1, 2` -/

/-- The number of mark positions giving all degrees two. -/
def gc (s : Fin n × Fin 2 → Fin v) : ℕ :=
  (univ.filter fun b : Fin 2 → Fin v => ∀ u, (∑ i, ((if u = s (i, 0) then 1 else 0)
    + if u = s (i, 1) then 1 else 0)) + (univ.filter fun k => b k = u).card = 2).card

lemma dg_items (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (b : Fin r → Fin v) (B : Finset (Fin n ⊕ Fin r))
    (u : Fin v) : dg (items τ s b) univ u = (∑ i, ((if u = s (i, 0) then 1 else 0)
      + if u = s (i, 1) then 1 else 0)) + (univ.filter fun k => b k = u).card := by
  unfold dg
  rw [Fintype.sum_sum_type, card_filter]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have : vtx (items τ s b (Sum.inl i)) = {s (i, 0), s (i, 1)} := rfl
    rw [this, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]
  · refine sum_congr rfl fun k _ => ?_
    have : vtx (items τ s b (Sum.inr k)) = {b k} := rfl
    rw [this, Multiset.count_singleton]
    exact if_congr eq_comm rfl rfl

/-- The cumulant of a tree with two marks. -/
lemma tree_kap {m : ℕ → ℂ} (h0 : m 0 = 1) (h1 : m 1 = 0) {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : v = n + 1) (hinj : Function.Injective (qof s)) (hd : ∀ i, ¬(qof s i).IsDiag)
    (τ : Fin n → Bool) (b : Fin 2 → Fin v) :
    kap m (items τ s b)
      = if ∀ u, dg (items τ s b) univ u = 2 then m 2 ^ v else 0 := by
  have hpos := fun u => dg_pos τ hs b u
  split_ifs with h2
  swap
  · by_contra hk
    refine h2 fun u => ?_
    have a1 : ∀ w, 2 ≤ dg (items τ s b) univ w := fun w => by
      have x1 := hpos w
      have x2 := kap_dg_ne_one h1 _ hk w
      omega
    have a2 := sum_dg τ s b
    by_contra h
    have : ∑ _u : Fin v, 2 < ∑ u, dg (items τ s b) univ u :=
      sum_lt_sum (fun w _ => a1 w) ⟨u, mem_univ _, lt_of_le_of_ne (a1 u) (Ne.symm h)⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, a2] at this
    omega
  have hM : ∀ B, Mf (momS m) (items τ s b) B = ∏ u, m (dg (items τ s b) B u) := fun B => by
    rw [Mf_momS, if_pos (valid_items hinj hd b B)]
  have e : kap m (items τ s b) = Mf (momS m) (items τ s b) univ := by
    have : Nonempty (Fin v) := ⟨⟨0, by omega⟩⟩
    have hne : (univ : Finset (Fin n ⊕ Fin 2)).Nonempty := ⟨Sum.inr 0, mem_univ _⟩
    refine cum_eq_moment _ _ hne fun B _ hBne hBu => ?_
    by_cases hz : ∃ u, dg (items τ s b) (univ \ B) u = 1
    · obtain ⟨u, hu⟩ := hz
      rw [hM (univ \ B), prod_eq_zero (mem_univ u) (by rw [hu, h1]), mul_zero]
    push Not at hz
    exfalso
    have hsplit : ∀ u, dg (items τ s b) (univ \ B) u + dg (items τ s b) B u = 2 := fun u => by
      exact (sum_sdiff (subset_univ B)).trans (h2 u)
    have hmem : ∀ (C : Finset (Fin n ⊕ Fin 2)) x, x ∈ C → ∀ u ∈ vtx (items τ s b x),
        1 ≤ dg (items τ s b) C u := fun C x hx u hu =>
      (Multiset.count_pos.2 hu).trans_le
        (single_le_sum (f := fun y => (vtx (items τ s b y)).count u) (fun _ _ => Nat.zero_le _) hx)
    have hvtx : ∀ x, ∃ u, u ∈ vtx (items τ s b x) := by
      intro x
      rcases x with i | k
      · exact ⟨s (i, 0), by simp [items, vtx, lk]⟩
      · exact ⟨b k, by simp [items, vtx]⟩
    have hclosed : ∀ i, dg (items τ s b) (univ \ B) (s (i, 0)) = 2
        ↔ dg (items τ s b) (univ \ B) (s (i, 1)) = 2 := by
      intro i
      have m0 : s (i, 0) ∈ vtx (items τ s b (Sum.inl i)) := by simp [items, vtx, lk]
      have m1 : s (i, 1) ∈ vtx (items τ s b (Sum.inl i)) := by simp [items, vtx, lk]
      by_cases hi : Sum.inl i ∈ univ \ B
      · have a0 := hmem _ _ hi _ m0
        have a1 := hmem _ _ hi _ m1
        have b0 := hz (s (i, 0))
        have b1 := hz (s (i, 1))
        have c0 := hsplit (s (i, 0))
        have c1 := hsplit (s (i, 1))
        omega
      · have hiB : Sum.inl i ∈ B := by
          by_contra h
          exact hi (mem_sdiff.2 ⟨mem_univ _, h⟩)
        have a0 := hmem _ _ hiB _ m0
        have a1 := hmem _ _ hiB _ m1
        have b0 := hz (s (i, 0))
        have b1 := hz (s (i, 1))
        have c0 := hsplit (s (i, 0))
        have c1 := hsplit (s (i, 1))
        omega
    by_cases hex : ∃ u, dg (items τ s b) (univ \ B) u = 2
    · have hall := hc (fun u => dg (items τ s b) (univ \ B) u = 2) hclosed hex
      obtain ⟨x, hx⟩ := hBne
      obtain ⟨u, hu⟩ := hvtx x
      have := hmem B x hx u hu
      have := hsplit u
      have := hall u
      omega
    · push Not at hex
      refine hBu (eq_univ_of_forall fun x => ?_)
      by_contra hx
      obtain ⟨u, hu⟩ := hvtx x
      have h3 := hmem _ x (mem_sdiff.2 ⟨mem_univ x, hx⟩) u hu
      have := hz u
      have := hex u
      have := hsplit u
      omega
  rw [e, hM]
  simp only [h2]
  rw [prod_const, card_univ, Fintype.card_fin]

/-- A tree shape. -/
def TreeS (s : Fin n × Fin 2 → Fin v) : Prop :=
  (∀ i k, qof s i = qof s k → i = k) ∧ ∀ i, ¬(qof s i).IsDiag

instance (s : Fin n × Fin 2 → Fin v) : Decidable (TreeS s) := by unfold TreeS; infer_instance

/-- The trees with `n = 1, 2`, evaluated. -/
lemma Tv_tree (h : Ctx Δ N j a G K R) {A : ℝ} (hv : v = n + 1) (c : ℕ)
    (hA : ∀ s : Fin n × Fin 2 → Fin v, Function.Surjective s → TreeS s →
      Conn (fun i => s (i, 0)) (fun i => s (i, 1))
        ∧ ∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s = A)
    (hc : ∑ s ∈ shapes n v, (if TreeS s then gc s else 0) = c) :
    Tv j a N n 2 v 0 (fun τ s => (Nt N j τ s : ℂ))
      = (((v.factorial : ℝ)⁻¹ * (1 / 2) ^ n * (c * m2 j ^ v * A) : ℝ) : ℂ) := by
  have h0 := mu_zero h.psi0_ne
  rw [Tv_indep h.psi0_ne]
  have key : ∀ s ∈ shapes n v, ∑ τ : Fin n → Bool,
        (∑ b : Fin 2 → Fin v, kap (mu j a 0) (items τ s b)) * ((-1) ^ ncst τ * (Nt N j τ s : ℂ))
      = ((if TreeS s then gc s else 0 : ℕ) : ℂ) * ((m2 j : ℂ) ^ v * (A : ℂ)) := by
    intro s hs
    have hsurj := (mem_filter.1 hs).2
    by_cases ht : TreeS s
    swap
    · rw [if_neg ht, Nat.cast_zero, zero_mul]
      refine sum_eq_zero fun τ _ => ?_
      rw [sum_eq_zero fun b _ => ?_, zero_mul]
      by_contra hk
      have hcn := conn_of_kap h0 hsurj hk
      obtain ⟨hinj, hd⟩ := tree_distinct hcn hv
      exact ht ⟨fun i k hik => hinj hik, hd⟩
    obtain ⟨hcn, halt⟩ := hA s hsurj ht
    have hinj : Function.Injective (qof s) := fun i k hik => ht.1 i k hik
    rw [sum_indep h0 hinj ht.2, if_pos ht]
    have e1 : ∑ b : Fin 2 → Fin v, kap (mu j a 0) (items (fun _ => false) s b)
        = (gc s : ℂ) * (m2 j : ℂ) ^ v := by
      unfold gc
      rw [card_filter, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [tree_kap h0 h.mu1 hsurj hcn hv hinj ht.2, h.mu2]
      have : (∀ u, dg (items (fun _ => false) s b) univ u = 2)
          ↔ ∀ u, (∑ i, ((if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0))
            + (univ.filter fun k => b k = u).card = 2 :=
        forall_congr' fun u => by rw [dg_items (fun _ => false) s b univ u]
      rw [if_congr this rfl rfl]
      split_ifs <;> simp
    have e2 : ∑ τ : Fin n → Bool, (-1 : ℂ) ^ ncst τ * (Nt N j τ s : ℂ) = (A : ℂ) := by
      rw [← halt]; push_cast; rfl
    rw [e1, e2, mul_assoc]
  rw [sum_congr rfl key, ← sum_mul, ← Nat.cast_sum, hc]
  push_cast
  ring

end

end BoundedDegree.Local
