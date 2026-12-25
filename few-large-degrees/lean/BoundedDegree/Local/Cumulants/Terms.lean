module

public import BoundedDegree.Local.Cumulants.LocalPoly

@[expose] public section

/-!
# Bounds for the single terms `Ev`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

/-- The uniform weight. -/
def Wm (K : ℝ) (Δ L : ℕ) : ℝ := 1 + ∑ n ∈ range (L + 1), ∑ r ∈ range 5, ∑ v ∈ range (2 * L + 1),
  Wt K (4 * (Δ : ℝ) + 1) L n r v

lemma Wt_nonneg (hK : 1 ≤ K) (L n r v : ℕ) : 0 ≤ Wt K (4 * (Δ : ℝ) + 1) L n r v := by
  have : 0 ≤ Bk K (4 * (Δ : ℝ) + 1) L := Bk_nonneg (zero_le_one.trans hK) (by positivity) L
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => this

lemma one_le_Wm (hK : 1 ≤ K) : 1 ≤ Wm K Δ L :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Wt_nonneg hK _ _ _ _)

lemma Wt_le_Wm (hK : 1 ≤ K) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n) :
    Wt K (4 * (Δ : ℝ) + 1) L n r v ≤ Wm K Δ L := by
  unfold Wm
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (single_le_sum (f := fun n => ∑ r ∈ range 5, ∑ v ∈ range (2 * L + 1),
    Wt K (4 * (Δ : ℝ) + 1) L n r v) (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Wt_nonneg hK _ _ _ _) (mem_range.2 (Nat.lt_succ_of_le hn)))
  refine le_trans ?_ (single_le_sum (f := fun r => ∑ v ∈ range (2 * L + 1),
    Wt K (4 * (Δ : ℝ) + 1) L n r v) (fun _ _ => sum_nonneg fun _ _ => Wt_nonneg hK _ _ _ _)
    (mem_range.2 (Nat.lt_succ_of_le hr)))
  exact single_le_sum (f := fun v => Wt K (4 * (Δ : ℝ) + 1) L n r v) (fun _ _ => Wt_nonneg hK _ _ _ _)
    (mem_range.2 (by omega))

/-- Term bound from a bound of the weight on the support. -/
lemma Tv_le (h : Ctx Δ N j a G K R) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n) {x : ℂ}
    (hx : ‖x‖ ≤ R) (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v,
      kap (mu j a x) (items τ s b) ≠ 0 → ‖U τ s‖ ≤ M) :
    ‖Tv j a N n r v x U‖ ≤ Wm K Δ L * M := by
  obtain ⟨_, hψ, hmu⟩ := h.mom x hx
  refine (norm_Tv_le h.hK (by have := Nat.cast_nonneg (α := ℝ) Δ; linarith) hn hr hv hψ hmu U hM
    hU).trans ?_
  exact mul_le_mul_of_nonneg_right (Wt_le_Wm h.hK hn hr hv) hM

/-- The factored form: trees and cycles. -/
lemma indep_le (h : Ctx Δ N j a G K R) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n)
    (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v, kap (mu j a 0) (items τ s b) ≠ 0 →
      (Function.Injective (qof s) ∧ ∀ i, ¬(qof s i).IsDiag)
        ∧ ‖∑ τ' : Fin n → Bool, (-1 : ℂ) ^ ncst τ' * U τ' s‖ ≤ M) :
    ‖Tv j a N n r v 0 U‖ ≤ Wm K Δ L * M := by
  obtain ⟨_, hψ, hmu⟩ := h.mom 0 h.zero_mem
  have hQ : (1 : ℝ) ≤ 4 * (Δ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) Δ; linarith
  have hB : 0 ≤ Bk K (4 * (Δ : ℝ) + 1) L := Bk_nonneg (zero_le_one.trans h.hK) (by positivity) L
  rw [Tv_indep hψ, norm_mul]
  have h1 : ‖(v.factorial : ℂ)⁻¹ * (1 / 2 : ℂ) ^ n‖ ≤ 1 / 2 ^ n := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have : (v.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast v.factorial_pos)
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    simp [one_div, inv_pow]
  have h2 : ‖∑ s ∈ shapes n v, ∑ τ : Fin n → Bool,
        (∑ b : Fin r → Fin v, kap (mu j a 0) (items τ s b)) * ((-1) ^ ncst τ * U τ s)‖
      ≤ ∑ s ∈ shapes n v, (∑ _b : Fin r → Fin v, Bk K (4 * (Δ : ℝ) + 1) L) * M := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
    have hsurj := (mem_filter.1 hs).2
    by_cases h0 : ∀ τ (b : Fin r → Fin v), kap (mu j a 0) (items τ s b) = 0
    · rw [sum_eq_zero fun τ _ => by rw [sum_eq_zero fun b _ => h0 τ b, zero_mul], norm_zero]
      exact mul_nonneg (sum_nonneg fun _ _ => hB) hM
    push Not at h0
    obtain ⟨τ0, b0, hk⟩ := h0
    obtain ⟨⟨hinj, hd⟩, hle⟩ := hU τ0 s hsurj b0 hk
    rw [sum_indep (mu_zero hψ) hinj hd, norm_mul]
    refine mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)) hle (norm_nonneg _)
      (sum_nonneg fun _ _ => hB)
    exact norm_kap_le h.hK hQ hn hr hv hψ hmu _ _ _
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  have h3 : (1 / 2 ^ n : ℝ) * (∑ s ∈ shapes n v, (∑ _b : Fin r → Fin v, Bk K (4 * (Δ : ℝ) + 1) L) * M)
      = (1 / 2 ^ n) * (∑ s ∈ shapes n v, ∑ _b : Fin r → Fin v, Bk K (4 * (Δ : ℝ) + 1) L) * M := by
    rw [← sum_mul]; ring
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ hM
  refine le_trans ?_ (Wt_le_Wm h.hK hn hr hv)
  unfold Wt
  rw [sum_const (s := (univ : Finset (Fin n → Bool))), card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hB)
  have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine le_trans ((div_le_one (by positivity)).2 h4) ?_
  exact_mod_cast Nat.one_le_two_pow

/-! ## Bounds for `N^z t` -/

/-- The common constant. -/
def CL (L : ℕ) : ℝ := 2 ^ L * (8 * ((L : ℝ) + 1) ^ 2)

lemma one_le_CL (L : ℕ) : 1 ≤ CL L := by
  have h1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 8 * ((L : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := one_le_pow₀ (by
      have := Nat.cast_nonneg (α := ℝ) L; linarith)
    linarith
  exact one_le_mul_of_one_le_of_one_le h1 h2

namespace Ctx

variable (h : Ctx Δ N j a G K R)
include h

lemma D_ge : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h.hjN
lemma D_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := h.jpos.trans_le h.D_ge
lemma D_eq : ((N - 1 : ℕ) : ℝ) = N - 1 := by
  rw [Nat.cast_sub (by have := h.N5; omega), Nat.cast_one]
lemma ND2 : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := by
  rw [div_le_iff₀ h.D_pos, h.D_eq]
  have : (5 : ℝ) ≤ N := by exact_mod_cast h.N5
  linarith
lemma ND1 : 1 ≤ (N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
  rw [le_div_iff₀ h.D_pos, h.D_eq]; linarith
lemma delta0 : 0 ≤ 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) :=
  sub_nonneg.2 (one_div_le_one_div_of_le h.jpos h.D_ge)
lemma delta1 : 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) ≤ 1 / j := by
  have := one_div_pos.2 h.D_pos; linarith

end Ctx

/-- The normalised falling factorial. -/
def cf (N n v : ℕ) : ℝ := (N.descFactorial v : ℝ) / (N : ℝ) ^ n

lemma cf_nonneg (N n v : ℕ) : 0 ≤ cf N n v := by unfold cf; positivity

lemma cf_le (hN : 0 < N) (hv : v ≤ n) : cf N n v ≤ 1 / (N : ℝ) ^ (n - v) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cf
  rw [div_le_div_iff₀ (pow_pos hN' _) (pow_pos hN' _), one_mul]
  have h1 : (N.descFactorial v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast Nat.descFactorial_le_pow N v
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_cancel' hv]

lemma cf_succ_le (hN : 0 < N) : cf N n (n + 1) ≤ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cf
  rw [div_le_iff₀ (pow_pos hN' _), ← pow_succ']
  exact_mod_cast Nat.descFactorial_le_pow N (n + 1)

lemma iota_le (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : (pat τ s).iota ≤ n ^ 2 := by
  have h1 : (pat τ s).H.card ≤ n := by
    rw [pat_H]
    exact card_image_le.trans ((card_filter_le _ _).trans (by simp))
  unfold Pattern.iota
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h1 2)

/-- `|N^z t| ≤ C / j^{n - v}` for an admissible shape with `v ≤ n`. -/
lemma Nt_le (h : Ctx Δ N j a G K R) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hl : NoLoop τ s) (hv : v ≤ n) (had : v ≤ (apairs τ s).card + ncst τ) (hn : n ≤ L) :
    |Nt N j τ s| ≤ CL L / (j : ℝ) ^ (n - v) := by
  have hj := h.jpos
  have hN := h.Npos
  have hD := h.D_pos
  have hu : (apairs τ s).card ≤ n - ncst τ := by
    rw [← pat_u, ← pat_m τ s]
    unfold Pattern.u Pattern.H Pattern.m
    exact (List.toFinset_card_le _).trans (by simp)
  have hk := ncst_le τ
  set u := (apairs τ s).card with hu'
  set l := ncst τ with hl'
  rw [Nt_eq (by have := h.N5; omega) hl, ← hu', ← hl']
  have h1 : |1 - ((pat τ s).iota : ℝ) * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ))| ≤ 1 + (n : ℝ) ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, Nat.abs_cast, abs_of_nonneg h.delta0]
    have h2 : ((pat τ s).iota : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast iota_le τ s
    have h3 : 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) ≤ 1 := by
      refine h.delta1.trans ?_
      rw [div_le_one hj]
      exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
    nlinarith [mul_le_mul h2 h3 h.delta0 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  have h2 : (N.descFactorial v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ u
      / ((j : ℝ) ^ (n - l) * (N : ℝ) ^ l) ≤ 2 ^ n / (j : ℝ) ^ (n - v) := by
    have e1 : (N.descFactorial v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ u
        / ((j : ℝ) ^ (n - l) * (N : ℝ) ^ l)
        = (N.descFactorial v : ℝ) * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ u
          / ((j : ℝ) ^ (n - l - u) * (N : ℝ) ^ (u + l)) := by
      have e2 : (j : ℝ) ^ (n - l) = (j : ℝ) ^ (n - l - u) * (j : ℝ) ^ u := by
        rw [← pow_add, Nat.sub_add_cancel hu]
      rw [e2, pow_add, div_pow, div_pow]
      field_simp
    rw [e1]
    have h3 : (N.descFactorial v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast Nat.descFactorial_le_pow N v
    have h4 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ u ≤ 2 ^ n :=
      (pow_le_pow_left₀ (zero_le_one.trans h.ND1) h.ND2 u).trans
        (pow_le_pow_right₀ (by norm_num) (hu.trans (Nat.sub_le _ _)))
    have h5 : (j : ℝ) ^ (n - v) * (N : ℝ) ^ v ≤ (j : ℝ) ^ (n - l - u) * (N : ℝ) ^ (u + l) := by
      have e3 : n - v = (n - l - u) + (u + l - v) := by omega
      have e4 : (N : ℝ) ^ (u + l) = (N : ℝ) ^ (u + l - v) * (N : ℝ) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel had]
      rw [e3, pow_add, e4, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hj.le h.jleN _) (by positivity)) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (pow_pos hj _)]
    calc (N.descFactorial v : ℝ) * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ u * (j : ℝ) ^ (n - v)
        ≤ (N : ℝ) ^ v * 2 ^ n * (j : ℝ) ^ (n - v) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 ?_ (by positivity)) (by positivity)
          exact pow_nonneg (zero_le_one.trans h.ND1) _
      _ = 2 ^ n * ((j : ℝ) ^ (n - v) * (N : ℝ) ^ v) := by ring
      _ ≤ 2 ^ n * ((j : ℝ) ^ (n - l - u) * (N : ℝ) ^ (u + l)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold CL
  have hL : (n : ℝ) ≤ L := by exact_mod_cast hn
  have h6 : (n : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) ?_ (by positivity) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

/-- `N^z t = c (1 + O(1/j))` when the adjacency pairs are distinct. -/
lemma Nt_near (h : Ctx Δ N j a G K R) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hl : NoLoop τ s) (hA : AdjInj τ s) (hn : n ≤ L) :
    |Nt N j τ s - cf N n v| ≤ cf N n v * (CL L / j) := by
  have hj := h.jpos
  have hN := h.Npos
  have hD := h.D_pos
  have hk := ncst_le τ
  set l := ncst τ with hl'
  set x : ℝ := (N : ℝ) / ((N - 1 : ℕ) : ℝ) with hx
  set δ : ℝ := 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) with hδ
  set ι : ℝ := ((pat τ s).iota : ℝ) with hι
  have e : Nt N j τ s = cf N n v * (x ^ (n - l) * (1 - ι * δ)) := by
    rw [Nt_eq (by have := h.N5; omega) hl, apairs_card hA, ← hl', ← hδ, ← hι]
    unfold cf
    have hn' : (N : ℝ) ^ n = (N : ℝ) ^ (n - l) * (N : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hn', hx, div_pow, div_pow]
    field_simp
  have x1 : 1 ≤ x := h.ND1
  have x2 : x ≤ 2 := h.ND2
  have hpow : x ^ (n - l) ≤ 2 ^ L :=
    (pow_le_pow_left₀ (zero_le_one.trans x1) x2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : x ^ (n - l) - 1 ≤ (L : ℝ) * 2 ^ L * (1 / j) := by
    have hg : x ^ (n - l) - 1 = (∑ i ∈ range (n - l), x ^ i) * (x - 1) := (geom_sum_mul x (n - l)).symm
    have hs : ∑ i ∈ range (n - l), x ^ i ≤ (L : ℝ) * 2 ^ L := by
      refine (sum_le_sum (g := fun _ => (2 : ℝ) ^ L) fun i hi => ?_).trans ?_
      · rw [mem_range] at hi
        exact (pow_le_pow_left₀ (zero_le_one.trans x1) x2 _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      · rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - l ≤ L by omega)) (by positivity)
    have hx1 : x - 1 ≤ 1 / j := by
      have : x - 1 = 1 / ((N - 1 : ℕ) : ℝ) := by
        rw [hx, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne', h.D_eq]; ring
      rw [this]
      exact one_div_le_one_div_of_le hj h.D_ge
    rw [hg]
    exact mul_le_mul hs hx1 (by linarith) (by positivity)
  have h2 : ι * δ ≤ (L : ℝ) ^ 2 * (1 / j) := by
    refine mul_le_mul ?_ h.delta1 h.delta0 (by positivity)
    rw [hι]
    exact_mod_cast (iota_le τ s).trans (Nat.pow_le_pow_left hn 2)
  have h3 : |x ^ (n - l) * (1 - ι * δ) - 1| ≤ CL L / j := by
    have e2 : x ^ (n - l) * (1 - ι * δ) - 1 = (x ^ (n - l) - 1) - x ^ (n - l) * (ι * δ) := by ring
    have p1 : (1 : ℝ) ≤ x ^ (n - l) := one_le_pow₀ x1
    have p2 : 0 ≤ ι * δ := mul_nonneg (by rw [hι]; positivity) h.delta0
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (mul_nonneg (by positivity) p2)]
    refine (add_le_add h1 (mul_le_mul hpow h2 p2 (by positivity))).trans ?_
    unfold CL
    have e3 : (L : ℝ) * 2 ^ L * (1 / j) + 2 ^ L * ((L : ℝ) ^ 2 * (1 / j))
        = 2 ^ L * ((L : ℝ) + (L : ℝ) ^ 2) / j := by ring
    rw [e3]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hj.le
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  rw [e, show cf N n v * (x ^ (n - l) * (1 - ι * δ)) - cf N n v
    = cf N n v * (x ^ (n - l) * (1 - ι * δ) - 1) by ring, abs_mul, abs_of_nonneg (cf_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left h3 (cf_nonneg _ _ _)

/-- Bounds for the alternating sum. -/
lemma alt_le (h : Ctx Δ N j a G K R) (s : Fin n × Fin 2 → Fin v) (hinj : Function.Injective (qof s))
    (hd : ∀ i, ¬(qof s i).IsDiag) (hn0 : 0 < n) (hn : n ≤ L) :
    (v = n + 1 → |∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s| ≤ CL L * (N / j))
    ∧ (v = n + 1 → 3 ≤ n → |∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s| ≤ CL L / j)
    ∧ (v = n → 3 ≤ n → |∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s| ≤ CL L / (j : ℝ) ^ 2) := by
  have hj := h.jpos
  have hN := h.Npos
  have hD := h.D_pos
  have hDj := h.D_ge
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
  have hD1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := hj1.trans hDj
  have halt := alt_t (N := N) (j := j) (by have := h.N5; omega) (by have := h.j4; omega) s hinj hd
  rw [halt]
  set D : ℝ := ((N - 1 : ℕ) : ℝ) with hDdef
  set δ : ℝ := 1 / (j : ℝ) - 1 / D with hδ
  have δ0 : 0 ≤ δ := h.delta0
  have δ1 : δ ≤ 1 / j := h.delta1
  have hμ : ((meet s).card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (meet s).card ≤ L ^ 2 := by
      unfold meet
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn 2)
    exact_mod_cast this
  set μ : ℝ := ((meet s).card : ℝ) with hμd
  have μ0 : 0 ≤ μ := Nat.cast_nonneg _
  have hx : ((N : ℝ) / D) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (zero_le_one.trans h.ND1) h.ND2 2
    linarith
  have hx0 : 0 ≤ ((N : ℝ) / D) ^ 2 := sq_nonneg _
  have inv1 : ∀ k : ℕ, (1 / D) ^ k ≤ 1 := fun k =>
    pow_le_one₀ (by positivity) ((div_le_one hD).2 hD1)
  have invk : ∀ k m : ℕ, m ≤ k → (1 / D) ^ k ≤ (1 / j) ^ m := fun k m hm => by
    refine (pow_le_pow_of_le_one (by positivity) ((div_le_one hD).2 hD1) hm).trans ?_
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hj hDj) m
  have c0 : 0 ≤ (N.descFactorial v : ℝ) / (N : ℝ) ^ n := by positivity
  have main : ∀ e1 e2 : ℝ, (1 / D) ^ n ≤ e1 → (1 / D) ^ (n - 2) ≤ e2 → 0 ≤ e2 →
      |(N.descFactorial v : ℝ) / (N : ℝ) ^ n * ((1 / D) ^ n - δ * μ * (((N : ℝ) / D) ^ 2 * (1 / D) ^ (n - 2)))|
        ≤ (N.descFactorial v : ℝ) / (N : ℝ) ^ n * (e1 + (1 / j) * (L : ℝ) ^ 2 * (4 * e2)) := by
    intro e1 e2 h1 h2 h3
    rw [abs_mul, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) c0
    · rw [abs_of_nonneg (by positivity)]; exact h1
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg δ0 μ0) (mul_nonneg hx0 (by positivity)))]
      exact mul_le_mul (mul_le_mul δ1 hμ μ0 (by positivity))
        (mul_le_mul hx h2 (by positivity) (by norm_num)) (mul_nonneg hx0 (by positivity))
        (by positivity)
  have hCL : 8 * ((L : ℝ) + 1) ^ 2 ≤ CL L := by
    unfold CL
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  refine ⟨fun hv => ?_, fun hv h3 => ?_, fun hv h3 => ?_⟩
  · have hc : (N.descFactorial v : ℝ) / (N : ℝ) ^ n ≤ N := by
      rw [hv]; exact cf_succ_le (by have := h.N5; omega)
    have hNj : (1 : ℝ) ≤ N / j := by rw [le_div_iff₀ hj, one_mul]; exact h.jleN
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by omega
      have hμ0 : μ = 0 := by
        rw [hμd, Nat.cast_eq_zero, card_eq_zero]
        unfold meet
        rw [powersetCard_eq_empty.2 (by rw [card_univ, Fintype.card_fin]; omega), filter_empty]
      have e : (N.descFactorial v : ℝ) / (N : ℝ) ^ n * (1 / D) ^ n = 1 := by
        rw [hv, h1, pow_one, pow_one]
        have : (N.descFactorial 2 : ℝ) = N * D := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_one, hDdef]; push_cast; ring
        rw [this]; field_simp
      rw [hμ0, mul_zero, zero_mul, sub_zero, e, abs_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_CL L) hNj
    · refine (main (1 / j) 1 (by simpa using invk n 1 (by omega)) (inv1 _) zero_le_one).trans ?_
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      have e : (N : ℝ) * (1 / j + 1 / j * (L : ℝ) ^ 2 * (4 * 1)) = (1 + 4 * (L : ℝ) ^ 2) * (N / j) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans (by nlinarith) hCL) (by positivity)
  · have hc : (N.descFactorial v : ℝ) / (N : ℝ) ^ n ≤ N := by
      rw [hv]; exact cf_succ_le (by have := h.N5; omega)
    have hND : (N : ℝ) * (1 / D) ≤ 2 := by rw [mul_one_div]; exact h.ND2
    refine (main ((1 / D) * (1 / j)) (1 / D) ?_ ?_ (by positivity)).trans ?_
    · refine (pow_le_pow_of_le_one (by positivity) ((div_le_one hD).2 hD1) (show 2 ≤ n by omega)).trans ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hj hDj) (by positivity)
    · simpa using pow_le_pow_of_le_one (by positivity) ((div_le_one hD).2 hD1) (show 1 ≤ n - 2 by omega)
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    have e : (N : ℝ) * (1 / D * (1 / j) + 1 / j * (L : ℝ) ^ 2 * (4 * (1 / D)))
        = (N * (1 / D)) * ((1 + 4 * (L : ℝ) ^ 2) / j) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right hND (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_trans (by nlinarith) hCL) hj.le
  · have hc : (N.descFactorial v : ℝ) / (N : ℝ) ^ n ≤ 1 := by
      have := cf_le (N := N) (n := n) (v := v) (by have := h.N5; omega) hv.le
      rwa [show n - v = 0 by omega, pow_zero, div_one] at this
    refine (main ((1 / j) ^ 2) (1 / j) (invk n 2 (by omega)) (by simpa using invk (n - 2) 1 (by omega))
      (by positivity)).trans ?_
    refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
    have e : ((1 : ℝ) / j) ^ 2 + 1 / j * (L : ℝ) ^ 2 * (4 * (1 / j))
        = (1 + 4 * (L : ℝ) ^ 2) / (j : ℝ) ^ 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (le_trans (by nlinarith) hCL) (by positivity)

/-! ## Facts on the support -/

/-- The data of a shape with non-zero cumulant at `0`. -/
lemma supp (h : Ctx Δ N j a G K R) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) {b : Fin r → Fin v} (hk : kap (mu j a 0) (items τ s b) ≠ 0)
    (hn : 0 < n) :
    NoLoop τ s ∧ Conn (fun i => s (i, 0)) (fun i => s (i, 1)) ∧ 0 < v ∧ v ≤ n + 1
      ∧ 2 * v ≤ 2 * n + r := by
  have h0 := mu_zero h.psi0_ne
  have hc := conn_of_kap h0 hs hk
  have hv : 0 < v := Fin.pos_iff_nonempty.2 ⟨s (⟨0, hn⟩, 0)⟩
  exact ⟨noLoop_of_kap hk, hc, hv, conn_le hc hv, surplus_nonneg h.mu1 hs hk⟩

lemma norm_NT (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) :
    ‖(NT G j n v τ s : ℂ)‖ = NT G j n v τ s := by
  rw [Complex.norm_real, Real.norm_of_nonneg (NT_nonneg G τ s)]

/-- Deterministic bound of a term. -/
lemma Ev_det (h : Ctx Δ N j a G K R) (hn0 : 0 < n) (hn : n ≤ L) (hr : r ≤ 4) (hv : v ≤ 2 * n)
    {x : ℂ} (hx : ‖x‖ ≤ R) (d : ℕ) (hd : ∀ (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v),
      Function.Surjective s → ∀ b : Fin r → Fin v, kap (mu j a x) (items τ s b) ≠ 0 → d ≤ n + 1 - v) :
    ‖Ev G j a n r v x‖ ≤ Wm K Δ L * (N / (j : ℝ) ^ d) := by
  have hj := h.jpos
  have hψ := (h.mom x hx).2.1
  refine Tv_le h hn hr hv hx _ (by positivity) fun τ s hs b hk => ?_
  have hc := conn_of_kap (mu_zero hψ) hs hk
  have hv0 : 0 < v := Fin.pos_iff_nonempty.2 ⟨s (⟨0, hn0⟩, 0)⟩
  rw [norm_NT]
  refine (NT_le G h.hG (by have := h.j4; omega) h.hjN' τ s hc hv0 (conn_le hc hv0)).trans ?_
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hj _)
    (pow_le_pow_right₀ ?_ (hd τ s hs b hk))
  exact_mod_cast (show 1 ≤ j by have := h.j4; omega)

/-- `|N^z T - N^z t| ≤ N^z Dev`. -/
lemma dev_supp (h : Ctx Δ N j a G K R) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) {b : Fin r → Fin v} (hk : kap (mu j a 0) (items τ s b) ≠ 0)
    (hn0 : 0 < n) (hn : n ≤ L)
    (had : v ≤ (apairs τ s).card + ncst τ + (if n = v - 1 then 1 else 0)) :
    |NT G j n v τ s - Nt N j τ s| ≤ (N : ℝ) ^ (if n = v - 1 then 1 else 0) * devL L N j G := by
  obtain ⟨hl, hc, hv0, hv, _⟩ := supp h hs hk hn0
  have := dev_ge (j := j) G L (τ := τ) (s := s) hn (by omega) (pat_connected hs hc hv0)
    (pat_hasLoop hl) (Or.inr (by rw [pat_u, pat_l, pat_z]; exact had))
  rwa [pat_z] at this

end

end BoundedDegree.Local
