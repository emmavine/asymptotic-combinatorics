module

public import IndepPos.Omega
public import IndepPos.Poisson

/-!
# Exact weights on the truncated family
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Sign of a set. -/
noncomputable def chi (S : Finset V) : ℝ := (-1) ^ S.card

omit [Fintype V] in
lemma chi_cases (S : Finset V) : chi S = 1 ∨ chi S = -1 := neg_one_pow_eq_or ℝ _

omit [Fintype V] in
lemma chi_abs (S : Finset V) : |chi S| = 1 := by rcases chi_cases S with h | h <;> rw [h] <;> simp

omit [Fintype V] in
lemma chi_mul_self (S : Finset V) : chi S * chi S = 1 := by rcases chi_cases S with h | h <;> rw [h] <;> norm_num

omit [Fintype V] in
lemma chi_tog (x : V) (S : Finset V) : chi (tog x S) = -chi S := by
  unfold chi
  by_cases h : x ∈ S
  · rw [tog_of_mem h, ← card_erase_add_one h, pow_succ]; ring
  · rw [tog_of_notMem h, card_insert_of_notMem h, pow_succ]; ring

lemma tog_involutive (x : V) : Function.Involutive (tog x) := tog_tog x

lemma sum_tog (x : V) (F : Finset V → ℝ) : ∑ S, F (tog x S) = ∑ S, F S :=
  Equiv.sum_comp (Function.Involutive.toPerm (tog x) (tog_involutive x)) F

namespace Setup

variable {s : Setup V}

lemma est_tog {S : Finset V} {x : V} (h : s.Est S x) : s.Est (tog x S) x := by
  rcases h with h | h
  · left; rw [kept_congr (av_tog (kept_subset_R S h) S)]; exact h
  · exact Or.inr (link_tog_self h)

lemma est_mem_Γ {S : Finset V} (hS : S ∈ s.Γ) {x : V} (h : s.Est S x) : tog x S ∈ s.Γ :=
  (est_pick (v := fun _ : Fin 2 => x) h rfl rfl).mem_Γ hS

/-- Symmetric weights on the moves inside `Γ`, with sum `1 - ζ S` at `S`. -/
structure Weights (s : Setup V) (μ τ : ℝ) (ζ : Finset V → ℝ) (W : Finset V → V → ℝ) : Prop where
  symm : ∀ S x, W (tog x S) x = W S x
  nonneg : ∀ S x, 0 ≤ W S x
  supp : ∀ S x, W S x ≠ 0 → S ∈ s.Γ ∧ tog x S ∈ s.Γ
  row : ∀ S ∈ s.Γ, ∑ x, W S x = 1 - ζ S
  le : ∀ S x, W S x ≤ μ
  floor : ∀ S x, W S x ≠ 0 → τ ≤ W S x
  est : ∀ S ∈ s.Γ, ∀ x, s.Est S x → 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ W S x
  reserved : ∀ S x r, s.θ ≤ s.w S → r ∈ s.av S → r ∈ S → rk s.e (s.av S) r = 0 → W S x ≠ 0 → x ∈ s.kept S

theorem exists_weights {k c T : ℕ} {K τ : ℝ} (hV : 0 < Fintype.card V) (hK : 0 < K) (hgap : s.GammaGap K)
    (hc : c ≤ Fintype.card V) (h1 : ∀ S, s.Ind S → c + s.Δ * (k + 2) ≤ (s.mob S).card)
    (h2 : c + s.Δ * (k + 2) + s.Δ + 2 ≤ s.θ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2))
    (hfail : 2 * (1 - (c : ℝ) / Fintype.card V) ^ (k + 1) ≤ τ)
    (hT : (1 - 1 / (4 * Fintype.card V * K)) ^ T * 2 ^ Fintype.card V ≤ 1)
    (hε : 1 / (4 * Fintype.card V * K) ≤ 1)
    (hH : (T + 4 * Fintype.card V * K) * ((Fintype.card V + 2) * τ) ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2))
    {ζ : Finset V → ℝ} (hζ0 : ∀ S, 0 ≤ ζ S) (hζ : ∀ S, ζ S ≤ τ) (hbal : ∑ S ∈ s.Γ, chi S * (1 - ζ S) = 0) :
    ∃ W, s.Weights ((k + 2 : ℝ) / Fintype.card V + 1 / (2 * (Fintype.card V : ℝ) ^ 2)) τ ζ W := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hV
  have hN0 : 0 < N := by linarith
  -- small weights are removed
  set ω : Finset V → V → ℝ := fun S x => if τ ≤ s.omega (k + 1) S x then s.omega (k + 1) S x else 0 with hω
  have ω0 : ∀ S x, 0 ≤ ω S x := fun S x => by
    simp only [hω]; split_ifs
    · exact omega_nonneg S x
    · exact le_rfl
  have ωle : ∀ S x, ω S x ≤ s.omega (k + 1) S x := fun S x => by
    simp only [hω]; split_ifs
    · exact le_rfl
    · exact omega_nonneg S x
  have ωge : ∀ S x, s.omega (k + 1) S x - τ ≤ ω S x := fun S x => by
    simp only [hω]; split_ifs with h
    · linarith
    · push Not at h; linarith
  have ωne : ∀ S x, ω S x ≠ 0 → s.omega (k + 1) S x ≠ 0 ∧ τ ≤ ω S x := fun S x h => by
    simp only [hω] at h ⊢
    split_ifs at h with h3
    · rw [if_pos h3]; exact ⟨h, h3⟩
    · exact absurd rfl h
  have ωsymm : ∀ S x, ω (tog x S) x = ω S x := fun S x => by simp only [hω, omega_symm]
  have ωest : ∀ S ∈ s.Γ, ∀ x, s.Est S x → 1 / N ^ 2 ≤ ω S x := fun S hS x hx => by
    have h3 := omega_est hV hS hx (m := k)
    have h4 : 1 / (2 * N ^ 2) ≤ 1 / N ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg N])
    simp only [hω]
    rw [if_pos (hτ1.trans (h4.trans h3))]; exact h3
  -- defect of the row sums
  set φ : Finset V → ℝ := fun S => 1 - ∑ x, ω S x with hφ
  have hφ0 : ∀ S, 0 ≤ φ S := fun S => by
    have := (sum_le_sum fun x (_ : x ∈ univ) => ωle S x).trans (omega_row_le hV S)
    simp only [hφ]; linarith
  have hφ1 : ∀ S ∈ s.Γ, φ S ≤ (N + 1) * τ := fun S hS => by
    have h3 := omega_row_ge (m := k + 1) hV hS hc (h1 S (mem_Γ.1 hS).1) h2
    have h4 : ∑ x, s.omega (k + 1) S x - N * τ ≤ ∑ x, ω S x := by
      have := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => ωge S x
      rwa [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    simp only [hφ]; linarith
  have hzero : ∑ S ∈ s.Γ, chi S * (1 - φ S) = 0 := by
    have e1 : ∀ S, chi S * (1 - φ S) = ∑ x, chi S * ω S x := fun S => by
      simp only [hφ, sub_sub_cancel]; rw [mul_sum]
    rw [sum_congr rfl fun S _ => e1 S]
    have e2 : ∑ S ∈ s.Γ, ∑ x, chi S * ω S x = ∑ S, ∑ x, chi S * ω S x := by
      refine sum_subset (subset_univ _) fun S _ hS => sum_eq_zero fun x _ => ?_
      have : ω S x = 0 := by
        by_contra hc
        exact hS (omega_supp (ωne S x hc).1).1
      rw [this, mul_zero]
    rw [e2, sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have e3 := sum_tog x fun S => chi S * ω S x
    simp only [chi_tog, ωsymm, neg_mul, sum_neg_distrib] at e3
    linarith
  -- Poisson equation
  let Ω := {S : Finset V // S ∈ s.Γ}
  let σ : V → Ω → Ω := fun x S => if h : s.Est S.1 x then ⟨tog x S.1, est_mem_Γ S.2 h⟩ else S
  have hσ1 : ∀ x (S : Ω), s.Est S.1 x → (σ x S).1 = tog x S.1 := fun x S h => by simp only [σ]; rw [dif_pos h]
  have hσ2 : ∀ x (S : Ω), ¬ s.Est S.1 x → σ x S = S := fun x S h => by simp only [σ]; rw [dif_neg h]
  have hσ : ∀ x, Function.Involutive (σ x) := by
    intro x S
    by_cases h : s.Est S.1 x
    · apply Subtype.ext
      rw [hσ1 x (σ x S) (by rw [hσ1 x S h]; exact est_tog h), hσ1 x S h, tog_tog]
    · rw [hσ2 x S h, hσ2 x S h]
  have hsub : ∀ F : Finset V → ℝ, ∑ S : Ω, F S.1 = ∑ S ∈ s.Γ, F S := fun F => sum_coe_sort s.Γ F
  have hP : ∀ f : Ω → ℝ, ∃ c : ℝ, ∑ S, (f S - c) ^ 2 ≤ K * ∑ S, ∑ x, (f S - f (σ x S)) ^ 2 := by
    intro f
    set F : Finset V → ℝ := fun S => if h : S ∈ s.Γ then f ⟨S, h⟩ else 0 with hF
    have hFf : ∀ S : Ω, F S.1 = f S := fun S => by simp only [hF]; rw [dif_pos S.2]
    obtain ⟨c, hc⟩ := hgap F
    refine ⟨c, ?_⟩
    have e1 : ∑ S : Ω, (f S - c) ^ 2 = ∑ S ∈ s.Γ, (F S - c) ^ 2 := by
      rw [← hsub]; exact sum_congr rfl fun S _ => by rw [hFf]
    have e2 : ∑ S : Ω, ∑ x, (f S - f (σ x S)) ^ 2 = s.EΓ F := by
      unfold EΓ
      rw [← hsub fun S => ∑ x ∈ univ.filter (s.Est S), (F S - F (tog x S)) ^ 2]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rw [← hσ1 x S h, hFf, hFf]
      · rw [hσ2 x S h]; simp
    rw [e1, e2]; exact hc
  set ρ : Ω → ℝ := fun S => chi S.1 * (φ S.1 - ζ S.1) with hρ
  have hρ0 : ∑ S, ρ S = 0 := by
    have e : ∑ S : Ω, ρ S = ∑ S ∈ s.Γ, chi S * (φ S - ζ S) := hsub fun S => chi S * (φ S - ζ S)
    have e' : ∑ S ∈ s.Γ, chi S * (φ S - ζ S) = ∑ S ∈ s.Γ, chi S * (1 - ζ S) - ∑ S ∈ s.Γ, chi S * (1 - φ S) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
    rw [e, e', hbal, hzero, sub_zero]
  have hρH : ∀ S, |ρ S| ≤ (N + 2) * τ := fun S => by
    simp only [hρ]
    rw [abs_mul, chi_abs, one_mul, abs_le]
    have := hφ0 S.1; have := hφ1 S.1 S.2; have := hζ0 S.1; have := hζ S.1
    have : 0 ≤ N * τ := by positivity
    constructor <;> linarith
  have hcard : (Fintype.card Ω : ℝ) ≤ 2 ^ Fintype.card V := by
    have : Fintype.card Ω ≤ 2 ^ Fintype.card V := by
      rw [Fintype.card_coe]; exact (card_le_univ _).trans_eq (Fintype.card_finset)
    exact_mod_cast this
  obtain ⟨g, hg, hgb⟩ := poisson_sup hσ hV hK hP hρ0 hρH T
    ((mul_le_mul_of_nonneg_left hcard (pow_nonneg (sub_nonneg.2 hε) T)).trans hT) hε
  have hgb' : ∀ S, |g S| ≤ 1 / (2 * N ^ 2) := fun S => (hgb S).trans hH
  set G : Finset V → ℝ := fun S => if h : S ∈ s.Γ then g ⟨S, h⟩ else 0 with hG
  have hGg : ∀ S : Ω, G S.1 = g S := fun S => by simp only [hG]; rw [dif_pos S.2]
  have hGb : ∀ S, |G S| ≤ 1 / (2 * N ^ 2) := fun S => by
    by_cases h : S ∈ s.Γ
    · rw [hGg ⟨S, h⟩]; exact hgb' _
    · simp only [hG]; rw [dif_neg h, abs_zero]; positivity
  set γ : Finset V → V → ℝ := fun S x =>
    if S ∈ s.Γ ∧ s.Est S x then chi S * (G S - G (tog x S)) / (2 * N) else 0 with hγ
  have hγb : ∀ S x, |γ S x| ≤ 1 / (2 * N ^ 2) := fun S x => by
    simp only [hγ]; split_ifs
    · rw [abs_div, abs_mul, chi_abs, one_mul, abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
      have h3 := abs_sub (G S) (G (tog x S))
      have h4 := hGb S; have h5 := hGb (tog x S)
      have h6 : 0 ≤ 1 / (2 * N ^ 2) := by positivity
      nlinarith
    · rw [abs_zero]; positivity
  have hγsymm : ∀ S x, γ (tog x S) x = γ S x := fun S x => by
    have hiff : (tog x S ∈ s.Γ ∧ s.Est (tog x S) x) ↔ (S ∈ s.Γ ∧ s.Est S x) := by
      constructor
      · rintro ⟨h, h'⟩
        have a1 := est_mem_Γ h h'
        have a2 := est_tog h'
        rw [tog_tog] at a1 a2
        exact ⟨a1, a2⟩
      · exact fun ⟨h, h'⟩ => ⟨est_mem_Γ h h', est_tog h'⟩
    simp only [hγ, hiff, chi_tog, tog_tog]
    split_ifs <;> ring
  have hγne : ∀ S x, γ S x ≠ 0 → S ∈ s.Γ ∧ s.Est S x := fun S x h => by
    by_contra hc
    exact h (if_neg hc)
  have hWest : ∀ S ∈ s.Γ, ∀ x, s.Est S x → 1 / (2 * N ^ 2) ≤ ω S x + γ S x := fun S hS x hx => by
    have h3 := ωest S hS x hx
    have h4 := (abs_le.1 (hγb S x)).1
    have e : 1 / N ^ 2 = 1 / (2 * N ^ 2) + 1 / (2 * N ^ 2) := by field_simp; norm_num
    linarith
  have hWne : ∀ S x, ω S x + γ S x ≠ 0 → (S ∈ s.Γ ∧ s.Est S x) ∨ (γ S x = 0 ∧ ω S x ≠ 0) := fun S x h => by
    by_cases h' : γ S x = 0
    · exact Or.inr ⟨h', fun hc => h (by rw [h', hc, add_zero])⟩
    · exact Or.inl (hγne S x h')
  refine ⟨fun S x => ω S x + γ S x, ?_, ?_, ?_, ?_, ?_, ?_, hWest, ?_⟩
  · intro S x; simp only [ωsymm, hγsymm]
  · intro S x
    by_cases h : S ∈ s.Γ ∧ s.Est S x
    · exact le_trans (by positivity) (hWest S h.1 x h.2)
    · have : γ S x = 0 := if_neg h
      simp only [this, add_zero]; exact ω0 S x
  · intro S x h
    rcases hWne S x h with ⟨h3, h4⟩ | ⟨-, h3⟩
    · exact ⟨h3, est_mem_Γ h3 h4⟩
    · have := omega_supp (ωne S x h3).1
      exact ⟨this.1, this.2.1⟩
  · intro S hS
    rw [sum_add_distrib]
    have e1 : ∑ x, γ S x = chi S * (g ⟨S, hS⟩ - lz σ g ⟨S, hS⟩) := by
      have k1 : ∀ x, γ S x = chi S * ((g ⟨S, hS⟩ - g (σ x ⟨S, hS⟩)) / (2 * N)) := fun x => by
        by_cases h : s.Est S x
        · simp only [hγ]; rw [if_pos ⟨hS, h⟩, ← hGg ⟨S, hS⟩, ← hGg (σ x ⟨S, hS⟩), hσ1 x ⟨S, hS⟩ h]; ring
        · simp only [hγ]; rw [if_neg fun hc => h hc.2, hσ2 x ⟨S, hS⟩ h]; simp
      rw [sum_congr rfl fun x _ => k1 x, ← mul_sum, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      congr 1
      unfold lz
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN]
      field_simp; ring
    rw [e1, hg]
    simp only [hρ, hφ]
    have := chi_mul_self S
    linear_combination (1 - ∑ x, ω S x - ζ S) * this
  · intro S x
    have h3 := (ωle S x).trans (omega_le hV S x)
    have h4 := (abs_le.1 (hγb S x)).2
    have e : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
    rw [e] at h3
    exact add_le_add h3 h4
  · intro S x h
    rcases hWne S x h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hτ1.trans (hWest S h3 x h4)
    · simp only [h3, add_zero]; exact (ωne S x h4).2
  · intro S x r hw hr hrS hr0 h
    rcases hWne S x h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact pick_reserved hw hr hrS hr0 (est_pick (v := fun _ : Fin 2 => x) h4 rfl rfl)
    · exact omega_reserved hw hr hrS hr0 (ωne S x h4).1

end Setup

end IndepPos
