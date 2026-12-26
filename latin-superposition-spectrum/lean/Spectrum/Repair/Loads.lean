module

public import Spectrum.Repair.Paths

/-!
# The repair lemma, fourth part: the load of an edge
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

variable {n d b : ℕ} (S : Sys n d b) (ω : Fin (d + b) × Fin 4 → Bool)

/-- The seven edges of a path. -/
noncomputable def edge (δ : Dem S ω) (τ : Path n) : Fin 7 → Fin n × Fin n :=
  ![(δ.1.2, mu S δ.1.1 τ.1), (τ.1, mu S δ.1.1 τ.1), (τ.1, mu S δ.1.1 τ.2.1), (τ.2.1, mu S δ.1.1 τ.2.1),
    (τ.2.1, mu S δ.1.1 τ.2.2), (τ.2.2, mu S δ.1.1 τ.2.2), (τ.2.2, phi S δ.1.1 δ.1.2)]

/-- What a path of positive probability satisfies. -/
theorem supp {δ : Dem S ω} {τ : Path n} (h : qP S ω δ τ ≠ 0) : τ.2.1 ∈ Dm S δ.1.1 ∧
    τ.1 ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 τ.2.1) ∧
    τ.2.2 ∈ (A3 S ω δ.1.1 τ.2.1 (phi S δ.1.1 δ.1.2)).erase τ.1 := by
  unfold qP at h
  refine ⟨?_, ?_, ?_⟩ <;> by_contra c <;> apply h
  · rw [if_neg c, zero_mul]
  · rw [if_neg c, zero_mul, mul_zero]
  · rw [if_neg c, mul_zero, mul_zero]

variable {p B : ℝ} (N : Num n d b p B) (R : Reserves S p B ω)

include N R

theorem P1_le {δ : Dem S ω} {A C : Path n → Prop} (h : ∀ τ, qP S ω δ τ ≠ 0 → A τ → C τ) :
    P1 S ω δ A ≤ P1 S ω δ C := by
  refine sum_le_sum fun τ _ => ?_
  by_cases z : qP S ω δ τ = 0
  · rw [z, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ ((law_path S ω N R).nonneg δ τ)
  by_cases a : A τ
  · rw [if_pos a, if_pos (h τ z a)]
  · rw [if_neg a]; split_ifs <;> norm_num

theorem P1_zero {δ : Dem S ω} {A : Path n → Prop} (h : ∀ τ, qP S ω δ τ ≠ 0 → ¬A τ) : P1 S ω δ A ≤ 0 := by
  refine sum_nonpos fun τ _ => le_of_eq ?_
  by_cases z : qP S ω δ τ = 0
  · rw [z, zero_mul]
  rw [if_neg (h τ z), mul_zero]

/-- An event which asks first for a fact about the demand. -/
theorem P1_if {δ : Dem S ω} {A X : Path n → Prop} {C : Prop} [Decidable C] {c : ℝ}
    (h : ∀ τ, qP S ω δ τ ≠ 0 → A τ → C ∧ X τ) (hx : C → P1 S ω δ X ≤ c) : P1 S ω δ A ≤ if C then c else 0 := by
  split_ifs with hc
  · exact (P1_le S ω N R fun τ z a => (h τ z a).2).trans (hx hc)
  · exact P1_zero S ω N R fun τ z a => hc (h τ z a).1

theorem pr_u1' (δ : Dem S ω) (u : Fin n) : P1 S ω δ (fun τ => τ.1 = u) ≤
    if u ∈ Dm S δ.1.1 ∧ S.G δ.1.2 (mu S δ.1.1 u) ∧ ω (S.col δ.1.2 (mu S δ.1.1 u), 0) = true then 12 / (p * n)
      else 0 := by
  refine P1_if S ω N R (X := fun τ => τ.1 = u) (fun τ z a => ⟨?_, a⟩) fun _ => pr_u1 S ω N R δ u
  have h := (mem_filter.1 (supp S ω z).2.1).2
  rw [a] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem pr_u3 (δ : Dem S ω) (u : Fin n) : P1 S ω δ (fun τ => τ.2.2 = u) ≤
    if u ∈ Dm S δ.1.1 ∧ S.G u (phi S δ.1.1 δ.1.2) ∧ ω (S.col u (phi S δ.1.1 δ.1.2), 3) = true then 18 / (p * n)
      else 0 := by
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have p0 := N.p0
  refine P1_if S ω N R (X := fun τ => τ.2.2 = u) (fun τ z a => ⟨?_, a⟩) fun c => ?_
  · have h := (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2
    rw [a] at h
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [P1_split S ω δ _ fun τ => τ.2.1]
  have each : ∀ w, P1 S ω δ (fun τ => τ.2.2 = u ∧ τ.2.1 = w) ≤
      if S.G w (mu S δ.1.1 u) ∧ ω (S.col w (mu S δ.1.1 u), 2) = true then 6 / (p ^ 2 * n ^ 2) else 0 := by
    intro w
    refine (P1_le S ω N R (C := fun τ => τ.2.1 = w ∧ τ.2.2 = u) fun τ _ a => ⟨a.2, a.1⟩).trans ?_
    refine (pr_u2u3 S ω N R δ w u).trans ?_
    by_cases h : u ∈ A3 S ω δ.1.1 w (phi S δ.1.1 δ.1.2)
    · have h' := (mem_filter.1 h).2
      rw [if_pos h, if_pos ⟨h'.2.1, h'.2.2.1⟩]
    · rw [if_neg h]; split_ifs <;> positivity
  refine (sum_le_sum fun w _ => each w).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have q : (0 : ℝ) ≤ 6 / (p ^ 2 * n ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_right (R.colDeg 2 (mu S δ.1.1 u)) q).trans (le_of_eq ?_)
  have := p0.ne'
  have : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

omit N R in
/-- Adding up over the demands. -/
theorem sum_dem (f : Dem S ω → ℝ) (C : Fin (d + b) × Fin n → Prop) (c : ℝ) (c0 : 0 ≤ c)
    (T : Finset (Fin (d + b) × Fin n)) (h : ∀ q : Fin (d + b) × Fin n, Kept S ω q.1 → q.2 ∈ Xm S q.1 → C q → q ∈ T)
    (hf : ∀ δ, f δ ≤ if C δ.1 then c else 0) : ∑ δ, f δ ≤ c * T.card := by
  refine (sum_le_sum fun δ _ => hf δ).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) c0
  refine card_le_card_of_injOn Subtype.val (fun δ hδ => ?_) Subtype.val_injective.injOn
  exact h δ.1 δ.2.1 δ.2.2 (mem_filter.1 (mem_coe.1 hδ)).2

omit N R in
/-- A count of pairs by the colour of an edge. -/
theorem count_colour (P : Fin (d + b) × Fin n → Prop) (f : Fin (d + b) × Fin n → Fin (d + b)) (j : Fin 4)
    (w : Fin (d + b) → ℕ) (T : Finset (Fin (d + b) × Fin n)) (hT : ∀ q ∈ T, P q ∧ ω (f q, j) = true)
    (hw : ∀ c, (T.filter fun q => f q = c).card ≤ w c) : (T.card : ℝ) ≤ ∑ c, (w c : ℝ) * ind (c, j) ω := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
  refine sum_le_sum fun c _ => ?_
  unfold ind
  split_ifs with h
  · rw [mul_one]; exact_mod_cast hw c
  · rw [mul_zero]
    have : (T.filter fun q => f q = c) = ∅ := by
      refine filter_false_of_mem fun q hq e => h ?_
      rw [← e]; exact (hT q hq).2
    rw [this]; simp

/-- **The load of an edge** is small. -/
theorem load (pn : 100000 * B ≤ p * n) (e : Fin n × Fin n) :
    ∑ k : Fin 7, ∑ δ : Dem S ω, P1 S ω δ (fun τ => edge S ω δ τ k = e) ≤ 1 / 1000 := by
  obtain ⟨a, c⟩ := e
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have n0 : (0 : ℝ) < n := by linarith
  have p0 := N.p0
  have pn0 : 0 < p * n := mul_pos p0 n0
  have lg := N.lg
  have B0 : 0 ≤ B := le_trans (Nat.cast_nonneg b) N.bB
  have q12 : (0 : ℝ) ≤ 12 / (p * n) := by positivity
  have q18 : (0 : ℝ) ≤ 18 / (p * n) := by positivity
  have q4 : (0 : ℝ) ≤ 4 / (p ^ 2 * n ^ 2) := by positivity
  have q6 : (0 : ℝ) ≤ 6 / (p ^ 2 * n ^ 2) := by positivity
  have q2 : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  simp only [Fin.sum_univ_seven, edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq]
  by_cases K : S.G a c ∧ Kept S ω (S.col a c)
  · set i0 := S.col a c with hi0
    have free : ∀ j, ¬ω (i0, j) = true := fun j => by rw [K.2.2 j]; decide
    have z1 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => δ.1.2 = a ∧ mu S δ.1.1 τ.1 = c) ≤ 0 := by
      refine sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h => ?_
      have m := (mem_filter.1 (supp S ω z).2.1).2
      rw [h.1, h.2] at m
      exact free 0 m.2.2.1
    have z3 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.1 = a ∧ mu S δ.1.1 τ.2.1 = c) ≤ 0 := by
      refine sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h => ?_
      have m := (mem_filter.1 (supp S ω z).2.1).2
      rw [h.1, h.2] at m
      exact free 1 m.2.2.2.2
    have z5 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.1 = a ∧ mu S δ.1.1 τ.2.2 = c) ≤ 0 := by
      refine sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h => ?_
      have m := (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2
      rw [h.1, h.2] at m
      exact free 2 m.2.2.1
    have z7 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.2 = a ∧ phi S δ.1.1 δ.1.2 = c) ≤ 0 := by
      refine sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h => ?_
      have m := (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2
      rw [h.1, h.2] at m
      exact free 3 m.2.2.2.2
    have own : ∀ i, a ∈ Dm S i → mu S i a = c → i = i0 := by
      intro i h e
      have s := mu_spec S h
      rw [e] at s
      exact s.2.symm
    have fine : Fine S i0 := K.2.1
    have hmle : (hm S i0 : ℝ) * 100000 ≤ n := by
      have : 100000 * hm S i0 ≤ n := fine
      exact_mod_cast (by omega : hm S i0 * 100000 ≤ n)
    set M : ℝ := 2 * p * hm S i0 + 30 * log n with hM
    have b2 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.1 = a ∧ mu S δ.1.1 τ.1 = c) ≤ 12 / (p * n) * M := by
      refine (sum_dem S ω _ (fun q => q.1 = i0 ∧ S.G q.2 c ∧ ω (S.col q.2 c, 0) = true) _ q12
        ((univ.filter fun x => x ∈ Xm S i0 ∧ S.G x c ∧ ω (S.col x c, 0) = true).image fun x => (i0, x))
        (fun q _ x h => ?_) fun δ => ?_).trans
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 card_image_le).trans (R.missedR i0 fine c)) q12)
      · rw [mem_image]
        refine ⟨q.2, mem_filter.2 ⟨mem_univ _, h.1 ▸ x, h.2.1, h.2.2⟩, ?_⟩
        rw [← h.1]
      · by_cases m : a ∈ Dm S δ.1.1 ∧ mu S δ.1.1 a = c
        swap
        · refine (P1_zero S ω N R fun τ z h => m ?_).trans (by split_ifs <;> first | exact q12 | exact le_rfl)
          have s := (mem_filter.1 (supp S ω z).2.1).2.1
          exact ⟨h.1 ▸ s, h.1 ▸ h.2⟩
        refine (P1_le S ω N R (C := fun τ => τ.1 = a) fun τ _ h => h.1).trans ((pr_u1' S ω N R δ a).trans ?_)
        by_cases w : a ∈ Dm S δ.1.1 ∧ S.G δ.1.2 (mu S δ.1.1 a) ∧ ω (S.col δ.1.2 (mu S δ.1.1 a), 0) = true
        · rw [if_pos w, if_pos]
          exact ⟨own _ m.1 m.2, m.2 ▸ w.2.1, m.2 ▸ w.2.2⟩
        · rw [if_neg w]; split_ifs <;> first | exact q12 | exact le_rfl
    have b4 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.1 = a ∧ mu S δ.1.1 τ.2.1 = c) ≤ 2 / n * hm S i0 := by
      refine (sum_dem S ω _ (fun q => q.1 = i0) _ q2 ((Xm S i0).image fun x => (i0, x))
        (fun q _ x h => ?_) fun δ => ?_).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) q2)
      · rw [mem_image]
        exact ⟨q.2, h ▸ x, by rw [← h]⟩
      · refine (P1_if S ω N R (C := δ.1.1 = i0) (X := fun τ => τ.2.1 = a) (fun τ z h => ⟨?_, h.1⟩) fun _ => pr_u2 S ω N R δ a).trans (by split_ifs <;> exact le_rfl)
        have s := (supp S ω z).1
        exact own _ (h.1 ▸ s) (h.1 ▸ h.2)
    have b6 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.2 = a ∧ mu S δ.1.1 τ.2.2 = c) ≤ 18 / (p * n) * M := by
      have ct : ((univ.filter fun x => x ∈ Xm S i0 ∧ S.G a (phi S i0 x) ∧ ω (S.col a (phi S i0 x), 3) = true).card : ℝ)
          ≤ M := by
        refine le_trans (Nat.cast_le.2 ?_) (R.missedC i0 fine a)
        refine card_le_card_of_injOn (phi S i0) (fun x hx => ?_) fun x hx y hy e => ?_
        · have h := (mem_filter.1 (mem_coe.1 hx)).2
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, phi_mem S h.1, h.2.1, h.2.2⟩)
        · exact phi_inj S i0 (mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2.1)
            (mem_coe.2 (mem_filter.1 (mem_coe.1 hy)).2.1) e
      refine (sum_dem S ω _ (fun q => q.1 = i0 ∧ S.G a (phi S i0 q.2) ∧ ω (S.col a (phi S i0 q.2), 3) = true) _ q18
        ((univ.filter fun x => x ∈ Xm S i0 ∧ S.G a (phi S i0 x) ∧ ω (S.col a (phi S i0 x), 3) = true).image
          fun x => (i0, x)) (fun q _ x h => ?_) fun δ => ?_).trans
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 card_image_le).trans ct) q18)
      · rw [mem_image]
        refine ⟨q.2, mem_filter.2 ⟨mem_univ _, h.1 ▸ x, h.2.1, h.2.2⟩, ?_⟩
        rw [← h.1]
      · by_cases m : a ∈ Dm S δ.1.1 ∧ mu S δ.1.1 a = c
        swap
        · refine (P1_zero S ω N R fun τ z h => m ?_).trans (by split_ifs <;> first | exact q18 | exact le_rfl)
          have s := (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2.1
          exact ⟨h.1 ▸ s, h.1 ▸ h.2⟩
        refine (P1_le S ω N R (C := fun τ => τ.2.2 = a) fun τ _ h => h.1).trans ((pr_u3 S ω N R δ a).trans ?_)
        by_cases w : a ∈ Dm S δ.1.1 ∧ S.G a (phi S δ.1.1 δ.1.2) ∧ ω (S.col a (phi S δ.1.1 δ.1.2), 3) = true
        · have o := own _ m.1 m.2
          rw [if_pos w, if_pos]
          exact ⟨o, o ▸ w.2.1, o ▸ w.2.2⟩
        · rw [if_neg w]; split_ifs <;> first | exact q18 | exact le_rfl
    have p2 := N.p2
    have lp : log n / (p * n) ≤ 1 / 100000000 := by
      rw [div_le_div_iff₀ pn0 (by norm_num)]
      have h1 : p ^ 2 * n ≤ p * n := by
        refine mul_le_mul_of_nonneg_right ?_ n0.le
        have := mul_le_mul_of_nonneg_left (N.p1.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1)) p0.le
        rw [pow_two]; linarith
      linarith
    have hn : (hm S i0 : ℝ) / n ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ n0 (by norm_num)]
      linarith
    have total : 12 / (p * n) * M + 2 / n * hm S i0 + 18 / (p * n) * M =
        62 * ((hm S i0 : ℝ) / n) + 900 * (log n / (p * n)) := by
      rw [hM]
      have := p0.ne'
      have := n0.ne'
      field_simp
      ring
    linarith
  · have own : ∀ (δ : Dem S ω) (u : Fin n), u ∈ Dm S δ.1.1 → u = a → mu S δ.1.1 u = c → False := by
      intro δ u h e e'
      have s := mu_spec S h
      rw [e', e] at s
      exact K ⟨s.1, s.2 ▸ δ.2.1⟩
    have z2 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.1 = a ∧ mu S δ.1.1 τ.1 = c) ≤ 0 :=
      sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h =>
        own δ τ.1 (mem_filter.1 (supp S ω z).2.1).2.1 h.1 h.2
    have z4 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.1 = a ∧ mu S δ.1.1 τ.2.1 = c) ≤ 0 :=
      sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h => own δ τ.2.1 (supp S ω z).1 h.1 h.2
    have z6 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.2 = a ∧ mu S δ.1.1 τ.2.2 = c) ≤ 0 :=
      sum_nonpos fun δ _ => P1_zero S ω N R fun τ z h =>
        own δ τ.2.2 (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2.1 h.1 h.2
    have b1 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => δ.1.2 = a ∧ mu S δ.1.1 τ.1 = c) ≤ 12 / (p * n) * b := by
      have ct : ((univ.filter fun i => a ∈ Xm S i).image fun i => (i, a)).card ≤ b :=
        card_image_le.trans (missed_row S a).le
      refine (sum_dem S ω _ (fun q => q.2 = a) _ q12 ((univ.filter fun i => a ∈ Xm S i).image fun i => (i, a))
        (fun q _ x h => ?_) fun δ => ?_).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ct) q12)
      · rw [mem_image]
        exact ⟨q.1, mem_filter.2 ⟨mem_univ _, h ▸ x⟩, by rw [← h]⟩
      · by_cases m : ∃ u0 ∈ Dm S δ.1.1, mu S δ.1.1 u0 = c
        swap
        · refine (P1_zero S ω N R fun τ z h => m ?_).trans (by split_ifs <;> first | exact q12 | exact le_rfl)
          exact ⟨τ.1, (mem_filter.1 (supp S ω z).2.1).2.1, h.2⟩
        obtain ⟨u0, u0m, u0c⟩ := m
        refine (P1_if S ω N R (C := δ.1.2 = a) (X := fun τ => τ.1 = u0) (fun τ z h => ⟨h.1, ?_⟩) fun _ => pr_u1 S ω N R δ u0).trans (by split_ifs <;> exact le_rfl)
        exact mu_inj S _ (mem_coe.2 (mem_filter.1 (supp S ω z).2.1).2.1) (mem_coe.2 u0m) (h.2.trans u0c.symm)
    have b7 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.2 = a ∧ phi S δ.1.1 δ.1.2 = c) ≤ 18 / (p * n) * b := by
      have ct : (univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1 ∧ phi S q.1 q.2 = c).card ≤ b := by
        refine le_trans ?_ (missed_col S c).le
        refine card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' e => ?_
        · have h := (mem_filter.1 (mem_coe.1 hq)).2
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h.2 ▸ phi_mem S h.1⟩)
        · have h := (mem_filter.1 (mem_coe.1 hq)).2
          have h' := (mem_filter.1 (mem_coe.1 hq')).2
          rw [← e] at h'
          exact Prod.ext e (phi_inj S q.1 (mem_coe.2 h.1) (mem_coe.2 h'.1) (h.2.trans h'.2.symm))
      refine (sum_dem S ω _ (fun q => phi S q.1 q.2 = c) _ q18
        (univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1 ∧ phi S q.1 q.2 = c)
        (fun q _ x h => mem_filter.2 ⟨mem_univ _, x, h⟩) fun δ => ?_).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ct) q18)
      refine (P1_if S ω N R (C := phi S δ.1.1 δ.1.2 = c) (X := fun τ => τ.2.2 = a) (fun τ _ h => ⟨h.2, h.1⟩) fun _ => ?_).trans (by split_ifs <;> exact le_rfl)
      refine (pr_u3 S ω N R δ a).trans ?_
      split_ifs <;> first | exact q18 | exact le_rfl
    have b3 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.1 = a ∧ mu S δ.1.1 τ.2.1 = c) ≤
        4 / (p ^ 2 * n ^ 2) * (4 * p * n * B) := by
      set T := univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1 ∧ a ∈ Dm S q.1 ∧
        S.G q.2 (mu S q.1 a) ∧ ω (S.col q.2 (mu S q.1 a), 0) = true with hT
      have ct : (T.card : ℝ) ≤ 4 * p * n * B := by
        refine le_trans (count_colour ω (fun _ => True) (fun q => S.col q.2 (mu S q.1 a)) 0 (weightR S a) T
          (fun q hq => ⟨trivial, (mem_filter.1 hq).2.2.2.2⟩) fun cc => card_le_card fun q hq => ?_) (R.loadR a)
        rw [mem_filter] at hq
        have h := (mem_filter.1 hq.1).2
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, h.1, h.2.1, h.2.2.1, hq.2⟩
      refine (sum_dem S ω _ (fun q => a ∈ Dm S q.1 ∧ S.G q.2 (mu S q.1 a) ∧ ω (S.col q.2 (mu S q.1 a), 0) = true) _ q4 T
        (fun q _ x h => mem_filter.2 ⟨mem_univ _, x, h⟩) fun δ => ?_).trans (mul_le_mul_of_nonneg_left ct q4)
      by_cases m : ∃ u' ∈ Dm S δ.1.1, mu S δ.1.1 u' = c
      swap
      · refine (P1_zero S ω N R fun τ z h => m ?_).trans (by split_ifs <;> first | exact q4 | exact le_rfl)
        exact ⟨τ.2.1, (supp S ω z).1, h.2⟩
      obtain ⟨u', um, uc⟩ := m
      refine (P1_le S ω N R (C := fun τ => τ.1 = a ∧ τ.2.1 = u') fun τ z h => ⟨h.1, ?_⟩).trans
        ((pr_u1u2 S ω N R δ a u').trans ?_)
      · exact mu_inj S _ (mem_coe.2 (supp S ω z).1) (mem_coe.2 um) (h.2.trans uc.symm)
      · by_cases w : u' ∈ Dm S δ.1.1 ∧ a ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u')
        · have h := (mem_filter.1 w.2).2
          rw [if_pos w, if_pos ⟨h.1, h.2.1, h.2.2.1⟩]
        · rw [if_neg w]; split_ifs <;> first | exact q4 | exact le_rfl
    have b5 : ∑ δ : Dem S ω, P1 S ω δ (fun τ => τ.2.1 = a ∧ mu S δ.1.1 τ.2.2 = c) ≤
        6 / (p ^ 2 * n ^ 2) * (4 * p * n * B) := by
      set T := univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1 ∧ (∃ u ∈ Dm S q.1, mu S q.1 u = c ∧
        S.G u (phi S q.1 q.2) ∧ ω (S.col u (phi S q.1 q.2), 3) = true) with hT
      set g : Fin (d + b) × Fin n → Fin (d + b) := fun q =>
        if h : ∃ u ∈ Dm S q.1, mu S q.1 u = c then S.col h.choose (phi S q.1 q.2) else q.1 with hg
      have gv : ∀ q : Fin (d + b) × Fin n, ∀ u ∈ Dm S q.1, mu S q.1 u = c → g q = S.col u (phi S q.1 q.2) := by
        intro q u um uc
        have ex : ∃ u ∈ Dm S q.1, mu S q.1 u = c := ⟨u, um, uc⟩
        simp only [hg, dif_pos ex]
        rw [mu_inj S _ (mem_coe.2 ex.choose_spec.1) (mem_coe.2 um) (ex.choose_spec.2.trans uc.symm)]
      have ct : (T.card : ℝ) ≤ 4 * p * n * B := by
        refine le_trans (count_colour ω (fun _ => True) g 3 (weightC S c) T (fun q hq => ⟨trivial, ?_⟩)
          fun cc => card_le_card fun q hq => ?_) (R.loadC c)
        · obtain ⟨_, u, um, uc, _, r⟩ := (mem_filter.1 hq).2
          rw [gv q u um uc]; exact r
        · rw [mem_filter] at hq
          obtain ⟨x, u, um, uc, gr, _⟩ := (mem_filter.1 hq.1).2
          refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, x, u, um, uc, gr, ?_⟩
          rw [← gv q u um uc]; exact hq.2
      refine (sum_dem S ω _ (fun q => ∃ u ∈ Dm S q.1, mu S q.1 u = c ∧
          S.G u (phi S q.1 q.2) ∧ ω (S.col u (phi S q.1 q.2), 3) = true) _ q6 T
        (fun q _ x h => mem_filter.2 ⟨mem_univ _, x, h⟩) fun δ => ?_).trans (mul_le_mul_of_nonneg_left ct q6)
      by_cases m : ∃ u' ∈ Dm S δ.1.1, mu S δ.1.1 u' = c
      swap
      · refine (P1_zero S ω N R fun τ z h => m ?_).trans (by split_ifs <;> first | exact q6 | exact le_rfl)
        exact ⟨τ.2.2, (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2.1, h.2⟩
      obtain ⟨u', um, uc⟩ := m
      refine (P1_le S ω N R (C := fun τ => τ.2.1 = a ∧ τ.2.2 = u') fun τ z h => ⟨h.1, ?_⟩).trans
        ((pr_u2u3 S ω N R δ a u').trans ?_)
      · exact mu_inj S _ (mem_coe.2 (mem_filter.1 (mem_of_mem_erase (supp S ω z).2.2)).2.1) (mem_coe.2 um)
          (h.2.trans uc.symm)
      · by_cases w : u' ∈ A3 S ω δ.1.1 a (phi S δ.1.1 δ.1.2)
        · have h := (mem_filter.1 w).2
          rw [if_pos w, if_pos ⟨u', um, uc, h.2.2.2.1, h.2.2.2.2⟩]
        · rw [if_neg w]; split_ifs <;> first | exact q6 | exact le_rfl
    have bb : (b : ℝ) ≤ B := N.bB
    have h12 : 12 / (p * n) * b ≤ 12 / (p * n) * B := mul_le_mul_of_nonneg_left bb q12
    have h18 : 18 / (p * n) * b ≤ 18 / (p * n) * B := mul_le_mul_of_nonneg_left bb q18
    have Bp : B / (p * n) ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ pn0 (by norm_num)]
      linarith
    have total : 12 / (p * n) * B + 4 / (p ^ 2 * n ^ 2) * (4 * p * n * B) + 6 / (p ^ 2 * n ^ 2) * (4 * p * n * B) +
        18 / (p * n) * B = 70 * (B / (p * n)) := by
      have := p0.ne'
      have := n0.ne'
      field_simp
      ring
    linarith

end Spectrum.Rep
