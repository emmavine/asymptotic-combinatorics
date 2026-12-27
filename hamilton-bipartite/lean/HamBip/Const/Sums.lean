module

public import HamBip.Const.Mom

/-!
# The sums of the Taylor coefficients are polynomials in `n / j`, up to `O(n⁻²)`

`sums`: the sum over injective `φ`, `ψ` of the mean of `∏ Y (φ (a e), ψ (b e))`, with a scalar `c n` such that `|c| n^(v₁ + v₂) = O(n)` and
`|c| n^i = O(1)`, is of the form `Ap`. If no vertex has degree one there are at most `i` vertices. Otherwise the row sums, which vanish, save a
factor `n` (`leaf`).
-/

@[expose] public section

namespace HamBip.Const

open Finset Polynomial Filter
open LatinSeq (Bip regs Emu pdens Ymat CentredMoments)
open LatinSeq.Moments
open scoped Classical Topology

noncomputable section

/-! ## A vertex of degree one -/

section leaf
variable {n v i : ℕ}

/-- The value of an injection at one point is replaced. -/
def upd (ψ : Fin v ↪ Fin n) (t : Fin v) (y : Fin n) (h : ∀ s, s ≠ t → ψ s ≠ y) : Fin v ↪ Fin n where
  toFun s := if s = t then y else ψ s
  inj' s s' e := by
    dsimp only at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2]
    · exact absurd e.symm (h s' h2)
    · exact absurd e (h s h1)
    · exact ψ.injective e

theorem upd_self (ψ : Fin v ↪ Fin n) (t : Fin v) (y : Fin n) (h) : upd ψ t y h t = y := if_pos rfl
theorem upd_of (ψ : Fin v ↪ Fin n) (t : Fin v) (y : Fin n) (h) {s : Fin v} (hs : s ≠ t) : upd ψ t y h s = ψ s := if_neg hs

/-- **A vertex of degree one.** `Y` has zero row sums; `R` does not depend on the value at `t`. -/
theorem leaf (Y : Fin n → ℝ) (hY : ∑ y, Y y = 0) (t : Fin v) (R : (Fin v ↪ Fin n) → ℝ)
    (hR : ∀ ψ ψ' : Fin v ↪ Fin n, (∀ s, s ≠ t → ψ s = ψ' s) → R ψ = R ψ') :
    ((n : ℝ) - (v - 1)) * ∑ ψ : Fin v ↪ Fin n, Y (ψ t) * R ψ = -∑ ψ : Fin v ↪ Fin n, ∑ s ∈ univ.erase t, Y (ψ s) * R ψ := by
  -- the values which are allowed at `t`
  set Al : (Fin v ↪ Fin n) → Finset (Fin n) := fun ψ => univ.filter fun y => ∀ s, s ≠ t → ψ s ≠ y with hAl
  have cAl : ∀ ψ, ((Al ψ).card : ℝ) = n - (v - 1) := by
    intro ψ
    have e : (univ.filter fun y => ¬∀ s, s ≠ t → ψ s ≠ y) = (univ.erase t).image ψ := by
      ext y
      rw [mem_filter, mem_image]
      push Not
      exact ⟨fun ⟨_, s, hs, e⟩ => ⟨s, mem_erase.2 ⟨hs, mem_univ _⟩, e⟩, fun ⟨s, hs, e⟩ => ⟨mem_univ _, s, (mem_erase.1 hs).1, e⟩⟩
    have c1 : ((univ.erase t).image ψ).card = v - 1 := by
      rw [card_image_of_injective _ ψ.injective, card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin]
    have c2 : (Al ψ).card + (univ.filter fun y => ¬∀ s, s ≠ t → ψ s ≠ y).card = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun y => ∀ s, s ≠ t → ψ s ≠ y
      rwa [card_univ, Fintype.card_fin] at this
    rw [e, c1] at c2
    have v1 : 1 ≤ v := by have := t.isLt; omega
    have : (((Al ψ).card + (v - 1) : ℕ) : ℝ) = n := by exact_mod_cast c2
    rw [Nat.cast_add, Nat.cast_sub v1, Nat.cast_one] at this
    linarith
  -- the exchange of the value at `t` and of a free value
  have swap : ∑ ψ : Fin v ↪ Fin n, ∑ y ∈ Al ψ, Y y * R ψ = ∑ ψ : Fin v ↪ Fin n, ∑ _y ∈ Al ψ, Y (ψ t) * R ψ := by
    rw [sum_sigma', sum_sigma']
    have ok : ∀ z : (_ : Fin v ↪ Fin n) × Fin n, z ∈ univ.sigma Al → ∀ s, s ≠ t → z.1 s ≠ z.2 := fun z hz =>
      (mem_filter.1 (mem_sigma.1 hz).2).2
    refine sum_bij' (fun z hz => ⟨upd z.1 t z.2 (ok z hz), z.1 t⟩) (fun z hz => ⟨upd z.1 t z.2 (ok z hz), z.1 t⟩)
      (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
    · refine mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun s hs => ?_⟩⟩
      dsimp only; rw [upd_of _ _ _ _ hs]; exact fun e => hs (z.1.injective e)
    · refine mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun s hs => ?_⟩⟩
      dsimp only; rw [upd_of _ _ _ _ hs]; exact fun e => hs (z.1.injective e)
    · refine Sigma.ext ?_ (heq_of_eq (upd_self z.1 t z.2 (ok z hz)))
      refine Function.Embedding.ext fun s => ?_
      by_cases hs : s = t
      · rw [hs, upd_self]
      · rw [upd_of _ _ _ _ hs, upd_of _ _ _ _ hs]
    · refine Sigma.ext ?_ (heq_of_eq (upd_self z.1 t z.2 (ok z hz)))
      refine Function.Embedding.ext fun s => ?_
      by_cases hs : s = t
      · rw [hs, upd_self]
      · rw [upd_of _ _ _ _ hs, upd_of _ _ _ _ hs]
    · dsimp only
      rw [upd_self, hR z.1 (upd z.1 t z.2 (ok z hz)) fun s hs => (upd_of z.1 t z.2 (ok z hz) hs).symm]
  have rows : ∀ ψ : Fin v ↪ Fin n, ∑ y ∈ Al ψ, Y y * R ψ = -∑ s ∈ univ.erase t, Y (ψ s) * R ψ := by
    intro ψ
    rw [← sum_mul, ← sum_mul, ← neg_mul]
    congr 1
    have e : (univ.filter fun y => ¬∀ s, s ≠ t → ψ s ≠ y) = (univ.erase t).image ψ := by
      ext y
      rw [mem_filter, mem_image]
      push Not
      exact ⟨fun ⟨_, s, hs, e⟩ => ⟨s, mem_erase.2 ⟨hs, mem_univ _⟩, e⟩, fun ⟨s, hs, e⟩ => ⟨mem_univ _, s, (mem_erase.1 hs).1, e⟩⟩
    have h := sum_filter_add_sum_filter_not univ (fun y => ∀ s, s ≠ t → ψ s ≠ y) Y
    rw [hY, e, sum_image fun _ _ _ _ q => ψ.injective q] at h
    linarith
  rw [sum_congr rfl fun ψ _ => rows ψ, sum_neg_distrib] at swap
  rw [swap, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_const, nsmul_eq_mul, cAl]

end leaf

/-! ## The sums -/

theorem row_zero {n j : ℕ} (hj : 0 < j) {G : Bip n} (hG : G ∈ regs n j) (u : Fin n) : ∑ v, Ymat G (pdens n j) u v = 0 := by
  have n0 : 0 < n := Fin.pos u
  rw [sum_congr rfl fun v _ => Y_cen hj n0 G (u, v), ← mul_sum, sum_cen hG, mul_zero]

theorem col_zero {n j : ℕ} (hj : 0 < j) {G : Bip n} (hG : G ∈ regs n j) (v : Fin n) : ∑ u, Ymat G (pdens n j) u v = 0 := by
  have n0 : 0 < n := Fin.pos v
  have h := sum_cen (tr_mem hG) v
  rw [sum_congr rfl fun u _ => Y_cen hj n0 G (u, v), ← mul_sum]
  have e : ∀ u, cen j (tr G) (v, u) = cen j G (u, v) := fun u => rfl
  rw [sum_congr rfl fun u _ => e u] at h
  rw [h, mul_zero]

theorem card_emb_le (n v : ℕ) : ((Fintype.card (Fin v ↪ Fin n) : ℕ) : ℝ) ≤ (n : ℝ) ^ v := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast Nat.descFactorial_le_pow n v

theorem prod_PY {n j i : ℕ} (G : Bip n) (f : Fin i → Fin n × Fin n) :
    ∏ e, Ymat G (pdens n j) (f e).1 (f e).2 = PY n j (univ.val.map f) G := by unfold PY; rw [Multiset.map_map]; rfl

/-- The sum over the injections. -/
def Su (n j : ℕ) {i v w : ℕ} (a : Fin i → Fin v) (b : Fin i → Fin w) (G : Bip n) : ℝ :=
  ∑ φ : Fin v ↪ Fin n, ∑ ψ : Fin w ↪ Fin n, ∏ e, Ymat G (pdens n j) (φ (a e)) (ψ (b e))

/-- The mean of a weighted sum of products of `i` entries. -/
theorem mean_sum {n i d : ℕ} {C : ℝ} (h : ∀ s : Multiset (Fin n × Fin n), Multiset.card s = i → Ap 4 d C n fun j => Emu n j fun G => PY n j s G)
    (hC : 0 ≤ C) {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → Fin i → Fin n × Fin n) {W : ℝ} (hW : ∑ x ∈ S, |w x| ≤ W) :
    Ap 4 d (C * W) n fun j => Emu n j fun G => ∑ x ∈ S, w x * ∏ e, Ymat G (pdens n j) (f x e).1 (f x e).2 := by
  refine Ap.mono (Ap.congr (Ap.sum S w (fun x j => Emu n j fun G => PY n j (univ.val.map (f x)) G) hC fun x _ => h _ ?_) fun j _ _ => ?_) le_rfl
    (mul_le_mul_of_nonneg_left hW hC)
  · rw [Multiset.card_map]; simp
  · rw [← EL_apply, P_sum (EL n j) S fun x G => w x * ∏ e, Ymat G (pdens n j) (f x e).1 (f x e).2]
    refine sum_congr rfl fun x _ => ?_
    rw [P_mul (EL n j) (w x) fun G => ∏ e, Ymat G (pdens n j) (f x e).1 (f x e).2, EL_apply]
    simp only [prod_PY]

theorem sums (cm : CentredMoments) {i v w : ℕ} (hi : 1 ≤ i) (a : Fin i → Fin v) (b : Fin i → Fin w) (ha : Function.Surjective a)
    (hb : Function.Surjective b) (c : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ᶠ n : ℕ in atTop, |c n| * (n : ℝ) ^ (v + w) ≤ K * n)
    (h2 : ∀ᶠ n : ℕ in atTop, |c n| * (n : ℝ) ^ i ≤ K) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Ap 4 d C n fun j => c n * Emu n j fun G => Su n j a b G := by
  obtain ⟨d, C, hC, hm⟩ := mom cm i
  -- the cardinals
  have cardE : ∀ n : ℕ, ((Fintype.card (Fin v ↪ Fin n) : ℕ) : ℝ) * (Fintype.card (Fin w ↪ Fin n) : ℕ) ≤ (n : ℝ) ^ (v + w) := fun n => by
    rw [pow_add]; exact mul_le_mul (card_emb_le n v) (card_emb_le n w) (Nat.cast_nonneg _) (by positivity)
  by_cases hs : (∃ e₀, ∀ e, b e = b e₀ → e = e₀) ∨ ∃ e₀, ∀ e, a e = a e₀ → e = e₀
  · -- a vertex of degree one
    refine ⟨d, C * (2 * (v + w) * K), by positivity, ?_⟩
    filter_upwards [hm, h1, eventually_ge_atTop (2 * (v + w) + 1)] with n hm h1 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnr : (2 : ℝ) * (v + w) + 1 ≤ n := by exact_mod_cast hn
    have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    rcases hs with ⟨e₀, he⟩ | ⟨e₀, he⟩
    · set D : ℝ := (n : ℝ) - (w - 1) with hD
      have D0 : 0 < D := by rw [hD]; linarith
      have Dn : (n : ℝ) ≤ 2 * D := by rw [hD]; linarith
      refine Ap.congr (mean_sum hm hC ((univ : Finset ((Fin v ↪ Fin n) × (Fin w ↪ Fin n))) ×ˢ univ.erase (b e₀)) (fun _ => -(c n / D))
        (fun x e => (x.1.1 (a e), if e = e₀ then x.1.2 x.2 else x.1.2 (b e))) (W := 2 * (v + w) * K) ?_) fun j x y => ?_
      · rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_prod, abs_neg, abs_div, abs_of_pos D0]
        have c1 : ((univ.erase (b e₀)).card : ℝ) ≤ w := by
          have := card_le_univ (univ.erase (b e₀)); rw [Fintype.card_fin] at this; exact_mod_cast this
        push_cast
        calc ((Fintype.card (Fin v ↪ Fin n) : ℝ) * (Fintype.card (Fin w ↪ Fin n) : ℝ) * ((univ.erase (b e₀)).card : ℝ)) * (|c n| / D) ≤
            ((n : ℝ) ^ (v + w) * w) * (|c n| / D) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (cardE n) c1 (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = (|c n| * (n : ℝ) ^ (v + w)) * (w / D) := by ring
          _ ≤ (K * n) * (w / D) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * w * (n / D) := by ring
          _ ≤ K * w * 2 := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ D0]; exact Dn) (by positivity)
          _ ≤ 2 * (v + w) * K := by nlinarith [mul_nonneg hK v0]
      · obtain ⟨j0, _, _⟩ := range_x (by omega) x y
        rw [← EL_apply, ← EL_apply, ← P_mul (EL n j) (c n) fun G => Su n j a b G]
        refine EL_congr fun G hG => ?_
        rw [sum_product, Fintype.sum_prod_type]
        unfold Su
        rw [mul_sum]
        refine sum_congr rfl fun φ _ => ?_
        have h := leaf (fun y => Ymat G (pdens n j) (φ (a e₀)) y) (row_zero j0 hG _) (b e₀)
          (fun ψ => ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e))) fun ψ ψ' hψ =>
            prod_congr rfl fun e h' => by rw [hψ _ fun q => (mem_erase.1 h').1 (he e q)]
        have e1 : ∀ ψ : Fin w ↪ Fin n, ∏ e, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) = Ymat G (pdens n j) (φ (a e₀)) (ψ (b e₀)) *
            ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) := fun ψ => (mul_prod_erase _ _ (mem_univ e₀)).symm
        have e2 : ∀ (ψ : Fin w ↪ Fin n) (s : Fin w), ∏ e, Ymat G (pdens n j) (φ (a e)) (if e = e₀ then ψ s else ψ (b e)) =
            Ymat G (pdens n j) (φ (a e₀)) (ψ s) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) := fun ψ s => by
          rw [← mul_prod_erase _ _ (mem_univ e₀), if_pos rfl]
          congr 1
          exact prod_congr rfl fun e h' => by rw [if_neg (mem_erase.1 h').1]
        simp only [e1, e2]
        rw [← hD] at h
        have h3 : ∑ ψ : Fin w ↪ Fin n, Ymat G (pdens n j) (φ (a e₀)) (ψ (b e₀)) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) =
            -(∑ ψ : Fin w ↪ Fin n, ∑ s ∈ univ.erase (b e₀), Ymat G (pdens n j) (φ (a e₀)) (ψ s) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e))) / D := by
          rw [eq_div_iff D0.ne', mul_comm]; exact h
        rw [h3]
        simp only [← mul_sum]
        ring
    · set D : ℝ := (n : ℝ) - (v - 1) with hD
      have D0 : 0 < D := by rw [hD]; linarith
      have Dn : (n : ℝ) ≤ 2 * D := by rw [hD]; linarith
      refine Ap.congr (mean_sum hm hC ((univ : Finset ((Fin w ↪ Fin n) × (Fin v ↪ Fin n))) ×ˢ univ.erase (a e₀)) (fun _ => -(c n / D))
        (fun x e => (if e = e₀ then x.1.2 x.2 else x.1.2 (a e), x.1.1 (b e))) (W := 2 * (v + w) * K) ?_) fun j x y => ?_
      · rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_prod, abs_neg, abs_div, abs_of_pos D0]
        have c1 : ((univ.erase (a e₀)).card : ℝ) ≤ v := by
          have := card_le_univ (univ.erase (a e₀)); rw [Fintype.card_fin] at this; exact_mod_cast this
        have c2 := cardE n
        push_cast
        calc ((Fintype.card (Fin w ↪ Fin n) : ℝ) * (Fintype.card (Fin v ↪ Fin n) : ℝ) * ((univ.erase (a e₀)).card : ℝ)) * (|c n| / D) ≤
            ((n : ℝ) ^ (v + w) * v) * (|c n| / D) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (by rw [mul_comm]; exact c2) c1 (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = (|c n| * (n : ℝ) ^ (v + w)) * (v / D) := by ring
          _ ≤ (K * n) * (v / D) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * v * (n / D) := by ring
          _ ≤ K * v * 2 := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ D0]; exact Dn) (by positivity)
          _ ≤ 2 * (v + w) * K := by nlinarith [mul_nonneg hK w0]
      · obtain ⟨j0, _, _⟩ := range_x (by omega) x y
        rw [← EL_apply, ← EL_apply, ← P_mul (EL n j) (c n) fun G => Su n j a b G]
        refine EL_congr fun G hG => ?_
        rw [sum_product, Fintype.sum_prod_type]
        unfold Su
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun ψ _ => ?_
        have h := leaf (fun y => Ymat G (pdens n j) y (ψ (b e₀))) (col_zero j0 hG _) (a e₀)
          (fun φ => ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e))) fun φ φ' hφ =>
            prod_congr rfl fun e h' => by rw [hφ _ fun q => (mem_erase.1 h').1 (he e q)]
        have e1 : ∀ φ : Fin v ↪ Fin n, ∏ e, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) = Ymat G (pdens n j) (φ (a e₀)) (ψ (b e₀)) *
            ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) := fun φ => (mul_prod_erase _ _ (mem_univ e₀)).symm
        have e2 : ∀ (φ : Fin v ↪ Fin n) (s : Fin v), ∏ e, Ymat G (pdens n j) (if e = e₀ then φ s else φ (a e)) (ψ (b e)) =
            Ymat G (pdens n j) (φ s) (ψ (b e₀)) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) := fun φ s => by
          rw [← mul_prod_erase _ _ (mem_univ e₀), if_pos rfl]
          congr 1
          exact prod_congr rfl fun e h' => by rw [if_neg (mem_erase.1 h').1]
        simp only [e1, e2]
        rw [← hD] at h
        have h3 : ∑ φ : Fin v ↪ Fin n, Ymat G (pdens n j) (φ (a e₀)) (ψ (b e₀)) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e)) =
            -(∑ φ : Fin v ↪ Fin n, ∑ s ∈ univ.erase (a e₀), Ymat G (pdens n j) (φ s) (ψ (b e₀)) * ∏ e ∈ univ.erase e₀, Ymat G (pdens n j) (φ (a e)) (ψ (b e))) / D := by
          rw [eq_div_iff D0.ne', mul_comm]; exact h
        rw [h3]
        simp only [← mul_sum]
        ring
  · -- all the degrees are at least two: at most `i` vertices
    push Not at hs
    obtain ⟨hs1, hs2⟩ := hs
    have two : ∀ {x : ℕ} (f : Fin i → Fin x), Function.Surjective f → (∀ e₀, ∃ e, f e = f e₀ ∧ e ≠ e₀) → 2 * x ≤ i := by
      intro x f hf h
      have : ∀ t ∈ (univ : Finset (Fin x)), 2 ≤ (univ.filter fun e => f e = t).card := by
        intro t _
        obtain ⟨e₀, rfl⟩ := hf t
        obtain ⟨e, h1, h2⟩ := h e₀
        exact one_lt_card.2 ⟨e, mem_filter.2 ⟨mem_univ _, h1⟩, e₀, mem_filter.2 ⟨mem_univ _, rfl⟩, h2⟩
      have h3 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin i))) (t := univ) (f := f) fun _ _ => mem_univ _
      have h4 := sum_le_sum this
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← h3, card_univ, Fintype.card_fin] at h4
      omega
    have vw : v + w ≤ i := by have := two b hb hs1; have := two a ha hs2; omega
    refine ⟨d, C * K, by positivity, ?_⟩
    filter_upwards [hm, h2, eventually_ge_atTop 1] with n hm h2 hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine Ap.congr (mean_sum hm hC (univ : Finset ((Fin v ↪ Fin n) × (Fin w ↪ Fin n))) (fun _ => c n)
      (fun x e => (x.1 (a e), x.2 (b e))) (W := K) ?_) fun j _ _ => ?_
    · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
      push_cast
      calc _ ≤ (n : ℝ) ^ (v + w) * |c n| := mul_le_mul_of_nonneg_right (cardE n) (abs_nonneg _)
        _ ≤ (n : ℝ) ^ i * |c n| := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 vw) (abs_nonneg _)
        _ ≤ K := by rw [mul_comm]; exact h2
    · rw [← EL_apply, ← EL_apply, ← P_mul (EL n j) (c n) fun G => Su n j a b G]
      refine EL_congr fun G _ => ?_
      rw [Fintype.sum_prod_type]
      unfold Su
      rw [mul_sum]
      exact sum_congr rfl fun φ _ => by rw [mul_sum]

end

end HamBip.Const
