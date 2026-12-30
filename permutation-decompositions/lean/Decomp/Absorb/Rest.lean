module

public import Decomp.Absorb.Main
public import Decomp.Thin.Result

@[expose] public section

/-!
# What remains after the absorption

* `rest_out`, `rest_in`: a relation which contains the private entries and the skips, and no arc of `F`, loses exactly `p - a` arcs at each vertex. The
  statements are made vertex by vertex, so they can be applied to each transition separately.
* `rest_untouched`: the other arcs remain.
* `rest_edges`: the remaining arcs have no physical edge in common with the circuits.
* `sector_dominant`: a sector together with a regular graph of smaller degree, as for the first decisive transition.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Filter Topology Decomp.Color Decomp.Sector Decomp.Thin Realization Realization.Slicing

noncomputable section

section

variable {V U E S κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {k n a : ℕ} {lev : V ⊕ U → Fin (k + 1)} {G : OGraph V E} {tl hd : S → V} {sc : S → κ} {Y : κ → V ⊕ U → V ⊕ U → ℝ}
  {a₂ B D F β θ C₀ : ℝ} {nn : ℕ → ℕ} {σ : κ → Equiv.Perm V}

/-- The counting behind the two statements: `T` is the set of the used ends, `A` the ends of the arcs of `F`. -/
lemma rest_count {T A R : Set V} (hA : A ⊆ T) (hR : T \ A ⊆ R) (hd : Disjoint A R) {p a : ℕ} (hT : T.ncard = p) (ha : A.ncard = a) :
    (R \ T).ncard + (p - a) = R.ncard := by
  have h1 : R ∩ T = T \ A := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h3 => Set.disjoint_left.1 hd h3 h1⟩
    · exact fun h => ⟨hR h, h.1⟩
  rw [← hT, ← ha, ← Set.ncard_diff hA, ← h1, add_comm]
  exact Set.ncard_inter_add_ncard_diff_eq_ncard R T

/-- **The out-degrees of the rest.** -/
theorem rest_out (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) (H : Absorbed G tl hd sc Y σ) (x : V) (R : V → Prop)
    (hY : ∀ c y, Y c (.inl x) (.inl y) ≠ 0 → R y) (hS : ∀ s, tl s = x → R (hd s)) (hF : ∀ e, G.tail e = x → ¬ R (G.head e)) :
    {y | R y ∧ ∀ c, σ c x ≠ y}.ncard + (Fintype.card κ - a) = {y | R y}.ncard := by
  have e1 : {y | R y ∧ ∀ c, σ c x ≠ y} = {y | R y} \ Set.range fun c => σ c x := by ext y; simp
  rw [e1]
  refine rest_count (A := G.head '' {e | G.tail e = x}) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    have he : G.tail e = x := he
    obtain ⟨c, hc⟩ := H.arcs e
    exact ⟨c, by rw [← he]; exact hc⟩
  · rintro _ ⟨⟨c, rfl⟩, h2⟩
    rcases H.other c x with ⟨e, e1, e2⟩ | ⟨s, _, e1, e2⟩ | h3
    · exact absurd ⟨e, e1, e2⟩ h2
    · change R (σ c x); rw [← e2]; exact hS s e1
    · exact hY c _ h3
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨e, he, rfl⟩ h2
    exact hF e he h2
  · rw [Decomp.ncard_range_injective, Nat.card_eq_fintype_card]
    intro c c' hc
    exact (H.edges c c' x x (by simp only at hc; rw [hc])).1
  · rw [Set.InjOn.ncard_image, ← h.out x, Set.ncard_eq_toFinset_card']
    · congr 1; ext e; simp
    · intro e he f hf hef
      exact G.simple e f (.inl ⟨Eq.trans he (Eq.symm hf), hef⟩)

/-- **The in-degrees of the rest.** -/
theorem rest_in (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) (H : Absorbed G tl hd sc Y σ) (y : V) (R : V → Prop)
    (hY : ∀ c x, Y c (.inl x) (.inl y) ≠ 0 → R x) (hS : ∀ s, hd s = y → R (tl s)) (hF : ∀ e, G.head e = y → ¬ R (G.tail e)) :
    {x | R x ∧ ∀ c, σ c x ≠ y}.ncard + (Fintype.card κ - a) = {x | R x}.ncard := by
  have e1 : {x | R x ∧ ∀ c, σ c x ≠ y} = {x | R x} \ Set.range fun c => (σ c).symm y := by
    ext x
    refine and_congr_right fun _ => ?_
    simp only [Set.mem_range, not_exists, Equiv.symm_apply_eq]
    exact forall_congr' fun c => not_congr eq_comm
  rw [e1]
  refine rest_count (A := G.tail '' {e | G.head e = y}) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    have he : G.head e = y := he
    obtain ⟨c, hc⟩ := H.arcs e
    exact ⟨c, by simp only; rw [Equiv.symm_apply_eq, hc, he]⟩
  · rintro _ ⟨⟨c, rfl⟩, h2⟩
    have h0 : σ c ((σ c).symm y) = y := Equiv.apply_symm_apply _ _
    rcases H.other c ((σ c).symm y) with ⟨e, e1, e2⟩ | ⟨s, _, e1, e2⟩ | h3
    · exact absurd ⟨e, e2.trans h0, e1⟩ h2
    · change R ((σ c).symm y); rw [← e1]; exact hS s (e2.trans h0)
    · rw [h0] at h3; exact hY c _ h3
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨e, he, rfl⟩ h2
    exact hF e he h2
  · rw [Decomp.ncard_range_injective, Nat.card_eq_fintype_card]
    intro c c' hc
    simp only at hc
    refine (H.edges c c' ((σ c).symm y) ((σ c').symm y) ?_).1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hc]
  · rw [Set.InjOn.ncard_image, ← h.inn y, Set.ncard_eq_toFinset_card']
    · congr 1; ext e; simp
    · intro e he f hf hef
      exact G.simple e f (.inl ⟨hef, Eq.trans he (Eq.symm hf)⟩)

/-- **The other arcs remain**: the free parts and the designated matchings are intact. -/
theorem rest_untouched (H : Absorbed G tl hd sc Y σ) {x y : V} (hF : ∀ e, ¬ (G.tail e = x ∧ G.head e = y)) (hS : ∀ s, ¬ (tl s = x ∧ hd s = y))
    (hY : ∀ c, Y c (.inl x) (.inl y) = 0) (c : κ) : σ c x ≠ y := by
  intro hc
  rcases H.other c x with ⟨e, e1, e2⟩ | ⟨s, _, e1, e2⟩ | h3
  · exact hF e ⟨e1, e2.trans hc⟩
  · exact hS s ⟨e1, e2.trans hc⟩
  · rw [hc] at h3; exact h3 (hY c)

/-- **No physical edge is used twice** by the circuits and the rest of `R`. -/
theorem rest_edges (H : Absorbed G tl hd sc Y σ) (R : V → V → Prop) (hR : ∀ x y, R x y → ¬ R y x) (hY : ∀ c x y, Y c (.inl x) (.inl y) ≠ 0 → R x y)
    (hS : ∀ s, R (tl s) (hd s)) (hF : ∀ e, ¬ R (G.tail e) (G.head e) ∧ ¬ R (G.head e) (G.tail e)) {x y : V} (h1 : R x y) (h2 : ∀ c, σ c x ≠ y) (c : κ) (z : V) :
    s(x, y) ≠ s(z, σ c z) := by
  intro h3
  rcases Sym2.eq_iff.1 h3 with ⟨rfl, h4⟩ | ⟨h4, rfl⟩
  · exact h2 c h4.symm
  · rcases H.other c y with ⟨e, e1, e2⟩ | ⟨s, _, e1, e2⟩ | h5
    · exact (hF e).2 (by rw [e1, e2, ← h4]; exact h1)
    · have := hS s; rw [e1, e2, ← h4] at this; exact hR _ _ h1 this
    · have := hY c _ _ h5; rw [← h4] at this; exact hR _ _ h1 this

end

/-! ## A sector and a graph of smaller degree -/

/-- The norm of a matrix with small row and column sums. -/
lemma norm_of_sums {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} (h0 : ∀ x y, 0 ≤ M x y) {t : ℝ} (t0 : 0 ≤ t) (hr : ∀ x, ∑ y, M x y ≤ t)
    (hc : ∀ y, ∑ x, M x y ≤ t) (S : Finset α) (T : Finset β) : LocalNormLE M S T t := by
  intro f g
  have h1 : (∑ x ∈ S, ∑ y ∈ T, M x y * f x * g y) ^ 2 ≤ (∑ x ∈ S, ∑ y ∈ T, M x y * f x ^ 2) * ∑ x ∈ S, ∑ y ∈ T, M x y * g y ^ 2 := by
    simp only [← sum_product']
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun p _ => mul_nonneg (h0 _ _) (sq_nonneg _)) (fun p _ => mul_nonneg (h0 _ _) (sq_nonneg _)) fun p _ => by ring
  have h2 : ∑ x ∈ S, ∑ y ∈ T, M x y * f x ^ 2 ≤ t * ∑ x ∈ S, f x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ T) fun y _ _ => h0 x y).trans (hr x)) (sq_nonneg _)
  have h3 : ∑ x ∈ S, ∑ y ∈ T, M x y * g y ^ 2 ≤ t * ∑ y ∈ T, g y ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => h0 x y).trans (hc y)) (sq_nonneg _)
  refine h1.trans ((mul_le_mul h2 h3 (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h0 _ _) (sq_nonneg _))
    (mul_nonneg t0 (sum_nonneg fun _ _ => sq_nonneg _))).trans (le_of_eq (by ring)))

/-- **A sector with a graph of smaller degree.** `A₁`, divided by its degree `u`, is a sector; `A₂` is disjoint from `A₁` and regular of degree `v`, at most
`n ^ (-δ) (u + v)`. Then the union, divided by `u + v`, is a sector. The threshold depends only on the exponents. -/
theorem sector_dominant (a a' B D F δ : ℝ) (ha : a' < a) (hδ : a' < δ) (hδ0 : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (nn : ℕ → ℕ) (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A₁ A₂ : α → β → Prop) (u v : ℕ), IsSector a B D F nn n (scaled A₁ u) → (∀ x y, A₁ x y → ¬ A₂ x y) →
      (∀ x, ∑ y, ones A₂ x y = v) → (∀ y, ∑ x, ones A₂ x y = v) → (v : ℝ) ≤ (n : ℝ) ^ (-δ) * (u + v) →
      IsSector a' (B + 1) D (F + 1) nn n (scaled (fun x y => A₁ x y ∨ A₂ x y) (u + v : ℕ)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and ((Sector.ev_pow 2 (show -a < -a' by linarith)).and
    ((Sector.ev_pow 2 (show -δ < -a' by linarith)).and (Sector.ev_pow 2 (show -δ < 0 by linarith)))))
  refine ⟨n₀, fun n hn nn α β _ _ _ _ A₁ A₂ u v h1 hdis hr hc hv => ?_⟩
  obtain ⟨n2, k1, k2, k3⟩ := hn₀ n hn
  rw [Real.rpow_zero] at k3
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · have hβ : IsEmpty β := by
      have := card_eq_of_bistochastic h1.bisto
      rw [Fintype.card_eq_zero (α := α)] at this
      exact Fintype.card_eq_zero_iff.1 this
    exact isSector_of_empty _ _ _ _ _ _ _
  have o0 : ∀ (A : α → β → Prop) x y, 0 ≤ ones A x y := fun A x y => by unfold ones; split_ifs <;> norm_num
  -- the degree of the sector is positive
  have u0 : (0 : ℝ) < u := by
    rcases Nat.eq_zero_or_pos u with c | c
    · have := h1.bisto.row x₀
      simp [scaled, c] at this
    · exact_mod_cast c
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have w0 : (0 : ℝ) < u + v := by linarith
  have half : (u + v : ℝ) ≤ 2 * u := by nlinarith
  have onE : ∀ x y, ones (fun x y => A₁ x y ∨ A₂ x y) x y = ones A₁ x y + ones A₂ x y := fun x y => by
    unfold ones
    by_cases c1 : A₁ x y
    · simp [c1, hdis x y c1]
    · by_cases c2 : A₂ x y <;> simp [c1, c2]
  have eq : ∀ x y, scaled (fun x y => A₁ x y ∨ A₂ x y) (u + v : ℕ) x y = u / (u + v) * scaled A₁ u x y + ones A₂ x y / (u + v) := fun x y => by
    unfold scaled
    rw [onE]; push_cast; field_simp
  have uw : (1 / 2 : ℝ) ≤ u / (u + v) := by rw [div_le_div_iff₀ two_pos w0]; linarith
  have uw1 : (u : ℝ) / (u + v) ≤ 1 := by rw [div_le_one w0]; linarith
  have vw : (v : ℝ) / (u + v) ≤ (n : ℝ) ^ (-δ) := by rw [div_le_iff₀ w0]; exact hv
  have s0 := h1.bisto.nonneg
  have halfn : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have up : ∀ x y, 1 / 2 * scaled A₁ u x y ≤ scaled (fun x y => A₁ x y ∨ A₂ x y) (u + v : ℕ) x y := fun x y => by
    rw [eq]
    have e1 := mul_le_mul_of_nonneg_right uw (s0 x y)
    have e2 : 0 ≤ ones A₂ x y / (u + v : ℝ) := div_nonneg (o0 _ _ _) w0.le
    linarith
  refine ⟨⟨⟨fun x y => div_nonneg (o0 _ _ _) (Nat.cast_nonneg _), fun x => ?_, fun y => ?_⟩, fun f => ?_, h1.size, fun C hC S T hS hT => ?_⟩, fun x y hxy => ?_⟩
  · simp only [eq, sum_add_distrib, ← mul_sum, ← sum_div]
    rw [h1.bisto.row, hr]; field_simp
  · simp only [eq, sum_add_distrib, ← mul_sum, ← sum_div]
    rw [h1.bisto.col, hc]; field_simp
  · obtain ⟨m, hm⟩ := h1.gap f
    refine ⟨m, ?_⟩
    have e1 : (n : ℝ) ^ (-(B + 1)) ≤ 1 / 2 * (n : ℝ) ^ (-B) := by
      rw [show -(B + 1) = -1 + -B by ring, ← rpow_mul_rpow n1]
      exact mul_le_mul_of_nonneg_right halfn (pos _).le
    calc (n : ℝ) ^ (-(B + 1)) * ∑ x, (f x - m) ^ 2 ≤ 1 / 2 * (n : ℝ) ^ (-B) * ∑ x, (f x - m) ^ 2 :=
          mul_le_mul_of_nonneg_right e1 (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ 1 / 2 * En (scaled A₁ u) f := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = En (fun x y => 1 / 2 * scaled A₁ u x y) f := (En_smul _ _ _).symm
      _ ≤ _ := En_mono up f
  · have e1 : LocalNormLE (fun x y => ones A₂ x y / (u + v : ℝ)) S T ((n : ℝ) ^ (-δ)) := by
      refine norm_of_sums (fun x y => div_nonneg (o0 _ _ _) w0.le) (pos _).le (fun x => ?_) (fun y => ?_) S T
      · rw [← sum_div, hr]; exact vw
      · rw [← sum_div, hc]; exact vw
    have e2 := h1.dispersion C hC S T hS hT
    intro f g
    have b1 := e2 f g
    have b2 := e1 f g
    set X := ∑ x ∈ S, ∑ y ∈ T, scaled A₁ u x y * f x * g y with hX
    set X' := ∑ x ∈ S, ∑ y ∈ T, ones A₂ x y / (u + v : ℝ) * f x * g y with hX'
    have e3 : ∑ x ∈ S, ∑ y ∈ T, scaled (fun x y => A₁ x y ∨ A₂ x y) (u + v : ℕ) x y * f x * g y = u / (u + v) * X + X' := by
      rw [hX, hX', mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [eq]; ring
    rw [e3]
    set Φ := (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 with hΦ
    have Φ0 : 0 ≤ Φ := mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [mul_assoc] at b1 b2 ⊢
    have c1 : (u / (u + v) * X) ^ 2 ≤ X ^ 2 := by
      rw [mul_pow]
      have : ((u : ℝ) / (u + v)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) uw1
      nlinarith [sq_nonneg X]
    have c2 : (2 * (n : ℝ) ^ (-a)) ^ 2 ≤ ((n : ℝ) ^ (-a')) ^ 2 := pow_le_pow_left₀ (by have := pos (-a); positivity) k1 2
    have c3 : (2 * (n : ℝ) ^ (-δ)) ^ 2 ≤ ((n : ℝ) ^ (-a')) ^ 2 := pow_le_pow_left₀ (by have := pos (-δ); positivity) k2 2
    have c4 : 4 * X ^ 2 ≤ ((n : ℝ) ^ (-a')) ^ 2 * Φ := by
      calc 4 * X ^ 2 ≤ 4 * (((n : ℝ) ^ (-a)) ^ 2 * Φ) := by linarith
        _ = (2 * (n : ℝ) ^ (-a)) ^ 2 * Φ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c2 Φ0
    have c5 : 4 * X' ^ 2 ≤ ((n : ℝ) ^ (-a')) ^ 2 * Φ := by
      calc 4 * X' ^ 2 ≤ 4 * (((n : ℝ) ^ (-δ)) ^ 2 * Φ) := by linarith
        _ = (2 * (n : ℝ) ^ (-δ)) ^ 2 * Φ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c3 Φ0
    nlinarith [sq_nonneg (u / (u + v) * X - X')]
  · -- the floor
    obtain ⟨y₀, hy₀⟩ : ∃ y, scaled A₁ u x₀ y ≠ 0 := by
      by_contra c
      push Not at c
      have := h1.bisto.row x₀
      rw [sum_eq_zero fun y _ => c y] at this
      exact zero_ne_one this
    have e1 := h1.floor x₀ y₀ hy₀
    have e2 : scaled A₁ u x₀ y₀ ≤ 1 / u := by
      unfold scaled ones; split_ifs
      · exact le_rfl
      · rw [zero_div]; positivity
    have e3 : scaled (fun x y => A₁ x y ∨ A₂ x y) (u + v : ℕ) x y = 1 / (u + v) := by
      unfold scaled ones at hxy ⊢
      split_ifs at hxy ⊢
      · push_cast; rfl
      · simp at hxy
    rw [e3, show -(F + 1) = -1 + -F by ring, ← rpow_mul_rpow n1]
    calc (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-F) ≤ 1 / 2 * (1 / u) := mul_le_mul halfn (e1.trans e2) (pos _).le (by norm_num)
      _ = 1 / (2 * u) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le w0 half

end

end Decomp.Absorb
