module

public import CircularSchedules.Spec.Count
public import CircularSchedules.Spec.Lift
public import CircularSchedules.Degrees.Transfer

/-! # From the sequential construction to uniform factorizations, and random samples of the rounds -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Equiv Sequential Schedules Filter Kernel Cycles
open scoped Classical Topology

noncomputable section

variable {N n l : ℕ}

/-- The first `l` rounds. -/
def fst (l : ℕ) (F : Fin (N - 1) → Perm (Fin N)) : Fin l → Perm (Fin N) := fun i => Schedules.ext F i

/-- An event on the first rounds, for a uniform factorization. -/
def u (N l : ℕ) (E : (Fin l → Perm (Fin N)) → Prop) : ℝ := prob N fun F => E (fst l F)

lemma prob_eq_EU (P : (Fin (N - 1) → Perm (Fin N)) → Prop) : prob N P = EU N fun F => if P F then (1 : ℝ) else 0 := by
  unfold EU prob
  rw [smul_eq_mul, sum_boole, inv_mul_eq_div]

/-- Any `l` rounds have the law of the first ones. -/
lemma u_eq (hl : l ≤ N - 1) (κ : Fin l → Fin (N - 1)) (hκ : Function.Injective κ) (E : (Fin l → Perm (Fin N)) → Prop) :
    prob N (fun F => E fun i => F (κ i)) = u N l E := by
  obtain ⟨κπ, hκπ⟩ : ∃ κπ : Perm (Fin (N - 1)), ∀ i : Fin l, κπ (Fin.castLE hl i) = κ i := by
    obtain ⟨κπ, h⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hl) κ (Fin.castLE_injective hl) hκ
    exact ⟨κπ, h⟩
  unfold u
  rw [prob_eq_EU, prob_eq_EU, ← EU_comp_perm κπ (fun F => if E (fst l F) then (1 : ℝ) else 0)]
  congr 1
  funext F
  have e : fst l (F ∘ κπ) = fun i => F (κ i) := by
    funext i
    unfold fst
    rw [Schedules.ext_of_lt (F ∘ κπ) (by omega : (i : ℕ) < N - 1), Function.comp_apply, ← hκπ i]
    rfl
  rw [e]

/-- The rounds with numbers in `S`. -/
def pick (F : Fin (N - 1) → Perm (Fin N)) (S : Finset (Fin (N - 1))) : Fin l → Perm (Fin N) :=
  if h : S.card = l then fun i => F (S.orderEmbOfFin h i) else fun _ => 1

/-- **Averaging over the samples.** -/
lemma u_avg (hl : l ≤ N - 1) (E : (Fin l → Perm (Fin N)) → Prop) :
    u N l E = EU N fun F => Ex (Fin (N - 1)) l fun S => if E (pick F S) then 1 else 0 := by
  have each : ∀ S ∈ powersetCard l (univ : Finset (Fin (N - 1))),
      EU N (fun F => if E (pick F S) then (1 : ℝ) else 0) = u N l E := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    rw [← prob_eq_EU]
    have : (fun F : Fin (N - 1) → Perm (Fin N) => E (pick F S)) = fun F => E fun i => F (S.orderEmbOfFin hc i) := by
      funext F; unfold pick; rw [dif_pos hc]
    rw [this]
    exact u_eq hl _ (S.orderEmbOfFin hc).injective E
  have ch : ((Fintype.card (Fin (N - 1))).choose l : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.choose_pos hl).ne'
  have : EU N (fun F => Ex (Fin (N - 1)) l fun S => if E (pick F S) then (1 : ℝ) else 0) =
      (∑ S ∈ powersetCard l (univ : Finset (Fin (N - 1))), EU N (fun F => if E (pick F S) then (1 : ℝ) else 0)) /
        (Fintype.card (Fin (N - 1))).choose l := by
    unfold EU Ex
    simp only [smul_eq_mul]
    rw [← sum_div, sum_comm, mul_div_assoc', mul_sum]
  rw [this, sum_congr rfl each, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ ch]

lemma EU_mono' {f g : (Fin (N - 1) → Perm (Fin N)) → ℝ} (h : ∀ F ∈ factorizations N, f F ≤ g F) : EU N f ≤ EU N g := by
  unfold EU
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

lemma EU_add' (f g : (Fin (N - 1) → Perm (Fin N)) → ℝ) : EU N (fun F => f F + g F) = EU N f + EU N g := by
  unfold EU; rw [sum_add_distrib, smul_add]

lemma EU_mul' (r : ℝ) (f : (Fin (N - 1) → Perm (Fin N)) → ℝ) : EU N (fun F => r * f F) = r * EU N f := by
  unfold EU; rw [← mul_sum, smul_eq_mul, smul_eq_mul]; ring

lemma EU_const' (h : (factorizations N).Nonempty) (r : ℝ) : EU N (fun _ => r) = r := by
  unfold EU
  have : ((factorizations N).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
  rw [sum_const, smul_eq_mul, nsmul_eq_mul]; field_simp

/-- **Comparison of the two laws**, for the first `2 ss n` rounds. -/
theorem compare {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (factorizations (2 * n)).Nonempty ∧ 2 * ss n ≤ n ∧
    1 - η ≤ ∑ σ, seqLaw (2 * n) (2 * ss n) σ ∧ ∀ E : (Fin (2 * ss n) → Perm (Fin (2 * n))) → Prop,
      |u (2 * n) (2 * ss n) E - EQ n (2 * ss n) fun σ => if E σ then 1 else 0| ≤ η := by
  obtain ⟨n₁, h1⟩ := theoremTVLinear (1 / 2) (by norm_num) (η / 2) (by positivity)
  obtain ⟨n₂, h2⟩ := theoremSurvival η hη
  obtain ⟨n₃, h3⟩ := eventually_atTop.1 eventually_nonempty
  -- `2 ss n ≤ n` and `2 ss n + blockSize ≤ 2n - 1`
  have cast : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  have l1 : ∀ᶠ x : ℝ in atTop, x ^ (-(0.35) : ℝ) ≤ 1 / 4 ∧ x ^ (-(199 / 200) : ℝ) ≤ 1 / 8 ∧ 8 ≤ x :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.35)).eventually (ge_mem_nhds (by norm_num))).and
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 199 / 200)).eventually (ge_mem_nhds (by norm_num))).and (eventually_ge_atTop 8))
  obtain ⟨n₄, h4⟩ := eventually_atTop.1 (cast.eventually l1)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ 1))), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨m1, m2, m3, m4, m5⟩ := hn
  obtain ⟨g1, g2, g3⟩ := h4 n m4
  set x : ℝ := ((2 * n : ℕ) : ℝ) with hx
  have x0 : 0 < x := by linarith
  have xn : x = 2 * n := by rw [hx]; push_cast; ring
  have s1 : ((2 * ss n : ℕ) : ℝ) ≤ x / 4 := by
    have := Nat.floor_le (a := x ^ (0.65 : ℝ) / 2) (by positivity)
    have e : ((2 * ss n : ℕ) : ℝ) = 2 * ((⌊x ^ (0.65 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by unfold ss; rw [Nat.cast_mul, ← hx]; norm_num
    have e65 : x ^ (0.65 : ℝ) = x * x ^ (-(0.35) : ℝ) := by
      rw [← Real.rpow_one_add' x0.le (by norm_num)]; norm_num
    have : x ^ (0.65 : ℝ) ≤ x / 4 := by rw [e65]; nlinarith
    rw [e]; linarith
  have s2 : ((blockSize (2 * n) : ℕ) : ℝ) ≤ x / 8 := by
    have := Nat.floor_le (a := x ^ ((1 : ℝ) / 200)) (by positivity)
    have e : x ^ ((1 : ℝ) / 200) = x * x ^ (-(199 / 200) : ℝ) := by
      rw [← Real.rpow_one_add' x0.le (by norm_num)]; norm_num
    unfold blockSize
    rw [← hx]
    rw [e] at this ⊢
    nlinarith
  have ln : 2 * ss n ≤ n := by
    have : ((2 * ss n : ℕ) : ℝ) ≤ n := by rw [xn] at s1; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have lb : 2 * ss n + blockSize (2 * n) ≤ 2 * n - 1 := by
    have : (((2 * ss n + blockSize (2 * n) + 1 : ℕ)) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast [← hx] at *; linarith
    have := (Nat.cast_le (α := ℝ)).1 this
    omega
  refine ⟨h3 n m3, ln, h2 n m2 _ lb, fun E => ?_⟩
  have tv := h1 n m1 (2 * ss n) (by rw [← hx]; linarith)
  have hle : 2 * ss n ≤ 2 * n - 1 := by omega
  have e1 : u (2 * n) (2 * ss n) E = ∑ σ, uniformLaw (2 * n) (2 * ss n) σ * if E σ then 1 else 0 := Degrees.prob_eq_sum hle E
  rw [e1]
  unfold EQ
  rw [← sum_sub_distrib]
  unfold tvDist at tv
  calc _ ≤ ∑ σ, |uniformLaw (2 * n) (2 * ss n) σ - seqLaw (2 * n) (2 * ss n) σ| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        by_cases h : E σ <;> simp [h]
    _ ≤ η := by linarith

end
end CircularSchedules.Spec
