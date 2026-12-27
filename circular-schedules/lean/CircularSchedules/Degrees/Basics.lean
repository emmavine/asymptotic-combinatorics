module

public import CircularSchedules.Degrees.Cycles
public import ArcMarginals.Applications.Counting.Graphs

/-!
# The two common lemmas

* `con_iff_hamiltonian`: for two perfect matchings, the union is connected iff it has a Hamiltonian cycle;
* `tendsto_pp`: `pp n * √(2n) → √(π/2)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv SimpleGraph Sequential Kernel Filter Real
open scoped Classical Topology

noncomputable section

variable {N n : ℕ} {M B : Perm (Fin N)}

/-! ## The orbit of a vertex -/

/-- `M s^j = s^(-j) M` where `s = B M`. -/
lemma M_pow (hM : IsMatching M) (hB : IsMatching B) (j : ℕ) : M * (B * M) ^ j = ((B * M) ^ j)⁻¹ * M := by
  have iM : M⁻¹ = M := inv_eq_of_mul_eq_one_right (Equiv.ext hM.2)
  have iB : B⁻¹ = B := inv_eq_of_mul_eq_one_right (Equiv.ext hB.2)
  have h : SemiconjBy M (B * M) (B * M)⁻¹ := by
    unfold SemiconjBy
    rw [mul_inv_rev, iM, iB, mul_assoc]
  have := h.pow_right j
  rwa [SemiconjBy, inv_pow] at this

/-- The two classes of an orbit are disjoint. -/
lemma pow_ne (hM : IsMatching M) (hB : IsMatching B) (v : Fin N) (i j : ℕ) :
    ((B * M) ^ j) v ≠ M (((B * M) ^ i) v) := by
  set s := B * M with hs
  intro h
  have h1 : M ((s ^ i) v) = (s ^ i)⁻¹ (M v) := by
    rw [← Perm.mul_apply, hs, M_pow hM hB i, Perm.mul_apply]
  have h2 : (s ^ (i + j)) v = M v := by
    rw [pow_add, Perm.mul_apply, h, h1]
    exact (s ^ i).apply_symm_apply _
  have back : ∀ a b : ℕ, (s ^ (a + b)) v = M v → (s ^ b) v = M ((s ^ a) v) := by
    intro a b e
    have e1 : M ((s ^ a) v) = (s ^ a)⁻¹ (M v) := by rw [← Perm.mul_apply, hs, M_pow hM hB a, Perm.mul_apply]
    rw [e1, ← e, pow_add, Perm.mul_apply]
    exact ((s ^ a).symm_apply_apply _).symm
  rcases Nat.even_or_odd' (i + j) with ⟨k, hk | hk⟩
  · have := back k k (by rw [← two_mul, ← hk]; exact h2)
    exact hM.1 _ this.symm
  · have := back k (k + 1) (by rw [show k + (k + 1) = 2 * k + 1 by ring, ← hk]; exact h2)
    rw [pow_succ', Perm.mul_apply, hs, Perm.mul_apply] at this
    exact hB.1 _ this

/-- The points of a connected union, in the order of the cycle. -/
def pt (M B : Perm (Fin N)) (v : Fin N) (j : ℕ) (b : Bool) : Fin N :=
  if b then M (((B * M) ^ j) v) else ((B * M) ^ j) v

theorem orbit (hM : IsMatching M) (hB : IsMatching B) (hc : con M B) (v : Fin N) :
    ∃ n, N = 2 * n ∧ ((B * M) ^ n) v = v ∧ Function.Bijective fun z : Fin n × Bool => pt M B v z.1 z.2 := by
  set s := B * M with hs
  set p := Function.minimalPeriod s v with hp
  have per : v ∈ Function.periodicPts s := by
    refine ⟨orderOf s, orderOf_pos s, ?_⟩
    change s^[orderOf s] v = v
    rw [← Perm.coe_pow, pow_orderOf_eq_one, Perm.one_apply]
  have p0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts per
  have powp : (s ^ p) v = v := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have md : ∀ j, (s ^ j) v = (s ^ (j % p)) v := fun j => by
    simp only [Perm.coe_pow, hp, Function.iterate_mod_minimalPeriod_eq]
  have inj : ∀ i < p, ∀ j < p, (s ^ i) v = (s ^ j) v → i = j := fun i hi j hj e => by
    simp only [Perm.coe_pow] at e
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 e
  set S : Set (Fin N) := {x | ∃ j, x = (s ^ j) v ∨ x = M ((s ^ j) v)} with hS
  have closedM : ∀ u ∈ S, M u ∈ S := by
    rintro u ⟨j, rfl | rfl⟩
    · exact ⟨j, .inr rfl⟩
    · exact ⟨j, .inl (hM.2 _)⟩
  have closedB : ∀ u ∈ S, B u ∈ S := by
    rintro u ⟨j, rfl | rfl⟩
    · -- `B (s^j v) = M (s^(j - 1) v)`
      have e : (s ^ j) v = (s ^ (j + p - 1 + 1)) v := by
        rw [show j + p - 1 + 1 = j + p by omega, pow_add, Perm.mul_apply, powp]
      refine ⟨j + p - 1, .inr ?_⟩
      rw [e, pow_succ', Perm.mul_apply, hs, Perm.mul_apply, hB.2]
    · refine ⟨j + 1, .inl ?_⟩
      rw [pow_succ', Perm.mul_apply, hs, Perm.mul_apply]
  have all : ∀ w, w ∈ S := fun w => con_closed hc hM hB S (v := v) ⟨0, .inl rfl⟩ closedM closedB w
  have bij : Function.Bijective fun z : Fin p × Bool => pt M B v z.1 z.2 := by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ e
      cases a <;> cases b <;> simp only [pt, Bool.false_eq_true, ↓reduceIte, ← hs] at e
      · rw [Fin.ext (inj _ i.2 _ j.2 e)]
      · exact absurd e (pow_ne hM hB v j i)
      · exact absurd e.symm (pow_ne hM hB v i j)
      · rw [Fin.ext (inj _ i.2 _ j.2 (M.injective e))]
    · intro w
      obtain ⟨j, h | h⟩ := all w
      · refine ⟨(⟨j % p, Nat.mod_lt _ p0⟩, false), ?_⟩
        simp only [pt, Bool.false_eq_true, ↓reduceIte, ← hs]
        rw [← md, h]
      · refine ⟨(⟨j % p, Nat.mod_lt _ p0⟩, true), ?_⟩
        simp only [pt, ↓reduceIte, ← hs]
        rw [← md, h]
  refine ⟨p, ?_, powp, bij⟩
  have := Fintype.card_of_bijective bij
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-! ## Connected and Hamiltonian -/

open Fin.NatCast in
theorem con_iff_hamiltonian (hN : 3 ≤ N) {σ τ : Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ) :
    con σ τ ↔ (twoRounds σ τ).IsHamiltonian := by
  constructor
  swap
  · intro h
    obtain ⟨a, p, hp⟩ := h (by rw [Fintype.card_fin]; omega)
    have : Nonempty (Fin N) := ⟨a⟩
    refine ⟨fun x y => ?_⟩
    exact (p.takeUntil x (hp.mem_support x)).reachable.symm.trans (p.takeUntil y (hp.mem_support y)).reachable
  · intro hc _
    set v : Fin N := ⟨0, by omega⟩ with hv
    obtain ⟨n, hn, per, bij⟩ := orbit hσ hτ hc v
    have n0 : NeZero n := ⟨by omega⟩
    set e : Fin n × Bool ≃ Fin N := Equiv.ofBijective _ bij with he
    have ev : ∀ j b, e (j, b) = pt σ τ v j b := fun _ _ => rfl
    set κ : Perm (Fin n × Bool) :=
      { toFun := fun z => if z.2 then (z.1 + 1, false) else (z.1, true)
        invFun := fun z => if z.2 then (z.1, false) else (z.1 - 1, true)
        left_inv := fun ⟨j, b⟩ => by cases b <;> simp
        right_inv := fun ⟨j, b⟩ => by cases b <;> simp } with hκ
    set ρ : Perm (Fin N) := (e.symm.trans κ).trans e with hρ
    have ρe : ∀ z, ρ (e z) = e (κ z) := fun z => by simp [hρ]
    have kf : ∀ j : Fin n, κ (j, false) = (j, true) := fun _ => rfl
    have kt : ∀ j : Fin n, κ (j, true) = (j + 1, false) := fun _ => rfl
    have succ : ∀ j : Fin n, pt σ τ v ((j + 1 : Fin n) : ℕ) false = τ (pt σ τ v j true) := fun j => by
      have e1 : ((τ * σ) ^ ((j + 1 : Fin n) : ℕ)) v = ((τ * σ) ^ ((j : ℕ) + 1)) v := by
        have : ((j + 1 : Fin n) : ℕ) = ((j : ℕ) + 1) % n := by
          rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        rw [this]
        have md : ∀ k, ((τ * σ) ^ k) v = ((τ * σ) ^ (k % n)) v := fun k => by
          conv_lhs => rw [← Nat.mod_add_div k n]
          rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self per]
        exact (md _).symm
      simp only [pt, Bool.false_eq_true, ↓reduceIte]
      rw [e1, pow_succ', Perm.mul_apply, Perm.mul_apply]
    have adj : ∀ x, (twoRounds σ τ).Adj x (ρ x) := fun x => by
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective x
      rw [ρe, adj_iff hσ hτ]
      cases b
      · exact .inl (by rw [kf, ev, ev]; simp [pt])
      · exact .inr (by rw [kt, ev, ev, succ])
    have sq : ∀ j : Fin n, ρ (ρ (e (j, false))) = e (j + 1, false) := fun j => by
      rw [ρe, kf, ρe, kt]
    have z0 : e (0, false) = v := by rw [ev]; simp [pt]
    have pw : ∀ k : ℕ, (ρ ^ (2 * k)) v = e ((k : Fin n), false) := by
      intro k
      induction k with
      | zero => simp [z0]
      | succ k ih =>
        rw [show 2 * (k + 1) = 1 + 1 + 2 * k by ring, pow_add, Perm.mul_apply, ih, pow_add, Perm.mul_apply, pow_one,
          sq, Nat.cast_succ]
    have reach : ∀ x, ρ.SameCycle v x := fun x => by
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective x
      have h1 := pw j.val
      rw [Fin.cast_val_eq_self] at h1
      cases b
      · refine ⟨(2 * j.val : ℕ), ?_⟩
        rw [zpow_natCast, h1]
      · refine ⟨(1 + 2 * j.val : ℕ), ?_⟩
        rw [zpow_natCast, pow_add, Perm.mul_apply, pow_one, h1, ρe, kf]
    have circ : Realization.IsCircuit ρ := fun x y => (reach x).symm.trans (reach y)
    obtain ⟨p, hp, -⟩ := Applications.Counting.exists_isHamiltonianCycle circ adj (by rw [Fintype.card_fin]; omega) v
    exact ⟨v, p, hp⟩

/-! ## The probability `pp n` -/

/-- There are perfect matchings. -/
lemma exists_matching (n : ℕ) : ∃ M : Perm (Fin (2 * n)), IsMatching M := by
  set e : Fin n × Bool ≃ Fin (2 * n) := Fintype.equivFinOfCardEq (by simp [mul_comm]) with he
  set f : Fin n × Bool → Fin n × Bool := fun z => (z.1, !z.2) with hf
  have inv : Function.Involutive f := fun ⟨j, b⟩ => by simp [hf]
  refine ⟨(e.symm.trans (inv.toPerm f)).trans e, fun v h => ?_, fun v => ?_⟩
  · have h1 : f (e.symm v) = e.symm v := by
      have := congrArg e.symm h
      simpa using this
    have := congrArg Prod.snd h1
    simp [hf] at this
  · simp [inv (e.symm v)]

lemma Om_empty_eq : Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))) = PM (Fin (2 * n)) := by
  ext σ
  rw [mem_Om, mem_PM]
  exact ⟨fun h => h.1, fun h => ⟨h, fun e he => absurd he (notMem_empty e)⟩⟩

/-- The sum over all matchings, in the notation of the kernel. -/
lemma sum_Om_pow_cc {M : Perm (Fin (2 * n))} (hM : IsMatching M) (u : ℝ) :
    ∑ B ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))), u ^ cc M B = ∏ i ∈ range n, (u + 2 * i) := by
  rw [Om_empty_eq]
  exact sum_pow_cc u n (Fin (2 * n)) (Fintype.card_fin _) M hM

lemma card_Om_empty (n : ℕ) :
    ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℝ) = ∏ i ∈ range n, (1 + 2 * (i:ℝ)) := by
  obtain ⟨M, hM⟩ := exists_matching n
  rw [← sum_Om_pow_cc hM 1]
  simp

lemma pp_eq (hn : 1 ≤ n) : pp n = (∏ i ∈ range n, (2 * (i:ℝ) + 2) / (2 * i + 1)) / (2 * n) := by
  have h : ∀ n : ℕ, 1 ≤ n → (∏ i ∈ range n, (2 * (i:ℝ) + 2)) = 2 * n * rr n 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [rr]
    | succ n hn ih =>
      have e2 : rr (n + 1) 0 = 2 * n * rr n 0 := by
        unfold rr
        obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.sub_zero, Nat.add_sub_cancel]
        rw [pow_succ, Nat.factorial_succ]; ring
      rw [prod_range_succ, ih, e2]
      push_cast; ring
  unfold pp
  have P0 : (0:ℝ) < ∏ i ∈ range n, (2 * (i:ℝ) + 1) := prod_pos fun i _ => by positivity
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have : (∏ i ∈ range n, (1 + 2 * (i:ℝ))) = ∏ i ∈ range n, (2 * (i:ℝ) + 1) := prod_congr rfl fun i _ => by ring
  rw [card_Om_empty, this, prod_div_distrib, h n hn]
  field_simp

theorem tendsto_pp : Tendsto (fun n : ℕ => pp n * √((2 * n : ℕ) : ℝ)) atTop (𝓝 (√(π / 2))) := by
  have W : ∀ n : ℕ, Real.Wallis.W n = (∏ i ∈ range n, (2 * (i:ℝ) + 2) / (2 * i + 1)) ^ 2 / (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp [Real.Wallis.W]
    | succ n ih =>
      rw [Real.Wallis.W_succ, ih, prod_range_succ]
      have h1 : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (n:ℝ) + 3) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have t : Tendsto (fun n : ℕ => Real.Wallis.W n * (1 + 1 / (2 * n))) atTop (𝓝 (π / 2)) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n:ℝ))) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have := Real.Wallis.tendsto_W_nhds_pi_div_two.mul h1
    simpa using this
  refine ((Real.continuous_sqrt.tendsto _).comp t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pp0 : 0 ≤ pp n := by unfold pp; positivity
  have key : Real.Wallis.W n * (1 + 1 / (2 * n)) = pp n ^ 2 * ((2 * n : ℕ) : ℝ) := by
    rw [W, pp_eq hn]
    push_cast
    field_simp
  rw [Function.comp_apply, key, sqrt_mul (sq_nonneg _), sqrt_sq pp0]

end
end CircularSchedules.Degrees
