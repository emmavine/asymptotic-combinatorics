module

public import CircularSchedules.Sparse.Count

/-!
# Proposition 10 and its consequences

An almost regular graph of odd order whose adjacency matrix is close to a constant matrix is Hamiltonian, has a perfect
matching after the omission of any vertex, and has many Hamiltonian cycles.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Sparse
open Finset Real Filter Topology Jackson ArcMarginals Realization Applications.Counting

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_circ {B : V → V → Prop} {σ : Equiv.Perm V} : σ ∈ circ B ↔ IsCircuit σ ∧ ∀ x, B x (σ x) := by
  classical
  simp [circ]

/-- A single cycle on a set of even size carries a fixed-point-free involution along its arcs. -/
lemma matching_of_circuit {σ : Equiv.Perm V} (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) (he : Even (Fintype.card V)) :
    ∃ ρ : Equiv.Perm V, ∀ x, ρ (ρ x) = x ∧ (ρ x = σ x ∨ σ (ρ x) = x) := by
  classical
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hk : ∀ x, ∃ k : ℕ, (σ ^ k) a = x := fun x => by
    obtain ⟨k, -, hk⟩ := (h a x).exists_pow_eq'
    exact ⟨k, hk⟩
  choose k hk using hk
  have h2 : 2 ∣ Fintype.card V := he.two_dvd
  have step : ∀ x, k (σ x) % 2 = (k x + 1) % 2 := fun x => by
    have e : (σ ^ k (σ x)) a = (σ ^ (k x + 1)) a := by
      rw [hk, pow_succ', Equiv.Perm.mul_apply, hk]
    exact (circuit_pow_inj h h3 a e).of_dvd h2
  set f : V → V := fun x => if k x % 2 = 0 then σ x else σ.symm x with hf
  have inv : Function.Involutive f := fun x => by
    by_cases h0 : k x % 2 = 0
    · have e1 : f x = σ x := if_pos h0
      have e2 : k (σ x) % 2 ≠ 0 := by rw [step]; omega
      rw [e1]
      change (if k (σ x) % 2 = 0 then σ (σ x) else σ.symm (σ x)) = x
      rw [if_neg e2, σ.symm_apply_apply]
    · have e1 : f x = σ.symm x := if_neg h0
      have e2 : k (σ.symm x) % 2 = 0 := by
        have := step (σ.symm x)
        rw [σ.apply_symm_apply] at this
        omega
      rw [e1]
      change (if k (σ.symm x) % 2 = 0 then σ (σ.symm x) else σ.symm (σ.symm x)) = x
      rw [if_pos e2, σ.apply_symm_apply]
  refine ⟨inv.toPerm f, fun x => ⟨inv x, ?_⟩⟩
  change f x = σ x ∨ σ (f x) = x
  by_cases h0 : k x % 2 = 0
  · exact Or.inl (if_pos h0)
  · refine Or.inr ?_
    rw [show f x = σ.symm x from if_neg h0, σ.apply_symm_apply]

/-- Corollary 9: the boundaries of an almost regular graph close to a constant matrix are large. -/
lemma bdry_of_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] {d η : ℝ} (hd : 0 ≤ d) (hη : η ≤ 1 / 8)
    (hη0 : 0 ≤ η) (deg : ∀ v, |(G.degree v : ℝ) - d| ≤ η * d)
    (spec : ∀ f g : V → ℝ, |∑ i, ∑ k, ((if G.Adj i k then (1 : ℝ) else 0) - d / Fintype.card V) * f i * g k| ≤
      η * d * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2)))
    (S T : Finset V) (hST : S.card + T.card ≤ Fintype.card V) :
    d * (S.card + T.card) ≤ 4 * bdry (Jackson.ind G.Adj) S T := by
  classical
  set A : V → V → ℝ := Jackson.ind G.Adj with hA
  have Aif : ∀ x y, (if G.Adj x y then (1:ℝ) else 0) = A x y := fun x y => by
    simp only [hA, Jackson.ind]; split_ifs <;> rfl
  have row : ∀ x, ∑ y, A x y = G.degree x := fun x => by
    rw [sum_congr rfl fun y _ => (Aif x y).symm, sum_boole, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
  have Asymm : ∀ x y, A x y = A y x := fun x y => by
    rw [← Aif, ← Aif]; simp only [G.adj_comm]
  set e := ∑ x ∈ S, ∑ y ∈ T, A x y with he
  have eb : bdry A S T = (∑ x ∈ S, (G.degree x : ℝ)) + (∑ y ∈ T, (G.degree y : ℝ)) - 2 * e := by
    have h1 : ∀ x y, (if (x ∈ S ∧ y ∉ T) ∨ (x ∉ S ∧ y ∈ T) then A x y else 0) =
        (if x ∈ S then A x y else 0) + (if y ∈ T then A x y else 0)
          - 2 * (if x ∈ S then (if y ∈ T then A x y else 0) else 0) := fun x y => by
      by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ T <;> simp [h1, h2] <;> ring
    have a1 : ∑ x, ∑ y, (if x ∈ S then A x y else 0) = ∑ x ∈ S, (G.degree x : ℝ) := by
      rw [sum_congr rfl fun x _ => show (∑ y, if x ∈ S then A x y else 0) = if x ∈ S then (G.degree x : ℝ) else 0 by
        split_ifs; exacts [row x, sum_const_zero], sum_ite_mem, univ_inter]
    have a2 : ∑ x, ∑ y, (if y ∈ T then A x y else 0) = ∑ y ∈ T, (G.degree y : ℝ) := by
      rw [sum_comm, sum_congr rfl fun y _ => show (∑ x, if y ∈ T then A x y else 0) = if y ∈ T then (G.degree y : ℝ) else 0 by
        split_ifs
        · rw [sum_congr rfl fun x _ => Asymm x y, row]
        · exact sum_const_zero, sum_ite_mem, univ_inter]
    have a3 : ∑ x, ∑ y, (if x ∈ S then (if y ∈ T then A x y else 0) else 0) = e := by
      rw [sum_congr rfl fun x _ => show (∑ y, if x ∈ S then (if y ∈ T then A x y else 0) else 0) =
        if x ∈ S then ∑ y ∈ T, A x y else 0 by
          split_ifs
          · rw [sum_ite_mem, univ_inter]
          · exact sum_const_zero, sum_ite_mem, univ_inter]
    unfold bdry
    simp only [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [a1, a2, a3]
  set s : ℝ := (S.card : ℝ) with hs
  set t : ℝ := (T.card : ℝ) with ht
  set m : ℝ := (Fintype.card V : ℝ) with hm
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have t0 : 0 ≤ t := Nat.cast_nonneg _
  have stm : s + t ≤ m := by rw [hs, ht, hm]; exact_mod_cast hST
  have up : e ≤ d / m * (s * t) + η * d * (√s * √t) := by
    have h := spec (fun i => if i ∈ S then 1 else 0) (fun i => if i ∈ T then 1 else 0)
    have n1 : ∀ U : Finset V, ∑ i, (if i ∈ U then (1:ℝ) else 0) ^ 2 = U.card := fun U => by
      simp [ite_pow]
    have q : ∑ i, ∑ k, ((if G.Adj i k then (1 : ℝ) else 0) - d / m) * (if i ∈ S then 1 else 0) * (if k ∈ T then 1 else 0)
        = e - d / m * (s * t) := by
      have : ∀ i, ∑ k, ((if G.Adj i k then (1 : ℝ) else 0) - d / m) * (if i ∈ S then 1 else 0) * (if k ∈ T then 1 else 0)
          = if i ∈ S then ∑ k ∈ T, (A i k - d / m) else 0 := fun i => by
        split_ifs with h
        · simp only [mul_one, Aif, mul_ite, mul_zero]
          rw [sum_ite_mem, univ_inter]
        · simp
      rw [sum_congr rfl fun i _ => this i, sum_ite_mem, univ_inter]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← he, ← hs, ← ht]
      ring
    rw [n1, n1, ← hs, ← ht] at h
    rw [q] at h
    have := (le_abs_self _).trans h
    linarith
  have dl : ∀ U : Finset V, (1 - η) * d * U.card ≤ ∑ x ∈ U, (G.degree x : ℝ) := fun U => by
    have := card_nsmul_le_sum U (fun x => (G.degree x : ℝ)) ((1 - η) * d) fun x _ => by
      have := (abs_le.1 (deg x)).1; linarith
    rw [nsmul_eq_mul] at this; linarith
  have c1 : d / m * (s * t) ≤ d * (s + t) / 4 := by
    rcases (show (0:ℝ) ≤ m by positivity).eq_or_lt with h | h
    · rw [← h, div_zero, zero_mul]; positivity
    have : s * t ≤ m * (s + t) / 4 := by
      nlinarith [sq_nonneg (s - t), mul_le_mul_of_nonneg_right stm (add_nonneg s0 t0)]
    refine (mul_le_mul_of_nonneg_left this (div_nonneg hd h.le)).trans (le_of_eq ?_)
    field_simp
  have c2 : √s * √t ≤ (s + t) / 2 := by
    nlinarith [sq_nonneg (√s - √t), sq_sqrt s0, sq_sqrt t0]
  have c3 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hη0 hd)
  have c4 := mul_le_mul_of_nonneg_right hη (mul_nonneg hd (add_nonneg s0 t0))
  have d1 := dl S
  have d2 := dl T
  rw [← hs] at d1
  rw [← ht] at d2
  rw [eb]
  nlinarith

/-- Removing a vertex lowers a boundary by at most `|S| + |T|`. -/
lemma bdry_delete (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S T : Finset {x // x ≠ v}) :
    bdry (Jackson.ind G.Adj) (S.map (Function.Embedding.subtype _)) (T.map (Function.Embedding.subtype _)) ≤
      bdry (Jackson.ind fun x y : {x // x ≠ v} => G.Adj x.1 y.1) S T + (S.card + T.card) := by
  classical
  set S' := S.map (Function.Embedding.subtype fun x => x ≠ v) with hS
  set T' := T.map (Function.Embedding.subtype fun x => x ≠ v) with hT
  have mS : ∀ x : {x // x ≠ v}, x.1 ∈ S' ↔ x ∈ S := fun x => mem_map' (Function.Embedding.subtype fun x => x ≠ v)
  have mT : ∀ x : {x // x ≠ v}, x.1 ∈ T' ↔ x ∈ T := fun x => mem_map' (Function.Embedding.subtype fun x => x ≠ v)
  have vS : v ∉ S' := fun h => by
    obtain ⟨x, -, hx⟩ := mem_map.1 h
    exact x.2 hx
  have vT : v ∉ T' := fun h => by
    obtain ⟨x, -, hx⟩ := mem_map.1 h
    exact x.2 hx
  set F : V → V → ℝ := fun x y => if (x ∈ S' ∧ y ∉ T') ∨ (x ∉ S' ∧ y ∈ T') then Jackson.ind G.Adj x y else 0 with hF
  have F1 : ∀ x y, F x y ≤ 1 := fun x y => by
    simp only [hF, Jackson.ind]; split_ifs <;> norm_num
  have split : ∀ f : V → ℝ, ∑ x, f x = f v + ∑ x : {x // x ≠ v}, f x.1 := fun f =>
    Fintype.sum_eq_add_sum_subtype_ne f v
  have e1 : bdry (Jackson.ind G.Adj) S' T' = F v v + ∑ y : {x // x ≠ v}, F v y.1
      + (∑ x : {x // x ≠ v}, F x.1 v + ∑ x : {x // x ≠ v}, ∑ y : {x // x ≠ v}, F x.1 y.1) := by
    change ∑ x, ∑ y, F x y = _
    rw [split (fun x => ∑ y, F x y), split (F v), ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun x _ => split (F x.1))
  have e2 : ∑ x : {x // x ≠ v}, ∑ y : {x // x ≠ v}, F x.1 y.1 =
      bdry (Jackson.ind fun x y : {x // x ≠ v} => G.Adj x.1 y.1) S T := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [hF, mS, mT, Jackson.ind]
  have z : F v v = 0 := by simp [hF, vS, vT]
  have b1 : ∑ y : {x // x ≠ v}, F v y.1 ≤ T.card := by
    have : ∀ y : {x // x ≠ v}, F v y.1 ≤ if y ∈ T then 1 else 0 := fun y => by
      split_ifs with h
      · exact F1 _ _
      · simp [hF, vS, mT, h]
    refine (sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
    rw [sum_boole, filter_univ_mem]
  have b2 : ∑ x : {x // x ≠ v}, F x.1 v ≤ S.card := by
    have : ∀ x : {x // x ≠ v}, F x.1 v ≤ if x ∈ S then 1 else 0 := fun x => by
      split_ifs with h
      · exact F1 _ _
      · simp [hF, vT, mS, h]
    refine (sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
    rw [sum_boole, filter_univ_mem]
  rw [e1, e2, z]
  linarith

lemma circ_nonempty_of_le {Q : Type} [Fintype Q] [DecidableEq Q] {B : Q → Q → Prop} {x : ℝ} {k : ℕ} (hx : 0 < x)
    (h : x ^ k ≤ ((circ B).card : ℝ)) : (circ B).Nonempty := by
  rw [← card_pos]
  exact_mod_cast (pow_pos hx k).trans_le h

/-- An almost regular graph of odd order close to a constant matrix: Hamiltonian, groupable after the omission
of any vertex, with many Hamiltonian cycles. -/
theorem expander_hamiltonian : ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ), m₀ ≤ Fintype.card V → Odd (Fintype.card V) → (Fintype.card V : ℝ) ^ ((2 : ℝ) / 5) ≤ d →
    (∀ v, |(G.degree v : ℝ) - d| ≤ η * d) →
    (∀ f g : V → ℝ, |∑ i, ∑ k, ((if G.Adj i k then (1 : ℝ) else 0) - d / Fintype.card V) * f i * g k| ≤
      η * d * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2))) →
    G.IsHamiltonian ∧ (∀ v, ∃ ρ : Equiv.Perm V, ρ v = v ∧ ∀ k ≠ v, ρ (ρ k) = k ∧ G.Adj k (ρ k)) ∧
      ((1 - ε) * d / Real.exp 1) ^ Fintype.card V ≤ ((hamCycles G).ncard : ℝ) := by
  intro ε ε0
  set ε' := min ε (1 / 2) with hε'
  have e0 : 0 < ε' := lt_min ε0 (by norm_num)
  have e1 : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨η₁, h10, m₁, H1⟩ := many_circuits (ε' / 2) (by linarith) (by linarith)
  obtain ⟨η₂, h20, m₂, H2⟩ := many_circuits (1 / 2) (by norm_num) (by norm_num)
  set η := min η₁ (min (η₂ / 2) (1 / 16)) with hη
  have η0 : 0 < η := lt_min h10 (lt_min (by linarith) (by norm_num))
  have η1 : η ≤ η₁ := min_le_left _ _
  have η2 : η ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have ev : ∀ᶠ m : ℕ in atTop, m₁ ≤ m ∧ m₂ + 1 ≤ m ∧ 3 ≤ m - 1 ∧ 2 / ε' ≤ (m:ℝ) ∧
      max 12 (2 / η₂) ≤ (m:ℝ) ^ ((2:ℝ) / 5) := by
    refine (eventually_ge_atTop m₁).and ((eventually_ge_atTop (m₂ + 1)).and ?_)
    refine ((eventually_ge_atTop 4).mono fun m h => by omega).and ?_
    refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ?_
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ev
  refine ⟨η, η0, m₀, fun V _ _ G _ d hm hodd hd deg spec => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hm₀ _ hm
  have d12 : 12 ≤ d := (le_max_left _ _).trans (c5.trans hd)
  have d2 : 2 / η₂ ≤ d := (le_max_right _ _).trans (c5.trans hd)
  have d0 : 0 < d := by linarith
  have h3 : 3 ≤ Fintype.card V := by omega
  have bd := bdry_of_spectrum G d0.le (by linarith : η ≤ 1 / 8) η0.le deg spec
  have degA : ∀ x, (univ.filter fun y => G.Adj x y).card = G.degree x := fun x => by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have degB : ∀ y, (univ.filter fun x => G.Adj x y).card = G.degree y := fun y => by
    rw [← degA]; exact congrArg card (filter_congr fun x _ => G.adj_comm x y)
  have deg1 : ∀ x, |(G.degree x : ℝ) - d| ≤ η₁ * d := fun x =>
    (deg x).trans (mul_le_mul_of_nonneg_right η1 d0.le)
  have big := H1 V G.Adj d c1 hd (fun x => G.irrefl) (fun x => by rw [degA]; exact deg1 x)
    (fun y => by rw [degB]; exact deg1 y) (fun S T hST => by
      have := bd S T hST
      have b0 : 0 ≤ d * ((S.card : ℝ) + T.card) := mul_nonneg d0.le (by positivity)
      linarith)
  have base : 0 < (1 - ε' / 2) * d / exp 1 := div_pos (mul_pos (by linarith) d0) (exp_pos _)
  obtain ⟨σ, hσ⟩ := circ_nonempty_of_le base big
  have hσ' := mem_circ.1 hσ
  refine ⟨?_, fun v => ?_, ?_⟩
  · intro _
    obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨p, hp, -⟩ := exists_isHamiltonianCycle hσ'.1 hσ'.2 h3 a
    exact ⟨a, p, hp⟩
  · have card' : Fintype.card {x // x ≠ v} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have deg' : ∀ x : {x // x ≠ v}, |((univ.filter fun y : {x // x ≠ v} => G.Adj x.1 y.1).card : ℝ) - d| ≤ η₂ * d := by
      intro x
      have e : (univ.filter fun y : {x // x ≠ v} => G.Adj x.1 y.1).card = ((G.neighborFinset x.1).erase v).card := by
        have : (univ.filter fun y : {x // x ≠ v} => G.Adj x.1 y.1) = (G.neighborFinset x.1).subtype fun y => y ≠ v := by
          ext y
          rw [mem_filter, mem_subtype, G.mem_neighborFinset]
          simp
        rw [this, card_subtype, filter_ne']
      have l1 := card_erase_le (s := G.neighborFinset x.1) (a := v)
      have l2 := pred_card_le_card_erase (s := G.neighborFinset x.1) (a := v)
      rw [G.card_neighborFinset_eq_degree] at l1 l2
      rw [e]
      have u1 : ((((G.neighborFinset x.1).erase v).card : ℕ) : ℝ) ≤ G.degree x.1 := by exact_mod_cast l1
      have u2 : (G.degree x.1 : ℝ) ≤ (((G.neighborFinset x.1).erase v).card : ℝ) + 1 := by
        exact_mod_cast (show G.degree x.1 ≤ ((G.neighborFinset x.1).erase v).card + 1 by omega)
      have a := abs_le.1 (deg x.1)
      have b := mul_le_mul_of_nonneg_right η2 d0.le
      rw [div_le_iff₀ h20] at d2
      rw [abs_le]
      constructor <;> linarith [a.1, a.2]
    have small := H2 {x // x ≠ v} (fun x y => G.Adj x.1 y.1) d (by rw [card']; omega)
      (le_trans (by
        rw [card']
        exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) (by norm_num)) hd)
      (fun x => G.irrefl) (fun x => by convert deg' x)
      (fun y => by
        have : (univ.filter fun x : {x // x ≠ v} => G.Adj x.1 y.1) = univ.filter fun x : {x // x ≠ v} => G.Adj y.1 x.1 :=
          filter_congr fun x _ => G.adj_comm _ _
        rw [this]; convert deg' y)
      (fun S T hST => by
        have h1 := bd (S.map (Function.Embedding.subtype _)) (T.map (Function.Embedding.subtype _)) (by
          rw [card_map, card_map]; omega)
        rw [card_map, card_map] at h1
        have h2 := bdry_delete G v S T
        have s0 : (0:ℝ) ≤ (S.card : ℝ) + T.card := by positivity
        have h3 := mul_le_mul_of_nonneg_right d12 s0
        linarith)
    have base' : 0 < (1 - 1 / 2) * d / exp 1 := div_pos (mul_pos (by norm_num) d0) (exp_pos _)
    obtain ⟨τ, hτ⟩ := circ_nonempty_of_le base' small
    have hτ' := mem_circ.1 hτ
    obtain ⟨ρ, hρ⟩ := matching_of_circuit hτ'.1 (by rw [card']; exact c3) (by
      rw [card']; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩)
    have ev' : ∀ k (hk : k ≠ v), Equiv.Perm.ofSubtype ρ k = (ρ ⟨k, hk⟩).1 := fun k hk =>
      Equiv.Perm.ofSubtype_apply_of_mem ρ hk
    refine ⟨Equiv.Perm.ofSubtype ρ, Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp), fun k hk => ?_⟩
    have r := hρ ⟨k, hk⟩
    refine ⟨?_, ?_⟩
    · rw [ev' k hk, ev' _ (ρ ⟨k, hk⟩).2, Subtype.coe_eta, r.1]
    · rw [ev' k hk]
      rcases r.2 with h | h
      · rw [h]; exact hτ'.2 ⟨k, hk⟩
      · have := hτ'.2 (ρ ⟨k, hk⟩)
        rw [h] at this
        exact this.symm
  · have sub1 : circ G.Adj ⊆ hamCircuits (walkW G.Adj 1) := fun τ hτ => by
      have h := mem_circ.1 hτ
      refine mem_hamCircuits.2 ⟨h.1, fun x => ?_⟩
      simp [walkW, h.2 x]
    have two := (card_le_card sub1).trans (card_hamCircuits_le_two_mul (G := G) (d := 1) h3)
    have twoR : ((circ G.Adj).card : ℝ) ≤ 2 * ((hamCycles G).ncard : ℝ) := by exact_mod_cast two
    have mono : ((1 - ε) * d / exp 1) ^ Fintype.card V ≤ ((1 - ε') * d / exp 1) ^ Fintype.card V := by
      refine hodd.pow_le_pow.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ d0.le) (exp_pos _).le)
      have := min_le_left ε (1 / 2)
      linarith
    refine mono.trans ?_
    set m := Fintype.card V with hmd
    set y := (1 - ε') * d / exp 1 with hy
    have y0 : 0 ≤ y := div_nonneg (mul_nonneg (by linarith) d0.le) (exp_pos _).le
    have gap : (1 + ε' / 2) * y ≤ (1 - ε' / 2) * d / exp 1 := by
      rw [hy, ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) d0.le) (exp_pos _).le
    have two' : (2:ℝ) ≤ (1 + ε' / 2) ^ m := by
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ ε' / 2 by linarith) m
      rw [div_le_iff₀ e0] at c4
      nlinarith
    have : 2 * y ^ m ≤ ((circ G.Adj).card : ℝ) := by
      refine le_trans ?_ big
      refine (mul_le_mul_of_nonneg_right two' (pow_nonneg y0 m)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) y0) gap m
    linarith

end CircularSchedules.Sparse
