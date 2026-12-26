module

public import DiscrepancyKN.Remove
public import DiscrepancyKN.Statement
public import Sequential.Main

/-!
# The sequential process, the spread of the rounds and the transfer to uniform one-factorizations
-/

@[expose] public section

namespace DiscrepancyKN

open Finset Equiv Discrepancy Sequential OneFactorizations Filter
open scoped Classical Topology

variable {N k T : ℕ}

/-- The graph which remains for the next round. -/
def host (σ : Fin k → Perm (Fin N)) : Fin N → Fin N → Prop := (rem σ).Adj

noncomputable instance (σ : Fin k → Perm (Fin N)) : DecidableRel (host σ) := fun _ _ => Classical.propDecidable _

theorem host_iff {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) (u v : Fin N) :
    host σ u v ↔ u ≠ v ∧ ∀ i, σ i u ≠ v := rem_adj hσ u v

theorem non_nbrs {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) (a : Fin N) :
    (univ.filter fun b => b ≠ a ∧ ¬host σ a b) = univ.image fun i => σ i a := by
  ext b
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨-, ba, h⟩
    rw [host_iff hσ] at h
    by_contra c
    exact h ⟨ba.symm, fun i e => c ⟨i, mem_univ _, e⟩⟩
  · rintro ⟨i, -, rfl⟩
    refine ⟨mem_univ _, (hσ.1 i).1 a, fun h => ?_⟩
    rw [host_iff hσ] at h
    exact h.2 i rfl

theorem regHost {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) : Reg (host σ) k := by
  intro a
  rw [non_nbrs hσ, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j e
  by_contra ne
  exact hσ.2 ne a e

theorem graphHost {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) : Graph (host σ) k where
  symm _ _ h := SimpleGraph.Adj.symm h
  loop a h := (rem σ).irrefl h
  deg a := (regHost hσ a).le

theorem pms_host (σ : Fin k → Perm (Fin N)) :
    pms (host σ) univ = (OneFactorizations.matchings N).filter fun s => ∀ v, (rem σ).Adj v (s v) := by
  ext τ
  rw [mem_pms, mem_filter]
  unfold OneFactorizations.matchings
  rw [mem_filter]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⟨mem_univ _, fun v => ?_, fun v => (h v (mem_univ _)).2.1⟩, fun v => (h v (mem_univ _)).2.2⟩
    exact ((rem σ).ne_of_adj (h v (mem_univ _)).2.2).symm
  · rintro ⟨⟨-, m⟩, h⟩
    exact ⟨fun v hv => absurd (mem_univ v) hv, fun v _ => ⟨mem_univ _, m.2 v, h v⟩⟩

theorem step (σ : Fin k → Perm (Fin N)) (f : Perm (Fin N) → ℝ) :
    ∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) * f x = qW σ * av (host σ) univ f := by
  have z : Z (rem σ) = (pms (host σ) univ).card := by
    rw [pms_host]; unfold Z; congr
  have e : ∀ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) * f x =
      if x ∈ pms (host σ) univ then qW σ * (Z (rem σ) : ℝ)⁻¹ * f x else 0 := by
    intro x
    have m : (x ∈ (OneFactorizations.matchings N).filter fun s => ∀ v, (rem σ).Adj v (s v)) ↔
        x ∈ pms (host σ) univ := by
      rw [pms_host]
    rw [qW_snoc, if_congr m rfl rfl]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => e x, sum_ite_mem, univ_inter, ← mul_sum, z]
  unfold av
  ring

/-- The first `j` rounds. -/
def pref (σ : Fin T → Perm (Fin N)) (j : Fin T) : Fin j → Perm (Fin N) := fun i => σ (Fin.castLE j.isLt.le i)

theorem tower (M : ∀ j : ℕ, (Fin j → Perm (Fin N)) → Perm (Fin N) → ℝ) (M0 : ∀ j σ x, 0 ≤ M j σ x) (c : ℕ → ℝ)
    (c0 : ∀ j, 0 ≤ c j) : ∀ T : ℕ,
    (∀ j < T, ∀ σ : Fin j → Perm (Fin N), IsPartial σ → av (host σ) univ (M j σ) ≤ c j) →
    ∑ σ : Fin T → Perm (Fin N), qW σ * ∏ j : Fin T, M j (pref σ j) (σ j) ≤ ∏ j ∈ range T, c j := by
  intro T
  induction T with
  | zero =>
    intro _
    rw [Fintype.sum_unique, prod_range_zero, Fin.prod_univ_zero, mul_one]
    have := sum_qW_le (N := N) 0
    rwa [Fintype.sum_unique] at this
  | succ T ih =>
    intro h
    have key : ∀ (σ : Fin T → Perm (Fin N)) (x : Perm (Fin N)),
        (∏ j : Fin (T + 1), M j (pref (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) j)
          (Fin.snoc (α := fun _ => Perm (Fin N)) σ x j)) = (∏ j : Fin T, M j (pref σ j) (σ j)) * M T σ x := by
      intro σ x
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine prod_congr rfl fun j _ => ?_
        rw [Fin.snoc_castSucc]
        have p : pref (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) j.castSucc = pref σ j := by
          funext i
          have e : Fin.castLE (Fin.castSucc j).isLt.le i = Fin.castSucc (Fin.castLE j.isLt.le i) := Fin.ext rfl
          show Fin.snoc (α := fun _ => Perm (Fin N)) σ x (Fin.castLE (Fin.castSucc j).isLt.le i) = _
          rw [e, Fin.snoc_castSucc]
          rfl
        exact congrArg (fun q => M j q (σ j)) p
      · rw [Fin.snoc_last]
        have p : pref (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) (Fin.last T) = σ := by
          funext i
          have e : Fin.castLE (Fin.last T).isLt.le i = Fin.castSucc (show Fin T from i) := Fin.ext rfl
          show Fin.snoc (α := fun _ => Perm (Fin N)) σ x (Fin.castLE (Fin.last T).isLt.le i) = _
          rw [e, Fin.snoc_castSucc]
        exact congrArg (fun q => M T q x) p
    rw [sum_snoc, prod_range_succ]
    have inner : ∀ σ : Fin T → Perm (Fin N),
        (∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) *
          ∏ j : Fin (T + 1), M j (pref (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) j)
            (Fin.snoc (α := fun _ => Perm (Fin N)) σ x j)) ≤
          (qW σ * ∏ j : Fin T, M j (pref σ j) (σ j)) * c T := by
      intro σ
      have e : (∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) *
          ∏ j : Fin (T + 1), M j (pref (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) j)
            (Fin.snoc (α := fun _ => Perm (Fin N)) σ x j)) =
          (∏ j : Fin T, M j (pref σ j) (σ j)) * (qW σ * av (host σ) univ (M T σ)) := by
        rw [← step σ (M T σ), mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [key]; ring
      rw [e]
      have p0 : 0 ≤ ∏ j : Fin T, M j (pref σ j) (σ j) := prod_nonneg fun _ _ => M0 _ _ _
      by_cases hσ : IsPartial σ
      swap
      · rw [show qW σ = 0 by unfold qW; rw [if_neg hσ]]
        simp
      have := mul_le_mul_of_nonneg_left (h T (by omega) σ hσ) (mul_nonneg p0 (qW_nonneg σ))
      linarith
    refine (sum_le_sum fun σ _ => inner σ).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ih fun j hj => h j (by omega)) (c0 T)

theorem sum_qW_eq (hN : 1000 ≤ N) (even : Even N) : ∀ T : ℕ, 1000 * T ≤ N → ∑ σ : Fin T → Perm (Fin N), qW σ = 1 := by
  intro T
  induction T with
  | zero =>
    intro _
    rw [Fintype.sum_unique]
    unfold qW
    rw [if_pos, Fin.prod_univ_zero]
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ T ih =>
    intro h
    rw [sum_snoc, ← ih (by omega)]
    refine sum_congr rfl fun σ _ => ?_
    have s := step σ (fun _ => 1)
    simp only [mul_one] at s
    rw [s]
    by_cases hσ : IsPartial σ
    swap
    · rw [show qW σ = 0 by unfold qW; rw [if_neg hσ], zero_mul]
    have c : (univ : Finset (Fin N)).card = N := by rw [card_univ, Fintype.card_fin]
    have p := pms_pos (graphHost hσ) (A := univ) (c.symm ▸ even) hN (by omega) (by rw [c]; omega)
    unfold av
    rw [sum_const, nsmul_eq_mul, mul_one, div_self p.ne', mul_one]

/-! ## Spread -/

theorem spread_round {G : Fin N → Fin N → Prop} [DecidableRel G] {d : ℕ} (D : Graph G d) (hN : 1000 ≤ N)
    (hd : 1000 * d ≤ N) : ∀ (n : ℕ) (S : Finset (Fin N × Fin N)) (A : Finset (Fin N)), S.card = n → Even A.card →
    N + 6 * n ≤ 3 * A.card → (∀ p ∈ S, p.1 ≠ p.2) → (∀ p ∈ S, ∀ q ∈ S, s(p.1, p.2) = s(q.1, q.2) → p = q) →
    av G A (fun σ => if ∀ p ∈ S, σ p.1 = p.2 then 1 else 0) ≤ (4 / N : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro S A _ _ _ _ _
    rw [pow_zero]
    unfold av
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun σ _ => by split_ifs <;> simp
  | succ n ih =>
    intro S A hS even size ne inj
    have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    by_cases none : ∀ σ ∈ pms G A, ¬∀ p ∈ S, σ p.1 = p.2
    · unfold av
      rw [sum_eq_zero fun σ hσ => if_neg (none σ hσ), zero_div]
      positivity
    push Not at none
    obtain ⟨τ, hτ, hτS⟩ := none
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < S.card by omega)
    obtain ⟨a, b⟩ := r
    have ab : a ≠ b := ne _ hr
    have e : τ a = b := hτS _ hr
    have aA : a ∈ A := by
      by_contra c
      exact ab (((mem_pms.1 hτ).1 a c).symm.trans e)
    obtain ⟨bA', -, g'⟩ := (mem_pms.1 hτ).2 a aA
    have bA : b ∈ A := e ▸ bA'
    have g : G a b := e ▸ g'
    set S' := S.erase (a, b) with hS'
    have cS : S'.card = n := by rw [hS', card_erase_of_mem hr]; omega
    have in' : ∀ p ∈ S', p.1 ∈ (A.erase a).erase b ∧ p.2 ∈ (A.erase a).erase b := by
      intro p hp
      obtain ⟨pr, pS⟩ := mem_erase.1 hp
      have ep : τ p.1 = p.2 := hτS p pS
      have ep' : τ p.2 = p.1 := by rw [← ep, invol hτ]
      have eb : τ b = a := by rw [← e, invol hτ]
      have n1 : p.1 ≠ a := by
        intro q
        have q2 : p.2 = b := by rw [← ep, q, e]
        exact pr (Prod.ext q q2)
      have n2 : p.1 ≠ b := by
        intro q
        have q2 : p.2 = a := by rw [← ep, q, eb]
        refine pr (inj p pS (a, b) hr ?_)
        rw [q, q2]; exact Sym2.eq_swap
      have m1 : p.2 ≠ a := fun q => n2 (by rw [← ep', q, e])
      have m2 : p.2 ≠ b := fun q => n1 (by rw [← ep', q, eb])
      have p1A : p.1 ∈ A := by
        by_contra c
        exact ne p pS (((mem_pms.1 hτ).1 _ c).symm.trans ep)
      have p2A : p.2 ∈ A := ep ▸ ((mem_pms.1 hτ).2 _ p1A).1
      exact ⟨(two _ _ _ _).2 ⟨n2, n1, p1A⟩, (two _ _ _ _).2 ⟨m2, m1, p2A⟩⟩
    have c2 := card_two aA bA ab
    have even' : Even ((A.erase a).erase b).card := by
      obtain ⟨p, hp⟩ := even; exact ⟨p - 1, by omega⟩
    have s3 : N ≤ 3 * A.card := by omega
    have IH := ih S' ((A.erase a).erase b) cS even' (by omega) (fun p hp => ne p (mem_of_mem_erase hp))
      (fun p hp q hq => inj p (mem_of_mem_erase hp) q (mem_of_mem_erase hq))
    have W0 : (0 : ℝ) < (pms G ((A.erase a).erase b)).card := pms_pos D even' hN hd (by omega)
    have T0 := pms_pos D even hN hd s3
    have red : ∑ σ ∈ pms G A, (if ∀ p ∈ S, σ p.1 = p.2 then (1 : ℝ) else 0) =
        ∑ σ ∈ pms G ((A.erase a).erase b), if ∀ p ∈ S', σ p.1 = p.2 then (1 : ℝ) else 0 := by
      rw [← sum_remove aA bA g D (fun σ => if ∀ p ∈ S', σ p.1 = p.2 then (1 : ℝ) else 0) (fun σ τ h => by
        have : (∀ p ∈ S', σ p.1 = p.2) ↔ ∀ p ∈ S', τ p.1 = p.2 :=
          forall₂_congr fun p hp => by rw [h _ (in' p hp).1]
        simp only [this])]
      unfold fib
      rw [sum_filter]
      refine sum_congr rfl fun σ _ => ?_
      have : (∀ p ∈ S, σ p.1 = p.2) ↔ σ a = b ∧ ∀ p ∈ S', σ p.1 = p.2 := by
        constructor
        · exact fun h => ⟨h _ hr, fun p hp => h p (mem_of_mem_erase hp)⟩
        · rintro ⟨h1, h2⟩ p hp
          by_cases q : p = (a, b)
          · rw [q]; exact h1
          · exact h2 p (mem_erase.2 ⟨q, hp⟩)
      rw [if_congr this rfl rfl, ite_and]
    have le := card_fib_le D aA bA g hN hd s3
    rw [card_remove aA bA g D] at le
    unfold av at IH ⊢
    rw [red]
    rw [div_le_iff₀ W0] at IH
    rw [div_le_iff₀ T0, pow_succ]
    refine IH.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left le (by positivity)

/-! ## Transfer -/

theorem sum_uniform (hT : T ≤ N - 1) (P : (Fin T → Perm (Fin N)) → Prop) :
    ∑ σ : Fin T → Perm (Fin N), (if P σ then uniformLaw N T σ else 0) =
      prob N (fun F => P fun i => F (Fin.castLE hT i)) := by
  have each : ∀ σ : Fin T → Perm (Fin N), uniformLaw N T σ =
      (((factorizations N).filter fun F => (fun i => F (Fin.castLE hT i)) = σ).card : ℝ) / (factorizations N).card := by
    intro σ
    unfold uniformLaw
    have a : ∀ F : Fin (N - 1) → Perm (Fin N),
        (∀ i : Fin T, ∃ j : Fin (N - 1), (j : ℕ) = i ∧ F j = σ i) ↔ (fun i => F (Fin.castLE hT i)) = σ := by
      intro F
      constructor
      · intro h
        funext i
        obtain ⟨j, hj, e⟩ := h i
        have : j = Fin.castLE hT i := Fin.ext (by simpa using hj)
        rw [← this, e]
      · intro h i
        exact ⟨Fin.castLE hT i, rfl, congrFun h i⟩
    congr 2
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      unfold factorizations
      rw [filter_filter]
      congr 1
      exact filter_congr fun F _ => and_congr_right fun _ => a F
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      unfold factorizations
      congr
  unfold prob
  rw [← sum_filter, sum_congr rfl fun σ _ => each σ, ← sum_div, ← Nat.cast_sum]
  congr 2
  rw [card_eq_sum_card_fiberwise (s := (factorizations N).filter fun F => P fun i => F (Fin.castLE hT i))
    (f := fun F i => F (Fin.castLE hT i)) (t := univ.filter P)
    (fun F h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩)]
  refine sum_congr rfl fun σ hσ => ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun F _ => ⟨fun h => ⟨h ▸ (mem_filter.1 hσ).2, h⟩, fun h => h.2⟩

/-- Events of the first rounds: uniform factorizations against the sequential process. -/
theorem transfer (hT : T ≤ N - 1) (P : (Fin T → Perm (Fin N)) → Prop) :
    prob N (fun F => P fun i => F (Fin.castLE hT i)) ≤
      (∑ σ : Fin T → Perm (Fin N), if P σ then qW σ else 0) + 2 * tvDist N T := by
  rw [← sum_uniform hT P]
  unfold tvDist
  have e : (2 : ℝ) * ((1 / 2) * ∑ σ : Fin T → Perm (Fin N), |uniformLaw N T σ - seqLaw N T σ|) =
      ∑ σ : Fin T → Perm (Fin N), |uniformLaw N T σ - seqLaw N T σ| := by ring
  rw [e, ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [← seqLaw_eq]
  split_ifs
  · have := le_abs_self (uniformLaw N T σ - seqLaw N T σ); linarith
  · rw [zero_add]; exact abs_nonneg _

/-- There are one-factorizations for large even `N`. -/
theorem eventually_nonempty : ∀ᶠ n : ℕ in atTop, (factorizations (2 * n)).Nonempty := by
  obtain ⟨n₀, h⟩ := Sequential.theoremTVLinear (1 / 1000) (by norm_num) (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (max n₀ 1000)] with n hn
  have n1 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  by_contra c
  set T := 2 * n / 1000 with hT
  have T1 : 1000 * T ≤ 2 * n := Nat.mul_div_le _ _
  have t := h n (le_trans (le_max_left _ _) hn) T (by
    have : (1000 : ℝ) * T ≤ (2 * n : ℕ) := by exact_mod_cast T1
    push_cast at this ⊢; linarith)
  have z : ∀ σ : Fin T → Perm (Fin (2 * n)), uniformLaw (2 * n) T σ = 0 := by
    intro σ
    unfold uniformLaw
    have : Nat.card {F : Fin (2 * n - 1) → Perm (Fin (2 * n)) // Sequential.IsOneFactorization F} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      exact ⟨fun F => c ⟨F.1, mem_filter.2 ⟨mem_univ _, F.2⟩⟩⟩
    rw [this, Nat.cast_zero, div_zero]
  have one := sum_qW_eq (N := 2 * n) (by omega) (even_two_mul n) T T1
  unfold tvDist at t
  have e : ∑ σ : Fin T → Perm (Fin (2 * n)), |uniformLaw (2 * n) T σ - seqLaw (2 * n) T σ| = 1 := by
    rw [← one]
    refine sum_congr rfl fun σ _ => ?_
    rw [z, zero_sub, abs_neg, seqLaw_eq, abs_of_nonneg (qW_nonneg σ)]
  rw [e] at t
  norm_num at t

/-- The rounds are exchangeable. -/
theorem card_perm (ρ : Perm (Fin (N - 1))) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) :
    ((factorizations N).filter fun F => P (F ∘ ρ)).card = ((factorizations N).filter P).card := by
  have mem : ∀ (π : Perm (Fin (N - 1))) (F : Fin (N - 1) → Perm (Fin N)),
      F ∈ factorizations N → F ∘ π ∈ factorizations N := by
    intro π F hF
    unfold factorizations at hF ⊢
    rw [mem_filter] at hF ⊢
    obtain ⟨-, m, u⟩ := hF
    refine ⟨mem_univ _, fun i => m _, fun a b ab => ?_⟩
    obtain ⟨i, hi, un⟩ := u a b ab
    refine ⟨π.symm i, by simpa using hi, fun j hj => ?_⟩
    have := un (π j) hj
    rw [← this, symm_apply_apply]
  have back : ∀ (π : Perm (Fin (N - 1))) (F : Fin (N - 1) → Perm (Fin N)), (F ∘ π) ∘ π.symm = F := by
    intro π F; funext i; simp
  refine card_bij' (fun F _ => F ∘ ρ) (fun F _ => F ∘ ρ.symm) (fun F h => ?_) (fun F h => ?_)
    (fun F _ => back ρ F) (fun F _ => by simpa using back ρ.symm F)
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem ρ F h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨mem ρ.symm F h1, ?_⟩
    have e : (F ∘ ρ.symm) ∘ ρ = F := by simpa using back ρ.symm F
    rwa [e]

end DiscrepancyKN
