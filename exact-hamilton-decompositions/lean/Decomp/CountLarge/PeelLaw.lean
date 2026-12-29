module

public import Decomp.CountLarge.Law
public import Decomp.CountLarge.Factor
public import Decomp.Count.Numbers
public import Decomp.Large.Tier

@[expose] public section

/-!
# The law of the removals in a group

`half_law`: for a graph `S` of polynomial degree `2 t` close to the host, a law on the sequences of `t - ⌊t / 2⌋` disjoint Hamilton circuits of `S`; the mean of the
rest is proportional to `S` and the entropy is at least `N (prof (2 t) - prof (2 ⌊t / 2⌋)) - ε N t`. The circuits are drawn one after the other, with the exact
marginals of the realization theorem; the entropy is computed with the chain rule.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Filter Topology Realization Realization.Slicing Decomp Decomp.Count Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Large

noncomputable section

section Rest

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type}

/-- The graph without the edges of the circuits. -/
def rest (S : SimpleGraph V) (ω : ι → Equiv.Perm V) : SimpleGraph V where
  Adj x y := S.Adj x y ∧ ¬ ∃ i, (cycleGraph (ω i)).Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨i, hi⟩ => h.2 ⟨i, hi.symm⟩⟩⟩
  loopless := ⟨fun x h => S.loopless.irrefl x h.1⟩

/-- Disjoint Hamilton circuits of `S`. -/
structure IsPeel (S : SimpleGraph V) (ω : ι → Equiv.Perm V) : Prop where
  circuit : ∀ i, Decomp.IsCircuit (ω i)
  le : ∀ i, cycleGraph (ω i) ≤ S
  disj : ∀ i j x y, (cycleGraph (ω i)).Adj x y → (cycleGraph (ω j)).Adj x y → i = j

lemma rest_le (S : SimpleGraph V) (ω : ι → Equiv.Perm V) : rest S ω ≤ S := fun _ _ h => h.1

lemma rest_cons {j : ℕ} (S : SimpleGraph V) (σ : Equiv.Perm V) (τ : Fin j → Equiv.Perm V) :
    rest S (Fin.cons σ τ : Fin (j + 1) → Equiv.Perm V) = rest (S \ cycleGraph σ) τ := by
  ext x y
  change (S.Adj x y ∧ ¬ ∃ i, _) ↔ (S \ cycleGraph σ).Adj x y ∧ ¬ ∃ i, _
  rw [Fin.exists_fin_succ, SimpleGraph.sdiff_adj]
  simp only [Fin.cons_zero, Fin.cons_succ]
  tauto

lemma IsPeel.cons {j : ℕ} {S : SimpleGraph V} {σ : Equiv.Perm V} {τ : Fin j → Equiv.Perm V} (h1 : Decomp.IsCircuit σ) (h2 : cycleGraph σ ≤ S)
    (h : IsPeel (S \ cycleGraph σ) τ) : IsPeel S (Fin.cons σ τ : Fin (j + 1) → Equiv.Perm V) := by
  refine ⟨Fin.cases h1 h.circuit, Fin.cases h2 fun i => (h.le i).trans sdiff_le, fun i i' x y => ?_⟩
  induction i using Fin.cases <;> induction i' using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · exact fun _ _ => trivial
  · exact fun a b => absurd a (h.le _ b).2
  · exact fun a b => absurd b (h.le _ a).2
  · exact fun a b => congrArg _ (h.disj _ _ x y a b)

/-- The rest is regular. -/
lemma IsPeel.regular [Fintype ι] {S : SimpleGraph V} {ω : ι → Equiv.Perm V} (h : IsPeel S ω) (h3 : 3 ≤ Nat.card V) {q : ℕ} (hS : IsRegular S (2 * (q + Fintype.card ι))) :
    IsRegular (rest S ω) (2 * q) := by
  classical
  intro x
  have two := fun i => (isHamiltonCycle_cycleGraph (h.circuit i) h3).two_neighbours
  have h1 := un_regular (F := fun i => cycleGraph (ω i)) h.disj (r := fun _ => 2) two univ x
  rw [sum_const, card_univ, smul_eq_mul] at h1
  have e : S.neighborSet x = (rest S ω).neighborSet x ∪ (un (fun i => cycleGraph (ω i)) univ).neighborSet x := by
    ext y
    constructor
    · intro hy
      by_cases c : ∃ i, (cycleGraph (ω i)).Adj x y
      · obtain ⟨i, hi⟩ := c; exact .inr ⟨i, mem_univ _, hi⟩
      · exact .inl ⟨hy, c⟩
    · rintro (hy | ⟨i, -, hi⟩)
      exacts [hy.1, h.le i hi]
  have h2 := hS x
  have dis : Disjoint ((rest S ω).neighborSet x) ((un (fun i => cycleGraph (ω i)) univ).neighborSet x) := Set.disjoint_left.2 fun y hy hy' => by
    obtain ⟨i, -, hi⟩ := hy'
    exact hy.2 ⟨i, hi⟩
  rw [e, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), h1] at h2
  omega

lemma sum_cons {α : Type} [Fintype α] {j : ℕ} (f : (Fin (j + 1) → α) → ℝ) : ∑ ω, f ω = ∑ σ, ∑ τ : Fin j → α, f (Fin.cons σ τ) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (j + 1) => α).sum_comp]; rfl

end Rest

/-- A law on the sequences of `k` disjoint circuits of a `2 (q + k)`-regular graph. -/
structure SeqLaw {V : Type} [Fintype V] [DecidableEq V] (S : SimpleGraph V) (q k : ℕ) (ε : ℝ) (p : (Fin k → Equiv.Perm V) → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1
  supp : ∀ ω, p ω ≠ 0 → IsPeel S ω
  mean : ∀ x y, ∑ ω, p ω * ones (rest S ω).Adj x y = q / (q + k : ℕ) * ones S.Adj x y
  ent : Nat.card V * (prof (2 * (q + k) : ℕ) - prof (2 * q : ℕ)) - ε * (Nat.card V * k) ≤ ∑ ω, Real.negMulLog (p ω)

/-- **The law of the removals.** -/
theorem peel_law (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ δ : ℝ, 0 < δ ∧ ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u₀ q k : ℕ), 3 ≤ Nat.card V → Shape G I J →
      IsSector a B D F nn n (hostBlk G u₀ I J) → u₀ = 2 * (q + k) → 0 < q → (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ 2 * q → ∃ p, SeqLaw G q k ε p := by
  obtain ⟨C₁, hC₁, h0⟩ := host_law (a / 2) (B + 1) D F (by linarith) (by linarith) hD hF
  set C := 2 * C₁ with hCd
  have hC : 1 ≤ C := by linarith
  set δ := peelDelta a C with hδ
  have δ1 : δ ≤ a / 2 := min_le_left _ _
  have δ2 : 2 * C * δ ≤ 1 := peelDelta_mul hC
  refine ⟨δ, peelDelta_pos ha hC, fun nn ε hε => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn ε hε
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (nn 0)).and (ev_ge (4 * C) (show 0 < a / 2 by linarith))))
  refine ⟨max n₁ n₂, fun n hn V _ _ _ G I J u₀ q k h3 hS hY hu hq hlow => ?_⟩
  obtain ⟨n1, hnn, hbig⟩ := h2 n ((le_max_right _ _).trans hn)
  have hu0 : 0 < u₀ := by omega
  have hI : Nonempty I := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases hS.mem x with h | h
    · exact ⟨⟨x, h⟩⟩
    · have : 0 < Fintype.card I := by rw [← hY.card_eq]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
      exact Fintype.card_pos_iff.1 this
  have E0 : ∀ (R : SimpleGraph V) (u : ℕ) f, 0 ≤ En (hostBlk R u I J) f := fun R u f =>
    En_nonneg (fun x y => div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg u)) f
  have key : ∀ j ≤ k, ∀ R ≤ G, Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) (2 * (q + j)) → ∃ p, SeqLaw R q j ε p := by
    intro j
    induction j with
    | zero =>
      intro _ R hR hK
      have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hr : ∀ ω : Fin 0 → Equiv.Perm V, rest R ω = R := fun ω => by
        ext x y; exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨i, _⟩ => i.elim0⟩⟩
      refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun ω _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun x y => ?_, ?_⟩
      · simp only [hr, one_mul, sum_const, card_univ, Fintype.card_unique, one_smul, add_zero, div_self q0]
      · simp
    | succ j ih =>
      intro hj R hR hK
      set u := 2 * (q + (j + 1)) with hud
      have low : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u := hlow.trans (by exact_mod_cast (by omega : 2 * q ≤ u))
      have hb := hbig.trans (degree_large hY n1 hnn δ1 hu0 low)
      obtain ⟨ν, N⟩ := h1 n ((le_max_left _ _).trans hn) V R I J u (hS.mono hR) (regular_of_sums (hS.mono hR) hK.row hK.col) (by omega)
        (hK.sector hY n1 (by omega) (by omega) (by linarith) δ1 δ2 low)
      have hle : ∀ σ, ν σ ≠ 0 → cycleGraph σ ≤ R := fun σ hσ => cycleGraph_le (N.adj σ hσ)
      have next : ∀ σ, ∃ p, ν σ ≠ 0 → SeqLaw (R \ cycleGraph σ) q j ε p := by
        intro σ
        by_cases hσ : ν σ = 0
        · exact ⟨fun _ => 0, fun h => absurd hσ h⟩
        obtain ⟨p, hp⟩ := ih (by omega) (R \ cycleGraph σ) (sdiff_le.trans hR) (by
          refine Kept.host_step (hS.mono hR) hK hu0 (hle σ hσ) (isHamiltonCycle_cycleGraph (N.circuit σ hσ) h3).two_neighbours (by omega) (by omega) hC
            (by push_cast at hb ⊢; linarith) fun f => ?_
          have := mul_nonneg (show 0 ≤ C by linarith) (E0 R u f)
          have h5 := N.thin σ hσ f
          rw [Nat.cast_ofNat]
          linarith)
        exact ⟨p, fun _ => hp⟩
      choose P hP using next
      have up : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
      have mix : ∀ (g : Equiv.Perm V → (Fin j → Equiv.Perm V) → ℝ) (c : Equiv.Perm V → ℝ), (∀ σ, ν σ ≠ 0 → ∑ τ, P σ τ * g σ τ = c σ) →
          ∑ σ, ∑ τ, ν σ * P σ τ * g σ τ = ∑ σ, ν σ * c σ := fun g c hg => by
        refine sum_congr rfl fun σ _ => ?_
        by_cases hσ : ν σ = 0
        · simp [hσ]
        · rw [← hg σ hσ, mul_sum]; exact sum_congr rfl fun τ _ => by ring
      refine ⟨fun ω => ν (ω 0) * P (ω 0) (Fin.tail ω), fun ω => ?_, ?_, fun ω hω => ?_, fun x y => ?_, ?_⟩
      · by_cases hσ : ν (ω 0) = 0
        · rw [hσ, zero_mul]
        · exact mul_nonneg (N.nonneg _) ((hP _ hσ).nonneg _)
      · rw [sum_cons]
        simp only [Fin.cons_zero, Fin.tail_cons]
        have := mix (fun _ _ => 1) (fun _ => 1) fun σ hσ => by simp only [mul_one]; exact (hP σ hσ).sum_one
        simp only [mul_one] at this
        rw [this, N.sum_one]
      · have h4 := left_ne_zero_of_mul hω
        have h5 := (hP _ h4).supp _ (right_ne_zero_of_mul hω)
        have := IsPeel.cons (N.circuit _ h4) (hle _ h4) h5
        rwa [Fin.cons_self_tail] at this
      · rw [sum_cons]
        simp only [Fin.cons_zero, Fin.tail_cons, rest_cons]
        rw [mix (fun σ τ => ones (rest (R \ cycleGraph σ) τ).Adj x y) (fun σ => q / (q + j : ℕ) * ones (R \ cycleGraph σ).Adj x y) fun σ hσ => (hP σ hσ).mean x y]
        -- the mean of one cycle
        have adj1 : ∀ σ, ν σ * ones (R \ cycleGraph σ).Adj x y =
            ν σ * (ones R.Adj x y - (if σ x = y then 1 else 0) - if σ y = x then 1 else 0) := by
          intro σ
          by_cases hσ : ν σ = 0
          · rw [hσ, zero_mul, zero_mul]
          congr 1
          have ad := cycleGraph_adj (N.circuit σ hσ) h3 x y
          have hne : ¬ (σ x = y ∧ σ y = x) := by
            rintro ⟨rfl, h6⟩
            exact (two_iff.1 (isHamiltonCycle_cycleGraph (N.circuit σ hσ) h3).two_neighbours x).2 h6
          by_cases c1 : σ x = y
          · have c2 : ¬ σ y = x := fun c => hne ⟨c1, c⟩
            have c3 := ad.2 (.inl c1)
            rw [ones_not (fun h : (R \ cycleGraph σ).Adj x y => h.2 c3), ones_of (hle σ hσ c3), if_pos c1, if_neg c2]; ring
          · by_cases c2 : σ y = x
            · have c3 := ad.2 (.inr c2)
              rw [ones_not (fun h : (R \ cycleGraph σ).Adj x y => h.2 c3), ones_of (hle σ hσ c3), if_neg c1, if_pos c2]; ring
            · have c3 : ¬ (cycleGraph σ).Adj x y := fun h => (ad.1 h).elim c1 c2
              rw [if_neg c1, if_neg c2, sub_zero, sub_zero]
              by_cases c4 : R.Adj x y
              · rw [ones_of c4, ones_of (A := (R \ cycleGraph σ).Adj) ⟨c4, c3⟩]
              · rw [ones_not c4, ones_not fun h : (R \ cycleGraph σ).Adj x y => c4 h.1]
        have m1 := N.marg x y
        have m2 := N.marg y x
        have sy : ones R.Adj y x = ones R.Adj x y := by unfold ones; congr 1; exact propext (R.adj_comm _ _)
        rw [sy] at m2
        have m3 : ∑ σ, ν σ * ones (R \ cycleGraph σ).Adj x y = ones R.Adj x y - 2 * (ones R.Adj x y / u) := by
          rw [sum_congr rfl fun σ _ => adj1 σ]
          simp only [mul_sub, sum_sub_distrib]
          rw [← sum_mul, N.sum_one, m1, m2]; ring
        have e1 : ∑ σ, ν σ * (q / (q + j : ℕ) * ones (R \ cycleGraph σ).Adj x y) = q / (q + j : ℕ) * ∑ σ, ν σ * ones (R \ cycleGraph σ).Adj x y := by
          rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
        rw [e1, m3, hud]
        have q1 : (0 : ℝ) < q := by exact_mod_cast hq
        push_cast; field_simp; ring
      · -- the chain rule
        rw [sum_cons]
        simp only [Fin.cons_zero, Fin.tail_cons, Real.negMulLog_mul]
        set h := Nat.card V * (prof (2 * (q + j) : ℕ) - prof (2 * q : ℕ)) - ε * (Nat.card V * j) with hh
        have h4 : ∑ σ, Real.negMulLog (ν σ) + h ≤ ∑ σ, ∑ τ, (P σ τ * Real.negMulLog (ν σ) + ν σ * Real.negMulLog (P σ τ)) := by
          have e : h = ∑ σ, ν σ * h := by rw [← sum_mul, N.sum_one, one_mul]
          rw [e, ← sum_add_distrib]
          refine sum_le_sum fun σ _ => ?_
          by_cases hσ : ν σ = 0
          · simp [hσ]
          · rw [sum_add_distrib, ← sum_mul, (hP σ hσ).sum_one, one_mul, ← mul_sum]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hP σ hσ).ent (N.nonneg σ))
        refine le_trans ?_ h4
        have q1 : (0 : ℝ) < q := by exact_mod_cast hq
        have h5 := prof_step_le (v := 2 * ((q : ℝ) + j)) (by positivity)
        have e2 : ((u : ℕ) : ℝ) = 2 * ((q : ℝ) + j) + 2 := by rw [hud]; push_cast; ring
        have e3 : ((2 * (q + j) : ℕ) : ℝ) = 2 * ((q : ℝ) + j) := by push_cast; ring
        have h6 := N.ent
        have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (Nat.card V))
        rw [e2] at h6
        rw [hh, e2, e3]
        push_cast
        linarith
  exact key k le_rfl G le_rfl (by rw [← hu]; exact Kept.init hu0 hY.bisto)

/-- **Removing half of the cycles of a host of polynomial degree.** -/
theorem half_law (a b A' : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hA : 1 ≤ A') : ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (t : ℕ) (I J : Finset V), w₀ ≤ scale V → IsHost a b A' nn (scale V) S (2 * t) I J → 2 ≤ t → ∃ p, SeqLaw S (t / 2) (t - t / 2) ε p := by
  have A0 : 0 < A' := by linarith
  obtain ⟨δ, δ0, hW⟩ := peel_law (Place.ad a A' 1) (b / a) (1 / a) 1 (Place.ad_pos ha hA one_pos) (div_nonneg hb ha.le) (by positivity) zero_le_one
  intro nn ε hε
  obtain ⟨n₀, hW⟩ := hW (Place.nnd A' nn) ε hε
  obtain ⟨n₁, h1⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop δ0).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (3 : ℝ))
  obtain ⟨w₁, h2⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (max (n₀ : ℝ) n₁))
  obtain ⟨w₂, h3⟩ := card_large 3
  refine ⟨max (max w₁ w₂) (max (nn 0) 1), fun V _ _ S t I J hw H ht => ?_⟩
  have hV : 3 ≤ Fintype.card V := h3 V ((le_max_right _ _).trans ((le_max_left _ _).trans hw))
  have ne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have w1 : 1 ≤ scale V := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hnn : nn 0 ≤ scale V := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have low := Place.host_deg_low H w1 (by omega) hnn
  have big := h2 _ ((le_max_left _ _).trans ((le_max_left _ _).trans hw))
  simp only [Function.comp] at big
  have n0 : n₀ ≤ 2 * t := by exact_mod_cast ((le_max_left _ _).trans big).trans low
  have n1 : n₁ ≤ 2 * t := by exact_mod_cast ((le_max_right _ _).trans big).trans low
  have sec := Place.host_sector H ha hb hA one_pos w1 (by omega) (Nat.le_ceil _) hnn
  rw [← hostBlk_eq_blk] at sec
  have q3 : (t : ℝ) ≤ 3 * (t / 2 : ℕ) := by exact_mod_cast (by omega : t ≤ 3 * (t / 2))
  have hd : ((2 * t : ℕ) : ℝ) * ((2 * t : ℕ) : ℝ) ^ (-δ) ≤ 2 * (t / 2 : ℕ) := by
    have h4 := h1 _ n1
    simp only [Function.comp] at h4
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have h5 : (0 : ℝ) ≤ 2 * (t / 2 : ℕ) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    push_cast at h6 ⊢; linarith
  exact hW (2 * t) n0 V S I J (2 * t) (t / 2) (t - t / 2) (by rwa [Nat.card_eq_fintype_card]) H.shape sec (by omega) (by omega) hd

end

end Decomp.CountLarge
