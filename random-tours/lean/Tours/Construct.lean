module

public import Tours.Split
public import Tours.ShortCycles
public import Tours.Closing

/-!
# Construction of the tour (deterministic part of Section 6)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

variable {n k m : ℕ}

/-- The least entry of a row, and of a column, of a layer. -/
noncomputable def rowMin (y : Fin k × Fin n × Fin n → ℝ) (ℓ : Fin k) (u : Fin n) : ℝ :=
  ⨅ v, y (ℓ, u, v)
noncomputable def colMin (y : Fin k × Fin n × Fin n → ℝ) (ℓ : Fin k) (v : Fin n) : ℝ :=
  ⨅ u, y (ℓ, u, v)

/-- The bound for the rescaled cost of an arc of `J`. -/
noncomputable def cJ (s A : ℝ) (d : ℕ) (t : ℝ) : ℝ := A * ((d:ℝ) * max t 0) ^ (1/s)

/-- The sum of all these bounds, and of their squares. -/
noncomputable def R1 (s A : ℝ) (d : ℕ) (y : Fin k × Fin n × Fin n → ℝ) : ℝ :=
  ∑ ℓ, ∑ u, (cJ s A d (rowMin y ℓ u) + cJ s A d (colMin y ℓ u))
noncomputable def R2 (s A : ℝ) (d : ℕ) (y : Fin k × Fin n × Fin n → ℝ) : ℝ :=
  ∑ ℓ, ∑ u, (cJ s A d (rowMin y ℓ u) ^ 2 + cJ s A d (colMin y ℓ u) ^ 2)

lemma cJ_nonneg {s A : ℝ} (hA : 0 ≤ A) (d : ℕ) (t : ℝ) : 0 ≤ cJ s A d t := by
  unfold cJ
  have : 0 ≤ max t 0 := le_max_right _ _
  positivity

lemma leastCost_le {P : Finset (Sym2 (Fin n)) → Prop} {z : Sym2 (Fin n) → ℝ}
    {M : Finset (Sym2 (Fin n))} (hM : P M) : leastCost P z ≤ ∑ e ∈ M, z e := by
  classical
  unfold leastCost
  have h : M ∈ ({M | P M} : Finset (Finset (Sym2 (Fin n)))) := by simp [hM]
  rw [dif_pos ⟨M, h⟩]
  exact inf'_le (fun M => ∑ e ∈ M, z e) h

/-- The hypotheses on the costs: symmetric costs `ℓ`, and what is paid for each kind of arc. -/
structure Paid (n k m : ℕ) (s A : ℝ) (d : ℕ) (Mo : Finset (Sym2 (Fin n)))
    (w : Sym2 (Fin n) → ℝ) (y : Fin k × Fin n × Fin n → ℝ) (J₀ : Fin n → Fin n → Prop)
    (ω : Fin m → Sym2 (Fin n) → Bool) (B₀ : ℝ) (z : Sym2 (Fin n) → ℝ) : Prop where
  z0 : ∀ e, 0 ≤ z e
  w0 : ∀ e, 0 ≤ w e
  prim : ∀ e ∈ Mo, z e ≤ w e
  arr : ∀ ℓ u v, u ≠ v → z s(u, v) ≤ cJ s A d (y (ℓ, u, v))
  B : 0 ≤ B₀
  j0 : ∀ u v, J₀ u v → z s(u, v) ≤ B₀
  jj : ∀ j u v, Jb (ω j) u v → z s(u, v) ≤ B₀

/-- The arc cost associated with edge costs. -/
def arcC (z : Sym2 (Fin n) → ℝ) (u v : Fin n) : ℝ := if u = v then 0 else z s(u, v)

/-- **The tour.** -/
theorem construct {s A : ℝ} (hA : 0 ≤ A) {d : ℕ} {Mo : Finset (Sym2 (Fin n))}
    {w z : Sym2 (Fin n) → ℝ} {y : Fin k × Fin n × Fin n → ℝ} {J₀ : Fin n → Fin n → Prop}
    {ω : Fin m → Sym2 (Fin n) → Bool} {B₀ : ℝ} (hP : Paid n k m s A d Mo w y J₀ ω B₀ z)
    (hn : 3 ≤ n) {Cp : List (List (Fin n))} (hCp : PathFam Mo Cp)
    {Q : Equiv.Perm (Fin n)} {F : Finset (Fin n)} (hF : #F ≤ Cp.length)
    (hQ : ∀ u, u ∉ F → (u, Q u) ∈ arcs Cp) (hE : Expand (Jar y) ((n:ℝ)/100))
    (hJ₀ : Expand0 J₀ ((n:ℝ)/100)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Opt Q F (6 * n + 1) y) {C : List (List (Fin n))}
    (hC : ∀ ℓ : Fin n → Fin n → ℝ, scost ℓ C = ∑ u, ℓ u (σ u)) {i₀ M : ℕ}
    (hcl : Closed J₀ i₀ M m C ω) :
    ∃ N : ℝ, tourCost z ≤ ∑ e ∈ Mo, w e + N + m * ((M * (2 * i₀ + 1) + 1) * B₀) ∧
      N ≤ R1 s A d y ∧ ∀ δ : ℝ, 0 < δ → (Cp.length : ℝ) ≤ δ * n →
        N ≤ Real.sqrt (2 * k * (6 * (δ * n) * Real.log (1 + 1 / δ))) * Real.sqrt (R2 s A d y) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hopt := (mem_filter.1 hσ).2
  -- the number of new arcs
  have hfew : ∀ μ : ℝ, 0 < μ → (#F : ℝ) ≤ μ →
      ((∑ u, cst Q F (6*n+1) y u (σ u) : ℕ) : ℝ) ≤ 6 * μ * Real.log (1 + n / μ) := by
    intro μ hμ hFμ
    have h1 := few_new hE hμ hFμ (cst Q F (6*n+1) y)
      (fun u v h => by unfold cst; rw [if_pos h])
      (fun u v h => by unfold cst; split_ifs <;> omega) σ hopt
    rwa [Fintype.card_fin] at h1
  have hlog : ∀ μ : ℝ, 0 < μ → 6 * μ * Real.log (1 + n / μ) ≤ 6 * n := by
    intro μ hμ
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + n / μ by positivity)
    calc _ ≤ 6 * μ * (n / μ) := by gcongr; linarith
      _ = _ := by field_simp
  -- every new arc is in `J`
  have hall : ∀ u, ¬ isP Q F u (σ u) → Jar y u (σ u) := by
    intro u hu
    by_contra hJ
    have h1 : cst Q F (6*n+1) y u (σ u) = 6*n+1 := by
      unfold cst; rw [if_neg hu, if_neg hJ]
    have h2 := single_le_sum (f := fun u => cst Q F (6*n+1) y u (σ u))
      (fun _ _ => Nat.zero_le _) (mem_univ u)
    rw [h1] at h2
    have h3 := hfew (#F + 1) (by positivity) (by linarith)
    have h4 := hlog (#F + 1) (by positivity)
    have h5 : ((6*n+1 : ℕ) : ℝ) ≤ 6 * n := by
      refine le_trans ?_ (h3.trans h4); exact_mod_cast h2
    push_cast at h5; linarith
  set New : Finset (Fin n) := {u | ¬ isP Q F u (σ u)} with hNew
  have hNc : ∑ u, cst Q F (6*n+1) y u (σ u) = #New := by
    rw [hNew, card_filter]
    refine sum_congr rfl fun u _ => ?_
    unfold cst
    by_cases h : isP Q F u (σ u)
    · simp [h]
    · rw [if_neg h, if_pos (hall u h), if_pos h]
  -- the bound for each new arc
  set r : Fin k → Fin n → ℝ := fun ℓ u => cJ s A d (rowMin y ℓ u) with hr
  set c : Fin k → Fin n → ℝ := fun ℓ u => cJ s A d (colMin y ℓ u) with hc
  have hr0 : ∀ ℓ u, 0 ≤ r ℓ u := fun _ _ => cJ_nonneg hA _ _
  have hc0 : ∀ ℓ u, 0 ≤ c ℓ u := fun _ _ => cJ_nonneg hA _ _
  have hbd : ∀ u ∈ New, arcC z u (σ u) ≤ ∑ ℓ, (r ℓ u + c ℓ (σ u)) := by
    intro u hu
    have hu := (mem_filter.1 hu).2
    unfold arcC
    split_ifs with heq
    · exact sum_nonneg fun ℓ _ => add_nonneg (hr0 _ _) (hc0 _ _)
    · haveI : Nonempty (Fin n) := ⟨u⟩
      obtain ⟨ℓ, h⟩ := hall u hu
      have h1 := hP.arr ℓ u (σ u) heq
      have h2 : z s(u, σ u) ≤ r ℓ u + c ℓ (σ u) := by
        rcases h with h | h
        · have : y (ℓ, u, σ u) = rowMin y ℓ u :=
            le_antisymm (le_ciInf h) (ciInf_le (Set.finite_range _).bddBelow (σ u))
          rw [this] at h1; linarith [hc0 ℓ (σ u)]
        · have : y (ℓ, u, σ u) = colMin y ℓ (σ u) :=
            le_antisymm (le_ciInf h) (ciInf_le (f := fun u' => y (ℓ, u', σ u))
              (Set.finite_range _).bddBelow u)
          rw [this] at h1; linarith [hr0 ℓ u]
      exact h2.trans (single_le_sum (f := fun ℓ => r ℓ u + c ℓ (σ u))
        (fun ℓ _ => add_nonneg (hr0 _ _) (hc0 _ _)) (mem_univ ℓ))
  set N : ℝ := ∑ u ∈ New, ∑ ℓ, (r ℓ u + c ℓ (σ u)) with hN
  -- the cost of the permutation
  have hcostσ : scost (arcC z) C ≤ ∑ e ∈ Mo, w e + N := by
    rw [hC, ← sum_filter_add_sum_filter_not univ (fun u => isP Q F u (σ u))]
    refine add_le_add ?_ (sum_le_sum hbd)
    refine le_trans (sum_le_sum fun u hu => ?_)
      (retained_cost hCp hQ hP.w0 (univ.filter fun u => isP Q F u (σ u))
        fun u hu => (mem_filter.1 hu).2.1)
    obtain ⟨hu1, hu2⟩ := (mem_filter.1 hu).2
    obtain ⟨c', hc', hq⟩ := mem_arcs.1 (hQ u hu1)
    have h1 := hP.prim _ (hCp.edge c' hc' _ hq)
    unfold arcC
    rw [← hu2]
    split_ifs
    · exact hP.w0 _
    · exact h1
  -- the closings
  have hok : CostOK J₀ (arcC z) B₀ := by
    refine ⟨fun a b => ?_, fun a b => ?_, hP.B, fun a b h => ?_⟩
    · unfold arcC; split_ifs; exacts [le_rfl, hP.z0 _]
    · unfold arcC; rw [Sym2.eq_swap]; exact if_congr eq_comm rfl rfl
    · unfold arcC; split_ifs; exacts [hP.B, hP.j0 a b h]
  obtain ⟨C', hC', hl, hcost⟩ := hcl
  obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hl
  have h1 := hcost (arcC z) B₀ hok fun j a b h => by
    unfold arcC; split_ifs; exacts [hP.B, hP.jj j a b h]
  obtain ⟨T, hT, hTc⟩ := tour_of_cycle hn hC' z
  have h2 : ccost (fun u v => z s(u, v)) c' = ccost (arcC z) c' := by
    have hnd : c'.Nodup := by simpa using hC'.nodup
    have hlen : c'.length = n := by
      have h1 : c'.toFinset = univ := eq_univ_iff_forall.2 fun v =>
        List.mem_toFinset.2 (by simpa using hC'.cover v)
      rw [← List.toFinset_card_of_nodup hnd, h1, card_univ, Fintype.card_fin]
    rw [ccost_formPerm _ hnd, ccost_formPerm _ hnd]
    refine sum_congr rfl fun x hx => ?_
    have hne : c'.formPerm x ≠ x := by
      rw [List.formPerm_apply_mem_ne_self_iff _ hnd _ (List.mem_toFinset.1 hx)]; omega
    unfold arcC; rw [if_neg (Ne.symm hne)]
  refine ⟨N, ?_, ?_, fun δ hδ hlen => ?_⟩
  · refine (leastCost_le hT).trans ?_
    rw [hTc, h2]
    have e1 : scost (arcC z) [c'] = ccost (arcC z) c' := by simp [scost]
    rw [e1] at h1; linarith
  · -- all the arcs
    rw [hN]
    refine (sum_le_univ_sum_of_nonneg fun u => sum_nonneg fun ℓ _ =>
      add_nonneg (hr0 _ _) (hc0 _ _)).trans (le_of_eq ?_)
    unfold R1
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ (c ℓ)]
  · -- Cauchy-Schwarz
    have hq : (#New : ℝ) ≤ 6 * (δ * n) * Real.log (1 + 1 / δ) := by
      have h3 := hfew (δ * n) (by positivity) (le_trans (by exact_mod_cast hF) hlen)
      rw [hNc] at h3
      refine h3.trans (le_of_eq ?_)
      congr 3; field_simp
    set X := New ×ˢ (univ : Finset (Fin k)) with hX
    have hXc : (#X : ℝ) = #New * k := by rw [hX, card_product]; simp
    have hN2 : N = ∑ q ∈ X, r q.2 q.1 + ∑ q ∈ X, c q.2 (σ q.1) := by
      rw [hN, ← sum_add_distrib, hX, sum_product]
    have cs : ∀ f : Fin n × Fin k → ℝ, (∑ q ∈ X, f q) ^ 2 ≤ #X * ∑ q ∈ X, f q ^ 2 := fun f =>
      sq_sum_le_card_mul_sum_sq
    have hR1 : ∑ q ∈ X, r q.2 q.1 ^ 2 + ∑ q ∈ X, c q.2 (σ q.1) ^ 2 ≤ R2 s A d y := by
      unfold R2
      simp_rw [sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [hX, sum_product, sum_comm (s := (univ : Finset (Fin k)))]
        exact sum_le_univ_sum_of_nonneg fun u => sum_nonneg fun ℓ _ => sq_nonneg _
      · rw [hX, sum_product]
        refine (sum_le_univ_sum_of_nonneg fun u => sum_nonneg fun ℓ _ => sq_nonneg _).trans ?_
        rw [sum_comm]
        exact le_of_eq (sum_congr rfl fun ℓ _ => Equiv.sum_comp σ fun u => c ℓ u ^ 2)
    have hsq : N ^ 2 ≤ (2 * k * (6 * (δ * n) * Real.log (1 + 1 / δ))) * R2 s A d y := by
      rw [hN2]
      have a1 := cs fun q => r q.2 q.1
      have a2 := cs fun q => c q.2 (σ q.1)
      have a3 : 0 ≤ ∑ q ∈ X, r q.2 q.1 ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have a4 : 0 ≤ ∑ q ∈ X, c q.2 (σ q.1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have a5 : (#X : ℝ) ≤ k * (6 * (δ * n) * Real.log (1 + 1 / δ)) := by
        rw [hXc, mul_comm]; gcongr
      have a6 : (0:ℝ) ≤ #X := Nat.cast_nonneg _
      set S1 := ∑ q ∈ X, r q.2 q.1
      set S2 := ∑ q ∈ X, c q.2 (σ q.1)
      calc (S1 + S2) ^ 2 ≤ 2 * (S1 ^ 2 + S2 ^ 2) := by nlinarith [sq_nonneg (S1 - S2)]
        _ ≤ 2 * (#X * R2 s A d y) := by
            have := mul_le_mul_of_nonneg_left hR1 a6; linarith
        _ ≤ 2 * ((k * (6 * (δ * n) * Real.log (1 + 1 / δ))) * R2 s A d y) := by
            have := mul_le_mul_of_nonneg_right a5 (show 0 ≤ R2 s A d y by linarith)
            linarith
        _ = _ := by ring
    have hN0 : 0 ≤ N := sum_nonneg fun u _ => sum_nonneg fun ℓ _ => add_nonneg (hr0 _ _) (hc0 _ _)
    rw [← Real.sqrt_mul (by
      have : 0 ≤ Real.log (1 + 1/δ) := Real.log_nonneg (by
        have : 0 < 1/δ := by positivity
        linarith)
      positivity)]
    exact Real.le_sqrt_of_sq_le hsq

end Tours
