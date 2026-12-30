module

public import Decomp.Prob.Space
public import Decomp.Color.Propagation

@[expose] public section

/-!
# Many uncoloured arcs

If the arcs of a set `T` remain uncoloured, then each of their `R t` proposals is equal to a proposal of an adjacent arc, its witness.
`prob_witness` bounds the probability of prescribed equalities `X_q = X_{w q}`: a factor `1 / p` for a witness outside of the set,
and `1 / √p` for a witness inside.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

lemma props_update {ω : (space R E q q0 q1).Outcome} {i j : E × Fin R} (h : j ≠ i) (z : (space R E q q0 q1).Ω (.inl i)) :
    props (update ω (.inl i) z) j = props ω j :=
  update_of_ne (fun h2 => h (Sum.inl.inj h2) : (Sum.inl j : (E × Fin R) ⊕ (V × κ)) ≠ .inl i) _ _

/-- A proposal takes a value determined by the other variables with probability `1 / p`. -/
lemma hit_props (i : E × Fin R) (g : (space R E q q0 q1).Outcome → κ) (hg : ∀ ω z, g (update ω (.inl i) z) = g ω)
    (A : (space R E q q0 q1).Outcome → Prop) (hA : ∀ ω z, A (update ω (.inl i) z) ↔ A ω) :
    (space R E q q0 q1).prob (fun ω => props ω i = g ω ∧ A ω) ≤ (Fintype.card κ : ℝ)⁻¹ * (space R E q q0 q1).prob A := by
  refine prob_hit (space R E q q0 q1) (.inl i) (fun z : κ => z) (fun k => ?_) g hg A hA
  change ∑ z : κ, (if z = k then (Fintype.card κ : ℝ)⁻¹ else 0) ≤ _
  simp

/-- The number of proposals with an outer witness. -/
def outer (Q : Finset (E × Fin R)) (w : E × Fin R → E × Fin R) : ℕ := #{i ∈ Q | w i ∉ Q}

/-- **Prescribed equalities.** The potential `|Q| + outer Q` gives half of the exponent. -/
theorem prob_witness (w : E × Fin R → E × Fin R) (Q : Finset (E × Fin R)) (hw : ∀ i ∈ Q, w i ≠ i) :
    (space R E q q0 q1).prob (fun ω => ∀ i ∈ Q, props ω i = props ω (w i)) ^ 2 ≤ (Fintype.card κ : ℝ)⁻¹ ^ (#Q + outer Q w) := by
  have hp1 : (Fintype.card κ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hp0 : (0 : ℝ) ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  induction hn : #Q generalizing Q with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    simpa [outer] using pow_le_one₀ (n := 2) (FinProd.prob_nonneg _ _) (prob_le_one (space R E q q0 q1) _)
  | succ n ih =>
    have herase {i : E × Fin R} (hi : i ∈ Q) : #(Q.erase i) = n := by rw [card_erase_of_mem hi, hn]; rfl
    have hne : Q.Nonempty := card_pos.mp (by omega)
    by_cases hA : ∃ i ∈ Q, w i ∈ Q ∧ ∃ j ∈ Q, w j = i
    · obtain ⟨i, hi, hwi, j, hj, hji⟩ := hA
      have h1 := ih (Q.erase i) (fun k hk => hw k (mem_of_mem_erase hk)) (herase hi)
      have hij : j ≠ i := by rintro rfl; exact hw j hj hji
      have h2 : outer Q w + 1 ≤ outer (Q.erase i) w := by
        have h3 : insert j ({k ∈ Q | w k ∉ Q} : Finset (E × Fin R)) ⊆ ({k ∈ Q.erase i | w k ∉ Q.erase i} : Finset (E × Fin R)) := by
          intro k hk
          rcases mem_insert.mp hk with rfl | hk
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hij, hj⟩, by rw [hji]; exact notMem_erase _ _⟩
          · obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
            refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hk1⟩, fun h => hk2 (mem_of_mem_erase h)⟩
            rintro rfl; exact hk2 hwi
        have h4 := card_le_card h3
        rwa [card_insert_of_notMem (by simp [hji, hi])] at h4
      calc _ ≤ (space R E q q0 q1).prob (fun ω => ∀ k ∈ Q.erase i, props ω k = props ω (w k)) ^ 2 :=
            pow_le_pow_left₀ (FinProd.prob_nonneg _ _)
              (FinProd.prob_mono _ fun ω h k hk => h k (mem_of_mem_erase hk)) 2
        _ ≤ _ := h1
        _ ≤ _ := pow_le_pow_of_le_one hp0 hp1 (by omega)
    · have hB : ∃ i ∈ Q, ∀ j ∈ Q, w j ≠ i := by
        by_contra h
        push Not at h hA
        obtain ⟨i, hi⟩ := hne
        obtain ⟨j, hj, hji⟩ := h i hi
        obtain ⟨k, hk, hkj⟩ := h j hj
        exact hA j hj (hji ▸ hi) k hk hkj
      obtain ⟨i, hi, hleaf⟩ := hB
      have h1 := ih (Q.erase i) (fun k hk => hw k (mem_of_mem_erase hk)) (herase hi)
      have h2 : outer Q w ≤ outer (Q.erase i) w + 1 := by
        have h3 : ({k ∈ Q | w k ∉ Q} : Finset (E × Fin R)) ⊆ insert i ({k ∈ Q.erase i | w k ∉ Q.erase i} : Finset (E × Fin R)) := by
          intro k hk
          obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
          by_cases hki : k = i
          · exact mem_insert.mpr (Or.inl hki)
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hki, hk1⟩, fun h => hk2 (mem_of_mem_erase h)⟩)
        exact (card_le_card h3).trans (card_insert_le _ _)
      have h3 : (space R E q q0 q1).prob (fun ω => ∀ k ∈ Q, props ω k = props ω (w k)) ≤ (Fintype.card κ : ℝ)⁻¹ *
          (space R E q q0 q1).prob (fun ω => ∀ k ∈ Q.erase i, props ω k = props ω (w k)) := by
        refine le_trans (FinProd.prob_mono _ fun ω h => ⟨h i hi, fun k hk => h k (mem_of_mem_erase hk)⟩)
          (hit_props i (fun ω => props ω (w i)) (fun ω z => props_update (hw i hi) z) _ fun ω z => ?_)
        refine forall₂_congr fun k hk => ?_
        rw [props_update (ne_of_mem_erase hk), props_update (hleaf k (mem_of_mem_erase hk))]
      calc _ ≤ ((Fintype.card κ : ℝ)⁻¹ * (space R E q q0 q1).prob (fun ω => ∀ k ∈ Q.erase i, props ω k = props ω (w k))) ^ 2 :=
            pow_le_pow_left₀ (FinProd.prob_nonneg _ _) h3 2
        _ = (Fintype.card κ : ℝ)⁻¹ ^ 2 * (space R E q q0 q1).prob (fun ω => ∀ k ∈ Q.erase i, props ω k = props ω (w k)) ^ 2 :=
            mul_pow _ _ _
        _ ≤ (Fintype.card κ : ℝ)⁻¹ ^ 2 * (Fintype.card κ : ℝ)⁻¹ ^ (n + outer (Q.erase i) w) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Fintype.card κ : ℝ)⁻¹ ^ (2 + (n + outer (Q.erase i) w)) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one hp0 hp1 (by omega)

/-- An uncoloured arc: each proposal was refused because of a proposal of an adjacent arc. -/
lemma exists_witness {G : OGraph V E} {X : E × Fin R → κ} {e : E} (h : colour G X e = none) (i : Fin R) :
    ∃ j : E × Fin R, G.Adj e j.1 ∧ X (e, i) = X j := by
  classical
  have h1 : run G X i e = none := by
    rcases h2 : run G X i e with _ | c
    · rfl
    · exact absurd (h.symm.trans (run_mono X i.2.le h2)) (by simp)
  have h2 : run G X (i + 1) e = none := by
    rcases h2 : run G X (i + 1) e with _ | c
    · rfl
    · exact absurd (h.symm.trans (run_mono X i.2 h2)) (by simp)
  rw [run_succ X i.2, step_none h1] at h2
  split_ifs at h2 with h3
  obtain ⟨f, hf, h4⟩ := h3
  rcases h5 : run G X i f with _ | c
  · rw [h5, Option.getD_none] at h4; exact ⟨(f, i), hf, h4.symm⟩
  · rw [h5, Option.getD_some] at h4
    obtain ⟨j, hj⟩ := run_mem X h5
    exact ⟨(f, j), hf, by rw [hj, h4]⟩

/-- **A fixed set of arcs remains uncoloured.** -/
theorem prob_uncoloured {G : OGraph V E} {a : ℕ} (hG : G.DegLE a) (T : Finset E) :
    (space R E q q0 q1).prob (fun ω => ∀ e ∈ T, colour G (props ω) e = none) ≤
      (4 * a * R * (Fintype.card κ : ℝ)⁻¹ + #T * R * √(Fintype.card κ : ℝ)⁻¹) ^ (#T * R) := by
  classical
  set u : ℝ := √(Fintype.card κ : ℝ)⁻¹ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (Fintype.card κ : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  set Q : Finset (E × Fin R) := T ×ˢ univ with hQ
  -- the witnesses
  have h1 : (space R E q q0 q1).prob (fun ω => ∀ e ∈ T, colour G (props ω) e = none) ≤
      ∑ w ∈ Fintype.piFinset (fun i : E × Fin R => if i ∈ Q then ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) else {i}),
        ∏ i ∈ Q, if w i ∈ Q then u else u ^ 2 := by
    have h2 : (space R E q q0 q1).prob (fun ω => ∀ e ∈ T, colour G (props ω) e = none) ≤ (space R E q q0 q1).prob
        (fun ω => ∃ w ∈ Fintype.piFinset (fun i : E × Fin R => if i ∈ Q then ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) else {i}),
          ∀ i ∈ Q, props ω i = props ω (w i)) := by
      refine FinProd.prob_mono _ fun ω h => ?_
      have h3 : ∀ i : E × Fin R, ∃ j : E × Fin R, (i ∈ Q → G.Adj i.1 j.1 ∧ props ω i = props ω j) ∧ (i ∉ Q → j = i) := fun i => by
        by_cases hi : i ∈ Q
        · obtain ⟨j, hj⟩ := exists_witness (h i.1 (mem_product.mp hi).1) i.2
          exact ⟨j, fun _ => hj, fun h => absurd hi h⟩
        · exact ⟨i, fun h => absurd h hi, fun _ => rfl⟩
      choose w hw1 hw2 using h3
      refine ⟨w, Fintype.mem_piFinset.mpr fun i => ?_, fun i hi => (hw1 i hi).2⟩
      split_ifs with hi
      · simpa using (hw1 i hi).1
      · simpa using hw2 i hi
    refine h2.trans ((ProbTools.prob_exists_le _ _ _).trans (sum_le_sum fun w hw => ?_))
    have h4 : ∀ i ∈ Q, w i ≠ i := fun i hi h5 => by
      have h6 := Fintype.mem_piFinset.mp hw i
      rw [if_pos hi, mem_filter] at h6
      exact h6.2.1 (congrArg Prod.fst h5).symm
    have h5 := prob_witness (q0 := q0) (q1 := q1) w Q h4
    have h6 : ∏ i ∈ Q, (if w i ∈ Q then u else u ^ 2) = u ^ (#Q + outer Q w) := by
      have h7 : ∀ i ∈ Q, (if w i ∈ Q then u else u ^ 2) = u * if w i ∉ Q then u else 1 := fun i _ => by
        by_cases h : w i ∈ Q <;> simp [h, sq]
      rw [prod_congr rfl h7, prod_mul_distrib, prod_const, ← prod_filter, prod_const, ← pow_add]
      rfl
    rw [h6]
    refine (pow_le_pow_iff_left₀ (FinProd.prob_nonneg _ _) (by positivity) two_ne_zero).mp (h5.trans_eq ?_)
    rw [← hu2, ← pow_mul, ← pow_mul, mul_comm]
  refine h1.trans ?_
  -- exchange of sum and product
  have h2 : ∑ w ∈ Fintype.piFinset (fun i : E × Fin R => if i ∈ Q then ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) else {i}),
      ∏ i ∈ Q, (if w i ∈ Q then u else u ^ 2) =
        ∏ i : E × Fin R, ∑ j ∈ (if i ∈ Q then ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) else {i}),
          if i ∈ Q then (if j ∈ Q then u else u ^ 2) else 1 := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← prod_filter]
    exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [h2]
  have h3 : ∀ i : E × Fin R, ∑ j ∈ (if i ∈ Q then ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) else {i}),
      (if i ∈ Q then (if j ∈ Q then u else u ^ 2) else 1) ≤
        if i ∈ Q then 4 * a * R * (Fintype.card κ : ℝ)⁻¹ + #T * R * u else 1 := fun i => by
    split_ifs with hi
    · have h4 : ∀ j ∈ ({j | G.Adj i.1 j.1} : Finset (E × Fin R)), (if j ∈ Q then u else u ^ 2) ≤
          u ^ 2 + if j ∈ Q then u else 0 := fun j _ => by
        split_ifs
        · exact le_add_of_nonneg_left (sq_nonneg u)
        · rw [add_zero]
      refine (sum_le_sum h4).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hu2]
      have h5 : (#({j | G.Adj i.1 j.1} : Finset (E × Fin R)) : ℝ) ≤ 4 * a * R := by
        have h6 : ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) = ({f | G.Adj f i.1} : Finset E) ×ˢ (univ : Finset (Fin R)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
          exact ⟨OGraph.Adj.symm, OGraph.Adj.symm⟩
        rw [h6, card_product, card_univ, Fintype.card_fin]
        exact_mod_cast Nat.mul_le_mul_right R (card_adj hG i.1)
      refine add_le_add (mul_le_mul_of_nonneg_right h5 (by positivity)) ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hu0
      have h7 : #({j ∈ ({j | G.Adj i.1 j.1} : Finset (E × Fin R)) | j ∈ Q}) ≤ #Q := card_le_card fun j hj => (mem_filter.mp hj).2
      calc _ ≤ (#Q : ℝ) := by exact_mod_cast h7
        _ = #T * R := by rw [hQ, card_product, card_univ, Fintype.card_fin]; push_cast; ring
    · simp
  refine (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => ?_) fun i _ => h3 i).trans_eq ?_
  · split_ifs <;> positivity
  · rw [← prod_filter, prod_const]
    congr 1
    have h4 : ({i | i ∈ Q} : Finset (E × Fin R)) = Q := by ext; simp
    rw [h4, hQ, card_product, card_univ, Fintype.card_fin]

/-- **Many uncoloured arcs in a family.** -/
theorem prob_many {G : OGraph V E} {a : ℕ} (hG : G.DegLE a) (S : Finset E) (t : ℕ) :
    (space R E q q0 q1).prob (fun ω => ∃ T ∈ S.powersetCard t, ∀ e ∈ T, colour G (props ω) e = none) ≤
      (#S * (4 * a * R * (Fintype.card κ : ℝ)⁻¹ + t * R * √(Fintype.card κ : ℝ)⁻¹) ^ R) ^ t := by
  refine (ProbTools.prob_exists_le _ _ _).trans ?_
  have h1 : ∀ T ∈ S.powersetCard t, (space R E q q0 q1).prob (fun ω => ∀ e ∈ T, colour G (props ω) e = none) ≤
      (4 * a * R * (Fintype.card κ : ℝ)⁻¹ + t * R * √(Fintype.card κ : ℝ)⁻¹) ^ (t * R) := fun T hT => by
    have h2 := prob_uncoloured (q0 := q0) (q1 := q1) (R := R) hG T
    rwa [(mem_powersetCard.mp hT).2] at h2
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_pow, ← pow_mul, mul_comm R t]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow _ _

end Decomp.Color
