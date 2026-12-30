module

public import Decomp.Color.Grow

@[expose] public section

/-!
# The covariance of the states of two vertices is `O(1 / p)`

We replace the proposals one after the other by independent copies. A replacement at the arc `e` which changes the states of `x` and
of `y` gives a growing sequence of at most `2 R + 1` arcs from `x`, for the conflict graph of the `2 R` proposals per arc in both
copies, that contains `e` and touches `y`.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

/-- The proposals of one of the two copies. -/
def pr (ω : (double (space R E q q0 q1)).Outcome) (b : Bool) (i : E × Fin R) : κ :=
  bif b then (ω (.inl i)).2 else (ω (.inl i)).1

/-- The proposals of an arc in both copies. -/
def pal (ω : (double (space R E q q0 q1)).Outcome) (e : E) (c : κ) : Prop := ∃ (b : Bool) (j : Fin R), pr ω b (e, j) = c

lemma pr_update {ω : (double (space R E q q0 q1)).Outcome} {i j : E × Fin R} (h : j ≠ i) (b : Bool)
    (z : (double (space R E q q0 q1)).Ω (.inl i)) : pr (update ω (.inl i) z) b j = pr ω b j := by
  have h1 : (Sum.inl j : (E × Fin R) ⊕ (V × κ)) ≠ .inl i := fun h2 => h (Sum.inl.inj h2)
  have h3 : update ω (.inl i) z (.inl j) = ω (.inl j) := update_of_ne h1 _ _
  exact congrArg (fun v : κ × κ => bif b then v.2 else v.1) h3

lemma pal_update {ω : (double (space R E q q0 q1)).Outcome} {s u : E} (h : u ≠ s) (i : Fin R) (c : κ)
    (z : (double (space R E q q0 q1)).Ω (.inl (s, i))) : pal (update ω (.inl (s, i)) z) u c ↔ pal ω u c :=
  exists_congr fun b => exists_congr fun j => by rw [pr_update fun h1 => h (congrArg Prod.fst h1)]

/-- A proposal takes a value determined by the other variables with probability `1 / p`. -/
lemma hit_pr (b : Bool) (i : E × Fin R) (g : (double (space R E q q0 q1)).Outcome → κ) (hg : ∀ ω z, g (update ω (.inl i) z) = g ω)
    (A : (double (space R E q q0 q1)).Outcome → Prop) (hA : ∀ ω z, A (update ω (.inl i) z) ↔ A ω) :
    (double (space R E q q0 q1)).prob (fun ω => pr ω b i = g ω ∧ A ω) ≤
      (Fintype.card κ : ℝ)⁻¹ * (double (space R E q q0 q1)).prob A := by
  have hp : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine prob_hit (double (space R E q q0 q1)) (.inl i) (fun z : κ × κ => bif b then z.2 else z.1) (fun k => ?_) g hg A hA
  change ∑ z : κ × κ, (if (bif b then z.2 else z.1) = k then (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ else 0) ≤ _
  rw [Fintype.sum_prod_type]
  cases b
  · simp [hp]
  · simp [hp]

section Bounds

variable (G : OGraph V E) (x : V) (c : κ)

/-- The probability that a sequence grows. -/
def gr (q0 : ∀ l b, 0 ≤ q l b) (q1 : ∀ l, ∑ b, q l b = 1) (S : List E) : ℝ :=
  (double (space R E q q0 q1)).prob fun ω => Grow G (pal ω) x c S

lemma gr_nonneg (S : List E) : 0 ≤ gr (R := R) G x c q0 q1 S := FinProd.prob_nonneg _ _

/-- The first arc. -/
lemma gr_single (s : E) : gr (R := R) G x c q0 q1 [s] ≤ 2 * R * (Fintype.card κ : ℝ)⁻¹ := by
  have h1 : gr (R := R) G x c q0 q1 [s] ≤ (double (space R E q q0 q1)).prob
      (fun ω => ∃ z ∈ (univ : Finset (Bool × Fin R)), pr ω z.1 (s, z.2) = c ∧ True) := by
    refine FinProd.prob_mono _ fun ω h => ?_
    rcases h with ⟨_, _, b, j, h⟩ | ⟨h, _⟩
    · exact ⟨(b, j), mem_univ _, h, trivial⟩
    · exact h.elim
  refine h1.trans ((ProbTools.prob_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (Fintype.card κ : ℝ)⁻¹ fun z _ => ?_).trans ?_))
  · refine (hit_pr z.1 (s, z.2) (fun _ => c) (fun _ _ => rfl) (fun _ => True) fun _ _ => Iff.rfl).trans ?_
    exact mul_le_of_le_one_right (by positivity) (prob_le_one _ _)
  · simp

open Classical in
/-- One more arc: it has a common proposal with one of the `m` previous ones. -/
lemma gr_cons (s : E) {T : List E} (hT : T ≠ []) : gr (R := R) G x c q0 q1 (s :: T) ≤
    if ∃ u ∈ T, G.Adj s u then T.length * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T else 0 := by
  by_cases hs : s ∉ T ∧ ∃ u ∈ T, G.Adj s u
  · rw [if_pos hs.2]
    have h1 : gr (R := R) G x c q0 q1 (s :: T) ≤ (double (space R E q q0 q1)).prob
        (fun ω => ∃ z ∈ T.toFinset ×ˢ (univ : Finset ((Bool × Fin R) × (Bool × Fin R))),
          pr ω z.2.1.1 (s, z.2.1.2) = pr ω z.2.2.1 (z.1, z.2.2.2) ∧ Grow G (pal ω) x c T) := by
      refine FinProd.prob_mono _ fun ω h => ?_
      rcases h with ⟨h, _⟩ | ⟨h, _, u, hu, _, d, ⟨b, j, hd⟩, ⟨b', j', hd'⟩⟩
      · exact absurd h hT
      · exact ⟨(u, (b, j), (b', j')), by simp [hu], hd.trans hd'.symm, h⟩
    refine h1.trans ((ProbTools.prob_exists_le _ _ _).trans
      ((sum_le_card_nsmul _ _ ((Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T) fun z hz => ?_).trans ?_))
    · have hz1 : z.1 ∈ T := by simpa using (mem_product.mp hz).1
      have hne {u : E} (hu : u ∈ T) : u ≠ s := fun h => hs.1 (h ▸ hu)
      exact hit_pr z.2.1.1 (s, z.2.1.2) (fun ω => pr ω z.2.2.1 (z.1, z.2.2.2))
        (fun ω w => pr_update (fun h => hne hz1 (congrArg Prod.fst h)) _ w) (fun ω => Grow G (pal ω) x c T)
        fun ω w => grow_congr fun u hu d => pal_update (hne hu) _ d w
    · rw [nsmul_eq_mul, card_product]
      have h2 : (#T.toFinset : ℝ) ≤ T.length := by exact_mod_cast T.toFinset_card_le
      have h3 := gr_nonneg (R := R) (q0 := q0) (q1 := q1) G x c T
      have h4 : ((#T.toFinset * #(univ : Finset ((Bool × Fin R) × (Bool × Fin R))) : ℕ) : ℝ) = #T.toFinset * (4 * R ^ 2) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
      rw [h4]
      have h5 : (0 : ℝ) ≤ (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * R ^ 2 * ((Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T))]
  · have h1 : gr (R := R) G x c q0 q1 (s :: T) = 0 := by
      refine le_antisymm (((FinProd.prob_mono _ fun ω h => ?_).trans_eq (FinProd.prob_false _))) (gr_nonneg G x c _)
      rcases h with ⟨h, _⟩ | ⟨_, h1, u, hu, h2⟩
      · exact hT h
      · exact hs ⟨h1, u, hu, h2.1⟩
    rw [h1]
    have := gr_nonneg (R := R) (q0 := q0) (q1 := q1) G x c T
    split_ifs <;> positivity

end Bounds

/-! ### Summation over the sequences -/

/-- Constants for all sequences of `m + 1` arcs. -/
def cA (R : ℕ) : ℕ → ℝ
  | 0 => 4 * R
  | m + 1 => 16 * R ^ 2 * (m + 1) ^ 2 * cA R m

/-- Constants for the sequences of `m + 1` arcs that touch `y`. -/
def cB (R : ℕ) : ℕ → ℝ
  | 0 => 2 * R
  | m + 1 => 16 * R ^ 2 * (m + 1) ^ 2 * cB R m + 8 * R ^ 2 * (m + 1) ^ 2 * cA R m

lemma cA_nonneg (R m : ℕ) : 0 ≤ cA R m := by induction m with
  | zero => unfold cA; positivity
  | succ m ih => unfold cA; positivity

lemma cB_nonneg (R m : ℕ) : 0 ≤ cB R m := by induction m with
  | zero => unfold cB; positivity
  | succ m ih => have := cA_nonneg R m; unfold cB; positivity

variable {G : OGraph V E} {a : ℕ}

open Classical in
lemma card_next (h : G.DegLE a) (T : List E) : #{s | ∃ u ∈ T, G.Adj s u} ≤ T.length * (4 * a) := by
  have h1 : ({s | ∃ u ∈ T, G.Adj s u} : Finset E) ⊆ T.toFinset.biUnion fun u => ({s | G.Adj s u} : Finset E) := fun s hs => by
    simpa using hs
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * a) fun u _ => card_adj h u).trans ?_))
  exact Nat.mul_le_mul_right _ T.toFinset_card_le

open Classical in
lemma card_next_hit (T : List E) {y : V} (hy : ¬ Hits G y T) : #{s | (∃ u ∈ T, G.Adj s u) ∧ G.Inc s y} ≤ T.length * 2 := by
  have h1 : ({s | (∃ u ∈ T, G.Adj s u) ∧ G.Inc s y} : Finset E) ⊆
      T.toFinset.biUnion fun u => ({s | G.Adj s u ∧ G.Inc s y} : Finset E) := fun s hs => by
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, List.mem_toFinset] at hs ⊢
    obtain ⟨⟨u, hu, h1⟩, h2⟩ := hs
    exact ⟨u, hu, h1, h2⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun u hu => ?_).trans ?_))
  · exact card_adj_inc u fun h2 => hy ⟨u, List.mem_toFinset.mp hu, h2⟩
  · exact Nat.mul_le_mul_right _ T.toFinset_card_le

/-- All growing sequences. -/
theorem weight_all (h : G.DegLE a) (hp : a ≤ Fintype.card κ) (x : V) (c : κ) (m : ℕ) :
    listSum E (m + 1) (gr (R := R) G x c q0 q1) ≤ cA R m := by
  classical
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hap : (a : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp0]; exact_mod_cast hp
  induction m with
  | zero =>
    change ∑ s, gr (R := R) G x c q0 q1 [s] ≤ 4 * R
    have h1 : ∑ s, gr (R := R) G x c q0 q1 [s] ≤ ∑ s, if G.Inc s x then 2 * R * (Fintype.card κ : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun s _ => ?_
      split_ifs with hs
      · exact gr_single G x c s
      · refine (FinProd.prob_mono _ fun ω h => ?_).trans_eq (FinProd.prob_false _)
        rcases h with ⟨_, h, _⟩ | ⟨h, _⟩
        · exact hs h
        · exact h
    refine h1.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (#{s | G.Inc s x} : ℝ) ≤ 2 * a := by exact_mod_cast card_inc h x
    calc _ ≤ (2 * a : ℝ) * (2 * R * (Fintype.card κ : ℝ)⁻¹) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 4 * R * (a * (Fintype.card κ : ℝ)⁻¹) := by ring
      _ ≤ 4 * R := mul_le_of_le_one_right (by positivity) hap
  | succ m ih =>
    have h1 : listSum E (m + 1 + 1) (gr (R := R) G x c q0 q1) ≤
        listSum E (m + 1) fun T => 16 * R ^ 2 * (m + 1) ^ 2 * gr (R := R) G x c q0 q1 T := by
      change listSum E (m + 1) (fun T => ∑ s, gr (R := R) G x c q0 q1 (s :: T)) ≤ _
      refine listSum_mono fun T hT => ?_
      have hT0 : T ≠ [] := by rintro rfl; simp at hT
      refine (sum_le_sum fun s _ => gr_cons G x c s hT0).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, hT]
      have h2 : (#{s | ∃ u ∈ T, G.Adj s u} : ℝ) ≤ (m + 1 : ℕ) * (4 * a) := by
        rw [← hT]; exact_mod_cast card_next h T
      have h3 := gr_nonneg (R := R) (q0 := q0) (q1 := q1) G x c T
      calc _ ≤ ((m + 1 : ℕ) * (4 * a) : ℝ) * (((m + 1 : ℕ) : ℝ) * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 16 * R ^ 2 * (m + 1) ^ 2 * gr (R := R) G x c q0 q1 T * (a * (Fintype.card κ : ℝ)⁻¹) := by push_cast; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hap
    rw [listSum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))

open Classical in
/-- The growing sequences that touch `y`. -/
theorem weight_hit (h : G.DegLE a) (hp : a ≤ Fintype.card κ) {x y : V} (hxy : x ≠ y) (c : κ) (m : ℕ) :
    listSum E (m + 1) (fun S => if Hits G y S then gr (R := R) G x c q0 q1 S else 0) ≤ cB R m * (Fintype.card κ : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hap : (a : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp0]; exact_mod_cast hp
  induction m with
  | zero =>
    change ∑ s, (if Hits G y [s] then gr (R := R) G x c q0 q1 [s] else 0) ≤ 2 * R * _
    have h1 : ∑ s, (if Hits G y [s] then gr (R := R) G x c q0 q1 [s] else 0) ≤
        ∑ s, if G.Inc s x ∧ G.Inc s y then 2 * R * (Fintype.card κ : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun s _ => ?_
      by_cases hs : G.Inc s x ∧ G.Inc s y
      · rw [if_pos hs, if_pos ⟨s, List.mem_cons_self, hs.2⟩]; exact gr_single G x c s
      · rw [if_neg hs]
        split_ifs with hy
        · have hy : G.Inc s y := by simpa [Hits] using hy
          refine (FinProd.prob_mono _ fun ω h => ?_).trans_eq (FinProd.prob_false _)
          rcases h with ⟨_, h, _⟩ | ⟨h, _⟩
          · exact hs ⟨h, hy⟩
          · exact h
        · exact le_rfl
    refine h1.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (#{s | G.Inc s x ∧ G.Inc s y} : ℝ) ≤ 1 := by
      exact_mod_cast card_le_one.mpr fun f hf g hg => by
        simp only [mem_filter, mem_univ, true_and] at hf hg
        exact G.eq_of_inc hxy hf.1 hf.2 hg.1 hg.2
    exact mul_le_of_le_one_left (by positivity) h2
  | succ m ih =>
    have h1 : listSum E (m + 1 + 1) (fun S => if Hits G y S then gr (R := R) G x c q0 q1 S else 0) ≤
        listSum E (m + 1) fun T => 16 * R ^ 2 * (m + 1) ^ 2 * (if Hits G y T then gr (R := R) G x c q0 q1 T else 0) +
          8 * R ^ 2 * (m + 1) ^ 2 * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T := by
      change listSum E (m + 1) (fun T => ∑ s, if Hits G y (s :: T) then gr (R := R) G x c q0 q1 (s :: T) else 0) ≤ _
      refine listSum_mono fun T hT => ?_
      have hT0 : T ≠ [] := by rintro rfl; simp at hT
      have h3 := gr_nonneg (R := R) (q0 := q0) (q1 := q1) G x c T
      by_cases hy : Hits G y T
      · rw [if_pos hy]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        have h4 : ∑ s, (if Hits G y (s :: T) then gr (R := R) G x c q0 q1 (s :: T) else 0) ≤
            ∑ s, if ∃ u ∈ T, G.Adj s u then T.length * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T else 0 := by
          refine sum_le_sum fun s _ => ?_
          have h9 : Hits G y (s :: T) := hy.imp fun u hu => ⟨List.mem_cons_of_mem _ hu.1, hu.2⟩
          rw [if_pos h9]
          exact gr_cons G x c s hT0
        refine h4.trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, hT]
        have h2 : (#{s | ∃ u ∈ T, G.Adj s u} : ℝ) ≤ (m + 1 : ℕ) * (4 * a) := by
          rw [← hT]; exact_mod_cast card_next h T
        calc _ ≤ ((m + 1 : ℕ) * (4 * a) : ℝ) * (((m + 1 : ℕ) : ℝ) * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 16 * R ^ 2 * (m + 1) ^ 2 * gr (R := R) G x c q0 q1 T * (a * (Fintype.card κ : ℝ)⁻¹) := by push_cast; ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hap
      · rw [if_neg hy, mul_zero, zero_add]
        have h4 : ∑ s, (if Hits G y (s :: T) then gr (R := R) G x c q0 q1 (s :: T) else 0) ≤
            ∑ s, if (∃ u ∈ T, G.Adj s u) ∧ G.Inc s y then
              T.length * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T else 0 := by
          refine sum_le_sum fun s _ => ?_
          have h5 := gr_cons (R := R) (q0 := q0) (q1 := q1) G x c s hT0
          by_cases hs : Hits G y (s :: T)
          · have hs' : G.Inc s y := by
              obtain ⟨u, hu, h6⟩ := hs
              rcases List.mem_cons.mp hu with rfl | hu
              · exact h6
              · exact absurd ⟨u, hu, h6⟩ hy
            rw [if_pos hs]
            by_cases h7 : ∃ u ∈ T, G.Adj s u
            · rw [if_pos ⟨h7, hs'⟩]; rwa [if_pos h7] at h5
            · rw [if_neg fun h8 => h7 h8.1]; rwa [if_neg h7] at h5
          · rw [if_neg hs]; split_ifs <;> positivity
        refine h4.trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, hT]
        have h2 : (#{s | (∃ u ∈ T, G.Adj s u) ∧ G.Inc s y} : ℝ) ≤ (m + 1 : ℕ) * 2 := by
          rw [← hT]; exact_mod_cast card_next_hit T hy
        calc _ ≤ ((m + 1 : ℕ) * 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * (4 * R ^ 2) * (Fintype.card κ : ℝ)⁻¹ * gr (R := R) G x c q0 q1 T) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by push_cast; ring
    rw [listSum_add, listSum_mul, listSum_mul] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 16 * R ^ 2 * (m + 1) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left (weight_all (R := R) (q0 := q0) (q1 := q1) h hp x c m)
      (by positivity : (0 : ℝ) ≤ 8 * R ^ 2 * (m + 1) ^ 2 * (Fintype.card κ : ℝ)⁻¹)
    unfold cB
    linarith

/-! ### The covariance -/

/-- The constant in the covariance; it depends only on the number of rounds. -/
def covConst (R : ℕ) : ℝ := R * ∑ m ∈ range (2 * R + 1), (m + 1) * cB R m

/-- The proposals after the replacement of the variables in `T`. -/
lemma pal_mix (T : Finset ((E × Fin R) ⊕ (V × κ))) (ω : (double (space R E q q0 q1)).Outcome) (f : E) (j : Fin R) :
    pal ω f (props (mix (P := space R E q q0 q1) T ω) (f, j)) := by
  by_cases h : (Sum.inl (f, j) : (E × Fin R) ⊕ (V × κ)) ∈ T
  · exact ⟨true, j, (if_pos h).symm⟩
  · exact ⟨false, j, (if_neg h).symm⟩

/-- Replacing a proposal of `e` changes only the proposals of `e`. -/
lemma mix_insert_props {T : Finset ((E × Fin R) ⊕ (V × κ))} {e : E} {i : Fin R} (ω : (double (space R E q q0 q1)).Outcome) {f : E}
    (hf : f ≠ e) (j : Fin R) :
    props (mix (P := space R E q q0 q1) T ω) (f, j) = props (mix (P := space R E q q0 q1) (insert (.inl (e, i)) T) ω) (f, j) := by
  have h1 : (Sum.inl (f, j) : (E × Fin R) ⊕ (V × κ)) ≠ .inl (e, i) := fun h => hf (congrArg Prod.fst (Sum.inl.inj h))
  have h2 : (Sum.inl (f, j) : (E × Fin R) ⊕ (V × κ)) ∈ insert (.inl (e, i)) T ↔ (Sum.inl (f, j) : (E × Fin R) ⊕ (V × κ)) ∈ T := by
    rw [mem_insert]; exact or_iff_right h1
  by_cases h : (Sum.inl (f, j) : (E × Fin R) ⊕ (V × κ)) ∈ T
  · exact (if_pos h).trans (if_pos (h2.mpr h)).symm
  · exact (if_neg h).trans (if_neg fun h3 => h (h2.mp h3)).symm

/-- Replacing a proposal does not change the labels. -/
lemma mix_insert_label {T : Finset ((E × Fin R) ⊕ (V × κ))} {v : (E × Fin R) ⊕ (V × κ)} (ω : (double (space R E q q0 q1)).Outcome)
    {l : V × κ} (hl : v ≠ .inr l) :
    label (mix (P := space R E q q0 q1) T ω) l = label (mix (P := space R E q q0 q1) (insert v T) ω) l := by
  have h2 : (Sum.inr l : (E × Fin R) ⊕ (V × κ)) ∈ insert v T ↔ (Sum.inr l : (E × Fin R) ⊕ (V × κ)) ∈ T := by
    rw [mem_insert]; exact or_iff_right hl.symm
  by_cases h : (Sum.inr l : (E × Fin R) ⊕ (V × κ)) ∈ T
  · exact (if_pos h).trans (if_pos (h2.mpr h)).symm
  · exact (if_neg h).trans (if_neg fun h3 => h (h2.mp h3)).symm

/-- Replacing a label does not change the proposals. -/
lemma mix_insert_inr {T : Finset ((E × Fin R) ⊕ (V × κ))} {l : V × κ} (ω : (double (space R E q q0 q1)).Outcome) :
    props (mix (P := space R E q q0 q1) T ω) = props (mix (P := space R E q q0 q1) (insert (.inr l) T) ω) := by
  funext j
  have h2 : (Sum.inl j : (E × Fin R) ⊕ (V × κ)) ∈ insert (.inr l) T ↔ (Sum.inl j : (E × Fin R) ⊕ (V × κ)) ∈ T := by
    rw [mem_insert]; exact or_iff_right (by simp)
  by_cases h : (Sum.inl j : (E × Fin R) ⊕ (V × κ)) ∈ T
  · exact (if_pos h).trans (if_pos (h2.mpr h)).symm
  · exact (if_neg h).trans (if_neg fun h3 => h (h2.mp h3)).symm

open Classical in
/-- If the replacement of one variable changes the activity of `x`, then it is the label of `(x, c)`, or a proposal of an arc `e`
from which a walk in the conflict graph leads to an arc at `x` with the proposal `c`. -/
lemma ind_change {φ : V → State → Λ → Prop} {x : V} {c : κ} {T : Finset ((E × Fin R) ⊕ (V × κ))} {v : (E × Fin R) ⊕ (V × κ)}
    {ω : (double (space R E q q0 q1)).Outcome}
    (h : ¬ (Active G c φ x (mix (P := space R E q q0 q1) T ω) ↔ Active G c φ x (mix (P := space R E q q0 q1) (insert v T) ω))) :
    v = .inr (x, c) ∨ ∃ e i, v = .inl (e, i) ∧ ∃ f, G.Inc f x ∧ pal ω f c ∧ Reach (Conf G (pal ω)) R e f := by
  rcases v with ⟨e, i⟩ | l
  · refine Or.inr ⟨e, i, rfl, state_reach (fun f j => pal_mix T ω f j) (fun f j => pal_mix _ ω f j)
      (fun f hf j => mix_insert_props (i := i) ω hf j) fun hs => h ?_⟩
    unfold Active
    rw [hs, mix_insert_label (v := .inl (e, i)) ω (by simp)]
  · by_cases hl : l = (x, c)
    · exact Or.inl (congrArg _ hl)
    · refine absurd ?_ h
      unfold Active
      rw [mix_insert_inr (l := l) ω, mix_insert_label (v := .inr l) ω fun h1 => hl (Sum.inr.inj h1)]

/-- **(L7) The covariance.** -/
theorem covariance (h : G.DegLE a) (hp : a ≤ Fintype.card κ) (c : κ) (φ φ' : V → State → Λ → Prop) {x y : V} (hxy : x ≠ y) :
    |(space R E q q0 q1).prob (fun ω => Active G c φ x ω ∧ Active G c φ' y ω) -
      (space R E q q0 q1).prob (Active G c φ x) * (space R E q q0 q1).prob (Active G c φ' y)| ≤
        covConst R / Fintype.card κ := by
  classical
  let B : (E × Fin R) ⊕ (V × κ) → (double (space R E q q0 q1)).Outcome → Prop
    | .inl v => fun ω => ∃ m ∈ range (2 * R + 1), ∃ S : List E, S.length = m + 1 ∧ (Grow G (pal ω) x c S ∧ Hits G y S ∧ v.1 ∈ S)
    | .inr _ => fun _ => False
  have h1 := cov_le (P := space R E q q0 q1) (H := fun ω => if Active G c φ x ω then 1 else 0)
    (H' := fun ω => if Active G c φ' y ω then 1 else 0) (fun ω => by split_ifs <;> norm_num)
    (fun ω => by split_ifs <;> norm_num) B fun v T ω hv h2 h3 => by
      have h4 := ind_change (T := ∅) (v := v) (ω := ω) (φ := φ) (x := x) (c := c) (G := G) fun h5 => h2 (if_congr h5 rfl rfl)
      have h5 := ind_change (T := T) (v := v) (ω := ω) (φ := φ') (x := y) (c := c) (G := G) fun h5 => h3 (if_congr h5 rfl rfl)
      rcases h4 with rfl | ⟨e, i, rfl, f, hf, hfc, hr⟩
      · rcases h5 with h5 | ⟨e, i, h5, _⟩
        · exact absurd (congrArg Prod.fst (Sum.inr.inj h5)) hxy
        · exact absurd h5 (by simp)
      · rcases h5 with h5 | ⟨e', i', h5, f', hf', hfc', hr'⟩
        · exact absurd h5 (by simp)
        · obtain rfl : e = e' := congrArg Prod.fst (Sum.inl.inj h5)
          obtain ⟨T1, g1, g2, g3, g4⟩ := grow_reach (G := G) (W := pal ω) (x := x) (c := c) (T := [f])
            (Or.inl ⟨rfl, hf, hfc⟩) List.mem_cons_self (hr.symm Conf.symm)
          obtain ⟨T2, k1, k2, k3, k4⟩ := grow_reach g1 g3 hr'
          rw [List.length_singleton] at g4
          have h6 : T2 ≠ [] := by rintro rfl; exact k1
          have h7 := List.length_pos_iff.mpr h6
          exact ⟨T2.length - 1, mem_range.mpr (by omega), T2, by omega, k1, ⟨f', k3, hf'⟩, k2 _ g3⟩
  rw [FinProd.prob_eq_expect, FinProd.prob_eq_expect, FinProd.prob_eq_expect]
  have h2 : (space R E q q0 q1).expect (fun ω => if Active G c φ x ω ∧ Active G c φ' y ω then (1 : ℝ) else 0) =
      (space R E q q0 q1).expect fun ω => (if Active G c φ x ω then (1 : ℝ) else 0) * if Active G c φ' y ω then 1 else 0 :=
    FinProd.expect_congr _ fun ω => by by_cases h3 : Active G c φ x ω <;> by_cases h4 : Active G c φ' y ω <;> simp [h3, h4]
  rw [h2]
  refine h1.trans ?_
  change ∑ v : (E × Fin R) ⊕ (V × κ), (double (space R E q q0 q1)).prob (B v) ≤ _
  rw [Fintype.sum_sum_type]
  have h3 : ∑ l : V × κ, (double (space R E q q0 q1)).prob (B (.inr l)) = 0 := sum_eq_zero fun l _ => FinProd.prob_false _
  rw [h3, add_zero, Fintype.sum_prod_type]
  have h4 (e : E) : ∑ i : Fin R, (double (space R E q q0 q1)).prob (B (.inl (e, i))) ≤ R * ∑ m ∈ range (2 * R + 1),
      listSum E (m + 1) fun S => (double (space R E q q0 q1)).prob fun ω => Grow G (pal ω) x c S ∧ Hits G y S ∧ e ∈ S := by
    have h5 (i : Fin R) : (double (space R E q q0 q1)).prob (B (.inl (e, i))) ≤ ∑ m ∈ range (2 * R + 1),
        listSum E (m + 1) fun S => (double (space R E q q0 q1)).prob fun ω => Grow G (pal ω) x c S ∧ Hits G y S ∧ e ∈ S :=
      (ProbTools.prob_exists_le _ _ _).trans (sum_le_sum fun m _ =>
        prob_list_le (double (space R E q q0 q1)) (m := m + 1) fun S ω => Grow G (pal ω) x c S ∧ Hits G y S ∧ e ∈ S)
    refine (sum_le_card_nsmul _ _ _ fun i _ => h5 i).trans_eq ?_
    simp
  refine (sum_le_sum fun e _ => h4 e).trans ?_
  rw [← mul_sum, sum_comm, covConst, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
  rw [sum_div]
  refine sum_le_sum fun m _ => ?_
  rw [listSum_sum]
  have h5 : listSum E (m + 1) (fun S => ∑ e, (double (space R E q q0 q1)).prob fun ω => Grow G (pal ω) x c S ∧ Hits G y S ∧ e ∈ S) ≤
      listSum E (m + 1) fun S => (m + 1) * if Hits G y S then gr (R := R) G x c q0 q1 S else 0 := by
    refine listSum_mono fun S hS => ?_
    have h6 : ∀ e, ((double (space R E q q0 q1)).prob fun ω => Grow G (pal ω) x c S ∧ Hits G y S ∧ e ∈ S) ≤
        if e ∈ S then (if Hits G y S then gr (R := R) G x c q0 q1 S else 0) else 0 := by
      intro e
      split_ifs with h7 h8
      · exact FinProd.prob_mono _ fun ω h => h.1
      · exact (FinProd.prob_mono _ fun ω h => h8 h.2.1).trans_eq (FinProd.prob_false _)
      · exact (FinProd.prob_mono _ fun ω h => h7 h.2.2).trans_eq (FinProd.prob_false _)
    refine (sum_le_sum fun e _ => h6 e).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by split_ifs; exacts [gr_nonneg G x c S, le_rfl])
    have h7 : ({e | e ∈ S} : Finset E) = S.toFinset := by ext; simp
    rw [h7]
    calc (#S.toFinset : ℝ) ≤ S.length := by exact_mod_cast S.toFinset_card_le
      _ = m + 1 := by rw [hS]; push_cast; ring
  rw [listSum_mul] at h5
  refine h5.trans ?_
  rw [mul_div_assoc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (weight_hit h hp hxy c m) (by positivity)

end Decomp.Color
