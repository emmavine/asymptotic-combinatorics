module

public import IndepGray.Counterexample.Entropy

/-!
# Counting lemmas

* `log_factorial_le`, `le_log_factorial` : `log k! = k log k - k` up to `2 log (k+1) + 1`;
* `card_avoid_le` : number of permutations sending a set `S` outside a set `T`;
* `card_type_le` : number of functions with prescribed numbers of values of each kind;
* `chain_sum_le` : weighted count of words with no left letter followed by a right letter.
-/

@[expose] public section

namespace IndepGray

open Real Finset

theorem le_log_factorial (k : ℕ) : L k - k ≤ log (k.factorial) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := pow_div_factorial_le_exp (x := (k : ℝ)) hk'.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have := log_le_log (by positivity) h
  rw [log_exp, log_div (by positivity) hf.ne', log_pow] at this
  unfold L; linarith

theorem log_factorial_le (k : ℕ) : log (k.factorial) ≤ L k - k + 2 * log (k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (0 : ℝ) < k + 1 := by positivity
    have h2 : (0 : ℝ) < k + 1 + 1 := by positivity
    rw [Nat.factorial_succ]; push_cast
    rw [log_mul h1.ne' (by exact_mod_cast k.factorial_ne_zero)]
    have a1 : (k : ℝ) * log k + k / (k + 1) ≤ k * log (k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have := one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 1) / k) (by positivity)
      rw [log_div h1.ne' hk'.ne', inv_div] at this
      have h3 := mul_le_mul_of_nonneg_left this hk'.le
      have h4 : (k : ℝ) * (1 - k / (k + 1)) = k / (k + 1) := by field_simp; ring
      linarith
    have a2 : 1 / ((k : ℝ) + 1 + 1) ≤ log (k + 1 + 1) - log (k + 1) := by
      have := one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 1 + 1) / (k + 1)) (by positivity)
      rw [log_div h2.ne' h1.ne', inv_div] at this
      have h4 : 1 - ((k : ℝ) + 1) / (k + 1 + 1) = 1 / (k + 1 + 1) := by field_simp; ring
      linarith
    have a3 : 1 - (k : ℝ) / (k + 1) ≤ 2 * (1 / (k + 1 + 1)) := by
      have : 1 - (k : ℝ) / (k + 1) = 1 / (k + 1) := by field_simp; ring
      rw [this, mul_one_div, div_le_div_iff₀ h1 h2]
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    unfold L at ih ⊢
    nlinarith

section Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutations sending `S` outside `T`. -/
def avoid (S T : Finset α) : Finset (Equiv.Perm α) := univ.filter fun σ => ∀ x ∈ S, σ x ∉ T

theorem card_fix (S : Finset α) :
    (univ.filter fun σ : Equiv.Perm α => ∀ x ∈ S, σ x = x).card
      = (Fintype.card α - S.card).factorial := by
  have e := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a : α => a ∉ S))
  rw [Fintype.card_perm] at e
  have h1 : Fintype.card {a : α // a ∉ S} = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [h1] at e
  rw [e, Fintype.card_subtype]
  congr 1; ext σ; simp

theorem card_avoid_desc (S T : Finset α) :
    (avoid S T).card ≤
      (Fintype.card α - S.card).factorial * (Fintype.card α - T.card).descFactorial S.card := by
  classical
  let f : Equiv.Perm α → (S → α) := fun σ x => σ x
  have h1 := card_le_mul_card_image (f := f) (avoid S T) (Fintype.card α - S.card).factorial ?_
  · refine h1.trans (Nat.mul_le_mul_left _ ?_)
    have h2 : Fintype.card (S ↪ {a : α // a ∉ T}) =
        (Fintype.card α - T.card).descFactorial S.card := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_subtype_compl,
        Fintype.card_coe]
    rw [← h2, ← card_univ]
    refine (card_le_card (t := univ.image fun (g : S ↪ {a : α // a ∉ T}) (x : S) => (g x : α))
      ?_).trans card_image_le
    intro g hg
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hg
    simp only [avoid, mem_filter, mem_univ, true_and] at hσ
    refine mem_image.2 ⟨⟨fun x => ⟨σ x, hσ x x.2⟩, fun x y hxy => ?_⟩, mem_univ _, rfl⟩
    exact Subtype.ext (σ.injective (congrArg Subtype.val hxy))
  · intro g hg
    obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.1 hg
    rw [← card_fix S]
    refine card_le_card_of_injOn (fun σ => σ₀⁻¹ * σ) ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      intro x hx
      have := congrFun hσ.2 ⟨x, hx⟩
      simp only [f] at this
      rw [Equiv.Perm.mul_apply, this]; exact σ₀.symm_apply_apply x
    · intro a _ b _ hab; exact mul_left_cancel hab

/-- Avoiding a nonempty amount of permutations needs room. -/
theorem room_of_mem_avoid {S T : Finset α} {σ : Equiv.Perm α} (h : σ ∈ avoid S T) :
    S.card + T.card ≤ Fintype.card α := by
  simp only [avoid, mem_filter, mem_univ, true_and] at h
  have hd : Disjoint (S.map σ.toEmbedding) T := by
    rw [disjoint_left]; intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact h y hy
  rw [← card_map σ.toEmbedding (s := S), ← card_union_of_disjoint hd]
  exact card_le_univ _

/-- The bound in logarithmic form; `T'` may miss one element of `T`. -/
theorem card_avoid_le (S T T' : Finset α) (hT : T' ⊆ T) (hT' : T.card ≤ T'.card + 1)
    {n s t : ℕ} (hn : Fintype.card α = n) (hs : S.card = s) (ht : T.card = t) (h : s + t ≤ n) :
    ((avoid S T').card : ℝ) ≤ n.factorial *
      exp (L (n - s) + L (n - t) - L n - L (n - s - t) + 5 * log (n + 1) + 2) := by
  have h1 := card_avoid_desc S T'
  rw [hn, hs] at h1
  have h2 : (avoid S T').card * (n - s - t).factorial ≤
      (n + 1) * ((n - s).factorial * (n - t).factorial) := by
    have hle := card_le_card hT
    rcases Nat.lt_or_ge T'.card T.card with hlt | hge
    · have e : T'.card = t - 1 := by omega
      have ht1 : 1 ≤ t := by omega
      have d := Nat.factorial_mul_descFactorial (n := n - T'.card) (k := s) (by omega)
      have e1 : n - T'.card - s = (n - s - t) + 1 := by omega
      have e2 : n - T'.card = (n - t) + 1 := by omega
      rw [e1, Nat.factorial_succ] at d
      have e3 : (n - T'.card).factorial = (n - t + 1) * (n - t).factorial := by
        rw [e2, Nat.factorial_succ]
      rw [e3] at d
      have : (n - s - t).factorial * (n - T'.card).descFactorial s ≤
          (n + 1) * (n - t).factorial := by
        calc _ ≤ (n - s - t + 1) * (n - s - t).factorial * (n - T'.card).descFactorial s := by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
          _ = (n - t + 1) * (n - t).factorial := d
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc _ ≤ (n - s).factorial * (n - T'.card).descFactorial s * (n - s - t).factorial :=
            Nat.mul_le_mul_right _ h1
        _ = (n - s).factorial * ((n - s - t).factorial * (n - T'.card).descFactorial s) := by ring
        _ ≤ (n - s).factorial * ((n + 1) * (n - t).factorial) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    · have e : T'.card = t := by omega
      have d := Nat.factorial_mul_descFactorial (n := n - t) (k := s) (by omega)
      rw [show n - t - s = n - s - t by omega] at d
      rw [e] at h1
      calc _ ≤ (n - s).factorial * (n - t).descFactorial s * (n - s - t).factorial :=
            Nat.mul_le_mul_right _ h1
        _ = 1 * ((n - s).factorial * ((n - s - t).factorial * (n - t).descFactorial s)) := by ring
        _ ≤ _ := by rw [d]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : ((avoid S T').card : ℝ) * (n - s - t).factorial ≤
      (n + 1) * ((n - s).factorial * (n - t).factorial) := by exact_mod_cast h2
  have p1 : (0 : ℝ) < (n - s - t).factorial := by exact_mod_cast Nat.factorial_pos _
  have p2 : (0 : ℝ) < (n - s).factorial := by exact_mod_cast Nat.factorial_pos _
  have p3 : (0 : ℝ) < (n - t).factorial := by exact_mod_cast Nat.factorial_pos _
  have p4 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  have p5 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← le_div_iff₀ p1] at h3
  refine h3.trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) p1.ne',
    log_mul p5.ne' (by positivity), log_mul p2.ne' p3.ne', log_mul p4.ne' (exp_pos _).ne', log_exp]
  have b1 := log_factorial_le (n - s)
  have b2 := log_factorial_le (n - t)
  have b3 := le_log_factorial n
  have b4 := le_log_factorial (n - s - t)
  have c1 : log (((n - s : ℕ) : ℝ) + 1) ≤ log (n + 1) :=
    log_le_log (by positivity) (by have : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
                                   linarith)
  have c2 : log (((n - t : ℕ) : ℝ) + 1) ≤ log (n + 1) :=
    log_le_log (by positivity) (by have : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
                                   linarith)
  have e1 : ((n - s : ℕ) : ℝ) = n - s := by rw [Nat.cast_sub (by omega)]
  have e2 : ((n - t : ℕ) : ℝ) = n - t := by rw [Nat.cast_sub (by omega)]
  have e3 : ((n - s - t : ℕ) : ℝ) = n - s - t := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [e1] at b1 c1; rw [e2] at b2 c2; rw [e3] at b4
  linarith

end Perm

section Types

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- If every member `f` of a family has `∏ w (f i) = c > 0` and `∑ w ≤ 1`, there are at most
`1 / c` members. -/
theorem card_type_le (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (h1 : ∑ s, w s ≤ 1) (T : Finset (ι → σ))
    {c : ℝ} (hc : 0 < c) (hT : ∀ f ∈ T, ∏ i, w (f i) = c) : (T.card : ℝ) ≤ 1 / c := by
  rw [le_div_iff₀ hc]
  calc (T.card : ℝ) * c = ∑ f ∈ T, ∏ i, w (f i) := by rw [sum_congr rfl hT]; simp
    _ ≤ ∑ f : ι → σ, ∏ i, w (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun i _ => hw _
    _ = ∏ _i : ι, ∑ s, w s := (Fintype.prod_sum fun _ s => w s).symm
    _ ≤ 1 := by
        rw [prod_const]; exact pow_le_one₀ (sum_nonneg fun s _ => hw s) h1

/-- No left letter is directly followed by a right letter. -/
def Chain (l r : σ → Prop) {n : ℕ} (f : Fin n → σ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), l (f ⟨i, by omega⟩) → ¬ r (f ⟨i + 1, h⟩)

/-- The first letter, if any, is not a right letter. -/
def Head (r : σ → Prop) {n : ℕ} (f : Fin n → σ) : Prop := ∀ h : 0 < n, ¬ r (f ⟨0, h⟩)

omit [Fintype σ] [DecidableEq σ] in
theorem chain_cons (l r : σ → Prop) {n : ℕ} (t : σ) (g : Fin n → σ) :
    Chain l r (Fin.cons t g : Fin (n + 1) → σ) ↔ Chain l r g ∧ (l t → Head r g) := by
  have e0 : ∀ h, (Fin.cons t g : Fin (n + 1) → σ) ⟨0, h⟩ = t :=
    fun h => Fin.cons_zero (α := fun _ => σ) t g
  have e1 : ∀ i h h', (Fin.cons t g : Fin (n + 1) → σ) ⟨i + 1, h⟩ = g ⟨i, h'⟩ :=
    fun i h h' => Fin.cons_succ (α := fun _ => σ) t g ⟨i, h'⟩
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun ht h0 => ?_⟩
    · have := h (i + 1) (by omega)
      rwa [e1 i _ (by omega), e1 (i + 1) _ hi] at this
    · have := h 0 (by omega)
      rw [e0, e1 0 _ h0] at this
      exact this ht
  · rintro ⟨h, h'⟩ i hi
    cases i with
    | zero => rw [e0, e1 0 _ (by omega)]; intro ht; exact h' ht (by omega)
    | succ i => rw [e1 i _ (by omega), e1 (i + 1) _ (by omega)]; exact h i (by omega)

omit [DecidableEq σ] in
theorem sum_cons {n : ℕ} (G : (Fin (n + 1) → σ) → ℝ) :
    ∑ f, G f = ∑ t, ∑ g : Fin n → σ, G (Fin.cons t g) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => σ).sum_comp, Fintype.sum_prod_type]
  rfl

open Classical in
/-- Weighted sum of the words without left-right factor. -/
noncomputable def wQ (w : σ → ℝ) (l r : σ → Prop) (n : ℕ) : ℝ :=
  ∑ f : Fin n → σ, if Chain l r f then ∏ i, w (f i) else 0

open Classical in
/-- The same with a first letter which is not a right letter. -/
noncomputable def wP (w : σ → ℝ) (l r : σ → Prop) (n : ℕ) : ℝ :=
  ∑ f : Fin n → σ, if Chain l r f ∧ Head r f then ∏ i, w (f i) else 0

omit [DecidableEq σ] in
open Classical in
theorem inner_sum (w : σ → ℝ) (l r : σ → Prop) (n : ℕ) (t : σ) :
    (∑ g : Fin n → σ, if Chain l r (Fin.cons t g : Fin (n + 1) → σ) then
      ∏ i, w ((Fin.cons t g : Fin (n + 1) → σ) i) else 0) =
      w t * (if l t then wP w l r n else wQ w l r n) := by
  by_cases ht : l t
  · rw [ite_eq_left ht, wP, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have h : Chain l r (Fin.cons t g : Fin (n + 1) → σ) ↔ Chain l r g ∧ Head r g := by
      rw [chain_cons]; exact and_congr_right fun _ => ⟨fun h => h ht, fun h _ => h⟩
    rw [Fin.prod_univ_succ]
    by_cases hc : Chain l r g ∧ Head r g
    · rw [ite_eq_left (h.2 hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun h' => hc (h.1 h')), ite_eq_right hc, mul_zero]
  · rw [ite_eq_right ht, wQ, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have h : Chain l r (Fin.cons t g : Fin (n + 1) → σ) ↔ Chain l r g := by
      rw [chain_cons]; exact and_iff_left fun h => absurd h ht
    rw [Fin.prod_univ_succ]
    by_cases hc : Chain l r g
    · rw [ite_eq_left (h.2 hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun h' => hc (h.1 h')), ite_eq_right hc, mul_zero]

omit [DecidableEq σ] in
open Classical in
theorem chain_sum_le (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (l r : σ → Prop) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) (h1 : ∑ t, w t * (if l t then u else 1) ≤ 1)
    (h2 : ∑ t, (if r t then 0 else w t * (if l t then u else 1)) ≤ u) (n : ℕ) :
    wQ w l r n ≤ 1 / u ∧ wP w l r n ≤ 1 := by
  induction n with
  | zero =>
    have hC : ∀ f : Fin 0 → σ, Chain l r f := fun f i h => absurd h (by omega)
    have hH : ∀ f : Fin 0 → σ, Head r f := fun f h => absurd h (by omega)
    constructor
    · simp [wQ, hC]; exact (one_le_inv₀ hu).2 hu1
    · simp [wP, hC, hH]
  | succ n ih =>
    have step : ∀ t, w t * (if l t then wP w l r n else wQ w l r n) ≤
        1 / u * (w t * (if l t then u else 1)) := by
      intro t
      by_cases ht : l t
      · rw [ite_eq_left ht, ite_eq_left ht]
        calc w t * wP w l r n ≤ w t * 1 := mul_le_mul_of_nonneg_left ih.2 (hw t)
          _ = _ := by field_simp
      · rw [ite_eq_right ht, ite_eq_right ht]
        calc w t * wQ w l r n ≤ w t * (1 / u) := mul_le_mul_of_nonneg_left ih.1 (hw t)
          _ = _ := by ring
    have hu' : 0 ≤ 1 / u := by positivity
    constructor
    · rw [wQ, sum_cons]
      calc _ = ∑ t, w t * (if l t then wP w l r n else wQ w l r n) :=
            sum_congr rfl fun t _ => inner_sum w l r n t
        _ ≤ ∑ t, 1 / u * (w t * (if l t then u else 1)) := sum_le_sum fun t _ => step t
        _ = 1 / u * ∑ t, w t * (if l t then u else 1) := by rw [mul_sum]
        _ ≤ 1 / u * 1 := mul_le_mul_of_nonneg_left h1 hu'
        _ = 1 / u := mul_one _
    · rw [wP, sum_cons]
      calc _ ≤ ∑ t, 1 / u * (if r t then 0 else w t * (if l t then u else 1)) := by
            refine sum_le_sum fun t _ => ?_
            by_cases hr : r t
            · rw [ite_eq_left hr, mul_zero]
              refine le_of_eq (sum_eq_zero fun g _ => ite_eq_right ?_)
              rintro ⟨-, h⟩
              have := h (by omega)
              rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, Fin.cons_zero] at this
              exact this hr
            · rw [ite_eq_right hr]
              refine le_trans ?_ (step t)
              rw [← inner_sum w l r n t]
              refine sum_le_sum fun g _ => ?_
              by_cases h3 : Chain l r (Fin.cons t g : Fin (n + 1) → σ) ∧
                  Head r (Fin.cons t g : Fin (n + 1) → σ)
              · rw [ite_eq_left h3, ite_eq_left h3.1]
              · rw [ite_eq_right h3]
                split_ifs
                · exact prod_nonneg fun i _ => hw _
                · exact le_rfl
        _ = 1 / u * ∑ t, (if r t then 0 else w t * (if l t then u else 1)) := by rw [mul_sum]
        _ ≤ 1 / u * u := mul_le_mul_of_nonneg_left h2 hu'
        _ = 1 := by field_simp

omit [DecidableEq σ] in
/-- A family of words without left-right factor, all of weight `c`. -/
theorem card_chain_le (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (l r : σ → Prop) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) [DecidablePred l] [DecidablePred r]
    (h1 : ∑ t, w t * (if l t then u else 1) ≤ 1)
    (h2 : ∑ t, (if r t then 0 else w t * (if l t then u else 1)) ≤ u) {n : ℕ}
    (T : Finset (Fin n → σ)) {c : ℝ} (hc : 0 < c) (hT : ∀ f ∈ T, ∏ i, w (f i) = c)
    (hT' : ∀ f ∈ T, Chain l r f) : (T.card : ℝ) ≤ 1 / u / c := by
  classical
  rw [le_div_iff₀ hc]
  refine le_trans ?_ (chain_sum_le w hw l r hu hu1 (by convert h1) (by convert h2) n).1
  calc (T.card : ℝ) * c = ∑ f ∈ T, if Chain l r f then ∏ i, w (f i) else 0 := by
        rw [sum_congr rfl fun f hf => by rw [ite_eq_left (hT' f hf), hT f hf]]; simp
    _ ≤ wQ w l r n := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => ?_
        split_ifs
        · exact prod_nonneg fun i _ => hw _
        · exact le_rfl

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The weight of a function only depends on the numbers of left and right letters. -/
theorem prod_type (l r : σ → Prop) [DecidablePred l] [DecidablePred r]
    (hlr : ∀ s, l s → ¬ r s) (α β γ : ℝ) (f : ι → σ) :
    ∏ i, (if l (f i) then α else if r (f i) then β else γ) =
      α ^ (univ.filter fun i => l (f i)).card * β ^ (univ.filter fun i => r (f i)).card *
        γ ^ (Fintype.card ι - (univ.filter fun i => l (f i)).card -
          (univ.filter fun i => r (f i)).card) := by
  classical
  rw [prod_ite, prod_const, prod_ite, prod_const, prod_const, mul_assoc]
  have e1 : (univ.filter fun i => ¬ l (f i)).filter (fun i => r (f i)) =
      univ.filter fun i => r (f i) := by
    ext i; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h h' => hlr _ h' h
  have e2 : ((univ.filter fun i => ¬ l (f i)).filter fun i => ¬ r (f i)).card =
      Fintype.card ι - (univ.filter fun i => l (f i)).card -
        (univ.filter fun i => r (f i)).card := by
    have a := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => l (f i))
    have b := card_filter_add_card_filter_not (s := univ.filter fun i => ¬ l (f i))
      (fun i => r (f i))
    rw [e1] at b
    rw [card_univ] at a
    omega
  rw [e1, e2]

end Types

end IndepGray
