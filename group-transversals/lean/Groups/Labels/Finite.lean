module

public import Groups.Labels.Build

/-!
# Lists of balanced operations, fifth part: the data, from the alphabet and the carries
-/

@[expose] public section

namespace Groups.Labels

open Finset

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_blocks {K X : Type} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X] (p : K × X → Prop) [DecidablePred p]
    {m : ℝ} (h : ∀ k, ((univ.filter fun x => p (k, x)).card : ℝ) ≤ m) :
    ((univ.filter p).card : ℝ) ≤ Fintype.card K * m := by
  have e : (univ.filter p).card = ∑ k, (univ.filter fun x => p (k, x)).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
  rw [e, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun k _ => h k

/-- The number of rectangles with a given row. -/
theorem rowUses_le {K X : Type} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X] {sg : ι × (K × X) → ℤ}
    {Φ : Finset (ι × (K × X))} {C m : ℝ} {l : Finset (Rect ι (K × X))} (hC : 0 ≤ C) (h : BlockList sg Φ C m l) (i : ι) :
    (rowUses l i : ℝ) ≤ Fintype.card K * m * C := by
  classical
  set V := univ.filter fun v => 0 < uses l (i, v) with hV
  have sub : (l.filter fun r => r.1.1 = i ∨ r.2.1 = i) ⊆ V.biUnion fun v => l.filter fun r => r.Pos (i, v) ∨ r.Neg (i, v) := by
    intro r hr
    obtain ⟨hr, e⟩ := mem_filter.1 hr
    obtain ⟨v, hv⟩ : ∃ v, r.Pos (i, v) := by
      rcases e with rfl | rfl
      exacts [⟨r.1.2, Or.inl rfl⟩, ⟨r.2.2, Or.inr rfl⟩]
    have m : r ∈ l.filter fun r => r.Pos (i, v) ∨ r.Neg (i, v) := mem_filter.2 ⟨hr, Or.inl hv⟩
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨r, m⟩⟩, m⟩
  have c := (card_le_card sub).trans card_biUnion_le
  have c' : (rowUses l i : ℝ) ≤ ∑ v ∈ V, (uses l (i, v) : ℝ) := by exact_mod_cast c
  refine c'.trans ((sum_le_sum fun v _ => h.uses (i, v)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_blocks _ (h.row i)) hC

/-- The number of occurrences which touch a row. -/
theorem touch_le (B : Base M ι) {L₀ σ d R : ℕ} (hA : ∀ i, rowUses B.A i ≤ L₀) (hS : Fintype.card B.S ≤ σ)
    (hR : ∀ w, ∑ s, (B.wf w s).natAbs ≤ R) (hd : ∀ i, (univ.filter fun w => B.ws w = i ∨ B.wt w = i).card ≤ d) (i : ι) :
    (touch B i).card ≤ L₀ * σ + d * R := by
  classical
  have sub : touch B i ⊆ (univ.filter fun ω => i = B.r1 ω ∨ i = B.r2 ω).sigma fun ω => (univ : Finset (B.Un ω)) := by
    intro o ho
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, B.sn_ne_zero.1 (mem_filter.1 ho).2⟩, mem_univ _⟩
  refine (card_le_card sub).trans ?_
  rw [card_sigma]
  have un : ∀ ω, (univ : Finset (B.Un ω)).card = ∑ s, (B.f ω s).natAbs := by
    intro ω
    rw [card_univ, Fintype.card_sigma]; simp
  simp only [un]
  have split : ∑ ω ∈ univ.filter (fun ω => i = B.r1 ω ∨ i = B.r2 ω), ∑ s, (B.f ω s).natAbs =
      ∑ r ∈ univ.filter (fun r : {r // r ∈ B.A} => i = B.r1 (.inl r) ∨ i = B.r2 (.inl r)), ∑ s, (B.f (.inl r) s).natAbs +
        ∑ w ∈ univ.filter (fun w : B.W => i = B.r1 (.inr w) ∨ i = B.r2 (.inr w)), ∑ s, (B.f (.inr w) s).natAbs := by
    simp only [sum_filter]
    rw [Fintype.sum_sum_type]
  rw [split]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ σ fun r _ => ?_).trans ?_
    · refine le_trans ?_ hS
      rw [← card_univ, card_eq_sum_ones]
      refine sum_le_sum fun s _ => ?_
      unfold Base.f; dsimp only; split_ifs <;> simp
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ (le_trans ?_ (hA i))
      refine card_le_card_of_injOn (fun r => r.1) (fun r hr => ?_) Subtype.val_injective.injOn
      exact mem_coe.2 (mem_filter.2 ⟨r.2, (mem_filter.1 (mem_coe.1 hr)).2.imp Eq.symm Eq.symm⟩)
  · refine (sum_le_card_nsmul _ _ R fun w _ => hR w).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun w hw => ?_) (hd i))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.imp Eq.symm Eq.symm⟩

/-! ## The base -/

section Make

variable {S : Type} [Fintype S] [DecidableEq S] {val : S → M.H} {dig : M.H → Finset S} (hdig : ∀ h, ∑ s ∈ dig h, val s = h)
  {N : ℕ} {zp zm : S × Fin N → M.α} (inj : Function.Injective (Sum.elim zp zm)) (zval : ∀ P, M.π (zp P) - M.π (zm P) = val P.1)
  {sg : ι × M.Nam → ℤ} (hsg : ∀ i x, sg (i, (2, x)) = 0) {Φ : Finset (ι × M.Nam)} {C m : ℝ} {l : Finset (Rect ι M.Nam)}
  (hl : BlockList sg Φ C m l) {rel : S → S → ℤ} (hrel : ∀ r, ∑ s, rel r s • val s = 0) {A : Type} [Fintype A] [DecidableEq A]
  {s t : A → ι} (hst : ∀ e, s e ≠ t e)

/-- The carries are the pairs (relation, arc). -/
@[reducible] def mk : Base M ι where
  S := S
  val := val
  dig := dig
  dig_sum := hdig
  N := N
  zp := zp
  zm := zm
  inj := inj
  zval := zval
  A := l
  A_ok := hl.ok
  A_side r hr := ⟨hl.same r hr, fun e => by
    obtain ⟨i, x, h⟩ := hl.block r hr
    rw [e] at h; exact h (hsg i x)⟩
  W := S × A
  ws w := s w.2
  wt w := t w.2
  ws_ne w := hst w.2
  wf w := rel w.1
  wf_val w := hrel w.1

theorem mk_deg {d : ℕ} (hd : ∀ i, (univ.filter fun e => s e = i ∨ t e = i).card ≤ d) (i : ι) :
    (univ.filter fun w : S × A => s w.2 = i ∨ t w.2 = i).card ≤ Fintype.card S * d := by
  have e : (univ.filter fun w : S × A => s w.2 = i ∨ t w.2 = i) = univ ×ˢ univ.filter fun e => s e = i ∨ t e = i := by
    ext w; simp
  rw [e, card_product, card_univ]
  exact Nat.mul_le_mul_left _ (hd i)

/-- The carries cancel every table of digits with small entries, label zero in each row, and column sums zero. -/
theorem mk_carry {co : (S → ℤ) → S → ℤ} (hco : ∀ v : S → ℤ, ∑ s, v s • val s = 0 → (∀ s, ∑ r, co v r * rel r s = v s) ∧
      ∀ B : ℤ, (∀ s, |v s| ≤ B) → ∀ r, |co v r| ≤ 5 * B)
    (hadd : ∀ v v' : S → ℤ, ∑ s, v s • val s = 0 → ∑ s, v' s • val s = 0 → co (v + v') = co v + co v') {B : ℕ} {L₀ : ℤ}
    (hB : 5 * L₀ ≤ B) (hc : ∀ c : ι → ℤ, (∀ i, |c i| ≤ B) → ∑ i, c i = 0 →
      ∃ Q : Finset A, ∀ i, ∑ e ∈ Q, ((if i = s e then 1 else 0) - if i = t e then 1 else 0) = c i)
    (w : ι → S → ℤ) (h1 : ∀ i, ∑ s, w i s • val s = 0) (h2 : ∀ s, ∑ i, w i s = 0) (h3 : ∀ i s, |w i s| ≤ L₀) :
    ∃ Q : Finset (S × A), ∀ i x, ∑ e ∈ Q, rel e.1 x * ((if i = s e.2 then 1 else 0) - if i = t e.2 then 1 else 0) = -w i x := by
  classical
  have h1' : ∀ i, ∑ s, (-w i) s • val s = 0 := fun i => by
    simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, h1 i, neg_zero]
  have ev0 : ∑ s, (0 : S → ℤ) s • val s = 0 := by simp
  have co0 : co 0 = 0 := by
    have := hadd 0 0 ev0 ev0
    rw [add_zero] at this
    exact left_eq_add.1 this
  have cosum : ∀ Q : Finset ι, ∑ s, (∑ i ∈ Q, -w i) s • val s = 0 ∧ co (∑ i ∈ Q, -w i) = ∑ i ∈ Q, co (-w i) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp [co0]
    | insert i Q hi ih =>
      rw [sum_insert hi, sum_insert hi]
      refine ⟨?_, by rw [hadd _ _ (h1' i) ih.1, ih.2]⟩
      simp only [Pi.add_apply, add_smul, sum_add_distrib]
      rw [h1' i, ih.1, add_zero]
  have c2 : ∀ r, ∑ i, co (-w i) r = 0 := by
    intro r
    have e : ∑ i, -w i = 0 := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.neg_apply, sum_neg_distrib, h2 x, neg_zero, Pi.zero_apply]
    have := congrFun (cosum univ).2 r
    rw [e, co0, Finset.sum_apply] at this
    exact this.symm
  have q : ∀ r, ∃ Q : Finset A, ∀ i, ∑ e ∈ Q, ((if i = s e then 1 else 0) - if i = t e then 1 else 0) = co (-w i) r := by
    intro r
    refine hc (fun i => co (-w i) r) (fun i => ?_) (c2 r)
    refine ((hco (-w i) (h1' i)).2 L₀ (fun x => ?_) r).trans hB
    rw [Pi.neg_apply, abs_neg]; exact h3 i x
  choose Q hQ using q
  refine ⟨univ.filter fun e => e.2 ∈ Q e.1, fun i x => ?_⟩
  rw [sum_filter, Fintype.sum_prod_type]
  have e : ∀ r, ∑ e : A, (if e ∈ Q r then rel r x * ((if i = s e then 1 else 0) - if i = t e then 1 else 0) else 0) =
      rel r x * co (-w i) r := by
    intro r
    rw [sum_ite_mem, univ_inter, ← mul_sum, hQ r i]
  rw [sum_congr rfl fun r _ => e r]
  have := (hco (-w i) (h1' i)).1 x
  rw [Pi.neg_apply] at this
  rw [← this]
  exact sum_congr rfl fun r _ => mul_comm _ _

end Make

end Groups.Labels
