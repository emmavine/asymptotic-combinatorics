module

public import HamiltonDecompositions.CrossEdges

/-!
# One more cell

`nT A T` is the number of the tuples of matchings whose rows and columns are Hamilton cycles and which have no collision
between two cells of `T`. `step`: adding a cell `b` to `T` multiplies `nT A T` by `exp (-μ) (1 + small)`, up to the number
of the exceptional tuples, which is bounded for the uniform law (`bad_le`).
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om fiber_le sum_fiber)
open TwoFactorizations (mem_regs profiles degMats)
open TwoFactorizations.Cell (halfs mem_halfs cellsH)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {L T : Finset (Ce k)} {τ : Ce k → Perm (Fin N × Fin 2)} {b c : Ce k}
  {σ : Perm (Fin N × Fin 2)}

/-! ## The exceptional tuples -/

/-- The row and the column of a cell. -/
abbrev rL (b : Ce k) : Finset (Ce k) := rowL (ofLex b).1
abbrev cL (b : Ce k) : Finset (Ce k) := colL (ofLex b).2

theorem mem_rL : c ∈ rL b ↔ (ofLex c).1 = (ofLex b).1 := by simp [rL, rowL]
theorem mem_cL : c ∈ cL b ↔ (ofLex c).2 = (ofLex b).2 := by simp [cL, colL]

/-- Too many edges in one of the dense sets. -/
def BadW (A : Fin N → Fin k → Fin k → Fin 3) (d : ℝ) (b c : Ce k) (ε : Fin 2 × Fin 2) (σ : Perm (Fin N × Fin 2)) : Prop :=
  ⌈((Wc A c b ε).card : ℝ) / (cellsH A c).card + d⌉₊ ≤ Xe (Wc A c b ε) (cellsH A c) σ ∨
    ⌈((Wc' A c b ε).card : ℝ) / (cellsH A c).card + d⌉₊ ≤ Xe (Wc' A c b ε) (cellsH A c) σ

/-- Too many edges between vertices joined by the rest of the line. -/
def BadM (A : Fin N → Fin k → Fin k → Fin 3) (r : ℕ) (L : Finset (Ce k)) (b c : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) :
    Prop :=
  2 * r ≤ Xe (E2 A (Mr A L b τ) b c) (cellsH A c) (τ c)

/-- The exceptional tuples. -/
def BadS (A : Fin N → Fin k → Fin k → Fin 3) (d : ℝ) (r : ℕ) (b : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop :=
  ∃ c, Cross c b ∧ ((∃ ε, BadW A d b c ε (τ c)) ∨ BadM A r (rL b) b c τ ∨ BadM A r (cL b) b c τ)

theorem Cross.ne (h : Cross c b) : c ≠ b := fun e => h.1 (by rw [e])

theorem bad_update {d : ℝ} {r : ℕ} : BadS A d r b (Function.update τ b σ) ↔ BadS A d r b τ := by
  unfold BadS
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have h1 : Function.update τ b σ c = τ c := Function.update_of_ne hc.ne _ _
  have h2 : ∀ L, Mr A L b (Function.update τ b σ) = Mr A L b τ := fun L =>
    Mr_congr fun c hc => Function.update_of_ne (mem_erase.1 hc).1 _ _
  unfold BadM
  rw [h1, h2, h2]

theorem filter_or_le {β : Type*} (s : Finset β) (P Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    {_ : DecidablePred fun x => P x ∨ Q x} :
    ((s.filter fun x => P x ∨ Q x).card : ℝ) ≤ (s.filter P).card + (s.filter Q).card := by
  have : s.filter (fun x => P x ∨ Q x) ⊆ s.filter P ∪ s.filter Q := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rw [mem_union, mem_filter, mem_filter]
    exact h2.imp (fun h => ⟨h1, h⟩) fun h => ⟨h1, h⟩
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

theorem filter_ex_le {β γ : Type*} [Fintype γ] (s : Finset β) (P : γ → β → Prop) [∀ c, DecidablePred (P c)]
    {_ : DecidablePred fun x => ∃ c, P c x} :
    ((s.filter fun x => ∃ c, P c x).card : ℝ) ≤ ∑ c, ((s.filter (P c)).card : ℝ) := by
  have : (s.filter fun x => ∃ c, P c x) ⊆ (univ : Finset γ).biUnion fun c => s.filter (P c) := by
    intro x hx
    obtain ⟨h1, c, h2⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩
  exact_mod_cast (card_le_card this).trans card_biUnion_le

theorem card_filter_iff {β : Type*} {s : Finset β} {P Q : β → Prop} {_ : DecidablePred P} {_ : DecidablePred Q}
    (h : ∀ x ∈ s, (P x ↔ Q x)) : (s.filter P).card = (s.filter Q).card := by
  refine congrArg card (ext fun x => ?_)
  rw [mem_filter, mem_filter]
  exact and_congr_right (h x)

/-- An event which has a small probability in the cell `c` whatever the other cells. -/
theorem event_le {P : (Ce k → Perm (Fin N × Fin 2)) → Prop} {ρ : ℝ} (c : Ce k)
    (h : ∀ τ ∈ Om (cellsH A), (((mOn (cellsH A c)).filter fun σ => P (Function.update τ c σ)).card : ℝ) ≤
      ρ * (mOn (cellsH A c)).card) :
    (((Om (cellsH A)).filter P).card : ℝ) ≤ ρ * (Om (cellsH A)).card := by
  have := fiber_le (S := cellsH A) (b := c) (P := P) (Q := fun _ => True) (r := ρ) fun τ hτ => by
    rw [filter_true_of_mem fun _ _ => trivial]; exact h τ hτ
  rwa [filter_true_of_mem fun _ _ => trivial] at this

/-- **The exceptional tuples are rare.** -/
theorem bad_le {d Kmax : ℝ} {r : ℕ} (hd : 8 ≤ d) (hdK : ∀ c, 2 * d ≤ (cellsH A c).card)
    (hK : ∀ c, ((cellsH A c).card : ℝ) ≤ Kmax) (hr : 16 ≤ r) (hrK : ∀ c, 4 * r + 2 ≤ (cellsH A c).card) (b : Ce k) :
    (((Om (cellsH A)).filter (BadS A d r b)).card : ℝ) ≤
      Fintype.card (Ce k) * (8 * Real.exp (-(d ^ 2 / (40 * Kmax))) + 2 * (1 / 2) ^ r) * (Om (cellsH A)).card := by
  set Ω := Om (cellsH A) with hΩ
  set x := Real.exp (-(d ^ 2 / (40 * Kmax))) with hx
  have hW : ∀ c ε, ((Ω.filter fun τ => BadW A d b c ε (τ c)).card : ℝ) ≤ 2 * x * Ω.card := by
    intro c ε
    have hK0 : (0 : ℝ) < (cellsH A c).card := by linarith [hdK c]
    have hxx : Real.exp (-(d ^ 2 / (40 * (cellsH A c).card))) ≤ x := by
      rw [hx]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hK c])
    have htot := Wc_total (A := A) (c := c) (b := b) (ε := ε)
    refine event_le c fun τ _ => ?_
    simp only [Function.update_self]
    unfold BadW
    refine (filter_or_le _ _ _).trans ?_
    have h1 := tail_dense (S := cellsH A c) (Wc_orient (A := A) (c := c) (b := b) (ε := ε)) (d := d)
      (lam := ⌈((Wc A c b ε).card : ℝ) / (cellsH A c).card + d⌉₊)
      (by rw [Ein_Wc]; exact_mod_cast (by omega : 2 * (Wc A c b ε).card ≤ (cellsH A c).card ^ 2)) hd (hdK c)
      (by rw [Ein_Wc]; exact Nat.le_ceil _)
    have h2 := tail_dense (S := cellsH A c) (Wc'_orient (A := A) (c := c) (b := b) (ε := ε)) (d := d)
      (lam := ⌈((Wc' A c b ε).card : ℝ) / (cellsH A c).card + d⌉₊)
      (by rw [Ein_Wc']; exact_mod_cast (by omega : 2 * (Wc' A c b ε).card ≤ (cellsH A c).card ^ 2)) hd (hdK c)
      (by rw [Ein_Wc']; exact Nat.le_ceil _)
    have h3 := mul_le_mul_of_nonneg_right hxx (Nat.cast_nonneg (α := ℝ) (mOn (cellsH A c)).card)
    linarith
  have hM : ∀ L, (L = rL b ∨ L = cL b) → ∀ c, Cross c b →
      ((Ω.filter fun τ => BadM A r L b c τ).card : ℝ) ≤ (1 / 2) ^ r * Ω.card := by
    intro L hL c hc
    have hcL : c ∉ L.erase b := by
      rw [mem_erase]
      rintro ⟨_, h⟩
      rcases hL with rfl | rfl
      · exact hc.1 (mem_rL.1 h)
      · exact hc.2 (mem_cL.1 h)
    refine event_le c fun τ _ => ?_
    have e : ∀ σ, Mr A L b (Function.update τ c σ) = Mr A L b τ := fun σ =>
      Mr_congr fun c' hc' => Function.update_of_ne (fun e => hcL (by rw [← e]; exact hc')) _ _
    unfold BadM
    simp only [e, Function.update_self]
    exact tail_few E2_orient (B := 4) (E2_card _) (by omega) (hrK c)
  have hone : ∀ c, ((Ω.filter fun τ => Cross c b ∧ ((∃ ε, BadW A d b c ε (τ c)) ∨ BadM A r (rL b) b c τ ∨ BadM A r (cL b) b c τ)).card : ℝ) ≤
      (8 * x + 2 * (1 / 2) ^ r) * Ω.card := by
    intro c
    by_cases hc : Cross c b
    · simp only [hc, true_and]
      have h1 : ((Ω.filter fun τ => ∃ ε, BadW A d b c ε (τ c)).card : ℝ) ≤ 8 * x * Ω.card := by
        refine (filter_ex_le Ω _).trans ((sum_le_sum fun ε _ => hW c ε).trans (le_of_eq ?_))
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have h2 : ((Ω.filter fun τ => BadM A r (rL b) b c τ ∨ BadM A r (cL b) b c τ).card : ℝ) ≤
          2 * (1 / 2) ^ r * Ω.card := by
        refine (filter_or_le Ω _ _).trans ((add_le_add (hM _ (Or.inl rfl) c hc) (hM _ (Or.inr rfl) c hc)).trans
          (le_of_eq (by ring)))
      refine (filter_or_le Ω _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    · simp only [hc, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  unfold BadS
  refine (filter_ex_le Ω _).trans ((sum_le_sum fun c _ => hone c).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ## The fibre of the cell `b` -/

/-- Rows and columns are Hamilton cycles, no collision in `T`. -/
def PT (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop :=
  (ERow τ ∧ ECol τ) ∧ NC A T τ

theorem projG_congr {τ' : Ce k → Perm (Fin N × Fin 2)} (h : ∀ c ∈ L, τ c = τ' c) : projG L τ = projG L τ' := by
  have : ∀ u v : Fin N, (∃ c ∈ L, ∃ ε, (τ c (u, ε)).1 = v) ↔ ∃ c ∈ L, ∃ ε, (τ' c (u, ε)).1 = v := fun u v =>
    exists_congr fun c => and_congr_right fun hc => by rw [h c hc]
  unfold projG
  simp only [this]

/-- The conditions which do not depend on the cell `b`. -/
def Off (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) (b : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop :=
  ((∀ i, i ≠ (ofLex b).1 → projG (rowL i) τ ∈ hams N) ∧ ∀ j, j ≠ (ofLex b).2 → projG (colL j) τ ∈ hams N) ∧ NC A T τ

theorem NC_update (hb : b ∉ T) : NC A T (Function.update τ b σ) ↔ NC A T τ := by
  have h : ∀ c ∈ T, Function.update τ b σ c = τ c := fun c hc => Function.update_of_ne (fun e => hb (by rw [← e]; exact hc)) _ _
  unfold NC
  refine forall_congr' fun c => forall_congr' fun hc => forall_congr' fun c' => forall_congr' fun hc' => ?_
  rw [h c hc, h c' hc']

theorem PT_update (hb : b ∉ T) : PT A T (Function.update τ b σ) ↔
    Off A T b τ ∧ projG (rL b) (Function.update τ b σ) ∈ hams N ∧ projG (cL b) (Function.update τ b σ) ∈ hams N := by
  have hr : ∀ i, i ≠ (ofLex b).1 → projG (rowL i) (Function.update τ b σ) = projG (rowL i) τ := fun i hi =>
    projG_congr fun c hc => Function.update_of_ne (fun e => hi (by rw [← (mem_filter.1 hc).2, e])) _ _
  have hc : ∀ j, j ≠ (ofLex b).2 → projG (colL j) (Function.update τ b σ) = projG (colL j) τ := fun j hj =>
    projG_congr fun c hc => Function.update_of_ne (fun e => hj (by rw [← (mem_filter.1 hc).2, e])) _ _
  unfold PT Off
  rw [NC_update hb]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨fun i hi => hr i hi ▸ h1 i, fun j hj => hc j hj ▸ h2 j⟩, h3⟩, h1 _, h2 _⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, h3⟩
    · by_cases hi : i = (ofLex b).1
      · subst hi; exact h4
      · show projG (rowL i) _ ∈ hams N; rw [hr i hi]; exact h1 i hi
    · by_cases hj : j = (ofLex b).2
      · subst hj; exact h5
      · show projG (colL j) _ ∈ hams N; rw [hc j hj]; exact h2 j hj

/-- The collisions of the cell `b` are the edges of `Eb`. -/
theorem NC_insert (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hb : b ∉ T) (hτ : τ ∈ Om (cellsH A)) (hσ : σ ∈ mOn (cellsH A b))
    (h1 : projG (rL b) (Function.update τ b σ) ∈ hams N) (h2 : projG (cL b) (Function.update τ b σ) ∈ hams N) :
    NC A (insert b T) (Function.update τ b σ) ↔ NC A T τ ∧ ∀ e ∈ Eb A T b τ, lf b σ e.1 ≠ e.2 := by
  have hτ' := update_mem_Om hτ hσ
  have hne : ∀ c ∈ T, Function.update τ b σ c = τ c := fun c hc => Function.update_of_ne (fun e => hb (by rw [← e]; exact hc)) _ _
  have hself : Function.update τ b σ b = σ := Function.update_self _ _ _
  have hinv := fun c => inv_of_mem (mem_Om.1 hτ c)
  constructor
  · intro h
    refine ⟨fun c hc c' hc' hcc x hx x' hx' e => ?_, fun e he heq => ?_⟩
    · have := h c (mem_insert_of_mem hc) c' (mem_insert_of_mem hc') hcc x hx x' hx' e
      rwa [hne c hc, hne c' hc'] at this
    · obtain ⟨m1, m2, m3, c, hcT, hcb, ε, m4⟩ := mem_Eb.1 he
      obtain ⟨m1, m1'⟩ := mem_Bc.1 m1
      have hx : (e.1.2.1, ε) ∈ cellsH A c := by
        by_contra hx
        rw [eq_of_notMem (mem_Om.1 hτ c) hx] at m4
        exact m3.ne m4
      refine h b (mem_insert_self _ _) c (mem_insert_of_mem hcT) hcb.ne.symm e.1.2 m1' _ hx rfl ?_
      rw [hself, hne c hcT, m4, ← heq, lf_apply, if_pos m1]
  · rintro ⟨h3, h4⟩
    -- a collision between `b` and a cell of `T`
    have key : ∀ c ∈ T, ∀ x ∈ cellsH A b, ∀ x' ∈ cellsH A c, x.1 = x'.1 → (σ x).1 ≠ (τ c x').1 := by
      intro c hc x hx x' hx' e1 e2
      have hcb : c ≠ b := fun e => hb (e ▸ hc)
      by_cases hr : (ofLex c).1 = (ofLex b).1
      · have := (line_simple hN (isLine_row hA _) hτ' h1 (mem_rL.2 rfl) (mem_rL.2 hr) hx hx').2 e1
          (by rw [hself, hne c hc]; exact e2)
        exact hcb this.1.symm
      by_cases hcc : (ofLex c).2 = (ofLex b).2
      · have := (line_simple hN (isLine_col hA _) hτ' h2 (mem_cL.2 rfl) (mem_cL.2 hcc) hx hx').2 e1
          (by rw [hself, hne c hc]; exact e2)
        exact hcb this.1.symm
      have hloop := (line_simple hN (isLine_row hA _) hτ' h1 (mem_rL.2 rfl) (mem_rL.2 rfl) hx hx).1
      rw [hself] at hloop
      have hσx := mOn_apply_mem hσ hx
      rcases lt_or_gt_of_ne hloop with hlt | hlt
      · refine h4 ((b, σ x), (b, x)) (mem_Eb.2 ⟨mem_Bc.2 ⟨rfl, hσx⟩, mem_Bc.2 ⟨rfl, hx⟩, hlt, c, hc, ⟨hr, hcc⟩,
          (τ c x').2, ?_⟩) ?_
        · dsimp only
          have : (((σ x).1, (τ c x').2) : Fin N × Fin 2) = τ c x' := Prod.ext e2 rfl
          rw [this, hinv, e1]
        · rw [lf_apply, if_pos rfl]; exact Prod.ext rfl (inv_of_mem hσ x)
      · refine h4 ((b, x), (b, σ x)) (mem_Eb.2 ⟨mem_Bc.2 ⟨rfl, hx⟩, mem_Bc.2 ⟨rfl, hσx⟩, hlt, c, hc, ⟨hr, hcc⟩, x'.2, ?_⟩) ?_
        · dsimp only
          have : ((x.1, x'.2) : Fin N × Fin 2) = x' := Prod.ext e1 rfl
          rw [this, e2]
        · rw [lf_apply, if_pos rfl]
    intro c hc c' hc' hcc x hx x' hx' e1
    rcases mem_insert.1 hc with g | g <;> rcases mem_insert.1 hc' with g' | g'
    · exact absurd (g.trans g'.symm) hcc
    · rw [g, hself, hne c' g']; rw [g] at hx; exact key c' g' x hx x' hx' e1
    · rw [g', hself, hne c g]; rw [g'] at hx'; exact fun e2 => key c g x' hx' x hx e1.symm e2.symm
    · rw [hne c g, hne c' g']; exact h3 c g c' g' hcc x hx x' hx' e1

theorem abs_exp_neg_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
    intro x y hx hxy
    have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (-(y - x))
    have h3 : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-x)
    rw [h1, abs_of_nonneg (by nlinarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy h

/-- The expected number of the collisions of the cell `b` with the cells of `T`. -/
def muT (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) (b : Ce k) : ℝ :=
  ∑ c ∈ T.filter fun c => Cross c b, (∑ ε : Fin 2 × Fin 2, ((Wc A c b ε).card : ℝ)) / (cellsH A c).card / (cellsH A b).card

theorem muT_nonneg : 0 ≤ muT A T b := by
  unfold muT
  exact sum_nonneg fun c _ => div_nonneg (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- The two counts of the fibre. -/
theorem fibre_counts (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hτ : τ ∈ Om (cellsH A)) (hb : b ∉ T)
    (hne : (cellsH A b).Nonempty) :
    ((∀ σ ∈ mOn (cellsH A b), ¬PT A T (Function.update τ b σ)) ∧
        ∀ σ ∈ mOn (cellsH A b), ¬PT A (insert b T) (Function.update τ b σ)) ∨
      Off A T b τ ∧ Mr A (rL b) b τ ∈ mOn (Bc A b) ∧ Mr A (cL b) b τ ∈ mOn (Bc A b) ∧
        ((mOn (cellsH A b)).filter fun σ => PT A T (Function.update τ b σ)).card =
          Q (Bc A b) (Mr A (rL b) b τ) (Mr A (cL b) b τ) ∧
        ((mOn (cellsH A b)).filter fun σ => PT A (insert b T) (Function.update τ b σ)).card =
          ((HH (Bc A b) (Mr A (rL b) b τ) (Mr A (cL b) b τ)).filter fun G => ∀ e ∈ Eb A T b τ, G e.1 ≠ e.2).card := by
  have hP : ∀ σ ∈ mOn (cellsH A b), (PT A (insert b T) (Function.update τ b σ) ↔
      PT A T (Function.update τ b σ) ∧ ∀ e ∈ Eb A T b τ, lf b σ e.1 ≠ e.2) := by
    intro σ hσ
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (NC_insert hN hA hb hτ hσ (h1.1 _) (h1.2 _)).1 h2
      exact ⟨⟨h1, (NC_update hb).2 h3.1⟩, h3.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, (NC_insert hN hA hb hτ hσ (h1.1 _) (h1.2 _)).2 ⟨(NC_update hb).1 h2, h3⟩⟩
  have hzero : (∀ σ ∈ mOn (cellsH A b), ¬PT A T (Function.update τ b σ)) →
      (∀ σ ∈ mOn (cellsH A b), ¬PT A T (Function.update τ b σ)) ∧
        ∀ σ ∈ mOn (cellsH A b), ¬PT A (insert b T) (Function.update τ b σ) := fun h =>
    ⟨h, fun σ hσ hh => h σ hσ ((hP σ hσ).1 hh).1⟩
  by_cases hoff : Off A T b τ
  swap
  · exact Or.inl (hzero fun σ _ h => hoff ((PT_update hb).1 h).1)
  rcases rest_line hN (isLine_row hA _) (mem_rL.2 rfl : b ∈ rL b) hne hτ with h1 | ⟨m1, h1, _⟩
  · exact Or.inl (hzero fun σ hσ h => h1 σ hσ ((PT_update hb).1 h).2.1)
  rcases rest_line hN (isLine_col hA _) (mem_cL.2 rfl : b ∈ cL b) hne hτ with h2 | ⟨m2, h2, _⟩
  · exact Or.inl (hzero fun σ hσ h => h2 σ hσ ((PT_update hb).1 h).2.2)
  refine Or.inr ⟨hoff, m1, m2, ?_, ?_⟩
  · have h0 := card_lift (A := A) (b := b) fun G => One (Bc A b) (Mr A (rL b) b τ) G ∧ One (Bc A b) (Mr A (cL b) b τ) G
    refine Eq.trans ?_ (h0.trans (card_filter_iff fun _ _ => Iff.rfl))
    refine card_filter_iff fun σ hσ => ?_
    rw [PT_update hb, h1 σ hσ, h2 σ hσ]
    exact and_iff_right hoff
  · have h0 := card_lift (A := A) (b := b)
      fun G => (One (Bc A b) (Mr A (rL b) b τ) G ∧ One (Bc A b) (Mr A (cL b) b τ) G) ∧ ∀ e ∈ Eb A T b τ, G e.1 ≠ e.2
    refine Eq.trans ?_ (h0.trans (by unfold HH; rw [filter_filter]; exact card_filter_iff fun _ _ => Iff.rfl))
    refine card_filter_iff fun σ hσ => ?_
    rw [hP σ hσ, PT_update hb, h1 σ hσ, h2 σ hσ]
    exact and_congr_left fun _ => and_iff_right hoff

/-- The number of the edges to avoid is close to its mean. -/
theorem Eb_close {d : ℝ} {r : ℕ} (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hτ : τ ∈ Om (cellsH A)) (hoff : Off A T b τ)
    (hbad : ¬BadS A d r b τ) (hd : 0 ≤ d) (hKpos : ∀ c, 0 < (cellsH A c).card) :
    |((Eb A T b τ).card : ℝ) / (cellsH A b).card - muT A T b| ≤ 4 * Fintype.card (Ce k) * d / (cellsH A b).card := by
  have hsimple : ∀ c, Cross c b → ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c,
      (τ c x).1 ≠ x.1 ∧ (x.1 = x'.1 → (τ c x).1 = (τ c x').1 → c = c ∧ x = x') := fun c hc x hx x' hx' =>
    line_simple hN (isLine_row hA _) hτ (hoff.1.1 _ hc.1) (mem_rL.2 rfl) (mem_rL.2 rfl) hx hx'
  have hE := card_Eb (T := T) (b := b) hτ fun c hc hcb c' hc' hcb' x hx x' hx' e1 e2 => by
    by_cases hcc : c = c'
    · subst hcc; exact (hsimple c hcb x hx x' hx').2 e1 e2
    · exact absurd e2 (hoff.2 c hc c' hc' hcc x hx x' hx' e1)
  have hX : ∀ c, Cross c b → ∀ ε, |(Xe (Wc A c b ε) (cellsH A c) (τ c) : ℝ) - (Wc A c b ε).card / (cellsH A c).card| ≤ d := by
    intro c hc ε
    have hKc : (0 : ℝ) < (cellsH A c).card := by exact_mod_cast hKpos c
    have hg : ¬BadW A d b c ε (τ c) := fun h => hbad ⟨c, hc, Or.inl ⟨ε, h⟩⟩
    unfold BadW at hg
    rw [not_or, not_le, not_le, Nat.lt_ceil, Nat.lt_ceil] at hg
    obtain ⟨g1, g2⟩ := hg
    have e1 : (2 : ℝ) * (Xe (Wc A c b ε) (cellsH A c) (τ c) + Xe (Wc' A c b ε) (cellsH A c) (τ c)) = (cellsH A c).card := by
      exact_mod_cast Wc_count (mem_Om.1 hτ c) fun x hx => (hsimple c hc x hx x hx).1
    have e2 : (2 : ℝ) * ((Wc A c b ε).card + (Wc' A c b ε).card) ≤ (cellsH A c).card ^ 2 := by exact_mod_cast Wc_total
    have e3 : ((Wc A c b ε).card : ℝ) / (cellsH A c).card + (Wc' A c b ε).card / (cellsH A c).card ≤ (cellsH A c).card / 2 := by
      rw [← add_div, div_le_div_iff₀ hKc two_pos]; nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hKb : (0 : ℝ) < (cellsH A b).card := by exact_mod_cast hKpos b
  unfold muT
  rw [hE, ← sum_div, ← sub_div, abs_div, abs_of_pos hKb]
  refine div_le_div_of_nonneg_right ?_ hKb.le
  push_cast
  rw [← sum_sub_distrib]
  have h3 : ∀ c ∈ T.filter (fun c => Cross c b), |∑ ε : Fin 2 × Fin 2, (Xe (Wc A c b ε) (cellsH A c) (τ c) : ℝ) -
      (∑ ε : Fin 2 × Fin 2, ((Wc A c b ε).card : ℝ)) / (cellsH A c).card| ≤ 4 * d := by
    intro c hc
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ε _ => hX c (mem_filter.1 hc).2 ε).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have h4 : (((T.filter fun c => Cross c b).card : ℕ) : ℝ) ≤ Fintype.card (Ce k) := by exact_mod_cast card_le_univ _
  calc _ ≤ (Fintype.card (Ce k) : ℝ) * (4 * d) := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = _ := by ring

/-- Few edges to avoid are in the matchings given by the rest of the lines. -/
theorem Ebad_le {d : ℝ} {r : ℕ} (hτ : τ ∈ Om (cellsH A)) (hbad : ¬BadS A d r b τ) :
    (Ebad (Eb A T b τ) (Bc A b) (Mr A (rL b) b τ) (Mr A (cL b) b τ)).card ≤ 8 * r * Fintype.card (Ce k) := by
  have h3 : ∀ M, (∀ c, Cross c b → Xe (E2 A M b c) (cellsH A c) (τ c) ≤ 2 * r) →
      ((Eb A T b τ).filter fun e => M e.1 = e.2).card ≤ 4 * r * Fintype.card (Ce k) := by
    intro M hM
    refine (Eb_inter_le hτ M).trans ((sum_le_sum (g := fun _ => 4 * r) fun c hc => ?_).trans ?_)
    · have := hM c (mem_filter.1 hc).2; omega
    · rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)
  have g1 := h3 (Mr A (rL b) b τ) fun c hc => (not_le.1 fun h => hbad ⟨c, hc, Or.inr (Or.inl h)⟩).le
  have g2 := h3 (Mr A (cL b) b τ) fun c hc => (not_le.1 fun h => hbad ⟨c, hc, Or.inr (Or.inr h)⟩).le
  have h4 : Ebad (Eb A T b τ) (Bc A b) (Mr A (rL b) b τ) (Mr A (cL b) b τ) ⊆
      ((Eb A T b τ).filter fun e => Mr A (rL b) b τ e.1 = e.2) ∪ (Eb A T b τ).filter fun e => Mr A (cL b) b τ e.1 = e.2 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    have h1 := (mem_filter.1 h1).1
    rw [mem_union, mem_filter, mem_filter]
    exact h2.imp (fun h => ⟨h1, h⟩) fun h => ⟨h1, h⟩
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  have : 8 * r * Fintype.card (Ce k) = 4 * r * Fintype.card (Ce k) + 4 * r * Fintype.card (Ce k) := by ring
  omega

/-- **The fibre.** -/
theorem fibre_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {T : Finset (Ce k)} {b : Ce k}
    {τ : Ce k → Perm (Fin N × Fin 2)} {d B η : ℝ} {r R : ℕ}, 3 ≤ N → A ∈ profiles N k → τ ∈ Om (cellsH A) → b ∉ T →
      ¬BadS A d r b τ → 0 ≤ d → (∀ c, 0 < (cellsH A c).card) → 4 * R + 8 ≤ (cellsH A b).card → 2 * B ≤ R → 0 ≤ B →
      2 * (C * (8 * Fintype.card (Ce k) : ℕ) + (8 * r * Fintype.card (Ce k) : ℕ) + 2 * R +
        2 * (8 * Fintype.card (Ce k) : ℕ) * R + B * (2 * R + 2)) / (cellsH A b).card ≤ η →
      muT A T b + 4 * Fintype.card (Ce k) * d / (cellsH A b).card + η ≤ B →
      |(((mOn (cellsH A b)).filter fun σ => PT A (insert b T) (Function.update τ b σ)).card : ℝ) -
          Real.exp (-muT A T b) * ((mOn (cellsH A b)).filter fun σ => PT A T (Function.update τ b σ)).card| ≤
        (2 * η * Real.exp B + 3 * (B ^ R / R.factorial) + 4 * Fintype.card (Ce k) * d / (cellsH A b).card) *
          ((mOn (cellsH A b)).filter fun σ => PT A T (Function.update τ b σ)).card := by
  obtain ⟨C, hC, hav⟩ := avoid
  refine ⟨C, hC, ?_⟩
  intro N k A T b τ d B η r R hN hA hτ hb hbad hd hKpos hKR hBR hB0 hη hμB
  rcases fibre_counts hN hA hτ hb (card_pos.1 (hKpos b)) with ⟨h1, h2⟩ | ⟨hoff, m1, m2, c1, c2⟩
  · rw [filter_eq_empty_iff.2 fun σ hσ => h1 σ hσ, filter_eq_empty_iff.2 fun σ hσ => h2 σ hσ]
    simp only [card_empty, Nat.cast_zero, mul_zero, sub_self, abs_zero, le_refl]
  have hdiff := Eb_close hN hA hτ hoff hbad hd hKpos
  have hbadE := Ebad_le (T := T) hτ hbad
  have hor := Eb_orient (A := A) (T := T) (b := b) (τ := τ)
  have hdeg := Eb_deg (T := T) (b := b) hτ
  have hein := Ein_Eb (A := A) (T := T) (b := b) (τ := τ)
  rw [c1, c2]
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = Mr A (rL b) b τ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = Mr A (cL b) b τ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Eb A T b τ := ⟨_, rfl⟩
  rw [← hM₁] at m1 hbadE ⊢
  rw [← hM₂] at m2 hbadE ⊢
  rw [← hE] at hdiff hbadE hor hdeg hein ⊢
  have hc := card_Bc (A := A) (b := b)
  have h := hav (R := R) (B := B) (η := η) hor hdeg m1 m2 hbadE (by rw [hc]; exact hKR) hBR (by rw [hc]; exact hη)
    (by rw [hein, hc]; have := (abs_le.1 hdiff).2; linarith) hB0
  rw [hein, hc] at h
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ((HH (Bc A b) M₁ M₂).filter fun G => ∀ e ∈ E, G e.1 ≠ e.2).card := ⟨_, rfl⟩
  rw [← ha]
  have h : |(a : ℝ) - Real.exp (-((E.card : ℝ) / (cellsH A b).card)) * (Q (Bc A b) M₁ M₂ : ℕ)| ≤
      (2 * η * Real.exp B + 3 * (B ^ R / R.factorial)) * (Q (Bc A b) M₁ M₂ : ℕ) := by
    rw [ha, card_filter_iff (Q := fun G : Perm (HE N k) => ∀ e ∈ E, G e.1 ≠ e.2) fun _ _ => Iff.rfl]
    exact h
  have hq0 : (0 : ℝ) ≤ (Q (Bc A b) M₁ M₂ : ℕ) := Nat.cast_nonneg _
  have h5 : |Real.exp (-((E.card : ℝ) / (cellsH A b).card)) * (Q (Bc A b) M₁ M₂ : ℕ) -
      Real.exp (-muT A T b) * (Q (Bc A b) M₁ M₂ : ℕ)| ≤
      4 * Fintype.card (Ce k) * d / (cellsH A b).card * (Q (Bc A b) M₁ M₂ : ℕ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_right ((abs_exp_neg_sub (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) muT_nonneg).trans
      hdiff) hq0
  have h6 := (abs_sub_le _ _ _).trans (add_le_add h h5)
  rwa [← add_mul] at h6

/-- The number of the tuples. -/
def nT (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) : ℕ := ((Om (cellsH A)).filter (PT A T)).card

set_option maxHeartbeats 1000000 in
/-- **One more cell.** -/
theorem step : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {T : Finset (Ce k)} {b : Ce k}
    {d B η : ℝ} {r R : ℕ}, 3 ≤ N → A ∈ profiles N k → b ∉ T → 0 ≤ d → (∀ c, 0 < (cellsH A c).card) →
      (∀ c, (mOn (cellsH A c)).Nonempty) → 4 * R + 8 ≤ (cellsH A b).card → 2 * B ≤ R → 0 ≤ B →
      2 * (C * (8 * Fintype.card (Ce k) : ℕ) + (8 * r * Fintype.card (Ce k) : ℕ) + 2 * R +
        2 * (8 * Fintype.card (Ce k) : ℕ) * R + B * (2 * R + 2)) / (cellsH A b).card ≤ η →
      muT A T b + 4 * Fintype.card (Ce k) * d / (cellsH A b).card + η ≤ B →
      |(nT A (insert b T) : ℝ) - Real.exp (-muT A T b) * nT A T| ≤
        (2 * η * Real.exp B + 3 * (B ^ R / R.factorial) + 4 * Fintype.card (Ce k) * d / (cellsH A b).card) * nT A T +
          ((Om (cellsH A)).filter (BadS A d r b)).card := by
  obtain ⟨C, hC, h⟩ := fibre_step
  refine ⟨C, hC, ?_⟩
  intro N k A T b d B η r R hN hA hb hd hKpos hmne hKR hBR hB0 hη hμB
  set m : ℝ := (((mOn (cellsH A b)).card : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast card_pos.2 (hmne b)
  set θ : ℝ := 2 * η * Real.exp B + 3 * (B ^ R / R.factorial) + 4 * Fintype.card (Ce k) * d / (cellsH A b).card with hθ
  set y := Real.exp (-muT A T b) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 muT_nonneg)
  set a : (Ce k → Perm (Fin N × Fin 2)) → ℝ := fun τ =>
    ((mOn (cellsH A b)).filter fun σ => PT A (insert b T) (Function.update τ b σ)).card with ha
  set c : (Ce k → Perm (Fin N × Fin 2)) → ℝ := fun τ =>
    ((mOn (cellsH A b)).filter fun σ => PT A T (Function.update τ b σ)).card with hc
  have hθ0 : 0 ≤ θ := by
    have h1 : 0 ≤ η := le_trans (by positivity) hη
    positivity
  have ha1 : ∑ τ ∈ Om (cellsH A), a τ = m * nT A (insert b T) := by
    have := sum_fiber (S := cellsH A) b (PT A (insert b T))
    unfold nT
    rw [hm, ← Nat.cast_mul, ← this]; push_cast; rfl
  have hc1 : ∑ τ ∈ Om (cellsH A), c τ = m * nT A T := by
    have := sum_fiber (S := cellsH A) b (PT A T)
    unfold nT
    rw [hm, ← Nat.cast_mul, ← this]; push_cast; rfl
  have hpt : ∀ τ ∈ Om (cellsH A), |a τ - y * c τ| ≤ θ * c τ + if BadS A d r b τ then m else 0 := by
    intro τ hτ
    have hc0 : 0 ≤ c τ := Nat.cast_nonneg _
    split_ifs with hbad
    · have hac : a τ ≤ c τ := by
        refine Nat.cast_le.2 (card_le_card fun σ hσ => ?_)
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hσ
        exact mem_filter.2 ⟨h1, h2, fun x hx x' hx' => h3 x (mem_insert_of_mem hx) x' (mem_insert_of_mem hx')⟩
      have hcm : c τ ≤ m := Nat.cast_le.2 (card_le_card (filter_subset _ _))
      have ha0 : 0 ≤ a τ := Nat.cast_nonneg _
      have h1 : 0 ≤ y * c τ := by positivity
      have h2 : y * c τ ≤ c τ := mul_le_of_le_one_left hc0 hy1
      have h3 : 0 ≤ θ * c τ := by positivity
      rw [abs_le]; constructor <;> linarith
    · rw [add_zero]
      exact h hN hA hτ hb hbad hd hKpos hKR hBR hB0 hη hμB
  have hsum : |∑ τ ∈ Om (cellsH A), (a τ - y * c τ)| ≤ θ * (m * nT A T) + m * ((Om (cellsH A)).filter (BadS A d r b)).card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans (le_of_eq ?_))
    rw [sum_add_distrib, ← mul_sum, hc1, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  rw [sum_sub_distrib, ← mul_sum, ha1, hc1] at hsum
  have e : m * (nT A (insert b T) : ℝ) - y * (m * nT A T) = m * (nT A (insert b T) - y * nT A T) := by ring
  rw [e, abs_mul, abs_of_pos hm0] at hsum
  -- the constants are hidden, so that `ring` does not look inside them
  clear_value θ m y
  generalize (((Om (cellsH A)).filter (BadS A d r b)).card : ℝ) = z at hsum ⊢
  generalize (nT A T : ℝ) = u at hsum ⊢
  refine le_of_mul_le_mul_left (hsum.trans (le_of_eq ?_)) hm0
  ring

end

end HamiltonDecompositions.Crs
