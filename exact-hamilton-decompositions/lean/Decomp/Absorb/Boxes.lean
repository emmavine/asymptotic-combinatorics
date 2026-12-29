module

public import Decomp.Absorb.Transfer

@[expose] public section

/-!
# The boxes of one colour, with exact sizes
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color

/-- The box of a vertex of the level `i`, from its state and its label. -/
def boxOf {k : ℕ} (i : Fin (k + 1)) : State → Name k → Name k
  | .out, _ => .A i
  | .inn, _ => .B i
  | .free, ν => if Inner i ν then ν else .N

section Names

variable {k : ℕ} {i : Fin (k + 1)}

lemma inner_free (ν : Name k) : Inner i (boxOf i .free ν) := by
  unfold boxOf; simp only
  split_ifs with h
  · exact h
  · trivial

lemma not_inner_A : ¬ Inner i (.A i) := lt_irrefl i
lemma not_inner_B : ¬ Inner i (.B i) := lt_irrefl i

lemma box_out {s : State} {ν : Name k} : boxOf i s ν = .A i ↔ s = .out := by
  rcases s with _ | _ | _
  · simp [boxOf]
  · simp [boxOf]
  · simp only [reduceCtorEq, iff_false]
    intro h; have := inner_free (i := i) ν; rw [h] at this; exact not_inner_A this

lemma box_inn {s : State} {ν : Name k} : boxOf i s ν = .B i ↔ s = .inn := by
  rcases s with _ | _ | _
  · simp [boxOf]
  · simp [boxOf]
  · simp only [reduceCtorEq, iff_false]
    intro h; have := inner_free (i := i) ν; rw [h] at this; exact not_inner_B this

lemma Inner.ok {ν : Name k} (h : Inner i ν) : OkAt i ν := by
  cases ν
  · exact le_of_lt h
  · exact le_of_lt h
  · trivial

lemma box_ok (s : State) (ν : Name k) : OkAt i (boxOf i s ν) := by
  rcases s with _ | _ | _
  · exact le_refl i
  · exact le_refl i
  · exact (inner_free ν).ok

end Names

section

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {lv : V → Fin (k + 1)}

/-- The size of a box. -/
def cB (lv : V → Fin (k + 1)) (f : V → Name k) (i : Fin (k + 1)) (ν : Name k) : ℕ := #{x | f x = ν ∧ lv x = i}

lemma cB_diff {f g : V → Name k} {D : Finset V} (h : ∀ x ∉ D, f x = g x) (i : Fin (k + 1)) (ν : Name k) :
    |(cB lv f i ν : ℤ) - cB lv g i ν| ≤ #D := by
  have key : ∀ f g : V → Name k, (∀ x ∉ D, f x = g x) → cB lv f i ν ≤ cB lv g i ν + #D := fun f g h => by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    by_cases c : x ∈ D
    · exact mem_union_right _ c
    · have := mem_filter.1 hx
      rw [h x c] at this
      exact mem_union_left _ (mem_filter.2 this)
  have h1 := key f g h
  have h2 := key g f fun x hx => (h x hx).symm
  rw [abs_le]; constructor <;> omega

lemma sum_cB (f : V → Name k) (i : Fin (k + 1)) : ∑ ν, cB lv f i ν = cV lv i := sum_colours f fun x => lv x = i

/-- **Relabelling.** The sizes of the boxes are changed by `w`, at vertices far from each other. -/
theorem relabel (f : V → Name k) (bl : V → Finset V) {Λ W : ℕ} (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (self : ∀ v, v ∈ bl v) (hΛ : ∀ v, #(bl v) ≤ Λ)
    (w : Fin (k + 1) → Name k → ℤ) (w0 : ∀ i, ∑ ν, w i ν = 0) (wI : ∀ i ν, ¬ Inner i ν → w i ν = 0) (hW : ∑ i, ∑ ν, |w i ν| ≤ W)
    (cand : ∀ i ν, Inner i ν → W * Λ < cB lv f i ν) :
    ∃ f' : V → Name k, (∀ i ν, (cB lv f' i ν : ℤ) = cB lv f i ν + w i ν) ∧
      (∀ x, f' x ≠ f x → Inner (lv x) (f x) ∧ Inner (lv x) (f' x)) ∧
      ∀ P : Finset V, (∀ x ∈ P, ∀ y ∈ P, y ∈ bl x) → #{x ∈ P | f' x ≠ f x} ≤ 1 := by
  classical
  choose m lose gain p1 p2 p3 using fun i => pairing (w i) (w0 i)
  let Q := Σ i, Fin (m i)
  have cQ : Fintype.card Q ≤ W := by
    have : (Fintype.card Q : ℤ) ≤ W := by
      refine le_trans ?_ hW
      rw [Fintype.card_sigma]; push_cast
      exact sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact p3 i
    exact_mod_cast this
  have I1 : ∀ q : Q, Inner q.1 (lose q.1 q.2) := fun q => by
    by_contra c; have := (p2 q.1 q.2).1; rw [wI _ _ c] at this; exact lt_irrefl _ this
  have I2 : ∀ q : Q, Inner q.1 (gain q.1 q.2) := fun q => by
    by_contra c; have := (p2 q.1 q.2).2; rw [wI _ _ c] at this; exact lt_irrefl _ this
  obtain ⟨pt, r1, r2⟩ := spaced (fun x : V => {x}) bl (b := 1) (dg := 1) sym hΛ (fun x => by simp)
    (fun q : Q => univ.filter fun x => f x = lose q.1 q.2 ∧ lv x = q.1) (fun q v => card_le_one.2 fun x hx y hy => by
      simp only [mem_filter, mem_singleton] at hx hy
      exact hx.2.symm.trans hy.2) fun q => by
    refine lt_of_le_of_lt ?_ (cand q.1 _ (I1 q))
    rw [one_mul, mul_one]; exact Nat.mul_le_mul_right _ cQ
  have spec := fun q => (mem_filter.1 (r1 q)).2
  have far : ∀ q q', q ≠ q' → pt q' ∉ bl (pt q) := fun q q' h => r2 q q' h _ (mem_singleton_self _) _ (mem_singleton_self _)
  have inj : Injective pt := fun q q' e => by
    by_contra c; exact far q q' c (by rw [← e]; exact self _)
  let f' : V → Name k := fun x => if h : ∃ q, pt q = x then gain h.choose.1 h.choose.2 else f x
  have new : ∀ q, f' (pt q) = gain q.1 q.2 := fun q => by
    have h1 : ∃ q', pt q' = pt q := ⟨q, rfl⟩
    have h2 : h1.choose = q := inj h1.choose_spec
    simp only [f', dif_pos h1]
    rw [h2]
  have old : ∀ x, (∀ q, pt q ≠ x) → f' x = f x := fun x hx => dif_neg (by push Not; exact hx)
  have ex : ∀ x, f' x ≠ f x → ∃ q, pt q = x := fun x hx => by
    by_contra c; push Not at c; exact hx (old x c)
  refine ⟨f', fun i ν => ?_, fun x hx => ?_, fun P hP => card_le_one.2 fun x hx y hy => ?_⟩
  · have h1 := count_update inj (fun q => (spec q).1) new old (fun x => lv x = i) ν
    have h2 : ∀ q : Q, lv (pt q) = i ↔ q.1 = i := fun q => by rw [(spec q).2]
    simp only [h2] at h1
    rw [card_sigma_fix (fun i j => gain i j = ν) i, card_sigma_fix (fun i j => lose i j = ν) i] at h1
    have h3 := p1 i ν
    unfold cB; linarith
  · obtain ⟨q, rfl⟩ := ex x hx
    rw [new, (spec q).1, (spec q).2]
    exact ⟨I1 q, I2 q⟩
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨q, rfl⟩ := ex x hx2
    obtain ⟨q', rfl⟩ := ex y hy2
    by_contra c
    exact far q q' (fun h => c (congrArg pt h)) (hP _ hx1 _ hy1)

/-- The sizes of the boxes along the levels, when the forced arcs are balanced. -/
theorem sizes {f : V → Name k} (ok : ∀ x, OkAt (lv x) (f x)) {α β : Fin (k + 1) → ℕ} (hA : ∀ i j, i ≤ j → cB lv f i (.A j) = α j)
    (hB : ∀ i j, j ≤ i → cB lv f i (.B j) = β j) (bal : ∀ i, ((cV lv i : ℤ) - cV lv (i + 1)) - α i + β (i + 1) = 0) :
    (∀ i ν, i ≠ Fin.last k → Trans i ν → cB lv f i ν = cB lv f (i + 1) ν) ∧
      #{x | f x ≠ .A (Fin.last k) ∧ lv x = Fin.last k} = #{x | f x ≠ .B 0 ∧ lv x = 0} := by
  have z : ∀ i ν, ¬ OkAt i ν → cB lv f i ν = 0 := fun i ν h => by
    unfold cB
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact h (h1 ▸ h2 ▸ ok x)
  have s1 : ∀ i, ∑ ν ∈ univ.erase (.A i), cB lv f i ν + α i = cV lv i := fun i => by
    rw [← sum_cB f i, ← sum_erase_add _ _ (mem_univ (.A i)), hA i i le_rfl]
  have s2 : ∀ i, ∑ ν ∈ univ.erase (.B i), cB lv f i ν + β i = cV lv i := fun i => by
    rw [← sum_cB f i, ← sum_erase_add _ _ (mem_univ (.B i)), hB i i le_rfl]
  have s3 : ∀ i, ∑ ν ∈ univ.erase (.A i), cB lv f i ν = ∑ ν ∈ univ.erase (.B (i + 1)), cB lv f (i + 1) ν := fun i => by
    have := s1 i; have := s2 (i + 1); have := bal i; omega
  constructor
  · intro i ν hi hν
    have lt : i < i + 1 := by
      have h1 := succ_val i
      rw [if_neg fun c : (i : ℕ) = k => hi (Fin.ext c)] at h1
      rw [Fin.lt_def]; omega
    have next : ∀ j, i < j → i + 1 ≤ j := fun j hj => by
      have h1 := succ_val i
      rw [if_neg fun c : (i : ℕ) = k => hi (Fin.ext c)] at h1
      rw [Fin.lt_def] at hj; rw [Fin.le_def]; omega
    have eA : ∀ j, i < j → cB lv f i (.A j) = cB lv f (i + 1) (.A j) := fun j hj => by rw [hA i j hj.le, hA _ j (next j hj)]
    have eB : ∀ j, j ≤ i → cB lv f i (.B j) = cB lv f (i + 1) (.B j) := fun j hj => by rw [hB i j hj, hB _ j (hj.trans lt.le)]
    cases ν with
    | A j => exact eA j hν
    | B j => exact eB j hν
    | N =>
      have h1 := s3 i
      rw [← add_sum_erase _ _ (mem_erase.2 ⟨by simp, mem_univ Name.N⟩), ← add_sum_erase (univ.erase (.B (i + 1))) _ (mem_erase.2 ⟨by simp, mem_univ Name.N⟩)] at h1
      have h2 : ∑ ν ∈ (univ.erase (Name.A i)).erase .N, cB lv f i ν = ∑ ν ∈ (univ.erase (Name.B (i + 1))).erase .N, cB lv f (i + 1) ν := by
        have g1 : ∑ ν ∈ (univ.erase (Name.A i)).erase .N, cB lv f i ν = ∑ ν ∈ univ.erase (Name.N : Name k), if ν = .A i then 0 else cB lv f i ν := by
          rw [erase_right_comm, ← sum_erase (univ.erase Name.N) (a := .A i) (by rw [if_pos rfl])]
          exact sum_congr rfl fun ν hν => (if_neg (ne_of_mem_erase hν)).symm
        have g2 : ∑ ν ∈ (univ.erase (Name.B (i + 1))).erase .N, cB lv f (i + 1) ν =
            ∑ ν ∈ univ.erase (Name.N : Name k), if ν = .B (i + 1) then 0 else cB lv f (i + 1) ν := by
          rw [erase_right_comm, ← sum_erase (univ.erase Name.N) (a := .B (i + 1)) (by rw [if_pos rfl])]
          exact sum_congr rfl fun ν hν => (if_neg (ne_of_mem_erase hν)).symm
        rw [g1, g2]
        refine sum_congr rfl fun ν hν => ?_
        cases ν with
        | N => exact absurd rfl (ne_of_mem_erase hν)
        | A j =>
          rw [if_neg (show Name.A j ≠ .B (i + 1) by simp)]
          rcases lt_trichotomy i j with c | c | c
          · rw [if_neg (by simpa using c.ne'), eA j c]
          · rw [if_pos (by rw [c]), z (i + 1) (.A j) (show ¬ (i + 1 ≤ j) by rw [← c]; exact not_le.2 lt)]
          · rw [if_neg (by simpa using c.ne), z i (.A j) (show ¬ (i ≤ j) from not_le.2 c), z (i + 1) (.A j) (show ¬ (i + 1 ≤ j) from not_le.2 (c.trans lt))]
        | B j =>
          rw [if_neg (show Name.B j ≠ .A i by simp)]
          by_cases c : j ≤ i
          · rw [if_neg (by simpa using (c.trans_lt lt).ne), eB j c]
          · have c1 := next j (not_le.1 c)
            rw [z i (.B j) (show ¬ (j ≤ i) from c)]
            split_ifs with c2
            · rfl
            · rw [z (i + 1) (.B j) (show ¬ (j ≤ i + 1) from fun k => c2 (by rw [le_antisymm k c1]))]
      omega
  · have key : ∀ (i : Fin (k + 1)) (μ : Name k), #{x | f x ≠ μ ∧ lv x = i} = ∑ ν ∈ univ.erase μ, cB lv f i ν := fun i μ => by
      rw [card_eq_sum_card_fiberwise (f := f) (t := univ.erase μ) fun x hx => mem_coe.2 (mem_erase.2 ⟨(mem_filter.1 (mem_coe.1 hx)).2.1, mem_univ _⟩)]
      refine sum_congr rfl fun ν hν => ?_
      rw [filter_filter, cB]
      congr 1
      refine filter_congr fun x _ => ?_
      have := ne_of_mem_erase hν
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ this, h2⟩, h1⟩
    rw [key, key, s3, Fin.last_add_one]

end

end Decomp.Absorb
