module

public import Duplex.Patch.Filling

@[expose] public section

/-!
# Copies which are kept, and degrees

An arrival at the place `k` of a mark is an entry which takes the position of this place. Each arrival removes one copy of
the place; the partner of an exception has one more copy.
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]

/-- Number of cells of `P` at `v`, for the cells of one task. -/
def Site.hit (T : Site V Cell G) (J : Request.Task V Cell → Finset Cell) (δ : Request.Task V Cell) (v : V) : ℕ :=
  #{e ∈ J δ | v ∈ T.A e}

namespace Request

variable (D : Request V Cell) (T : Site V Cell G) (J : Request.Task V Cell → Finset Cell)

/-- Number of arrivals at the place `k` of `v`. -/
def arrivals (v : V) (k : Fin 2) : ℕ := ∑ q ∈ D.need, if D.side q v = k then T.hit J (.inl q) v else 0

/-- Number of copies before the arrivals. -/
def wanted (v : V) (k : Fin 2) : ℕ :=
  if D.NormalAt v k then (if ∃ q, D.place v (k + 1) = some q ∧ q ∈ D.odd then 2 else 1) else 0

/-- The tasks whose cells are kept. -/
def used : Finset (Task V Cell) :=
  D.need.disjSum {p | D.NormalAt p.1 p.2.1 ∧ (p.2.2 : ℕ) < D.wanted p.1 p.2.1 - D.arrivals T J p.1 p.2.1}

def cells : Finset Cell := (D.used T J).biUnion J

theorem used_sub : D.used T J ⊆ D.tasks :=
  disjSum_mono_right _ fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩

theorem wanted_le (v : V) (k : Fin 2) : D.wanted v k ≤ 2 := by unfold wanted; split_ifs <;> omega

end Request

theorem mem_need_tasks {D : Request V Cell} {q : Cell} : (.inl q : Request.Task V Cell) ∈ D.tasks ↔ q ∈ D.need := by
  simp [Request.tasks]

theorem mem_place_tasks {D : Request V Cell} {p : V × Fin 2 × Fin 2} :
    (.inr p : Request.Task V Cell) ∈ D.tasks ↔ D.NormalAt p.1 p.2.1 := by
  simp [Request.tasks]

namespace Filling

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {J : Request.Task V Cell → Finset Cell}
  (F : Filling T D E n J)
include F

theorem hit_le {δ : Request.Task V Cell} (hδ : δ ∈ D.tasks) (v : V) : T.hit J δ v ≤ 1 := by
  refine card_le_one.mpr fun e he e' he' => ?_
  obtain ⟨he, hv⟩ := mem_filter.mp he
  obtain ⟨he', hv'⟩ := mem_filter.mp he'
  have h := F.real δ hδ
  cases δ with
  | inl q => exact h.2.1.elim_finset he he' v hv hv'
  | inr p =>
    obtain ⟨-, e₁, -, -, hJ, -⟩ := h
    rw [hJ] at he he'
    rw [mem_singleton.mp he, mem_singleton.mp he']

/-- The cells of distinct tasks are distinct. -/
theorem disjoint_cells (hT : T.Valid E n) {δ δ' : Request.Task V Cell} (hδ : δ ∈ D.tasks) (hδ' : δ' ∈ D.tasks)
    (hne : δ ≠ δ') : Disjoint (J δ) (J δ') := by
  rw [disjoint_left]
  intro e he he'
  have h1 := card_le_card (F.common δ hδ δ' hδ' hne e he e he')
  rw [inter_self, hT.three e] at h1
  have h2 := card_union_le (D.ownT δ) (D.ownT δ')
  have h3 := D.card_ownT δ
  have h4 := D.card_ownT δ'
  omega

theorem deg_cells (hT : T.Valid E n) (v : V) :
    T.deg (D.cells T J) v = ∑ δ ∈ D.used T J, T.hit J δ v := by
  unfold Site.deg Request.cells
  rw [filter_biUnion, card_biUnion]
  · rfl
  · intro δ hδ δ' hδ' hne
    exact disjoint_filter_filter (F.disjoint_cells hT (D.used_sub T J hδ) (D.used_sub T J hδ') hne)

/-- At most one task uses a letter which is not its own. -/
theorem guests_le (v : V) : ∑ δ ∈ D.tasks with v ∉ D.ownT δ, T.hit J δ v ≤ 1 := by
  by_cases hz : ∃ δ ∈ D.tasks, v ∉ D.ownT δ ∧ T.hit J δ v ≠ 0
  · obtain ⟨δ, hδ, ho, h0⟩ := hz
    rw [sum_eq_single_of_mem δ (mem_filter.mpr ⟨hδ, ho⟩)]
    · exact F.hit_le hδ v
    · intro δ' hδ' hne
      obtain ⟨hδ', ho'⟩ := mem_filter.mp hδ'
      by_contra h1
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨e', he'⟩ := card_pos.mp (Nat.pos_of_ne_zero h1)
      obtain ⟨he, hv⟩ := mem_filter.mp he
      obtain ⟨he', hv'⟩ := mem_filter.mp he'
      rcases mem_union.mp (F.common δ hδ δ' hδ' hne.symm e he e' he' (mem_inter.mpr ⟨hv, hv'⟩)) with h | h
      · exact ho h
      · exact ho' h
  · push Not at hz
    rw [sum_eq_zero fun δ hδ => hz δ (mem_filter.mp hδ).1 (mem_filter.mp hδ).2]
    exact zero_le_one

/-! ### Marks -/

variable (hD : D.Valid T E n m)
include hD

theorem need_hits_le {v : V} (hv : v ∈ T.marks) : ∑ q ∈ D.need, T.hit J (.inl q) v ≤ 1 := by
  refine le_trans ?_ (F.guests_le v)
  rw [Request.tasks, sum_filter, sum_disjSum]
  refine le_add_right (sum_le_sum fun q hq => ?_)
  rw [if_pos (show v ∉ D.ownT (.inl q) from fun h => hD.pivot_marks q hq v h hv)]

theorem arrivals_add (v : V) : D.arrivals T J v 0 + D.arrivals T J v 1 = ∑ q ∈ D.need, T.hit J (.inl q) v := by
  unfold Request.arrivals
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have : D.side q v = 0 ∨ D.side q v = 1 := by omega
  rcases this with h | h <;> simp [h]

theorem arrivals_le {v : V} (hv : v ∈ T.marks) (k : Fin 2) : D.arrivals T J v k ≤ 1 := by
  have h1 := F.need_hits_le hD hv
  rw [← F.arrivals_add hD] at h1
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> omega

/-- No arrival replaces an exceptional place. -/
theorem arrivals_odd {v : V} {k : Fin 2} {q : Cell} (hp : D.place v k = some q) (ho : q ∈ D.odd) :
    D.arrivals T J v k = 0 := by
  refine sum_eq_zero fun q' hq' => ?_
  split_ifs with hk
  · by_contra h0
    obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨he, hv⟩ := mem_filter.mp he
    have h1 := (F.real _ (mem_need_tasks.mpr hq')).1 he
    exact (hD.ent_spec q' hq' e h1).2.2 v hv (hD.place_marks v k q hp).1 q (by rw [hk, hp]) ho
  · rfl

theorem hit_place {p : V × Fin 2 × Fin 2} (hp : D.NormalAt p.1 p.2.1) {v : V} (hv : v ∈ T.marks) :
    T.hit J (.inr p) v = if p.1 = v then 1 else 0 := by
  obtain ⟨-, e, -, -, hJ, -, hm, -⟩ := F.real _ (mem_place_tasks.mpr hp)
  have h1 : v ∈ T.A e ↔ p.1 = v := by
    have h2 : v ∈ T.A e ∩ T.marks ↔ v = p.1 := by rw [hm, mem_singleton]
    rw [← eq_comm, ← h2, mem_inter]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  unfold Site.hit
  rw [hJ, filter_singleton]
  simp only [h1]
  split_ifs <;> simp

/-- Contribution of the place `k` of the mark `v` to the degree. -/
theorem deg_mark (hT : T.Valid E n) {v : V} (hv : v ∈ T.marks) :
    T.deg (D.cells T J) v = ∑ k, (D.arrivals T J v k + (D.wanted v k - D.arrivals T J v k)) := by
  have hcopy : ∀ c : ℕ, c ≤ 2 → #{β : Fin 2 | (β : ℕ) < c} = c := fun c hc => by interval_cases c <;> decide
  rw [F.deg_cells hT, Request.used, sum_disjSum, sum_add_distrib, Fin.sum_univ_two, F.arrivals_add hD]
  congr 1
  rw [sum_congr rfl fun p hp => F.hit_place hD (mem_filter.mp hp).2.1 hv, sum_filter, Fintype.sum_prod_type,
    sum_eq_single v]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [← hcopy (D.wanted v k - D.arrivals T J v k) ((Nat.sub_le _ _).trans (D.wanted_le v k)), card_filter]
    refine sum_congr rfl fun β _ => ?_
    by_cases hN : D.NormalAt v k
    · simp [hN]
    · simp [hN, Request.wanted]
  · intro v' _ hne
    simp [hne]
  · simp

/-- At a real place, the arrivals and the kept copies fill exactly the wanted number. -/
theorem fill_place {v : V} {k : Fin 2} {q : Cell} (hp : D.place v k = some q) :
    D.arrivals T J v k + (D.wanted v k - D.arrivals T J v k) = D.wanted v k := by
  by_cases ho : q ∈ D.odd
  · rw [F.arrivals_odd hD hp ho]; omega
  · have h1 := F.arrivals_le hD (hD.place_marks v k q hp).1 k
    have h2 : 1 ≤ D.wanted v k := by
      unfold Request.wanted
      rw [if_pos ⟨q, hp, ho⟩]
      split_ifs <;> omega
    omega

end Filling

namespace Request.Valid

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} (hD : D.Valid T E n m)
include hD

/-- The partner of an exception is not exceptional. -/
theorem odd_partner {v : V} {k : Fin 2} {q q' : Cell} (hp : D.place v k = some q) (ho : q ∈ D.odd)
    (hp' : D.place v (k + 1) = some q') : q' ∉ D.odd := by
  obtain ⟨h1, h2⟩ := hD.partner v k q hp ho
  refine h2 q' ?_
  rw [← hp']
  congr 1
  omega

theorem wanted_odd {v : V} {k : Fin 2} {q : Cell} (hp : D.place v k = some q) (ho : q ∈ D.odd) : D.wanted v k = 0 := by
  refine if_neg ?_
  rintro ⟨q', h1, h2⟩
  rw [hp] at h1
  exact h2 (Option.some.inj h1 ▸ ho)

theorem wanted_none {v : V} {k : Fin 2} (hp : D.place v k = none) : D.wanted v k = 0 :=
  if_neg (by simp [NormalAt, hp])

/-- Two real places give two cells. -/
theorem wanted_full {v : V} (hp : ∀ k, (D.place v k).isSome) : D.wanted v 0 + D.wanted v 1 = 2 := by
  obtain ⟨q₀, h0⟩ := Option.isSome_iff_exists.mp (hp 0)
  obtain ⟨q₁, h1⟩ := Option.isSome_iff_exists.mp (hp 1)
  by_cases o0 : q₀ ∈ D.odd
  · have o1 := hD.odd_partner h0 o0 h1
    rw [hD.wanted_odd h0 o0]
    simp [wanted, NormalAt, h1, h0, o0, o1]
  · by_cases o1 : q₁ ∈ D.odd
    · rw [hD.wanted_odd h1 o1]
      simp [wanted, NormalAt, h1, h0, o0, o1]
    · simp [wanted, NormalAt, h1, h0, o0, o1]

/-- An empty partner asks for no second copy. -/
theorem wanted_half {v : V} {k : Fin 2} (hp : D.place v (k + 1) = none) : D.wanted v k ≤ 1 := by
  unfold wanted
  simp only [hp]
  split_ifs <;> simp_all

end Request.Valid

end

end Duplex.Patch
