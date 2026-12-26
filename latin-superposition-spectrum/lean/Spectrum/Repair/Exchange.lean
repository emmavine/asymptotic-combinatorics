module

public import Spectrum.Repair.Final

/-!
# The repair lemma: the exchange of matchings along the paths
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

variable {n d b : ℕ} (S : Sys n d b) (ω : Fin (d + b) × Fin 4 → Bool) {p B : ℝ} (N : Num n d b p B)
  (R : Reserves S p B ω) (τ : Dem S ω → Path n) (su : ∀ δ, qP S ω δ (τ δ) ≠ 0)
  (dj : ∀ δ δ', δ ≠ δ' → ∀ k k', edge S ω δ (τ δ) k ≠ edge S ω δ' (τ δ') k')

/-- The `j`-th inner row of a path. -/
def row3 (t : Path n) : Fin 3 → Fin n := ![t.1, t.2.1, t.2.2]

/-- The row which gets the column of the `j`-th new edge. -/
noncomputable def old (δ : Dem S ω) : Fin 4 → Fin n := ![δ.1.2, (τ δ).1, (τ δ).2.1, (τ δ).2.2]

noncomputable def new (δ : Dem S ω) : Fin 4 → Fin n :=
  ![mu S δ.1.1 (τ δ).1, mu S δ.1.1 (τ δ).2.1, mu S δ.1.1 (τ δ).2.2, phi S δ.1.1 δ.1.2]

/-- The position of the `j`-th new edge among the seven. -/
def pos : Fin 4 → Fin 7 := ![0, 2, 4, 6]

theorem new_edge (δ : Dem S ω) (j : Fin 4) : (old S ω τ δ j, new S ω τ δ j) = edge S ω δ (τ δ) (pos j) := by
  fin_cases j <;> rfl

include su

theorem row_Dm (δ : Dem S ω) (j : Fin 3) : row3 (τ δ) j ∈ Dm S δ.1.1 := by
  have h := supp S ω (su δ)
  fin_cases j
  · exact (mem_filter.1 h.2.1).2.1
  · exact h.1
  · exact (mem_filter.1 (mem_of_mem_erase h.2.2)).2.1

/-- A new edge is a reserved edge of `G`. -/
theorem new_res (δ : Dem S ω) (j : Fin 4) : S.G (old S ω τ δ j) (new S ω τ δ j) ∧
    ω (S.col (old S ω τ δ j) (new S ω τ δ j), j) = true := by
  have h := supp S ω (su δ)
  have h1 := (mem_filter.1 h.2.1).2
  have h3 := (mem_filter.1 (mem_of_mem_erase h.2.2)).2
  fin_cases j
  · exact ⟨h1.2.1, h1.2.2.1⟩
  · exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
  · exact ⟨h3.2.1, h3.2.2.1⟩
  · exact ⟨h3.2.2.2.1, h3.2.2.2.2⟩

theorem new_not_kept (δ : Dem S ω) (j : Fin 4) : ¬Kept S ω (S.col (old S ω τ δ j) (new S ω τ δ j)) := by
  intro k
  have h := (new_res S ω τ su δ j).2
  rw [k.2 j] at h
  exact Bool.false_ne_true h

/-- The three inner rows of a path are distinct. -/
theorem row_inj (δ : Dem S ω) : Function.Injective (row3 (τ δ)) := by
  have h := supp S ω (su δ)
  have key : ∀ (u v : Fin n) (j : Fin 4), u ∈ Dm S δ.1.1 → u = v → S.G u (mu S δ.1.1 v) →
      ω (S.col u (mu S δ.1.1 v), j) = true → False := by
    intro u v j um e _ r
    subst e
    rw [(mu_spec S um).2, δ.2.1.2 j] at r
    exact Bool.false_ne_true r
  have h1 := (mem_filter.1 h.2.1).2
  have h3 := (mem_filter.1 (mem_of_mem_erase h.2.2)).2
  have a : (τ δ).1 ≠ (τ δ).2.1 := fun e => key _ _ 1 h1.1 e h1.2.2.2.1 h1.2.2.2.2
  have c : (τ δ).2.1 ≠ (τ δ).2.2 := fun e => key _ _ 2 h.1 e h3.2.1 h3.2.2.1
  have e : (τ δ).2.2 ≠ (τ δ).1 := ne_of_mem_erase h.2.2
  intro j k jk
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | exact absurd jk a
    | exact absurd jk.symm a
    | exact absurd jk c
    | exact absurd jk.symm c
    | exact absurd jk e
    | exact absurd jk.symm e

include dj

/-- Two paths of the same colour have no inner row in common. -/
theorem rows_apart {δ δ' : Dem S ω} (c : δ.1.1 = δ'.1.1) {j k : Fin 3} (e : row3 (τ δ) j = row3 (τ δ') k) :
    δ = δ' ∧ j = k := by
  by_cases h : δ = δ'
  · subst h
    exact ⟨rfl, row_inj S ω τ su δ e⟩
  have at_ : ∀ (δ : Dem S ω) (j : Fin 3), ∃ k, edge S ω δ (τ δ) k = (row3 (τ δ) j, mu S δ.1.1 (row3 (τ δ) j)) := by
    intro δ j
    fin_cases j
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
  obtain ⟨k1, h1⟩ := at_ δ j
  obtain ⟨k2, h2⟩ := at_ δ' k
  exact absurd (by rw [h1, h2, e, c]) (dj δ δ' h k1 k2)

/-- The new matching of the colour `i`. -/
noncomputable def Fz (i : Fin (d + b)) (z : Fin n) : Fin n :=
  if h : ∃ q : Dem S ω × Fin 4, q.1.1.1 = i ∧ old S ω τ q.1 q.2 = z then new S ω τ h.choose.1 h.choose.2
  else mu S i z

omit su dj in
theorem old_succ (δ : Dem S ω) (j : Fin 3) : old S ω τ δ j.succ = row3 (τ δ) j := by
  fin_cases j <;> rfl

theorem old_inj {i : Fin (d + b)} {q q' : Dem S ω × Fin 4} (h : q.1.1.1 = i) (h' : q'.1.1.1 = i)
    (e : old S ω τ q.1 q.2 = old S ω τ q'.1 q'.2) : q = q' := by
  obtain ⟨δ, j⟩ := q
  obtain ⟨δ', j'⟩ := q'
  dsimp only at h h' e
  have c : δ.1.1 = δ'.1.1 := h.trans h'.symm
  have X : ∀ δ : Dem S ω, old S ω τ δ 0 = δ.1.2 := fun δ => rfl
  have no : ∀ (δ δ' : Dem S ω) (j : Fin 3), δ.1.1 = δ'.1.1 → δ.1.2 ≠ row3 (τ δ') j := by
    intro δ δ' j c e
    have m := row_Dm S ω τ su δ' j
    rw [← e, ← c] at m
    exact (mem_compl.1 δ.2.2) m
  induction j using Fin.cases with
  | zero =>
    induction j' using Fin.cases with
    | zero =>
      rw [X, X] at e
      have : δ = δ' := Subtype.ext (Prod.ext c e)
      rw [this]
    | succ j' =>
      rw [X, old_succ] at e
      exact absurd e (no δ δ' j' c)
  | succ j =>
    induction j' using Fin.cases with
    | zero =>
      rw [X, old_succ] at e
      exact absurd e.symm (no δ' δ j c.symm)
    | succ j' =>
      rw [old_succ, old_succ] at e
      obtain ⟨a, b⟩ := rows_apart S ω τ su dj c e
      rw [a, b]

theorem Fz_old {i : Fin (d + b)} (δ : Dem S ω) (j : Fin 4) (h : δ.1.1 = i) :
    Fz S ω τ i (old S ω τ δ j) = new S ω τ δ j := by
  have ex : ∃ q : Dem S ω × Fin 4, q.1.1.1 = i ∧ old S ω τ q.1 q.2 = old S ω τ δ j := ⟨(δ, j), h, rfl⟩
  unfold Fz
  rw [dif_pos ex]
  have e := old_inj S ω τ su dj (q := ex.choose) (q' := (δ, j)) ex.choose_spec.1 h ex.choose_spec.2
  rw [e]

/-- A value of the new matching is a new edge or an old one. -/
theorem Fz_cases {i : Fin (d + b)} (ki : Kept S ω i) (z : Fin n) :
    (∃ δ j, δ.1.1 = i ∧ old S ω τ δ j = z ∧ Fz S ω τ i z = new S ω τ δ j) ∨
      (z ∈ Dm S i ∧ Fz S ω τ i z = mu S i z) := by
  by_cases h : ∃ q : Dem S ω × Fin 4, q.1.1.1 = i ∧ old S ω τ q.1 q.2 = z
  · obtain ⟨⟨δ, j⟩, c, e⟩ := h
    exact Or.inl ⟨δ, j, c, e, e ▸ Fz_old S ω τ su dj δ j c⟩
  refine Or.inr ⟨?_, dif_neg h⟩
  by_contra m
  exact h ⟨(⟨(i, z), ki, mem_compl.2 m⟩, 0), rfl, rfl⟩

theorem Fz_G {i : Fin (d + b)} (ki : Kept S ω i) (z : Fin n) : S.G z (Fz S ω τ i z) := by
  rcases Fz_cases S ω τ su dj ki z with ⟨δ, j, _, e, v⟩ | ⟨m, v⟩
  · rw [v, ← e]; exact (new_res S ω τ su δ j).1
  · rw [v]; exact (mu_spec S m).1

theorem Fz_bij {i : Fin (d + b)} (ki : Kept S ω i) : Function.Bijective (Fz S ω τ i) := by
  refine Finite.surjective_iff_bijective.1 fun y => ?_
  by_cases h : y ∈ Ym S i
  · obtain ⟨x, hx, e⟩ := phi_surj S h
    set δ : Dem S ω := ⟨(i, x), ki, hx⟩ with hδ
    exact ⟨old S ω τ δ 3, (Fz_old S ω τ su dj δ 3 rfl).trans e⟩
  have : y ∈ (Ym S i)ᶜ := mem_compl.2 h
  rw [← image_mu, mem_image] at this
  obtain ⟨w, wm, rfl⟩ := this
  by_cases u : ∃ δ : Dem S ω, ∃ j : Fin 3, δ.1.1 = i ∧ row3 (τ δ) j = w
  · obtain ⟨δ, j, c, e⟩ := u
    refine ⟨old S ω τ δ j.castSucc, (Fz_old S ω τ su dj δ _ c).trans ?_⟩
    rw [← e, ← c]
    fin_cases j <;> rfl
  refine ⟨w, dif_neg fun ⟨⟨δ, j⟩, c, e⟩ => ?_⟩
  induction j using Fin.cases with
  | zero =>
    have m := δ.2.2
    dsimp only at c e
    change δ.1.2 = w at e
    rw [c, e] at m
    exact mem_compl.1 m wm
  | succ j =>
    rw [old_succ] at e
    exact u ⟨δ, j, c, e⟩

theorem Fz_disjoint {i i' : Fin (d + b)} (ki : Kept S ω i) (ki' : Kept S ω i') {z : Fin n}
    (e : Fz S ω τ i z = Fz S ω τ i' z) : i = i' := by
  by_contra ne
  have mix : ∀ (i i' : Fin (d + b)), Kept S ω i' → ∀ (δ : Dem S ω) (j : Fin 4), old S ω τ δ j = z → z ∈ Dm S i' →
      new S ω τ δ j = mu S i' z → False := by
    intro _ i' ki' δ j o m v
    refine new_not_kept S ω τ su δ j ?_
    rw [o, v, (mu_spec S m).2]
    exact ki'
  rcases Fz_cases S ω τ su dj ki z with ⟨δ, j, c, o, v⟩ | ⟨m, v⟩ <;>
    rcases Fz_cases S ω τ su dj ki' z with ⟨δ', j', c', o', v'⟩ | ⟨m', v'⟩
  · have dd : δ ≠ δ' := fun h => ne (c.symm.trans ((congrArg (fun δ : Dem S ω => δ.1.1) h).trans c'))
    refine dj δ δ' dd (pos j) (pos j') ?_
    rw [← new_edge, ← new_edge, o, o', ← v, ← v', e]
  · exact mix i i' ki' δ j o m' (v.symm.trans (e.trans v'))
  · exact mix i' i ki δ' j' o' m (v'.symm.trans (e.symm.trans v))
  · apply ne
    have h := (mu_spec S m).2
    rw [← v, e, v', (mu_spec S m').2] at h
    exact h.symm

/-- The new matching keeps all the edges of `mu` but at most four for each demand. -/
theorem Fz_keeps {i : Fin (d + b)} (ki : Kept S ω i) :
    n ≤ (univ.filter fun z => z ∈ Dm S i ∧ Fz S ω τ i z = mu S i z).card + 4 * hm S i := by
  set good := univ.filter fun z => z ∈ Dm S i ∧ Fz S ω τ i z = mu S i z with hg
  have sub : goodᶜ ⊆ (Xm S i ×ˢ (univ : Finset (Fin 4))).image fun q =>
      if h : q.1 ∈ Xm S i then old S ω τ ⟨(i, q.1), ki, h⟩ q.2 else q.1 := by
    intro z hz
    rw [mem_compl] at hz
    rw [mem_image]
    rcases Fz_cases S ω τ su dj ki z with ⟨δ, j, c, o, v⟩ | ⟨m, v⟩
    swap
    · exact absurd (mem_filter.2 ⟨mem_univ _, m, v⟩) hz
    obtain ⟨⟨i', x⟩, k, hx⟩ := δ
    dsimp only at c
    subst c
    refine ⟨(x, j), mem_product.2 ⟨hx, mem_univ _⟩, ?_⟩
    rw [dif_pos hx]
    exact o
  have c := card_le_card sub
  have c' := c.trans card_image_le
  rw [card_product, card_univ, Fintype.card_fin] at c'
  have s := card_add_card_compl good
  rw [Fintype.card_fin] at s
  unfold hm
  omega

end Spectrum.Rep
