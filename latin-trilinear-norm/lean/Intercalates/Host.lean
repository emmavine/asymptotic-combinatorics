module

public import Intercalates.Defs

@[expose] public section

/-!
# Perfect matchings of a dense bipartite host: switchings

`G : V → V → Prop` is the host, columns first. Once `m` columns and `m` symbols have been removed, what is left is
described by the set `A` of the remaining columns and a permutation `ρ`: the remaining symbols are `ρ(A)`, and
`pm G A ρ` is the set of the permutations which agree with `ρ` outside `A` and use edges of `G` on `A`.
Only `ρ(A)` and the values of `ρ` outside `A` matter. Removing the edge `uv` changes `(A, ρ)` into
`(A.erase u, rep ρ u v)`; the matchings which contain `uv` are *equal* to the matchings of the smaller host.
-/

namespace Intercalates

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

/-- Perfect matchings of `G` between the columns `A` and the symbols `ρ(A)`. -/
def pm (A : Finset V) (ρ : Perm V) : Finset (Perm V) :=
  univ.filter fun σ => (∀ c ∉ A, σ c = ρ c) ∧ ∀ c ∈ A, G c (σ c)

/-- The remaining symbols. -/
def syms (A : Finset V) (ρ : Perm V) : Finset V := A.map ρ.toEmbedding

/-- `ρ`, modified so that `u` has the symbol `v`. -/
def rep (ρ : Perm V) (u v : V) : Perm V := swap (ρ u) v * ρ

/-- Perfect matchings containing the edge `uv`. -/
def pmE (A : Finset V) (ρ : Perm V) (u v : V) : Finset (Perm V) := (pm G A ρ).filter fun σ => σ u = v

/-- Perfect matchings containing the edges `uv` and `xy`. -/
def pm2 (A : Finset V) (ρ : Perm V) (u v x y : V) : Finset (Perm V) :=
  (pm G A ρ).filter fun σ => σ u = v ∧ σ x = y

/-- Neighbours of the column `c`. -/
def nC (A : Finset V) (ρ : Perm V) (c : V) : Finset V := (syms A ρ).filter fun s => G c s

/-- Neighbours of the symbol `s`. -/
def nS (A : Finset V) (s : V) : Finset V := A.filter fun c => G c s

/-- Non-neighbours of the column `c`. -/
def mC (A : Finset V) (ρ : Perm V) (c : V) : Finset V := (syms A ρ).filter fun s => ¬G c s

/-- Non-neighbours of the symbol `s`. -/
def mS (A : Finset V) (s : V) : Finset V := A.filter fun c => ¬G c s

/-- Neighbours of the symbol `b` which are not neighbours of the symbol `a`. -/
def diffS (A : Finset V) (a b : V) : Finset V := (nS G A b).filter fun x => ¬G x a

variable {G} {A : Finset V} {ρ σ : Perm V} {u v v' w x s : V}

theorem mem_pm : σ ∈ pm G A ρ ↔ (∀ c ∉ A, σ c = ρ c) ∧ ∀ c ∈ A, G c (σ c) := by simp [pm]

theorem pm_univ (ρ : Perm V) : pm G univ ρ = matchings G := by
  ext σ; simp [pm, matchings]

theorem mem_syms : s ∈ syms A ρ ↔ ∃ c ∈ A, ρ c = s := by
  simp only [syms, mem_map, Equiv.coe_toEmbedding]

theorem apply_mem_syms (h : u ∈ A) : ρ u ∈ syms A ρ := mem_syms.2 ⟨u, h, rfl⟩

theorem syms_univ (ρ : Perm V) : syms univ ρ = univ := by simp [syms]

theorem card_syms (A : Finset V) (ρ : Perm V) : (syms A ρ).card = A.card := card_map _

theorem pm_apply_mem (h : σ ∈ pm G A ρ) (hu : u ∈ A) : σ u ∈ syms A ρ := by
  obtain ⟨h1, -⟩ := mem_pm.1 h
  refine mem_syms.2 ⟨ρ.symm (σ u), ?_, by simp⟩
  by_contra hn
  have e := h1 _ hn
  rw [apply_symm_apply] at e
  exact hn (by rw [σ.injective e]; exact hu)

theorem symm_apply_mem (h : σ ∈ pm G A ρ) (hs : s ∈ syms A ρ) : σ.symm s ∈ A := by
  obtain ⟨h1, -⟩ := mem_pm.1 h
  obtain ⟨c, hc, rfl⟩ := mem_syms.1 hs
  by_contra hn
  have e := h1 _ hn
  rw [apply_symm_apply] at e
  exact hn (ρ.injective e ▸ hc)

theorem card_nC_add (A : Finset V) (ρ : Perm V) (c : V) : (nC G A ρ c).card + (mC G A ρ c).card = A.card := by
  unfold nC mC
  rw [card_filter_add_card_filter_not, card_syms]

theorem card_nS_add (A : Finset V) (s : V) : (nS G A s).card + (mS G A s).card = A.card :=
  card_filter_add_card_filter_not _

/-! ## Removing an edge -/

theorem rep_self (ρ : Perm V) (u v : V) : rep ρ u v u = v := by simp [rep]

theorem rep_of_notMem (hu : u ∈ A) (hv : v ∈ syms A ρ) {c : V} (hc : c ∉ A) : rep ρ u v c = ρ c := by
  obtain ⟨a, ha, rfl⟩ := mem_syms.1 hv
  rw [rep, Perm.mul_apply, swap_apply_of_ne_of_ne]
  · exact fun e => hc (ρ.injective e ▸ hu)
  · exact fun e => hc (ρ.injective e ▸ ha)

theorem syms_erase (hu : u ∈ A) (hv : v ∈ syms A ρ) : syms (A.erase u) (rep ρ u v) = (syms A ρ).erase v := by
  have card : ((syms A ρ).erase v).card = (syms (A.erase u) (rep ρ u v)).card := by
    rw [card_erase_of_mem hv, card_syms, card_syms, card_erase_of_mem hu]
  refine eq_of_subset_of_card_le (fun s hs => ?_) card.le
  obtain ⟨c, hc, rfl⟩ := mem_syms.1 hs
  obtain ⟨cu, hcA⟩ := mem_erase.1 hc
  have ne : rep ρ u v c ≠ v := fun e => cu ((rep ρ u v).injective (e.trans (rep_self ρ u v).symm))
  refine mem_erase.2 ⟨ne, ?_⟩
  by_cases h : ρ c = v
  · rw [rep, Perm.mul_apply, h, swap_apply_right]; exact apply_mem_syms hu
  · rw [rep, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => cu (ρ.injective e)) h]; exact apply_mem_syms hcA

theorem pmE_eq (hu : u ∈ A) (hv : v ∈ syms A ρ) (h : G u v) : pmE G A ρ u v = pm G (A.erase u) (rep ρ u v) := by
  ext σ
  unfold pmE
  rw [mem_filter, mem_pm, mem_pm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun c hc => ?_, fun c hc => h2 c (mem_erase.1 hc).2⟩
    by_cases cu : c = u
    · rw [cu, h3, rep_self]
    · have : c ∉ A := fun q => hc (mem_erase.2 ⟨cu, q⟩)
      rw [h1 c this, rep_of_notMem hu hv this]
  · rintro ⟨h1, h2⟩
    have hs : σ u = v := by rw [h1 u (by simp), rep_self]
    refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, hs⟩
    · rw [h1 c fun q => hc (mem_erase.1 q).2, rep_of_notMem hu hv hc]
    · by_cases cu : c = u
      · rw [cu, hs]; exact h
      · exact h2 c (mem_erase.2 ⟨cu, hc⟩)

theorem pm2_eq (hu : u ∈ A) (hv : v ∈ syms A ρ) (h : G u v) (x y : V) :
    pm2 G A ρ u v x y = pmE G (A.erase u) (rep ρ u v) x y := by
  have e : pm2 G A ρ u v x y = (pmE G A ρ u v).filter fun σ => σ x = y := by
    unfold pm2 pmE; rw [filter_filter]
  rw [e, pmE_eq hu hv h]; rfl

theorem adj_of_pmE (hu : u ∈ A) (h : σ ∈ pmE G A ρ u v) : G u v := by
  obtain ⟨hp, hs⟩ := mem_filter.1 h
  exact hs ▸ (mem_pm.1 hp).2 u hu

/-! ## Existence -/

/-- A bipartite host with few missing edges has a perfect matching (Hall). -/
theorem pm_nonempty {d : ℕ} (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d) (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d)
    (h2 : 2 * d < A.card) : (pm G A ρ).Nonempty := by
  classical
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion fun c => nC G A ρ c.1).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    by_cases hS1 : S.card + d ≤ A.card
    · have a := card_nC_add (G := G) A ρ c.1
      have b := hC c.1 c.2
      have e : (nC G A ρ c.1).card ≤ (S.biUnion fun c => nC G A ρ c.1).card :=
        card_le_card (subset_biUnion_of_mem (fun c : A => nC G A ρ c.1) hc)
      omega
    · have sub : syms A ρ ⊆ S.biUnion fun c => nC G A ρ c.1 := by
        intro s hs
        by_contra hn
        have q : S.map (Function.Embedding.subtype _) ⊆ mS G A s := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
          exact mem_filter.2 ⟨y.2, fun g => hn (mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hs, g⟩⟩)⟩
        have a := card_le_card q
        rw [card_map] at a
        have b := hS s hs
        omega
      have a := card_le_card sub
      rw [card_syms] at a
      have b : S.card ≤ A.card := by simpa using card_le_univ S
      omega
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective fun c : A => nC G A ρ c.1).1 hall
  let g : V → V := fun c => if h : c ∈ A then f ⟨c, h⟩ else ρ c
  have g1 : ∀ c (h : c ∈ A), g c = f ⟨c, h⟩ := fun c h => dif_pos h
  have g2 : ∀ c, c ∉ A → g c = ρ c := fun c h => dif_neg h
  have cross : ∀ a b, a ∈ A → b ∉ A → g a ≠ g b := by
    intro a b ha hb e
    rw [g1 a ha, g2 b hb] at e
    obtain ⟨c, hc, q⟩ := mem_syms.1 (mem_filter.1 (hf ⟨a, ha⟩)).1
    exact hb (ρ.injective (q.trans e) ▸ hc)
  have ginj : Function.Injective g := by
    intro a b e
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · rw [g1 a ha, g1 b hb] at e
      exact congrArg Subtype.val (finj e)
    · exact absurd e (cross a b ha hb)
    · exact absurd e.symm (cross b a hb ha)
    · rw [g2 a ha, g2 b hb] at e
      exact ρ.injective e
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), mem_pm.2 ⟨fun c hc => g2 c hc, fun c hc => ?_⟩⟩
  change G c (g c)
  rw [g1 c hc]
  exact (mem_filter.1 (hf ⟨c, hc⟩)).2

/-! ## Exchanging the symbols of two columns -/

theorem mul_swap_mem (h : σ ∈ pm G A ρ) (hu : u ∈ A) (hx : x ∈ A) (g1 : G u (σ x)) (g2 : G x (σ u)) :
    σ * swap u x ∈ pm G A ρ := by
  obtain ⟨h1, h2⟩ := mem_pm.1 h
  refine mem_pm.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have cu : c ≠ u := fun e => hc (e ▸ hu)
    have cx : c ≠ x := fun e => hc (e ▸ hx)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne cu cx, h1 c hc]
  · rw [Perm.mul_apply]
    by_cases cu : c = u
    · rw [cu, swap_apply_left]; exact g1
    by_cases cx : c = x
    · rw [cx, swap_apply_right]; exact g2
    rw [swap_apply_of_ne_of_ne cu cx]; exact h2 c hc

theorem mul_swap_cancel (σ : Perm V) (a b : V) : σ * swap a b * swap a b = σ := by
  rw [mul_assoc, swap_mul_self, mul_one]

end Intercalates
