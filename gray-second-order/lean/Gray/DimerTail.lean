module

public import Gray.DimerDelete
public import Gray.AlternatingPairs
public import Mathlib

/-!
# Recursion of the messages of weighted matchings
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel.Dimer

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {w : Sym2 α → ℝ} {S T : Finset α} {x y : α}
variable {β : Type} [Fintype β] [DecidableEq β] {H : SimpleGraph β}
  {v : Sym2 β → ℝ} {t : ℝ}

theorem Z_embedding (e : α ↪ β) (S : Finset α)
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ H.Adj (e a) (e b))
    (hw : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → w s(a,b) = v s(e a,e b)) :
    Z G w S = Z H v (S.map e) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h,Z_empty]
    have hmap : insideNeighbors H (S.map e) (e x) = (insideNeighbors G S x).map e := by
      ext z
      rw [mem_insideNeighbors,mem_map,mem_map]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hadj⟩
        exact ⟨a,mem_insideNeighbors.mpr ⟨ha,(he x hx a ha).mpr hadj⟩,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨ha,hadj⟩ := mem_insideNeighbors.mp ha
        exact ⟨⟨a,ha,rfl⟩,(he x hx a ha).mp hadj⟩
    have hh (T : Finset α) (hT : T ⊆ S.erase x) : Z G w T = Z H v (T.map e) := by
      have hts := hT.trans (erase_subset x S)
      exact ih T (lt_of_le_of_lt hT (erase_ssubset hx))
        (fun a ha b hb => he a (hts ha) b (hts hb))
        (fun a ha b hb => hw a (hts ha) b (hts hb))
    rw [Z_delete _ _ hx,Z_delete H v (mem_map.mpr ⟨_,hx,rfl⟩),hmap,sum_map,
      hh (S.erase x) (Subset.refl _),map_erase]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy,hxy⟩ := mem_insideNeighbors.mp hy
    rw [hw x hx y hy hxy,hh _ (erase_subset _ _),map_erase,map_erase]

def Invariant (G : SimpleGraph α) (w : Sym2 α → ℝ) :=
  ∀ x y, ∃ e : Equiv.Perm α, e x = y ∧
    (∀ a b, G.Adj a b ↔ G.Adj (e a) (e b)) ∧
    (∀ a b, G.Adj a b → w s(a,b) = w s(e a,e b))

lemma Invariant.const (h : Invariant G w) (x y : α) : monomer G w x = monomer G w y := by
  obtain ⟨e,he,ha,hw⟩ := h x y
  have hh := Z_embedding (G := G) (H := G) (w := w) (v := w) e.toEmbedding (univ.erase x)
    (fun a _ b _ => ha a b) (fun a _ b _ => hw a b)
  rw [map_erase,map_eq_of_subset (subset_univ _),Equiv.toEmbedding_apply,he] at hh
  rw [monomer_eq,monomer_eq,hh]

def message (G : SimpleGraph α) (w : Sym2 α → ℝ) (S : Finset α) (x : α) :=
  Z G w (S.erase x) / Z G w S

theorem message_step (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (hx : x ∈ S) :
    message G w S x = (1 + ∑ y ∈ insideNeighbors G S x,
      w s(x,y) * message G w (S.erase x) y)⁻¹ := by
  have hp := Z_pos G hw (S.erase x)
  simp_rw [message,← mul_div_assoc,← sum_div]
  rw [← div_self hp.ne',← add_div,← Z_delete G w hx,inv_div]

end Gray3.DegreeModel.Dimer
