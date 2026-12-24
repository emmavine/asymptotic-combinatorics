module

public import RS.LocalChange

/-!
# Weighted sums over spanning subgraphs
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage.Win (val neighbors mem_neighbors)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

abbrev Subgraphs {α : Type} (G : SimpleGraph α) := {H : SimpleGraph α // H ≤ G}

variable {α β ι : Type} {G : SimpleGraph α} {H : SimpleGraph β}

def indexed (F : ι → SimpleGraph β) : SimpleGraph (ι × β) where
  Adj u v := u.1 = v.1 ∧ (F u.1).Adj u.2 v.2
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def row (G : SimpleGraph (ι × β)) (i : ι) := G.comap (fun v => (i,v))

def rows (F : ι → SimpleGraph β) :
    Subgraphs (indexed F) ≃ (∀ i, Subgraphs (F i)) where
  toFun J i := ⟨row J.val i, fun _ _ h => (J.property h).2⟩
  invFun J := ⟨indexed fun i => (J i).val, fun _ _ h => ⟨h.1,(J _).property h.2⟩⟩
  left_inv J := by
    apply Subtype.ext
    ext ⟨i,u⟩ ⟨j,v⟩
    change (i = j ∧ J.val.Adj (i,u) (i,v)) ↔ J.val.Adj (i,u) (j,v)
    constructor
    · rintro ⟨rfl,h⟩; exact h
    · intro h
      have he : i = j := (J.property h).1
      exact ⟨he,by rwa [← he] at h⟩
  right_inv J := by
    funext i
    apply Subtype.ext
    ext u v
    exact and_iff_right rfl

def transport (e : α ≃ β) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) :
    Subgraphs H ≃ Subgraphs G where
  toFun J := ⟨J.val.comap e, fun _ _ ha => (h _ _).mpr (J.property ha)⟩
  invFun J := ⟨J.val.comap e.symm, fun a b ha => by
    simpa using (h _ _).mp (J.property ha)⟩
  left_inv J := by
    apply Subtype.ext
    ext u v
    change J.val.Adj (e (e.symm u)) (e (e.symm v)) ↔ _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  right_inv J := by
    apply Subtype.ext
    ext u v
    change J.val.Adj (e.symm (e u)) (e.symm (e v)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

def mass (G : SimpleGraph α) (w : α → ℕ → ℝ) : ℝ :=
  ∑ J : Subgraphs G, ∏ v, w v (val J.val v)

lemma mass_nonneg {w : α → ℕ → ℝ} (hw : ∀ v n, 0 ≤ w v n) :
    0 ≤ mass G w := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _

omit [DecidableEq α] [DecidableEq β] in
lemma val_comap (e : α ≃ β) (H : SimpleGraph β) (v : α) :
    val (H.comap e) v = val H (e v) := by
  apply card_bij (fun u _ => e u)
  · intro u hu
    have := mem_neighbors.mp hu
    exact mem_neighbors.mpr this
  · exact fun _ _ _ _ h => e.injective h
  · intro w hw
    refine ⟨e.symm w,mem_neighbors.mpr ?_,e.apply_symm_apply _⟩
    change H.Adj (e v) (e (e.symm w))
    rw [e.apply_symm_apply]
    exact mem_neighbors.mp hw

lemma mass_relabel (e : α ≃ β) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b))
    (w : β → ℕ → ℝ) : mass G (w ∘ e) = mass H w := by
  unfold mass
  rw [← Equiv.sum_comp (transport e h)]
  refine sum_congr rfl fun J _ => ?_
  rw [← Equiv.prod_comp e]
  exact prod_congr rfl fun _ _ => congrArg (w _) (val_comap e J.val _)

omit [DecidableEq ι] [DecidableEq β] in
lemma val_indexed (F : ι → SimpleGraph β) (i : ι) (v : β) :
    val (indexed F) (i,v) = val (F i) v := by
  symm
  apply card_bij (fun u _ => (i,u))
  · exact fun _ h => mem_neighbors.mpr ⟨rfl,mem_neighbors.mp h⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨j,u⟩ hu
    obtain ⟨he,h⟩ := mem_neighbors.mp hu
    exact ⟨u,mem_neighbors.mpr h,Prod.ext he rfl⟩

theorem mass_indexed (F : ι → SimpleGraph β) (w : (ι × β) → ℕ → ℝ) :
    mass (indexed F) w = ∏ i, mass (F i) (fun u => w (i,u)) := by
  unfold mass
  rw [← Equiv.sum_comp (rows F).symm, Fintype.prod_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => prod_congr rfl fun u _ =>
    congrArg (w (i,u)) (val_indexed (fun j => (J j).val) i u)

end Gray3.DegreeModel
