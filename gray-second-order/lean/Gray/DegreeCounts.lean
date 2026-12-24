module

public import Gray.GraphMass
public import RS.Portals

/-!
# Degree model: matchings and factors
-/

@[expose] public section

open SimpleGraph Finset RuskeySavage
open RuskeySavage.Win (val neighbors mem_neighbors)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α]

def edgeFamily (G : SimpleGraph α) : Finset (Finset (Sym2 α)) :=
  univ.filter fun E => ∀ e ∈ E, e ∈ G.edgeSet

def factors (G : SimpleGraph α) (b : α → ℕ) :=
  (edgeFamily G).filter fun E => ∀ v, deg E v = b v

def perfect (G : SimpleGraph α) := (univ : Finset (Finset (Sym2 α))).filter (IsPerfectMatchingOf G)

def PM (G : SimpleGraph α) := (perfect G).card

def matchings (G : SimpleGraph α) := (univ : Finset (Finset (Sym2 α))).filter (IsMatchingOf G)

def partition (G : SimpleGraph α) (z : ℝ) := ∑ M ∈ matchings G, z ^ M.card

def fixDegree (b k : ℕ) : ℝ := if k = b then 1 else 0
def activity (z : ℝ) (k : ℕ) : ℝ := if k ≤ 1 then Real.sqrt z ^ k else 0

lemma fix_nonneg (b k : ℕ) : 0 ≤ fixDegree b k := by unfold fixDegree; split <;> norm_num

lemma activity_nonneg (z : ℝ) (k : ℕ) : 0 ≤ activity z k := by
  unfold activity
  split
  · positivity
  · exact le_rfl

lemma mem_edgeFamily {G : SimpleGraph α} {E : Finset (Sym2 α)} :
    E ∈ edgeFamily G ↔ ∀ e ∈ E, e ∈ G.edgeSet := by simp [edgeFamily]

lemma mem_perfect {G : SimpleGraph α} {M : Finset (Sym2 α)} :
    M ∈ perfect G ↔ IsPerfectMatchingOf G M := by simp [perfect]

lemma mem_matchings {G : SimpleGraph α} {M : Finset (Sym2 α)} :
    M ∈ matchings G ↔ IsMatchingOf G M := by simp [matchings]

lemma perfect_eq (G : SimpleGraph α) : perfect G = factors G (fun _ => 1) := by
  ext E
  rw [mem_perfect, factors, mem_filter, mem_edgeFamily]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun v => (h.2 v).le⟩,h.2⟩⟩

lemma val_deg (G : SimpleGraph α) (v : α) : val G v = deg G.edgeFinset v := by
  have he : neighbors G v = G.neighborFinset v := by
    ext w
    exact mem_neighbors.trans (G.mem_neighborFinset _ _).symm
  rw [Win.val, he, card_neighborFinset_eq_degree, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter]
  rfl

lemma edge_subgraph {G : SimpleGraph α} {E : Finset (Sym2 α)} (he : E ∈ edgeFamily G) :
    ∃ H : Subgraphs G, H.val.edgeFinset = E := by
  have hs := mem_edgeFamily.mp he
  suffices ∀ H : Subgraphs G, H.val = fromEdgeSet E → H.val.edgeFinset = E by
    let H : Subgraphs G := ⟨fromEdgeSet E,(fromEdgeSet_le _).mpr (fun e h => hs _ h.1)⟩
    exact ⟨H, this H rfl⟩
  intro H hh
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset,mem_edgeSet,hh,fromEdgeSet_adj,mem_coe]
    exact and_iff_left_of_imp fun h => ((mem_edgeSet _).mp (hs _ h)).ne

theorem mass_edges (G : SimpleGraph α) (w : α → ℕ → ℝ) :
    mass G w = ∑ E ∈ edgeFamily G, ∏ v, w v (deg E v) := by
  refine sum_bij (fun H _ => H.val.edgeFinset) ?_ ?_ ?_ ?_
  · exact fun H _ => mem_edgeFamily.mpr fun _ h => edgeSet_mono H.property (mem_edgeFinset.mp h)
  · exact fun _ _ _ _ h => Subtype.ext (edgeFinset_inj.mp h)
  · intro E he
    obtain ⟨H,h⟩ := edge_subgraph he
    exact ⟨H,mem_univ _,h⟩
  · exact fun _ _ => prod_congr rfl fun v _ => congrArg (w v) (val_deg _ _)

lemma mass_factors (G : SimpleGraph α) (b : α → ℕ) :
    mass G (fun v => fixDegree (b v)) = (factors G b).card := by
  rw [mass_edges, factors, ← sum_boole]
  apply sum_congr rfl
  intro E _
  simp [fixDegree,prod_boole]

lemma mass_perfect (G : SimpleGraph α) : mass G (fun _ => fixDegree 1) = PM G := by
  rw [PM, perfect_eq, ← mass_factors]

lemma mass_partition (G : SimpleGraph α) {z : ℝ} (hz : 0 ≤ z) :
    mass G (fun _ => activity z) = partition G z := by
  have he : matchings G = (edgeFamily G).filter (fun M => ∀ v, deg M v ≤ 1) := by
    ext M
    rw [mem_matchings,mem_filter,mem_edgeFamily]
    rfl
  rw [mass_edges, partition,he,sum_filter]
  refine sum_congr rfl fun E hE => ?_
  have hl : IsLoopless E := fun _ h => G.not_isDiag_of_mem_edgeSet (mem_edgeFamily.mp hE _ h)
  simp only [activity,prod_ite_zero,mem_univ,forall_const,prod_pow_eq_pow_sum,WP3.sum_deg hl,
    pow_mul,Real.sq_sqrt hz]

lemma partition_pos (G : SimpleGraph α) {z : ℝ} (hz : 0 ≤ z) : 0 < partition G z := by
  apply sum_pos' (fun _ _ => pow_nonneg hz _)
  exact ⟨∅,mem_matchings.mpr ⟨by simp,by simp [deg]⟩,by simp⟩

end Gray3.DegreeModel
