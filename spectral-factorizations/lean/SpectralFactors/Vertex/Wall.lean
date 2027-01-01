module

public import SpectralFactors.Vertex.Sample

@[expose] public section

/-! A lower bound for the expected sampled boundary, including dependent endpoints. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Sample

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G H : Edges V} {U T S e : Finset V} {x y : V} {B D a p q h k : ℝ}
variable (R : Sample P V)

/-- Sampling keeps an edge if and only if both endpoints are selected. -/
def survives (e : Finset V) (ω : P.Outcome) : Prop := ∀ x ∈ e, R.hit x ω

def shared (e : Finset V) : Prop := ∀ x ∈ e, ∀ y ∈ e, R.key x = R.key y

def coupled (G : Edges V) := G.filter R.shared

lemma coupled_sub (G : Edges V) : R.coupled G ⊆ G := filter_subset _ _

lemma survival_dep (e : Finset V) : P.DependsOn (R.survives e) (R.uses e) := by
  intro ω η he
  exact propext (forall_congr' fun x => forall_congr' fun hx => iff_of_eq
    (R.dep x ω η (fun i hi => by
      have hh := mem_singleton.mp hi
      subst i
      exact he _ (mem_image.mpr ⟨x,hx,rfl⟩))))

lemma survival_prob (hg : Simple G) (hu : Carried G U)
    (hp : 0 ≤ p) (hlo : ∀ x ∈ U, p ≤ R.density x)
    (he : e ∈ G) (he' : e ∉ R.coupled G) :
    p^2 ≤ P.prob (R.survives e) := by
  obtain ⟨x,y,hne,rfl⟩ := hg.pair he
  obtain ⟨hx,hy⟩ := link_subset.mp (hu _ he)
  have hxy : R.key x ≠ R.key y := by
    intro hk
    refine he' (mem_filter.mpr ⟨he,?_⟩)
    intro a ha b hb
    rcases mem_link.mp ha with rfl | rfl <;> rcases mem_link.mp hb with rfl | rfl <;> grind
  have heq : R.survives (link x y) = (fun ω => R.hit x ω ∧ R.hit y ω) := by
    ext ω; simp [survives,link]
  rw [heq,R.both hxy,sq]
  exact mul_le_mul (hlo _ hx) (hlo _ hy) hp (hp.trans (hlo _ hx))

lemma coupled_deg (hg : Simple G) (hu : Carried G U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B) (x : V) :
    (deg (R.coupled G) x : ℝ) ≤ B := by
  have hsub : nbr (R.coupled G) x ⊆ R.bag U (R.key x) := by
    intro y hy
    obtain ⟨he,hkey⟩ := mem_filter.mp (mem_nbr.mp hy)
    exact (R.mem_bag).mpr ⟨(link_subset.mp (hu _ he)).2,hkey y (by simp) x (by simp)⟩
  rw [← card_nbr (hg.sub (R.coupled_sub _))]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hb _)

lemma coupled_cut (hg : Simple G) (hu : Carried G U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B) (T : Finset V) :
    ((R.coupled (cut G T)).card : ℝ) ≤ B * T.card := by
  have he : R.coupled (cut G T) = cut (R.coupled G) T := by
    ext; simp [coupled,and_assoc,and_comm,and_left_comm]
  rw [he]
  refine (Nat.cast_le.mpr (deg_le_cut_sum _ _)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (s:=T) (fun x _ => R.coupled_deg hg hu hb x)).trans_eq (by simp [mul_comm])

def wall (G : Edges V) (T : Finset V) (ω : P.Outcome) : ℝ :=
  ((cut G T).filter (fun e => R.survives e ω)).card

lemma wall_eq (hu : Carried G U) (T : Finset V) (ω : P.Outcome) :
    R.wall G T ω = (cut (induced G (R.sel U ω)) (T ∩ R.sel U ω)).card := by
  rw [cut_induced]
  unfold wall
  congr 2
  ext e
  simp only [mem_filter,mem_induced]
  refine and_congr_right fun he => ?_
  have hsub := hu _ (cut_sub _ _ he)
  exact ⟨fun hs x hx => (R.mem_sel).mpr ⟨hsub hx,hs x hx⟩,
    fun hs x hx => ((R.mem_sel).mp (hs hx)).2⟩

lemma wall_mean (hg : Simple G) (hu : Carried G U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B)
    (hp : 0 ≤ p) (hlo : ∀ x ∈ U, p ≤ R.density x) (T : Finset V) :
    p^2 * (((cut G T).card : ℝ) - B * T.card) ≤ P.expect (R.wall G T) := by
  let H := cut G T
  have hc : (H.card : ℝ) - B * T.card ≤ (H \ R.coupled H).card := by
    have hh : ((H \ R.coupled H).card : ℝ) + (R.coupled H).card = H.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (R.coupled_sub H)
    have ht : ((R.coupled H).card : ℝ) ≤ B * T.card := R.coupled_cut hg hu hb T
    linarith
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg p)).trans
  unfold wall
  rw [Blocks.mean P (cut G T) R.survives]
  calc
    _ = ∑ _ ∈ H \ R.coupled H, p^2 := by simp [mul_comm]
    _ ≤ ∑ e ∈ H \ R.coupled H, P.prob (R.survives e) := by
      apply sum_le_sum
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact R.survival_prob (hg.sub (cut_sub G T)) (hu.sub (cut_sub G T)) hp hlo he hn
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => P.prob_nonneg _)

end Sample

end

end SpectralFactors
