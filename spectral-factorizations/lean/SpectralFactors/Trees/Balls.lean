module

public import SpectralFactors.Trees.Walks
public import SpectralFactors.Graph.Geometry

@[expose] public section

/-! Bounding the radius needed to connect a dominating set. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Trees

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V]

/-- Closed balls, with the center always included at radius one. -/
def ball (G : Edges V) : ℕ → V → Finset V
  | 0, x => {x}
  | r+1, x => (insert x (nbr G x)).biUnion fun y => ball G r y

lemma ball_one (G : Edges V) (x : V) :
    ball G 1 x = insert x (nbr G x) := by
  ext; simp [ball]

lemma ball_succ {r : ℕ} : y ∈ ball G (r+1) x ↔
    ∃ z ∈ ball G 1 x, y ∈ ball G r z := by
  rw [ball,ball_one,mem_biUnion]

lemma center (G : Edges V) (x : V) : x ∈ ball G 1 x := by rw [ball_one]; simp

lemma neighbor (hy : y ∈ nbr G x) : y ∈ ball G 1 x := by
  rw [ball_one]
  exact mem_insert_of_mem hy

lemma ball_one_symm (hy : y ∈ ball G 1 x) : x ∈ ball G 1 y := by
  rw [ball_one, mem_insert] at hy ⊢
  exact hy.elim (fun h => Or.inl h.symm) (fun h => Or.inr (nbr_symm.mp h))

lemma ball_cat {r t : ℕ} {z : V}
    (hy : y ∈ ball G r x) (hz : z ∈ ball G t y) : z ∈ ball G (r+t) x := by
  induction r generalizing x with
  | zero =>
    simp [ball] at hy
    simpa [hy] using hz
  | succ r ih =>
    obtain ⟨a,ha,ha'⟩ := ball_succ.mp hy
    rw [Nat.succ_add]
    exact ball_succ.mpr ⟨a,ha,ih ha'⟩

lemma ball_symm {r : ℕ} (hy : y ∈ ball G r x) : x ∈ ball G r y := by
  induction r generalizing x with
  | zero => simp [ball] at hy ⊢; exact hy.symm
  | succ r ih =>
    obtain ⟨a,ha,ha'⟩ := ball_succ.mp hy
    exact ball_cat (ih ha') (ball_one_symm ha)

lemma ball_size (h : Simple G) {d : ℕ} (hd : ∀ x, deg G x ≤ d) (r : ℕ) (x : V) :
    (ball G r x).card ≤ (d+1)^r := by
  induction r generalizing x with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball,pow_succ']
    calc
      _ ≤ ∑ y ∈ insert x (nbr G x), (ball G r y).card := card_biUnion_le
      _ ≤ ∑ _ ∈ insert x (nbr G x), (d+1)^r := sum_le_sum fun y _ => ih y
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (card_insert_le x _).trans (Nat.add_le_add_right ((card_nbr h x).le.trans (hd x)) _)

/-- A dominating set of a connected set is connected at radius three. -/
lemma dominate (hj : Joined (nbr G) S) (ht : T ⊆ S)
    (hd : ∀ x ∈ S, ∃ y ∈ T, y ∈ ball G 1 x) : Joined (ball G 3) T := by
  obtain ⟨w,hw⟩ := hj.1
  obtain ⟨z,hz,_⟩ := hd w hw
  refine ⟨⟨z,hz⟩,?_⟩
  intro P hp hn he
  let I := S ∩ P.biUnion (ball G 1)
  have hpi : P ⊆ I := fun x hx =>
    mem_inter.mpr ⟨ht (hp hx),mem_biUnion.mpr ⟨x,hx,center G x⟩⟩
  obtain ⟨a,hat,han⟩ := exists_of_ssubset (show P ⊂ T from Finset.ssubset_iff_subset_ne.mpr ⟨hp,he⟩)
  by_cases hh : I = S
  · have hai : a ∈ I := by rw [hh]; exact ht hat
    obtain ⟨x,hx,hxa⟩ := mem_biUnion.mp (mem_inter.mp hai).2
    exact ⟨x,hx,a,mem_sdiff.mpr ⟨hat,han⟩,ball_cat hxa (ball_cat (center G a) (center G a))⟩
  obtain ⟨u,hu,v,hv,hev⟩ := hj.2 I inter_subset_left (hn.mono hpi) hh
  obtain ⟨x,hx,hxu⟩ := mem_biUnion.mp (mem_inter.mp hu).2
  obtain ⟨hvs,hvi⟩ := mem_sdiff.mp hv
  obtain ⟨y,hy,hyv⟩ := hd v hvs
  have hyn : y ∉ P := fun hym => hvi (mem_inter.mpr
    ⟨hvs,mem_biUnion.mpr ⟨y,hym,ball_one_symm hyv⟩⟩)
  exact ⟨x,hx,y,mem_sdiff.mpr ⟨hy,hyn⟩,ball_cat hxu (ball_cat (neighbor hev) hyv)⟩

end Trees

end

end SpectralFactors
