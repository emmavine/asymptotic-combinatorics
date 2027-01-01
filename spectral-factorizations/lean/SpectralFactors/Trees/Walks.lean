module

public import SpectralFactors.Graph.Edges

@[expose] public section

/-! Counting connected vertex sets by walks through their vertices. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

/-- Every nontrivial separation is crossed in the indicated direction. -/
def Joined (N : V → Finset V) (P : Finset V) : Prop :=
  P.Nonempty ∧ ∀ T ⊆ P, T.Nonempty → T ≠ P → ∃ x ∈ T, ∃ y ∈ P \ T, y ∈ N x

lemma Joined.mono {N M : V → Finset V} (h : Joined N S) (hm : ∀ x, N x ⊆ M x) :
    Joined M S := by
  refine ⟨h.1,fun T ht hn he => ?_⟩
  obtain ⟨a,ha,b,hb,hb'⟩ := h.2 T ht hn he
  exact ⟨a,ha,b,hb,hm a hb'⟩

namespace Trees

variable {N : V → Finset V} {n b : ℕ}

def walks (N : V → Finset V) : ℕ → V → Finset (List V)
  | 0, x => {[x]}
  | n+1, x => (N x).biUnion fun y => (walks N n y).image (x :: ·)

lemma walk_count (hd : ∀ x, (N x).card ≤ b) (n : ℕ) (x : V) :
    (walks N n x).card ≤ b ^ n := by
  induction n generalizing x with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, pow_succ']
    calc
      _ ≤ ∑ y ∈ N x, ((walks N n y).image (x :: ·)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ N x, b ^ n := sum_le_sum fun y _ => card_image_le.trans (ih y)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hd x)

lemma extend {l : List V} (h : l ∈ walks N n x) {a z : V}
    (ha : a ∈ l) (hz : z ∈ N a) (hr : a ∈ N z) :
    ∃ q ∈ walks N (n+2) x, q.toFinset = insert z l.toFinset := by
  induction n generalizing l x with
  | zero =>
    simp [walks] at h
    subst l
    simp at ha
    subst a
    refine ⟨[x,z,x],?_,?_⟩
    · exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨[z,x],
        mem_biUnion.mpr ⟨x,hr,mem_image.mpr ⟨[x],by simp [walks],rfl⟩⟩,rfl⟩⟩
    · ext; simp
  | succ n ih =>
    rw [walks] at h
    obtain ⟨y,hy,hl⟩ := mem_biUnion.mp h
    obtain ⟨l',hl',rfl⟩ := mem_image.mp hl
    rcases List.mem_cons.mp ha with he | ha
    · subst a
      refine ⟨x :: z :: x :: l',?_,?_⟩
      · rw [walks]
        refine mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨z :: x :: l',?_,rfl⟩⟩
        rw [walks]
        refine mem_biUnion.mpr ⟨x,hr,mem_image.mpr ⟨x :: l',?_,rfl⟩⟩
        rw [walks]
        exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨l',hl',rfl⟩⟩
      · ext; simp
    · obtain ⟨q,hq,eq⟩ := ih hl' ha
      refine ⟨x :: q,?_,?_⟩
      · rw [walks]
        exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨q,hq,rfl⟩⟩
      · rw [List.toFinset_cons,eq,List.toFinset_cons,insert_comm]

lemma visit (hs : ∀ x y, y ∈ N x → x ∈ N y) (hj : Joined N S) (hx : x ∈ S)
    (n : ℕ) (hn : n < S.card) :
    ∃ l ∈ walks N (2*n) x, l.toFinset ⊆ S ∧ l.toFinset.card = n+1 := by
  induction n with
  | zero => exact ⟨[x],by simp [walks],by simpa,by simp⟩
  | succ n ih =>
    obtain ⟨l,hl,ht,hc⟩ := ih (by omega)
    have hne : l.toFinset ≠ S := fun he => by rw [he] at hc; omega
    obtain ⟨a,ha,y,hy,he⟩ := hj.2 _ ht (card_pos.mp (by omega)) hne
    obtain ⟨hy,hnm⟩ := mem_sdiff.mp hy
    obtain ⟨q,hq,eq⟩ := extend hl (List.mem_toFinset.mp ha) he (hs _ _ he)
    rw [Nat.mul_succ]
    exact ⟨q,hq,by rw [eq]; exact insert_subset hy ht,
      by rw [eq,card_insert_of_notMem hnm,hc]⟩

lemma cover (hs : ∀ x y, y ∈ N x → x ∈ N y) (hj : Joined N S) (hx : x ∈ S) :
    S ∈ (walks N (2*(S.card-1)) x).image List.toFinset := by
  have hp := card_pos.mpr hj.1
  obtain ⟨l,hl,ht,hc⟩ := visit hs hj hx (S.card-1) (by omega)
  exact mem_image.mpr ⟨l,hl,eq_of_subset_of_card_le ht (by omega)⟩

lemma count (hd : ∀ x, (N x).card ≤ b) (hs : ∀ x y, y ∈ N x → x ∈ N y)
    (R : Finset V) (P : Finset (Finset V)) (n : ℕ)
    (hp : ∀ A ∈ P, A.card = n ∧ Joined N A ∧ ∃ x ∈ R, x ∈ A) :
    P.card ≤ R.card * b ^ (2*(n-1)) := by
  let W (x : V) := (walks N (2*(n-1)) x).image List.toFinset
  have hsub : P ⊆ R.biUnion W := by
    intro A hA
    obtain ⟨ha,hj,x,hx,hx'⟩ := hp A hA
    exact mem_biUnion.mpr ⟨x,hx,by unfold W; rw [← ha]; exact cover hs hj hx'⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ R, (W x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ R, b ^ (2*(n-1)) := sum_le_sum fun x _ =>
      card_image_le.trans (walk_count hd _ x)
    _ = _ := by simp

end Trees

end

end SpectralFactors
