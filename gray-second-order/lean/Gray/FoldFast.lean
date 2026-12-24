module

public import Gray.FoldTotals

/-!
# Joining layers with a prescribed fast direction
-/

@[expose] public section

namespace GrayFold.Vertical

open CycleLists Splicing LadderCycle ProductBound SimpleGraph Finset Gray3

variable {d b : ℕ}

def dir (i : Fin d) : Sym2 (Bits d) → ℕ :=
  Sym2.lift ⟨fun x y => if x i = y i then 0 else 1, fun x y => by simp only [eq_comm (a := x i)]⟩

@[simp] lemma dir_mk (i : Fin d) (x y : Bits d) :
    dir i s(x,y) = if x i = y i then 0 else 1 := rfl

lemma weightMap {V W : Type*} (w : Sym2 W → ℕ) (u : Sym2 V → ℕ)
    (f : V → W) (h : ∀ x y, w s(f x, f y) = u s(x,y)) (l : List V) :
    mass w (pE (l.map f)) = mass u (pE l) := by
  have he : w ∘ Sym2.map f = u := by
    funext e
    induction e using Sym2.inductionOn with
    | _ x y => exact h x y
  rw [pE_map,mass,mass,List.map_map,he]

lemma headDirection (z : Bool) (l : List (Bits d)) :
    mass (dir 0) (pE (l.map (cb z))) = 0 := by
  rw [weightMap _ (fun _ => 0) _ (by intros; simp [cb])]
  induction pE l with
  | nil => simp
  | cons _ _ ih => simp [ih]

lemma tailDirection (z : Bool) (i : Fin d) (l : List (Bits d)) :
    mass (dir i.succ) (pE (l.map (cb z))) = mass (dir i) (pE l) := by
  apply weightMap
  intro x y
  simp [cb]

theorem reflectedMass (i : Fin d) :
    mass (dir i) (pE (grayL d)) = 2 ^ i.val := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have hn : grayL d ≠ [] := List.ne_nil_of_mem (mem_grayL d (fun _ => false))
    let x := (grayL d).getLast hn
    have hg : (grayL d).getLast? = some x := List.getLast?_eq_some_getLast hn
    have hl : ((grayL d).map (cb false)).getLast? = some (cb false x) := by
      rw [List.getLast?_map,hg]; rfl
    have hr : ((grayL d).reverse.map (cb true)).head? = some (cb true x) := by
      rw [List.head?_map,List.head?_reverse,hg]; rfl
    rw [grayL,pathJoin _ hl hr]
    cases i using Fin.cases with
    | zero => rw [headDirection,headDirection]; simp [cb]
    | succ i =>
      rw [tailDirection,tailDirection,pE_reverse,mass_rev,ih]
      simp [cb,pow_succ,mul_two]

theorem orderedPath (π : Equiv.Perm (Fin d)) :
    ∃ t : List (Bits d), t ≠ [] ∧ t.Nodup ∧ t.IsChain (Q d).Adj ∧ (∀ x, x ∈ t) ∧
      ∀ i, ∑ e ∈ (pE t).toFinset, dir i e = 2 ^ (π i).val := by
  let f : Bits d → Bits d := fun x => x ∘ π
  have hf : Function.Injective f := by
    intro x y he
    funext j
    simpa [f] using congrFun he (π.symm j)
  have hc : ∀ x, x ∈ (grayL d).map f := by
    intro x
    exact List.mem_map.mpr ⟨x ∘ π.symm,mem_grayL _ _,by funext i; simp [f]⟩
  have hn := (grayL_nodup d).map hf
  refine ⟨_,List.ne_nil_of_mem (hc (fun _ => false)),hn,?_,hc,?_⟩
  · rw [List.isChain_map]
    apply (grayL_chain d).imp
    intro x y h
    change hammingDist (f x) (f y) = 1
    change hammingDist x y = 1 at h
    rw [← h,hammingDist_eq_sum,hammingDist_eq_sum]
    exact Equiv.sum_comp π (fun j => if x j ≠ y j then 1 else 0)
  · intro i
    rw [← massFinset _ _ (pathNodup hn),weightMap _ (dir (π i)) f (by intros; rfl)]
    exact reflectedMass _

variable {U : Finset (Bits d)} {pt : Bits d → Bits d}

def uniformDirections (A : Finset (PathCover (Q d) U pt)) (r : Fin d → ℕ) : Prop :=
  ∀ i, ∀ a ∈ A, ∑ e ∈ a.edges, dir i e = r i

abbrev cubeCycles (d b : ℕ) :=
  hamCycleSet (Q d □ (Q b □ cycleGraph 4))

theorem fastFamily (e : Fin d) (hb : 1 ≤ b) (A : Finset (PathCover (Q d) U pt))
    (hne : A.Nonempty) (hi : Set.InjOn PathCover.edges (A : Set (PathCover (Q d) U pt)))
    (r : Fin d → ℕ) (hr : uniformDirections A r) :
    ∃ (π : Equiv.Perm (Fin d)) (B : Set (Finset (Sym2 (Bits d × Index (Bits b))))),
      B ⊆ cubeCycles d b ∧ B.ncard = A.card ^ (4 * (2^b - 1)) ∧
      (∀ w : Sym2 (Index (Bits b)) → ℕ, (∀ i, w s(i,i) = 0) →
        ∀ E ∈ B, ∀ E' ∈ B, verticalTotal E w = verticalTotal E' w) ∧
      (∀ E ∈ B, ∀ i, horizontalTotal E (dir i) =
        2 ^ ((π i).val + 1) + 4 * (2^b - 1) * r i) ∧
      (∀ E ∈ B, horizontalTotal E (dir e) = 2^d + 4 * (2^b - 1) * r e) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt e.isLt)
  let j : Fin d := ⟨d - 1,by omega⟩
  let π := Equiv.swap e j
  obtain ⟨t,ht,hn,hc,hv,hm⟩ := orderedPath π
  obtain ⟨y,L,hlen,-⟩ := layoutCube (Q d) t ht hn hc hv b hb
  obtain ⟨B,hB,hcard,vert,hor⟩ := weightedFamily L A hne hi
  rw [hlen] at hcard
  have hall : ∀ E ∈ B, ∀ i, horizontalTotal E (dir i) =
      2 ^ ((π i).val + 1) + 4 * (2^b - 1) * r i := by
    intro E hE i
    rw [hor _ _ (hr i) E hE,hm,hlen,pow_succ,mul_comm 2]
  refine ⟨π,B,hB,hcard,?_,hall,?_⟩
  · intro w hw E hE F hF
    exact Nat.add_right_cancel ((vert w hw E hE).trans (vert w hw F hF).symm)
  · intro E hE
    have hj : (π e).val + 1 = d := by
      rw [show π e = j from Equiv.swap_apply_left _ _]
      exact Nat.sub_add_cancel hd
    rw [hall _ hE,hj]

end GrayFold.Vertical
