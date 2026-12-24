module

public import Gray.ProductBound

/-!
# Four arbitrary pairings of the ends

A parity argument shows that the circuits can always be merged.
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

variable {P : Type*}

abbrev Layer := Fin 4

def mate : Bool → Layer → Layer
  | false => ![1,0,3,2]
  | true => ![3,2,1,0]

lemma mate_involutive : ∀ d : Bool, Function.Involutive (mate d) := by
  unfold Function.Involutive
  decide

lemma mate_adj : ∀ (d : Bool) (k : Layer), (cycleGraph 4).Adj k (mate d k) := by decide

structure Pairings (P : Type*) where
  partner : Layer → P → P
  inv : ∀ k, Function.Involutive (partner k)
  free : ∀ k x, partner k x ≠ x

variable (M : Pairings P)

def Linked (x y : P) := Relation.EqvGen (fun u v => ∃ k, M.partner k u = v) x y

def Step (d : P → Bool) (u v : P × Layer) :=
  v = (M.partner u.2 u.1,u.2) ∨ v = (u.1,mate (d u.1) u.2)

def Circuit (d : P → Bool) := Relation.EqvGen (Step M d)

abbrev Label := Layer → ZMod 2

def Uniform (f : Label) := ∀ i j, f i = f j

def Stable (d : Bool) (f : Label) := ∀ i, f i = f (mate d i)

def Good (d : P → Bool) (f : P → Label) : Prop :=
  (∀ x i, f x i = f (M.partner i x) i) ∧ (∀ x, Stable (d x) (f x))

lemma both {d : Bool} {f : Label} (h : Stable d f) (h' : Stable (!d) f) : Uniform f := by
  have a := h 0
  have b := h 2
  have c := h' 0
  intro i j
  cases d <;> simp [mate] at a b c <;> fin_cases i <;> fin_cases j <;> simp <;> grind

lemma double : ∀ a : ZMod 2, a + a = 0 := by decide

lemma dotAux : ∀ a b c d : ZMod 2, a ≠ b →
    a*c + a*d + b*d + b*c = 0 → c = d := by decide

lemma dot {d : Bool} {f g : Label} (hf : Stable d f) (hn : ¬ Uniform f)
    (hg : Stable (!d) g) (ho : ∑ i, f i * g i = 0) : Uniform g := by
  have a := hf 0
  have b := hf 2
  have c := hg 0
  have e := hg 2
  rw [Fin.sum_univ_four] at ho
  have hne : f 0 ≠ f 2 := by
    intro he
    apply hn
    intro i j
    cases d <;> simp [mate] at a b <;> fin_cases i <;> fin_cases j <;> simp <;> grind
  have he : g 0 = g 2 := by
    apply dotAux _ _ _ _ hne
    cases d <;> simp [mate] at a b c e <;> rw [← a, ← b, ← c, ← e] at ho
    · exact ho
    · convert ho using 1
      ring
  intro i j
  cases d <;> simp [mate] at c e <;> fin_cases i <;> fin_cases j <;> simp <;> grind

lemma pairSum {S : Type*} [Fintype S] (p : S → S) (hp : Function.Involutive p)
    (hn : ∀ i, p i ≠ i) (f : S → ZMod 2) (hf : ∀ i, f i = f (p i)) :
    ∑ i, f i = 0 := by
  apply Finset.sum_involution (fun i _ => p i)
  · intro i _
    exact (congrArg (fun x => f i + x) (hf i).symm).trans (double _)
  · exact fun i _ _ => hn i
  · exact fun i _ => Finset.mem_univ _
  · exact fun i _ => hp i

variable [Fintype P]

lemma layerSum {d : P → Bool} {f : P → Label} (hf : Good M d f)
    (w : P → ZMod 2) (hw : ∀ x i, w x = w (M.partner i x)) (i : Layer) :
    ∑ x, w x * f x i = 0 := by
  apply pairSum (M.partner i) (M.inv i) (M.free i)
  intro x
  rw [hw x i, hf.1 x i]

lemma merge {d d' : P → Bool} {x : P} (hx : d' x = !d x)
    (hfix : ∀ y, y ≠ x → d' y = d y)
    {f : P → Label} (hf : Good M d f) (hn : ¬ Uniform (f x)) :
    ∀ g, Good M d' g → Good M d g := by
  intro g hg
  have hzero : ∑ y, ∑ i, f y i * g y i = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply pairSum (M.partner i) (M.inv i) (M.free i)
    intro y
    rw [hf.1 y i, hg.1 y i]
  have hdot : ∑ i, f x i * g x i = 0 := by
    rw [Finset.sum_eq_single x] at hzero
    · exact hzero
    · intro y _ hne
      apply pairSum (mate (d y)) (mate_involutive _) (fun i => (mate_adj _ i).ne.symm)
      intro i
      have hh := hg.2 y i
      rw [hfix y hne] at hh
      rw [hf.2 y i, hh]
    · simp
  refine ⟨hg.1, fun y => ?_⟩
  by_cases h : y = x
  · subst y
    have hu := dot (hf.2 x) hn (hx ▸ hg.2 x) hdot
    exact fun i => hu _ _
  · rw [← hfix y h]; exact hg.2 y

def Sparse (locked : Set P) := ∀ x ∈ locked, ∀ y ∈ locked, Linked M x y → x = y

lemma optimal (locked : Set P) (req : P → Bool) :
    ∃ d : P → Bool, Set.EqOn d req locked ∧
      ∀ f, Good M d f → ∀ x ∉ locked, Uniform (f x) := by
  classical
  let choices := Finset.univ.filter fun d : P → Bool => Set.EqOn d req locked
  let cols := fun d : P → Bool => Finset.univ.filter (Good M d)
  have hn : choices.Nonempty := ⟨req, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image choices (fun d => (cols d).card) hn
  have hd' := (Finset.mem_filter.mp hd).2
  refine ⟨d,hd',?_⟩
  intro f hf x hx
  by_contra hu
  let d' : P → Bool := Function.update d x (!d x)
  have hx' : d' x = !d x := Function.update_self _ _ _
  have hfix : ∀ y, y ≠ x → d' y = d y := fun _ h => Function.update_of_ne h _ _
  have hd'c : d' ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro y hy
    exact (hfix y (fun he => hx (he ▸ hy))).trans (hd' hy)
  have hs : cols d' ⊂ cols d := by
    constructor
    · intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, merge M hx' hfix hf hu g
        (Finset.mem_filter.mp hg).2⟩
    · intro hs
      have hh := (Finset.mem_filter.mp
        (hs (show f ∈ cols d from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩))).2.2 x
      rw [hx'] at hh
      exact hu (both (hf.2 x) hh)
  exact (not_lt_of_ge (hmin d' hd'c)) (Finset.card_lt_card hs)

lemma lockedUniform {locked : Set P} (hs : Sparse M locked) {d : P → Bool}
    {f : P → Label} (hf : Good M d f) (hu : ∀ x ∉ locked, Uniform (f x))
    (x : P) (hx : x ∈ locked) : Uniform (f x) := by
  classical
  let w : P → ZMod 2 := fun y => if Linked M x y then 1 else 0
  have hw : ∀ y i, w y = w (M.partner i y) := by
    intro y i
    have h : Linked M y (M.partner i y) := Relation.EqvGen.rel _ _ ⟨i,rfl⟩
    have he : Linked M x y ↔ Linked M x (M.partner i y) :=
      ⟨fun hxy => Relation.EqvGen.trans _ _ _ hxy h,
       fun hxy => Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ h)⟩
    simp [w,he]
  intro i j
  have hz : ∑ y, (w y * f y i - w y * f y j) = 0 := by
    rw [Finset.sum_sub_distrib,layerSum M hf w hw,layerSum M hf w hw, sub_self]
  rw [Finset.sum_eq_single x] at hz
  · have hrefl : Linked M x x := Relation.EqvGen.refl _
    simpa [w,hrefl,sub_eq_zero] using hz
  · intro y _ hne
    by_cases h : Linked M x y
    · have hfree : y ∉ locked := fun hy => hne (hs _ hx _ hy h).symm
      rw [hu y hfree i j,sub_self]
    · simp [w,h]
  · simp

omit [Fintype P] in
lemma liftLinked {d : P → Bool} (hd : ∀ f, Good M d f → ∀ x, Uniform (f x))
    {x y : P} (h : Linked M x y) (i j : Layer) : Circuit M d (x,i) (y,j) := by
  classical
  let f : P → Label := fun z k => if Circuit M d (x,i) (z,k) then 1 else 0
  have hs : ∀ u v, Step M d u v → f u.1 u.2 = f v.1 v.2 := by
    intro u v huv
    have hc : Circuit M d u v := Relation.EqvGen.rel _ _ huv
    have he : Circuit M d (x,i) u ↔ Circuit M d (x,i) v :=
      ⟨fun hxu => Relation.EqvGen.trans _ _ _ hxu hc,
       fun hxv => Relation.EqvGen.trans _ _ _ hxv (Relation.EqvGen.symm _ _ hc)⟩
    simp [f,he]
  have hg : Good M d f :=
    ⟨fun z k => hs (z,k) _ (Or.inl rfl), fun z k => hs (z,k) _ (Or.inr rfl)⟩
  have hconst : ∀ u v, Linked M u v → ∀ k l, f u k = f v l := by
    intro u v huv
    induction huv with
    | rel a b h =>
      obtain ⟨k,rfl⟩ := h
      exact fun r s => (hd f hg a r k).trans ((hg.1 a k).trans (hd f hg _ k s))
    | refl a => exact hd f hg a
    | symm _ _ _ ih => exact fun r s => (ih s r).symm
    | trans _ _ _ _ _ ih ih' => exact fun r s => (ih r r).trans (ih' r s)
  have he := hconst x y h i j
  have hrefl : Circuit M d (x,i) (x,i) := Relation.EqvGen.refl _
  by_contra hn
  simp [f,hrefl,hn] at he

theorem oneCircuit {locked : Set P} (hs : Sparse M locked) (req : P → Bool) :
    ∃ d : P → Bool, Set.EqOn d req locked ∧
      ∀ (x y : P) (i j : Layer), Circuit M d (x,i) (y,j) ↔ Linked M x y := by
  obtain ⟨d,hd,hfree⟩ := optimal M locked req
  have hu : ∀ f, Good M d f → ∀ x, Uniform (f x) := by
    intro f hf x
    by_cases h : x ∈ locked
    · exact lockedUniform M hs hf (hfree f hf) x h
    · exact hfree f hf x h
  have hp : ∀ u v, Circuit M d u v → Linked M u.1 v.1 := by
    intro u v h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ ⟨a.2,rfl⟩
      · exact Relation.EqvGen.refl _
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact ⟨d,hd,fun x y i j => ⟨hp _ _, fun h => liftLinked M hu h i j⟩⟩

end GrayFold.Ports
