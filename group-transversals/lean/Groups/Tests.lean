module

public import Groups.Basic

/-!
# Exact tests of the definitions for small orders

`numDecomp_eq_cnt`: a partition into transversals is the same as an array `M` whose row `x₀` is the identity (`M x y` is the
column in which the transversal of the cell `(x, y)` meets the row `x₀`), such that `M` has bijective rows, and equal
values neither in one column nor on one symbol. These arrays are counted row by row, in the kernel.
-/

@[expose] public section

namespace Groups

open Finset Equiv

variable {α : Type}

/-! ## The normalised arrays -/

def cls (M : α → α → α) (z : α) : Set (α × α) := {c | M c.1 c.2 = z}

/-- `M` gives the classes of a partition, and the class `z` contains the cell `(x₀, z)`. -/
def Norm (L : α → α → α) (x₀ : α) (M : α → α → α) : Prop := (∀ y, M x₀ y = y) ∧ ∀ z, IsTransversal L (cls M z)

theorem numDecomp_eq_norm (L : α → α → α) (x₀ : α) : numDecomp L = Nat.card {M // Norm L x₀ M} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun M => ⟨Set.range (cls M.1), ?_, ?_⟩) ⟨?_, ?_⟩)
  · rintro _ ⟨z, rfl⟩; exact M.2.2 z
  · intro c
    refine ⟨cls M.1 (M.1 c.1 c.2), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨z, rfl⟩, h⟩
    rw [show M.1 c.1 c.2 = z from h]
  · intro M N e
    have e' : Set.range (cls M.1) = Set.range (cls N.1) := congrArg Subtype.val e
    refine Subtype.ext (funext fun x => funext fun y => ?_)
    have m : cls M.1 (M.1 x y) ∈ Set.range (cls N.1) := e' ▸ ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := m
    have h1 : (x₀, M.1 x y) ∈ cls N.1 w := by rw [hw]; exact M.2.1 _
    have h2 : (x, y) ∈ cls N.1 w := by rw [hw]; exact (rfl : M.1 x y = M.1 x y)
    have h1' : N.1 x₀ (M.1 x y) = w := h1
    have h2' : N.1 x y = w := h2
    rw [N.2.1] at h1'
    rw [h1', h2']
  · rintro ⟨P, hP⟩
    choose T hT hu using hP.2
    -- the cell of the row `x₀` in the class of `c`
    choose r hr hr' using fun c => (hP.1 _ (hT c).1).1 x₀
    have key : ∀ c d, d ∈ T c → T d = T c := fun c d h => (hu d (T c) ⟨(hT c).1, h⟩).symm
    have rc : ∀ c, T (x₀, (r c).2) = T c := fun c => by
      refine key c _ ?_
      have := (hr c).1
      rwa [show r c = (x₀, (r c).2) from Prod.ext (hr c).2 rfl] at this
    have rn : ∀ z, (r (x₀, z)).2 = z := fun z => by
      rw [← hr' (x₀, z) (x₀, z) ⟨(hT _).2, rfl⟩]
    have cl : ∀ z, cls (fun x y => (r (x, y)).2) z = T (x₀, z) := by
      intro z
      ext c
      constructor
      · intro h
        have h' : (r c).2 = z := h
        rw [← h', rc c]; exact (hT c).2
      · intro h
        have e := key _ _ h
        change (r c).2 = z
        rw [← rn z]
        have : r c = r (x₀, z) := (hr' (x₀, z) (r c) ⟨by rw [← e]; exact (hr c).1, (hr c).2⟩)
        rw [this]
    refine ⟨⟨fun x y => (r (x, y)).2, rn, fun z => by rw [cl]; exact hP.1 _ (hT _).1⟩, Subtype.ext ?_⟩
    ext S
    constructor
    · rintro ⟨z, rfl⟩
      change cls (fun x y => (r (x, y)).2) z ∈ P
      rw [cl]; exact (hT _).1
    · intro hS
      obtain ⟨c, ⟨hc, -⟩, -⟩ := (hP.1 S hS).1 x₀
      refine ⟨(r c).2, ?_⟩
      change cls (fun x y => (r (x, y)).2) _ = S
      rw [cl, rc c]
      exact (hu c S ⟨hS, hc⟩).symm

/-! ## Rows as permutations -/

/-- The rows `σ` of index `x` and `τ` of index `x'` have no equal values in one column or on one symbol. -/
def Compat (L : α → α → α) (x x' : α) (σ τ : Perm α) : Prop :=
  ∀ y y', σ y = τ y' → y ≠ y' ∧ L x y ≠ L x' y'

theorem compat_iff (L : α → α → α) (x x' : α) (σ τ : Perm α) :
    (∀ y, y ≠ τ.symm (σ y) ∧ L x y ≠ L x' (τ.symm (σ y))) ↔ Compat L x x' σ τ := by
  constructor
  · intro h y y' e
    have := h y
    rwa [e, symm_apply_apply] at this
  · exact fun h y => h y _ (apply_symm_apply _ _).symm

instance [Fintype α] [DecidableEq α] (L : α → α → α) (x x' : α) (σ τ : Perm α) : Decidable (Compat L x x' σ τ) :=
  decidable_of_iff _ (compat_iff L x x' σ τ)

theorem card_norm_eq [Fintype α] (L : α → α → α) (hL : ∀ x, Function.Bijective (L x)) (x₀ : α) :
    Nat.card {M // Norm L x₀ M} =
      Nat.card {σ : α → Perm α // σ x₀ = 1 ∧ ∀ x x', x ≠ x' → Compat L x x' (σ x) (σ x')} := by
  classical
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨fun x y => σ.1 x y, fun y => by change σ.1 x₀ y = y; rw [σ.2.1]; rfl, fun z =>
    ⟨fun x => ?_, fun y => ?_, fun s => ?_⟩⟩) ⟨?_, ?_⟩)
  · refine ⟨(x, (σ.1 x).symm z), ⟨apply_symm_apply _ _, rfl⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨h, rfl⟩
    exact Prod.ext rfl ((eq_symm_apply _).2 h)
  · have inj : Function.Injective fun x => σ.1 x y := fun x x' e => by
      by_contra ne
      exact (σ.2.2 x x' ne y y e).1 rfl
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 inj) z
    refine ⟨(x, y), ⟨hx, rfl⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨h, rfl⟩
    exact Prod.ext (inj (h.trans hx.symm)) rfl
  · have inj : Function.Injective fun x => L x ((σ.1 x).symm z) := fun x x' e => by
      by_contra ne
      exact (σ.2.2 x x' ne _ _ (by rw [apply_symm_apply, apply_symm_apply])).2 e
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 inj) s
    refine ⟨(x, (σ.1 x).symm z), ⟨apply_symm_apply _ _, hx⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨h, h'⟩
    have e : y' = (σ.1 x').symm z := (eq_symm_apply _).2 h
    have : x' = x := inj (by dsimp only; rw [← e]; exact h'.trans hx.symm)
    subst this
    exact Prod.ext rfl e
  · intro σ τ e
    have e' := congrArg Subtype.val e
    exact Subtype.ext (funext fun x => Equiv.ext fun y => congrFun (congrFun e' x) y)
  · rintro ⟨M, h0, hM⟩
    have surj : ∀ x, Function.Surjective (M x) := fun x z => by
      obtain ⟨c, ⟨h, rfl⟩, -⟩ := (hM z).1 x
      exact ⟨c.2, h⟩
    refine ⟨⟨fun x => Equiv.ofBijective (M x) ⟨Finite.injective_iff_surjective.2 (surj x), surj x⟩,
      Equiv.ext fun y => h0 y, fun x x' ne y y' e => ⟨?_, ?_⟩⟩, rfl⟩
    · rintro rfl
      have := ((hM (M x' y)).2.1 y).unique (y₁ := (x, y)) (y₂ := (x', y)) ⟨e, rfl⟩ ⟨rfl, rfl⟩
      exact ne (congrArg Prod.fst this)
    · intro s
      have := ((hM (M x' y')).2.2 (L x' y')).unique (y₁ := (x, y)) (y₂ := (x', y')) ⟨e, s⟩ ⟨rfl, rfl⟩
      exact ne (congrArg Prod.fst this)

theorem compat_symm (L : α → α → α) (x x' : α) (σ τ : Perm α) (h : Compat L x x' σ τ) : Compat L x' x τ σ :=
  fun y y' e => ⟨(h y' y e.symm).1.symm, (h y' y e.symm).2.symm⟩

/-! ## Counting row by row -/

section Count

variable {ι β : Type} (R : ι → ι → β → β → Prop) [∀ i j, DecidableRel (R i j)]

/-- The number of choices of one value for each index of the list, in the candidates `C`, pairwise related. -/
def cnt : List ι → (ι → Finset β) → ℕ
  | [], _ => 1
  | i :: l, C => ∑ a ∈ C i, cnt l fun j => (C j).filter (R i j a)

theorem natCard_eq_cnt [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (b₀ : β) : ∀ (l : List ι), l.Nodup →
    ∀ C : ι → Finset β, (univ.filter fun f : ι → β => (∀ j ∈ l, f j ∈ C j) ∧ (l.Pairwise fun i j => R i j (f i) (f j)) ∧
      ∀ j ∉ l, f j = b₀).card = cnt R l C := by
  intro l
  induction l with
  | nil =>
    intro _ C
    rw [cnt, card_eq_one]
    refine ⟨fun _ => b₀, ?_⟩
    ext f
    simp [funext_iff]
  | cons i l ih =>
    intro nd C
    obtain ⟨il, nd'⟩ := List.nodup_cons.1 nd
    have ne : ∀ j ∈ l, j ≠ i := fun j hj e => il (e ▸ hj)
    rw [cnt, card_eq_sum_card_fiberwise (f := fun f => f i) (t := C i)
      (fun f hf => (mem_filter.1 (mem_coe.1 hf)).2.1 i List.mem_cons_self)]
    refine sum_congr rfl fun a ha => ?_
    rw [← ih nd']
    refine card_bij' (fun f _ => Function.update f i b₀) (fun f _ => Function.update f i a) (fun f hf => ?_)
      (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    · obtain ⟨h, rfl⟩ := mem_filter.1 hf
      obtain ⟨h1, h2, h3⟩ := (mem_filter.1 h).2
      obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h2
      refine mem_filter.2 ⟨mem_univ _, fun j hj => ?_, ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (ne j hj)]
        exact mem_filter.2 ⟨h1 j (List.mem_cons_of_mem _ hj), h4 j hj⟩
      · refine h5.imp_of_mem fun hj hk r => ?_
        rwa [Function.update_of_ne (ne _ hj), Function.update_of_ne (ne _ hk)]
      · by_cases e : j = i
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h3 j fun q => (List.mem_cons.1 q).elim e hj
    · obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hf
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun j hj => ?_, ?_, fun j hj => ?_⟩, Function.update_self ..⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · rw [Function.update_self]; exact ha
        · rw [Function.update_of_ne (ne j hj)]; exact (mem_filter.1 (h1 j hj)).1
      · refine List.pairwise_cons.2 ⟨fun j hj => ?_, h2.imp_of_mem fun hj hk r => ?_⟩
        · rw [Function.update_self, Function.update_of_ne (ne j hj)]; exact (mem_filter.1 (h1 j hj)).2
        · rwa [Function.update_of_ne (ne _ hj), Function.update_of_ne (ne _ hk)]
      · obtain ⟨e, h⟩ := not_or.1 fun q => hj (List.mem_cons.2 q)
        rw [Function.update_of_ne e]; exact h3 j h
    · obtain ⟨-, rfl⟩ := mem_filter.1 hf
      rw [Function.update_idem, Function.update_eq_self]
    · have := (mem_filter.1 hf).2.2.2 i il
      rw [Function.update_idem, ← this, Function.update_eq_self]

end Count

/-- `D(L)`, computably: `x₀ :: l` is a list of all the rows. -/
theorem numDecomp_eq_cnt [Fintype α] [DecidableEq α] (L : α → α → α) (hL : ∀ x, Function.Bijective (L x)) (x₀ : α)
    (l : List α) (nd : (x₀ :: l).Nodup) (all : ∀ x, x ∈ x₀ :: l) :
    numDecomp L = cnt (Compat L) (x₀ :: l) fun x => if x = x₀ then {1} else univ := by
  rw [numDecomp_eq_norm L x₀, card_norm_eq L hL x₀, ← natCard_eq_cnt (Compat L) 1 _ nd, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun j _ => ?_, nd.imp fun ne => h _ _ ne, fun j hj => absurd (all j) hj⟩
    split_ifs with e
    · rw [e, h0]; exact mem_singleton_self 1
    · exact mem_univ _
  · rintro ⟨h1, h2, -⟩
    refine ⟨?_, fun x x' ne => ?_⟩
    · have := h1 x₀ List.mem_cons_self
      rwa [if_pos rfl, mem_singleton] at this
    · have : Std.Symm fun i j => Compat L i j (σ i) (σ j) := ⟨fun _ _ => compat_symm L _ _ _ _⟩
      exact h2.forall (all x) (all x') ne

/-! ## The values -/

theorem add_row_bijective {G : Type} [AddGroup G] (x : G) : Function.Bijective fun y : G => x + y :=
  (Equiv.addLeft x).bijective

/-- `D(ℤ/2) = 0`. -/
theorem numDecomp_zmod_two : numDecomp (fun x y : ZMod 2 => x + y) = 0 := by
  rw [numDecomp_eq_cnt _ add_row_bijective 0 [1] (by decide) (by decide)]; decide +kernel

/-- `D(ℤ/3) = 1`. -/
theorem numDecomp_zmod_three : numDecomp (fun x y : ZMod 3 => x + y) = 1 := by
  rw [numDecomp_eq_cnt _ add_row_bijective 0 [1, 2] (by decide) (by decide)]; decide +kernel

/-- `D(ℤ/4) = 0`. -/
theorem numDecomp_zmod_four : numDecomp (fun x y : ZMod 4 => x + y) = 0 := by
  rw [numDecomp_eq_cnt _ add_row_bijective 0 [1, 2, 3] (by decide) (by decide)]; decide +kernel

/-- `D((ℤ/2)²) = 2`. -/
theorem numDecomp_klein : numDecomp (fun x y : ZMod 2 × ZMod 2 => x + y) = 2 := by
  rw [numDecomp_eq_cnt _ add_row_bijective 0 [(0, 1), (1, 0), (1, 1)] (by decide) (by decide)]; decide +kernel

/-- `D(ℤ/5) = 3`. -/
theorem numDecomp_zmod_five : numDecomp (fun x y : ZMod 5 => x + y) = 3 := by
  rw [numDecomp_eq_cnt _ add_row_bijective 0 [1, 2, 3, 4] (by decide) (by decide)]; decide +kernel

end Groups
