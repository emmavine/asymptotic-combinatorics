module

public import RuskeySavage.Levels.Permutations
public import RuskeySavage.Levels.RemainingPieces
public import RuskeySavage.Foundations.ProductExpectations

@[expose] public section

/-!
# The random roles of the pieces

Pieces `x : ι` with two places of types `u x`, `v x`. The pieces with the same pair of types are cut into blocks of
`6 k`; the state of a block is a uniform permutation of its cells. The remaining pieces, at most `6 k` for each pair
of types, form one last group: a fixed design (`design`), a uniform shift of the levels and a uniform flip.

`exists_roles` lists what is used later. The article distributes the pieces of one type at random into groups of `2 k`
and then deletes the inner links; here the blocks are arbitrary and no link inside a block has to be deleted, since
two pieces of a block have two given different roles with probability at least `(2 k)^{-2}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset RuskeySavage Combined Combined.Proofs
open Classical

/-- Roles of the pieces: product space, variable read by a piece, role in a given outcome. -/
structure RoleSys (ι : Type) (T : Type) (k : ℕ) where
  Pr : FinProd
  ix : ι → Pr.ι
  rl : Pr.Outcome → ι → Bool × ZMod k
  rest : Finset ι
  lt : T → ℕ

/-- What is used of the roles. `sd u v o x` is the exit type of a piece of orientation `o`. -/
structure RoleSys.OK {ι T : Type} [Fintype ι] {k : ℕ} (R : RoleSys ι T k) (u v : ι → T) (N₁ : ℕ) (c : ℝ) :
    Prop where
  pos_law : ∀ i x, 0 < R.Pr.p i x
  dep : ∀ x (ω η : R.Pr.Outcome), ω (R.ix x) = η (R.ix x) → R.rl ω x = R.rl η x
  small : ∀ i, (univ.filter fun x => R.ix x = i).card ≤ N₁
  rest_card : R.rest.card ≤ N₁
  rest_ix : ∀ x y, R.ix x = R.ix y → (x ∈ R.rest ↔ y ∈ R.rest)
  unif : ∀ x ρ, R.Pr.prob (fun ω => R.rl ω x = ρ) = 1 / (2 * k)
  pair : ∀ x y, x ≠ y → R.ix x = R.ix y → x ∉ R.rest → ∀ ρ ρ', ρ ≠ ρ' →
    1 / (2 * (k : ℝ)) ^ 2 ≤ R.Pr.prob (fun ω => R.rl ω x = ρ ∧ R.rl ω y = ρ') ∧
      R.Pr.prob (fun ω => R.rl ω x = ρ ∧ R.rl ω y = ρ') ≤ 2 / (2 * (k : ℝ)) ^ 2
  triple : ∀ (z : Fin 3 → ι) (r : Fin 3 → Bool × ZMod k), (∀ s s', z s = z s' → r s = r s') →
    (∀ s, z s ∉ R.rest) → c ≤ R.Pr.prob (fun ω => ∀ s, R.rl ω (z s) = r s)
  bal : ∀ ω i t, (univ.filter fun x => (R.rl ω x).2 = i ∧ sd u v (R.rl ω x).1 x = t).card = R.lt t ∧
    (univ.filter fun x => (R.rl ω x).2 = i ∧ sd u v (!(R.rl ω x).1) x = t).card = R.lt t
  many : ∀ ω ρ t t', (univ.filter fun x => u x = t ∧ v x = t').card ≤
    2 * k * (univ.filter fun x => R.rl ω x = ρ ∧ u x = t ∧ v x = t').card + 6 * k

/-! ## Cutting into blocks -/

lemma cut_blocks {ι γ : Type} [Fintype γ] (S : Finset ι) (hγ : 0 < Fintype.card γ) :
    ∃ (q : ℕ) (g : Fin q × γ → ι), Function.Injective g ∧ (∀ p, g p ∈ S) ∧
      (S \ univ.image g).card < Fintype.card γ := by
  set N := Fintype.card γ with hN
  have hle : S.card / N * N ≤ S.card := Nat.div_mul_le_self _ _
  let g : Fin (S.card / N) × γ → ι := fun p =>
    (S.equivFin.symm (Fin.castLE hle (finProdFinEquiv (p.1, Fintype.equivFin γ p.2)))).1
  have hg : Function.Injective g := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    have h1 := finProdFinEquiv.injective (Fin.castLE_injective hle (S.equivFin.symm.injective (Subtype.ext h)))
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 ((Fintype.equivFin γ).injective h1.2)
  have hS : ∀ p, g p ∈ S := fun p => (S.equivFin.symm _).2
  refine ⟨S.card / N, g, hg, hS, ?_⟩
  rw [card_sdiff_of_subset (fun x hx => by obtain ⟨p, -, rfl⟩ := mem_image.1 hx; exact hS p),
    card_image_of_injective _ hg, card_univ, Fintype.card_prod, Fintype.card_fin, ← hN]
  have := Nat.mod_lt S.card hγ
  have h2 := Nat.div_add_mod S.card N
  rw [Nat.mul_comm] at h2
  omega

/-! ## The product space -/

section Space

variable (B : Type) [Fintype B] (k : ℕ) [NeZero k]

/-- States of the groups. -/
def StTy : Option B → Type
  | none => Bool × ZMod k
  | some _ => Equiv.Perm (Cell k)

instance (i : Option B) : Fintype (StTy B k i) := by
  cases i
  · exact (inferInstance : Fintype (Bool × ZMod k))
  · exact (inferInstance : Fintype (Equiv.Perm (Cell k)))

instance (i : Option B) : Nonempty (StTy B k i) := by
  cases i
  · exact (inferInstance : Nonempty (Bool × ZMod k))
  · exact (inferInstance : Nonempty (Equiv.Perm (Cell k)))

/-- Uniform and independent states. -/
noncomputable def stLaw : FinProd where
  ι := Option B
  Ω := StTy B k
  instDΩ _ := Classical.decEq _
  p i _ := 1 / (Fintype.card (StTy B k i) : ℝ)
  p_nonneg _ _ := by positivity
  p_sum i := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel]
    exact_mod_cast Fintype.card_ne_zero

variable {B k}

lemma stLaw_pos (i : Option B) (x : StTy B k i) : 0 < (stLaw B k).p i x := by
  have : (0 : ℝ) < Fintype.card (StTy B k i) := by exact_mod_cast Fintype.card_pos (α := StTy B k i)
  show 0 < 1 / (Fintype.card (StTy B k i) : ℝ)
  positivity

/-- Probability of an event that reads one group. -/
lemma prob_one (i : Option B) (Q : StTy B k i → Prop) [DecidablePred Q] :
    (stLaw B k).prob (fun ω => Q (ω i)) = ((univ.filter Q).card : ℝ) / Fintype.card (StTy B k i) := by
  rw [(stLaw B k).prob_eq_expect]
  have h := Resampling.expect_coord (stLaw B k) i fun a : StTy B k i => if Q a then (1 : ℝ) else 0
  refine ((stLaw B k).expect_congr fun ω => ?_).trans (h.trans ?_)
  · by_cases hq : Q (ω i)
    · exact (if_pos hq).trans (if_pos hq).symm
    · exact (if_neg hq).trans (if_neg hq).symm
  show ∑ a : StTy B k i, 1 / (Fintype.card (StTy B k i) : ℝ) * (if Q a then (1 : ℝ) else 0) = _
  rw [← mul_sum, sum_boole]; ring

lemma prob_point (i : Option B) (w : StTy B k i) :
    (stLaw B k).prob (fun ω => ω i = w) = 1 / (Fintype.card (StTy B k i) : ℝ) := by
  have h := prob_one i fun a : StTy B k i => a = w
  have hc : (univ.filter fun a : StTy B k i => a = w).card = 1 :=
    card_eq_one.2 ⟨w, by ext a; rw [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩⟩
  rw [hc, Nat.cast_one] at h
  exact h

/-- Probability of a cylinder. -/
lemma prob_cyl (G : Finset (Option B)) (ω₀ : ∀ i, StTy B k i) :
    (stLaw B k).prob (fun ω => ∀ i ∈ G, ω i = ω₀ i) = ∏ i ∈ G, 1 / (Fintype.card (StTy B k i) : ℝ) := by
  rw [(stLaw B k).prob_eq_expect]
  have e1 : ∀ ω : (stLaw B k).Outcome, (if ∀ i ∈ G, ω i = ω₀ i then (1 : ℝ) else 0) =
      ∏ i ∈ G, if ω i = ω₀ i then (1 : ℝ) else 0 := fun ω => by
    by_cases h : ∀ i ∈ G, ω i = ω₀ i
    · rw [if_pos h, prod_congr rfl fun i hi => if_pos (h i hi), prod_const_one]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact (prod_eq_zero hi (if_neg hne)).symm
  rw [(stLaw B k).expect_congr e1]
  refine (expect_prod (stLaw B k) G (fun i ω => if ω i = ω₀ i then (1 : ℝ) else 0) fun i _ ω η he => by
    simp only [he i rfl]).trans (prod_congr rfl fun i _ => ?_)
  have h := prob_point i (ω₀ i)
  rw [(stLaw B k).prob_eq_expect] at h
  exact h

end Space

/-! ## Blocks of pieces of the same type -/

section Main

variable {ι T : Type} [Fintype ι] [Fintype T] {k : ℕ} [NeZero k] {u v : ι → T}

/-- A decomposition into blocks and a designed rest. -/
structure Blk (u v : ι → T) (k : ℕ) [NeZero k] (B : Type) [Fintype B] where
  blk : B × Cell k → ι
  inj : Function.Injective blk
  tu : B → T
  tv : B → T
  htu : ∀ p, u (blk p) = tu p.1
  htv : ∀ p, v (blk p) = tv p.1
  left : ∀ t t', ((univ \ univ.image blk).filter fun x => u x = t ∧ v x = t').card < 6 * k
  f : ι → Bool
  c : ι → ℕ
  e : T → ℕ
  c_lt : ∀ x ∈ univ \ univ.image blk, c x < k
  des : ∀ j < k, ∀ t, ((univ \ univ.image blk).filter fun x => c x = j ∧ sd u v (f x) x = t).card = e t ∧
    ((univ \ univ.image blk).filter fun x => c x = j ∧ sd u v (!f x) x = t).card = e t

/-- Existence of the decomposition. -/
lemma exists_blk (u v : ι → T) (hdiv : ∀ t, 2 * k ∣ (univ.filter fun x => u x = t).card +
    (univ.filter fun x => v x = t).card) : ∃ (B : Type) (_ : Fintype B), Nonempty (Blk u v k B) := by
  have hN : 0 < Fintype.card (Cell k) := Fintype.card_pos
  let S : T × T → Finset ι := fun τ => univ.filter fun x => u x = τ.1 ∧ v x = τ.2
  choose q g hg1 hg2 hg3 using fun τ => cut_blocks (S τ) hN
  let B := Σ τ : T × T, Fin (q τ)
  let blk : B × Cell k → ι := fun p => g p.1.1 (p.1.2, p.2)
  have hS : ∀ p : B × Cell k, u (blk p) = p.1.1.1 ∧ v (blk p) = p.1.1.2 := fun p =>
    (mem_filter.1 (hg2 p.1.1 (p.1.2, p.2))).2
  have hinj : Function.Injective blk := by
    rintro ⟨⟨τ, i⟩, c⟩ ⟨⟨τ', i'⟩, c'⟩ h
    have h1 := hS ⟨⟨τ, i⟩, c⟩
    have h2 := hS ⟨⟨τ', i'⟩, c'⟩
    rw [h] at h1
    have h3 : τ = τ' := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    subst h3
    have h4 := hg1 τ h
    simp only [Prod.mk.injEq] at h4
    rw [h4.1, h4.2]
  set R := univ \ univ.image blk with hR
  have hleft : ∀ t t', (R.filter fun x => u x = t ∧ v x = t').card < 6 * k := by
    intro t t'
    rw [← card_cell (k := k)]
    refine lt_of_le_of_lt (card_le_card fun x hx => ?_) (hg3 (t, t'))
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, fun h => (mem_sdiff.1 h1).2 ?_⟩
    obtain ⟨p, -, hp⟩ := mem_image.1 h
    exact mem_image.2 ⟨⟨⟨(t, t'), p.1⟩, p.2⟩, mem_univ _, hp⟩
  -- the number of places of each type in the rest is a multiple of `2 k`
  have hblk : ∀ (h : ι → T) (hB : B → T), (∀ p, h (blk p) = hB p.1) → ∀ t, 2 * k ∣
      ((univ.image blk).filter fun x => h x = t).card := by
    intro h hB hh t
    have h1 : ((univ.image blk).filter fun x => h x = t).card =
        (univ.filter fun p : B × Cell k => hB p.1 = t).card := by
      rw [filter_image, card_image_of_injective _ hinj]
      congr 1; ext p; simp only [mem_filter, mem_univ, true_and, hh]
    have h2 : (univ.filter fun p : B × Cell k => hB p.1 = t) = (univ.filter fun b => hB b = t) ×ˢ univ := by
      ext p; simp
    rw [h1, h2, card_product, card_univ, card_cell]
    exact ⟨(univ.filter fun b => hB b = t).card * 3, by ring⟩
  have hsplit : ∀ (h : ι → T) t, (univ.filter fun x => h x = t).card =
      ((univ.image blk).filter fun x => h x = t).card + (R.filter fun x => h x = t).card := by
    intro h t
    rw [← card_union_of_disjoint]
    · rw [← filter_union, hR, union_sdiff_of_subset (subset_univ _)]
    · exact disjoint_filter_filter (by rw [hR]; exact disjoint_sdiff)
  have hdivR : ∀ t, 2 * k ∣ (R.filter fun x => u x = t).card + (R.filter fun x => v x = t).card := by
    intro t
    have h1 := hdiv t
    rw [hsplit u, hsplit v] at h1
    have h2 := dvd_add (hblk u (fun b => b.1.1) (fun p => (hS p).1) t) (hblk v (fun b => b.1.2) (fun p => (hS p).2) t)
    have e1 : ∀ x y z w : ℕ, x + y + (z + w) = x + z + (y + w) := fun x y z w => by ring
    rw [e1] at h1
    exact (Nat.dvd_add_right h2).1 h1
  choose e he using hdivR
  obtain ⟨f, c, hc1, hc2⟩ := design R u v e k he
  exact ⟨B, inferInstance, ⟨⟨blk, hinj, fun b => b.1.1, fun b => b.1.2, fun p => (hS p).1, fun p => (hS p).2,
    hleft, f, c, e, hc1, hc2⟩⟩⟩

variable {B : Type} [Fintype B] (D : Blk u v k B)

/-- Position of a piece: its cell, or nothing if it is in the rest. -/
noncomputable def Blk.loc (x : ι) : Option (B × Cell k) := if h : ∃ p, D.blk p = x then some h.choose else none

lemma Blk.loc_blk (p : B × Cell k) : D.loc (D.blk p) = some p := by
  have h : ∃ p', D.blk p' = D.blk p := ⟨p, rfl⟩
  unfold Blk.loc
  rw [dif_pos h, D.inj h.choose_spec]

/-- The rest. -/
noncomputable def Blk.rst : Finset ι := univ \ univ.image D.blk

lemma Blk.mem_rst {x : ι} : x ∈ D.rst ↔ ∀ p, D.blk p ≠ x := by
  unfold Blk.rst; simp

lemma Blk.loc_rst {x : ι} (hx : x ∈ D.rst) : D.loc x = none := by
  unfold Blk.loc
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact D.mem_rst.1 hx p hp

lemma Blk.cases (x : ι) : (∃ p, D.blk p = x) ∨ x ∈ D.rst := by
  by_cases h : ∃ p, D.blk p = x
  · exact Or.inl h
  · exact Or.inr (D.mem_rst.2 fun p hp => h ⟨p, hp⟩)

/-- State of a block. -/
def perm {b : B} (a : StTy B k (some b)) : Equiv.Perm (Cell k) := a

/-- State of the rest: flip and shift. -/
def shf (a : StTy B k none) : Bool × ZMod k := a

/-- Role of a piece as a function of its place and of the states. -/
def roleAt (ω : ∀ i, StTy B k i) (fx : Bool) (cx : ℕ) : Option (B × Cell k) → Bool × ZMod k
  | some p => rol (perm (ω (some p.1)) p.2)
  | none => (xor fx (shf (ω none)).1, (cx : ZMod k) + (shf (ω none)).2)

/-- Role of a piece. -/
noncomputable def Blk.role (ω : ∀ i, StTy B k i) (x : ι) : Bool × ZMod k := roleAt ω (D.f x) (D.c x) (D.loc x)

/-- Group of a piece. -/
noncomputable def Blk.grp (x : ι) : Option B := (D.loc x).map Prod.fst

/-- The role system of a decomposition. -/
noncomputable def Blk.sys : RoleSys ι T k where
  Pr := stLaw B k
  ix := D.grp
  rl := D.role
  rest := D.rst
  lt t := ∑ b, 3 * ((if D.tu b = t then 1 else 0) + if D.tv b = t then 1 else 0) + D.e t

lemma Blk.rl_blk (ω : ∀ i, StTy B k i) (p : B × Cell k) :
    D.role ω (D.blk p) = rol (perm (ω (some p.1)) p.2) := by
  show roleAt ω _ _ (D.loc (D.blk p)) = _
  rw [D.loc_blk]; rfl

lemma Blk.rl_rst (ω : ∀ i, StTy B k i) {x : ι} (hx : x ∈ D.rst) : D.role ω x =
    (xor (D.f x) (shf (ω none)).1, (D.c x : ZMod k) + (shf (ω none)).2) := by
  show roleAt ω _ _ (D.loc x) = _
  rw [D.loc_rst hx]; rfl

lemma Blk.ix_blk (p : B × Cell k) : D.grp (D.blk p) = some p.1 := by
  show (D.loc _).map Prod.fst = _
  rw [D.loc_blk]; rfl

lemma Blk.ix_rst {x : ι} (hx : x ∈ D.rst) : D.grp x = none := by
  show (D.loc _).map Prod.fst = _
  rw [D.loc_rst hx]; rfl

/-- Sums over the pieces. -/
lemma Blk.sum_split (F : ι → ℕ) : ∑ x, F x = ∑ b, ∑ c, F (D.blk (b, c)) + ∑ x ∈ D.rst, F x := by
  rw [← Fintype.sum_prod_type (f := fun p : B × Cell k => F (D.blk p)), ← sum_image (s := univ) (g := D.blk)
    fun p _ p' _ h => D.inj h]
  unfold Blk.rst
  rw [add_comm, sum_sdiff (subset_univ _)]

/-- **Balance**, in every state. -/
lemma Blk.balance (ω : ∀ i, StTy B k i) (i : ZMod k) (t : T) (s : Bool) :
    (univ.filter fun x => (D.role ω x).2 = i ∧ sd u v (xor (D.role ω x).1 s) x = t).card = D.sys.lt t := by
  rw [card_filter, D.sum_split]
  show _ = ∑ b, 3 * ((if D.tu b = t then 1 else 0) + if D.tv b = t then 1 else 0) + D.e t
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    -- the state is a bijection of the cells
    have h1 : ∀ c : Cell k, (if (D.role ω (D.blk (b, c))).2 = i ∧
        sd u v (xor (D.role ω (D.blk (b, c))).1 s) (D.blk (b, c)) = t then 1 else 0) =
        (fun d : Cell k => if d.2.1 = i ∧ (if xor d.1 s then D.tv b else D.tu b) = t then 1 else 0)
          (perm (ω (some b)) c) := by
      intro c
      rw [D.rl_blk]
      unfold sd
      rw [D.htu, D.htv]; rfl
    rw [sum_congr rfl fun c _ => h1 c, Equiv.sum_comp (perm (ω (some b)))
      (fun d : Cell k => if d.2.1 = i ∧ (if xor d.1 s then D.tv b else D.tu b) = t then 1 else 0),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have h2 : ∀ (P : Prop) [Decidable P], ∑ d : ZMod k × Fin 3, (if d.1 = i ∧ P then 1 else 0) =
        3 * if P then 1 else 0 := by
      intro P _
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · by_cases hP : P <;> simp [hP]
      · intro j _ hj; simp [hj]
      · exact fun h => absurd (mem_univ _) h
    have h3 := h2 ((if xor true s then D.tv b else D.tu b) = t)
    have h4 := h2 ((if xor false s then D.tv b else D.tu b) = t)
    simp only at h3 h4 ⊢
    rw [h3, h4, mul_add]
    cases s
    · exact add_comm _ _
    · rfl
  · -- the design, shifted and flipped
    set δ : Bool := (shf (ω none)).1 with hδ
    set sh : ZMod k := (shf (ω none)).2 with hsh
    have hj : (i - sh).val < k := ZMod.val_lt _
    have h1 := D.des (i - sh).val hj t
    have h2 : ∑ x ∈ D.rst, (if (D.role ω x).2 = i ∧ sd u v (xor (D.role ω x).1 s) x = t then 1 else 0) =
        (D.rst.filter fun x => D.c x = (i - sh).val ∧ sd u v (xor (D.f x) (xor δ s)) x = t).card := by
      rw [card_filter]
      refine sum_congr rfl fun x hx => ?_
      rw [D.rl_rst ω hx]
      refine if_congr (and_congr ?_ ?_) rfl rfl
      · show (D.c x : ZMod k) + sh = i ↔ _
        have hc := D.c_lt x hx
        constructor
        · intro h
          rw [← h, add_sub_cancel_right, ZMod.val_natCast_of_lt hc]
        · intro h
          rw [h, ZMod.natCast_zmod_val]; ring
      · show sd u v (xor (xor (D.f x) δ) s) x = t ↔ _
        rw [Bool.xor_assoc]
    rw [h2]
    cases h : xor δ s
    · simp only [Bool.xor_false]; exact h1.1
    · simp only [Bool.xor_true]; exact h1.2

/-! ## Probabilities of the roles -/

lemma card_perm_cell : Fintype.card (Equiv.Perm (Cell k)) ≠ 0 := Fintype.card_ne_zero

lemma Blk.unif (x : ι) (ρ : Bool × ZMod k) : (stLaw B k).prob (fun ω : ∀ i, StTy B k i => D.role ω x = ρ) = 1 / (2 * k) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rcases D.cases x with ⟨p, rfl⟩ | hx
  · have h1 : (fun ω : ∀ i, StTy B k i => D.role ω (D.blk p) = ρ) =
        fun ω => (fun a : StTy B k (some p.1) => rol (perm a p.2) = ρ) (ω (some p.1)) := by
      funext ω; rw [D.rl_blk]
    rw [h1]
    refine (prob_one (B := B) (k := k) (some p.1) fun a => rol (perm a p.2) = ρ).trans ?_
    have h2 := card_role_one p.2 ρ
    have h3 : ((univ.filter fun a : StTy B k (some p.1) => rol (perm a p.2) = ρ).card : ℝ) * (2 * k) =
        Fintype.card (StTy B k (some p.1)) := by
      have h2' : (univ.filter fun a : StTy B k (some p.1) => rol (perm a p.2) = ρ).card * (2 * k) =
        Fintype.card (StTy B k (some p.1)) := h2
      exact_mod_cast h2'
    have h4 : (Fintype.card (StTy B k (some p.1)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_eq_div_iff h4 (by positivity), one_mul]; exact h3
  · have h1 : (fun ω : ∀ i, StTy B k i => D.role ω x = ρ) =
        fun ω => (fun a : StTy B k none => (xor (D.f x) (shf a).1, (D.c x : ZMod k) + (shf a).2) = ρ) (ω none) := by
      funext ω; rw [D.rl_rst ω hx]
    rw [h1]
    refine (prob_one (B := B) (k := k) none
      fun a => (xor (D.f x) (shf a).1, (D.c x : ZMod k) + (shf a).2) = ρ).trans ?_
    have h2 : (univ.filter fun a : StTy B k none =>
        (xor (D.f x) (shf a).1, (D.c x : ZMod k) + (shf a).2) = ρ).card = 1 := by
      let w : StTy B k none := ((xor (D.f x) ρ.1, ρ.2 - (D.c x : ZMod k)) : Bool × ZMod k)
      refine card_eq_one.2 ⟨w, ?_⟩
      ext a
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have h3 := congrArg Prod.fst h
        have h4 := congrArg Prod.snd h
        simp only at h3 h4
        refine Prod.ext ?_ ?_
        · show (shf a).1 = xor (D.f x) ρ.1
          rw [← h3]; cases D.f x <;> simp
        · show (shf a).2 = ρ.2 - (D.c x : ZMod k)
          rw [← h4]; ring
      · rintro rfl
        refine ⟨mem_univ _, Prod.ext ?_ ?_⟩
        · show xor (D.f x) (xor (D.f x) ρ.1) = ρ.1
          cases D.f x <;> simp
        · show (D.c x : ZMod k) + (ρ.2 - (D.c x : ZMod k)) = ρ.2
          ring
    have h3 : Fintype.card (StTy B k none) = 2 * k := by
      show Fintype.card (Bool × ZMod k) = 2 * k
      rw [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    rw [h2, h3]; push_cast; ring

lemma Blk.pair (x y : ι) (hxy : x ≠ y) (hix : D.grp x = D.grp y) (hx : x ∉ D.rst)
    {ρ ρ' : Bool × ZMod k} (hρ : ρ ≠ ρ') :
    1 / (2 * (k : ℝ)) ^ 2 ≤ (stLaw B k).prob (fun ω : ∀ i, StTy B k i => D.role ω x = ρ ∧ D.role ω y = ρ') ∧
      (stLaw B k).prob (fun ω : ∀ i, StTy B k i => D.role ω x = ρ ∧ D.role ω y = ρ') ≤ 2 / (2 * (k : ℝ)) ^ 2 := by
  obtain ⟨⟨b, c⟩, rfl⟩ : ∃ p, D.blk p = x := (D.cases x).resolve_right hx
  rw [D.ix_blk] at hix
  obtain ⟨⟨b', c'⟩, rfl⟩ : ∃ p, D.blk p = y := (D.cases y).resolve_right fun h => by
    rw [D.ix_rst h] at hix; exact Option.some_ne_none _ hix
  rw [D.ix_blk] at hix
  obtain rfl : b = b' := Option.some_injective _ hix
  have hc : c ≠ c' := fun h => hxy (by rw [h])
  have h1 : (fun ω : ∀ i, StTy B k i => D.role ω (D.blk (b, c)) = ρ ∧ D.role ω (D.blk (b, c')) = ρ') =
      fun ω => (fun a : StTy B k (some b) => rol (perm a c) = ρ ∧ rol (perm a c') = ρ') (ω (some b)) := by
    funext ω; rw [D.rl_blk, D.rl_blk]
  rw [h1]
  have h2 := card_role_two hc hρ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set m := (univ.filter fun a : StTy B k (some b) => rol (perm a c) = ρ ∧ rol (perm a c') = ρ').card with hm
  set N := Fintype.card (StTy B k (some b)) with hN
  have h3 : (m : ℝ) * (6 * k * (6 * k - 1)) = 9 * N := by
    have h5 : m * (6 * k * (6 * k - 1)) = 9 * N := h2
    have h6 : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h7 : ((m * (6 * k * (6 * k - 1)) : ℕ) : ℝ) = ((9 * N : ℕ) : ℝ) := by rw [h5]
    push_cast [h6] at h7
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have h4 : (stLaw B k).prob (fun ω => (fun a : StTy B k (some b) => rol (perm a c) = ρ ∧ rol (perm a c') = ρ')
      (ω (some b))) = (m : ℝ) / N :=
    prob_one (B := B) (k := k) (some b) fun a => rol (perm a c) = ρ ∧ rol (perm a c') = ρ'
  have h5 : (m : ℝ) / N = 9 / (6 * k * (6 * k - 1)) := by
    rw [div_eq_div_iff hN0.ne' (by nlinarith)]; exact h3
  have h6 := h4.trans h5
  constructor
  · refine le_trans ?_ (le_of_eq h6.symm)
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
  · refine (le_of_eq h6).trans ?_
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith

/-- Lower bound for three prescribed roles. -/
noncomputable def cTri (k : ℕ) [NeZero k] : ℝ := (1 / (Fintype.card (Equiv.Perm (Cell k)) : ℝ)) ^ 3

lemma cTri_pos : 0 < cTri k := by
  have : (0 : ℝ) < Fintype.card (Equiv.Perm (Cell k)) := by exact_mod_cast Fintype.card_pos
  unfold cTri; positivity

lemma Blk.triple (z : Fin 3 → ι) (r : Fin 3 → Bool × ZMod k) (hr : ∀ s s', z s = z s' → r s = r s')
    (hz : ∀ s, z s ∉ D.rst) : cTri k ≤ (stLaw B k).prob (fun ω : ∀ i, StTy B k i => ∀ s, D.role ω (z s) = r s) := by
  have h1 : ∀ s, ∃ p, D.blk p = z s := fun s => (D.cases (z s)).resolve_right (hz s)
  choose p hp using h1
  -- a good state of each block
  have h2 : ∀ b, ∃ σ : Equiv.Perm (Cell k), ∀ s ∈ univ.filter (fun s => (p s).1 = b), rol (σ (p s).2) = r s := by
    intro b
    refine exists_state _ (fun s => (p s).2) r fun s hs s' hs' h => hr s s' ?_
    rw [← hp s, ← hp s']
    exact congrArg D.blk (Prod.ext ((mem_filter.1 hs).2.trans (mem_filter.1 hs').2.symm) h)
  choose σ hσ using h2
  let ω₀ : ∀ i, StTy B k i := fun i => match i with
    | none => ((false, 0) : Bool × ZMod k)
    | some b => (σ b : Equiv.Perm (Cell k))
  let G : Finset (Option B) := univ.image fun s => some (p s).1
  have h3 : (stLaw B k).prob (fun ω => ∀ i ∈ G, ω i = ω₀ i) ≤
      (stLaw B k).prob (fun ω : ∀ i, StTy B k i => ∀ s, D.role ω (z s) = r s) := by
    refine FinProd.prob_mono _ fun ω h s => ?_
    have h9 : ω (some (p s).1) = ω₀ (some (p s).1) := h _ (mem_image_of_mem _ (mem_univ s))
    show D.role ω (z s) = r s
    rw [← hp s]
    refine (D.rl_blk ω (p s)).trans ?_
    refine (congrArg (fun a : StTy B k (some (p s).1) => rol (perm a (p s).2)) h9).trans ?_
    exact hσ (p s).1 s (mem_filter.2 ⟨mem_univ _, rfl⟩)
  refine le_trans ?_ h3
  have h4 : (stLaw B k).prob (fun ω => ∀ i ∈ G, ω i = ω₀ i) =
      ∏ i ∈ G, 1 / (Fintype.card (StTy B k i) : ℝ) := prob_cyl G ω₀
  rw [h4]
  have h5 : ∏ i ∈ G, 1 / (Fintype.card (StTy B k i) : ℝ) =
      ∏ _i ∈ G, 1 / (Fintype.card (Equiv.Perm (Cell k)) : ℝ) := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨s, -, rfl⟩ := mem_image.1 hi
    rfl
  rw [h5, prod_const]
  have h6 : G.card ≤ 3 := card_image_le.trans (by simp)
  have h7 : (1 : ℝ) ≤ Fintype.card (Equiv.Perm (Cell k)) := by exact_mod_cast Fintype.card_pos
  exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact h7) h6

lemma Blk.rst_card : D.rst.card ≤ Fintype.card (T × T) * (6 * k) := by
  rw [card_eq_sum_card_fiberwise (f := fun x => (u x, v x)) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine (sum_le_card_nsmul _ _ (6 * k) fun τ _ => ?_).trans (by rw [card_univ, smul_eq_mul])
  refine le_trans (card_le_card fun x hx => ?_) (D.left τ.1 τ.2).le
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

lemma Blk.dep (x : ι) (ω η : ∀ i, StTy B k i) (h : ω (D.grp x) = η (D.grp x)) : D.role ω x = D.role η x := by
  rcases D.cases x with ⟨p, rfl⟩ | hx
  · rw [D.ix_blk] at h; rw [D.rl_blk, D.rl_blk, h]
  · rw [D.ix_rst hx] at h; rw [D.rl_rst ω hx, D.rl_rst η hx, h]

lemma Blk.small (i : Option B) (s : Finset ι) (hs : ∀ x ∈ s, D.grp x = i) :
    s.card ≤ Fintype.card (T × T) * (6 * k) + 6 * k := by
  cases i with
  | none =>
    refine le_trans (card_le_card fun x hx => ?_) (D.rst_card.trans (Nat.le_add_right _ _))
    refine (D.cases x).resolve_left ?_
    rintro ⟨p, rfl⟩
    have := hs _ hx
    rw [D.ix_blk] at this
    exact Option.some_ne_none _ this
  | some b =>
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [← card_cell (k := k), ← card_univ]
    refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := fun c => D.blk (b, c)))
    have h1 := hs _ hx
    rcases D.cases x with ⟨⟨b', c⟩, rfl⟩ | hx'
    · rw [D.ix_blk] at h1
      obtain rfl : b' = b := Option.some_injective _ h1
      exact mem_image_of_mem _ (mem_univ c)
    · rw [D.ix_rst hx'] at h1; exact absurd h1.symm (Option.some_ne_none _)

lemma Blk.rst_ix (x y : ι) (h : D.grp x = D.grp y) : x ∈ D.rst ↔ y ∈ D.rst := by
  have h1 : ∀ x, x ∈ D.rst ↔ D.grp x = none := by
    intro x
    refine ⟨D.ix_rst, fun h => (D.cases x).resolve_left ?_⟩
    rintro ⟨p, rfl⟩
    rw [D.ix_blk] at h; exact Option.some_ne_none _ h
  rw [h1, h1, h]

/-- Many pieces of each pair of types, in each role. -/
lemma Blk.many (ω : ∀ i, StTy B k i) (ρ : Bool × ZMod k) (t t' : T) :
    (univ.filter fun x => u x = t ∧ v x = t').card ≤
      2 * k * (univ.filter fun x => D.role ω x = ρ ∧ u x = t ∧ v x = t').card + 6 * k := by
  let Bt := univ.filter fun b => D.tu b = t ∧ D.tv b = t'
  have h1 : (univ.filter fun x => u x = t ∧ v x = t').card ≤ Bt.card * (6 * k) + 6 * k := by
    have hsub : (univ.filter fun x => u x = t ∧ v x = t') ⊆ (Bt ×ˢ (univ : Finset (Cell k))).image D.blk ∪
        D.rst.filter fun x => u x = t ∧ v x = t' := by
      intro x hx
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hx
      rcases D.cases x with ⟨p, rfl⟩ | hx'
      · refine mem_union_left _ (mem_image_of_mem _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩))
        rw [← D.htu, ← D.htv]; exact ⟨h2, h3⟩
      · exact mem_union_right _ (mem_filter.2 ⟨hx', h2, h3⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ (D.left t t').le))
    refine card_image_le.trans ?_
    rw [card_product, card_univ, card_cell]
  have h2 : Bt.card * 3 ≤ (univ.filter fun x => D.role ω x = ρ ∧ u x = t ∧ v x = t').card := by
    have h3 : Bt.card * 3 = ((Bt ×ˢ (univ : Finset (Cell k))).filter fun p =>
        rol (perm (ω (some p.1)) p.2) = ρ).card := by
      refine Eq.symm (((card_filter _ _).trans (sum_product _ _ _)).trans ?_)
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun b _ => ?_
      refine Eq.trans ?_ ((card_filter (fun d : Cell k => rol d = ρ) univ).symm.trans (cells_of_role ρ))
      exact Equiv.sum_comp (perm (ω (some b))) fun d => if rol d = ρ then 1 else 0
    rw [h3]
    refine card_le_card_of_injOn D.blk (fun p hp => ?_) D.inj.injOn
    obtain ⟨h4, h5⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨-, h6, h7⟩ := mem_filter.1 (mem_product.1 h4).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩)
    · rw [D.rl_blk]; exact h5
    · rw [D.htu]; exact h6
    · rw [D.htv]; exact h7
  calc _ ≤ Bt.card * (6 * k) + 6 * k := h1
    _ = 2 * k * (Bt.card * 3) + 6 * k := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _

/-- **The random roles.** -/
theorem exists_roles (u v : ι → T) (hdiv : ∀ t, 2 * k ∣ (univ.filter fun x => u x = t).card +
    (univ.filter fun x => v x = t).card) :
    ∃ R : RoleSys ι T k, R.OK u v (Fintype.card (T × T) * (6 * k) + 6 * k) (cTri k) := by
  obtain ⟨B, _, ⟨D⟩⟩ := exists_blk u v hdiv
  refine ⟨D.sys, ?_⟩
  constructor
  · exact fun i x => stLaw_pos i x
  · exact fun x ω η h => D.dep x ω η h
  · intro i
    exact D.small i _ fun x hx => (mem_filter.1 hx).2
  · exact D.rst_card.trans (Nat.le_add_right _ _)
  · exact fun x y h => D.rst_ix x y h
  · exact fun x ρ => D.unif x ρ
  · exact fun x y h1 h2 h3 ρ ρ' h4 => D.pair x y h1 h2 h3 h4
  · exact fun z r h1 h2 => D.triple z r h1 h2
  · intro ω i t
    have h := D.balance ω i t false
    have h' := D.balance ω i t true
    simp only [Bool.xor_false] at h
    simp only [Bool.xor_true] at h'
    exact ⟨h, h'⟩
  · exact fun ω ρ t t' => D.many ω ρ t t'

end Main

end Combined.Lev
