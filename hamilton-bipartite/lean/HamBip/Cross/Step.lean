module

public import HamBip.Cross.Avoid
public import HamBip.Cross.Tail
public import HamBip.Dec.Final

/-!
# One more cell

`DN T`: the number of the families of bijections for which all the pairs of rows and of columns are Hamiltonian, and no two cells of `T` have a
common edge. `step`: adding a cell `β` to `T` multiplies `DN T` by at most `exp (-ν L / κ) + (small)`, up to the number of the exceptional
families; `ν` is the number of the cells of `T` which are neither in the pair of rows nor in the pair of columns of `β`.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv
open HamBip.Dec
open LatinSeq.SmallBlock (cells Tup mem_cells Has)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

theorem mem_fil {A : Type*} [Fintype A] {P : A → Prop} {inst : DecidablePred P} {x : A} : x ∈ @Finset.filter A P inst univ ↔ P x := by
  rw [@mem_filter _ P inst, and_iff_right (mem_univ _)]

/-- Two well crossed cells. -/
def WC (c d : Ce (2 * m)) : Prop := pr (ofLex c).1 ≠ pr (ofLex d).1 ∧ pr (ofLex c).2 ≠ pr (ofLex d).2

theorem WC.symm {c d : Ce (2 * m)} (h : WC c d) : WC d c := ⟨h.1.symm, h.2.symm⟩

/-- All the pairs are Hamiltonian. -/
def HA (g : Tup (cells π) (cells ψ)) : Prop := (∀ a, (RL a).Ham g) ∧ ∀ d, (CL d).Ham g

/-- No two cells of `T` have a common edge. -/
def CF (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) : Prop := ∀ c ∈ T, ∀ d ∈ T, c ≠ d → ∀ x y, ¬(Has (g c) x y ∧ Has (g d) x y)

/-- The bijection of the ends of the paths outside `β`, in the rows and in the columns. -/
def PrR (β : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) (r : Back π ψ β) : Prop :=
  ∀ σ : Forth π ψ β, (RL (pr (ofLex β).1)).Ham (Function.update g β σ) ↔ Long (σ.trans r)
def PrC (β : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) (r : Back π ψ β) : Prop :=
  ∀ σ : Forth π ψ β, (CL (pr (ofLex β).2)).Ham (Function.update g β σ) ↔ Long (σ.trans r)

def rR (β : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) : Back π ψ β := @Classical.epsilon _ ⟨(g β).symm⟩ (PrR β g)
def rC (β : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) : Back π ψ β := @Classical.epsilon _ ⟨(g β).symm⟩ (PrC β g)

theorem rR_spec {β : Ce (2 * m)} {g : Tup (cells π) (cells ψ)} (h : ∃ r, PrR β g r) : PrR β g (rR β g) := @Classical.epsilon_spec _ (PrR β g) h
theorem rC_spec {β : Ce (2 * m)} {g : Tup (cells π) (cells ψ)} (h : ∃ r, PrC β g r) : PrC β g (rC β g) := @Classical.epsilon_spec _ (PrC β g) h

theorem upd_comm {β c : Ce (2 * m)} (h : c ≠ β) (g : Tup (cells π) (cells ψ)) (τ : Forth π ψ c) (σ : Forth π ψ β) :
    Function.update (Function.update g c τ) β σ = Function.update (Function.update g β σ) c τ := Function.update_comm h.symm _ _ _ |>.symm ▸ rfl

/-- They do not depend on the well crossed cells. -/
theorem rR_upd {β c : Ce (2 * m)} (h : WC c β) (g : Tup (cells π) (cells ψ)) (τ : Forth π ψ c) : rR β (Function.update g c τ) = rR β g := by
  have e : PrR β (Function.update g c τ) = PrR β g := by
    funext r
    refine propext (forall_congr' fun σ => iff_congr ?_ Iff.rfl)
    refine ham_congr _ fun d hd => ?_
    have dc : d ≠ c := fun e => h.1 (by rw [← mem_RL'.1 hd, e])
    by_cases q : d = β
    · subst q; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne q, Function.update_of_ne q, Function.update_of_ne dc]
  unfold rR; rw [e]

theorem rC_upd {β c : Ce (2 * m)} (h : WC c β) (g : Tup (cells π) (cells ψ)) (τ : Forth π ψ c) : rC β (Function.update g c τ) = rC β g := by
  have e : PrC β (Function.update g c τ) = PrC β g := by
    funext r
    refine propext (forall_congr' fun σ => iff_congr ?_ Iff.rfl)
    refine ham_congr _ fun d hd => ?_
    have dc : d ≠ c := fun e => h.2 (by rw [← mem_CL'.1 hd, e])
    by_cases q : d = β
    · subst q; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne q, Function.update_of_ne q, Function.update_of_ne dc]
  unfold rC; rw [e]

/-- They do not depend on the bijection of `β`. -/
theorem rR_self {β : Ce (2 * m)} (g : Tup (cells π) (cells ψ)) (σ : Forth π ψ β) : rR β (Function.update g β σ) = rR β g := by
  have e : PrR β (Function.update g β σ) = PrR β g := by
    funext r; unfold PrR; simp only [Function.update_idem]
  unfold rR; rw [e]
theorem rC_self {β : Ce (2 * m)} (g : Tup (cells π) (cells ψ)) (σ : Forth π ψ β) : rC β (Function.update g β σ) = rC β g := by
  have e : PrC β (Function.update g β σ) = PrC β g := by
    funext r; unfold PrC; simp only [Function.update_idem]
  unfold rC; rw [e]

/-! ## The edges of one cell -/

/-- The edges of `c` between the two sides of `β`. -/
def yc (c β : Ce (2 * m)) (γ : Forth π ψ c) : ℕ := (univ.filter fun x : {x // x ∈ cells π c} => x.1 ∈ cells π β ∧ (γ x).1 ∈ cells ψ β).card

/-- The edges of `c` in the graph of `r`. -/
def mt (c β : Ce (2 * m)) (r : Back π ψ β) (γ : Forth π ψ c) : ℕ :=
  (univ.filter fun x : {x // x ∈ cells π c} => ∃ hy : (γ x).1 ∈ cells ψ β, (r ⟨(γ x).1, hy⟩).1 = x.1).card

/-- The exceptional families. -/
def Bad (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (L : ℝ) (h : ℕ) (g : Tup (cells π) (cells ψ)) : Prop :=
  ∃ c ∈ T, WC c β ∧ ((yc c β (g c) : ℝ) < L ∨ h ≤ mt c β (rR β g) (g c) ∨ h ≤ mt c β (rC β g) (g c))

theorem bad_upd {β : Ce (2 * m)} {T : Finset (Ce (2 * m))} (hβ : β ∉ T) (L : ℝ) (h : ℕ) (g : Tup (cells π) (cells ψ)) (σ : Forth π ψ β) :
    Bad β T L h (Function.update g β σ) ↔ Bad β T L h g := by
  unfold Bad
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have ne : c ≠ β := fun e => hβ (e ▸ hc)
  rw [rR_self, rC_self, Function.update_of_ne ne]

theorem cf_upd {β : Ce (2 * m)} {T : Finset (Ce (2 * m))} (hβ : β ∉ T) (g : Tup (cells π) (cells ψ)) (σ : Forth π ψ β) :
    CF T (Function.update g β σ) ↔ CF T g := by
  unfold CF
  refine forall₂_congr fun c hc => forall₂_congr fun d hd => ?_
  have h1 : c ≠ β := fun e => hβ (by rw [← e]; exact hc)
  have h2 : d ≠ β := fun e => hβ (by rw [← e]; exact hd)
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

/-- The edges which `β` must avoid. -/
def Eb (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) : Finset ({x // x ∈ cells π β} × {y // y ∈ cells ψ β}) :=
  univ.filter fun e => ∃ c ∈ T, WC c β ∧ Has (g c) e.1.1 e.2.1

/-- The part of one cell. -/
def Ec (β c : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) : Finset ({x // x ∈ cells π β} × {y // y ∈ cells ψ β}) :=
  univ.filter fun e => Has (g c) e.1.1 e.2.1

theorem Eb_eq (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) :
    Eb β T g = (T.filter fun c => WC c β).biUnion fun c => Ec β c g := by
  ext e
  simp only [Eb, Ec, mem_filter, mem_univ, true_and, mem_biUnion, and_assoc]

theorem card_Ec (β c : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) : (Ec β c g).card = yc c β (g c) := by
  unfold yc
  refine card_bij (fun e he => ⟨e.1.1, (mem_filter.1 he).2.choose⟩) (fun e he => ?_) (fun e he f hf q => ?_) fun x hx => ?_
  · have h := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, e.1.2, by rw [h.choose_spec]; exact e.2.2⟩
  · have h1 := (mem_filter.1 he).2.choose_spec
    have h2 := (mem_filter.1 hf).2.choose_spec
    have q1 : e.1.1 = f.1.1 := congrArg (fun z : {x // x ∈ cells π c} => z.1) q
    refine Prod.ext (Subtype.ext q1) (Subtype.ext ?_)
    rw [← h1, ← h2]
    exact congrArg (fun z => (g c z).1) q
  · obtain ⟨-, a, b⟩ := mem_filter.1 hx
    exact ⟨(⟨x.1, a⟩, ⟨(g c x).1, b⟩), mem_filter.2 ⟨mem_univ _, x.2, rfl⟩, rfl⟩

theorem card_Eb {β : Ce (2 * m)} {T : Finset (Ce (2 * m))} {g : Tup (cells π) (cells ψ)} (cf : CF T g) :
    (Eb β T g).card = ∑ c ∈ T.filter (fun c => WC c β), yc c β (g c) := by
  rw [Eb_eq, card_biUnion]
  · exact sum_congr rfl fun c _ => card_Ec β c g
  · intro c hc d hd ne
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    exact cf c (mem_filter.1 hc).1 d (mem_filter.1 hd).1 ne _ _ ⟨(mem_filter.1 h1).2, (mem_filter.1 h2).2⟩

theorem deg_x (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) (x : {x // x ∈ cells π β}) :
    ((Eb β T g).filter fun e => e.1 = x).card ≤ T.card := by
  have sub : (Eb β T g).filter (fun e => e.1 = x) ⊆ T.biUnion fun c => (Ec β c g).filter fun e => e.1 = x := by
    intro e he
    obtain ⟨a, b⟩ := mem_filter.1 he
    obtain ⟨c, hc, -, h⟩ := (mem_filter.1 a).2
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, b⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1 fun c _ => ?_).trans (by omega))
  refine card_le_one.2 fun e he f hf => ?_
  obtain ⟨a, a'⟩ := mem_filter.1 he
  obtain ⟨b, b'⟩ := mem_filter.1 hf
  have s1 := (mem_filter.1 a).2
  have s2 := (mem_filter.1 b).2
  rw [a'] at s1
  rw [b'] at s2
  exact Prod.ext (a'.trans b'.symm) (Subtype.ext (LatinSeq.SmallBlock.has_unique_right s1 s2))

theorem deg_y (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) (y : {y // y ∈ cells ψ β}) :
    ((Eb β T g).filter fun e => e.2 = y).card ≤ T.card := by
  have sub : (Eb β T g).filter (fun e => e.2 = y) ⊆ T.biUnion fun c => (Ec β c g).filter fun e => e.2 = y := by
    intro e he
    obtain ⟨a, b⟩ := mem_filter.1 he
    obtain ⟨c, hc, -, h⟩ := (mem_filter.1 a).2
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, b⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1 fun c _ => ?_).trans (by omega))
  refine card_le_one.2 fun e he f hf => ?_
  obtain ⟨a, a'⟩ := mem_filter.1 he
  obtain ⟨b, b'⟩ := mem_filter.1 hf
  have s1 := (mem_filter.1 a).2
  have s2 := (mem_filter.1 b).2
  rw [a'] at s1
  rw [b'] at s2
  exact Prod.ext (Subtype.ext (LatinSeq.SmallBlock.has_unique_left s1 s2)) (a'.trans b'.symm)

/-- The edges of `c` in the graph of `r`. -/
theorem card_match (β c : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) (r : Back π ψ β) :
    ((Ec β c g).filter fun e => e.1 = r e.2).card ≤ mt c β r (g c) := by
  unfold mt
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ cells π c))]
  refine card_le_card_of_injOn (fun e => e.1.1) (fun e he => ?_) fun e he f hf q => ?_
  · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨h, e1⟩ := (mem_filter.1 a).2
    refine mem_coe.2 (mem_image.2 ⟨⟨e.1.1, h⟩, mem_filter.2 ⟨mem_univ _, by rw [e1]; exact e.2.2, ?_⟩, rfl⟩)
    have : (⟨(g c ⟨e.1.1, h⟩).1, by rw [e1]; exact e.2.2⟩ : {y // y ∈ cells ψ β}) = e.2 := Subtype.ext e1
    rw [this, ← b]
  · have s1 := (mem_filter.1 (mem_filter.1 (mem_coe.1 he)).1).2
    have s2 := (mem_filter.1 (mem_filter.1 (mem_coe.1 hf)).1).2
    have q : e.1 = f.1 := Subtype.ext q
    rw [q] at s1
    exact Prod.ext q (Subtype.ext (LatinSeq.SmallBlock.has_unique_right s1 s2))

theorem card_exc_le (β : Ce (2 * m)) (T : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) (r₁ r₂ : Back π ψ β) {h : ℕ}
    (h1 : ∀ c ∈ T, WC c β → mt c β r₁ (g c) ≤ h) (h2 : ∀ c ∈ T, WC c β → mt c β r₂ (g c) ≤ h) : (exc r₁ r₂ (Eb β T g)).card ≤ T.card * (2 * h) := by
  have sub : exc r₁ r₂ (Eb β T g) ⊆ (T.filter fun c => WC c β).biUnion fun c =>
      ((Ec β c g).filter fun e => e.1 = r₁ e.2) ∪ (Ec β c g).filter fun e => e.1 = r₂ e.2 := by
    intro e he
    obtain ⟨a, b⟩ := mem_filter.1 he
    obtain ⟨c, hc, w, h⟩ := (mem_filter.1 a).2
    refine mem_biUnion.2 ⟨c, mem_filter.2 ⟨hc, w⟩, mem_union.2 ?_⟩
    exact b.imp (fun b => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, b⟩) fun b => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, b⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (2 * h) fun c hc => ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _)))
  obtain ⟨hc, w⟩ := mem_filter.1 hc
  refine (card_union_le _ _).trans ?_
  have a := (card_match β c g r₁).trans (h1 c hc w)
  have b := (card_match β c g r₂).trans (h2 c hc w)
  omega

/-! ## The fibre of `β` -/

/-- The number of the families with the property `HA ∧ CF T`. -/
def DN (π ψ : Fin n → Perm (Fin (2 * m))) (T : Finset (Ce (2 * m))) : ℝ := ∑ g : Tup (cells π) (cells ψ), ind (HA g ∧ CF T g)

theorem DN_nonneg (T : Finset (Ce (2 * m))) : 0 ≤ DN π ψ T := sum_nonneg fun _ _ => ind_nonneg _

/-- The number of the cells of `T` which are well crossed with `β`. -/
def nu (T : Finset (Ce (2 * m))) (β : Ce (2 * m)) : ℕ := (T.filter fun c => WC c β).card

theorem ha_upd (β : Ce (2 * m)) (g : Tup (cells π) (cells ψ)) (σ : Forth π ψ β) : HA (Function.update g β σ) ↔
    (OffR β g ∧ OffC β g) ∧ (RL (pr (ofLex β).1)).Ham (Function.update g β σ) ∧ (CL (pr (ofLex β).2)).Ham (Function.update g β σ) := by
  unfold HA; rw [rows_upd, cols_upd]; tauto

theorem fibre_step (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} {β : Ce (2 * m)}
    {T : Finset (Ce (2 * m))} (g : Tup (cells π) (cells ψ)) {L h J D : ℕ}, β ∉ T → 1 ≤ J → 1 ≤ D → T.card ≤ D →
      8 * J + 8 ≤ (cells π β).card → nu T β * L ≤ (cells π β).card → C * ((D * (2 * h) : ℕ) + (J : ℝ) * D) ≤ (cells π β).card →
      ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF (insert β T) (Function.update g β σ)) ≤
        (Real.exp (-(((nu T β * L : ℕ) : ℝ) / (cells π β).card)) + C * (((D * (2 * h) : ℕ) + (J : ℝ) * D) / (cells π β).card) + 2 / (2 * J + 1).factorial) *
            ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF T (Function.update g β σ)) +
          ∑ σ : Forth π ψ β, ind (Bad β T L h (Function.update g β σ)) := by
  obtain ⟨C, C0, H⟩ := avoid_le hE
  refine ⟨C, C0, fun {n m π ψ β T} g {L h J D} hβ hJ hD hT hκ hL hs => ?_⟩
  have κ0 : (0 : ℝ) < (cells π β).card := by exact_mod_cast (by omega : 0 < (cells π β).card)
  have F0 : 0 ≤ Real.exp (-(((nu T β * L : ℕ) : ℝ) / (cells π β).card)) + C * (((D * (2 * h) : ℕ) + (J : ℝ) * D) / (cells π β).card) + 2 / (2 * J + 1).factorial := by
    positivity
  have R0 : 0 ≤ ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF T (Function.update g β σ)) := sum_nonneg fun _ _ => ind_nonneg _
  by_cases bad : Bad β T L h g
  · have e : ∀ σ : Forth π ψ β, ind (Bad β T L h (Function.update g β σ)) = 1 := fun σ => ind_pos ((bad_upd hβ _ _ g σ).2 bad)
    simp only [e]
    exact (sum_le_sum fun σ _ => ind_le_one _).trans (le_add_of_nonneg_left (mul_nonneg F0 R0))
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nonneg _))
  by_cases cf : CF T g
  swap
  · have z : ∀ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF (insert β T) (Function.update g β σ)) = 0 := fun σ =>
      ind_neg fun q => cf ((cf_upd hβ g σ).1 fun c hc d hd => q.2 c (mem_insert_of_mem hc) d (mem_insert_of_mem hd))
    simp only [z, sum_const_zero]
    exact mul_nonneg F0 R0
  -- the fibre
  have none : (∀ σ : Forth π ψ β, ¬HA (Function.update g β σ)) → ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF (insert β T) (Function.update g β σ)) ≤
      (Real.exp (-(((nu T β * L : ℕ) : ℝ) / (cells π β).card)) + C * (((D * (2 * h) : ℕ) + (J : ℝ) * D) / (cells π β).card) + 2 / (2 * J + 1).factorial) *
            ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF T (Function.update g β σ)) := by
    intro no
    have z : ∀ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF (insert β T) (Function.update g β σ)) = 0 := fun σ => ind_neg fun q => no σ q.1
    simp only [z, sum_const_zero]
    exact mul_nonneg F0 R0
  have hne : (cells π β).Nonempty := card_pos.1 (by omega)
  by_cases off : OffR β g ∧ OffC β g
  swap
  · exact none fun σ q => off ((ha_upd β g σ).1 q).1
  rcases (RL (pr (ofLex β).1)).fibre g (mem_RL'.2 rfl) hne with h1 | ⟨r₁, h1, -⟩
  · exact none fun σ q => h1 σ ((ha_upd β g σ).1 q).2.1
  rcases (CL (pr (ofLex β).2)).fibre g (mem_CL'.2 rfl) hne with h2 | ⟨r₂, h2, -⟩
  · exact none fun σ q => h2 σ ((ha_upd β g σ).1 q).2.2
  have p1 := rR_spec ⟨r₁, h1⟩
  have p2 := rC_spec ⟨r₂, h2⟩
  have ha : ∀ σ : Forth π ψ β, HA (Function.update g β σ) ↔ σ ∈ Clo (rR β g) (rC β g) := by
    intro σ
    rw [ha_upd, and_iff_right off, p1 σ, p2 σ]
    unfold Clo
    rw [mem_filter, and_iff_right (mem_univ _)]
  -- the good family
  unfold Bad at bad
  push Not at bad
  have cE : nu T β * L ≤ (Eb β T g).card := by
    rw [card_Eb cf]
    unfold nu
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨a, b⟩ := mem_filter.1 hc
    exact_mod_cast (bad c a b).1
  obtain ⟨E, hE1, hE2⟩ := exists_subset_card_eq cE
  have use := H {x // x ∈ cells π β} {y // y ∈ cells ψ β} (rR β g) (rC β g) E D (D * (2 * h)) J hJ hD (by rw [Fintype.card_coe]; exact hκ)
    (by rw [hE2, Fintype.card_coe]; exact hL)
    (fun x => (card_le_card (filter_subset_filter _ hE1)).trans ((deg_x β T g x).trans hT))
    (fun y => (card_le_card (filter_subset_filter _ hE1)).trans ((deg_y β T g y).trans hT))
    ((card_le_card (filter_subset_filter _ hE1)).trans ((card_exc_le β T g _ _ (fun c hc w => (bad c hc w).2.1.le) fun c hc w => (bad c hc w).2.2.le).trans
      (Nat.mul_le_mul_right _ hT))) (by rw [Fintype.card_coe]; exact hs)
  rw [hE2, Fintype.card_coe] at use
  have e1 : ∑ σ : Forth π ψ β, ind (HA (Function.update g β σ) ∧ CF T (Function.update g β σ)) = ((Clo (rR β g) (rC β g)).card : ℝ) := by
    rw [sum_ind]
    congr 2
    ext σ
    rw [mem_fil, ha, cf_upd hβ, and_iff_left cf]
  rw [e1]
  refine le_trans ?_ use
  rw [sum_ind]
  refine Nat.cast_le.2 (card_le_card fun σ hσ => ?_)
  obtain ⟨a, b⟩ := mem_fil.1 hσ
  refine mem_filter.2 ⟨(ha σ).1 a, fun e he q => ?_⟩
  obtain ⟨c, hc, -, w⟩ := (mem_filter.1 (hE1 he)).2
  have ne : c ≠ β := fun e => hβ (by rw [← e]; exact hc)
  refine b c (mem_insert_of_mem hc) β (mem_insert_self _ _) ne e.1.1 e.2.1 ⟨by rw [Function.update_of_ne ne]; exact w, ?_⟩
  rw [Function.update_self]
  exact ⟨e.1.2, congrArg Subtype.val q⟩

end

end HamBip.Cross
