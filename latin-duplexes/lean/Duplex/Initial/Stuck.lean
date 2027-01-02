module

public import Duplex.Initial.Flexible

@[expose] public section

/-!
# Centres with a request which is not flexible

The token of a centre `f`, of a type `i` and of a role `v` is the cell of `v` and of the letter of type `i` of `f`. Take a rare token of
type `i`, a rare token of another type `j`, and a list of further tokens of type `i`. For few centres only, the roles of these tokens
with the sum of their values are not flexible: at the first failure the sum leaves few cells for the last token, hence for the letter of
type `i`, and the value of the token of type `j` is then determined.
-/

namespace Duplex.Initial
open Finset
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Exchange.Table V Cell n}

/-- The cell of the role `v` and of the letter of type `i` of `f`. -/
def tok (B : Exchange.Table V Cell n) (f : Cell) (i : Fin 3) (v : V) : Cell := B.join v (B.lab f i)

section Token
variable {f f' : Cell} {i j : Fin 3} {v h : V}

theorem ty_lab_ne (h : B.ty v ≠ i) (f : Cell) : B.ty v ≠ B.ty (B.lab f i) := by rwa [B.ty_lab]

theorem tok_role (h : B.ty v ≠ i) (f : Cell) : v ∈ B.A (tok B f i v) := B.join_left _ _ (ty_lab_ne h f)

theorem tok_central (h : B.ty v ≠ i) (f : Cell) : B.lab f i ∈ B.A (tok B f i v) := B.join_right _ _ (ty_lab_ne h f)

theorem lab_tok (h : B.ty v ≠ i) (f : Cell) : B.lab (tok B f i v) i = B.lab f i := by
  have h1 := B.mem_A.mp (tok_central h f)
  rwa [B.ty_lab] at h1

theorem lab_eq (h : B.ty v ≠ i) (he : tok B f i v = tok B f' i v) : B.lab f i = B.lab f' i := by
  rw [← lab_tok h f, ← lab_tok h f', he]

theorem centre_eq (hij : i ≠ j) (h1 : B.lab f i = B.lab f' i) (h2 : B.lab f j = B.lab f' j) : f = f' :=
  B.linear f f' (B.lab f i) (B.lab f j) (fun h => hij (by rw [← B.ty_lab f i, h, B.ty_lab])) (B.lab_mem _ _) (B.lab_mem _ _)
    (h1 ▸ B.lab_mem _ _) (h2 ▸ B.lab_mem _ _)

end Token

namespace Roles

variable (D : Roles B) {A : Type} [AddCommGroup A] (κ : Cell → A) (T N : ℕ)

/-- The tokens of `f` are allowed, and two tokens of distinct types have no common letter outside `X`. -/
structure Ordinary (f : Cell) : Prop where
  away : ∀ v ∈ D.X, v ∉ B.A f
  good : ∀ i, ∀ v ∈ D.X, B.ty v ≠ i → tok B f i v ∈ D.R
  apart : ∀ i j, i ≠ j → ∀ v ∈ D.X, B.ty v ≠ i → ∀ h ∈ D.X, B.ty h ≠ j →
    ∀ w ∈ B.A (tok B f i v), w ∈ B.A (tok B f j h) → w ∈ D.X

/-- The sum of the values of the tokens. -/
def total (B : Exchange.Table V Cell n) (κ : Cell → A) (f : Cell) (i j : Fin 3) (v h : V) (l : List V) : A :=
  (l.map fun w => κ (tok B f i w)).sum + (κ (tok B f i v) + κ (tok B f j h))

/-- The centres for which the request is not flexible. -/
def stuck (i j : Fin 3) (v h : V) (l : List V) : Finset Cell := {f | D.Ordinary f ∧ D.Rare κ T (tok B f i v) ∧
  D.Rare κ T (tok B f j h) ∧ ¬ D.Flex κ N ((l : Multiset V) + (v ::ₘ {h})) (total B κ f i j v h l)}

variable {D κ T N}

theorem Ordinary.role {f : Cell} (hf : D.Ordinary f) {i : Fin 3} {v : V} (hv : v ∈ D.X) (h : B.ty v ≠ i) : D.ρ (tok B f i v) = v :=
  (D.only _ (hf.good i v hv h) v (tok_role h f) hv).symm

theorem card_stuck_nil (hN : N ≤ T) [Fintype A] {i j : Fin 3} {v h : V} (hij : i ≠ j) (hv : v ∈ D.X) (hvi : B.ty v ≠ i) (hh : h ∈ D.X)
    (hhj : B.ty h ≠ j) : #(D.stuck κ T N i j v h []) ≤ 2 * (Fintype.card A * T ^ 2) := by
  have h1 := card_le_mul_card_image (f := fun f => total B κ f i j v h []) (D.stuck κ T N i j v h []) (N * (2 * T)) fun z hz => by
    by_contra! hc
    obtain ⟨f₀, hf₀, h0⟩ := mem_image.mp hz
    refine (mem_filter.mp hf₀).2.2.2.2 ?_
    rw [Multiset.coe_nil, zero_add]
    refine flex_pair (T := T) (S := ({f ∈ D.stuck κ T N i j v h [] | total B κ f i j v h [] = z}).image
      fun f => (tok B f i v, tok B f j h)) (fun p hp => ?_) ?_
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
      obtain ⟨hf, hz⟩ := mem_filter.mp hf
      obtain ⟨-, a1, a2, a3, -⟩ := mem_filter.mp hf
      refine ⟨a1.good i v hv hvi, a1.good j h hh hhj, a1.role hv hvi, a1.role hh hhj, a2, a3, ?_, a1.apart i j hij v hv hvi h hh hhj⟩
      rw [h0, ← hz]
      simp [total]
    · rwa [card_image_of_injective]
      intro f f' he
      exact centre_eq hij (lab_eq hvi (Prod.ext_iff.mp he).1) (lab_eq hhj (Prod.ext_iff.mp he).2)
  have h2 : #((D.stuck κ T N i j v h []).image fun f => total B κ f i j v h []) ≤ Fintype.card A := card_le_univ _
  calc _ ≤ N * (2 * T) * Fintype.card A := h1.trans (Nat.mul_le_mul_left _ h2)
    _ ≤ T * (2 * T) * Fintype.card A := by gcongr
    _ = _ := by ring

/-- **The number of these centres.** -/
theorem card_stuck (hN : N ≤ T) [Fintype A] {i j : Fin 3} {v h : V} (hij : i ≠ j) (hv : v ∈ D.X) (hvi : B.ty v ≠ i) (hh : h ∈ D.X)
    (hhj : B.ty h ≠ j) (l : List V) (hl : ∀ w ∈ l, w ∈ D.X ∧ B.ty w ≠ i) :
    #(D.stuck κ T N i j v h l) ≤ (2 + l.length) * (Fintype.card A * T ^ 2) := by
  induction l with
  | nil => simpa using card_stuck_nil hN hij hv hvi hh hhj
  | cons w l ih =>
    obtain ⟨hw, hwi⟩ := hl w List.mem_cons_self
    have ih := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    let S : Finset Cell := {f ∈ D.stuck κ T N i j v h (w :: l) | f ∉ D.stuck κ T N i j v h l}
    have hS : ∀ f ∈ S, D.Ordinary f ∧ D.Rare κ T (tok B f j h) ∧
        D.Flex κ N ((l : Multiset V) + (v ::ₘ {h})) (total B κ f i j v h (w :: l) - κ (tok B f i w)) ∧
        ¬ D.Flex κ N (w ::ₘ ((l : Multiset V) + (v ::ₘ {h}))) (total B κ f i j v h (w :: l)) := fun f hf => by
      obtain ⟨hf, h1⟩ := mem_filter.mp hf
      obtain ⟨-, a1, a2, a3, a4⟩ := mem_filter.mp hf
      refine ⟨a1, a3, ?_, ?_⟩
      · by_contra h2
        refine h1 (mem_filter.mpr ⟨mem_univ _, a1, a2, a3, ?_⟩)
        convert h2 using 1
        simp only [total, List.map_cons, List.sum_cons]
        rw [add_assoc (κ (tok B f i w)), add_sub_cancel_left]
      · rwa [← Multiset.cons_add]
    have h1 := card_le_mul_card_image (f := fun f => total B κ f i j v h (w :: l)) S (T * T) fun z hz => by
      let S' : Finset Cell := {f ∈ S | total B κ f i j v h (w :: l) = z}
      let U : Finset Cell := {e | e ∈ D.R ∧ D.ρ e = w ∧ D.Flex κ N ((l : Multiset V) + (v ::ₘ {h})) (z - κ e)}
      have h2 : #U ≤ N := by
        by_contra! hc
        obtain ⟨f₀, hf₀, h0⟩ := mem_image.mp hz
        refine (hS f₀ hf₀).2.2.2 ?_
        rw [h0]
        exact flex_cons (fun e he => (mem_filter.mp he).2) hc
      have h3 : S'.image (fun f => tok B f i w) ⊆ U := fun e he => by
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he
        obtain ⟨hf, hz⟩ := mem_filter.mp hf
        obtain ⟨b1, -, b2, -⟩ := hS f hf
        refine mem_filter.mpr ⟨mem_univ _, b1.good i w hw hwi, b1.role hw hwi, ?_⟩
        rwa [← hz]
      have h4 := card_le_mul_card_image (f := fun f => tok B f i w) S' T fun e he => by
        obtain ⟨f₀, hf₀, rfl⟩ := mem_image.mp he
        obtain ⟨hf₀, hz₀⟩ := mem_filter.mp hf₀
        obtain ⟨b1, b2, -⟩ := hS f₀ hf₀
        refine le_trans (card_le_card_of_injOn (t := D.cls κ (D.ρ (tok B f₀ j h)) (κ (tok B f₀ j h))) (fun f => tok B f j h)
          (fun f hf => ?_) fun f hf f' hf' he => ?_) b2.le
        · obtain ⟨hf, h5⟩ := mem_filter.mp hf
          obtain ⟨hf, hz⟩ := mem_filter.mp hf
          obtain ⟨c1, -⟩ := hS f hf
          refine mem_filter.mpr ⟨c1.good j h hh hhj, (c1.role hh hhj).trans (b1.role hh hhj).symm, ?_⟩
          have h6 : ∀ x, tok B f i x = tok B f₀ i x := fun x => by rw [tok, tok, lab_eq hwi h5]
          have h7 := hz.trans hz₀.symm
          simp only [total, h6] at h7
          exact add_left_cancel (add_left_cancel h7)
        · have h5 := (mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm
          exact centre_eq hij (lab_eq hwi h5) (lab_eq hhj he)
      exact h4.trans (Nat.mul_le_mul_left _ ((card_le_card h3).trans (h2.trans hN)))
    have h2 : #(S.image fun f => total B κ f i j v h (w :: l)) ≤ Fintype.card A := card_le_univ _
    have h3 : D.stuck κ T N i j v h (w :: l) ⊆ D.stuck κ T N i j v h l ∪ S := fun f hf => by
      by_cases h4 : f ∈ D.stuck κ T N i j v h l
      · exact mem_union_left _ h4
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, h4⟩)
    calc _ ≤ #(D.stuck κ T N i j v h l) + #S := (card_le_card h3).trans (card_union_le _ _)
      _ ≤ (2 + l.length) * (Fintype.card A * T ^ 2) + T * T * Fintype.card A :=
        Nat.add_le_add ih (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = _ := by rw [List.length_cons]; ring

end Roles

end

end Duplex.Initial
