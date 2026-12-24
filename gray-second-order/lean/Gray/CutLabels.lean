module

public import RS.Basic

/-!
# Local labels and cuts of the cube
-/

@[expose] public section

open RuskeySavage (V flip_apply_self flip_apply_ne flip_flip)
open scoped Classical

namespace Gray3.Reflection

variable {d : ℕ} {i j : Fin d} {L : Type} {A : Fin d → Type}

abbrev Half (i : Fin d) := {v : V d // v i = false}

def base (i : Fin d) (v : V d) : Half i :=
  ⟨Function.update v i false, Function.update_self _ _ _⟩

def put (b : Bool) (u : Half i) : V d := Function.update u.val i b

@[simp] lemma put_self (b : Bool) (u : Half i) : put b u i = b := Function.update_self _ _ _

lemma put_ne (b : Bool) (u : Half i) (h : j ≠ i) : put b u j = u.val j :=
  Function.update_of_ne h _ _

@[simp] lemma put_false (u : Half i) : put false u = u.val := by
  obtain ⟨v,hv⟩ := u
  change Function.update v i false = v
  rw [← hv, Function.update_eq_self]

@[simp] lemma base_put (b : Bool) (u : Half i) : base i (put b u) = u := by
  apply Subtype.ext
  change Function.update (Function.update u.val i b) i false = u.val
  rw [Function.update_idem]
  exact put_false u

@[simp] lemma put_base (i : Fin d) (v : V d) : put (v i) (base i v) = v := by
  change Function.update (Function.update v i false) i (v i) = v
  rw [Function.update_idem, Function.update_eq_self]

def splitCube (i : Fin d) : Bool × Half i ≃ V d where
  toFun p := put p.1 p.2
  invFun v := (v i,base i v)
  left_inv := by rintro ⟨b,u⟩; exact Prod.ext (put_self b u) (base_put b u)
  right_inv v := put_base i v

def toggle (j : Fin d) (u : Half i) := base i (RuskeySavage.flip j u.val)

lemma flip_put (u : Half i) (b : Bool) : RuskeySavage.flip i (put b u) = put (!b) u := by
  unfold RuskeySavage.flip
  rw [put_self]
  exact Function.update_idem _ _ _

lemma flip_put_ne (u : Half i) (b : Bool) (h : j ≠ i) :
    RuskeySavage.flip j (put b u) = put b (toggle j u) := by
  funext k
  by_cases hk : k = i
  · subst k
    rw [flip_apply_ne h.symm,put_self,put_self]
  rw [put_ne _ _ hk]
  change RuskeySavage.flip j (put b u) k = Function.update (RuskeySavage.flip j u.val) i false k
  rw [Function.update_of_ne hk]
  by_cases hkj : k = j
  · subst k
    rw [flip_apply_self,flip_apply_self,put_ne _ _ h]
  · rw [flip_apply_ne hkj,flip_apply_ne hkj,put_ne _ _ hk]

def glue (i : Fin d) (s t : Half i → L) (v : V d) : L :=
  if v i then t (base i v) else s (base i v)

lemma glue_put (s t : Half i → L) (b : Bool) (u : Half i) :
    glue i s t (put b u) = if b then t u else s u := by
  rw [glue, put_self, base_put]

def splitLabels (i : Fin d) (L : Type) :
    (Half i → L) × (Half i → L) ≃ (V d → L) where
  toFun p := glue i p.1 p.2
  invFun σ := (fun u => σ (put false u),fun u => σ (put true u))
  left_inv := by
    rintro ⟨s,t⟩
    exact Prod.ext (funext fun u => glue_put _ _ false u) (funext fun u => glue_put _ _ true u)
  right_inv σ := by
    funext v
    change (if v i then σ (put true (base i v)) else σ (put false (base i v))) = σ v
    split
    · rename_i h
      rw [← h,put_base]
    · rename_i h
      rw [← Bool.eq_false_iff.mpr h,put_base]

variable (pr : ∀ i, L → A i)

def Valid (σ : V d → L) : Prop := ∀ v j, pr j (σ v) = pr j (σ (RuskeySavage.flip j v))

def Internal (i : Fin d) (s : Half i → L) : Prop :=
  ∀ u j, j ≠ i → pr j (s u) = pr j (s (toggle j u))

def boundary (i : Fin d) (s : Half i → L) := fun u => pr i (s u)

lemma valid_glue (s t : Half i → L) : Valid pr (glue i s t) ↔
    Internal pr i s ∧ Internal pr i t ∧ boundary pr i s = boundary pr i t := by
  have h₀ (u : Half i) : glue i s t (put false u) = s u := glue_put _ _ _ _
  have h₁ (u : Half i) : glue i s t (put true u) = t u := glue_put _ _ _ _
  constructor
  · intro h
    refine ⟨fun u j hj => ?_,fun u j hj => ?_, funext fun u => ?_⟩
    · have := h (put false u) j
      rwa [flip_put_ne u _ hj,h₀,h₀] at this
    · have := h (put true u) j
      rwa [flip_put_ne u _ hj,h₁,h₁] at this
    · have := h (put false u) i
      rw [flip_put,h₀,show (!false) = true by rfl,h₁] at this
      exact this
  · rintro ⟨hs,ht,hb⟩ v j
    obtain ⟨⟨b,u⟩,rfl⟩ := (splitCube i).surjective v
    change pr j (glue i s t (put b u)) = pr j (glue i s t (RuskeySavage.flip j (put b u)))
    by_cases hj : j = i
    · subst j
      rw [flip_put]
      cases b
      · simpa only [glue_put, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] using
          (show pr i (s u) = pr i (t u) from congrFun hb u)
      · simpa only [glue_put, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using
          (show pr i (t u) = pr i (s u) from (congrFun hb u).symm)
    · rw [flip_put_ne _ _ hj]
      cases b
      · rw [h₀,h₀]; exact hs _ _ hj
      · rw [h₁,h₁]; exact ht _ _ hj

end Gray3.Reflection
