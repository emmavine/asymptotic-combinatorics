module

public import HamiltonDecompositions.LemmaHComb
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The number of Eulerian circuits

The arcs of `s` go from `t a` to `h a`. The number of cyclic permutations `π` of `s` with `t (π a) = h a` is the
determinant of the Laplacian (the row of the root `r` replaced by the unit vector) times `∏ (deg - 1)!`. The proof is
an induction on the arcs: two consecutive arcs are merged, and the determinant is multilinear in the rows.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv
open HamiltonDecompositions.LH (Cl One)
open scoped Classical

noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def deg (s : Finset E) (t : E → V) (v : V) : ℕ := (s.filter fun a => t a = v).card

def vec (j y : V) : V → ℤ := Pi.single j 1 - Pi.single y 1

def lrow (s : Finset E) (t h : E → V) (j : V) : V → ℤ := ∑ a ∈ s.filter fun a => t a = j, vec j (h a)

def lap (s : Finset E) (t h : E → V) (r : V) : Matrix V V ℤ :=
  Matrix.of fun j => if j = r ∨ deg s t j = 0 then Pi.single j 1 else lrow s t h j

def circ (s : Finset E) (t h : E → V) : Finset (Perm E) :=
  univ.filter fun π => (∀ a ∉ s, π a = a) ∧ (∀ a ∈ s, π a ∈ s ∧ t (π a) = h a) ∧ One s π π

def fac (s : Finset E) (t : E → V) : ℕ := ∏ v, (deg s t v - 1).factorial

theorem mem_circ {s : Finset E} {t h : E → V} {π : Perm E} :
    π ∈ circ s t h ↔ (∀ a ∉ s, π a = a) ∧ (∀ a ∈ s, π a ∈ s ∧ t (π a) = h a) ∧ One s π π := by
  simp [circ]

/-- A stable set of a permutation is also the image of itself. -/
theorem image_of_cl {π : Perm E} {T : Finset E} (hT : Cl π T) : T.image π = T :=
  eq_of_subset_of_card_le (fun _ hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact hT y hy) (card_image_of_injective _ π.injective).ge

/-! ## The contraction of two consecutive arcs -/

section contract

variable {s : Finset E} {a b : E} {π : Perm E}

theorem one_contract (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hfix : ∀ x ∉ s, π x = x)
    (hmap : ∀ x ∈ s, π x ∈ s) (hπa : π a = b) :
    One s π π ↔ One (s.erase a) (swap a b * π) (swap a b * π) := by
  have key : ∀ x, x ≠ a → (swap a b * π) x = if π x = a then b else π x := by
    intro x hx
    rw [Perm.mul_apply]
    split_ifs with h
    · rw [h, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne h]
      intro e
      exact hx (π.injective (e.trans hπa.symm))
  constructor
  · intro hone T' hT' hne hcl _
    have haT : a ∉ T' := fun h => (mem_erase.1 (hT' h)).1 rfl
    set T := if b ∈ T' then insert a T' else T' with hT
    have hsub : T' ⊆ T := by
      rw [hT]; split_ifs
      exacts [subset_insert _ _, Subset.refl _]
    have hTs : T ⊆ s := by
      rw [hT]; split_ifs
      · exact insert_subset ha (hT'.trans (erase_subset _ _))
      · exact hT'.trans (erase_subset _ _)
    have hclT : Cl π T := by
      intro x hx
      by_cases hxa : x = a
      · subst hxa
        rw [hπa]
        rw [hT] at hx ⊢
        split_ifs at hx ⊢ with hbT
        · exact mem_insert_of_mem hbT
        · exact absurd hx haT
      have hxT : x ∈ T' := by
        rw [hT] at hx
        split_ifs at hx
        exacts [(mem_insert.1 hx).resolve_left hxa, hx]
      have h1 := hcl x hxT
      rw [key x hxa] at h1
      split_ifs at h1 with h2
      · rw [h2, hT, if_pos h1]; exact mem_insert_self _ _
      · exact hsub h1
    have e := hone T hTs (hne.mono hsub) hclT hclT
    refine Subset.antisymm hT' fun x hx => ?_
    obtain ⟨hxa, hxs⟩ := mem_erase.1 hx
    rw [← e, hT] at hxs
    split_ifs at hxs
    exacts [(mem_insert.1 hxs).resolve_left hxa, hxs]
  · intro hone T hTs hne hcl _
    have hcl' : Cl (swap a b * π) (T.erase a) := by
      intro x hx
      obtain ⟨hxa, hxT⟩ := mem_erase.1 hx
      rw [key x hxa]
      split_ifs with h
      · have haT : a ∈ T := h ▸ hcl x hxT
        have := hcl a haT
        rw [hπa] at this
        exact mem_erase.2 ⟨hab.symm, this⟩
      · exact mem_erase.2 ⟨h, hcl x hxT⟩
    have hne' : (T.erase a).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      by_cases hxa : x = a
      · subst hxa
        have := hcl x hx
        rw [hπa] at this
        exact ⟨b, mem_erase.2 ⟨hab.symm, this⟩⟩
      · exact ⟨x, mem_erase.2 ⟨hxa, hx⟩⟩
    have e := hone (T.erase a) (erase_subset_erase _ hTs) hne' hcl' hcl'
    have hbT : b ∈ T := by
      have : b ∈ T.erase a := by rw [e]; exact mem_erase.2 ⟨hab.symm, hb⟩
      exact (mem_erase.1 this).2
    have haT : a ∈ T := by
      rw [← image_of_cl hcl] at hbT
      obtain ⟨y, hy, e'⟩ := mem_image.1 hbT
      rwa [π.injective (e'.trans hπa.symm)] at hy
    rw [← insert_erase haT, e, insert_erase ha]

variable {t h : E → V}

theorem card_fiber (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (htb : t b = h a) :
    ((circ s t h).filter fun π => π a = b).card = (circ (s.erase a) (Function.update t b (t a)) h).card := by
  have htl : ∀ x, x ≠ b → Function.update t b (t a) x = t x := fun x hx => Function.update_of_ne hx _ _
  have htlb : Function.update t b (t a) b = t a := Function.update_self _ _ _
  refine card_bij' (fun π _ => swap a b * π) (fun π _ => swap a b * π) (fun π hπ => ?_) (fun π hπ => ?_)
    (fun π _ => by rw [← mul_assoc, swap_mul_self, one_mul])
    (fun π _ => by rw [← mul_assoc, swap_mul_self, one_mul])
  · obtain ⟨hπ, hπa⟩ := mem_filter.1 hπ
    obtain ⟨hfix, hmap, hone⟩ := mem_circ.1 hπ
    have hmap' : ∀ x ∈ s, π x ∈ s := fun x hx => (hmap x hx).1
    have key : ∀ x, x ≠ a → (swap a b * π) x = if π x = a then b else π x := by
      intro x hx
      rw [Perm.mul_apply]
      split_ifs with h
      · rw [h, swap_apply_left]
      · rw [swap_apply_of_ne_of_ne h]
        intro e
        exact hx (π.injective (e.trans hπa.symm))
    refine mem_circ.2 ⟨fun x hx => ?_, fun x hx => ?_, (one_contract ha hb hab hfix hmap' hπa).1 hone⟩
    · by_cases hxa : x = a
      · subst hxa; rw [Perm.mul_apply, hπa, swap_apply_right]
      have hxs : x ∉ s := fun h => hx (mem_erase.2 ⟨hxa, h⟩)
      rw [key x hxa, hfix x hxs, if_neg hxa]
    · obtain ⟨hxa, hxs⟩ := mem_erase.1 hx
      rw [key x hxa]
      split_ifs with h1
      · refine ⟨mem_erase.2 ⟨hab.symm, hb⟩, ?_⟩
        rw [htlb, ← h1]; exact (hmap x hxs).2
      · refine ⟨mem_erase.2 ⟨h1, hmap' x hxs⟩, ?_⟩
        rw [htl, (hmap x hxs).2]
        intro e
        exact hxa (π.injective (e.trans hπa.symm))
  · obtain ⟨hfix, hmap, hone⟩ := mem_circ.1 hπ
    have hπa : π a = a := hfix a (notMem_erase _ _)
    set ρ := swap a b * π with hρ
    have hρa : ρ a = b := by rw [hρ, Perm.mul_apply, hπa, swap_apply_left]
    have hπρ : swap a b * ρ = π := by rw [hρ, ← mul_assoc, swap_mul_self, one_mul]
    have hne : ∀ x, x ≠ a → π x ≠ a := fun x hx e => hx (π.injective (e.trans hπa.symm))
    have key : ∀ x, x ≠ a → ρ x = if π x = b then a else π x := by
      intro x hx
      rw [hρ, Perm.mul_apply]
      split_ifs with h
      · rw [h, swap_apply_right]
      · rw [swap_apply_of_ne_of_ne (hne x hx) h]
    have hfixρ : ∀ x ∉ s, ρ x = x := by
      intro x hx
      have hxa : x ≠ a := fun e => hx (e ▸ ha)
      have h1 : π x = x := hfix x fun h => hx (mem_erase.1 h).2
      rw [key x hxa, h1, if_neg (fun e => hx (by rw [e]; exact hb))]
    have hmapρ : ∀ x ∈ s, ρ x ∈ s := by
      intro x hx
      by_cases hxa : x = a
      · rw [hxa, hρa]; exact hb
      rw [key x hxa]
      split_ifs
      exacts [ha, (mem_erase.1 (hmap x (mem_erase.2 ⟨hxa, hx⟩)).1).2]
    refine mem_filter.2 ⟨mem_circ.2 ⟨hfixρ, fun x hx => ⟨hmapρ x hx, ?_⟩,
      (one_contract ha hb hab hfixρ hmapρ hρa).2 (by rwa [hπρ])⟩, hρa⟩
    by_cases hxa : x = a
    · rw [hxa, hρa, htb]
    have h2 := (hmap x (mem_erase.2 ⟨hxa, hx⟩)).2
    rw [key x hxa]
    split_ifs with h1
    · rw [← h2, h1, htlb]
    · rw [← h2, htl _ h1]

end contract

/-! ## The determinant -/

section det

variable {s : Finset E} {t h : E → V} {r : V} {a b : E}

theorem deg_contract (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (htb : t b = h a) (v : V) :
    deg (s.erase a) (Function.update t b (t a)) v = deg s t v - (if v = h a then 1 else 0) := by
  have e1 : ∀ (u : Finset E) (f : E → V), deg u f v = ∑ x ∈ u, if f x = v then 1 else 0 :=
    fun u f => card_filter _ _
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  have h2 : ∑ x ∈ (s.erase a).erase b, (if Function.update t b (t a) x = v then 1 else 0)
      = ∑ x ∈ (s.erase a).erase b, if t x = v then 1 else 0 :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.1 hx).1]
  have h3 : deg (s.erase a) (Function.update t b (t a)) v + (if v = h a then 1 else 0) = deg s t v := by
    rw [e1, e1, ← add_sum_erase s _ ha, ← add_sum_erase _ _ hb', ← add_sum_erase _ (fun x => if t x = v then 1 else 0) hb',
      h2, Function.update_self, htb]
    have : (if v = h a then 1 else 0) = if h a = v then (1 : ℕ) else 0 := by simp only [eq_comm]
    rw [this]; ring
  omega

theorem lrow_contract (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (htb : t b = h a) (v : V) :
    lrow (s.erase a) (Function.update t b (t a)) h v = lrow s t h v
      - (if t a = v then vec v (h a) else 0) - (if h a = v then vec v (h b) else 0)
      + (if t a = v then vec v (h b) else 0) := by
  have e1 : ∀ (u : Finset E) (f : E → V), lrow u f h v = ∑ x ∈ u, if f x = v then vec v (h x) else 0 :=
    fun u f => sum_filter _ _
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  have h2 : ∑ x ∈ (s.erase a).erase b, (if Function.update t b (t a) x = v then vec v (h x) else 0)
      = ∑ x ∈ (s.erase a).erase b, if t x = v then vec v (h x) else 0 :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.1 hx).1]
  rw [e1, e1, ← add_sum_erase s _ ha, ← add_sum_erase _ _ hb',
    ← add_sum_erase _ (fun x => if t x = v then vec v (h x) else 0) hb', h2, Function.update_self, htb]
  abel

theorem det_two (M : Matrix V V ℤ) {x j : V} (hxj : x ≠ j) (u w : V → ℤ) :
    ((M.updateRow x (M x + u)).updateRow j (M j - u)).det = M.det
      + (((M.updateRow x u).updateRow j (M j)).det - ((M.updateRow x (M x)).updateRow j u).det
        - ((M.updateRow x u).updateRow j u).det) := by
  have hsub : ∀ (N : Matrix V V ℤ) (p q : V → ℤ),
      (N.updateRow j (p - q)).det = (N.updateRow j p).det - (N.updateRow j q).det := by
    intro N p q
    have := Matrix.det_updateRow_add N j (p - q) q
    rw [sub_add_cancel] at this
    omega
  have hadd : ∀ p : V → ℤ, ((M.updateRow x (M x + u)).updateRow j p).det
      = ((M.updateRow x (M x)).updateRow j p).det + ((M.updateRow x u).updateRow j p).det := by
    intro p
    rw [Matrix.updateRow_comm _ hxj, Matrix.det_updateRow_add, Matrix.updateRow_comm _ hxj.symm,
      Matrix.updateRow_comm _ hxj.symm]
  have h0 : (M.updateRow x (M x)).updateRow j (M j) = M := by
    rw [Matrix.updateRow_eq_self, Matrix.updateRow_eq_self]
  rw [hsub, hadd, hadd, h0]
  ring

/-- The determinant does not see the merged vertex of degree one. -/
theorem det_one (M : Matrix V V ℤ) {x j y : V} (hxj : x ≠ j) (hyj : y ≠ j)
    (hMj : M j = vec j y) (hcol : ∀ i, i ≠ j → i ≠ x → M i j = 0) (c : ℤ) (hx : M x j = c)
    (N : Matrix V V ℤ) (hNj : N j = Pi.single j 1) (hNx : N x = M x - c • vec j y)
    (hN : ∀ i, i ≠ j → i ≠ x → N i = M i) : N.det = M.det := by
  -- add the column `j` to the column `y`
  set T : Matrix V V ℤ := Matrix.transvection j y 1 with hT
  have hdet : (M * T).det = M.det := by
    rw [Matrix.det_mul, hT, Matrix.det_transvection_of_ne j y hyj.symm, mul_one]
  have hcolT : ∀ i l, (M * T) i l = M i l + if l = y then M i j else 0 := by
    intro i l
    split_ifs with hl
    · subst hl; rw [hT, Matrix.mul_transvection_apply_same, one_mul]
    · rw [hT, Matrix.mul_transvection_apply_of_ne _ _ _ _ hl, add_zero]
  have rowj : (M * T) j = N j := by
    funext l
    rw [hcolT, hMj, hNj]
    simp only [vec, Pi.sub_apply]
    by_cases h1 : l = y
    · subst h1; simp [hyj, hyj.symm]
    · simp [h1]
  have rowo : ∀ i, i ≠ j → i ≠ x → (M * T) i = N i := by
    intro i h1 h2
    funext l
    rw [hcolT, hcol i h1 h2, hN i h1 h2]; simp
  have rowx : (M * T) x = N x + c • (M * T) j := by
    funext l
    rw [Pi.add_apply, Pi.smul_apply, rowj, hcolT, hNx, hNj, hx]
    simp only [vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : l = y
    · subst h1; simp [hyj]
    · simp [h1]
  have : M * T = N.updateRow x (N x + c • N j) := by
    apply Matrix.ext
    intro i l
    rw [Matrix.updateRow_apply]
    split_ifs with hi
    · rw [hi]
      have := congrFun rowx l
      rw [rowj] at this
      exact this
    by_cases hij : i = j
    · rw [hij]; exact congrFun rowj l
    · exact congrFun (rowo i hij hi) l
  rw [← hdet, this, Matrix.det_updateRow_add_smul_self _ hxj]

end det

/-! ## The theorem -/

theorem lap_row {s : Finset E} {t h : E → V} {r v : V} (hv : v ≠ r) (hd : deg s t v ≠ 0) :
    lap s t h r v = lrow s t h v := by
  show (if v = r ∨ deg s t v = 0 then Pi.single v 1 else lrow s t h v) = _
  rw [if_neg (not_or.2 ⟨hv, hd⟩)]

theorem lap_unit {s : Finset E} {t h : E → V} {r v : V} (hv : v = r ∨ deg s t v = 0) :
    lap s t h r v = Pi.single v 1 := by
  show (if v = r ∨ deg s t v = 0 then Pi.single v 1 else lrow s t h v) = _
  rw [if_pos hv]

/-- All the arcs are loops at one vertex. -/
theorem card_loops (s : Finset E) (hs : s.Nonempty) :
    (univ.filter fun π : Perm E => (∀ a ∉ s, π a = a) ∧ (∀ a ∈ s, π a ∈ s) ∧ One s π π).card
      = (s.card - 1).factorial := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨a, ha⟩ := hs
    set t : E → Unit := fun _ => () with ht
    have hcirc : ∀ u : Finset E, (univ.filter fun π : Perm E => (∀ a ∉ u, π a = a) ∧ (∀ a ∈ u, π a ∈ u) ∧ One u π π)
        = circ u t t := by
      intro u
      ext π
      rw [mem_circ, mem_filter]
      simp [ht]
    by_cases h1 : n = 1
    · obtain ⟨b, hb⟩ := card_eq_one.1 (hn.trans h1)
      have hab : a = b := by rw [hb] at ha; exact mem_singleton.1 ha
      have : (univ.filter fun π : Perm E => (∀ a ∉ s, π a = a) ∧ (∀ a ∈ s, π a ∈ s) ∧ One s π π) = {1} := by
        ext π
        rw [mem_filter, mem_singleton, hb]
        constructor
        · rintro ⟨_, hfix, hmap, _⟩
          ext x
          by_cases hx : x = b
          · rw [hx]; exact mem_singleton.1 (hmap b (mem_singleton_self b))
          · exact hfix x (fun h => hx (mem_singleton.1 h))
        · rintro rfl
          refine ⟨mem_univ _, fun _ _ => rfl, fun x hx => hx, fun T hT hne _ _ => ?_⟩
          exact (subset_singleton_iff.1 hT).resolve_left hne.ne_empty
      rw [this, card_singleton, h1]; rfl
    have hn2 : 2 ≤ n := by have := card_pos.2 ⟨a, ha⟩; omega
    rw [hcirc]
    have hsum : (circ s t t).card = ∑ b ∈ s.erase a, ((circ s t t).filter fun π => π a = b).card := by
      refine card_eq_sum_card_fiberwise fun π hπ => ?_
      obtain ⟨hfix, hmap, hone⟩ := mem_circ.1 hπ
      refine mem_erase.2 ⟨fun e => ?_, (hmap a ha).1⟩
      have h2 := hone {a} (by simpa using ha) (singleton_nonempty _) (fun x hx => by
        rw [mem_singleton] at hx ⊢; rw [hx, e]) (fun x hx => by rw [mem_singleton] at hx ⊢; rw [hx, e])
      rw [← h2, card_singleton] at hn
      exact h1 hn.symm
    have hfib : ∀ b ∈ s.erase a, ((circ s t t).filter fun π => π a = b).card = (n - 1 - 1).factorial := by
      intro b hb
      obtain ⟨hba, hbs⟩ := mem_erase.1 hb
      rw [card_fiber ha hbs hba.symm rfl]
      have hc : (s.erase a).card = n - 1 := by rw [card_erase_of_mem ha, hn]
      rw [show Function.update t b (t a) = t from funext fun _ => rfl, ← hcirc]
      exact ih (n - 1) (by omega) _ ⟨b, hb⟩ hc
    rw [hsum, sum_congr rfl hfib, sum_const, card_erase_of_mem ha, hn, smul_eq_mul]
    rw [show n - 1 = (n - 1 - 1) + 1 by omega, Nat.add_sub_cancel, Nat.factorial_succ]

theorem card_circ (r : V) (s : Finset E) (t h : E → V) (hbal : ∀ v, deg s t v = deg s h v) (hr : 0 < deg s t r) :
    ((circ s t h).card : ℤ) = (lap s t h r).det * fac s t := by
  induction hn : s.card using Nat.strong_induction_on generalizing s t h with
  | _ n ih =>
    by_cases hbase : ∀ v, v ≠ r → deg s t v = 0
    · have htr : ∀ a ∈ s, t a = r := by
        intro a ha
        by_contra hne
        have := hbase _ hne
        unfold deg at this
        rw [card_eq_zero, filter_eq_empty_iff] at this
        exact this ha rfl
      have hhr : ∀ a ∈ s, h a = r := by
        intro a ha
        by_contra hne
        have := hbase _ hne
        rw [hbal] at this
        unfold deg at this
        rw [card_eq_zero, filter_eq_empty_iff] at this
        exact this ha rfl
      have hsne : s.Nonempty := by
        obtain ⟨x, hx⟩ := card_pos.1 hr
        exact ⟨x, (mem_filter.1 hx).1⟩
      have h1 : circ s t h = univ.filter fun π : Perm E => (∀ a ∉ s, π a = a) ∧ (∀ a ∈ s, π a ∈ s) ∧ One s π π := by
        ext π
        rw [mem_circ, mem_filter]
        simp only [mem_univ, true_and]
        refine and_congr_right' (and_congr_left' (forall₂_congr fun a ha => and_iff_left_of_imp fun hm => ?_))
        rw [htr _ hm, hhr a ha]
      have h2 : lap s t h r = 1 := by
        funext v
        rw [lap_unit (by by_cases hv : v = r; exacts [Or.inl hv, Or.inr (hbase v hv)])]
        funext w
        rw [Matrix.one_apply, Pi.single_apply]
        simp only [eq_comm]
      have h3 : fac s t = (s.card - 1).factorial := by
        unfold fac
        rw [prod_eq_single r]
        · unfold deg
          rw [filter_true_of_mem htr]
        · intro v _ hv; rw [hbase v hv]; rfl
        · exact fun h => absurd (mem_univ _) h
      rw [h1, h2, h3, Matrix.det_one, one_mul, card_loops s hsne]
    push Not at hbase
    obtain ⟨j, hjr, hdj⟩ := hbase
    obtain ⟨a, haf⟩ := card_pos.1 (show 0 < deg s h j by rw [← hbal]; omega)
    obtain ⟨ha, haj⟩ := mem_filter.1 haf
    set B := (s.filter fun b => t b = j).erase a with hB
    have hBmem : ∀ b, b ∈ B ↔ b ≠ a ∧ b ∈ s ∧ t b = j := by
      intro b; rw [hB, mem_erase, mem_filter]
    have hnot : s ≠ {a} := by
      intro e
      obtain ⟨x, hx⟩ := card_pos.1 hr
      obtain ⟨hx, hxr⟩ := mem_filter.1 hx
      obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hdj)
      obtain ⟨hy, hyj⟩ := mem_filter.1 hy
      rw [e, mem_singleton] at hx hy
      rw [hx, ← hy, hyj] at hxr
      exact hjr hxr
    have hsum : (circ s t h).card = ∑ b ∈ B, ((circ s t h).filter fun π => π a = b).card := by
      refine card_eq_sum_card_fiberwise fun π hπ => ?_
      obtain ⟨hfix, hmap, hone⟩ := mem_circ.1 hπ
      refine (hBmem _).2 ⟨fun e => hnot ?_, (hmap a ha).1, (hmap a ha).2.trans haj⟩
      exact (hone {a} (by simpa using ha) (singleton_nonempty _) (fun x hx => by
        rw [mem_singleton] at hx ⊢; rw [hx, e]) (fun x hx => by rw [mem_singleton] at hx ⊢; rw [hx, e])).symm
    -- the induction hypothesis
    have hfib : ∀ b ∈ B, (((circ s t h).filter fun π => π a = b).card : ℤ)
        = (lap (s.erase a) (Function.update t b (t a)) h r).det * fac (s.erase a) (Function.update t b (t a)) := by
      intro b hb
      obtain ⟨hba, hbs, htb⟩ := (hBmem b).1 hb
      have htb' : t b = h a := htb.trans haj.symm
      rw [card_fiber ha hbs hba.symm htb']
      refine ih (s.erase a).card (hn ▸ card_erase_lt_of_mem ha) _ _ _ (fun v => ?_) ?_ rfl
      · rw [deg_contract ha hbs hba.symm htb']
        have : deg (s.erase a) h v = deg s h v - (if v = h a then 1 else 0) := by
          unfold deg
          rw [filter_erase]
          split_ifs with hv
          · rw [card_erase_of_mem (mem_filter.2 ⟨ha, hv.symm⟩)]
          · rw [Finset.erase_eq_of_notMem (fun m => hv (mem_filter.1 m).2.symm), Nat.sub_zero]
        rw [this, hbal]
      · rw [deg_contract ha hbs hba.symm htb', haj, if_neg hjr.symm]; exact hr
    have hfac : ∀ b ∈ B, fac (s.erase a) (Function.update t b (t a))
        = ∏ v, (deg s t v - (if v = j then 1 else 0) - 1).factorial := by
      intro b hb
      obtain ⟨hba, hbs, htb⟩ := (hBmem b).1 hb
      refine prod_congr rfl fun v _ => ?_
      rw [deg_contract ha hbs hba.symm (htb.trans haj.symm), haj]
    set P := ∏ v, (deg s t v - (if v = j then 1 else 0) - 1).factorial with hP
    have hfac0 : fac s t = (if deg s t j = 1 then 1 else deg s t j - 1) * P := by
      unfold fac
      rw [hP, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ
        (fun v => (deg s t v - (if v = j then 1 else 0) - 1).factorial) (mem_univ j)]
      have : ∏ v ∈ univ.erase j, (deg s t v - (if v = j then 1 else 0) - 1).factorial
          = ∏ v ∈ univ.erase j, (deg s t v - 1).factorial :=
        prod_congr rfl fun v hv => by rw [if_neg (mem_erase.1 hv).1, Nat.sub_zero]
      rw [this, if_pos rfl, ← mul_assoc]
      congr 1
      split_ifs with h1
      · rw [h1]; rfl
      · obtain ⟨d, hd⟩ : ∃ d, deg s t j = d + 2 := ⟨deg s t j - 2, by omega⟩
        rw [hd, show d + 2 - 1 = d + 1 by omega, show d + 1 - 1 = d by omega, Nat.factorial_succ]
    rw [hsum, Nat.cast_sum, sum_congr rfl hfib, sum_congr rfl fun b hb => by rw [hfac b hb], ← sum_mul, hfac0]
    push_cast [Nat.cast_mul]
    rw [← mul_assoc]
    congr 1
    rw [mul_comm ((lap s t h r).det)]
    set D := (lap s t h r).det with hD
    rw [mul_comm _ D]
    have hmemj : t a = j → a ∈ s.filter fun b => t b = j := fun e => mem_filter.2 ⟨ha, e⟩
    have hBa : t a ≠ j → B = s.filter fun b => t b = j := fun e =>
      Finset.erase_eq_of_notMem fun m => e (mem_filter.1 m).2
    have hdegx : deg s t (t a) ≠ 0 := by
      intro e
      unfold deg at e
      rw [card_eq_zero, filter_eq_empty_iff] at e
      exact e ha rfl
    -- the rows of the contracted arcs
    have hrows : ∀ b ∈ B, ∀ v, v ≠ r → deg (s.erase a) (Function.update t b (t a)) v ≠ 0 →
        lap (s.erase a) (Function.update t b (t a)) h r v = lrow s t h v
          - (if t a = v then vec v (h a) else 0) - (if h a = v then vec v (h b) else 0)
          + (if t a = v then vec v (h b) else 0) := by
      intro b hb v hv hd
      obtain ⟨hba, hbs, htb⟩ := (hBmem b).1 hb
      rw [lap_row hv hd, lrow_contract ha hbs hba.symm (htb.trans haj.symm)]
    have hdeg' : ∀ b ∈ B, ∀ v, deg (s.erase a) (Function.update t b (t a)) v = deg s t v - (if v = j then 1 else 0) := by
      intro b hb v
      obtain ⟨hba, hbs, htb⟩ := (hBmem b).1 hb
      rw [deg_contract ha hbs hba.symm (htb.trans haj.symm), haj]
    have hsame : ∀ b ∈ B, ∀ v, v ≠ j → v ≠ t a →
        lap (s.erase a) (Function.update t b (t a)) h r v = lap s t h r v := by
      intro b hb v hvj hvx
      have e := hdeg' b hb v
      rw [if_neg hvj, Nat.sub_zero] at e
      by_cases hu : v = r ∨ deg s t v = 0
      · rw [lap_unit (by rwa [e]), lap_unit hu]
      · rw [not_or] at hu
        rw [hrows b hb v hu.1 (by omega), lap_row hu.1 hu.2]
        simp [hvx.symm, haj.trans_ne hvj.symm]
    by_cases h1 : deg s t j = 1
    · rw [if_pos h1, mul_one]
      by_cases hx : t a = j
      · have : B = ∅ := by
          rw [hB]
          obtain ⟨c, hc⟩ := card_eq_one.1 h1
          have : a = c := by
            have := hmemj hx
            rw [hc] at this
            exact mem_singleton.1 this
          rw [hc, this, erase_singleton]
        rw [this, sum_empty, hD]
        symm
        refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
        rw [lap_row hjr hdj]
        have : (s.filter fun b => t b = j) = {a} := by
          obtain ⟨c, hc⟩ := card_eq_one.1 h1
          have h2 := hmemj hx
          rw [hc, mem_singleton] at h2
          rw [hc, h2]
        unfold lrow
        rw [this, sum_singleton, haj, vec, sub_self]; rfl
      obtain ⟨b, hb⟩ := card_eq_one.1 (show B.card = 1 by rw [hBa hx]; exact h1)
      have hbB : b ∈ B := by rw [hb]; exact mem_singleton_self _
      obtain ⟨hba, hbs, htb⟩ := (hBmem b).1 hbB
      have hfil : (s.filter fun c => t c = j) = {b} := by rw [← hBa hx, hb]
      have hbj : h b ≠ j := by
        intro e
        have hb' : b ∈ s.filter fun c => h c = j := mem_filter.2 ⟨hbs, e⟩
        have : (s.filter fun c => h c = j).card ≤ 1 := by
          have := hbal j; unfold deg at this h1; omega
        exact hba (card_le_one.1 this b hb' a haf)
      rw [hb, sum_singleton, hD]
      have hrowj : lap s t h r j = vec j (h b) := by
        rw [lap_row hjr hdj]
        unfold lrow
        rw [hfil, sum_singleton]
      have hcol : ∀ i, i ≠ j → i ≠ t a → lap s t h r i j = 0 := by
        intro i hij hix
        by_cases hu : i = r ∨ deg s t i = 0
        · rw [lap_unit hu, Pi.single_apply, if_neg hij.symm]
        rw [not_or] at hu
        rw [lap_row hu.1 hu.2]
        unfold lrow
        rw [Finset.sum_apply]
        refine sum_eq_zero fun c hc => ?_
        obtain ⟨hcs, hci⟩ := mem_filter.1 hc
        have hcj : h c ≠ j := by
          intro e
          have : (s.filter fun c => h c = j).card ≤ 1 := by
            have := hbal j; unfold deg at this h1; omega
          have e' := card_le_one.1 this c (mem_filter.2 ⟨hcs, e⟩) a haf
          rw [e'] at hci
          exact hix hci.symm
        simp [vec, Pi.single_apply, hij.symm, hcj.symm]
      have hNj : lap (s.erase a) (Function.update t b (t a)) h r j = Pi.single j 1 :=
        lap_unit (Or.inr (by rw [hdeg' b hbB, if_pos rfl, h1]))
      refine det_one (lap s t h r) hx hbj hrowj hcol (lap s t h r (t a) j) rfl _ hNj ?_
        fun i hij hix => hsame b hbB i hij hix
      by_cases hxr : t a = r
      · have h0 : lap s t h r (t a) j = 0 := by
          rw [lap_unit (Or.inl hxr), Pi.single_apply, if_neg (fun e => hx e.symm)]
        rw [h0, zero_smul, sub_zero, lap_unit (Or.inl hxr), lap_unit (Or.inl hxr)]
      have e := hdeg' b hbB (t a)
      rw [if_neg hx, Nat.sub_zero] at e
      have h0 : lap s t h r (t a) j = -1 := by
        rw [lap_row hxr hdegx]
        unfold lrow
        rw [Finset.sum_apply, sum_eq_single a]
        · simp [vec, haj, Pi.single_apply, Ne.symm hx]
        · intro c hc hca
          have hcj : h c ≠ j := by
            intro e'
            have : (s.filter fun c => h c = j).card ≤ 1 := by
              have := hbal j; unfold deg at this h1; omega
            exact hca (card_le_one.1 this c (mem_filter.2 ⟨(mem_filter.1 hc).1, e'⟩) a haf)
          simp [vec, Pi.single_apply, hcj.symm, Ne.symm hx]
        · exact fun hna => absurd (mem_filter.2 (⟨ha, rfl⟩ : a ∈ s ∧ t a = t a)) hna
      rw [h0, hrows b hbB (t a) hxr (by rw [e]; exact hdegx), if_pos rfl, if_neg (haj.trans_ne (Ne.symm hx)),
        lap_row hxr hdegx, haj, neg_one_smul, sub_neg_eq_add, sub_zero]
      funext l
      simp only [vec, Pi.add_apply, Pi.sub_apply, ite_true]
      ring
    · rw [if_neg h1]
      have hd2 : 2 ≤ deg s t j := by omega
      have hrj : lap s t h r j = lrow s t h j := lap_row hjr hdj
      have hd' : ∀ b ∈ B, deg (s.erase a) (Function.update t b (t a)) j ≠ 0 := by
        intro b hb
        rw [hdeg' b hb, if_pos rfl]; omega
      by_cases hx : t a = j
      · have hBc : B.card = deg s t j - 1 := by rw [hB, card_erase_of_mem (hmemj hx)]; rfl
        have : ∀ b ∈ B, (lap (s.erase a) (Function.update t b (t a)) h r).det = D := by
          intro b hb
          rw [hD]
          congr 1
          funext v
          by_cases hvj : v = j
          · rw [hvj, hrows b hb j hjr (hd' b hb), hrj]
            funext l
            simp [hx, haj, vec]
          · exact hsame b hb v hvj (hx ▸ hvj)
        rw [sum_congr rfl this, sum_const, hBc, nsmul_eq_mul, mul_comm]
      have hBc : B.card = deg s t j := by rw [hBa hx]; rfl
      have hsumv : ∑ b ∈ B, vec j (h b) = lrow s t h j := by rw [hBa hx]; rfl
      have hnew : ∀ b ∈ B, lap (s.erase a) (Function.update t b (t a)) h r j = lrow s t h j - vec j (h b) := by
        intro b hb
        rw [hrows b hb j hjr (hd' b hb)]
        simp [hx, haj]
      have hlin : ∀ (N : Matrix V V ℤ) (x : V), ∑ b ∈ B, (N.updateRow x (vec j (h b))).det
          = (N.updateRow x (lrow s t h j)).det := by
        intro N x
        rw [← hsumv]
        exact (map_sum (Matrix.detRowAlternating.toMultilinearMap.toLinearMap N x) (fun b => vec j (h b)) B).symm
      by_cases hxr : t a = r
      · have : ∀ b ∈ B, (lap (s.erase a) (Function.update t b (t a)) h r).det
            = D - ((lap s t h r).updateRow j (vec j (h b))).det := by
          intro b hb
          have hm : lap (s.erase a) (Function.update t b (t a)) h r
              = (lap s t h r).updateRow j (lrow s t h j - vec j (h b)) := by
            apply Matrix.ext
            intro v l
            rw [Matrix.updateRow_apply]
            split_ifs with hvj
            · rw [hvj]; exact congrFun (hnew b hb) l
            by_cases hvx : v = t a
            · exact congrFun ((lap_unit (Or.inl (hvx.trans hxr))).trans (lap_unit (Or.inl (hvx.trans hxr))).symm) l
            · exact congrFun (hsame b hb v hvj hvx) l
          have hs := Matrix.det_updateRow_add (lap s t h r) j (lrow s t h j - vec j (h b)) (vec j (h b))
          rw [sub_add_cancel, ← hrj, Matrix.updateRow_eq_self, ← hD] at hs
          rw [hm, hrj] at *
          omega
        rw [sum_congr rfl this, sum_sub_distrib, sum_const, hBc, hlin, ← hrj, Matrix.updateRow_eq_self, ← hD,
          nsmul_eq_mul, Nat.cast_sub (by omega)]
        push_cast; ring
      have hrx : lap s t h r (t a) = lrow s t h (t a) := lap_row hxr hdegx
      set L := lap s t h r with hL
      have : ∀ b ∈ B, (lap (s.erase a) (Function.update t b (t a)) h r).det = D
          + (((L.updateRow (t a) (vec j (h b))).updateRow j (L j)).det
            - ((L.updateRow (t a) (L (t a))).updateRow j (vec j (h b))).det
            - ((L.updateRow (t a) (vec j (h b))).updateRow j (vec j (h b))).det) := by
        intro b hb
        have e := hdeg' b hb (t a)
        rw [if_neg hx, Nat.sub_zero] at e
        have hm : lap (s.erase a) (Function.update t b (t a)) h r
            = (L.updateRow (t a) (L (t a) + vec j (h b))).updateRow j (L j - vec j (h b)) := by
          apply Matrix.ext
          intro v l
          rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
          split_ifs with hvj hvx
          · rw [hvj]; exact congrFun ((hnew b hb).trans (by rw [hrj])) l
          · have hz : ¬h a = t a := haj.trans_ne (Ne.symm hx)
            have row : lap (s.erase a) (Function.update t b (t a)) h r (t a) = L (t a) + vec j (h b) := by
              rw [hrows b hb (t a) hxr (by rw [e]; exact hdegx), hrx]
              funext l
              simp only [if_pos rfl, if_neg hz, haj, vec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
                ite_true, if_neg (Ne.symm hx)]
              ring
            rw [hvx]; exact congrFun row l
          · exact congrFun (hsame b hb v hvj hvx) l
        rw [hm, det_two L hx _ (L j), ← hD]
      have zero : ∀ b ∈ B, ((L.updateRow (t a) (vec j (h b))).updateRow j (vec j (h b))).det = 0 := by
        intro b _
        refine Matrix.det_zero_of_row_eq hx ?_
        rw [Matrix.updateRow_ne hx, Matrix.updateRow_self, Matrix.updateRow_self]
      have s1 : ∑ b ∈ B, ((L.updateRow (t a) (vec j (h b))).updateRow j (L j)).det = 0 := by
        have e : ∀ b ∈ B, ((L.updateRow (t a) (vec j (h b))).updateRow j (L j)).det
            = ((L.updateRow j (L j)).updateRow (t a) (vec j (h b))).det := fun b _ => by
          rw [Matrix.updateRow_comm _ hx]
        rw [sum_congr rfl e, hlin, Matrix.updateRow_eq_self, ← hrj]
        refine Matrix.det_zero_of_row_eq hx ?_
        rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hx)]
      have s2 : ∑ b ∈ B, ((L.updateRow (t a) (L (t a))).updateRow j (vec j (h b))).det = D := by
        rw [hlin, ← hrj, Matrix.updateRow_eq_self, Matrix.updateRow_eq_self, hD]
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_congr rfl zero, s1, s2,
        sum_const, sum_const_zero, sub_zero, zero_sub, hBc, nsmul_eq_mul, Nat.cast_sub (by omega)]
      push_cast; ring

end

end HamiltonDecompositions.Row
