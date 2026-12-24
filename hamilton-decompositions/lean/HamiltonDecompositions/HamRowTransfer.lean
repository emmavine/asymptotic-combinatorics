module

public import HamiltonDecompositions.HamRowMain
public import HamiltonDecompositions.HamSwitch

/-!
# The combinatorial transfer

The row of cells `S j` (the half-edges of colour `j`) is compared with the colour-preserving matchings of all the
half-edges. The vertices with one colour are contracted, and the rest is counted by `card_orient`.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv MeasureTheory Complex
open HamiltonDecompositions.LH (inv_of_mem ne_of_mem)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn)
open TwoFactorizations.Cell (halfs mem_halfs Two Fl mem_Fl)
open scoped Classical Real

noncomputable section

variable {N d : ℕ}

/-- The half-edges of the colour `j` at the vertices of `W`. -/
def Sc (a : Fin N → Fin (d + 1) → ℕ) (j : Fin (d + 1)) (W : Finset (Fin N)) : Finset (Fin N × Fin 2) :=
  (halfs fun v => a v j).filter fun x => x.1 ∈ W

/-- The graph of a tuple of matchings. -/
def Gr (r : Fin (d + 1) → Perm (Fin N × Fin 2)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ j, ∃ ε, (r j (u, ε)).1 = v

def Rset (a : Fin N → Fin (d + 1) → ℕ) : Finset (Fin (d + 1) → Perm (Fin N × Fin 2)) :=
  Fintype.piFinset fun j => mOn (Sc a j univ)

def Xc (a : Fin N → Fin (d + 1) → ℕ) : ℕ := ((Rset a).filter fun r => Gr r ∈ hams N).card

def Bc (a : Fin N → Fin (d + 1) → ℕ) (j : Fin (d + 1)) (W : Finset (Fin N)) : ℕ :=
  ((mOn (Sc a j W)).filter fun σ => ¬Cyc (Sc a j W) σ).card

/-- The number of half-edges of colour `j` at vertices with two colours. -/
def pp (a : Fin N → Fin (d + 1) → ℕ) (j j' : Fin (d + 1)) : ℕ := ∑ v, a v j * a v j'

def beta (n : ℕ) : ℝ := 2 ^ n * (n - 1).factorial / (2 * n - 1).doubleFactorial

theorem exists_colours (a : Fin (d + 1) → ℕ) (h : ∑ j, a j = 2) :
    ∃ x : Fin 2 → Fin (d + 1), ∀ j, (univ.filter fun ε => x ε = j).card = a j := by
  have h1 : ∃ j0, 0 < a j0 := by
    by_contra hc
    push Not at hc
    rw [sum_eq_zero fun j _ => Nat.le_zero.1 (hc j)] at h
    omega
  obtain ⟨j0, h0⟩ := h1
  set b : Fin (d + 1) → ℕ := fun j => a j - if j = j0 then 1 else 0 with hb
  have hab : ∀ j, a j = b j + if j = j0 then 1 else 0 := by
    intro j
    simp only [hb]
    split_ifs with e
    · subst e; omega
    · omega
  have hbs : ∑ j, b j = 1 := by
    have : ∑ j, a j = ∑ j, b j + 1 := by
      rw [sum_congr rfl fun j _ => hab j, sum_add_distrib, sum_ite_eq' univ j0 fun _ => 1]
      simp
    omega
  obtain ⟨j1, h1⟩ : ∃ j1, 0 < b j1 := by
    by_contra hc
    push Not at hc
    rw [sum_eq_zero fun j _ => Nat.le_zero.1 (hc j)] at hbs
    omega
  have hb1 : ∀ j, b j = if j = j1 then 1 else 0 := by
    intro j
    have h2 := single_le_sum (s := univ) (f := b) (fun _ _ => Nat.zero_le _) (mem_univ j1)
    split_ifs with e
    · subst e; omega
    · have h3 := sum_le_sum_of_subset (f := b) (subset_univ ({j1, j} : Finset (Fin (d + 1))))
      rw [sum_pair (Ne.symm e)] at h3
      omega
  refine ⟨![j0, j1], fun j => ?_⟩
  rw [hab j, hb1 j, card_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm (a := j)]
  exact add_comm _ _

/-! ## Colours -/

section colours

variable {a : Fin N → Fin (d + 1) → ℕ} {c : Fin N → Fin 2 → Fin (d + 1)}
  (ha : ∀ v, ∑ j, a v j = 2) (hca : ∀ v j, (univ.filter fun ε => c v ε = j).card = a v j)

include hca

theorem a_eq (v : Fin N) (j : Fin (d + 1)) : a v j = (if c v 0 = j then 1 else 0) + (if c v 1 = j then 1 else 0) := by
  rw [← hca, card_filter, Fin.sum_univ_two]

theorem card_Sc (j : Fin (d + 1)) (W : Finset (Fin N)) : (Sc a j W).card = ∑ v ∈ W, a v j := by
  have e : Sc a j W = W.biUnion fun v => (univ.filter fun ε : Fin 2 => ε.val < a v j).image fun ε => (v, ε) := by
    ext ⟨v, ε⟩
    unfold Sc
    simp only [mem_filter, mem_halfs, mem_biUnion, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨v, h2, ε, h1, rfl, rfl⟩
    · rintro ⟨w, hw, δ, h, rfl, rfl⟩; exact ⟨h, hw⟩
  have h2 : ∀ v, a v j ≤ 2 := fun v => by
    rw [← hca]; exact (card_le_univ _).trans_eq (Fintype.card_fin 2)
  rw [e, card_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    have : ∀ n ≤ 2, (univ.filter fun ε : Fin 2 => ε.val < n).card = n := by decide
    exact this _ (h2 v)
  · intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := mem_image.1 hx
    obtain ⟨_, _, h⟩ := mem_image.1 hy
    exact hvw (Prod.mk.inj h).1.symm

theorem card_col (j : Fin (d + 1)) (W : Finset (Fin N)) : (col c W j).card = ∑ v ∈ W, a v j := by
  have e : col c W j = W.biUnion fun v => (univ.filter fun ε : Fin 2 => c v ε = j).image fun ε => (v, ε) := by
    ext ⟨v, ε⟩
    unfold col halves
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_biUnion, mem_image, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨v, h1, ε, h2, rfl, rfl⟩
    · rintro ⟨w, hw, δ, h, rfl, rfl⟩; exact ⟨hw, h⟩
  rw [e, card_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), hca]
  · intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := mem_image.1 hx
    obtain ⟨_, _, h⟩ := mem_image.1 hy
    exact hvw (Prod.mk.inj h).1.symm

/-- The half-edge of `S j` of a half-edge of colour `j`. -/
def lam (c : Fin N → Fin 2 → Fin (d + 1)) (x : Fin N × Fin 2) : Fin N × Fin 2 :=
  (x.1, if c x.1 0 = c x.1 1 then x.2 else 0)

def mu (c : Fin N → Fin 2 → Fin (d + 1)) (j : Fin (d + 1)) (y : Fin N × Fin 2) : Fin N × Fin 2 :=
  (y.1, if c y.1 0 = c y.1 1 then y.2 else if c y.1 0 = j then 0 else 1)

theorem lam_mem (x : Fin N × Fin 2) : lam c x ∈ Sc a (c x.1 x.2) univ ∧ mu c (c x.1 x.2) (lam c x) = x := by
  obtain ⟨v, ε⟩ := x
  unfold lam mu Sc
  simp only [mem_filter, mem_halfs, mem_univ, and_true]
  rw [a_eq hca]
  by_cases h : c v 0 = c v 1
  · rcases fin2_cases ε with rfl | rfl <;> simp [h]
  · rcases fin2_cases ε with rfl | rfl <;> simp [h, Ne.symm h]

theorem mu_colour {j : Fin (d + 1)} {y : Fin N × Fin 2} (hy : y ∈ Sc a j univ) :
    c (mu c j y).1 (mu c j y).2 = j ∧ lam c (mu c j y) = y := by
  obtain ⟨v, ε⟩ := y
  unfold Sc at hy
  simp only [mem_filter, mem_halfs, mem_univ, and_true] at hy
  rw [a_eq hca] at hy
  unfold lam mu
  by_cases h : c v 0 = c v 1
  · simp only [h, if_true] at hy ⊢
    by_cases h1 : c v 1 = j
    · refine ⟨?_, trivial⟩
      rcases fin2_cases ε with rfl | rfl
      · rw [h, h1]
      · exact h1
    · simp [h1] at hy
  · have hε : ε = 0 := by
      rcases fin2_cases ε with rfl | rfl
      · rfl
      have : ¬(c v 0 = j ∧ c v 1 = j) := fun h' => h (h'.1.trans h'.2.symm)
      split_ifs at hy with h1 h2 h2
      · exact absurd ⟨h1, h2⟩ this
      all_goals simp at hy
    subst hε
    refine ⟨?_, by simp [h]⟩
    by_cases h0 : c v 0 = j
    · simp [h, h0]
    · have h1 : c v 1 = j := by
        by_contra h1
        simp [h0, h1] at hy
      simp [h, h0, h1]

theorem Sc_of_not {j : Fin (d + 1)} {x : Fin N × Fin 2} : x ∈ Sc a j univ ↔ x ∈ halfs (fun v => a v j) := by
  unfold Sc; simp

end colours

/-! ## The rows and the colour-preserving matchings -/

theorem gr_one {σ : Perm (Fin N × Fin 2)} (hN : 3 ≤ N) (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x)
    {G : SimpleGraph (Fin N)} (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ ε, (σ (u, ε)).1 = v) :
    G ∈ hams N ↔ ∀ U : Finset (Fin N), U.Nonempty → (∀ v ∈ U, ∀ ε, (σ (v, ε)).1 ∈ U) → U = univ := by
  rw [mem_hams]
  constructor
  · rintro ⟨_, hc⟩ U ⟨u, hu⟩ hcl
    refine eq_univ_iff_forall.2 fun w => ?_
    have step : ∀ x y, G.Walk x y → x ∈ U → y ∈ U := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih =>
        intro hx
        obtain ⟨_, ε, he⟩ := (hG _ _).1 h
        exact ih (he ▸ hcl _ hx ε)
    obtain ⟨p⟩ := hc.preconnected u w
    exact step u w p hu
  · intro h1
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    have hconn : G.Connected := by
      refine ⟨fun u w => ?_⟩
      have := h1 (univ.filter fun w => G.Reachable u w) ⟨u, by simp⟩ fun v hv ε => by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        by_cases e : v = (σ (v, ε)).1
        · rwa [← e]
        · exact hv.trans ((hG _ _).2 ⟨e, ε, rfl⟩).reachable
      have hw := this ▸ mem_univ w
      exact (mem_filter.1 hw).2
    have huniv : ∀ U : Finset (Fin N), U = univ → 3 ≤ U.card := fun U e => by
      rw [e, card_univ, Fintype.card_fin]; exact hN
    have hloop : ∀ u ε, (σ (u, ε)).1 ≠ u := by
      intro u ε e
      have h2 : ∃ δ, δ ≠ ε ∧ σ (u, ε) = (u, δ) := by
        refine ⟨(σ (u, ε)).2, fun h => hne (u, ε) (Prod.ext e h), Prod.ext e rfl⟩
      obtain ⟨δ, hδ, h3⟩ := h2
      have h4 : σ (u, δ) = (u, ε) := by rw [← h3, hinv]
      have := h1 {u} (singleton_nonempty _) fun v hv κ => by
        rw [mem_singleton] at hv ⊢
        subst hv
        have : κ = ε ∨ κ = δ := by
          have key : ∀ x y z : Fin 2, z ≠ y → x = y ∨ x = z := by decide
          exact key κ ε δ hδ
        rcases this with rfl | rfl
        · exact e
        · rw [h4]
      have := huniv _ this
      simp at this
    have h01 : ∀ u, (σ (u, 0)).1 ≠ (σ (u, 1)).1 := by
      intro u e
      set w := (σ (u, 0)).1 with hw
      have hwu : w ≠ u := hloop u 0
      have a0 : σ (u, 0) = (w, (σ (u, 0)).2) := Prod.ext hw.symm rfl
      have a1 : σ (u, 1) = (w, (σ (u, 1)).2) := Prod.ext e.symm rfl
      have h2 : (σ (u, 0)).2 ≠ (σ (u, 1)).2 := fun h => by
        have : σ (u, 0) = σ (u, 1) := by rw [a0, a1, h]
        exact absurd (Prod.mk.inj (σ.injective this)).2 (by decide)
      have hback : ∀ κ, (σ (w, κ)).1 = u := by
        intro κ
        have : κ = (σ (u, 0)).2 ∨ κ = (σ (u, 1)).2 := by
          revert h2
          generalize (σ (u, 0)).2 = x
          generalize (σ (u, 1)).2 = y
          revert κ x y; decide
        rcases this with rfl | rfl
        · rw [← a0, hinv]
        · rw [← a1, hinv]
      have := h1 {u, w} (insert_nonempty _ _) fun v hv κ => by
        rw [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · have : κ = 0 ∨ κ = 1 := fin2_cases κ
          rcases this with rfl | rfl
          · rw [← hw]; simp
          · rw [← e]; simp
        · rw [hback]; simp
      have := huniv _ this
      rw [card_pair hwu.symm] at this
      omega
    refine ⟨mem_filter.2 ⟨mem_univ _, fun u => ?_⟩, hconn⟩
    have : univ.filter (G.Adj u) = {(σ (u, 0)).1, (σ (u, 1)).1} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [hG]
      constructor
      · rintro ⟨_, ε, rfl⟩
        rcases fin2_cases ε with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(hloop u 0).symm, 0, rfl⟩
        · exact ⟨(hloop u 1).symm, 1, rfl⟩
    rw [this, card_pair (h01 u)]

section rows

variable {a : Fin N → Fin (d + 1) → ℕ} {c : Fin N → Fin 2 → Fin (d + 1)}
  (hca : ∀ v j, (univ.filter fun ε => c v ε = j).card = a v j)

include hca

theorem Xc_eq (hN : 3 ≤ N) : Xc a = (hcs c univ).card := by
  have hhalf : halves (univ : Finset (Fin N)) = univ := by unfold halves; exact univ_product_univ
  -- the matching of all the half-edges given by a tuple
  set glue : (Fin (d + 1) → Perm (Fin N × Fin 2)) → Fin N × Fin 2 → Fin N × Fin 2 :=
    fun r x => mu c (c x.1 x.2) (r (c x.1 x.2) (lam c x)) with hglue
  set cut : Perm (Fin N × Fin 2) → Fin (d + 1) → Fin N × Fin 2 → Fin N × Fin 2 :=
    fun σ j y => if y ∈ Sc a j univ then lam c (σ (mu c j y)) else y with hcut
  have hr : ∀ r ∈ Rset a, ∀ j, r j ∈ mOn (Sc a j univ) := fun r h j => Fintype.mem_piFinset.1 h j
  have gmem : ∀ r ∈ Rset a, ∀ x, c (glue r x).1 (glue r x).2 = c x.1 x.2 ∧
      lam c (glue r x) = r (c x.1 x.2) (lam c x) := by
    intro r h x
    have h1 := mOn_apply_mem (hr r h (c x.1 x.2)) (lam_mem hca x).1
    exact mu_colour hca h1
  have ginv : ∀ r ∈ Rset a, Function.Involutive (glue r) := by
    intro r h x
    have h1 := gmem r h x
    change mu c (c (glue r x).1 (glue r x).2) (r (c (glue r x).1 (glue r x).2) (lam c (glue r x))) = x
    rw [h1.1, h1.2, inv_of_mem (hr r h _), (lam_mem hca x).2]
  have gfst : ∀ (r : Fin (d + 1) → Perm (Fin N × Fin 2)) x, (glue r x).1 = (r (c x.1 x.2) (lam c x)).1 :=
    fun r x => rfl
  have cinv : ∀ σ ∈ hcs c univ, ∀ j, Function.Involutive (cut σ j) ∧
      ∀ y, cut σ j y ≠ y ↔ y ∈ Sc a j univ := by
    intro σ hσ j
    obtain ⟨hm, hcol, _⟩ := mem_filter.1 hσ
    rw [hhalf] at hm
    have key : ∀ y ∈ Sc a j univ, cut σ j y ∈ Sc a j univ ∧ mu c j (cut σ j y) = σ (mu c j y) := by
      intro y hy
      have h1 := (mu_colour hca hy).1
      have h2 : c (σ (mu c j y)).1 (σ (mu c j y)).2 = j := (hcol _).trans h1
      have h3 := lam_mem hca (σ (mu c j y))
      rw [h2] at h3
      have e : cut σ j y = lam c (σ (mu c j y)) := by rw [hcut]; exact if_pos hy
      rw [e]; exact h3
    constructor
    · intro y
      by_cases hy : y ∈ Sc a j univ
      · have h1 := key y hy
        have e : cut σ j (cut σ j y) = lam c (σ (mu c j (cut σ j y))) := by
          conv_lhs => rw [hcut]
          exact if_pos h1.1
        rw [e, h1.2, inv_of_mem hm, (mu_colour hca hy).2]
      · have e : cut σ j y = y := by rw [hcut]; exact if_neg hy
        rw [e, e]
    · intro y
      constructor
      · intro h
        by_contra hy
        exact h (by rw [hcut]; exact if_neg hy)
      · intro hy e
        have h1 := (key y hy).2
        rw [e] at h1
        exact ne_of_mem hm (mem_univ _) h1.symm
  have graph : ∀ r ∈ Rset a, ∀ σ : Perm (Fin N × Fin 2), (∀ x, σ x = glue r x) → (∀ x, σ (σ x) = x) →
      (∀ x, c (σ x).1 (σ x).2 = c x.1 x.2) → (∀ x, σ x ≠ x) →
      (Gr r ∈ hams N ↔ ∀ U : Finset (Fin N), U ⊆ univ → U.Nonempty → (∀ v ∈ U, ∀ ε, (σ (v, ε)).1 ∈ U) → U = univ) := by
    intro r h σ hσ hinv hcol hne
    have dir : ∀ u v, u ≠ v → (∃ j, ∃ ε, (r j (u, ε)).1 = v) → ∃ ε, (σ (u, ε)).1 = v := by
      rintro u v huv ⟨j, ε, he⟩
      have hmem : (u, ε) ∈ Sc a j univ := by
        by_contra hc
        have : r j (u, ε) = (u, ε) := by
          by_contra hcc
          exact hc (((mem_mOn.1 (hr r h j)).2 _).1 hcc)
        rw [this] at he
        exact huv he
      have h1 := mu_colour hca hmem
      refine ⟨(mu c j (u, ε)).2, ?_⟩
      have e1 : (u, (mu c j (u, ε)).2) = mu c j (u, ε) := rfl
      rw [e1, hσ, gfst, h1.1, h1.2]
      exact he
    have back : ∀ u v, (∃ ε, (σ (u, ε)).1 = v) → ∃ j, ∃ ε, (r j (u, ε)).1 = v := by
      rintro u v ⟨ε, he⟩
      refine ⟨c u ε, (lam c (u, ε)).2, ?_⟩
      rw [hσ, gfst] at he
      exact he
    have symm : ∀ u v, (∃ ε, (σ (u, ε)).1 = v) → ∃ ε, (σ (v, ε)).1 = u := by
      rintro u v ⟨ε, he⟩
      refine ⟨(σ (u, ε)).2, ?_⟩
      have : (v, (σ (u, ε)).2) = σ (u, ε) := Prod.ext he.symm rfl
      rw [this, hinv]
    have hG : ∀ u v, (Gr r).Adj u v ↔ u ≠ v ∧ ∃ ε, (σ (u, ε)).1 = v := by
      intro u v
      unfold Gr
      rw [SimpleGraph.fromRel_adj]
      refine and_congr_right fun huv => ⟨?_, fun h => Or.inl (back u v h)⟩
      rintro (h1 | h1)
      · exact dir u v huv h1
      · exact symm v u (dir v u huv.symm h1)
    rw [gr_one hN hinv hne hG]
    exact ⟨fun h U _ => h U, fun h U => h U (subset_univ _)⟩
  have gne : ∀ r ∈ Rset a, ∀ x, glue r x ≠ x := by
    intro r h x e
    have h1 := (gmem r h x).2
    rw [e] at h1
    exact ne_of_mem (hr r h _) (lam_mem hca x).1 h1.symm
  unfold Xc
  refine card_bij' (fun r hr' => Function.Involutive.toPerm _ (ginv r (mem_filter.1 hr').1))
    (fun σ hσ j => Function.Involutive.toPerm _ (cinv σ hσ j).1) (fun r hr' => ?_) (fun σ hσ => ?_)
    (fun r hr' => ?_) (fun σ hσ => ?_)
  · have hR := (mem_filter.1 hr').1
    refine mem_filter.2 ⟨?_, fun x => (gmem r hR x).1, ?_⟩
    · rw [hhalf]
      exact mem_mOn.2 ⟨fun x => ginv r hR x, fun x => ⟨fun _ => mem_univ _, fun _ => gne r hR x⟩⟩
    · exact (graph r hR _ (fun _ => rfl) (fun x => ginv r hR x) (fun x => (gmem r hR x).1) (gne r hR)).1
        (mem_filter.1 hr').2
  · have hR : (fun j => Function.Involutive.toPerm _ (cinv σ hσ j).1) ∈ Rset a :=
      Fintype.mem_piFinset.2 fun j => mem_mOn.2 ⟨fun x => (cinv σ hσ j).1 x, fun x => (cinv σ hσ j).2 x⟩
    refine mem_filter.2 ⟨hR, ?_⟩
    obtain ⟨hm, hcol, hone⟩ := mem_filter.1 hσ
    rw [hhalf] at hm
    have e : ∀ x, σ x = glue (fun j => Function.Involutive.toPerm _ (cinv σ hσ j).1) x := by
      intro x
      have h1 := lam_mem hca x
      change σ x = mu c (c x.1 x.2) (cut σ (c x.1 x.2) (lam c x))
      have e2 : cut σ (c x.1 x.2) (lam c x) = lam c (σ x) := by
        rw [hcut]; dsimp only; rw [if_pos h1.1, h1.2]
      rw [e2, ← hcol x, (lam_mem hca (σ x)).2]
    exact (graph _ hR σ e (inv_of_mem hm) hcol fun x => ne_of_mem hm (mem_univ _)).2 hone
  · have hR := (mem_filter.1 hr').1
    funext j
    refine Equiv.ext fun y => ?_
    change cut (Function.Involutive.toPerm _ (ginv r hR)) j y = r j y
    rw [hcut]
    dsimp only
    split_ifs with hy
    · have h1 := mu_colour hca hy
      change lam c (glue r (mu c j y)) = r j y
      rw [(gmem r hR _).2, h1.1, h1.2]
    · symm
      by_contra hc
      exact hy (((mem_mOn.1 (hr r hR j)).2 _).1 hc)
  · obtain ⟨hm, hcol, _⟩ := mem_filter.1 hσ
    refine Equiv.ext fun x => ?_
    have h1 := lam_mem hca x
    change mu c (c x.1 x.2) (cut σ (c x.1 x.2) (lam c x)) = σ x
    have e2 : cut σ (c x.1 x.2) (lam c x) = lam c (σ x) := by
      rw [hcut]; dsimp only; rw [if_pos h1.1, h1.2]
    rw [e2, ← hcol x, (lam_mem hca (σ x)).2]

/-! ## Contraction of the vertices with one colour -/

theorem rmv_Sc (j : Fin (d + 1)) (W : Finset (Fin N)) (v : Fin N) : rmv (Sc a j W) v = Sc a j (W.erase v) := by
  ext ⟨w, ε⟩
  unfold Sc
  simp only [mem_sdiff, mem_filter, mem_erase, mem_insert, mem_singleton, Prod.mk.injEq]
  rcases fin2_cases ε with rfl | rfl <;> simp [and_assoc, and_comm]

theorem contract (Wb M : Finset (Fin N)) (hWb : Wb.Nonempty) (hmono : ∀ v ∈ M, c v 1 = c v 0)
    (hdis : Disjoint Wb M) :
    (hcs c (Wb ∪ M)).card * ∏ j, Bc a j Wb = (hcs c Wb).card * ∏ j, Bc a j (Wb ∪ M) := by
  induction M using Finset.induction_on with
  | empty => rw [union_empty]
  | insert v M hv ih =>
    have hvWb : v ∉ Wb := fun h => disjoint_left.1 hdis h (mem_insert_self _ _)
    have hvU : v ∉ Wb ∪ M := by rw [mem_union, not_or]; exact ⟨hvWb, hv⟩
    have ih := ih (fun w hw => hmono w (mem_insert_of_mem hw)) (hdis.mono_right (subset_insert _ _))
    have hmv := hmono v (mem_insert_self _ _)
    rw [union_insert]
    set U := Wb ∪ M with hU
    set j0 := c v 0 with hj0
    have her : (insert v U).erase v = U := erase_insert hvU
    have h1 := card_hcs_erase (c := c) (W := insert v U) (v := v) (mem_insert_self _ _)
      (by rw [her]; exact hWb.mono subset_union_left) hmv
    rw [her, ← hj0] at h1
    have hav : ∀ j, a v j = if j = j0 then 2 else 0 := by
      intro j
      rw [a_eq hca, hmv, ← hj0]
      simp only [eq_comm]
      split_ifs <;> rfl
    have hB : ∀ j, Bc a j (insert v U) = (if j = j0 then (col c (insert v U) j0).card - 2 else 1) * Bc a j U := by
      intro j
      split_ifs with e
      · subst e
        have hTwo : v ∈ Two (Sc a j0 (insert v U)) := by
          rw [mem_Two]
          unfold Sc
          simp [mem_halfs, hav]
        have h2 := card_nocyc hTwo
        rw [rmv_Sc hca, her] at h2
        have e2 : (Sc a j0 (insert v U)).card = (col c (insert v U) j0).card := by
          rw [card_Sc hca, card_col hca]
        unfold Bc
        rw [h2, e2]
      · have e2 : Sc a j (insert v U) = Sc a j U := by
          ext ⟨w, ε⟩
          unfold Sc
          simp only [mem_filter, mem_halfs, mem_insert]
          constructor
          · rintro ⟨h2, h3 | h3⟩
            · rw [h3, hav, if_neg e] at h2; omega
            · exact ⟨h2, h3⟩
          · rintro ⟨h2, h3⟩; exact ⟨h2, Or.inr h3⟩
        unfold Bc
        rw [e2, one_mul]
    rw [h1, prod_congr rfl fun j _ => hB j, prod_mul_distrib, prod_ite_eq' univ j0, if_pos (mem_univ _)]
    rw [mul_assoc, ih]
    ring

end rows

/-! ## The bichromatic vertices -/

section bi

variable {a : Fin N → Fin (d + 1) → ℕ} {c : Fin N → Fin 2 → Fin (d + 1)}
  (hca : ∀ v j, (univ.filter fun ε => c v ε = j).card = a v j)

/-- The vertices with two colours. -/
def Wbi (c : Fin N → Fin 2 → Fin (d + 1)) : Finset (Fin N) := univ.filter fun v => c v 0 ≠ c v 1

/-- The colours of the bichromatic vertices, with the colour `0` as root. -/
def cb (c : Fin N → Fin 2 → Fin (d + 1)) (v : Wbi c) (ε : Fin 2) : Option (Fin d) := finSuccEquiv d (c v.1 ε)

include hca

theorem sum_Wbi (j : Fin (d + 1)) : ∑ v ∈ Wbi c, a v j = ∑ j' ∈ univ.erase j, pp a j j' := by
  unfold pp Wbi
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have htot : ∑ j', a v j' = 2 := by
    simp only [a_eq hca, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← mul_sum]
  have h1 := sum_erase_add univ (fun j' => a v j') (mem_univ j)
  rw [htot] at h1
  split_ifs with h
  · have h2 : a v j ≤ 1 := by
      rw [a_eq hca]
      split_ifs with x y
      · exact absurd (x.trans y.symm) h
      all_goals omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with e | e
    · rw [e, zero_mul]
    · rw [e] at h1 ⊢; omega
  · rw [not_not] at h
    have h2 : a v j = 0 ∨ a v j = 2 := by
      rw [a_eq hca, h]
      split_ifs <;> simp
    rcases h2 with e | e
    · rw [e, zero_mul]
    · rw [e] at h1
      have : ∑ j' ∈ univ.erase j, a v j' = 0 := by omega
      rw [this, mul_zero]

theorem pc_cb {j j' : Fin (d + 1)} (h : j ≠ j') : pc (cb c) (finSuccEquiv d j) (finSuccEquiv d j') = pp a j j' := by
  have hpt : ∀ v, a v j * a v j' = if c v 0 = j ∧ c v 1 = j' ∨ c v 0 = j' ∧ c v 1 = j then 1 else 0 := by
    intro v
    rw [a_eq hca, a_eq hca]
    have h' : ¬j' = j := Ne.symm h
    by_cases x : c v 0 = j <;> by_cases y : c v 1 = j <;> by_cases z : c v 0 = j' <;> by_cases w : c v 1 = j' <;>
      simp [x, y, z, w, h, h'] <;> exact absurd (by assumption) (by first | exact x | exact y | exact z | exact w)
  unfold pc pp
  rw [sum_congr rfl fun v _ => hpt v, ← card_filter]
  refine card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ e => Subtype.ext e) fun w hw => ?_
  · have := (mem_filter.1 hv).2
    unfold cb at this
    simp only [(finSuccEquiv d).injective.eq_iff] at this
    exact mem_filter.2 ⟨mem_univ _, this⟩
  · have h1 := (mem_filter.1 hw).2
    have hw' : w ∈ Wbi c := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases h1 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y]
      · exact h
      · exact h.symm
    refine ⟨⟨w, hw'⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    unfold cb
    simp only [(finSuccEquiv d).injective.eq_iff]
    exact h1

omit hca in
theorem hcs_eq_cms : (hcs c (Wbi c)).card = ((cms (cb c)).filter One1).card := by
  set E := Wbi c with hE
  let f : E × Fin 2 ≃ {x : Fin N × Fin 2 // x.1 ∈ E} :=
    { toFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
      invFun := fun y => (⟨y.1.1, y.2⟩, y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hin : ∀ (σ' : Perm (E × Fin 2)) (v : E) (ε : Fin 2),
      σ'.extendDomain f (v.1, ε) = ((σ' (v, ε)).1.1, (σ' (v, ε)).2) := by
    intro σ' v ε
    rw [Perm.extendDomain_apply_subtype σ' f (b := (v.1, ε)) v.2]
    rfl
  have hout : ∀ (σ' : Perm (E × Fin 2)) (x : Fin N × Fin 2), x.1 ∉ E → σ'.extendDomain f x = x :=
    fun σ' x hx => Perm.extendDomain_apply_not_subtype σ' f hx
  have hmemh : ∀ x : Fin N × Fin 2, x ∈ halves E ↔ x.1 ∈ E := fun x => by simp [halves]
  have hcond : ∀ σ' : Perm (E × Fin 2), σ'.extendDomain f ∈ hcs c E ↔ σ' ∈ (cms (cb c)).filter One1 := by
    intro σ'
    unfold hcs cms One1
    simp only [mem_filter, mem_mOn]
    have hcol : (∀ x, c (σ'.extendDomain f x).1 (σ'.extendDomain f x).2 = c x.1 x.2) ↔
        ∀ x : E × Fin 2, cb c (σ' x).1 (σ' x).2 = cb c x.1 x.2 := by
      unfold cb
      simp only [(finSuccEquiv d).injective.eq_iff]
      constructor
      · rintro h ⟨v, ε⟩
        have := h (v.1, ε)
        rw [hin] at this
        exact this
      · rintro h ⟨w, ε⟩
        by_cases hw : w ∈ E
        · have := h (⟨w, hw⟩, ε)
          rw [hin σ' ⟨w, hw⟩]; exact this
        · rw [hout σ' (w, ε) hw]
    have hinv : (∀ x, σ'.extendDomain f (σ'.extendDomain f x) = x) ↔ ∀ x : E × Fin 2, σ' (σ' x) = x := by
      constructor
      · rintro h ⟨v, ε⟩
        have := h (v.1, ε)
        rw [hin, hin] at this
        have h1 := Prod.mk.inj this
        exact Prod.ext (Subtype.ext h1.1) h1.2
      · rintro h ⟨w, ε⟩
        by_cases hw : w ∈ E
        · rw [hin σ' ⟨w, hw⟩, hin, Prod.mk.eta, h]
        · rw [hout σ' (w, ε) hw, hout σ' (w, ε) hw]
    have hmov : (∀ x, σ'.extendDomain f x ≠ x ↔ x ∈ halves E) ↔ ∀ x : E × Fin 2, σ' x ≠ x ↔ x ∈ univ := by
      simp only [mem_univ, iff_true, hmemh]
      constructor
      · rintro h ⟨v, ε⟩ e
        refine (h (v.1, ε)).2 v.2 ?_
        rw [hin, e]
      · rintro h ⟨w, ε⟩
        by_cases hw : w ∈ E
        · refine ⟨fun _ => hw, fun _ e => h (⟨w, hw⟩, ε) ?_⟩
          rw [hin σ' ⟨w, hw⟩] at e
          have h1 := Prod.mk.inj e
          exact Prod.ext (Subtype.ext h1.1) h1.2
        · exact ⟨fun hne => absurd (hout σ' (w, ε) hw) hne, fun h' => absurd h' hw⟩
    have hone : (∀ U : Finset (Fin N), U ⊆ E → U.Nonempty → (∀ v ∈ U, ∀ ε, (σ'.extendDomain f (v, ε)).1 ∈ U) → U = E) ↔
        ∀ U : Finset E, U.Nonempty → (∀ v ∈ U, ∀ ε, (σ' (v, ε)).1 ∈ U) → U = univ := by
      constructor
      · intro h U hU hcl
        have := h (U.map (Function.Embedding.subtype _)) (fun x hx => by
          obtain ⟨y, _, rfl⟩ := mem_map.1 hx
          exact y.2) (hU.map) fun v hv ε => by
            obtain ⟨y, hy, rfl⟩ := mem_map.1 hv
            change (σ'.extendDomain f (y.1, ε)).1 ∈ _
            rw [hin]
            exact mem_map.2 ⟨_, hcl y hy ε, rfl⟩
        refine eq_univ_iff_forall.2 fun x => ?_
        have h2 : (x : Fin N) ∈ U.map (Function.Embedding.subtype _) := by rw [this]; exact x.2
        obtain ⟨y, hy, e⟩ := mem_map.1 h2
        rwa [← Subtype.ext (show (y : Fin N) = x from e)]
      · intro h U hUE hU hcl
        have h1 := h (U.subtype fun x => x ∈ E) (by
          obtain ⟨u, hu⟩ := hU
          exact ⟨⟨u, hUE hu⟩, mem_subtype.2 hu⟩) fun v hv ε => by
            have := hcl v.1 (mem_subtype.1 hv) ε
            rw [hin] at this
            exact mem_subtype.2 this
        refine Subset.antisymm hUE fun x hx => ?_
        have : (⟨x, hx⟩ : E) ∈ U.subtype fun x => x ∈ E := by rw [h1]; exact mem_univ _
        exact mem_subtype.1 this
    rw [hcol, hinv, hmov, hone]
    exact and_assoc.symm
  symm
  refine card_bij (fun σ' _ => σ'.extendDomain f) (fun σ' h => (hcond σ').2 h)
    (fun σ _ τ _ e => Perm.extendDomainHom_injective f e) fun σ hσ => ?_
  have hm := (mem_filter.1 hσ).1
  have hp : ∀ x : Fin N × Fin 2, (σ x).1 ∈ E ↔ x.1 ∈ E := by
    intro x
    constructor
    · intro h
      by_contra hx
      have h1 : σ x = x := by
        by_contra hc
        exact hx ((hmemh x).1 (((mem_mOn.1 hm).2 x).1 hc))
      rw [h1] at h
      exact hx h
    · intro h
      exact (hmemh _).1 (mOn_apply_mem hm ((hmemh x).2 h))
  set σ' : Perm (E × Fin 2) := f.symm.permCongr (σ.subtypePerm hp) with hσ'
  have e : σ'.extendDomain f = σ := by
    refine Equiv.ext fun x => ?_
    obtain ⟨w, ε⟩ := x
    by_cases hw : w ∈ E
    · rw [hin σ' ⟨w, hw⟩]
      rfl
    · rw [hout σ' (w, ε) hw]
      symm
      by_contra hc
      exact hw ((hmemh (w, ε)).1 (((mem_mOn.1 hm).2 _).1 hc))
  exact ⟨σ', (hcond σ').1 (e.symm ▸ hσ), e⟩

end bi

/-! ## The transfer -/

theorem Cyc_no_two {S : Finset (Fin N × Fin 2)} (h : ∀ v, v ∉ Two S) (σ : Perm (Fin N × Fin 2)) : ¬Cyc S σ := by
  rintro ⟨U, ⟨u, hu⟩, hUS, _⟩
  exact h u (hUS hu)

theorem transfer (a : Fin N → Fin (d + 1) → ℕ) (ha : ∀ v, ∑ j, a v j = 2) (hN : 3 ≤ N) (hd : 1 ≤ d)
    (hpp : ∀ j j', j ≠ j' → 0 < pp a j j') :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (c : E → Fin 2 → Option (Fin d)) (kc : Fin (d + 1) → ℕ),
      Fintype.card E ≤ N ∧ (∀ v, c v 0 ≠ c v 1) ∧
      (∀ j j', j ≠ j' → pc c (finSuccEquiv d j) (finSuccEquiv d j') = pp a j j') ∧
      (Xc a = 0 ∧ ∏ j, Bc a j univ = 0 ∨
        (∀ j, 2 * kc j = ∑ j' ∈ univ.erase j, pp a j j') ∧
          (Xc a : ℝ) = (1 / 2 * (∏ j, beta (kc j)) * ((2 * π) ^ d)⁻¹ * (∫ θ in box (Fin d) π, Gf c θ).re)
            * (∏ j, Bc a j univ : ℕ)) := by
  choose c hca using fun v => exists_colours (a v) (ha v)
  set E := Wbi c with hE
  set kc : Fin (d + 1) → ℕ := fun j => (∑ j' ∈ univ.erase j, pp a j j') / 2 with hkc
  have hbi : ∀ v : E, cb c v 0 ≠ cb c v 1 := by
    intro v h
    exact (mem_filter.1 v.2).2 ((finSuccEquiv d).injective h)
  refine ⟨E, inferInstance, inferInstance, cb c, kc, ?_, hbi, fun j j' h => pc_cb hca h, ?_⟩
  · rw [Fintype.card_coe]
    exact (card_le_univ _).trans_eq (Fintype.card_fin N)
  by_cases hev : ∀ j, Even (Sc a j univ).card
  swap
  · left
    push Not at hev
    obtain ⟨j, hj⟩ := hev
    have h0 : mOn (Sc a j univ) = ∅ := by
      rw [← card_eq_zero, card_mOn, if_neg (Nat.not_even_iff_odd.2 hj)]
    constructor
    · have : Rset a = ∅ := by
        unfold Rset
        rw [Fintype.piFinset_eq_empty]
        exact ⟨j, h0⟩
      unfold Xc; rw [this]; rfl
    · refine prod_eq_zero (mem_univ j) ?_
      unfold Bc; rw [h0]; rfl
  right
  -- the number of half-edges of each colour at the bichromatic vertices
  have hsum : ∀ j, ∑ v ∈ E, a v j = ∑ j' ∈ univ.erase j, pp a j j' := fun j => sum_Wbi hca j
  have hsplit : ∀ j, (Sc a j univ).card = ∑ v ∈ E, a v j + ∑ v ∈ univ \ E, a v j := by
    intro j
    rw [card_Sc hca, add_comm, sum_sdiff (subset_univ _)]
  have hmono : ∀ v ∈ univ \ E, c v 1 = c v 0 := by
    intro v hv
    have := (mem_sdiff.1 hv).2
    by_contra h
    exact this (mem_filter.2 ⟨mem_univ _, Ne.symm h⟩)
  have hmev : ∀ j, Even (∑ v ∈ univ \ E, a v j) := by
    intro j
    refine even_iff_two_dvd.2 (dvd_sum fun v hv => ?_)
    rw [a_eq hca, hmono v hv]
    split_ifs <;> simp
  have hkc2 : ∀ j, 2 * kc j = ∑ j' ∈ univ.erase j, pp a j j' := by
    intro j
    have h1 := hev j
    rw [hsplit, Nat.even_add, hsum] at h1
    exact Nat.two_mul_div_two_of_even (h1.2 (hmev j))
  have hkpos : ∀ j, 0 < kc j := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j', j' ≠ j := by
      have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      exact exists_ne j
    have h1 := hpp j j' hj'.symm
    have h2 := single_le_sum (f := fun j' => pp a j j') (s := univ.erase j) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨hj', mem_univ _⟩)
    have h3 := hkc2 j
    omega
  have hEne : E.Nonempty := by
    have h1 := hkpos 0
    have h2 := hkc2 0
    rw [← hsum] at h2
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at h2
    omega
  have : Nonempty E := hEne.coe_sort
  refine ⟨hkc2, ?_⟩
  -- contraction
  have hcard : ∀ j, (Sc a j E).card = 2 * kc j := by
    intro j; rw [card_Sc hca, hsum, hkc2]
  have hB : ∀ j, Bc a j E = (2 * kc j - 1).doubleFactorial := by
    intro j
    have h1 : ∀ v, v ∉ Two (Sc a j E) := by
      intro v hv
      rw [mem_Two] at hv
      unfold Sc at hv
      simp only [mem_filter, mem_halfs] at hv
      have h2 := hv.2.1
      have h3 := (mem_filter.1 hv.2.2).2
      rw [a_eq hca] at h2
      simp only [Fin.val_one] at h2
      split_ifs at h2 with x y y
      · exact h3 (x.trans y.symm)
      all_goals omega
    unfold Bc
    rw [filter_true_of_mem fun σ _ => Cyc_no_two h1 σ, card_mOn, hcard, if_pos (even_two_mul _)]
  have hcon := contract hca E (univ \ E) hEne hmono disjoint_sdiff
  rw [union_sdiff_of_subset (subset_univ _), ← Xc_eq hca hN, prod_congr rfl fun j _ => hB j, hcs_eq_cms] at hcon
  -- orientations
  set e := finSuccEquiv d with he
  set kc' : Option (Fin d) → ℕ := fun x => kc (e.symm x) with hkc'
  have hk : ∀ x : Option (Fin d), (univ.filter fun y : E × Fin 2 => cb c y.1 y.2 = x).card = 2 * kc' x := by
    intro x
    simp only [hkc']
    rw [← hcard, card_Sc hca, ← card_col hca]
    refine card_bij (fun y _ => (y.1.1, y.2)) (fun y hy => ?_) (fun y _ z _ h => ?_) fun z hz => ?_
    · have h1 := (mem_filter.1 hy).2
      unfold cb at h1
      unfold col halves
      refine mem_filter.2 ⟨mem_product.2 ⟨y.1.2, mem_univ _⟩, ?_⟩
      rw [← h1, he, Equiv.symm_apply_apply]
    · have := Prod.mk.inj h
      exact Prod.ext (Subtype.ext this.1) this.2
    · unfold col halves at hz
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      refine ⟨(⟨z.1, (mem_product.1 h1).1⟩, z.2), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      unfold cb
      rw [h2, ← he, Equiv.apply_symm_apply]
  have horient := card_orient (c := cb c) (none : Option (Fin d)) kc' hk (hkpos _)
  -- the Fourier integral
  have hk' : ∀ j : Fin d, (∑ v : E, (ind (cb c v 0) j + ind (cb c v 1) j)) = 2 * (kc' (some j) : ℝ) := by
    intro j
    have h1 := hk (some j)
    rw [card_filter, Fintype.sum_prod_type] at h1
    have h2 : ∀ v : E, ind (cb c v 0) j + ind (cb c v 1) j
        = ((∑ ε : Fin 2, if cb c v ε = some j then 1 else 0 : ℕ) : ℝ) := by
      intro v
      rw [Fin.sum_univ_two]
      unfold ind
      push_cast
      rfl
    rw [sum_congr rfl fun v _ => h2 v, ← Nat.cast_sum, h1]
    push_cast; ring
  have hfour := sum_bal_integral (c := cb c) (kc := fun j => kc' (some j)) hk'
  -- balanced orientations
  have hdeg : ∀ (o : E → Fin 2) (x : Option (Fin d)), deg univ (tl (cb c) o) x + deg univ (Row.hd (cb c) o) x = 2 * kc' x := by
    intro o x
    rw [← hk x, card_filter, Fintype.sum_prod_type]
    unfold deg
    rw [card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Fin.sum_univ_two]
    unfold tl Row.hd
    rcases fin2_cases (o v) with h | h <;> rw [h]
    · have : (0 : Fin 2).rev = 1 := by decide
      rw [this, add_comm]
    · have : (1 : Fin 2).rev = 0 := by decide
      rw [this]
  have htot : ∀ o : E → Fin 2, ∑ x, deg univ (Row.hd (cb c) o) x = ∑ x, kc' x := by
    intro o
    have h1 : ∀ f : E → Option (Fin d), ∑ x, deg univ f x = Fintype.card E := by
      intro f
      unfold deg
      rw [← card_univ, card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))]
    have h2 : ∑ x, 2 * kc' x = 2 * Fintype.card E := by
      rw [← sum_congr rfl fun x _ => hdeg o x, sum_add_distrib, h1, h1, two_mul]
    rw [← mul_sum] at h2
    rw [h1]; omega
  have hbal : ∀ o : E → Fin 2, Bal (cb c) o ↔ ∀ j, zed (cb c) (fun j => kc' (some j)) o j = 0 := by
    intro o
    unfold Bal zed
    constructor
    · intro h j
      beta_reduce
      have h1 := hdeg o (some j)
      rw [h (some j)] at h1
      omega
    · intro h x
      have hs : ∀ j, deg univ (Row.hd (cb c) o) (some j) = kc' (some j) := fun j => by
        have := h j; beta_reduce at this; omega
      have hn : deg univ (Row.hd (cb c) o) none = kc' none := by
        have h1 := htot o
        rw [Fintype.sum_option, Fintype.sum_option, sum_congr rfl fun j _ => hs j] at h1
        omega
      have h1 := hdeg o x
      cases x with
      | none => rw [hn] at h1 ⊢; omega
      | some j => rw [hs j] at h1 ⊢; omega
  have hdet : ∀ o ∈ univ.filter (Bal (cb c)),
      (((lap univ (tl (cb c) o) (Row.hd (cb c) o) none).det : ℤ) : ℝ) = (Mo (cb c) o).det := by
    intro o ho
    refine det_lap fun j => ?_
    have h0 := (mem_filter.1 ho).2
    have h1 := hdeg o (some j)
    rw [← h0 (some j)] at h1
    have h2 : 0 < kc' (some j) := hkpos _
    omega
  have hfilter : univ.filter (Bal (cb c)) = univ.filter fun o => ∀ j, zed (cb c) (fun j => kc' (some j)) o j = 0 :=
    filter_congr fun o _ => hbal o
  set Sd := ∑ o ∈ univ.filter (Bal (cb c)), (Mo (cb c) o).det with hSd0
  have horR : 2 * (((cms (cb c)).filter One1).card : ℝ) = (∏ x, ((kc' x - 1).factorial : ℝ)) * Sd := by
    have h1 := congrArg (fun z : ℤ => (z : ℝ)) horient
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_prod, Int.cast_sum] at h1
    rw [h1, hSd0, sum_congr rfl hdet]
  have hprod : ∀ f : ℕ → ℝ, ∏ x : Option (Fin d), f (kc' x) = ∏ j : Fin (d + 1), f (kc j) := by
    intro f
    exact Equiv.prod_comp e.symm fun j => f (kc j)
  have hE2 : Fintype.card E = ∑ j, kc j := by
    have h1 := htot fun _ => 0
    have h2 : ∑ x, deg univ (Row.hd (cb c) fun _ => 0) x = Fintype.card E := by
      unfold deg
      rw [← card_univ, card_eq_sum_card_fiberwise (fun x _ => mem_univ (Row.hd (cb c) (fun _ => 0) x))]
    rw [← h2, h1]
    exact Equiv.sum_comp e.symm kc
  have h2pi : ((2 * π) ^ d : ℝ) ≠ 0 := pow_ne_zero _ (by positivity)
  have hSd : Sd = 2 ^ Fintype.card E * ((2 * π) ^ d)⁻¹ * (∫ θ in box (Fin d) π, Gf (cb c) θ).re := by
    have hfour' : (Sd : ℂ) * (2 * π : ℂ) ^ d = 2 ^ Fintype.card E * ∫ θ in box (Fin d) π, Gf (cb c) θ := by
      rw [Fintype.card_fin] at hfour
      rw [← hfour, hSd0, hfilter]
      congr
    have h1 := congrArg Complex.re hfour'
    have e1 : (Sd : ℂ) * (2 * π : ℂ) ^ d = ((Sd * (2 * π) ^ d : ℝ) : ℂ) := by push_cast; ring
    have e2 : ∀ z : ℂ, (2 : ℂ) ^ Fintype.card E * z = ((2 ^ Fintype.card E : ℝ) : ℂ) * z := by
      intro z; push_cast; ring
    rw [e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul] at h1
    field_simp
    linear_combination h1
  have hdf : ∀ j, (((2 * kc j - 1).doubleFactorial : ℕ) : ℝ) ≠ 0 := fun j => by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hbeta : ∏ j, beta (kc j)
      = 2 ^ Fintype.card E * (∏ j, ((kc j - 1).factorial : ℝ)) / ∏ j, ((2 * kc j - 1).doubleFactorial : ℝ) := by
    unfold beta
    rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, ← hE2]
  have hconR : (Xc a : ℝ) * ∏ j, ((2 * kc j - 1).doubleFactorial : ℝ)
      = (((cms (cb c)).filter One1).card : ℝ) * (∏ j, Bc a j univ : ℕ) := by
    exact_mod_cast hcon
  have hP : ∏ j, ((2 * kc j - 1).doubleFactorial : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hdf j
  have hcms : (((cms (cb c)).filter One1).card : ℝ) = (∏ j, ((kc j - 1).factorial : ℝ)) * Sd / 2 := by
    rw [← hprod fun n => ((n - 1).factorial : ℝ), ← horR]; ring
  have hX : (Xc a : ℝ) = (((cms (cb c)).filter One1).card : ℝ) * (∏ j, Bc a j univ : ℕ)
      / ∏ j, ((2 * kc j - 1).doubleFactorial : ℝ) := by
    rw [eq_div_iff hP, hconR]
  rw [hX, hcms, hSd, hbeta]
  field_simp

end

end HamiltonDecompositions.Row
