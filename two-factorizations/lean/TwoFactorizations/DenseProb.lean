module

public import TwoFactorizations.DensePattern

/-!
# The probabilities that a uniform 2-factor contains a pattern, and the coefficients of `W_G`

`Q S` is the proportion of the 2-factors which contain the edges `S`. The coefficient of `t^k` in `W_G` is the sum over
the sets of `k` edges of `Q S * ∏_{z ∈ S} Y_z`. The degree equations of a 2-factor give linear relations between the
values of `Q` on patterns.
-/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset Polynomial
open OneFactorizations (regs Ymat)
open scoped Classical

noncomputable section

variable {N v w : ℕ}

/-- The number of 2-factors of `K_N`. -/
def m2 (N : ℕ) : ℝ := (regs N 2).card

/-- The 2-factors containing the edges `S`. -/
def cont (N : ℕ) (S : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (regs N 2).filter fun F => ∀ z ∈ S, z ∈ F.edgeSet

/-- The proportion of the 2-factors containing `S`. -/
def Q (S : Finset (Sym2 (Fin N))) : ℝ := (cont N S).card / m2 N

/-- The variable `Y` of an edge. -/
def Yz (G : SimpleGraph (Fin N)) (p : ℝ) : Sym2 (Fin N) → ℝ :=
  Sym2.lift ⟨fun a b => Ymat G p a b, fun a b => by simp only [Ymat, eq_comm (a := a), G.adj_comm a b]⟩

/-- The weight of a set of edges. -/
def hG (G : SimpleGraph (Fin N)) (p : ℝ) (S : Finset (Sym2 (Fin N))) : ℝ := Q S * ∏ z ∈ S, Yz G p z

lemma card_filter_adj {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) (u : Fin N) [DecidablePred (F.Adj u)] :
    (univ.filter (F.Adj u)).card = 2 := by
  have h := (mem_filter.1 hF).2 u
  convert h

/-! ## The coefficients of `W_G` -/

lemma coeff_W (G : SimpleGraph (Fin N)) (p : ℝ) (k : ℕ) : (Wpoly G p).coeff k = Aset N (hG G p) k := by
  rw [coeff_Wpoly, mul_sum]
  unfold Aset
  set f : Fin N × Fin N → Sym2 (Fin N) := fun q => s(q.1, q.2) with hf
  have hmem : ∀ q : Fin N × Fin N, q ∈ edgePairs (⊤ : SimpleGraph (Fin N)) ↔ q.1 < q.2 := by
    intro q
    simp only [edgePairs, mem_filter, mem_univ, true_and, SimpleGraph.top_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  have hinj : Set.InjOn f (edgePairs (⊤ : SimpleGraph (Fin N))) := by
    intro a ha b hb hab
    have ha' := (hmem _).1 ha
    have hb' := (hmem _).1 hb
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at ha'
      exact absurd (ha'.trans hb') (lt_irrefl _)
  have himg : (edgePairs (⊤ : SimpleGraph (Fin N))).image f = Eall N := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [mem_image, hmem, Eall, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, hf]
      constructor
      · rintro ⟨q, hq, e⟩ rfl
        rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hq.ne (h1.trans h2.symm)
        · exact hq.ne (h1.trans h2.symm)
      · intro hab
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), h, rfl⟩
        · exact ⟨(b, a), h, Sym2.eq_swap⟩
  refine sum_bij (fun S _ => S.image f) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    refine ⟨himg ▸ image_subset_image hS.1, ?_⟩
    rw [card_image_of_injOn (hinj.mono hS.1), hS.2]
  · intro S hS T hT e
    rw [mem_powersetCard] at hS hT
    have key : ∀ A B : Finset (Fin N × Fin N), A ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) →
        B ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) → A.image f = B.image f → A ⊆ B := by
      intro A B hA hB h a ha
      obtain ⟨b, hb, hab⟩ := mem_image.1 (h ▸ mem_image_of_mem f ha)
      rwa [← hinj (hB hb) (hA ha) hab]
    exact Subset.antisymm (key S T hS.1 hT.1 e) (key T S hT.1 hS.1 e.symm)
  · intro T hT
    rw [mem_powersetCard, ← himg] at hT
    obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hT.1
    have hS' : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := by exact_mod_cast hS
    refine ⟨S, mem_powersetCard.2 ⟨hS', ?_⟩, rfl⟩
    rw [← hT.2, card_image_of_injOn (hinj.mono hS')]
  · intro S hS
    rw [mem_powersetCard] at hS
    have e1 : (regs N 2).filter (fun F => S ⊆ edgePairs F) = cont N (S.image f) := by
      refine filter_congr fun F _ => ?_
      constructor
      · intro h z hz
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
        have h' := h hq
        simp only [edgePairs, mem_filter, mem_univ, true_and] at h'
        exact h'.2
      · intro h q hq
        simp only [edgePairs, mem_filter, mem_univ, true_and]
        exact ⟨(hmem _).1 (hS.1 hq), h _ (mem_image_of_mem f hq)⟩
    have e2 : ∏ q ∈ S, Ymat G p q.1 q.2 = ∏ z ∈ S.image f, Yz G p z := by
      rw [prod_image (hinj.mono hS.1)]
      rfl
    rw [e1, e2]
    unfold hG Q m2
    ring

lemma good_hG (G : SimpleGraph (Fin N)) (p : ℝ) : Good (hG G p) := by
  intro S u hu
  have : cont N S = ∅ := by
    rw [cont, filter_eq_empty_iff]
    intro F hF h
    have h2 := card_filter_adj hF u
    have h3 : (S.filter fun z => u ∈ z).card ≤ ((univ.filter (F.Adj u)).image fun b => s(u, b)).card := by
      refine card_le_card fun z hz => ?_
      rw [mem_filter] at hz
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hz.2
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h _ hz.1⟩)
    have h4 := h3.trans card_image_le
    omega
  simp [hG, Q, this]

/-! ## Invariance -/

lemma Q_image (σ : Equiv.Perm (Fin N)) (S : Finset (Sym2 (Fin N))) : Q (S.image (Sym2.map σ)) = Q S := by
  unfold Q
  congr 2
  symm
  have hmap : ∀ (F : SimpleGraph (Fin N)) (τ : Equiv.Perm (Fin N)), F ∈ regs N 2 → F.comap τ ∈ regs N 2 := by
    intro F τ hF
    refine mem_filter.2 ⟨mem_univ _, fun u => ?_⟩
    rw [← card_filter_adj hF (τ u)]
    refine card_bij' (fun a _ => τ a) (fun a _ => τ.symm a) ?_ ?_ ?_ ?_
    · intro a ha
      simpa using (mem_filter.1 ha).2
    · intro a ha
      simpa using (mem_filter.1 ha).2
    · intro a _; simp
    · intro a _; simp
  have hz : ∀ (F : SimpleGraph (Fin N)) (τ : Equiv.Perm (Fin N)) (z : Sym2 (Fin N)),
      z ∈ (F.comap τ).edgeSet ↔ Sym2.map τ z ∈ F.edgeSet := by
    intro F τ z
    induction z using Sym2.ind with
    | _ a b => simp
  have hid : ∀ z : Sym2 (Fin N), Sym2.map σ.symm (Sym2.map σ z) = z := by
    intro z; induction z using Sym2.ind with
    | _ a b => simp
  have hid' : ∀ z : Sym2 (Fin N), Sym2.map σ (Sym2.map σ.symm z) = z := by
    intro z; induction z using Sym2.ind with
    | _ a b => simp
  refine card_bij' (fun F _ => F.comap σ.symm) (fun F _ => F.comap σ) ?_ ?_ ?_ ?_
  · intro F hF
    rw [cont, mem_filter] at hF ⊢
    refine ⟨hmap F _ hF.1, fun z hz' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'
    rw [hz, hid]
    exact hF.2 y hy
  · intro F hF
    rw [cont, mem_filter] at hF ⊢
    refine ⟨hmap F _ hF.1, fun z hz' => ?_⟩
    rw [hz]
    exact hF.2 _ (mem_image_of_mem _ hz')
  · intro F _
    ext a b
    simp
  · intro F _
    ext a b
    simp

lemma exists_perm {x y : Fin v → Fin N} (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (x i) = y i := by
  let e : {a // a ∈ Set.range x} ≃ {a // a ∈ Set.range y} :=
    (Equiv.ofInjective x hx).symm.trans (Equiv.ofInjective y hy)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem (x i) ⟨i, rfl⟩]
  have : (Equiv.ofInjective x hx).symm ⟨x i, ⟨i, rfl⟩⟩ = i := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [e, this]

/-- The value of `Q` on a placement of the pattern `L`. -/
def Pp (N : ℕ) (L : List (Fin v × Fin v)) : ℝ :=
  if h : v ≤ N then Q (img (Fin.castLE h) L) else 0

lemma Q_img {x : Fin v → Fin N} (hx : Function.Injective x) (L : List (Fin v × Fin v)) :
    Q (img x L) = Pp N L := by
  have h : v ≤ N := by simpa using Fintype.card_le_of_injective x hx
  unfold Pp
  rw [dif_pos h]
  obtain ⟨σ, hσ⟩ := exists_perm (Fin.castLE_injective h) hx
  rw [← Q_image σ (img (Fin.castLE h) L)]
  congr 1
  rw [img_eq_map x, img_eq_map (Fin.castLE h), image_image]
  refine image_congr fun z _ => ?_
  induction z using Sym2.ind with
  | _ a b => simp [hσ]

/-! ## The sum over a pattern -/

/-- The sum over the placements of the product of the `Y_e`. -/
def pt (y : Fin N → Fin N → ℝ) (L : List (Fin v × Fin v)) : ℝ :=
  ∑ x ∈ emb N v, (L.map fun e => y (x e.1) (x e.2)).prod

/-- The labelled edges of `L` are pairwise distinct edges. -/
def Simple (L : List (Fin v × Fin v)) : Prop := (L.map fun e => s(e.1, e.2)).Nodup

instance (L : List (Fin v × Fin v)) : Decidable (Simple L) := by unfold Simple; infer_instance

lemma map_sym {x : Fin v → Fin N} (L : List (Fin v × Fin v)) :
    (L.map fun e => s(x e.1, x e.2)) = (L.map fun e => s(e.1, e.2)).map (Sym2.map x) := by
  rw [List.map_map]; rfl

lemma Phi_hG (G : SimpleGraph (Fin N)) (p : ℝ) {L : List (Fin v × Fin v)} (hL : Simple L) :
    Phi (hG G p) L = Pp N L * pt (Ymat G p) L := by
  unfold Phi pt hG
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_emb.1 hx
  rw [Q_img hx']
  congr 1
  have hn : (L.map fun e => s(x e.1, x e.2)).Nodup := by
    rw [map_sym]; exact hL.map (Sym2.map.injective hx')
  unfold img
  rw [List.prod_toFinset _ hn, List.map_map]
  rfl

/-! ## The degree equations -/

/-- The degree of the vertex `a` in the pattern. -/
def dg (L : List (Fin v × Fin v)) (a : Fin v) : ℕ := (L.filter fun e => a = e.1 ∨ a = e.2).length

/-- `s(a, b)` is not an edge of the pattern. -/
def Fresh (L : List (Fin v × Fin v)) (a b : Fin v) : Prop := ∀ e ∈ L, s(e.1, e.2) ≠ s(a, b)

instance (L : List (Fin v × Fin v)) (a b : Fin v) : Decidable (Fresh L a b) := by unfold Fresh; infer_instance

lemma fresh_iff (L : List (Fin v × Fin v)) (a b : Fin v) : s(a, b) ∉ img id L ↔ Fresh L a b := by
  simp [mem_img, Fresh]

lemma card_filter_img {L : List (Fin v × Fin v)} (hL : Simple L) (a : Fin v) :
    ((img id L).filter fun z => a ∈ z).card = dg L a := by
  unfold img dg
  simp only [id_eq]
  have e : ((L.map fun e => s(e.1, e.2)).toFinset.filter fun z => a ∈ z) =
      ((L.map fun e => s(e.1, e.2)).filter fun z => decide (a ∈ z)).toFinset := by
    ext z
    rw [mem_filter, List.mem_toFinset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  rw [e, List.toFinset_card_of_nodup (hL.filter _), List.filter_map, List.length_map]
  congr 1

lemma card_filter_img_emb {x : Fin v → Fin N} (hx : Function.Injective x) {L : List (Fin v × Fin v)}
    (hL : Simple L) (a : Fin v) : ((img x L).filter fun z => x a ∈ z).card = dg L a := by
  rw [← card_filter_img hL a, img_eq_map, filter_image, card_image_of_injective _ (Sym2.map.injective hx)]
  congr 1
  refine filter_congr fun z _ => ?_
  simp only [Sym2.mem_map]
  exact ⟨fun ⟨b, hb, e⟩ => hx e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- The degree equation at a vertex, for a set of edges. -/
lemma Q_deg (S : Finset (Sym2 (Fin N))) (hS : ∀ z ∈ S, ¬z.IsDiag) (u : Fin N) :
    ∑ b, (if u ≠ b ∧ s(u, b) ∉ S then Q (insert s(u, b) S) else 0) =
      (2 - ((S.filter fun z => u ∈ z).card : ℝ)) * Q S := by
  have key : ∑ b, (if u ≠ b ∧ s(u, b) ∉ S then ((cont N (insert s(u, b) S)).card : ℝ) else 0) =
      (2 - ((S.filter fun z => u ∈ z).card : ℝ)) * (cont N S).card := by
    have h1 : ∀ b, (if u ≠ b ∧ s(u, b) ∉ S then ((cont N (insert s(u, b) S)).card : ℝ) else 0) =
        ∑ F ∈ cont N S, if F.Adj u b ∧ s(u, b) ∉ S then (1 : ℝ) else 0 := by
      intro b
      have e : cont N (insert s(u, b) S) = (cont N S).filter fun F => F.Adj u b := by
        unfold cont
        rw [filter_filter]
        refine filter_congr fun F _ => ?_
        rw [forall_mem_insert, SimpleGraph.mem_edgeSet]
        exact and_comm
      by_cases hc : u ≠ b ∧ s(u, b) ∉ S
      · rw [if_pos hc, e, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun F _ => ?_
        simp [hc.2]
      · rw [if_neg hc]
        symm
        refine sum_eq_zero fun F _ => if_neg fun h => hc ⟨h.1.ne, h.2⟩
    rw [sum_congr rfl fun b _ => h1 b, sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun F hF => ?_
    rw [cont, mem_filter] at hF
    have h2 := card_filter_adj hF.1 u
    have hsplit := card_filter_add_card_filter_not (s := univ.filter (F.Adj u)) (fun b => s(u, b) ∈ S)
    rw [h2] at hsplit
    have h3 : ((univ.filter (F.Adj u)).filter fun b => s(u, b) ∈ S).card = (S.filter fun z => u ∈ z).card := by
      refine card_bij (fun b _ => s(u, b)) ?_ ?_ ?_
      · intro b hb
        rw [mem_filter] at hb ⊢
        exact ⟨hb.2, Sym2.mem_mk_left _ _⟩
      · intro a _ b _ e
        exact Sym2.congr_right.1 e
      · intro z hz
        rw [mem_filter] at hz
        obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hz.2
        exact ⟨b, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hF.2 _ hz.1⟩, hz.1⟩, rfl⟩
    rw [sum_boole]
    have h4 : univ.filter (fun b => F.Adj u b ∧ s(u, b) ∉ S) =
        (univ.filter (F.Adj u)).filter fun b => s(u, b) ∉ S := (filter_filter _ _ _).symm
    rw [h4, ← h3]
    have : (((univ.filter (F.Adj u)).filter fun b => s(u, b) ∈ S).card : ℝ) +
        (((univ.filter (F.Adj u)).filter fun b => s(u, b) ∉ S).card : ℝ) = 2 := by exact_mod_cast hsplit
    linarith
  unfold Q
  have e : ∀ b : Fin N, (if u ≠ b ∧ s(u, b) ∉ S then ((cont N (insert s(u, b) S)).card : ℝ) / m2 N else 0) =
      (if u ≠ b ∧ s(u, b) ∉ S then ((cont N (insert s(u, b) S)).card : ℝ) else 0) / m2 N := by
    intro b
    split_ifs <;> simp
  rw [sum_congr rfl fun b _ => e b, ← sum_div, key, mul_div_assoc]

lemma img_notDiag {x : Fin v → Fin N} (hx : Function.Injective x) {L : List (Fin v × Fin v)}
    (hL : ∀ e ∈ L, e.1 ≠ e.2) : ∀ z ∈ img x L, ¬z.IsDiag := by
  intro z hz
  obtain ⟨e, he, rfl⟩ := mem_img.1 hz
  simpa using hx.ne (hL e he)

/-- The degree equation at a vertex of the pattern. -/
lemma Pp_end (L : List (Fin v × Fin v)) (hL : Simple L) (hl : ∀ e ∈ L, e.1 ≠ e.2) (a : Fin v)
    (hv : v + 1 ≤ N) :
    (∑ j, if a ≠ j ∧ Fresh L a j then Pp N ((a, j) :: L) else 0) + ((N : ℝ) - v) * Pp N (pend a L) =
      (2 - (dg L a : ℝ)) * Pp N L := by
  set x : Fin v → Fin N := Fin.castLE (by omega) with hx
  have hxi : Function.Injective x := Fin.castLE_injective _
  have h := Q_deg (img x L) (img_notDiag hxi hl) (x a)
  rw [card_filter_img_emb hxi hL, Q_img hxi, sum_range_split x hxi] at h
  rw [← h]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have c : (x a ≠ x j ∧ s(x a, x j) ∉ img x L) ↔ (a ≠ j ∧ Fresh L a j) := by
      rw [hxi.ne_iff, ← fresh_iff, img_eq_map x L]
      have : s(x a, x j) = Sym2.map x s(a, j) := rfl
      rw [this, (Sym2.map.injective hxi).mem_finset_image]
    refine (if_congr c ?_ rfl).symm
    rw [← Q_img hxi, img_cons]
  · have e : ∀ b ∈ (univ.image x)ᶜ, (if x a ≠ b ∧ s(x a, b) ∉ img x L then Q (insert s(x a, b) (img x L)) else 0) =
        Pp N (pend a L) := by
      intro b hb
      rw [mem_compl] at hb
      have c : x a ≠ b ∧ s(x a, b) ∉ img x L := by
        refine ⟨fun e => hb (e ▸ mem_image_of_mem _ (mem_univ _)), fun hz => hb ?_⟩
        obtain ⟨e, -, he⟩ := mem_img.1 hz
        have : b ∈ s(x e.1, x e.2) := by rw [he]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.1 this with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
      have hs : Function.Injective (Fin.snoc x b : Fin (v + 1) → Fin N) := by
        rw [Fin.snoc_injective_iff]
        exact ⟨hxi, fun ⟨i, hi⟩ => hb (hi ▸ mem_image_of_mem _ (mem_univ _))⟩
      rw [if_pos c, ← img_pend, Q_img hs]
    rw [sum_congr rfl e, sum_const, card_compl, card_image_of_injective _ hxi, card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]

/-- The degree equation at a vertex outside the pattern. -/
lemma Pp_out (L : List (Fin v × Fin v)) (hl : ∀ e ∈ L, e.1 ≠ e.2) (hv : v + 2 ≤ N) :
    (∑ j, Pp N (pend j L)) + ((N : ℝ) - v - 1) * Pp N (disj L) = 2 * Pp N L := by
  set x : Fin v → Fin N := Fin.castLE (by omega) with hx
  have hxi : Function.Injective x := Fin.castLE_injective _
  obtain ⟨u, hu⟩ : ∃ u : Fin N, u ∉ univ.image x := by
    refine ⟨⟨v, by omega⟩, fun h => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    have := congrArg Fin.val hi
    simp [hx] at this
    omega
  have hmem : ∀ c : Fin N, s(u, c) ∉ img x L := by
    intro c hz
    obtain ⟨e, -, he⟩ := mem_img.1 hz
    have : u ∈ s(x e.1, x e.2) := by rw [he]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with rfl | rfl <;> exact hu (mem_image_of_mem _ (mem_univ _))
  have h := Q_deg (img x L) (img_notDiag hxi hl) u
  have h0 : ((img x L).filter fun z => u ∈ z) = ∅ := by
    rw [filter_eq_empty_iff]
    intro z hz hc
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hc
    exact hmem c hz
  rw [h0, card_empty, Nat.cast_zero, sub_zero, Q_img hxi, sum_range_split x hxi] at h
  rw [← h]
  have hs : ∀ (c : Fin N), c ∉ univ.image x → Function.Injective (Fin.snoc x c : Fin (v + 1) → Fin N) := by
    intro c hc
    rw [Fin.snoc_injective_iff]
    exact ⟨hxi, fun ⟨i, hi⟩ => hc (hi ▸ mem_image_of_mem _ (mem_univ _))⟩
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have c : u ≠ x j ∧ s(u, x j) ∉ img x L :=
      ⟨fun e => hu (e ▸ mem_image_of_mem _ (mem_univ _)), hmem _⟩
    rw [if_pos c, Sym2.eq_swap, ← img_pend, Q_img (hs u hu)]
  · rw [← sum_erase ((univ.image x)ᶜ) (a := u) (by simp)]
    have e : ∀ b ∈ ((univ.image x)ᶜ).erase u,
        (if u ≠ b ∧ s(u, b) ∉ img x L then Q (insert s(u, b) (img x L)) else 0) = Pp N (disj L) := by
      intro b hb
      rw [mem_erase, mem_compl] at hb
      rw [if_pos ⟨hb.1.symm, hmem _⟩, ← img_disj]
      refine Q_img ?_ _
      rw [Fin.snoc_injective_iff]
      refine ⟨hs u hu, fun ⟨i, hi⟩ => ?_⟩
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last] at hi; exact hb.1 hi.symm
      | cast i => rw [Fin.snoc_castSucc] at hi; exact hb.2 (hi ▸ mem_image_of_mem _ (mem_univ _))
    rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_compl.2 hu), card_compl,
      card_image_of_injective _ hxi, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-! ## A closed pattern -/

/-- The 2-factors containing a pattern of which every vertex has degree two. -/
lemma Pp_closed (L : List (Fin v × Fin v)) (hL : Simple L) (hl : ∀ e ∈ L, e.1 ≠ e.2) (h2 : ∀ a, dg L a = 2)
    (hv : v ≤ N) : Pp N L = m2 (N - v) / m2 N := by
  set x : Fin v → Fin N := Fin.castLE hv with hx
  have hxi : Function.Injective x := Fin.castLE_injective _
  rw [← Q_img hxi]
  unfold Q m2
  congr 2
  set S := img x L with hS
  set ι : Fin (N - v) → Fin N := fun i => ⟨i.val + v, by omega⟩ with hι
  have hιi : Function.Injective ι := fun a b h => by
    have h' := congrArg Fin.val h
    simp only [hι] at h'
    exact Fin.ext (by omega)
  have hrange : ∀ a : Fin N, (∃ i, ι i = a) ↔ a ∉ univ.image x := by
    intro a
    constructor
    · rintro ⟨i, rfl⟩ h
      obtain ⟨b, -, hb⟩ := mem_image.1 h
      have h' := congrArg Fin.val hb
      simp [hx, hι] at h'
      omega
    · intro h
      have : v ≤ a.val := by
        by_contra hc
        exact h (mem_image.2 ⟨⟨a.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
      exact ⟨⟨a.val - v, by omega⟩, Fin.ext (by simp [hι]; omega)⟩
  have hSx : ∀ z ∈ S, ∀ a ∈ z, a ∈ univ.image x := by
    intro z hz a ha
    obtain ⟨e, -, rfl⟩ := mem_img.1 hz
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
  have hSd : ∀ z ∈ S, ¬z.IsDiag := img_notDiag hxi hl
  have hSdeg : ∀ a ∈ univ.image x, (univ.filter fun b => s(a, b) ∈ S).card = 2 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    have h3 := card_filter_img_emb hxi hL i
    rw [h2] at h3
    refine Eq.trans ?_ h3
    refine card_bij (fun b _ => s(x i, b)) ?_ ?_ ?_
    · intro b hb
      exact mem_filter.2 ⟨(mem_filter.1 hb).2, Sym2.mem_mk_left _ _⟩
    · intro a _ b _ e
      exact Sym2.congr_right.1 e
    · intro z hz
      rw [mem_filter] at hz
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hz.2
      exact ⟨b, mem_filter.2 ⟨mem_univ _, hz.1⟩, rfl⟩
  -- the edges of a 2-factor at a vertex of the pattern are those of the pattern
  have hnb : ∀ F ∈ cont N S, ∀ a ∈ univ.image x, ∀ b, F.Adj a b → s(a, b) ∈ S := by
    intro F hF a ha b hab
    rw [cont, mem_filter] at hF
    have h4 : univ.filter (fun b => s(a, b) ∈ S) = univ.filter (F.Adj a) := by
      refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
      · exact mem_filter.2 ⟨mem_univ _, hF.2 _ (mem_filter.1 hc).2⟩
      · rw [card_filter_adj hF.1, hSdeg a ha]
    have : b ∈ univ.filter (F.Adj a) := mem_filter.2 ⟨mem_univ _, hab⟩
    rw [← h4] at this
    exact (mem_filter.1 this).2
  have hsep : ∀ F ∈ cont N S, ∀ i b, F.Adj (ι i) b → ∃ j, ι j = b := by
    intro F hF i b hab
    rw [hrange]
    intro hb
    have h5 := hnb F hF b hb _ hab.symm
    exact (hrange _).1 ⟨i, rfl⟩ (hSx _ h5 _ (Sym2.mem_mk_right _ _))
  have hglue : ∀ F' : SimpleGraph (Fin (N - v)), F' ∈ regs (N - v) 2 →
      F'.map ι ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))) ∈ cont N S := by
    intro F' hF'
    rw [cont, mem_filter]
    refine ⟨mem_filter.2 ⟨mem_univ _, fun a => ?_⟩, fun z hz => ?_⟩
    swap
    · rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
      exact Or.inr ⟨mem_coe.2 hz, hSd z hz⟩
    by_cases ha : a ∈ univ.image x
    · rw [← hSdeg a ha]
      refine congrArg card ?_
      ext b
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.sup_adj, SimpleGraph.map_adj,
        SimpleGraph.fromEdgeSet_adj, mem_coe]
      constructor
      · rintro (⟨-, c, d, -, hc, -⟩ | h)
        · exact absurd ha ((hrange a).1 ⟨c, hc⟩)
        · exact h.1
      · intro h
        refine Or.inr ⟨h, fun e => hSd _ h ?_⟩
        rw [e]; exact rfl
    · obtain ⟨i, rfl⟩ := (hrange a).2 ha
      have e : univ.filter ((F'.map ι ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).Adj (ι i)) =
          (univ.filter (F'.Adj i)).image ι := by
        ext b
        simp only [mem_filter, mem_univ, true_and, SimpleGraph.sup_adj, SimpleGraph.map_adj,
          SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
        constructor
        · rintro (⟨-, c, d, hcd, hc, hd⟩ | h)
          · obtain rfl := hιi hc
            exact ⟨d, hcd, hd⟩
          · exact absurd (hSx _ h.1 _ (Sym2.mem_mk_left _ _)) ((hrange _).1 ⟨i, rfl⟩)
        · rintro ⟨d, hd, rfl⟩
          exact Or.inl ⟨fun e => hd.ne (hιi e), i, d, hd, rfl, rfl⟩
      have h6 := card_filter_adj hF' i
      rw [← card_image_of_injective _ hιi, ← e] at h6
      convert h6
  refine card_bij' (fun F _ => F.comap ι)
    (fun F' _ => F'.map ι ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) ?_ ?_ ?_ ?_
  · intro F hF
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    have hF1 := (mem_filter.1 hF).1
    rw [← card_filter_adj hF1 (ι i)]
    have e : univ.filter (F.Adj (ι i)) = (univ.filter ((F.comap ι).Adj i)).image ι := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image, SimpleGraph.comap_adj]
      constructor
      · intro h
        obtain ⟨j, rfl⟩ := hsep F hF i b h
        exact ⟨j, h, rfl⟩
      · rintro ⟨j, h, rfl⟩
        exact h
    have h6 : (univ.filter (F.Adj (ι i))).card = (univ.filter ((F.comap ι).Adj i)).card := by
      rw [← card_image_of_injective (univ.filter ((F.comap ι).Adj i)) hιi, ← e]
    convert h6.symm
  · intro F' hF'
    exact hglue F' hF'
  · intro F hF
    ext a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.comap_adj,
      SimpleGraph.fromEdgeSet_adj, mem_coe]
    constructor
    · rintro (⟨-, c, d, h, rfl, rfl⟩ | ⟨h, -⟩)
      · exact h
      · exact (mem_filter.1 hF).2 _ h
    · intro h
      by_cases ha : a ∈ univ.image x
      · exact Or.inr ⟨hnb F hF a ha b h, h.ne⟩
      · obtain ⟨i, rfl⟩ := (hrange a).2 ha
        obtain ⟨j, rfl⟩ := hsep F hF i b h
        exact Or.inl ⟨h.ne, i, j, h, rfl, rfl⟩
  · intro F' _
    ext i j
    simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.fromEdgeSet_adj, mem_coe]
    constructor
    · rintro (⟨-, c, d, h, hc, hd⟩ | ⟨h, -⟩)
      · obtain rfl := hιi hc
        obtain rfl := hιi hd
        exact h
      · exact absurd (hSx _ h _ (Sym2.mem_mk_left _ _)) ((hrange _).1 ⟨i, rfl⟩)
    · intro h
      exact Or.inl ⟨fun e => h.ne (hιi e), i, j, h, rfl, rfl⟩

end

end TwoFactorizations.Dense
