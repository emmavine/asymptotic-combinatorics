module

public import TwoFactorizations.ZeroFreeReduction
public import TwoFactorizations.Consistency

/-!
# Sums over edge patterns

A pattern is a list `L` of labelled edges on `v` vertices. `Phi h L` is the sum of `h` over the images of `L` under
the injective maps into `Fin N`. The sums over all sets of `k` edges, `Aset N h k`, are expressed through these
pattern sums by adding the edges one at a time.
-/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset
open scoped Classical

noncomputable section

variable {N v w : ℕ}

/-- The image of the pattern `L` under `x`, as a set of edges. -/
def img (x : Fin v → Fin N) (L : List (Fin v × Fin v)) : Finset (Sym2 (Fin N)) :=
  (L.map fun e => s(x e.1, x e.2)).toFinset

/-- The injective maps. -/
def emb (N v : ℕ) : Finset (Fin v → Fin N) := univ.filter Function.Injective

/-- The sum of `h` over the placements of the pattern `L`. -/
def Phi (h : Finset (Sym2 (Fin N)) → ℝ) (L : List (Fin v × Fin v)) : ℝ := ∑ x ∈ emb N v, h (img x L)

/-- All the edges of the complete graph. -/
def Eall (N : ℕ) : Finset (Sym2 (Fin N)) := univ.filter fun z => ¬z.IsDiag

/-- The sum of `h` over the sets of `k` edges. -/
def Aset (N : ℕ) (h : Finset (Sym2 (Fin N)) → ℝ) (k : ℕ) : ℝ := ∑ S ∈ powersetCard k (Eall N), h S

/-- `h` vanishes on the sets of edges with a vertex of degree at least three. -/
def Good (h : Finset (Sym2 (Fin N)) → ℝ) : Prop := ∀ S u, 2 < (S.filter fun z => u ∈ z).card → h S = 0

lemma mem_emb {x : Fin v → Fin N} : x ∈ emb N v ↔ Function.Injective x := by simp [emb]

lemma mem_img {x : Fin v → Fin N} {L : List (Fin v × Fin v)} {z} :
    z ∈ img x L ↔ ∃ e ∈ L, s(x e.1, x e.2) = z := by simp [img]

lemma img_eq_map (x : Fin v → Fin N) (L : List (Fin v × Fin v)) :
    img x L = (img id L).image (Sym2.map x) := by
  ext z
  simp only [mem_image, mem_img, id_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨s(e.1, e.2), ⟨e, he, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩

lemma img_cons (x : Fin v → Fin N) (e : Fin v × Fin v) (L : List (Fin v × Fin v)) :
    img x (e :: L) = insert s(x e.1, x e.2) (img x L) := by
  simp [img]

lemma img_map (x : Fin v → Fin N) (f : Fin w → Fin v) (L : List (Fin w × Fin w)) :
    img x (L.map (Prod.map f f)) = img (x ∘ f) L := by
  unfold img
  rw [List.map_map]
  rfl

/-- Isomorphic patterns have the same sums. -/
lemma Phi_iso (h : Finset (Sym2 (Fin N)) → ℝ) (L L' : List (Fin v × Fin v)) (f : Fin v → Fin v)
    (hf : Function.Injective f) (e : img id (L.map (Prod.map f f)) = img id L') : Phi h L' = Phi h L := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.1 hf
  have h1 : ∀ x : Fin v → Fin N, img x L' = img (x ∘ f) L := by
    intro x
    rw [← img_map, img_eq_map x L', ← e, ← img_eq_map]
  unfold Phi
  refine sum_bij' (fun x _ => x ∘ f) (fun x _ => x ∘ (Equiv.ofBijective f hb).symm) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_emb.2 ((mem_emb.1 hx).comp hf)
  · intro x hx
    exact mem_emb.2 ((mem_emb.1 hx).comp (Equiv.injective _))
  · intro x _
    funext a
    exact congrArg x ((Equiv.ofBijective f hb).apply_symm_apply a)
  · intro x _
    funext a
    exact congrArg x ((Equiv.ofBijective f hb).symm_apply_apply a)
  · intro x _
    rw [h1]

/-- Sum over the injective maps and one further point outside their range. -/
lemma sum_emb_snoc (F : (Fin (v + 1) → Fin N) → ℝ) :
    ∑ x ∈ emb N v, ∑ a ∈ (univ.image x)ᶜ, F (Fin.snoc x a) = ∑ y ∈ emb N (v + 1), F y := by
  rw [sum_sigma']
  have key : ∀ (x : Fin v → Fin N) (a : Fin N),
      Function.Injective (Fin.snoc x a : Fin (v + 1) → Fin N) ↔ Function.Injective x ∧ a ∉ univ.image x := by
    intro x a
    rw [Fin.snoc_injective_iff]
    simp [Set.mem_range]
  refine sum_bij' (fun p _ => Fin.snoc p.1 p.2) (fun y _ => ⟨Fin.init y, y (Fin.last v)⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_sigma, mem_compl, mem_emb] at hp
    exact mem_emb.2 ((key _ _).2 hp)
  · intro y hy
    rw [mem_emb, ← Fin.snoc_init_self y, key] at hy
    rw [mem_sigma, mem_compl, mem_emb]
    exact hy
  · rintro ⟨x, a⟩ _
    simp
  · intro y _
    simp
  · intro p _
    rfl

/-- The pattern `L` with a new pendant edge at the vertex `i`. -/
def pend (i : Fin v) (L : List (Fin v × Fin v)) : List (Fin (v + 1) × Fin (v + 1)) :=
  (i.castSucc, Fin.last v) :: L.map (Prod.map Fin.castSucc Fin.castSucc)

/-- The pattern `L` with a new disjoint edge. -/
def disj (L : List (Fin v × Fin v)) : List (Fin (v + 2) × Fin (v + 2)) :=
  pend (Fin.last v) (L.map (Prod.map Fin.castSucc Fin.castSucc))

lemma img_snoc (x : Fin v → Fin N) (a : Fin N) (L : List (Fin v × Fin v)) :
    img (Fin.snoc x a : Fin (v + 1) → Fin N) (L.map (Prod.map Fin.castSucc Fin.castSucc)) = img x L := by
  rw [img_map]
  congr 1
  funext i
  simp

lemma img_pend (x : Fin v → Fin N) (a : Fin N) (i : Fin v) (L : List (Fin v × Fin v)) :
    img (Fin.snoc x a : Fin (v + 1) → Fin N) (pend i L) = insert s(x i, a) (img x L) := by
  unfold pend
  rw [img_cons, img_snoc]
  simp

lemma img_disj (x : Fin v → Fin N) (a b : Fin N) (L : List (Fin v × Fin v)) :
    img (Fin.snoc (Fin.snoc x a : Fin (v + 1) → Fin N) b : Fin (v + 2) → Fin N) (disj L) =
      insert s(a, b) (img x L) := by
  unfold disj
  rw [img_pend, img_snoc]
  simp

lemma sum_range_split (x : Fin v → Fin N) (hx : Function.Injective x) (g : Fin N → ℝ) :
    ∑ a, g a = ∑ i, g (x i) + ∑ a ∈ (univ.image x)ᶜ, g a := by
  rw [← sum_add_sum_compl (univ.image x), sum_image hx.injOn]

/-- **Adding one edge to a pattern.** -/
lemma ext_sum (h : Finset (Sym2 (Fin N)) → ℝ) (L : List (Fin v × Fin v)) :
    ∑ x ∈ emb N v, ∑ a, ∑ b, (if a ≠ b ∧ s(a, b) ∉ img x L then h (insert s(a, b) (img x L)) else 0) =
      (∑ i : Fin v, ∑ j : Fin v, if i ≠ j ∧ s(i, j) ∉ img id L then Phi h ((i, j) :: L) else 0) +
        2 * ∑ i : Fin v, Phi h (pend i L) + Phi h (disj L) := by
  set G : (Fin v → Fin N) → Fin N → Fin N → ℝ := fun x a b =>
    if a ≠ b ∧ s(a, b) ∉ img x L then h (insert s(a, b) (img x L)) else 0 with hG
  have hsymm : ∀ x a b, G x a b = G x b a := by
    intro x a b
    simp only [hG, Sym2.eq_swap, ne_comm]
  have hmem : ∀ x : Fin v → Fin N, ∀ a b : Fin N, a ∉ univ.image x → s(a, b) ∉ img x L := by
    intro x a b ha hz
    obtain ⟨e, -, he⟩ := mem_img.1 hz
    have : a ∈ s(x e.1, x e.2) := by rw [he]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with rfl | rfl <;> exact ha (mem_image_of_mem _ (mem_univ _))
  have hsplit : ∀ x ∈ emb N v, ∑ a, ∑ b, G x a b =
      ∑ i, ∑ j, G x (x i) (x j) + 2 * ∑ i, ∑ a ∈ (univ.image x)ᶜ, G x (x i) a +
        ∑ a ∈ (univ.image x)ᶜ, ∑ b ∈ (univ.image x)ᶜ, G x a b := by
    intro x hx
    have hx' := mem_emb.1 hx
    rw [sum_range_split x hx']
    have e1 : ∀ a, ∑ b, G x a b = ∑ j, G x a (x j) + ∑ b ∈ (univ.image x)ᶜ, G x a b :=
      fun a => sum_range_split x hx' _
    simp only [e1, sum_add_distrib]
    have e2 : ∑ a ∈ (univ.image x)ᶜ, ∑ j, G x a (x j) = ∑ i, ∑ a ∈ (univ.image x)ᶜ, G x (x i) a := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => hsymm _ _ _
    rw [e2]
    ring
  show ∑ x ∈ emb N v, ∑ a, ∑ b, G x a b = _
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, ← mul_sum]
  congr 1
  · congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have e : ∀ x ∈ emb N v, G x (x i) (x j) =
          if i ≠ j ∧ s(i, j) ∉ img id L then h (img x ((i, j) :: L)) else 0 := by
        intro x hx
        have hx' := mem_emb.1 hx
        have c : (x i ≠ x j ∧ s(x i, x j) ∉ img x L) ↔ (i ≠ j ∧ s(i, j) ∉ img id L) := by
          rw [hx'.ne_iff, img_eq_map x L]
          have : s(x i, x j) = Sym2.map x s(i, j) := rfl
          rw [this, (Sym2.map.injective hx').mem_finset_image]
        simp only [hG, img_cons]
        exact if_congr c rfl rfl
      rw [sum_congr rfl e]
      unfold Phi
      split_ifs
      · rfl
      · simp
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold Phi
      rw [← sum_emb_snoc]
      refine sum_congr rfl fun x hx => sum_congr rfl fun a ha => ?_
      have hx' := mem_emb.1 hx
      rw [img_pend]
      have c : x i ≠ a ∧ s(x i, a) ∉ img x L := by
        refine ⟨fun e => mem_compl.1 ha (e ▸ mem_image_of_mem _ (mem_univ _)), ?_⟩
        rw [Sym2.eq_swap]
        exact hmem x a _ (mem_compl.1 ha)
      simp only [hG, if_pos c]
  · unfold Phi
    rw [← sum_emb_snoc, ← sum_emb_snoc]
    refine sum_congr rfl fun x _ => sum_congr rfl fun a ha => ?_
    have e : (univ.image (Fin.snoc x a : Fin (v + 1) → Fin N))ᶜ = ((univ.image x)ᶜ).erase a := by
      ext b
      simp only [mem_compl, mem_erase, mem_image, mem_univ, true_and, Fin.exists_fin_succ',
        Fin.snoc_castSucc, Fin.snoc_last, not_or, ne_comm (a := b)]
      exact and_comm
    rw [e, ← sum_erase (((univ.image x)ᶜ)) (a := a) (f := fun b => G x a b) (by simp [hG])]
    refine sum_congr rfl fun b hb => ?_
    rw [img_disj]
    have c : a ≠ b ∧ s(a, b) ∉ img x L :=
      ⟨(mem_erase.1 hb).1.symm, hmem x a b (mem_compl.1 ha)⟩
    simp only [hG, if_pos c]

/-! ## The sums over the sets of edges -/

lemma Eall_sum (f : Sym2 (Fin N) → ℝ) :
    ∑ z ∈ Eall N, f z = (∑ a, ∑ b, if a ≠ b then f s(a, b) else 0) / 2 := by
  have h : ∑ a, ∑ b, (if a ≠ b then f s(a, b) else 0) =
      ∑ z ∈ Eall N, ∑ q ∈ (univ : Finset (Fin N × Fin N)).filter (fun q => s(q.1, q.2) = z),
        (if q.1 ≠ q.2 then f s(q.1, q.2) else 0) := by
    rw [← Fintype.sum_prod_type' (f := fun a b => if a ≠ b then f s(a, b) else 0)]
    rw [← sum_fiberwise (univ : Finset (Fin N × Fin N)) (fun q => s(q.1, q.2))]
    refine (sum_subset (subset_univ _) fun z _ hz => sum_eq_zero fun q hq => ?_).symm
    have hq' := (mem_filter.1 hq).2
    rw [if_neg]
    intro hne
    exact hz (mem_filter.2 ⟨mem_univ _, by rw [← hq']; simpa using hne⟩)
  rw [h]
  have h2 : ∀ z ∈ Eall N, ∑ q ∈ (univ : Finset (Fin N × Fin N)).filter (fun q => s(q.1, q.2) = z),
      (if q.1 ≠ q.2 then f s(q.1, q.2) else 0) = 2 * f z := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Eall] using hz
      have e : (univ : Finset (Fin N × Fin N)).filter (fun q => s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        simp [Sym2.eq_iff, Prod.ext_iff]
      rw [e, sum_pair (by simp [Prod.ext_iff, hab]), if_pos hab, if_pos hab.symm,
        Sym2.eq_swap (a := b)]
      ring
  rw [sum_congr rfl h2, ← mul_sum]
  ring

/-- Adding one edge to the sets. -/
lemma Aset_succ (h : Finset (Sym2 (Fin N)) → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Aset N h (k + 1) = Aset N (fun S => ∑ z ∈ Eall N \ S, h (insert z S)) k := by
  have h1 : ((k : ℝ) + 1) * Aset N h (k + 1) = ∑ T ∈ powersetCard (k + 1) (Eall N), ∑ _z ∈ T, h T := by
    unfold Aset
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [sum_const, (mem_powersetCard.1 hT).2, nsmul_eq_mul]
    push_cast; ring
  rw [h1]
  unfold Aset
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, z⟩ hp
    rw [mem_sigma, mem_powersetCard] at hp
    obtain ⟨⟨hT, hc⟩, hz⟩ := hp
    dsimp only
    rw [mem_sigma, mem_powersetCard, mem_sdiff]
    refine ⟨⟨(erase_subset _ _).trans hT, ?_⟩, hT hz, notMem_erase _ _⟩
    rw [card_erase_of_mem hz, hc, Nat.add_sub_cancel]
  · rintro ⟨S, z⟩ hp
    rw [mem_sigma, mem_powersetCard, mem_sdiff] at hp
    obtain ⟨⟨hS, hc⟩, hz, hzS⟩ := hp
    dsimp only
    rw [mem_sigma, mem_powersetCard]
    refine ⟨⟨insert_subset hz hS, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hzS, hc]
  · rintro ⟨T, z⟩ hp
    rw [mem_sigma] at hp
    simp only [insert_erase hp.2]
  · rintro ⟨S, z⟩ hp
    rw [mem_sigma, mem_sdiff] at hp
    simp only [erase_insert hp.2.2]
  · rintro ⟨T, z⟩ hp
    rw [mem_sigma] at hp
    simp only [insert_erase hp.2]

lemma Good.step {h : Finset (Sym2 (Fin N)) → ℝ} (hh : Good h) :
    Good fun S => ∑ z ∈ Eall N \ S, h (insert z S) := by
  intro S u hu
  exact sum_eq_zero fun z _ => hh _ u (hu.trans_le (card_le_card (filter_subset_filter _ (subset_insert _ _))))

/-- The new pattern sum `(1/2) (∑ over the three ways of adding an edge)`. -/
def Xt (h : Finset (Sym2 (Fin N)) → ℝ) (L : List (Fin v × Fin v)) : ℝ :=
  ((∑ i : Fin v, ∑ j : Fin v, if i ≠ j ∧ s(i, j) ∉ img id L then Phi h ((i, j) :: L) else 0) +
    2 * ∑ i : Fin v, Phi h (pend i L) + Phi h (disj L)) / 2

lemma Phi_ext (h : Finset (Sym2 (Fin N)) → ℝ) (L : List (Fin v × Fin v)) :
    Phi (fun S => ∑ z ∈ Eall N \ S, h (insert z S)) L = Xt h L := by
  unfold Xt
  rw [← ext_sum h L, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have e : Eall N \ img x L = (Eall N).filter fun z => z ∉ img x L := sdiff_eq_filter _ _
  dsimp only
  rw [e, sum_filter, Eall_sum]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [ite_and]

/-- A pattern with a vertex of degree three contributes nothing. -/
lemma Phi_bad {h : Finset (Sym2 (Fin N)) → ℝ} (hh : Good h) (L : List (Fin v × Fin v)) (i : Fin v)
    (hi : 2 < ((img id L).filter fun z => i ∈ z).card) : Phi h L = 0 := by
  refine sum_eq_zero fun x hx => hh _ (x i) (hi.trans_le ?_)
  have hx' := mem_emb.1 hx
  refine card_le_card_of_injOn (Sym2.map x) (fun z hz => ?_) (Sym2.map.injective hx').injOn
  rw [mem_coe, mem_filter] at hz ⊢
  rw [img_eq_map]
  exact ⟨mem_image_of_mem _ hz.1, Sym2.mem_map.2 ⟨i, hz.2, rfl⟩⟩

end

end TwoFactorizations.Dense
