module

public import TwoFactorizations.DenseProb
public import OneFactorizations.MeanExpansion.Main

/-!
# Pattern sums for the centred adjacency matrix: isomorphisms, leaves, small multigraphs
-/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset
open OneFactorizations (regs Ymat)
open OneFactorizations.MeanExpansion (Weight)
open scoped Classical

noncomputable section

variable {N v : ℕ}

/-- The edges of the pattern, unoriented. -/
def ed (L : List (Fin v × Fin v)) : List (Sym2 (Fin v)) := L.map fun e => s(e.1, e.2)

lemma img_id_eq (L : List (Fin v × Fin v)) : img id L = (ed L).toFinset := by
  unfold img ed
  rfl

lemma img_id_perm {L L' : List (Fin v × Fin v)} (h : (ed L).Perm (ed L')) : img id L = img id L' := by
  ext z
  rw [img_id_eq, img_id_eq, List.mem_toFinset, List.mem_toFinset, h.mem_iff]

lemma Phi_perm (h : Finset (Sym2 (Fin N)) → ℝ) (L L' : List (Fin v × Fin v)) (f : Fin v → Fin v)
    (hf : Function.Injective f) (e : (ed (L.map (Prod.map f f))).Perm (ed L')) : Phi h L' = Phi h L :=
  Phi_iso h L L' f hf (img_id_perm e)

lemma Phi_dead {h : Finset (Sym2 (Fin N)) → ℝ} (hh : Good h) (L : List (Fin v × Fin v)) (hL : Simple L)
    (i : Fin v) (hi : 2 < dg L i) : Phi h L = 0 :=
  Phi_bad hh L i (by rwa [card_filter_img hL])

lemma Pp_perm (L L' : List (Fin v × Fin v)) (f : Fin v → Fin v) (hf : Function.Injective f)
    (e : (ed (L.map (Prod.map f f))).Perm (ed L')) : Pp N L' = Pp N L := by
  unfold Pp
  split_ifs with h
  swap
  · rfl
  have e1 : img (Fin.castLE h) L' = img (Fin.castLE h ∘ f) L := by
    rw [← img_map, img_eq_map (Fin.castLE h) L', ← img_id_perm e, ← img_eq_map]
  rw [e1, Q_img ((Fin.castLE_injective h).comp hf), Q_img (Fin.castLE_injective h)]

lemma Pp_dead (L : List (Fin v × Fin v)) (hL : Simple L) (i : Fin v) (hi : 2 < dg L i) : Pp N L = 0 := by
  unfold Pp
  split_ifs with h
  swap
  · rfl
  unfold Q
  have : cont N (img (Fin.castLE h) L) = ∅ := by
    rw [cont, filter_eq_empty_iff]
    intro F hF hc
    have h2 := card_filter_adj hF (Fin.castLE h i)
    have h5 := card_filter_img_emb (Fin.castLE_injective h) hL i
    have h3 : ((img (Fin.castLE h) L).filter fun z => Fin.castLE h i ∈ z).card ≤
        ((univ.filter (F.Adj (Fin.castLE h i))).image fun b => s(Fin.castLE h i, b)).card := by
      refine card_le_card fun z hz => ?_
      rw [mem_filter] at hz
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hz.2
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hc _ hz.1⟩)
    have h4 := h3.trans card_image_le
    omega
  rw [this, card_empty, Nat.cast_zero, zero_div]

lemma Pp_empty (hN : 1 ≤ N) (hm : m2 N ≠ 0) : Pp N ([] : List (Fin 1 × Fin 1)) = 1 := by
  unfold Pp
  rw [dif_pos hN]
  have : cont N (img (Fin.castLE hN) ([] : List (Fin 1 × Fin 1))) = regs N 2 := by
    unfold cont
    refine filter_true_of_mem fun F _ z hz => ?_
    simp [img] at hz
  unfold Q
  rw [this]
  exact div_self hm

/-! ## The list form of the extension -/

/-- The pairs which can be added to the pattern. -/
def frl (L : List (Fin v × Fin v)) : List (Fin v × Fin v) :=
  ((List.finRange v).flatMap fun i => (List.finRange v).map fun j => (i, j)).filter
    fun p => decide (p.1 ≠ p.2 ∧ Fresh L p.1 p.2)

lemma nodup_pairs : ((List.finRange v).flatMap fun i => (List.finRange v).map fun j => (i, j)).Nodup :=
  (List.nodup_finRange v).product (List.nodup_finRange v)

lemma sum_frl (L : List (Fin v × Fin v)) (F : Fin v → Fin v → ℝ) :
    (∑ i, ∑ j, if i ≠ j ∧ Fresh L i j then F i j else 0) = ((frl L).map fun p => F p.1 p.2).sum := by
  rw [← List.sum_toFinset _ (show (frl L).Nodup from nodup_pairs.filter _),
    ← Fintype.sum_prod_type' (f := fun i j => if i ≠ j ∧ Fresh L i j then F i j else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp [frl]

lemma sum_finRange (F : Fin v → ℝ) : ∑ i, F i = ((List.finRange v).map F).sum := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

lemma Xt_list (h : Finset (Sym2 (Fin N)) → ℝ) (L : List (Fin v × Fin v)) :
    Xt h L = (((frl L).map fun p => Phi h (p :: L)).sum +
      2 * ((List.finRange v).map fun i => Phi h (pend i L)).sum + Phi h (disj L)) / 2 := by
  unfold Xt
  rw [sum_finRange fun i => Phi h (pend i L), ← sum_frl L fun i j => Phi h ((i, j) :: L)]
  congr 3
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact if_congr (and_congr_right' (fresh_iff L i j)) rfl rfl

lemma Pp_end_list (L : List (Fin v × Fin v)) (hL : Simple L) (hl : ∀ e ∈ L, e.1 ≠ e.2) (a : Fin v)
    (hv : v + 1 ≤ N) :
    (((List.finRange v).filter fun j => decide (a ≠ j ∧ Fresh L a j)).map fun j => Pp N ((a, j) :: L)).sum +
      ((N : ℝ) - v) * Pp N (pend a L) = (2 - (dg L a : ℝ)) * Pp N L := by
  rw [← Pp_end L hL hl a hv]
  congr 1
  rw [← List.sum_toFinset _ ((List.nodup_finRange v).filter _), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp

/-! ## Sums of products -/

lemma pt_perm (Y : Weight (Fin N)) (L L' : List (Fin v × Fin v)) (f : Fin v → Fin v)
    (hf : Function.Injective f) (e : (ed (L.map (Prod.map f f))).Perm (ed L')) : pt Y.y L' = pt Y.y L := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.1 hf
  set Fy : (Fin v → Fin N) → Sym2 (Fin v) → ℝ := fun x => Sym2.lift ⟨fun a b => Y.y (x a) (x b),
    fun a b => Y.symm _ _⟩ with hFy
  have h1 : ∀ (x : Fin v → Fin N) (M : List (Fin v × Fin v)),
      (M.map fun e => Y.y (x e.1) (x e.2)).prod = ((ed M).map (Fy x)).prod := by
    intro x M
    unfold ed
    rw [List.map_map]
    rfl
  have h2 : ∀ x : Fin v → Fin N, (L'.map fun e => Y.y (x e.1) (x e.2)).prod =
      (L.map fun e => Y.y ((x ∘ f) e.1) ((x ∘ f) e.2)).prod := by
    intro x
    rw [h1, ← (e.map (Fy x)).prod_eq, ← h1, List.map_map]
    rfl
  unfold pt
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
    exact h2 x

/-- The sum over the placements of a product depending on the placement. -/
lemma pt_snoc (y : Fin N → Fin N → ℝ) (M : List (Fin (v + 1) × Fin (v + 1))) :
    pt y M = ∑ x ∈ emb N v, ∑ a ∈ (univ.image x)ᶜ,
      (M.map fun e => y ((Fin.snoc x a : Fin (v + 1) → Fin N) e.1) ((Fin.snoc x a : Fin (v + 1) → Fin N) e.2)).prod := by
  unfold pt
  rw [← sum_emb_snoc]

lemma pend_prod (y : Fin N → Fin N → ℝ) (x : Fin v → Fin N) (a : Fin N) (u : Fin v) (L : List (Fin v × Fin v)) :
    ((pend u L).map fun e => y ((Fin.snoc x a : Fin (v + 1) → Fin N) e.1)
      ((Fin.snoc x a : Fin (v + 1) → Fin N) e.2)).prod = y (x u) a * (L.map fun e => y (x e.1) (x e.2)).prod := by
  unfold pend
  rw [List.map_cons, List.prod_cons, List.map_map]
  simp [Function.comp_def]

/-- **A leaf is eliminated** by the vanishing of the row sums. -/
lemma pt_leaf (Y : Weight (Fin N)) (u : Fin v) (L : List (Fin v × Fin v)) :
    pt Y.y (pend u L) = -∑ w, if w ≠ u then pt Y.y ((u, w) :: L) else 0 := by
  have e : ∀ w, (if w ≠ u then pt Y.y ((u, w) :: L) else 0) = pt Y.y ((u, w) :: L) := by
    intro w
    split_ifs with h
    · rfl
    · push Not at h
      subst h
      symm
      refine sum_eq_zero fun x _ => ?_
      rw [List.map_cons, List.prod_cons, Y.diag, zero_mul]
  simp only [e]
  rw [pt_snoc]
  unfold pt
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_emb.1 hx
  simp only [pend_prod, List.map_cons, List.prod_cons]
  rw [← sum_mul, ← sum_mul, ← neg_mul]
  congr 1
  have h := sum_range_split x hx' (fun a => Y.y (x u) a)
  rw [Y.row] at h
  linarith

lemma pt_leaf_list (Y : Weight (Fin N)) (u : Fin v) (L : List (Fin v × Fin v)) :
    pt Y.y (pend u L) =
      -(((List.finRange v).filter fun w => decide (w ≠ u)).map fun w => pt Y.y ((u, w) :: L)).sum := by
  rw [pt_leaf, ← List.sum_toFinset _ ((List.nodup_finRange v).filter _), ← sum_filter]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp

/-! ## The multigraphs with at most four edges and no leaf -/

lemma sq_sum (Y : Weight (Fin N)) (u : Fin N) : ∑ v, Y.y u v ^ 2 = ((N : ℝ) - 1) * Y.a := by
  have h : ∀ v, Y.y u v ^ 2 = (Y.a - 1) * Y.y u v + (if u = v then 0 else Y.a) := by
    intro v
    split_ifs with h
    · subst h; rw [Y.diag]; ring
    · rw [Y.sq u v h]; ring
  have h2 : ∀ v : Fin N, (if u = v then (0 : ℝ) else Y.a) = Y.a - (if u = v then Y.a else 0) := by
    intro v; split_ifs <;> ring
  simp only [h, h2]
  rw [sum_add_distrib, ← mul_sum, Y.row, sum_sub_distrib, sum_const, sum_ite_eq, if_pos (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma pt_two (y : Fin N → Fin N → ℝ) (M : List (Fin 2 × Fin 2)) (g : Fin N → Fin N → ℝ)
    (hM : ∀ x : Fin 2 → Fin N, (M.map fun e => y (x e.1) (x e.2)).prod = g (x 0) (x 1)) (hg : ∀ a, g a a = 0) :
    pt y M = ∑ a, ∑ b, g a b := by
  unfold pt
  simp only [hM]
  have h : ∑ x ∈ emb N 2, g (x 0) (x 1) = ∑ x : Fin 2 → Fin N, g (x 0) (x 1) := by
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have : x 0 = x 1 := by
      by_contra hc
      refine hx (mem_emb.2 fun a b h => ?_)
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hc | exact absurd h.symm hc
    rw [this, hg]
  rw [h, ← (finTwoArrowEquiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma pow_off (Y : Weight (Fin N)) {a b : Fin N} (h : a ≠ b) :
    Y.y a b ^ 3 = (Y.a ^ 2 - Y.a + 1) * Y.y a b + Y.a * (Y.a - 1) ∧
    Y.y a b ^ 4 = (Y.a ^ 2 - Y.a + 1) * Y.y a b ^ 2 + Y.a * (Y.a - 1) * Y.y a b := by
  have h2 := Y.sq a b h
  have h3 : Y.y a b ^ 3 = (Y.a ^ 2 - Y.a + 1) * Y.y a b + Y.a * (Y.a - 1) := by
    linear_combination (Y.y a b + Y.a - 1) * h2
  exact ⟨h3, by linear_combination Y.y a b * h3⟩

def qD (Y : Weight (Fin N)) : ℝ := N * (N - 1) * Y.a

lemma sum_sq2 (Y : Weight (Fin N)) : ∑ u, ∑ v, Y.y u v ^ 2 = qD Y := by
  simp only [sq_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, qD]
  ring

lemma sum_pow3 (Y : Weight (Fin N)) : ∑ u, ∑ v, Y.y u v ^ 3 = (Y.a - 1) * qD Y := by
  have h : ∀ u v, Y.y u v ^ 3 = (Y.a - 1) * Y.y u v ^ 2 + Y.a * Y.y u v := by
    intro u v
    by_cases h : u = v
    · subst h; rw [Y.diag]; ring
    · linear_combination Y.y u v * Y.sq u v h
  simp only [h, sum_add_distrib, ← mul_sum, Y.row, sum_sq2]
  simp

lemma sum_pow4 (Y : Weight (Fin N)) : ∑ u, ∑ v, Y.y u v ^ 4 = (Y.a ^ 2 - Y.a + 1) * qD Y := by
  have h : ∀ u v, Y.y u v ^ 4 = (Y.a ^ 2 - Y.a + 1) * Y.y u v ^ 2 + Y.a * (Y.a - 1) * Y.y u v := by
    intro u v
    by_cases h : u = v
    · subst h; rw [Y.diag]; ring
    · exact (pow_off Y h).2
  simp only [h, sum_add_distrib, ← mul_sum, Y.row, sum_sq2]
  simp

lemma pt_double (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)) = qD Y := by
  rw [pt_two Y.y _ (fun a b => Y.y a b ^ 2) (fun x => by simp; ring) (fun a => by rw [Y.diag]; ring), sum_sq2]

lemma pt_triple (Y : Weight (Fin N)) :
    pt Y.y ([(0, 1), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) = (Y.a - 1) * qD Y := by
  rw [pt_two Y.y _ (fun a b => Y.y a b ^ 3) (fun x => by simp; ring) (fun a => by rw [Y.diag]; ring), sum_pow3]

lemma pt_quad (Y : Weight (Fin N)) :
    pt Y.y ([(0, 1), (0, 1), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) = (Y.a ^ 2 - Y.a + 1) * qD Y := by
  rw [pt_two Y.y _ (fun a b => Y.y a b ^ 4) (fun x => by simp; ring) (fun a => by rw [Y.diag]; ring), sum_pow4]

/-- Two doubled edges sharing a vertex. -/
lemma pt_dpath (Y : Weight (Fin N)) :
    pt Y.y ([(0, 1), (0, 1), (1, 2), (1, 2)] : List (Fin 3 × Fin 3)) =
      (((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y := by
  rw [pt_snoc]
  have h : ∀ x ∈ emb N 2, (∑ c ∈ (univ.image x)ᶜ,
      (([(0, 1), (0, 1), (1, 2), (1, 2)] : List (Fin 3 × Fin 3)).map fun e =>
        Y.y ((Fin.snoc x c : Fin 3 → Fin N) e.1) ((Fin.snoc x c : Fin 3 → Fin N) e.2)).prod) =
      (([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)).map fun e => Y.y (x e.1) (x e.2)).prod *
          (((N : ℝ) - 1) * Y.a) - Y.y (x 0) (x 1) ^ 4 := by
    intro x hx
    have hx' := mem_emb.1 hx
    have e : ∀ c : Fin N, (([(0, 1), (0, 1), (1, 2), (1, 2)] : List (Fin 3 × Fin 3)).map fun e =>
        Y.y ((Fin.snoc x c : Fin 3 → Fin N) e.1) ((Fin.snoc x c : Fin 3 → Fin N) e.2)).prod =
        Y.y (x 0) (x 1) ^ 2 * Y.y (x 1) c ^ 2 := by
      intro c
      have s0 : (Fin.snoc x c : Fin 3 → Fin N) 0 = x 0 := by simp [Fin.snoc]
      have s1 : (Fin.snoc x c : Fin 3 → Fin N) 1 = x 1 := by simp [Fin.snoc]
      have s2 : (Fin.snoc x c : Fin 3 → Fin N) 2 = c := by simp [Fin.snoc]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, s0, s1, s2]
      ring
    simp only [e]
    rw [← mul_sum]
    have h := sum_range_split x hx' (fun c => Y.y (x 1) c ^ 2)
    rw [sq_sum, Fin.sum_univ_two, Y.diag, Y.symm (x 1) (x 0)] at h
    have h' : ∑ a ∈ (univ.image x)ᶜ, Y.y (x 1) a ^ 2 = ((N : ℝ) - 1) * Y.a - Y.y (x 0) (x 1) ^ 2 := by
      linarith
    rw [h']
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul]
  have h1 : ∑ x ∈ emb N 2, (([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)).map fun e => Y.y (x e.1) (x e.2)).prod = qD Y :=
    pt_double Y
  have h2 : ∑ x ∈ emb N 2, Y.y (x 0) (x 1) ^ 4 = (Y.a ^ 2 - Y.a + 1) * qD Y := by
    refine Eq.trans ?_ (pt_quad Y)
    refine sum_congr rfl fun x _ => ?_
    simp; ring
  rw [h1, h2]
  ring

/-- Two disjoint doubled edges. -/
lemma pt_dd (Y : Weight (Fin N)) :
    pt Y.y ([(0, 1), (0, 1), (2, 3), (2, 3)] : List (Fin 4 × Fin 4)) =
      qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y) := by
  rw [pt_snoc]
  rw [← sum_emb_snoc]
  have h : ∀ x ∈ emb N 2, (∑ c ∈ (univ.image x)ᶜ,
      ∑ d ∈ (univ.image (Fin.snoc x c : Fin 3 → Fin N))ᶜ,
      (([(0, 1), (0, 1), (2, 3), (2, 3)] : List (Fin 4 × Fin 4)).map fun e =>
        Y.y ((Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) e.1)
          ((Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) e.2)).prod) =
      (([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)).map fun e => Y.y (x e.1) (x e.2)).prod *
          (qD Y - 4 * (((N : ℝ) - 1) * Y.a)) + 2 * Y.y (x 0) (x 1) ^ 4 := by
    intro x hx
    have hx' := mem_emb.1 hx
    have e : ∀ c d : Fin N, (([(0, 1), (0, 1), (2, 3), (2, 3)] : List (Fin 4 × Fin 4)).map fun e =>
        Y.y ((Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) e.1)
          ((Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) e.2)).prod =
        Y.y (x 0) (x 1) ^ 2 * Y.y c d ^ 2 := by
      intro c d
      have s0 : (Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) 0 = x 0 := by simp [Fin.snoc]
      have s1 : (Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) 1 = x 1 := by simp [Fin.snoc]
      have s2 : (Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) 2 = c := by simp [Fin.snoc]
      have s3 : (Fin.snoc (Fin.snoc x c : Fin 3 → Fin N) d : Fin 4 → Fin N) 3 = d := by simp [Fin.snoc]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, s0, s1, s2, s3]
      ring
    simp only [e, ← mul_sum]
    have key : ∑ c ∈ (univ.image x)ᶜ, ∑ d ∈ (univ.image (Fin.snoc x c : Fin 3 → Fin N))ᶜ, Y.y c d ^ 2 =
        qD Y - 4 * (((N : ℝ) - 1) * Y.a) + 2 * Y.y (x 0) (x 1) ^ 2 := by
      have inner : ∀ c ∈ (univ.image x)ᶜ, ∑ d ∈ (univ.image (Fin.snoc x c : Fin 3 → Fin N))ᶜ, Y.y c d ^ 2 =
          ((N : ℝ) - 1) * Y.a - (Y.y c (x 0) ^ 2 + Y.y c (x 1) ^ 2) := by
        intro c hc
        rw [mem_compl] at hc
        have hs : Function.Injective (Fin.snoc x c : Fin 3 → Fin N) := by
          rw [Fin.snoc_injective_iff]
          exact ⟨hx', fun ⟨i, hi⟩ => hc (hi ▸ mem_image_of_mem _ (mem_univ _))⟩
        have h := sum_range_split (Fin.snoc x c : Fin 3 → Fin N) hs (fun d => Y.y c d ^ 2)
        have s0 : (Fin.snoc x c : Fin 3 → Fin N) 0 = x 0 := by simp [Fin.snoc]
        have s1 : (Fin.snoc x c : Fin 3 → Fin N) 1 = x 1 := by simp [Fin.snoc]
        have s2 : (Fin.snoc x c : Fin 3 → Fin N) 2 = c := by simp [Fin.snoc]
        rw [sq_sum, Fin.sum_univ_three, s0, s1, s2, Y.diag] at h
        linarith
      rw [sum_congr rfl inner, sum_sub_distrib, sum_const]
      have hcard : ((univ.image x)ᶜ).card = N - 2 := by
        rw [card_compl, card_image_of_injective _ hx', card_univ, Fintype.card_fin, Fintype.card_fin]
      have hN : 2 ≤ N := by simpa using Fintype.card_le_of_injective x hx'
      have h0 := sum_range_split x hx' (fun c => Y.y c (x 0) ^ 2 + Y.y c (x 1) ^ 2)
      have col : ∀ b : Fin N, ∑ c, Y.y c b ^ 2 = ((N : ℝ) - 1) * Y.a := by
        intro b
        rw [← sq_sum Y b]
        exact sum_congr rfl fun c _ => by rw [Y.symm]
      rw [sum_add_distrib (s := univ), col, col, Fin.sum_univ_two] at h0
      simp only [Y.diag, Y.symm (x 1) (x 0)] at h0
      have h' : ∑ c ∈ (univ.image x)ᶜ, (Y.y c (x 0) ^ 2 + Y.y c (x 1) ^ 2) =
          2 * (((N : ℝ) - 1) * Y.a) - 2 * Y.y (x 0) (x 1) ^ 2 := by
        linear_combination -h0
      rw [h', hcard, nsmul_eq_mul, Nat.cast_sub hN]
      unfold qD
      push_cast
      ring
    rw [key]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [sum_congr rfl h, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h1 : ∑ x ∈ emb N 2, (([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)).map fun e => Y.y (x e.1) (x e.2)).prod = qD Y :=
    pt_double Y
  have h2 : ∑ x ∈ emb N 2, Y.y (x 0) (x 1) ^ 4 = (Y.a ^ 2 - Y.a + 1) * qD Y := by
    refine Eq.trans ?_ (pt_quad Y)
    refine sum_congr rfl fun x _ => ?_
    simp; ring
  rw [h1, h2]
  ring

/-- A triangle with one doubled side. -/
lemma pt_tridouble (Y : Weight (Fin N)) :
    pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) =
      (Y.a - 1) * pt Y.y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) +
        Y.a * pt Y.y ([(1, 2), (2, 0)] : List (Fin 3 × Fin 3)) := by
  unfold pt
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_emb.1 hx
  have h := Y.sq (x 0) (x 1) (hx'.ne (by decide))
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  linear_combination (Y.y (x 1) (x 2) * Y.y (x 2) (x 0)) * h

end

end TwoFactorizations.Dense
