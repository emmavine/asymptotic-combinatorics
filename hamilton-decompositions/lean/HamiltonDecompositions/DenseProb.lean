module

public import HamiltonDecompositions.TaylorMain
public import TwoFactorizations.DenseMain

/-!
# The probabilities that a uniform Hamilton cycle contains a pattern

Port of `DenseProb.lean` and `DenseLeaf.lean` of the project `twoFactorizations`: only the statements which contain the
class of the colours are repeated. The difference is `Pp_zero`: the closed patterns have probability zero.
-/

@[expose] public section

namespace HamiltonDecompositions.Dense

open Finset Polynomial
open OneFactorizations (regs Ymat)
open TwoFactorizations (edgePairs)
open TwoFactorizations.Dense hiding m2 cont Q hG card_filter_adj coeff_W good_hG Q_image Pp Q_img Phi_hG Q_deg Pp_end Pp_out
  Pp_closed Pp_perm Pp_dead Pp_empty Pp_end_list
open scoped Classical

noncomputable section

variable {N v w : ℕ}

theorem natDegree_Wpoly_le {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).natDegree ≤ N := by
  unfold Wpoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · simpa using TwoFactorizations.card_edgePairs_le_of_mem (hams_sub hF)

theorem eval_zero_Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ)
    (h : (Wpoly G p).eval 0 ≠ 0) : (Wpoly G p).eval 0 = 1 := by
  have e : (Wpoly G p).eval 0 = ((hams N).card : ℝ)⁻¹ * (hams N).card := by
    simp [Wpoly, eval_finsetSum, eval_prod]
  rw [e] at h ⊢
  exact inv_mul_cancel₀ fun hc => h (by rw [hc]; simp)

/-- The edge expansion of `W_G`: the coefficient of `t^k` is a sum over the sets `S` of `k` edges of the
proportion of Hamilton cycles which contain `S`, times `∏_{e ∈ S} Y_e`. -/
theorem coeff_Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) (k : ℕ) :
    (Wpoly G p).coeff k = ((hams N).card : ℝ)⁻¹ *
      ∑ S ∈ powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N))),
        (((hams N).filter fun F => S ⊆ edgePairs F).card : ℝ) * ∏ q ∈ S, Ymat G p q.1 q.2 := by
  unfold Wpoly
  rw [coeff_C_mul, finsetSum_coeff]
  congr 1
  have h1 : ∀ F : SimpleGraph (Fin N),
      (∏ q ∈ edgePairs F, (1 + C (Ymat G p q.1 q.2) * X)).coeff k =
        ∑ S ∈ powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N))),
          if S ⊆ edgePairs F then ∏ q ∈ S, Ymat G p q.1 q.2 else 0 := by
    intro F
    have hsub : edgePairs F ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := by
      intro q hq
      simp only [edgePairs, mem_filter, mem_univ, true_and, SimpleGraph.top_adj] at hq ⊢
      exact ⟨hq.1, hq.1.ne⟩
    have hfil : (powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N)))).filter (· ⊆ edgePairs F) =
        powersetCard k (edgePairs F) := by
      ext S
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
    rw [← sum_filter, hfil, prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
    by_cases h : S.card = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The number of Hamilton cycles of `K_N`. -/
def m2 (N : ℕ) : ℝ := (hams N).card

/-- The Hamilton cycles containing the edges `S`. -/
def cont (N : ℕ) (S : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (hams N).filter fun F => ∀ z ∈ S, z ∈ F.edgeSet

/-- The proportion of the Hamilton cycles containing `S`. -/
def Q (S : Finset (Sym2 (Fin N))) : ℝ := (cont N S).card / m2 N

/-- The weight of a set of edges. -/
def hG (G : SimpleGraph (Fin N)) (p : ℝ) (S : Finset (Sym2 (Fin N))) : ℝ := Q S * ∏ z ∈ S, Yz G p z

lemma card_filter_adj {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) (u : Fin N) [DecidablePred (F.Adj u)] :
    (univ.filter (F.Adj u)).card = 2 := by
  have h := (mem_filter.1 (hams_sub hF)).2 u
  convert h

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
    have e1 : (hams N).filter (fun F => S ⊆ edgePairs F) = cont N (S.image f) := by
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

lemma Q_image (σ : Equiv.Perm (Fin N)) (S : Finset (Sym2 (Fin N))) : Q (S.image (Sym2.map σ)) = Q S := by
  unfold Q
  congr 2
  symm
  have hmap : ∀ (F : SimpleGraph (Fin N)) (τ : Equiv.Perm (Fin N)), F ∈ hams N → F.comap τ ∈ hams N := by
    intro F τ hF
    refine mem_hams.2 ⟨mem_filter.2 ⟨mem_univ _, fun u => ?_⟩,
      (SimpleGraph.Iso.comap τ F).connected_iff.2 (mem_hams.1 hF).2⟩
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

/-- **No Hamilton cycle contains a shorter closed pattern.** -/
lemma Pp_zero [NeZero v] (L : List (Fin v × Fin v)) (hL : Simple L) (h2 : ∀ a, dg L a = 2)
    (hv : v < N) : Pp N L = 0 := by
  set x : Fin v → Fin N := Fin.castLE hv.le with hx
  have hxi : Function.Injective x := Fin.castLE_injective _
  rw [← Q_img hxi]
  have : cont N (img x L) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro F hF
    rw [cont, mem_filter] at hF
    have hstab : ∀ a ∈ univ.image x, ∀ b, F.Adj a b → b ∈ univ.image x := by
      intro a ha b hab
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      have h3 : ((img x L).filter fun z => x i ∈ z).card = 2 := by rw [card_filter_img_emb hxi hL i, h2]
      have h4 : (img x L).filter (fun z => x i ∈ z) = (univ.filter (F.Adj (x i))).image fun b => s(x i, b) := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · obtain ⟨h5, h6⟩ := mem_filter.1 hz
          obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 h6
          exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hF.2 _ h5⟩)
        · rw [h3]
          exact card_image_le.trans (card_filter_adj hF.1 _).le
      have h7 : s(x i, b) ∈ (img x L).filter fun z => x i ∈ z := by
        rw [h4]; exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hab⟩)
      obtain ⟨e, -, he⟩ := mem_img.1 (mem_filter.1 h7).1
      have hb : b ∈ s(x e.1, x e.2) := by rw [he]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 hb with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    have hall : ∀ b, b ∈ univ.image x := by
      intro b
      obtain ⟨p⟩ := (mem_hams.1 hF.1).2.preconnected (x 0) b
      have : ∀ (a b : Fin N), F.Walk a b → a ∈ univ.image x → b ∈ univ.image x := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ih => exact fun ha => ih (hstab _ ha _ h)
      exact this _ _ p (mem_image_of_mem _ (mem_univ _))
    have h8 : (univ : Finset (Fin N)).card ≤ (univ.image x).card := card_le_card fun b _ => hall b
    have h9 := h8.trans card_image_le
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h9
    omega
  unfold Q
  rw [this, card_empty, Nat.cast_zero, zero_div]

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
  have : cont N (img (Fin.castLE hN) ([] : List (Fin 1 × Fin 1))) = hams N := by
    unfold cont
    refine filter_true_of_mem fun F _ z hz => ?_
    simp [img] at hz
  unfold Q
  rw [this]
  exact div_self hm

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

end

end HamiltonDecompositions.Dense
