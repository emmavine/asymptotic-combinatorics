module

public import OneFactorizations.MeanBound.NormTail
public import OneFactorizations.Entropy.Counting

@[expose] public section

/-!
# A `j`-regular graph with a perfect matching, seen from the `(j-1)`-regular side

The bijection `(G, σ ⊆ G) ↔ (G - σ, σ)`, and the switching estimate for a uniform perfect matching
of a graph of large degree.
-/

namespace OneFactorizations.MeanBound

open Finset Filter Equiv OneFactorizations.Inclusion
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-- The graph of a matching. -/
def mg (σ : Perm (Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => σ u = v

/-- The perfect matchings of `G`. -/
def Mh (G : SimpleGraph (Fin N)) : Finset (Perm (Fin N)) :=
  (matchings N).filter fun σ => ∀ v, G.Adj v (σ v)

lemma Z_eq (G : SimpleGraph (Fin N)) : Z G = (Mh G).card := rfl

lemma mem_Mh {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} :
    σ ∈ Mh G ↔ ((∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v) ∧ ∀ v, G.Adj v (σ v) := by
  unfold Mh matchings
  rw [mem_filter, mem_filter]
  simp [IsMatching]

lemma mg_adj {σ : Perm (Fin N)} (h1 : ∀ v, σ v ≠ v) (h2 : ∀ v, σ (σ v) = v) (u v : Fin N) :
    (mg σ).Adj u v ↔ σ u = v := by
  unfold mg
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← h, h2]
  · intro h
    exact ⟨fun e => h1 u (by rw [h, e]), Or.inl h⟩

lemma add_mem {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hj : 1 ≤ j)
    (hG : G ∈ regs N (j - 1)) (hσ : σ ∈ Mh Gᶜ) :
    G ⊔ mg σ ∈ regs N j ∧ σ ∈ Mh (G ⊔ mg σ) ∧ (G ⊔ mg σ) \ mg σ = G := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Mh.1 hσ
  have nadj : ∀ v, ¬G.Adj v (σ v) := fun v => (h3 v).2
  refine ⟨?_, mem_Mh.2 ⟨⟨h1, h2⟩, fun v => Or.inr ((mg_adj h1 h2 _ _).2 rfl)⟩, ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, fun v => ?_⟩
    have h0 : (univ.filter (G.Adj v)).card = j - 1 := by convert (mem_filter.1 hG).2 v
    convert_to (insert (σ v) (univ.filter (G.Adj v))).card = j using 2
    · ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, SimpleGraph.sup_adj, mg_adj h1 h2]
      rw [or_comm, eq_comm]
    rw [card_insert_of_notMem (by simpa using nadj v), h0]
    omega
  · ext u v
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, mg_adj h1 h2]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact h
      · exact absurd h hn
    · intro h
      exact ⟨Or.inl h, fun e => nadj u (e ▸ h)⟩

lemma sub_mem {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hG : G ∈ regs N j) (hσ : σ ∈ Mh G) :
    G \ mg σ ∈ regs N (j - 1) ∧ σ ∈ Mh (G \ mg σ)ᶜ ∧ (G \ mg σ) ⊔ mg σ = G := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Mh.1 hσ
  refine ⟨?_, mem_Mh.2 ⟨⟨h1, h2⟩, fun v => ?_⟩, ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, fun v => ?_⟩
    have h0 : (univ.filter (G.Adj v)).card = j := by convert (mem_filter.1 hG).2 v
    convert_to ((univ.filter (G.Adj v)).erase (σ v)).card = j - 1 using 2
    · ext x
      simp only [mem_filter, mem_univ, true_and, mem_erase, SimpleGraph.sdiff_adj, mg_adj h1 h2]
      rw [and_comm, ne_comm]
    rw [card_erase_of_mem (by simpa using h3 v), h0]
  · rw [SimpleGraph.compl_adj, SimpleGraph.sdiff_adj, mg_adj h1 h2]
    exact ⟨(h1 v).symm, fun h => h.2 rfl⟩
  · refine sdiff_sup_cancel fun u v h => ?_
    rw [mg_adj h1 h2] at h
    exact h ▸ h3 u

/-- **The bijection.** -/
lemma sum_pairs (hj : 1 ≤ j) (g : SimpleGraph (Fin N) → Perm (Fin N) → ℝ) :
    ∑ G ∈ regs N j, ∑ σ ∈ Mh G, g G σ =
      ∑ G ∈ regs N (j - 1), ∑ σ ∈ Mh Gᶜ, g (G ⊔ mg σ) σ := by
  rw [sum_sigma' (regs N j) (fun G => Mh G) (fun G σ => g G σ),
    sum_sigma' (regs N (j - 1)) (fun G => Mh Gᶜ) (fun G σ => g (G ⊔ mg σ) σ)]
  refine sum_bij' (fun x _ => ⟨x.1 \ mg x.2, x.2⟩) (fun y _ => ⟨y.1 ⊔ mg y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_sigma] at hx ⊢
    obtain ⟨a, b, _⟩ := sub_mem hx.1 hx.2
    exact ⟨a, b⟩
  · intro y hy
    rw [mem_sigma] at hy ⊢
    obtain ⟨a, b, _⟩ := add_mem hj hy.1 hy.2
    exact ⟨a, b⟩
  · intro x hx
    rw [mem_sigma] at hx
    simp only [(sub_mem hx.1 hx.2).2.2]
  · intro y hy
    rw [mem_sigma] at hy
    simp only [(add_mem hj hy.1 hy.2).2.2]
  · intro x hx
    rw [mem_sigma] at hx
    simp only [(sub_mem hx.1 hx.2).2.2]

/-- Sums over `(j-1)`-regular graphs of a function of the complement. -/
lemma sum_compl (hj : 1 ≤ j) (hjN : j ≤ N) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ G ∈ regs N (j - 1), f Gᶜ = ∑ H ∈ regs N (N - j), f H := by
  refine sum_bij' (fun G _ => Gᶜ) (fun H _ => Hᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _) (fun _ _ => rfl)
  · intro G hG
    have h := Entropy.compl_mem_regs hG
    rwa [show N - 1 - (j - 1) = N - j by omega] at h
  · intro H hH
    have h := Entropy.compl_mem_regs hH
    rwa [show N - 1 - (N - j) = j - 1 by omega] at h

/-! ## Switching -/

/-- `σ` uses all the edges of `S`. -/
def Uses (σ : Perm (Fin N)) (S : Finset (Sym2 (Fin N))) : Prop := ∀ e ∈ S, e ∈ (mg σ).edgeSet

/-- One switching step: an extra prescribed edge costs `1 / (number of switchings)`. -/
lemma switch_step {H : SimpleGraph (Fin N)} {D : ℕ} (hH : H ∈ regs N D)
    (S : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) (he : e ∉ S) (T : ℕ)
    (hT : T + N + 2 * S.card + 1 ≤ 2 * D) :
    T * ((Mh H).filter fun σ => Uses σ (insert e S)).card ≤
      ((Mh H).filter fun σ => Uses σ S).card := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    set A := (Mh H).filter fun σ => Uses σ (insert s(u, v) S) with hA
    set B := (Mh H).filter fun σ => Uses σ S with hB
    set V := S.biUnion Sym2.toFinset with hV
    have hVc : V.card ≤ 2 * S.card := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_card_nsmul _ _ 2 fun e _ => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
      rw [Sym2.card_toFinset]
      split <;> omega
    set ch : Perm (Fin N) → Finset (Fin N) := fun σ =>
      (univ.filter fun a => H.Adj u a ∧ H.Adj v (σ a)) \ insert v V with hch
    have facts : ∀ σ ∈ A, (∀ v, σ v ≠ v) ∧ (∀ v, σ (σ v) = v) ∧ (∀ w, H.Adj w (σ w)) ∧
        σ u = v ∧ Uses σ S := by
      intro σ hσ
      rw [hA, mem_filter] at hσ
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Mh.1 hσ.1
      have hu := hσ.2 _ (mem_insert_self _ _)
      rw [SimpleGraph.mem_edgeSet, mg_adj h1 h2] at hu
      exact ⟨h1, h2, h3, hu, fun e he' => hσ.2 e (mem_insert_of_mem he')⟩
    have many : ∀ σ ∈ A, T ≤ (ch σ).card := by
      intro σ hσ
      obtain ⟨_, _, _, _, _⟩ := facts σ hσ
      set P := univ.filter fun a => H.Adj u a with hP
      set Q := univ.filter fun a => H.Adj v (σ a) with hQ
      have cP : P.card = D := (mem_filter.1 hH).2 u
      have cQ : Q.card = D := by
        have : Q = (univ.filter (H.Adj v)).image σ.symm := by
          ext a
          simp only [hQ, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro h; exact ⟨σ a, h, σ.symm_apply_apply a⟩
          · rintro ⟨b, hb, rfl⟩; rwa [σ.apply_symm_apply]
        rw [this, card_image_of_injective _ σ.symm.injective]
        exact (mem_filter.1 hH).2 v
      have inter : 2 * D ≤ (P ∩ Q).card + N := by
        have h := card_union_add_card_inter P Q
        have hu := card_le_univ (P ∪ Q)
        rw [Fintype.card_fin] at hu
        omega
      have e : (univ.filter fun a => H.Adj u a ∧ H.Adj v (σ a)) = P ∩ Q := by
        rw [hP, hQ, filter_and]
      have h := le_card_sdiff (insert v V) (P ∩ Q)
      have hi := card_insert_le v V
      simp only [hch, e]
      omega
    set sw : Perm (Fin N) → Fin N → Perm (Fin N) := fun σ a => swap v a * σ * swap v a with hsw
    have key : ∀ σ ∈ A, ∀ a ∈ ch σ, sw σ a ∈ B ∧ sw σ a u = a := by
      intro σ hσ a ha
      obtain ⟨h1, h2, h3, huv, hS⟩ := facts σ hσ
      have ha' := mem_sdiff.1 ha
      obtain ⟨hua, hvb⟩ := (mem_filter.1 ha'.1).2
      have hav : a ≠ v := fun e => ha'.2 (e ▸ mem_insert_self _ _)
      have haV : a ∉ V := fun e => ha'.2 (mem_insert_of_mem e)
      have hvu : σ v = u := by rw [← huv, h2]
      have uv : u ≠ v := fun e => h1 u (by rw [huv, e])
      have au : a ≠ u := hua.ne'
      have app : ∀ x, sw σ a x = swap v a (σ (swap v a x)) := fun x => rfl
      have su : sw σ a u = a := by
        rw [app, swap_apply_of_ne_of_ne uv au.symm, huv, swap_apply_left]
      set b := σ a with hb
      have bv : b ≠ v := hvb.ne'
      have ba : b ≠ a := h1 a
      have sinv : ∀ x, sw σ a (sw σ a x) = x := by
        intro x
        rw [app, app, swap_apply_self, h2, swap_apply_self]
      have sne : ∀ x, sw σ a x ≠ x := by
        intro x h
        rw [app] at h
        refine h1 (swap v a x) ?_
        have := congrArg (swap v a) h
        rwa [swap_apply_self] at this
      have sadj : ∀ x, H.Adj x (sw σ a x) := by
        intro x
        by_cases xu : x = u
        · rw [xu, su]; exact hua
        by_cases xa : x = a
        · have : sw σ a x = u := by
            rw [app, xa, swap_apply_right, hvu, swap_apply_of_ne_of_ne uv au.symm]
          rw [this, xa]; exact hua.symm
        by_cases xv : x = v
        · have : sw σ a x = b := by
            rw [app, xv, swap_apply_left, ← hb, swap_apply_of_ne_of_ne bv ba]
          rw [this, xv]; exact hvb
        by_cases xb : x = b
        · have : sw σ a x = v := by
            rw [app, xb, swap_apply_of_ne_of_ne bv ba, hb, h2, swap_apply_right]
          rw [this, xb]; exact hvb.symm
        have sx : sw σ a x = σ x := by
          rw [app, swap_apply_of_ne_of_ne xv xa, swap_apply_of_ne_of_ne]
          · intro h; exact xu (by rw [← h2 x, h, hvu])
          · intro h; exact xb (by rw [hb, ← h, h2])
        rw [sx]; exact h3 x
      refine ⟨mem_filter.2 ⟨mem_Mh.2 ⟨⟨sne, sinv⟩, sadj⟩, fun f hf => ?_⟩, su⟩
      have old := hS f hf
      have fV : ∀ x ∈ f, x ∈ V := fun x hx => mem_biUnion.2 ⟨f, hf, Sym2.mem_toFinset.2 hx⟩
      induction f using Sym2.inductionOn with
      | hf x y =>
        rw [SimpleGraph.mem_edgeSet, mg_adj h1 h2] at old
        rw [SimpleGraph.mem_edgeSet, mg_adj sne sinv]
        have xV := fV x (Sym2.mem_mk_left _ _)
        have yV := fV y (Sym2.mem_mk_right _ _)
        have xa : x ≠ a := fun e => haV (e ▸ xV)
        have ya : y ≠ a := fun e => haV (e ▸ yV)
        have nuv : s(x, y) ≠ s(u, v) := fun e => he (e ▸ hf)
        have xv : x ≠ v := by
          intro e
          refine nuv ?_
          rw [← old, e, hvu, Sym2.eq_swap]
        have yv : y ≠ v := by
          intro e
          have : x = u := by rw [← h2 x, old, e, hvu]
          exact nuv (by rw [this, e])
        rw [app, swap_apply_of_ne_of_ne xv xa, old, swap_apply_of_ne_of_ne yv ya]
    have count : ∑ σ ∈ A, (ch σ).card ≤ B.card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun x => sw x.1 x.2) (fun x hx => ?_) ?_
      · rw [mem_coe, mem_sigma] at hx
        exact (key x.1 hx.1 x.2 hx.2).1
      · intro x hx y hy h
        rw [mem_coe, mem_sigma] at hx hy
        simp only at h
        have a : x.2 = y.2 := by
          rw [← (key x.1 hx.1 x.2 hx.2).2, ← (key y.1 hy.1 y.2 hy.2).2, h]
        have b : x.1 = y.1 := by
          simp only [hsw, a] at h
          exact mul_left_cancel (mul_right_cancel h)
        exact Sigma.ext b (heq_of_eq a)
    refine le_trans ?_ count
    rw [mul_comm]
    refine le_trans ?_ (card_nsmul_le_sum A (fun σ => (ch σ).card) T many)
    rw [smul_eq_mul]

/-- A prescribed set of edges of a uniform matching costs `T^{-|S|}`. -/
lemma match_prob {H : SimpleGraph (Fin N)} {D : ℕ} (hH : H ∈ regs N D) (T : ℕ)
    (S : Finset (Sym2 (Fin N))) (hT : T + N + 2 * S.card + 1 ≤ 2 * D) :
    T ^ S.card * ((Mh H).filter fun σ => Uses σ S).card ≤ (Mh H).card := by
  induction S using Finset.induction with
  | empty => simpa using card_filter_le _ _
  | insert e S he ih =>
    rw [card_insert_of_notMem he] at hT ⊢
    have h1 := switch_step hH S e he T (by omega)
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans (ih (by omega))

end

end OneFactorizations.MeanBound
