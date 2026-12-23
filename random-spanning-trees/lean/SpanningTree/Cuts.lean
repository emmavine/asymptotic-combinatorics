module

public import SpanningTree.Components
public import SpanningTree.Bernoulli

/-!
# Cuts, blocks and the decay of the number of components
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree
namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- The edge `e` has exactly one end in `A`. -/
def Crosses (M : MGraph V E) (A : Finset V) (e : E) : Prop := ¬ (M.src e ∈ A ↔ M.tgt e ∈ A)

/-- Edges with both ends in the same class of `r`. -/
noncomputable def inner (M : MGraph V E) (r : Setoid V) : Finset E :=
  univ.filter fun e => r (M.src e) (M.tgt e)

/-- Closed edges of `I` that join different components of `S`. -/
noncomputable def joins (M : MGraph V E) (I S : Finset E) : Finset E :=
  I.filter fun e => ¬ M.conn S (M.src e) (M.tgt e)

/-- The class of `r` with name `q`, as a finite set. -/
noncomputable def cls (r : Setoid V) (q : Quotient r) : Finset V :=
  univ.filter fun v => Quotient.mk r v = q

lemma mem_cls {r : Setoid V} {q : Quotient r} {v : V} : v ∈ cls r q ↔ Quotient.mk r v = q := by
  simp [cls]

lemma cls_nonempty (r : Setoid V) (q : Quotient r) : (cls r q).Nonempty := by
  induction q using Quotient.inductionOn with | _ v
  exact ⟨v, mem_cls.2 rfl⟩

lemma sum_card_cls (r : Setoid V) : ∑ q : Quotient r, (cls r q).card = Fintype.card V := by
  rw [← Finset.card_univ (α := V)]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun v => Quotient.mk r v) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))).symm

lemma cc_eq_card (S : Finset E) : M.cc S = Fintype.card (Quotient (M.conn S)) :=
  Nat.card_eq_fintype_card

/-- Every joining edge is counted at its two ends. -/
lemma sum_crosses (r : Setoid V) (I : Finset E) :
    ∑ q : Quotient r, (I.filter (M.Crosses (cls r q))).card
      = 2 * (I.filter fun e => ¬ r (M.src e) (M.tgt e)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : r (M.src e) (M.tgt e)
  · rw [if_neg (not_not.2 h)]
    refine Finset.sum_eq_zero fun q _ => if_neg ?_
    have : Quotient.mk r (M.src e) = Quotient.mk r (M.tgt e) := Quotient.sound h
    simp [Crosses, mem_cls, this]
  · rw [if_pos h]
    have hne : Quotient.mk r (M.src e) ≠ Quotient.mk r (M.tgt e) := fun h' => h (Quotient.exact h')
    rw [← Finset.card_filter]
    have : (univ.filter fun q : Quotient r => M.Crosses (cls r q) e)
        = {Quotient.mk r (M.src e), Quotient.mk r (M.tgt e)} := by
      ext q
      simp only [Crosses, mem_cls, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        exact h1 ⟨fun h3 => absurd h3.symm h2.1, fun h3 => absurd h3.symm h2.2⟩
      · rintro (rfl | rfl) h1
        · exact hne (h1.1 rfl).symm
        · exact hne (h1.2 rfl)
    rw [this, Finset.card_pair hne]
    norm_num

/-- Every cut has at least `h` edges. -/
def CutBound (M : MGraph V E) (h : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ≠ univ → h ≤ (univ.filter (M.Crosses A)).card

/-- Inside every class of `r`, every cut has at least `h` edges. -/
def Tight (M : MGraph V E) (h : ℕ) (r : Setoid V) : Prop :=
  ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, ∀ w ∈ A, r v w) → (∃ v ∈ A, ∃ w ∉ A, r v w) →
    h ≤ ((M.inner r).filter (M.Crosses A)).card

lemma joins_of_cutBound {h : ℕ} (hM : M.CutBound h) (S : Finset E) (hS : 1 < M.cc S) :
    h * M.cc S ≤ 2 * (M.joins univ S).card := by
  unfold joins
  rw [← sum_crosses, cc_eq_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun q _ => hM _ (cls_nonempty _ _) fun h1 => ?_
  rw [cc_eq_card, Fintype.one_lt_card_iff] at hS
  obtain ⟨a, b, hab⟩ := hS
  obtain ⟨v, hv⟩ := cls_nonempty _ a
  obtain ⟨w, hw⟩ := cls_nonempty _ b
  have h2 : v ∈ cls _ q := h1 ▸ mem_univ v
  have h3 : w ∈ cls _ q := h1 ▸ mem_univ w
  rw [mem_cls] at *
  exact hab (by rw [← hv, ← hw, h2, h3])

lemma conn_le_of_subset_inner {r : Setoid V} {S : Finset E} (hS : S ⊆ M.inner r) :
    M.conn S ≤ r := conn_le fun _ he => (mem_filter.1 (hS he)).2

/-- Number of classes. -/
noncomputable def ncl (r : Setoid V) : ℕ := Fintype.card (Quotient r)

lemma ncl_le_cc {r : Setoid V} {S : Finset E} (hS : S ⊆ M.inner r) : ncl r ≤ M.cc S := by
  rw [cc_eq_card]
  exact Fintype.card_le_of_surjective (Quotient.map' (s₁ := M.conn S) (s₂ := r) id
    (fun _ _ h => conn_le_of_subset_inner hS h)) (fun q => by
      induction q using Quotient.inductionOn with | _ v
      exact ⟨Quotient.mk _ v, rfl⟩)

lemma joins_of_tight {h : ℕ} {r : Setoid V} (hr : M.Tight h r) {S : Finset E}
    (hS : S ⊆ M.inner r) : h * (M.cc S - ncl r) ≤ 2 * (M.joins (M.inner r) S).card := by
  have hle := conn_le_of_subset_inner hS
  unfold joins
  rw [← sum_crosses]
  let Q : Finset (Quotient (M.conn S)) :=
    univ.filter fun q => ∃ v ∈ cls _ q, ∃ w ∉ cls _ q, r v w
  have h1 : h * Q.card ≤ ∑ q ∈ Q, ((M.inner r).filter (M.Crosses (cls (M.conn S) q))).card := by
    rw [mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun q hq => ?_
    refine hr _ (cls_nonempty _ _) (fun v hv w hw => hle ?_) (mem_filter.1 hq).2
    exact Quotient.exact ((mem_cls.1 hv).trans (mem_cls.1 hw).symm)
  refine le_trans ?_ (h1.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
  refine Nat.mul_le_mul_left h ?_
  -- the other classes are full classes of `r`
  have h2 : Qᶜ.card ≤ ncl r := by
    unfold ncl
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (Quotient.map' (s₁ := M.conn S) (s₂ := r) id
      (fun _ _ h => hle h)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro p hp q hq hpq
    induction p using Quotient.inductionOn with | _ v
    induction q using Quotient.inductionOn with | _ w
    have hvw : r v w := Quotient.exact hpq
    have hp' := mem_coe.1 hp
    simp only [Q, mem_compl, mem_filter, mem_univ, true_and, not_exists, not_and] at hp'
    have := hp' v (mem_cls.2 rfl) w
    by_contra h3
    exact this (fun h4 => h3 (mem_cls.1 h4).symm) hvw
  have h3 := Finset.card_add_card_compl Q
  rw [cc_eq_card]
  omega

/-- Small sets have large boundary: this is where simple graphs are used. -/
def SmallCut (M : MGraph V E) (d : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A.card ≤ d → d ≤ (univ.filter (M.Crosses A)).card

/-- Few components, or many joining edges. -/
lemma joins_of_smallCut {d : ℕ} (hd : M.SmallCut d) (r : Setoid V) (S : Finset E) :
    d * M.cc S ≤ Fintype.card V + 2 * ((M.inner r)ᶜ).card
      + 2 * (M.joins (M.inner r) S).card := by
  have h1 : 2 * (M.joins univ S).card ≤ 2 * ((M.inner r)ᶜ).card
      + 2 * (M.joins (M.inner r) S).card := by
    have : M.joins univ S ⊆ (M.inner r)ᶜ ∪ M.joins (M.inner r) S := by
      intro e he
      simp only [joins, mem_filter, mem_univ, true_and, mem_union, mem_compl] at *
      tauto
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    omega
  refine le_trans ?_ (by omega : Fintype.card V + 2 * (M.joins univ S).card ≤ _)
  unfold joins
  rw [← sum_crosses, ← sum_card_cls (M.conn S), ← Finset.sum_add_distrib, cc_eq_card,
    ← Finset.card_univ, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun q _ => ?_
  by_cases h : (cls (M.conn S) q).card ≤ d
  · exact (hd _ (cls_nonempty _ _) h).trans (Nat.le_add_left _ _)
  · omega

/-- Same count for the classes of a partition: there are few blocks. -/
lemma ncl_of_smallCut {d : ℕ} (hd : M.SmallCut d) (r : Setoid V) :
    d * ncl r ≤ Fintype.card V + 2 * ((M.inner r)ᶜ).card := by
  have h0 : (univ.filter fun e => ¬ r (M.src e) (M.tgt e)) = (M.inner r)ᶜ := by
    ext e; simp [inner]
  rw [← h0, ← sum_crosses, ← sum_card_cls r, ← Finset.sum_add_distrib, ncl,
    ← Finset.card_univ, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun q _ => ?_
  by_cases h : (cls r q).card ≤ d
  · exact (hd _ (cls_nonempty _ _) h).trans (Nat.le_add_left _ _)
  · omega

/-- Decay of `(cc - m)^p` along an increasing family of graphs `act S`. -/
lemma decay_pow (act J : Finset E → Finset E) (hact : ∀ S T, S ⊆ T → act S ⊆ act T)
    (hJ : ∀ S, ∀ e ∈ J S, e ∉ S ∧ act (insert e S) = insert e (act S) ∧
      ¬ M.conn (act S) (M.src e) (M.tgt e))
    (m : ℕ) {c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hc : ∀ S, m < M.cc (act S) → c * ((M.cc (act S) - m : ℕ) : ℝ) ≤ (J S).card)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    Ex t (fun S => ((M.cc (act S) - m : ℕ) : ℝ) ^ p)
      ≤ Real.exp (-(c * (t - u))) * Ex u (fun S => ((M.cc (act S) - m : ℕ) : ℝ) ^ p) := by
  refine Ex_decay (fun S => ?_) hu hut ht
  have hterm : ∀ e, 0 ≤ ((M.cc (act (S.erase e)) - m : ℕ) : ℝ) ^ p
      - ((M.cc (act (insert e S)) - m : ℕ) : ℝ) ^ p := by
    intro e
    have : M.cc (act (insert e S)) ≤ M.cc (act (S.erase e)) :=
      cc_anti (hact _ _ ((erase_subset _ _).trans (subset_insert _ _)))
    refine sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) _)
  rcases le_or_gt (M.cc (act S)) m with h | h
  · have : M.cc (act S) - m = 0 := by omega
    rw [this]
    simp only [Nat.cast_zero, zero_pow (by omega : p ≠ 0), mul_zero]
    exact Finset.sum_nonneg fun e _ => hterm e
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (J S))
      fun e _ _ => hterm e)
    obtain ⟨k, hk⟩ : ∃ k, M.cc (act S) = m + k + 1 := ⟨M.cc (act S) - m - 1, by omega⟩
    have h1 : ∀ e ∈ J S, (((k + 1 : ℕ) : ℝ)) ^ (p - 1) ≤
        ((M.cc (act (S.erase e)) - m : ℕ) : ℝ) ^ p
          - ((M.cc (act (insert e S)) - m : ℕ) : ℝ) ^ p := by
      intro e he
      obtain ⟨a1, a2, a3⟩ := hJ S e he
      have a4 := cc_insert_of_not_conn a3
      rw [Finset.erase_eq_of_notMem a1, a2,
        show M.cc (insert e (act S)) - m = k by omega, show M.cc (act S) - m = k + 1 by omega]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have : (k : ℝ) ^ q ≤ ((k + 1 : ℕ) : ℝ) ^ q :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
      have h5 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) k)
      rw [pow_succ, pow_succ, Nat.add_sub_cancel]
      push_cast at *
      linarith
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    refine le_trans ?_ h2
    have h3 := hc S h
    rw [show M.cc (act S) - m = k + 1 by omega] at h3 ⊢
    rw [nsmul_eq_mul]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)

end MGraph
end SpanningTree
