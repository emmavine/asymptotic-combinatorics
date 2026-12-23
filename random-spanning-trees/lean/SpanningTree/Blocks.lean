module

public import SpanningTree.Cuts

/-!
# Blocks

`split r A` divides the class of `r` containing `A` into `A` and the rest.  Dividing along cuts with
fewer than `h` edges ends with the partition into `h`-blocks.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree
namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- Divide the classes of `r` along the set `A`. -/
def split (r : Setoid V) (A : Finset V) : Setoid V where
  r v w := r v w ∧ (v ∈ A ↔ w ∈ A)
  iseqv := ⟨fun _ => ⟨r.refl _, Iff.rfl⟩, fun h => ⟨r.symm h.1, h.2.symm⟩,
    fun h h' => ⟨r.trans h.1 h'.1, h.2.trans h'.2⟩⟩

lemma split_iff {r : Setoid V} {A : Finset V} {v w : V} :
    split r A v w ↔ r v w ∧ (v ∈ A ↔ w ∈ A) := Iff.rfl

lemma ncl_split {r : Setoid V} {A : Finset V} (h : ∃ v ∈ A, ∃ w ∉ A, r v w) :
    ncl r + 1 ≤ ncl (split r A) := by
  obtain ⟨v, hv, w, hw, hvw⟩ := h
  unfold ncl
  refine Fintype.card_lt_of_surjective_not_injective
    (Quotient.map' (s₁ := split r A) (s₂ := r) id (fun _ _ h => h.1)) (fun q => ?_) (fun hi => ?_)
  · induction q using Quotient.inductionOn with | _ v
    exact ⟨Quotient.mk _ v, rfl⟩
  · have h1 : (Quotient.mk (split r A) v) = Quotient.mk _ w := hi (Quotient.sound hvw)
    have h2 : split r A v w := Quotient.exact h1
    exact hw (h2.2.1 hv)

lemma inner_compl_split (r : Setoid V) (A : Finset V) :
    ((M.inner (split r A))ᶜ).card
      ≤ ((M.inner r)ᶜ).card + ((M.inner r).filter (M.Crosses A)).card := by
  refine le_trans (Finset.card_le_card fun e he => ?_) (Finset.card_union_le _ _)
  simp only [inner, mem_compl, mem_filter, mem_univ, true_and, split_iff, mem_union,
    Crosses] at *
  tauto

lemma ncl_top [Nonempty V] : ncl (⊤ : Setoid V) = 1 := by
  unfold ncl
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ (Classical.arbitrary V), fun q => ?_⟩
  induction q using Quotient.inductionOn with | _ v
  exact Quotient.sound trivial

lemma inner_top : M.inner (⊤ : Setoid V) = univ := by
  ext e; simp only [inner, mem_filter, mem_univ, true_and, iff_true]; trivial

lemma ncl_pos [Nonempty V] (r : Setoid V) : 1 ≤ ncl r :=
  Fintype.card_pos_iff.2 ⟨Quotient.mk _ (Classical.arbitrary V)⟩

/-- There is a tight partition with few edges between its classes. -/
lemma exists_tight [Nonempty V] (M : MGraph V E) (h : ℕ) :
    ∃ r : Setoid V, M.Tight h r ∧ ((M.inner r)ᶜ).card + h ≤ h * ncl r := by
  have : Finite (Setoid V) := Finite.of_injective (fun r : Setoid V => fun v w => r v w)
    (fun r s h => Setoid.ext fun v w => iff_of_eq (congrFun (congrFun h v) w))
  obtain ⟨r, hr⟩ := Finite.exists_min
    (fun r : Setoid V => (((M.inner r)ᶜ).card : ℤ) - h * ncl r)
  refine ⟨r, fun A hA _ hcut => ?_, ?_⟩
  · by_contra hlt
    have h1 := hr (split r A)
    have h2 := ncl_split hcut
    have h3 := inner_compl_split (M := M) r A
    have h4 : (h : ℤ) * (ncl r + 1) ≤ h * ncl (split r A) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
    have h5 : (h : ℤ) * (ncl r + 1) = h * ncl r + h := by ring
    omega
  · have h1 := hr ⊤
    simp only [ncl_top, inner_top, compl_univ, card_empty] at h1
    have : (((M.inner r)ᶜ).card : ℤ) + h ≤ h * ncl r := by push_cast at h1; linarith
    exact_mod_cast this

lemma conn_inner_of_tight {h : ℕ} (h1 : 1 ≤ h) {r : Setoid V} (hr : M.Tight h r) :
    M.conn (M.inner r) = r := by
  have hle : M.conn (M.inner r) ≤ r := conn_le_of_subset_inner subset_rfl
  refine le_antisymm hle fun v w hvw => ?_
  by_contra hn
  let A := cls (M.conn (M.inner r)) (Quotient.mk _ v)
  have hA : ∀ x, x ∈ A ↔ M.conn (M.inner r) x v := fun x =>
    mem_cls.trans ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have h2 := hr A (cls_nonempty _ _)
    (fun x hx y hy => hle ((M.conn _).trans' ((hA x).1 hx) ((M.conn _).symm' ((hA y).1 hy))))
    ⟨v, (hA v).2 ((M.conn _).refl' v), w, fun h' => hn ((M.conn _).symm' ((hA w).1 h')), hvw⟩
  obtain ⟨e, he⟩ := Finset.card_pos.1 (lt_of_lt_of_le h1 h2)
  rw [mem_filter] at he
  refine he.2 ?_
  have h3 := conn_edge (M := M) he.1
  rw [hA, hA]
  exact ⟨fun h => (M.conn _).trans' ((M.conn _).symm' h3) h, fun h => (M.conn _).trans' h3 h⟩

lemma cc_inner_of_tight {h : ℕ} (h1 : 1 ≤ h) {r : Setoid V} (hr : M.Tight h r) :
    M.cc (M.inner r) = ncl r := by
  rw [cc_eq_card, ncl, conn_inner_of_tight h1 hr]

/-- Comparison of the graph and its quotient. -/
lemma cc_compare {h : ℕ} (h1 : 1 ≤ h) {r : Setoid V} (hr : M.Tight h r) (S : Finset E) :
    M.cc S + ncl r ≤ M.cc (S ∪ M.inner r) + M.cc (S ∩ M.inner r) := by
  have := cc_submod (M := M) (A := S ∩ M.inner r) (B := M.inner r) inter_subset_right S
  rw [cc_inner_of_tight h1 hr, Finset.union_comm (M.inner r),
    Finset.union_eq_right.2 (inter_subset_left : S ∩ M.inner r ⊆ S)] at this
  omega

/-- Number of edges between different classes. -/
noncomputable def nout (M : MGraph V E) (r : Setoid V) : ℕ := ((M.inner r)ᶜ).card

lemma nout_top : M.nout (⊤ : Setoid V) = 0 := by unfold nout; rw [inner_top]; simp

lemma nout_split (r : Setoid V) (A : Finset V) :
    M.nout (split r A) ≤ M.nout r + ((M.inner r).filter (M.Crosses A)).card :=
  inner_compl_split r A

/-- Number of components of the quotient by the classes joined by `I`. -/
noncomputable def qcc (M : MGraph V E) (I S : Finset E) : ℕ := M.cc (S ∪ I)

lemma qcc_univ (I : Finset E) : M.qcc I univ = M.cc univ := by
  unfold qcc; rw [Finset.union_eq_left.2 (Finset.subset_univ _)]

/-! ## Decay inside the blocks and in the quotient -/

/-- Pieces left inside the blocks. -/
noncomputable def pieces (M : MGraph V E) (r : Setoid V) (S : Finset E) : ℕ :=
  M.cc (S ∩ M.inner r) - ncl r

lemma joins_inner_spec (r : Setoid V) (S : Finset E) :
    ∀ e ∈ M.joins (M.inner r) (S ∩ M.inner r), e ∉ S ∧
      (insert e S) ∩ M.inner r = insert e (S ∩ M.inner r) ∧
      ¬ M.conn (S ∩ M.inner r) (M.src e) (M.tgt e) := by
  intro e he
  rw [joins, mem_filter] at he
  exact ⟨fun h => he.2 (conn_edge (mem_inter.2 ⟨h, he.1⟩)),
    Finset.insert_inter_of_mem he.1, he.2⟩

lemma pieces_decay {h : ℕ} {r : Setoid V} (hr : M.Tight h r) {p : ℕ} (hp : 1 ≤ p)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    Ex t (fun S => (M.pieces r S : ℝ) ^ p)
      ≤ Real.exp (-((h : ℝ) / 2 * (t - u))) * Ex u (fun S => (M.pieces r S : ℝ) ^ p) := by
  refine decay_pow (fun S => S ∩ M.inner r) (fun S => M.joins (M.inner r) (S ∩ M.inner r))
    (fun S T h => inter_subset_inter_right h) (fun S => joins_inner_spec r S) (ncl r) hp
    (fun S _ => ?_) hu hut ht
  have := joins_of_tight hr (S := S ∩ M.inner r) inter_subset_right
  have h2 : (h : ℝ) * ((M.cc (S ∩ M.inner r) - ncl r : ℕ) : ℝ)
      ≤ 2 * ((M.joins (M.inner r) (S ∩ M.inner r)).card : ℝ) := by exact_mod_cast this
  linarith

/-- At cost `u` there are only `O(m)` pieces, up to an exponentially small correction. -/
lemma pieces_bound {d m : ℕ} (hd : M.SmallCut d) (r : Setoid V)
    (hm : 2 * (Fintype.card V + 2 * ((M.inner r)ᶜ).card) ≤ d * m) {p : ℕ} (hp : 1 ≤ p)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Ex u (fun S => (M.pieces r S : ℝ) ^ p)
      ≤ 2 ^ p * ((m : ℝ) ^ p + Real.exp (-((d : ℝ) / 4 * u)) * (Fintype.card V : ℝ) ^ p) := by
  have h1 := decay_pow (M := M) (fun S => S ∩ M.inner r)
    (fun S => M.joins (M.inner r) (S ∩ M.inner r))
    (fun S T h => inter_subset_inter_right h) (fun S => joins_inner_spec r S) m
    (c := (d : ℝ) / 4) hp (fun S hS => ?_) le_rfl hu hu1
  · have h2 : Ex 0 (fun S => ((M.cc (S ∩ M.inner r) - m : ℕ) : ℝ) ^ p)
        ≤ (Fintype.card V : ℝ) ^ p := by
      rw [← Ex_const (E := E) 0 ((Fintype.card V : ℝ) ^ p)]
      refine Ex_mono le_rfl zero_le_one fun S => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      exact Nat.cast_le.2 ((Nat.sub_le _ _).trans (cc_le_card _))
    have h3 : ∀ S, (M.pieces r S : ℝ) ^ p
        ≤ 2 ^ p * (m : ℝ) ^ p + 2 ^ p * ((M.cc (S ∩ M.inner r) - m : ℕ) : ℝ) ^ p := by
      intro S
      have a1 : (M.pieces r S : ℝ) ≤ m + ((M.cc (S ∩ M.inner r) - m : ℕ) : ℝ) := by
        have : M.pieces r S ≤ m + (M.cc (S ∩ M.inner r) - m) := by unfold pieces; omega
        exact_mod_cast this
      set y : ℝ := ((M.cc (S ∩ M.inner r) - m : ℕ) : ℝ)
      have hy : 0 ≤ y := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) a1 p).trans ?_
      rw [← mul_pow, ← mul_pow]
      rcases le_total (m : ℝ) y with h | h
      · have : ((m : ℝ) + y) ^ p ≤ (2 * y) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) _
        have : 0 ≤ (2 * (m : ℝ)) ^ p := by positivity
        linarith
      · have : ((m : ℝ) + y) ^ p ≤ (2 * m) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) _
        have : 0 ≤ (2 * y) ^ p := by positivity
        linarith
    refine (Ex_mono hu hu1 h3).trans ?_
    rw [Ex_add, Ex_const, Ex_mul, mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  · have a1 := joins_of_smallCut hd r (S ∩ M.inner r)
    have a2 : m ≤ M.cc (S ∩ M.inner r) := hS.le
    have a3 : d * m ≤ d * M.cc (S ∩ M.inner r) := Nat.mul_le_mul_left _ a2
    have a4 : d * M.cc (S ∩ M.inner r) ≤ 4 * (M.joins (M.inner r) (S ∩ M.inner r)).card := by omega
    have a5 : d * (M.cc (S ∩ M.inner r) - m) ≤ d * M.cc (S ∩ M.inner r) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have a6 : (d : ℝ) * ((M.cc (S ∩ M.inner r) - m : ℕ) : ℝ)
        ≤ 4 * ((M.joins (M.inner r) (S ∩ M.inner r)).card : ℝ) := by exact_mod_cast a5.trans a4
    linarith

/-- If every cut of `M` has at least `h` edges, the quotient is quickly connected. -/
lemma quotient_decay {h : ℕ} (hM : M.CutBound h) (I : Finset E) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ 1) :
    Ex t (fun S => ((M.cc (S ∪ I) - 1 : ℕ) : ℝ))
      ≤ Real.exp (-((h : ℝ) / 2 * t)) * ((M.cc I - 1 : ℕ) : ℝ) := by
  have h1 := decay_pow (M := M) (fun S => S ∪ I) (fun S => M.joins univ (S ∪ I))
    (fun S T h => union_subset_union_left h) (fun S e he => ?_) 1 (c := (h : ℝ) / 2) (p := 1) le_rfl
    (fun S hS => ?_) le_rfl h0 ht
  · simp only [pow_one, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← Ex_const (E := E) 0 ((M.cc I - 1 : ℕ) : ℝ)]
    refine Ex_mono le_rfl zero_le_one fun S => Nat.cast_le.2 (Nat.sub_le_sub_right ?_ _)
    exact cc_anti subset_union_right
  · rw [joins, mem_filter] at he
    exact ⟨fun h => he.2 (conn_edge (mem_union_left _ h)), Finset.insert_union _ _ _, he.2⟩
  · have a1 := joins_of_cutBound hM (S ∪ I) hS
    have a2 : h * (M.cc (S ∪ I) - 1) ≤ h * M.cc (S ∪ I) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have a3 : (h : ℝ) * ((M.cc (S ∪ I) - 1 : ℕ) : ℝ) ≤ 2 * ((M.joins univ (S ∪ I)).card : ℝ) := by
      exact_mod_cast a2.trans a1
    linarith

end MGraph
end SpanningTree
