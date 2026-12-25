module

public import HyperTours.Layers

/-!
# The local rule: truncation and locality (deterministic part of Lemma 6.1)
-/

@[expose] public section

open Finset

namespace HyperTours.Rule

open Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Balls for a neighbour function -/

def ball (N : V → Finset V) : ℕ → V → Finset V
  | 0, v => {v}
  | k + 1, v => insert v ((N v).biUnion (ball N k))

variable {N : V → Finset V}

lemma self_mem_ball (k : ℕ) (v : V) : v ∈ ball N k v := by
  cases k with
  | zero => exact mem_singleton_self v
  | succ k => exact mem_insert_self _ _

lemma ball_mono (k : ℕ) : ∀ v : V, ball N k v ⊆ ball N (k+1) v := by
  induction k with
  | zero =>
    intro v x hx
    have : x = v := mem_singleton.1 hx
    rw [this]; exact self_mem_ball _ _
  | succ k ih =>
    intro v
    refine insert_subset_insert _ ?_
    exact biUnion_mono fun u _ => ih u

lemma ball_step (k : ℕ) : ∀ v x y : V, x ∈ ball N k v → y ∈ N x → y ∈ ball N (k+1) v := by
  induction k with
  | zero =>
    intro v x y hx hy
    have : x = v := mem_singleton.1 hx
    subst this
    exact mem_insert_of_mem (mem_biUnion.2 ⟨y, hy, mem_singleton_self y⟩)
  | succ k ih =>
    intro v x y hx hy
    rcases mem_insert.1 hx with h | h
    · subst h
      exact mem_insert_of_mem (mem_biUnion.2 ⟨y, hy, self_mem_ball _ _⟩)
    · obtain ⟨w, hw, hx'⟩ := mem_biUnion.1 h
      exact mem_insert_of_mem (mem_biUnion.2 ⟨w, hw, ih w x y hx' hy⟩)

lemma ball_symm (hN : ∀ x y, y ∈ N x → x ∈ N y) (k : ℕ) :
    ∀ v x : V, x ∈ ball N k v → v ∈ ball N k x := by
  induction k with
  | zero =>
    intro v x hx
    have : x = v := mem_singleton.1 hx
    subst this; exact hx
  | succ k ih =>
    intro v x hx
    rcases mem_insert.1 hx with h | h
    · subst h; exact self_mem_ball _ _
    · obtain ⟨w, hw, hx'⟩ := mem_biUnion.1 h
      exact ball_step k x w v (ih w x hx') (hN v w hw)

lemma card_ball {D : ℕ} (hD : ∀ v, #(N v) ≤ D) (k : ℕ) : ∀ v : V, #(ball N k v) ≤ (D+1) ^ k := by
  induction k with
  | zero => intro v; simp [ball]
  | succ k ih =>
    intro v
    refine (card_insert_le _ _).trans ?_
    have h1 : #((N v).biUnion (ball N k)) ≤ D * (D+1)^k :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun u _ => ih u).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD v)))
    have h2 : 1 ≤ (D+1)^k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have e : (D+1)^(k+1) = D * (D+1)^k + (D+1)^k := by ring
    omega

/-! ## Locality of the messages -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two weights agree at `x`, up to closed edges. -/
def Same (lam : ℝ) (W1 W2 : Sym2 V → ℝ) (x : V) : Prop :=
  ∀ u ∈ G.neighborFinset x, W1 s(x, u) = W2 s(x, u) ∨ (lam < W1 s(x, u) ∧ lam < W2 s(x, u))

variable {G}

lemma capOrd_congr {ι : Type*} {L : ℝ} {r : ℕ} {S : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ S, f i = g i ∨ (L ≤ f i ∧ L ≤ g i)) : capOrd L r S f = capOrd L r S g := by
  unfold capOrd
  congr 1
  ext x
  refine and_congr_right fun hx => ?_
  have e : {i ∈ S | f i < x} = {i ∈ S | g i < x} := by
    refine filter_congr fun i hi => ?_
    rcases h i hi with h' | ⟨h1, h2⟩
    · rw [h']
    · exact ⟨fun c => absurd (lt_of_lt_of_le c hx) (not_lt.2 h1),
        fun c => absurd (lt_of_lt_of_le c hx) (not_lt.2 h2)⟩
  rw [e]

lemma msg_congr {L : ℝ} (hL : 0 ≤ L) {W1 W2 : Sym2 V → ℝ} (h1 : ∀ e, 0 ≤ W1 e)
    (h2 : ∀ e, 0 ≤ W2 e)
    (hN : ∀ x u, G.Adj x u → (W1 s(x, u) ≤ 2 * L ∨ W2 s(x, u) ≤ 2 * L) → u ∈ N x)
    (k : ℕ) : ∀ (b : Bool) (v u : V), (∀ x ∈ ball N k v, Same G (2*L) W1 W2 x) →
      msg G L 2 W1 k b v u = msg G L 2 W2 k b v u := by
  induction k with
  | zero => intro b v u _; rfl
  | succ k ih =>
    intro b v u hS
    refine capOrd_congr fun u' hu' => ?_
    have hadj : G.Adj v u' := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_of_mem_erase hu')
    have m1 := (msg_mem (G := G) (r := 2) one_le_two hL h1 k (!b) u' v).2
    have m2 := (msg_mem (G := G) (r := 2) one_le_two hL h2 k (!b) u' v).2
    by_cases hc : 2 * L < W1 s(v, u') ∧ 2 * L < W2 s(v, u')
    · exact Or.inr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · left
      have hW : W1 s(v, u') = W2 s(v, u') := by
        rcases hS v (self_mem_ball _ _) u' (mem_of_mem_erase hu') with h | h
        · exact h
        · exact absurd h hc
      have hu : u' ∈ N v := by
        refine hN v u' hadj (Or.inl ?_)
        by_contra h
        exact hc ⟨not_le.1 h, hW ▸ not_le.1 h⟩
      rw [hW, ih (!b) u' v fun x hx => hS x (mem_insert_of_mem (mem_biUnion.2 ⟨u', hu, hx⟩))]

lemma fac_congr {L : ℝ} (hL : 0 ≤ L) {W1 W2 : Sym2 V → ℝ} (h1 : ∀ e, 0 ≤ W1 e)
    (h2 : ∀ e, 0 ≤ W2 e)
    (hN : ∀ x u, G.Adj x u → (W1 s(x, u) ≤ 2 * L ∨ W2 s(x, u) ≤ 2 * L) → u ∈ N x)
    (k : ℕ) {v u : V} (hvu : G.Adj v u)
    (hv : ∀ x ∈ ball N k v, Same G (2*L) W1 W2 x) (hu : ∀ x ∈ ball N k u, Same G (2*L) W1 W2 x) :
    s(v, u) ∈ fac G W1 (msg G L 2 W1 k false) ↔ s(v, u) ∈ fac G W2 (msg G L 2 W2 k false) := by
  have e1 := msg_congr hL h1 h2 hN k false v u hv
  have e2 := msg_congr hL h1 h2 hN k false u v hu
  have hW := hv v (self_mem_ball _ _) u ((SimpleGraph.mem_neighborFinset _ _ _).2 hvu)
  unfold fac
  rw [mem_filter, mem_filter, symF_mk, symF_mk, e1, e2]
  refine and_congr_right fun _ => ?_
  rcases hW with h | ⟨c1, c2⟩
  · rw [h]
  · have m1 := (msg_mem (G := G) (r := 2) one_le_two hL h2 k false v u).2
    have m2 := (msg_mem (G := G) (r := 2) one_le_two hL h2 k false u v).2
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩

/-! ## The truncation -/

variable (G) (Ev : V → Prop) [DecidablePred Ev]

/-- The open neighbours. -/
noncomputable def openNb (lam : ℝ) (W : Sym2 V → ℝ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun u => W s(x, u) ≤ lam

/-- Retained after the even vertices erased their edges. -/
def R1 (lam : ℝ) (Δ : ℕ) (W : Sym2 V → ℝ) (e : Sym2 V) : Prop :=
  W e ≤ lam ∧ ∀ x ∈ e, Ev x → #(openNb G lam W x) ≤ Δ

open Classical in
/-- Retained after both erasures. -/
def Ret (lam : ℝ) (Δ : ℕ) (W : Sym2 V → ℝ) (e : Sym2 V) : Prop :=
  R1 G Ev lam Δ W e ∧ ∀ x ∈ e, ¬ Ev x →
    #((openNb G lam W x).filter fun y => R1 G Ev lam Δ W s(x, y)) ≤ Δ

open Classical in
noncomputable def trunc (lam : ℝ) (Δ : ℕ) (W : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  if W e ≤ lam ∧ ¬ Ret G Ev lam Δ W e then lam + 1 else W e

variable {G Ev} {lam : ℝ} {Δ : ℕ} {W : Sym2 V → ℝ}

lemma trunc_nonneg (hl : 0 ≤ lam) (hW : ∀ e, 0 ≤ W e) (e : Sym2 V) :
    0 ≤ trunc G Ev lam Δ W e := by
  unfold trunc
  split_ifs
  · linarith
  · exact hW e

lemma trunc_le_iff (e : Sym2 V) : trunc G Ev lam Δ W e ≤ lam ↔ Ret G Ev lam Δ W e := by
  unfold trunc
  split_ifs with h
  · exact ⟨fun c => by linarith, fun c => absurd c h.2⟩
  · rw [not_and, not_not] at h
    exact ⟨h, fun c => c.1.1⟩

lemma trunc_eq_of_le {e : Sym2 V} (h : trunc G Ev lam Δ W e ≤ lam) :
    trunc G Ev lam Δ W e = W e := by
  unfold trunc at h ⊢
  split_ifs at h ⊢
  · linarith
  · rfl

/-- The retained graph has degrees at most `Δ`. -/
lemma card_ret (x : V) [DecidablePred fun u => Ret G Ev lam Δ W s(x, u)] :
    #((G.neighborFinset x).filter fun u => Ret G Ev lam Δ W s(x, u)) ≤ Δ := by
  classical
  by_cases hne : ((G.neighborFinset x).filter fun u => Ret G Ev lam Δ W s(x, u)) = ∅
  · rw [hne]; simp
  obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.2 hne
  have h0 := (mem_filter.1 hu0).2
  by_cases hx : Ev x
  · refine le_trans (card_le_card fun u hu => ?_) (h0.1.2 x (Sym2.mem_mk_left _ _) hx)
    rw [mem_filter] at hu
    exact mem_filter.2 ⟨hu.1, hu.2.1.1⟩
  · refine le_trans (card_le_card fun u hu => ?_) (h0.2 x (Sym2.mem_mk_left _ _) hx)
    rw [mem_filter] at hu
    exact mem_filter.2 ⟨mem_filter.2 ⟨hu.1, hu.2.1.1⟩, hu.2.1⟩

/-! ## Changing the costs at one even vertex -/

/-- The partial `2`-factor of the rule. -/
noncomputable def M0 (G : SimpleGraph V) [DecidableRel G.Adj] (Ev : V → Prop) [DecidablePred Ev]
    (L : ℝ) (Δ k : ℕ) (W : Sym2 V → ℝ) : Finset (Sym2 V) :=
  fac G (trunc G Ev (2*L) Δ W) (msg G L 2 (trunc G Ev (2*L) Δ W) (k+1) false)

lemma M0_deg {L : ℝ} (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) (k : ℕ) (v : V) :
    #{e ∈ M0 G Ev L Δ k W | v ∈ e} ≤ 2 :=
  deg_fac_le (bracket_msg one_le_two hL (trunc_nonneg (by linarith) hW) k) one_le_two v

lemma M0_mem {L : ℝ} (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) {k : ℕ} {e : Sym2 V}
    (he : e ∈ M0 G Ev L Δ k W) : e ∈ G.edgeSet ∧ W e ≤ 2 * L := by
  have h1 : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (fac_subset he)
  refine ⟨h1, ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have h2 := (mem_filter.1 he).2
    rw [symF_mk] at h2
    have hW' := trunc_nonneg (G := G) (Ev := Ev) (lam := 2*L) (Δ := Δ) (by linarith) hW
    have m1 := (msg_mem (G := G) (r := 2) one_le_two hL hW' (k+1) false a b).2
    have m2 := (msg_mem (G := G) (r := 2) one_le_two hL hW' (k+1) false b a).2
    have h3 : trunc G Ev (2*L) Δ W s(a, b) ≤ 2 * L := by linarith
    rw [← trunc_eq_of_le h3]; exact h3

/-- Every edge of the graph joins an even and an odd vertex. -/
def Bip (G : SimpleGraph V) (Ev : V → Prop) : Prop := ∀ a b, G.Adj a b → (Ev a ↔ ¬ Ev b)

theorem card_symmDiff_le (hbip : Bip G Ev) {L : ℝ} (hL : 0 ≤ L) {W1 W2 : Sym2 V → ℝ}
    (h1 : ∀ e, 0 ≤ W1 e) (h2 : ∀ e, 0 ≤ W2 e) {v0 : V} (hv0 : Ev v0)
    (hW : ∀ e, v0 ∉ e → W1 e = W2 e) (Δ k : ℕ) :
    #(symmDiff (M0 G Ev L Δ k W1) (M0 G Ev L Δ k W2))
      ≤ 4 * ((1 + 2 * Δ + 2 * Δ * (2 * Δ)) * (2 * Δ + 1) ^ (k+1)) := by
  classical
  set lam := 2 * L with hlam
  have hl : 0 ≤ lam := by linarith
  set T1 := trunc G Ev lam Δ W1 with hT1
  set T2 := trunc G Ev lam Δ W2 with hT2
  set N : V → Finset V := fun x => (G.neighborFinset x).filter
    fun u => Ret G Ev lam Δ W1 s(x, u) ∨ Ret G Ev lam Δ W2 s(x, u) with hN
  have hNsym : ∀ x y, y ∈ N x → x ∈ N y := by
    intro x y h
    simp only [hN, mem_filter, SimpleGraph.mem_neighborFinset] at h ⊢
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  have hNc : ∀ x, #(N x) ≤ 2 * Δ := by
    intro x
    simp only [hN]
    rw [filter_or]
    refine (card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add (card_ret x) (card_ret x)
  set A1 := (G.neighborFinset v0).filter fun y => R1 G Ev lam Δ W1 s(v0, y) with hA1
  set A2 := (G.neighborFinset v0).filter fun y => R1 G Ev lam Δ W2 s(v0, y) with hA2
  have hAc : ∀ (W : Sym2 V → ℝ),
      #((G.neighborFinset v0).filter fun y => R1 G Ev lam Δ W s(v0, y)) ≤ Δ := by
    intro W
    by_cases hne : ((G.neighborFinset v0).filter fun y => R1 G Ev lam Δ W s(v0, y)) = ∅
    · rw [hne]; simp
    obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.2 hne
    refine le_trans (card_le_card fun u hu => ?_)
      ((mem_filter.1 hu0).2.2 v0 (Sym2.mem_mk_left _ _) hv0)
    rw [mem_filter] at hu
    exact mem_filter.2 ⟨hu.1, hu.2.1⟩
  set A := A1 ∪ A2 with hA
  set Z := insert v0 (A ∪ A.biUnion N) with hZ
  have hAcard : #A ≤ 2 * Δ := by
    refine (card_union_le _ _).trans ?_
    rw [two_mul]; exact Nat.add_le_add (hAc W1) (hAc W2)
  have hZc : #Z ≤ 1 + 2 * Δ + 2 * Δ * (2 * Δ) := by
    refine (card_insert_le _ _).trans ?_
    have h3 : #(A.biUnion N) ≤ 2 * Δ * (2 * Δ) :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun u _ => hNc u).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hAcard))
    have := (card_union_le A (A.biUnion N)).trans (Nat.add_le_add hAcard h3)
    omega
  have hret_R1 : ∀ (W : Sym2 V → ℝ) e, Ret G Ev lam Δ W e → R1 G Ev lam Δ W e :=
    fun _ _ h => h.1
  have hZmem : ∀ x, ¬ Same G lam T1 T2 x → x ∈ Z := by
    intro x hx
    unfold Same at hx
    push Not at hx
    obtain ⟨u, hu, hne, hclosed⟩ := hx
    have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
    have hopen : Ret G Ev lam Δ W1 s(x, u) ∨ Ret G Ev lam Δ W2 s(x, u) := by
      by_contra hc
      rw [not_or] at hc
      have c1 : lam < T1 s(x, u) := not_le.1 fun h => hc.1 ((trunc_le_iff _).1 h)
      exact absurd (hclosed c1) (not_le.2 (not_le.1 fun h => hc.2 ((trunc_le_iff _).1 h)))
    have huN : u ∈ N x := mem_filter.2 ⟨hu, hopen⟩
    by_cases hxv : x = v0
    · rw [hxv]; exact mem_insert_self _ _
    by_cases huv : u = v0
    · refine mem_insert_of_mem (mem_union_left _ ?_)
      subst huv
      have hxn : x ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).2 hxu.symm
      rcases hopen with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hxn, by rw [Sym2.eq_swap]; exact hret_R1 _ _ h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hxn, by rw [Sym2.eq_swap]; exact hret_R1 _ _ h⟩)
    have hWxu : W1 s(x, u) = W2 s(x, u) := hW _ (by
      rw [Sym2.mem_iff]
      rintro (h | h)
      exacts [hxv h.symm, huv h.symm])
    -- the odd end of the edge
    have key : ∀ (Wa Wb : Sym2 V → ℝ), (∀ e, v0 ∉ e → Wa e = Wb e) →
        Ret G Ev lam Δ Wa s(x, u) → ¬ Ret G Ev lam Δ Wb s(x, u) →
        ∃ o, o ∈ s(x, u) ∧ o ∈ (G.neighborFinset v0).filter
          fun y => R1 G Ev lam Δ Wb s(v0, y) := by
      intro Wa Wb hab ha hb
      have heven : ∀ z, Ev z → z ≠ v0 → openNb G lam Wa z = openNb G lam Wb z := by
        intro z hz hzv
        refine filter_congr fun y hy => ?_
        have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
        have hyv : y ≠ v0 := fun h => (hbip z y hzy).1 hz (h ▸ hv0)
        rw [hab]
        rw [Sym2.mem_iff]
        rintro (h | h)
        exacts [hzv h.symm, hyv h.symm]
      have hR1b : R1 G Ev lam Δ Wb s(x, u) := by
        have hv0n : v0 ∉ s(x, u) := by
          rw [Sym2.mem_iff]
          rintro (h | h)
          exacts [hxv h.symm, huv h.symm]
        refine ⟨hab _ hv0n ▸ ha.1.1, fun z hz hze => ?_⟩
        have hzv : z ≠ v0 := fun h => hv0n (h ▸ hz)
        rw [← heven z hze hzv]
        exact ha.1.2 z hz hze
      unfold Ret at hb
      rw [not_and] at hb
      have hb' := hb hR1b
      push Not at hb'
      obtain ⟨o, ho, hoE, hobig⟩ := hb'
      refine ⟨o, ho, ?_⟩
      have hasmall := ha.2 o ho hoE
      obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt hasmall hobig)
      rw [mem_filter] at hy hyn
      have hoy : G.Adj o y := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hy.1).1
      have hyE : Ev y := (hbip y o hoy.symm).2 hoE
      have hov : o ≠ v0 := fun h => hoE (h ▸ hv0)
      have hyv : y = v0 := by
        by_contra hyv
        have hv0n : v0 ∉ s(o, y) := by
          rw [Sym2.mem_iff]
          rintro (h | h)
          exacts [hov h.symm, hyv h.symm]
        have hr : R1 G Ev lam Δ Wa s(o, y) := by
          refine ⟨(hab _ hv0n).symm ▸ hy.2.1, fun z hz hze => ?_⟩
          have hzv : z ≠ v0 := fun h => hv0n (h ▸ hz)
          rw [heven z hze hzv]
          exact hy.2.2 z hz hze
        exact hyn ⟨mem_filter.2 ⟨(mem_filter.1 hy.1).1, hr.1⟩, hr⟩
      rw [mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hyv ▸ hoy.symm, ?_⟩
      rw [Sym2.eq_swap, ← hyv]; exact hy.2
    have hdiff : ¬ (Ret G Ev lam Δ W1 s(x, u) ↔ Ret G Ev lam Δ W2 s(x, u)) := by
      intro h
      apply hne
      simp only [hT1, hT2, trunc, hWxu, h]
    have hodd : ∃ o, o ∈ s(x, u) ∧ o ∈ A := by
      by_cases h : Ret G Ev lam Δ W1 s(x, u)
      · have h' : ¬ Ret G Ev lam Δ W2 s(x, u) := fun c => hdiff ⟨fun _ => c, fun _ => h⟩
        obtain ⟨o, ho, hoA⟩ := key W1 W2 hW h h'
        exact ⟨o, ho, mem_union_right _ hoA⟩
      · have h' : Ret G Ev lam Δ W2 s(x, u) := hopen.resolve_left h
        obtain ⟨o, ho, hoA⟩ := key W2 W1 (fun e he => (hW e he).symm) h' h
        exact ⟨o, ho, mem_union_left _ hoA⟩
    obtain ⟨o, ho, hoA⟩ := hodd
    refine mem_insert_of_mem ?_
    rcases Sym2.mem_iff.1 ho with h | h
    · exact mem_union_left _ (h ▸ hoA)
    · exact mem_union_right _ (mem_biUnion.2 ⟨o, hoA, h ▸ hNsym x u huN⟩)
  set Zb := Z.biUnion (ball N (k+1)) with hZb
  set M1 := M0 G Ev L Δ k W1 with hM1
  set M2 := M0 G Ev L Δ k W2 with hM2
  have hsub : symmDiff M1 M2 ⊆ Zb.biUnion fun w =>
      M1.filter (fun e => w ∈ e) ∪ M2.filter (fun e => w ∈ e) := by
    intro e he
    have heG : e ∈ G.edgeSet ∧ (e ∈ M1 ∨ e ∈ M2) := by
      rcases mem_symmDiff.1 he with h | h
      · exact ⟨(M0_mem hL h1 h.1).1, Or.inl h.1⟩
      · exact ⟨(M0_mem hL h2 h.1).1, Or.inr h.1⟩
    have : ∃ w ∈ e, w ∈ Zb := by
      by_contra hc
      push Not at hc
      induction e using Sym2.ind with
      | _ v u =>
        have hvu : G.Adj v u := heG.1
        have hsame : ∀ a, a ∈ s(v, u) → ∀ x ∈ ball N (k+1) a, Same G (2*L) T1 T2 x := by
          intro a ha x hx
          by_contra hs
          exact hc a ha (mem_biUnion.2 ⟨x, hZmem x hs, ball_symm hNsym _ _ _ hx⟩)
        have h := fac_congr (N := N) hL (trunc_nonneg hl h1) (trunc_nonneg hl h2)
          (fun x y hxy ho => mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hxy,
            ho.imp (fun h => (trunc_le_iff _).1 h) fun h => (trunc_le_iff _).1 h⟩)
          (k+1) hvu (hsame v (Sym2.mem_mk_left _ _)) (hsame u (Sym2.mem_mk_right _ _))
        rcases mem_symmDiff.1 he with h' | h'
        · exact h'.2 (h.1 h'.1)
        · exact h'.2 (h.2 h'.1)
    obtain ⟨w, hw, hwZ⟩ := this
    refine mem_biUnion.2 ⟨w, hwZ, ?_⟩
    rcases heG.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨h, hw⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h, hw⟩)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have h4 : ∀ w ∈ Zb, #(M1.filter (fun e => w ∈ e) ∪ M2.filter (fun e => w ∈ e)) ≤ 4 :=
    fun w _ => (card_union_le _ _).trans (Nat.add_le_add (M0_deg hL h1 k w) (M0_deg hL h2 k w))
  refine (sum_le_card_nsmul _ _ _ h4).trans ?_
  rw [smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left _ (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun z _ => card_ball hNc (k+1) z).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hZc

end HyperTours.Rule
