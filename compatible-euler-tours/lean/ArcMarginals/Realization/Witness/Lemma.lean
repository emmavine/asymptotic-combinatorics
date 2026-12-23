module

public import ArcMarginals.Realization.Witness.Process

@[expose] public section

/-!
# The local lemma for replacements

`witness_law`: there is a joint law of (initial configuration, final configuration, touched sites), obtained by
successive actions, with a density bound and a bound on the touched sites.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset Filter Topology Toolbox.Landmarks

noncomputable section

variable {V C A : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A]
  [DecidableEq A]

/-! ## Sums over sets of marked sites -/

lemma sum_cover (supp : A → Finset V) (w : V → ℝ) (w0 : ∀ v, 0 ≤ w v) (M : Finset V)
    (K : Finset A) (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (supp a) (supp b)) :
    ∑ J ∈ (K.biUnion supp ∪ M).powerset.filter (fun J => ∀ a ∈ K, ¬ Disjoint (supp a) J),
        ∏ v ∈ J, w v
      ≤ (∏ a ∈ K, (∏ v ∈ supp a, (1 + w v) - 1)) * ∏ v ∈ M, (1 + w v) := by
  classical
  have pos : ∀ J : Finset V, 0 ≤ ∏ v ∈ J, w v := fun J => prod_nonneg fun v _ => w0 v
  induction K using Finset.induction with
  | empty =>
    rw [biUnion_empty, empty_union, prod_empty, one_mul, prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => pos J
  | insert r K hr ih =>
    have hK' : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (supp a) (supp b) := fun a ha b hb =>
      hK a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    set L := (insert r K).biUnion supp ∪ M with hL
    set T := L.powerset.filter (fun J => ∀ a ∈ insert r K, ¬ Disjoint (supp a) J) with hT
    set T1 := (supp r).powerset.erase ∅ with hT1
    set T2 := (K.biUnion supp ∪ M).powerset.filter (fun J => ∀ a ∈ K, ¬ Disjoint (supp a) J) with hT2
    set φ : Finset V → Finset V × Finset V := fun J => (J ∩ supp r, J \ supp r) with hφ
    have inj : Set.InjOn φ (T : Set (Finset V)) := by
      intro J _ J' _ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← sdiff_union_inter J (supp r), ← sdiff_union_inter J' (supp r), e1, e2]
    have maps : T.image φ ⊆ T1 ×ˢ T2 := by
      intro q hq
      obtain ⟨J, hJ, rfl⟩ := mem_image.1 hq
      obtain ⟨hJL, hm⟩ := mem_filter.1 hJ
      rw [mem_powerset] at hJL
      refine mem_product.2 ⟨mem_erase.2 ⟨fun c => ?_, mem_powerset.2 inter_subset_right⟩,
        mem_filter.2 ⟨mem_powerset.2 fun v hv => ?_, fun a ha => ?_⟩⟩
      · exact hm r (mem_insert_self _ _) (disjoint_iff_inter_eq_empty.2 (by rw [inter_comm]; exact c))
      · obtain ⟨vJ, vr⟩ := mem_sdiff.1 hv
        have := hJL vJ
        rw [hL, biUnion_insert, union_assoc, mem_union] at this
        exact this.resolve_left vr
      · obtain ⟨x, xa, xJ⟩ := not_disjoint_iff.1 (hm a (mem_insert_of_mem ha))
        refine not_disjoint_iff.2 ⟨x, xa, mem_sdiff.2 ⟨xJ, fun xr => ?_⟩⟩
        have ne : a ≠ r := fun c => hr (c ▸ ha)
        exact disjoint_left.1 (hK a (mem_insert_of_mem ha) r (mem_insert_self _ _) ne) xa xr
    have val : ∀ J ∈ T, ∏ v ∈ J, w v = (fun q : Finset V × Finset V =>
        (∏ v ∈ q.1, w v) * ∏ v ∈ q.2, w v) (φ J) := by
      intro J _
      exact (prod_inter_mul_prod_sdiff J (supp r) w).symm
    have s1 : ∑ J ∈ T1, ∏ v ∈ J, w v = ∏ v ∈ supp r, (1 + w v) - 1 := by
      rw [prod_one_add, hT1, sum_erase_eq_sub (empty_mem_powerset _), prod_empty]
    rw [sum_congr rfl val, ← sum_image (f := fun q : Finset V × Finset V =>
      (∏ v ∈ q.1, w v) * ∏ v ∈ q.2, w v) inj]
    refine (sum_le_sum_of_subset_of_nonneg maps fun q _ _ => mul_nonneg (pos _) (pos _)).trans ?_
    rw [sum_product]
    dsimp only
    rw [← sum_mul_sum, s1, prod_insert hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left (ih hK') (sub_nonneg.2 ?_)
    exact one_le_prod₀ fun v _ => by linarith [w0 v]

lemma prod_biUnion_le_prod (supp : A → Finset V) (f : V → ℝ) (f1 : ∀ v, 1 ≤ f v)
    (H : Finset (ℕ × A)) :
    ∏ v ∈ H.biUnion (fun x => supp x.2), f v ≤ ∏ x ∈ H, ∏ v ∈ supp x.2, f v := by
  induction H using Finset.induction with
  | empty => simp
  | insert x H hx ih =>
    have f0 : ∀ v, 0 ≤ f v := fun v => zero_le_one.trans (f1 v)
    rw [biUnion_insert, prod_insert hx]
    have h1 : ∏ v ∈ supp x.2 ∪ H.biUnion (fun x => supp x.2), f v
        ≤ (∏ v ∈ supp x.2, f v) * ∏ v ∈ H.biUnion (fun x => supp x.2), f v := by
      rw [← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ => f0 v) (one_le_prod₀ fun v _ => f1 v)
    exact h1.trans (mul_le_mul_of_nonneg_left ih (prod_nonneg fun v _ => f0 v))

/-! ## The lemma -/

/-- The hypotheses of the local lemma for replacements. -/
structure Hyp (S : Sys V C A) (mu : (V → C) → ℝ) (p : A → ℝ) (kap : (V → C) → A → ℝ)
    (ind : (V → C) → V) (good : (V → C) → Prop) (s : ℕ) (G : ℝ) : Prop where
  ne : S.Om.Nonempty
  mupos : ∀ w ∈ S.Om, 0 < mu w
  hidx : ∀ a, S.idx a ∈ S.supp a
  hcard : ∀ a, (S.supp a).card ≤ s
  p0 : ∀ a, 0 ≤ p a
  hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om
  kap0 : ∀ w ∈ S.Om, ¬ good w → ∀ a, 0 ≤ kap w a
  kap1 : ∀ w ∈ S.Om, ¬ good w → ∑ a, kap w a = 1
  kapS : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≠ 0 → app S a w ∧ S.idx a = ind w
  kapp : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≤ p a
  G0 : 0 ≤ G
  hG : GammaLE S mu p G
  small : 16 * (s : ℝ) * G ≤ 1

/-- The conclusion of the local lemma for replacements. `J (x, y, T)`: start at `x`, end at `y`, `T` the touched sites. -/
structure WitnessLaw (S : Sys V C A) (mu : (V → C) → ℝ) (p : A → ℝ) (good : (V → C) → Prop)
    (s : ℕ) (G : ℝ) (J : (V → C) × (V → C) × Finset V → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ J o
  total : ∑ o, J o = 1
  /-- the initial configuration has the law `mu` conditioned on `Ω` -/
  initial : ∀ x, ∑ o, (if o.1 = x then J o else 0)
      = if x ∈ S.Om then mu x / ∑ z ∈ S.Om, mu z else 0
  /-- the run ends in a good configuration of `Ω`, equal to the initial one off the touched sites -/
  supp : ∀ o, J o ≠ 0 → o.1 ∈ S.Om ∧ o.2.1 ∈ S.Om ∧ good o.2.1 ∧ (∀ v ∉ o.2.2, o.2.1 v = o.1 v) ∧
      ∀ v ∈ o.2.2, ∃ a, v ∈ S.supp a ∧ p a ≠ 0
  /-- The density bound; `U` is any set containing the indices of the actions (`univ` for instance) -/
  density : ∀ U : Finset V, (∀ a, S.idx a ∈ U) → ∀ y, ∑ o, (if o.2.1 = y then J o else 0)
      ≤ if y ∈ S.Om then
          mu y / (∑ z ∈ S.Om, mu z) * Real.exp (2 * G * U.card) else 0
  /-- The touched-site bound. -/
  touched : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1 / (2 * (s : ℝ))) →
      ∑ o, J o * ∏ v ∈ o.2.2, (1 + w v) ≤ ∏ v, (1 + 4 * G * w v)

variable {S : Sys V C A} {mu : (V → C) → ℝ} {p : A → ℝ} {kap : (V → C) → A → ℝ}
  {ind : (V → C) → V} {good : (V → C) → Prop} {s : ℕ} {G : ℝ}

lemma Hyp.kernel (H : Hyp S mu p kap ind good s G) : Kernel S kap good :=
  ⟨H.hclos, H.kap0, H.kap1, fun w hw hb a ha => (H.kapS w hw hb a ha).1⟩

lemma Hyp.four (H : Hyp S mu p kap ind good s G) : 4 * (s : ℝ) * G < 1 := by
  have := H.small
  have h0 : 0 ≤ (s : ℝ) * G := mul_nonneg (Nat.cast_nonneg _) H.G0
  nlinarith

/-- All the flat layered heaps of depth smaller than `N`. -/
def Heaps (S : Sys V C A) (N : ℕ) : Finset (Heap A) :=
  open Classical in ((range N ×ˢ (univ : Finset A)).powerset).filter fun H => Flat S H ∧ Layered S H

lemma heapJ_mem_Heaps (J : Finset V) (u : List A) {N : ℕ} (h : u.length ≤ N) :
    heapJ S J u ∈ Heaps S N := by
  classical
  have sh := heapJ_shape (S := S) J u
  refine mem_filter.2 ⟨mem_powerset.2 fun x hx => ?_, sh.flat, sh.layered⟩
  exact mem_product.2 ⟨mem_range.2 ((sh.depth x hx).trans_le h), mem_univ _⟩

lemma mem_Heaps {N : ℕ} {H : Heap A} (h : H ∈ Heaps S N) : Flat S H ∧ Layered S H := by
  classical
  exact (mem_filter.1 h).2

/-- Backward sum: from a bound for each final configuration to a bound over the initial ones. -/
lemma back (H : Hyp S mu p kap ind good s G) (W : Heap A → ℝ) (W0 : ∀ R, 0 ≤ W R) (B : ℝ) (N : ℕ)
    (hz : ∀ z ∈ S.Om, ∀ (pre : Heap A → V → C) (I : Finset (Heap A)),
      (∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z) →
      ∑ R ∈ I, W R * mu (pre R) ≤ mu z * B) :
    (∀ z ∈ S.Om, ∑ R ∈ Heaps S N, ∑ x ∈ S.Om,
        (open Classical in if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) ≤ mu z * B) ∧
    ∑ x ∈ S.Om, mu x * ∑ R ∈ Heaps S N,
        (open Classical in if ∃ z, Toolbox.Landmarks.Real S R x z then W R else 0)
      ≤ (∑ z ∈ S.Om, mu z) * B := by
  classical
  have at_z : ∀ z ∈ S.Om, ∑ R ∈ Heaps S N, ∑ x ∈ S.Om,
      (if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) ≤ mu z * B := by
    intro z hzm
    set I := (Heaps S N).filter fun R => ∃ x ∈ S.Om, Toolbox.Landmarks.Real S R x z with hI
    have ex : ∀ R ∈ I, ∃ x, x ∈ S.Om ∧ Toolbox.Landmarks.Real S R x z := fun R hR =>
      (mem_filter.1 hR).2
    obtain ⟨x0, _⟩ := H.ne
    have : Nonempty (V → C) := ⟨x0⟩
    choose! pre hpre hreal using ex
    have key := hz z hzm pre I fun R hR => by
      have := mem_Heaps (mem_filter.1 hR).1
      exact ⟨this.1, this.2, hpre R hR, hreal R hR⟩
    refine le_trans (le_of_eq ?_) key
    rw [hI, sum_filter]
    refine sum_congr rfl fun R hR => ?_
    split_ifs with h
    · have hRI : R ∈ I := mem_filter.2 ⟨hR, h⟩
      rw [sum_eq_single (pre R)]
      · rw [if_pos (hreal R hRI), mul_comm]
      · intro x hx ne
        rw [if_neg]
        intro r
        exact ne (real_unique H.hclos _ R x (pre R) z rfl (mem_Heaps hR).1 hx (hpre R hRI) r
          (hreal R hRI))
      · exact fun c => absurd (hpre R hRI) c
    · exact sum_eq_zero fun x hx => if_neg fun r => h ⟨x, hx, r⟩
  refine ⟨at_z, ?_⟩
  have step : ∀ x ∈ S.Om, mu x * ∑ R ∈ Heaps S N,
        (if ∃ z, Toolbox.Landmarks.Real S R x z then W R else 0)
      ≤ ∑ z ∈ S.Om, ∑ R ∈ Heaps S N,
          (if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) := by
    intro x hx
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun R _ => ?_
    have nn : ∀ z ∈ S.Om, 0 ≤ (if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) := by
      intro z _
      split_ifs
      exacts [mul_nonneg (H.mupos x hx).le (W0 R), le_rfl]
    split_ifs with h
    · obtain ⟨z, r⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum nn (r.mem_Om hx))
      rw [if_pos r]
    · rw [mul_zero]; exact sum_nonneg nn
  refine (sum_le_sum step).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun z hzm => ?_
  rw [sum_comm]
  exact at_z z hzm

/-- The bound over the heaps ending at `z`, all elements weighing `p`. -/
lemma at_final (H : Hyp S mu p kap ind good s G) (U : Finset V) (hU : ∀ a, S.idx a ∈ U) :
    ∀ z ∈ S.Om, ∀ (pre : Heap A → V → C) (I : Finset (Heap A)),
      (∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z) →
      ∑ R ∈ I, (∏ x ∈ R, p x.2) * mu (pre R) ≤ mu z * (1 + 2 * G) ^ U.card := by
  intro z hz pre I hI
  obtain ⟨J, good', bnd⟩ := heap_sum H.mupos H.hclos H.hcard p p H.p0 H.p0 H.G0 H.hG H.four
    z hz pre I hI
  simp only [ite_self] at bnd
  refine bnd.trans ?_
  set c : V → A → ℝ := fun u a => if u = S.idx a then 2 * p a else 0 with hc
  have factor : ∀ a, ∑ u ∈ U ∩ S.supp a, c u a = 2 * p a := by
    intro a
    rw [hc]
    simp only
    rw [sum_ite_eq' (U ∩ S.supp a) (S.idx a) (fun _ => 2 * p a),
      if_pos (mem_inter.2 ⟨hU a, H.hidx a⟩)]
  have F := sum_good H.mupos c (fun u a => by
      simp only [hc]; split_ifs
      exacts [by linarith [H.p0 a], le_rfl])
    (fun _ => 2 * G) (fun _ => by linarith [H.G0])
    (fun v z hz F hF => by
      have h1 : ∑ a ∈ F, c v a * mu (undo S a z) ≤ ∑ a ∈ F, 2 * (p a * mu (undo S a z)) := by
        refine sum_le_sum fun a ha => ?_
        have m0 := (H.mupos _ (hF a ha).2.2).le
        simp only [hc]
        split_ifs
        · exact le_of_eq (by ring)
        · rw [zero_mul]; exact mul_nonneg zero_le_two (mul_nonneg (H.p0 a) m0)
      rw [← mul_sum] at h1
      have h2 := H.hG v z hz F hF
      linarith)
    U z hz J good'
  simp only [factor] at F
  rwa [prod_const] at F

/-- A run of the process has a given heap with probability at most the product of its weights. -/
lemma run_heap (H : Hyp S mu p kap ind good s G) (h : (V → C) → ℝ) (h0 : ∀ w, 0 ≤ h w)
    (h1 : ∀ w, h w ≤ 1) (J : Finset V) (T : ℕ) (x : V → C) (hx : x ∈ S.Om) (R : Heap A)
    (hR : Flat S R) (Q : List A → Prop) [DecidablePred Q] (Real' : Prop) [Decidable Real']
    (hQ : ∀ u, Legal S x u → heapJ S J u = R → Q u → Real') :
    proc S kap good h T x (fun u => if heapJ S J u = R ∧ Q u then 1 else 0)
      ≤ if Real' then ∏ y ∈ R, p y.2 else 0 := by
  classical
  have K := H.kernel
  split_ifs with hr
  · refine le_trans (proc_mono K h0 T x hx _ _ fun u _ _ => ?_)
      (consume K h0 h1 p H.p0 ind H.hidx (fun w hw hb a ha => (H.kapS w hw hb a ha).2) H.kapp T x hx
        R hR)
    by_cases e : heapJ S J u = R ∧ Q u
    · rw [if_pos e, if_pos (e.1 ▸ heapJ_Cons H.hidx J u)]
    · rw [if_neg e]; split_ifs <;> norm_num
  · refine le_trans (proc_mono K h0 T x hx _ (fun _ => 0) fun u _ hl => ?_) (le_of_eq (proc_zero T x))
    rw [if_neg]
    exact fun e => hr (hQ u hl e.1 e.2)

/-! ### Termination -/

lemma proc_le_one (H : Hyp S mu p kap ind good s G) (h : (V → C) → ℝ) (h0 : ∀ w, 0 ≤ h w)
    (h1 : ∀ w, h w ≤ 1) : ∀ T, ∀ w ∈ S.Om, ∀ g : List A → ℝ, (∀ u, g u ≤ 1) →
      proc S kap good h T w g ≤ 1 := by
  intro T w hw g hg
  have := consume H.kernel h0 h1 p H.p0 ind H.hidx (fun w hw hb a ha => (H.kapS w hw hb a ha).2)
    H.kapp T w hw ∅ (fun x hx => absurd hx (notMem_empty _))
  rw [prod_empty] at this
  refine le_trans (proc_mono H.kernel h0 T w hw _ _ fun u _ _ => ?_) this
  have c : ∀ v : List A, Toolbox.Landmarks.Cons S (∅ : Heap A) v := by
    intro v; cases v
    exacts [rfl, Or.inl rfl]
  rw [if_pos (c u)]
  exact hg u

/-- Probability of making at least `t` steps. -/
def reach (S : Sys V C A) (kap : (V → C) → A → ℝ) (good : (V → C) → Prop) (t : ℕ) (w : V → C) : ℝ :=
  proc S kap good (fun _ => 1) t w fun u => if u.length = t then 1 else 0

lemma reach_anti (H : Hyp S mu p kap ind good s G) :
    ∀ t, ∀ w ∈ S.Om, reach S kap good (t + 1) w ≤ reach S kap good t w := by
  intro t
  induction t with
  | zero =>
    intro w hw
    have : reach S kap good 0 w = 1 := by simp [reach, proc]
    rw [this]
    exact proc_le_one H _ (fun _ => zero_le_one) (fun _ => le_rfl) _ w hw _ fun u => by
      split_ifs <;> norm_num
  | succ t ih =>
    intro w hw
    by_cases hg : good w
    · unfold reach
      rw [proc_succ_good _ hg, proc_succ_good _ hg]
      simp
    have e : ∀ n, reach S kap good (n + 1) w = ∑ a, kap w a * reach S kap good n (act S a w) := by
      intro n
      unfold reach
      rw [proc_succ_bad _ hg]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
    rw [e, e]
    refine sum_le_sum fun a _ => ?_
    by_cases hk : kap w a = 0
    · simp [hk]
    exact mul_le_mul_of_nonneg_left (ih _ (H.hclos a w hw (H.kapS w hw hg a hk).1)) (H.kap0 w hw hg a)

open Classical in
/-- Weight of the runs which have stopped. -/
def stopped (good : (V → C) → Prop) (w : V → C) : ℝ := if good w then 1 else 0

lemma stopped0 (w : V → C) : 0 ≤ stopped good w := by unfold stopped; split_ifs <;> norm_num

lemma stopped1 (w : V → C) : stopped good w ≤ 1 := by unfold stopped; split_ifs <;> norm_num

lemma alive_le_reach (H : Hyp S mu p kap ind good s G) :
    ∀ t, ∀ w ∈ S.Om,
      1 - proc S kap good (stopped good) t w (fun _ => 1) ≤ reach S kap good t w := by
  intro t
  induction t with
  | zero =>
    intro w _
    have : reach S kap good 0 w = 1 := by simp [reach, proc]
    rw [this]
    have : proc S kap good (stopped good) 0 w (fun _ => 1) = stopped good w := by simp [proc]
    rw [this]
    linarith [stopped0 (good := good) w]
  | succ t ih =>
    intro w hw
    by_cases hg : good w
    · rw [proc_succ_good _ hg, sub_self]
      unfold reach
      rw [proc_succ_good _ hg]
      simp
    have e : reach S kap good (t + 1) w = ∑ a, kap w a * reach S kap good t (act S a w) := by
      unfold reach
      rw [proc_succ_bad _ hg]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
    have one : (1 : ℝ) = ∑ a, kap w a := (H.kap1 w hw hg).symm
    rw [proc_succ_bad _ hg, e]
    conv_lhs => arg 1; rw [one]
    rw [← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    by_cases hk : kap w a = 0
    · simp [hk]
    have h := mul_le_mul_of_nonneg_left (ih _ (H.hclos a w hw (H.kapS w hw hg a hk).1))
      (H.kap0 w hw hg a)
    rwa [mul_sub, mul_one] at h

lemma sum_reach (H : Hyp S mu p kap ind good s G) (N : ℕ) :
    ∑ t ∈ range N, ∑ x ∈ S.Om, mu x * reach S kap good t x
      ≤ (∑ z ∈ S.Om, mu z) * (1 + 2 * G) ^ Fintype.card V := by
  rw [← card_univ]
  classical
  have W0 : ∀ R : Heap A, 0 ≤ ∏ x ∈ R, p x.2 := fun R => prod_nonneg fun _ _ => H.p0 _
  refine le_trans ?_ (back H _ W0 _ N (at_final H univ fun _ => mem_univ _)).2
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (H.mupos x hx).le
  have one : ∀ t ∈ range N, reach S kap good t x ≤ ∑ R ∈ Heaps S N,
      if R.card = t then (if ∃ z, Toolbox.Landmarks.Real S R x z then ∏ y ∈ R, p y.2 else 0)
        else 0 := by
    intro t ht
    have h1 : reach S kap good t x ≤ proc S kap good (fun _ => 1) t x (fun u => ∑ R ∈ Heaps S N,
        if R.card = t then (if heapJ S univ u = R ∧ True then 1 else 0) else 0) := by
      refine proc_mono H.kernel (fun _ => zero_le_one) t x hx _ _ fun u hu _ => ?_
      have nn : ∀ R ∈ Heaps S N, (0 : ℝ) ≤
          if R.card = t then (if heapJ S univ u = R ∧ True then 1 else 0) else 0 := by
        intro R _; split_ifs <;> norm_num
      split_ifs with hl
      swap
      · exact sum_nonneg nn
      have mem := heapJ_mem_Heaps (S := S) univ u (N := N) (by
        have := mem_range.1 ht; omega)
      refine le_trans (le_of_eq ?_) (single_le_sum nn mem)
      rw [if_pos (by rw [heapJ_univ_card H.hidx, hl]), if_pos ⟨rfl, trivial⟩]
    rw [proc_sum] at h1
    refine h1.trans (sum_le_sum fun R hR => ?_)
    by_cases hc : R.card = t
    · simp only [if_pos hc]
      refine run_heap H (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl) univ t x hx R
        (mem_Heaps hR).1 (fun _ => True) (∃ z, Toolbox.Landmarks.Real S R x z) fun u hl he _ => ?_
      obtain ⟨z, r, _⟩ := heapJ_real H.hidx H.hclos univ u x hx hl
      exact ⟨z, he ▸ r⟩
    · simp only [if_neg hc, proc_zero, le_refl]
  refine (sum_le_sum one).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun R _ => ?_
  rw [sum_ite_eq (range N) R.card]
  split_ifs <;> first | exact le_rfl | exact W0 R

/-! ### The law -/

lemma proc_le_succ (H : Hyp S mu p kap ind good s G) (g : List A → ℝ) (g0 : ∀ u, 0 ≤ g u) :
    ∀ T, ∀ w ∈ S.Om, proc S kap good (stopped good) T w g
      ≤ proc S kap good (stopped good) (T + 1) w g := by
  intro T
  induction T generalizing g with
  | zero =>
    intro w hw
    by_cases hg : good w
    · rw [proc_succ_good _ hg]
      simp [proc, stopped, hg]
    have : proc S kap good (stopped good) 0 w g = 0 := by simp [proc, stopped, hg]
    rw [this]
    exact proc_nonneg H.kernel stopped0 _ hw g g0
  | succ T ih =>
    intro w hw
    by_cases hg : good w
    · rw [proc_succ_good _ hg, proc_succ_good _ hg]
    rw [proc_succ_bad _ hg, proc_succ_bad _ hg]
    refine sum_le_sum fun a _ => ?_
    by_cases hk : kap w a = 0
    · simp [hk]
    exact mul_le_mul_of_nonneg_left (ih (fun u => g (a :: u)) (fun u => g0 _) _
      (H.hclos a w hw (H.kapS w hw hg a hk).1)) (H.kap0 w hw hg a)

/-- complete. -/
theorem witness_law (H : Hyp S mu p kap ind good s G) : ∃ J, WitnessLaw S mu p good s G J := by
  classical
  set M := ∑ z ∈ S.Om, mu z with hM
  have M0 : 0 < M := sum_pos H.mupos H.ne
  have K := H.kernel
  set E : ℕ → (V → C) → (List A → ℝ) → ℝ := fun T x g => proc S kap good (stopped good) T x g
    with hE
  set out : (V → C) → List A → (V → C) × Finset V := fun x u => (fin S x u, Witness.touched S u)
    with hout
  set JT : ℕ → (V → C) × (V → C) × Finset V → ℝ := fun T o =>
    if o.1 ∈ S.Om then mu o.1 / M * E T o.1 (fun u => if out o.1 u = o.2 then 1 else 0) else 0
    with hJT
  have coef : ∀ x ∈ S.Om, 0 ≤ mu x / M := fun x hx => div_nonneg (H.mupos x hx).le M0.le
  have JT0 : ∀ T o, 0 ≤ JT T o := by
    intro T o
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_nonneg (coef _ h) (proc_nonneg K stopped0 _ h _ fun u => by split_ifs <;> norm_num)
  have mono : ∀ o, Monotone fun T => JT T o := by
    intro o
    refine monotone_nat_of_le_succ fun T => ?_
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (proc_le_succ H _ (fun u => by split_ifs <;> norm_num) T _ h)
      (coef _ h)
  have bdd : ∀ o, BddAbove (Set.range fun T => JT T o) := by
    intro o
    refine ⟨if o.1 ∈ S.Om then mu o.1 / M else 0, ?_⟩
    rintro _ ⟨T, rfl⟩
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_le_of_le_one_right (coef _ h) (proc_le_one H _ stopped0 stopped1 _ _ h _
      fun u => by split_ifs <;> norm_num)
  set J := fun o => ⨆ T, JT T o with hJ
  have lim : ∀ o, Tendsto (fun T => JT T o) atTop (𝓝 (J o)) := fun o =>
    tendsto_atTop_ciSup (mono o) (bdd o)
  have le_J : ∀ T o, JT T o ≤ J o := fun T o => le_ciSup (bdd o) T
  have J0 : ∀ o, 0 ≤ J o := fun o => (JT0 0 o).trans (le_J 0 o)
  have limF : ∀ F : (V → C) × (V → C) × Finset V → ℝ,
      Tendsto (fun T => ∑ o, JT T o * F o) atTop (𝓝 (∑ o, J o * F o)) := fun F =>
    tendsto_finsetSum _ fun o _ => (lim o).mul_const _
  -- expectations
  have expect : ∀ T (F : (V → C) × (V → C) × Finset V → ℝ),
      ∑ o, JT T o * F o = ∑ x ∈ S.Om, mu x / M * E T x (fun u => F (x, out x u)) := by
    intro T F
    have e1 : ∀ x, ∑ t : (V → C) × Finset V, JT T (x, t) * F (x, t)
        = if x ∈ S.Om then mu x / M * E T x (fun u => F (x, out x u)) else 0 := by
      intro x
      simp only [hJT]
      split_ifs with h
      swap
      · simp
      have e2 : (fun u => F (x, out x u))
          = fun u => ∑ t : (V → C) × Finset V, F (x, t) * (if out x u = t then 1 else 0) := by
        funext u
        simp [mul_ite, sum_ite_eq]
      rw [e2]
      simp only [hE]
      rw [proc_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [proc_mul]; ring
    rw [Fintype.sum_prod_type]
    simp only [e1]
    rw [sum_ite_mem, univ_inter]
  have bound : ∀ (F : (V → C) × (V → C) × Finset V → ℝ) (B : ℝ),
      (∀ T, ∑ x ∈ S.Om, mu x / M * E T x (fun u => F (x, out x u)) ≤ B) → ∑ o, J o * F o ≤ B := by
    intro F B h
    exact le_of_tendsto' (limF F) fun T => by rw [expect]; exact h T
  -- total mass
  have sum_mu : ∑ x ∈ S.Om, mu x / M = 1 := by rw [← sum_div, div_self M0.ne']
  have low' : ∀ N : ℕ, 0 < N →
      1 - (1 + 2 * G) ^ Fintype.card V / N ≤ ∑ o, JT N o * 1 := by
    intro N hN
    have h1 : ∀ t ∈ range N, ∑ x ∈ S.Om, mu x * reach S kap good N x
        ≤ ∑ x ∈ S.Om, mu x * reach S kap good t x := by
      intro t ht
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (H.mupos x hx).le
      have : Antitone fun n => reach S kap good n x :=
        antitone_nat_of_succ_le fun n => reach_anti H n x hx
      exact this (mem_range.1 ht).le
    have h2 := (sum_le_sum h1).trans (sum_reach H N)
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have h3 : ∑ x ∈ S.Om, mu x / M * reach S kap good N x
        ≤ (1 + 2 * G) ^ Fintype.card V / N := by
      have e : ∑ x ∈ S.Om, mu x / M * reach S kap good N x
          = (∑ x ∈ S.Om, mu x * reach S kap good N x) / M := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by ring
      rw [e, div_le_div_iff₀ M0 (by exact_mod_cast hN)]
      linarith
    have h4 : ∑ x ∈ S.Om, mu x / M * (1 - E N x fun _ => 1)
        ≤ ∑ x ∈ S.Om, mu x / M * reach S kap good N x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (alive_le_reach H N x hx) (coef x hx)
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_mu] at h4
    rw [expect N fun _ => 1]
    linarith
  have total : ∑ o, J o = 1 := by
    have up' : ∑ o, J o * 1 ≤ 1 := by
      refine bound _ _ fun T => ?_
      refine le_trans (sum_le_sum fun x hx => ?_) sum_mu.le
      exact mul_le_of_le_one_right (coef x hx)
        (proc_le_one H _ stopped0 stopped1 _ _ hx _ fun _ => le_rfl)
    have dn : (1 : ℝ) ≤ ∑ o, J o * 1 := by
      have t : Tendsto (fun N : ℕ => 1 - (1 + 2 * G) ^ Fintype.card V / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [sub_zero] at t
      refine le_of_tendsto_of_tendsto t (limF fun _ => 1) ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact low' N hN
    simp only [mul_one] at up' dn
    exact le_antisymm up' dn
  -- initial marginal
  have init : ∀ x, ∑ o, (if o.1 = x then J o else 0) = if x ∈ S.Om then mu x / M else 0 := by
    have le' : ∀ x, ∑ o, (if o.1 = x then J o else 0) ≤ if x ∈ S.Om then mu x / M else 0 := by
      intro x
      have := bound (fun o => if o.1 = x then 1 else 0) (if x ∈ S.Om then mu x / M else 0)
        fun T => by
          have h1 : ∀ y ∈ S.Om, mu y / M * E T y (fun _ => if y = x then 1 else 0)
              ≤ if y = x then mu x / M else 0 := by
            intro y hy
            split_ifs with h
            · subst h
              exact mul_le_of_le_one_right (coef y hy)
                (proc_le_one H _ stopped0 stopped1 _ _ hy _ fun _ => le_rfl)
            · simp only [hE, proc_zero, mul_zero, le_refl]
          refine (sum_le_sum h1).trans (le_of_eq ?_)
          rw [sum_ite_eq' S.Om x fun _ => mu x / M]
      simpa only [mul_ite, mul_one, mul_zero] using this
    intro x
    refine le_antisymm (le' x) ?_
    have s1 : ∑ x, ∑ o, (if o.1 = x then J o else 0) = 1 := by
      rw [sum_comm, ← total]
      exact sum_congr rfl fun o _ => by simp [sum_ite_eq]
    have s2 : ∑ x, (if x ∈ S.Om then mu x / M else 0) = 1 := by
      rw [sum_ite_mem, univ_inter, sum_mu]
    by_contra h
    have := sum_lt_sum (s := univ) (fun x _ => le' x) ⟨x, mem_univ _, not_le.1 h⟩
    rw [s1, s2] at this
    exact lt_irrefl _ this
  refine ⟨J, J0, total, init, ?_, ?_, ?_⟩
  · -- support
    intro o ho
    obtain ⟨T, hT⟩ : ∃ T, JT T o ≠ 0 := by
      by_contra h
      push Not at h
      apply ho
      simp only [hJ, h, ciSup_const]
    simp only [hJT] at hT
    split_ifs at hT with hx
    swap
    · exact absurd rfl hT
    have run : ∀ T, ∀ w ∈ S.Om, ∀ g : List A → ℝ,
        proc S kap good (stopped good) T w g ≠ 0 →
        ∃ u, Legal S w u ∧ good (fin S w u) ∧ g u ≠ 0 ∧ ∀ v ∈ Witness.touched S u,
          ∃ a, v ∈ S.supp a ∧ p a ≠ 0 := by
      intro T
      induction T with
      | zero =>
        intro w _ g h
        change stopped good w * g [] ≠ 0 at h
        refine ⟨[], trivial, ?_, right_ne_zero_of_mul h, fun v hv => absurd hv (notMem_empty _)⟩
        by_contra c
        exact left_ne_zero_of_mul h (if_neg c)
      | succ T ih =>
        intro w hw g h
        by_cases hg : good w
        · rw [proc_succ_good _ hg] at h
          exact ⟨[], trivial, hg, h, fun v hv => absurd hv (notMem_empty _)⟩
        rw [proc_succ_bad _ hg] at h
        obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
        have hk := left_ne_zero_of_mul ha
        have happ := (H.kapS w hw hg a hk).1
        obtain ⟨u, hl, hgd, hgu, ht⟩ := ih _ (H.hclos a w hw happ) _ (right_ne_zero_of_mul ha)
        refine ⟨a :: u, ⟨happ, hl⟩, hgd, hgu, fun v hv => ?_⟩
        change v ∈ S.supp a ∪ Witness.touched S u at hv
        rcases mem_union.1 hv with hv | hv
        · refine ⟨a, hv, fun c => hk ?_⟩
          exact le_antisymm (c ▸ H.kapp w hw hg a) (H.kap0 w hw hg a)
        · exact ht v hv
    obtain ⟨u, hl, hgd, hgu, ht⟩ := run T _ hx _ (right_ne_zero_of_mul hT)
    have e : out o.1 u = o.2 := by
      by_contra c
      exact hgu (if_neg c)
    have e1 : fin S o.1 u = o.2.1 := congrArg Prod.fst e
    have e2 : Witness.touched S u = o.2.2 := congrArg Prod.snd e
    refine ⟨hx, e1 ▸ fin_mem H.hclos u _ hx hl, e1 ▸ hgd, fun v hv => ?_, e2 ▸ ht⟩
    rw [← e1]
    exact fin_outside u _ v (e2 ▸ hv)
  · -- density
    intro U hU y
    have := bound (fun o => if o.2.1 = y then 1 else 0)
      (if y ∈ S.Om then mu y / M * Real.exp (2 * G * U.card) else 0) fun T => by
      have W0 : ∀ R : Heap A, 0 ≤ ∏ x ∈ R, p x.2 := fun R => prod_nonneg fun _ _ => H.p0 _
      have h1 : ∀ x ∈ S.Om, E T x (fun u => if fin S x u = y then 1 else 0)
          ≤ ∑ R ∈ Heaps S T, if Toolbox.Landmarks.Real S R x y then ∏ z ∈ R, p z.2 else 0 := by
        intro x hx
        have h2 : E T x (fun u => if fin S x u = y then 1 else 0)
            ≤ E T x (fun u => ∑ R ∈ Heaps S T,
              if heapJ S univ u = R ∧ fin S x u = y then 1 else 0) := by
          refine proc_mono K stopped0 T x hx _ _ fun u hu _ => ?_
          have nn : ∀ R ∈ Heaps S T, (0 : ℝ) ≤
              if heapJ S univ u = R ∧ fin S x u = y then 1 else 0 := by
            intro R _; split_ifs <;> norm_num
          split_ifs with hf
          swap
          · exact sum_nonneg fun R hR => by simp [hf]
          refine le_trans (le_of_eq ?_) (single_le_sum nn (heapJ_mem_Heaps (S := S) univ u hu))
          rw [if_pos ⟨rfl, hf⟩]
        simp only [hE] at h2 ⊢
        rw [proc_sum] at h2
        refine h2.trans (sum_le_sum fun R hR => ?_)
        refine run_heap H _ stopped0 stopped1 univ T x hx R (mem_Heaps hR).1 _ _ fun u hl he hf => ?_
        obtain ⟨z, r, hz⟩ := heapJ_real H.hidx H.hclos univ u x hx hl
        rw [← hf, ← he, ← hz rfl]; exact r
      split_ifs with hy
      swap
      · refine le_of_eq (sum_eq_zero fun x hx => ?_)
        have : E T x (fun u => if fin S x u = y then 1 else 0) ≤ 0 := by
          refine le_trans (proc_mono K stopped0 T x hx _ (fun _ => 0) fun u _ hl => ?_)
            (le_of_eq (proc_zero T x))
          rw [if_neg]
          exact fun c => hy (c ▸ fin_mem H.hclos u x hx hl)
        have e := le_antisymm this (proc_nonneg K stopped0 T hx _ fun u => by split_ifs <;> norm_num)
        exact mul_eq_zero_of_right _ e
      have h3 := (back H _ W0 _ T (at_final H U hU)).1 y hy
      have h4 : ∑ x ∈ S.Om, mu x / M * E T x (fun u => if fin S x u = y then 1 else 0)
          ≤ (∑ R ∈ Heaps S T, ∑ x ∈ S.Om,
              if Toolbox.Landmarks.Real S R x y then mu x * ∏ z ∈ R, p z.2 else 0) / M := by
        rw [sum_comm, sum_div]
        refine sum_le_sum fun x hx => ?_
        refine (mul_le_mul_of_nonneg_left (h1 x hx) (coef x hx)).trans (le_of_eq ?_)
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun R _ => ?_
        split_ifs <;> ring
      refine h4.trans ?_
      have h5 : (1 + 2 * G) ^ U.card ≤ Real.exp (2 * G * U.card) := by
        rw [mul_comm (2 * G), Real.exp_nat_mul]
        refine pow_le_pow_left₀ (by linarith [H.G0]) ?_ _
        linarith [Real.add_one_le_exp (2 * G)]
      rw [div_le_iff₀ M0]
      refine h3.trans ((mul_le_mul_of_nonneg_left h5 (H.mupos y hy).le).trans (le_of_eq ?_))
      field_simp
    simpa only [mul_ite, mul_one, mul_zero] using this
  · -- touched sites
    intro w hw
    refine bound (fun o => ∏ v ∈ o.2.2, (1 + w v)) _ fun T => ?_
    have w0 : ∀ v, 0 ≤ w v := fun v => (hw v).1
    set Wt : A → ℝ := fun a => ∏ v ∈ S.supp a, (1 + w v) with hWt
    have W1 : ∀ a, 1 ≤ Wt a := fun a => one_le_prod₀ fun v _ => by linarith [w0 v]
    have sum_w : ∀ a, ∑ v ∈ S.supp a, w v ≤ 1 / 2 := by
      intro a
      have s1 : (1 : ℝ) ≤ s := by
        exact_mod_cast le_trans (card_pos.2 ⟨_, H.hidx a⟩) (H.hcard a)
      refine le_trans (sum_le_sum fun v _ => (hw v).2) ?_
      rw [sum_const, nsmul_eq_mul]
      have c : ((S.supp a).card : ℝ) ≤ s := by exact_mod_cast H.hcard a
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have W_exp : ∀ a, Wt a ≤ Real.exp (∑ v ∈ S.supp a, w v) := by
      intro a
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun v _ => by linarith [w0 v])
        fun v _ => by linarith [Real.add_one_le_exp (w v)]
    have W2 : ∀ a, Wt a ≤ 2 := by
      intro a
      refine (W_exp a).trans ((Real.exp_le_exp.2 (sum_w a)).trans ?_)
      have h := Real.log_two_gt_d9
      have := Real.exp_le_exp.2 (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have Wsub : ∀ a, Wt a - 1 ≤ Wt a * ∑ v ∈ S.supp a, w v := by
      intro a
      set t := ∑ v ∈ S.supp a, w v with ht
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Wt a * Real.exp (-t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (W_exp a) (Real.exp_pos (-t)).le
        rwa [← ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h3 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (W1 a))
      linarith
    set ρ : A → ℝ := fun a => p a * (Wt a - 1) with hρ
    set q : A → ℝ := fun a => p a * Wt a with hq
    have ρ0 : ∀ a, 0 ≤ ρ a := fun a => mul_nonneg (H.p0 a) (sub_nonneg.2 (W1 a))
    have q0 : ∀ a, 0 ≤ q a := fun a => mul_nonneg (H.p0 a) (zero_le_one.trans (W1 a))
    have Gq : GammaLE S mu q (2 * G) := by
      intro v z hz F hF
      have h1 : ∑ a ∈ F, q a * mu (undo S a z) ≤ ∑ a ∈ F, 2 * (p a * mu (undo S a z)) := by
        refine sum_le_sum fun a ha => ?_
        have m0 := (H.mupos _ (hF a ha).2.2).le
        have := mul_le_mul_of_nonneg_left (W2 a) (mul_nonneg (H.p0 a) m0)
        simp only [hq]; linarith
      rw [← mul_sum] at h1
      have h2 := H.hG v z hz F hF
      linarith
    set wgt : Heap A → ℝ := fun R => ∏ x ∈ R, if x.1 = 0 then ρ x.2 else q x.2 with hwgt
    have wgt0 : ∀ R, 0 ≤ wgt R := fun R => prod_nonneg fun x _ => by
      split_ifs; exacts [ρ0 _, q0 _]
    have G0 := H.G0
    have atz : ∀ z ∈ S.Om, ∀ (pre : Heap A → V → C) (I : Finset (Heap A)),
        (∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z) →
        ∑ R ∈ I, wgt R * mu (pre R) ≤ mu z * ∏ v, (1 + 4 * G * w v) := by
      intro z hz pre I hI
      have small' : 4 * (s : ℝ) * (2 * G) < 1 := by
        have := H.small
        linarith
      obtain ⟨Js, good', bnd⟩ := heap_sum H.mupos H.hclos H.hcard ρ q ρ0 q0 (by linarith) Gq small'
        z hz pre I hI
      refine bnd.trans ?_
      set c : V → A → ℝ := fun u a => 2 * p a * Wt a * w u with hc
      have c0 : ∀ u a, 0 ≤ c u a := fun u a =>
        mul_nonneg (mul_nonneg (by linarith [H.p0 a]) (zero_le_one.trans (W1 a))) (w0 u)
      have F := sum_good H.mupos c c0 (fun v => 4 * G * w v)
        (fun v => mul_nonneg (by linarith) (w0 v))
        (fun v z hz F hF => by
          have e : ∑ a ∈ F, c v a * mu (undo S a z)
              = 2 * w v * ∑ a ∈ F, q a * mu (undo S a z) := by
            rw [mul_sum]
            exact sum_congr rfl fun a _ => by simp only [hc, hq]; ring
          rw [e]
          have := mul_le_mul_of_nonneg_left (Gq v z hz F hF)
            (show 0 ≤ 2 * w v by linarith [w0 v])
          linarith)
        univ z hz Js good'
      refine le_trans (sum_le_sum fun L hL => ?_) F
      refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by linarith [ρ0 a])
        fun a _ => ?_) (H.mupos _ ((good' L hL).mem L Subset.rfl)).le
      have e : ∑ u ∈ (univ : Finset V) ∩ S.supp a, c u a
          = 2 * p a * (Wt a * ∑ v ∈ S.supp a, w v) := by
        rw [univ_inter, mul_sum, mul_sum]
        exact sum_congr rfl fun u _ => by simp only [hc]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (Wsub a) (show 0 ≤ 2 * p a by linarith [H.p0 a])
      simp only [hρ]; linarith
    have hback := (back H wgt wgt0 _ T atz).2
    set Compat : Finset V → Heap A → Prop := fun Js R =>
      (Js ⊆ R.biUnion fun x => S.supp x.2) ∧ ∀ a, (0, a) ∈ R → ¬ Disjoint (S.supp a) Js
      with hCompat
    have ww : ∀ Js : Finset V, 0 ≤ ∏ v ∈ Js, w v := fun Js => prod_nonneg fun v _ => w0 v
    have h1 : ∀ x ∈ S.Om, E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
        ≤ ∑ R ∈ Heaps S T,
          if ∃ z, Toolbox.Landmarks.Real S R x z then wgt R else 0 := by
      intro x hx
      have h2 : E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
          ≤ E T x (fun u => ∑ Js ∈ (univ : Finset V).powerset, ∑ R ∈ Heaps S T,
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0) := by
        refine proc_mono K stopped0 T x hx _ _ fun u hu _ => ?_
        rw [prod_one_add]
        have nn : ∀ Js : Finset V, ∀ R ∈ Heaps S T, (0 : ℝ) ≤
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0 := by
          intro Js R _
          split_ifs
          exacts [mul_nonneg (ww _) zero_le_one, mul_nonneg (ww _) le_rfl, le_rfl]
        refine le_trans (sum_le_sum fun Js hJs => ?_)
          (sum_le_sum_of_subset_of_nonneg (powerset_mono.2 (subset_univ _))
            fun Js _ _ => sum_nonneg (nn Js))
        have sh := heapJ_shape (S := S) Js u
        have comp : Compat Js (heapJ S Js u) := by
          refine ⟨fun v hv => ?_, sh.roots⟩
          obtain ⟨y, hy, hyv⟩ := heapJ_covers H.hidx Js u v hv (mem_powerset.1 hJs hv)
          exact mem_biUnion.2 ⟨y, hy, hyv⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (nn Js) (heapJ_mem_Heaps (S := S) Js u hu))
        rw [if_pos comp, if_pos ⟨rfl, trivial⟩, mul_one]
      simp only [hE] at h2 ⊢
      rw [proc_sum] at h2
      simp only [proc_sum] at h2
      have h3 : ∀ Js : Finset V, ∀ R ∈ Heaps S T,
          proc S kap good (stopped good) T x (fun u =>
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0)
          ≤ if Compat Js R then (∏ v ∈ Js, w v) *
              (if ∃ z, Toolbox.Landmarks.Real S R x z then ∏ y ∈ R, p y.2 else 0) else 0 := by
        intro Js R hR
        by_cases hc : Compat Js R
        swap
        · simp only [if_neg hc, proc_zero, le_refl]
        simp only [if_pos hc]
        rw [proc_mul]
        refine mul_le_mul_of_nonneg_left ?_ (ww _)
        refine run_heap H (stopped good) stopped0 stopped1 Js T x hx R (mem_Heaps hR).1
          (fun _ => True) (∃ z, Toolbox.Landmarks.Real S R x z) fun u hl he _ => ?_
        obtain ⟨z, r, _⟩ := heapJ_real H.hidx H.hclos Js u x hx hl
        exact ⟨z, he ▸ r⟩
      refine h2.trans ((sum_le_sum fun Js _ => sum_le_sum fun R hR => h3 Js R hR).trans ?_)
      rw [sum_comm]
      refine sum_le_sum fun R hR => ?_
      by_cases hr : ∃ z, Toolbox.Landmarks.Real S R x z
      swap
      · simp only [if_neg hr, mul_zero, ite_self, sum_const_zero, le_refl]
      simp only [if_pos hr]
      rw [← sum_filter, ← sum_mul]
      have flat := (mem_Heaps hR).1
      set K0 := layer R 0 with hK0
      set M' := (up R).biUnion fun y => S.supp y.2 with hM'
      have sub : (univ : Finset V).powerset.filter (fun Js => Compat Js R)
          ⊆ (K0.biUnion S.supp ∪ M').powerset.filter
            (fun Js => ∀ a ∈ K0, ¬ Disjoint (S.supp a) Js) := by
        intro Js hJs
        obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hJs
        refine mem_filter.2 ⟨mem_powerset.2 fun v hv => ?_, fun a ha => hc2 a (mem_layer.1 ha)⟩
        obtain ⟨⟨k, a⟩, hy, hyv⟩ := mem_biUnion.1 (hc1 hv)
        cases k with
        | zero => exact mem_union_left _ (mem_biUnion.2 ⟨a, mem_layer.2 hy, hyv⟩)
        | succ k => exact mem_union_right _ (mem_biUnion.2 ⟨(k, a), mem_up.2 hy, hyv⟩)
      have s1 : ∑ Js ∈ (univ : Finset V).powerset.filter (fun Js => Compat Js R), ∏ v ∈ Js, w v
          ≤ (∏ a ∈ K0, (Wt a - 1)) * ∏ y ∈ up R, Wt y.2 := by
        refine (sum_le_sum_of_subset_of_nonneg sub fun Js _ _ => ww Js).trans
          ((sum_cover S.supp w w0 M' K0 (flat.disj 0)).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun a _ => sub_nonneg.2 (W1 a))
        exact prod_biUnion_le_prod S.supp (fun v => 1 + w v) (fun v => by linarith [w0 v]) (up R)
      refine (mul_le_mul_of_nonneg_right s1 (prod_nonneg fun _ _ => H.p0 _)).trans (le_of_eq ?_)
      have split_p := prod_split p p R
      simp only [ite_self] at split_p
      simp only [hwgt]
      rw [split_p, prod_split ρ q R]
      simp only [hρ, hq, prod_mul_distrib]
      rw [hK0]; ring
    have h4 : ∑ x ∈ S.Om, mu x / M * E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
        ≤ (∑ x ∈ S.Om, mu x * ∑ R ∈ Heaps S T,
            if ∃ z, Toolbox.Landmarks.Real S R x z then wgt R else 0) / M := by
      rw [sum_div]
      refine sum_le_sum fun x hx => ?_
      refine (mul_le_mul_of_nonneg_left (h1 x hx) (coef x hx)).trans (le_of_eq ?_)
      ring
    refine h4.trans ?_
    rw [div_le_iff₀ M0, mul_comm]
    exact hback

end

end Realization.Witness
