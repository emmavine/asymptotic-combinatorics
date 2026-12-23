module

public import ArcMarginals.Toolbox.Landmarks.Witness

@[expose] public section

/-!
# The local lemma for replacements: weighted sums over heaps
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset Toolbox.Landmarks

noncomputable section

variable {V C A : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A]
  [DecidableEq A] {S : Sys V C A} {mu : (V → C) → ℝ} {s : ℕ} {G : ℝ}

/-- The smallness quantity `Γ` of the local lemma for replacements for the action weights `p` is at most `G`. -/
def GammaLE (S : Sys V C A) (mu : (V → C) → ℝ) (p : A → ℝ) (G : ℝ) : Prop :=
  ∀ v, ∀ z ∈ S.Om, ∀ F : Finset A, (∀ a ∈ F, v ∈ S.supp a ∧ Img S a z) →
    ∑ a ∈ F, p a * mu (undo S a z) ≤ G * mu z

/-- Sets of disjoint actions, each action charged to the sites of `U` in its support. -/
theorem sum_good (mupos : ∀ w ∈ S.Om, 0 < mu w) (c : V → A → ℝ) (c0 : ∀ u a, 0 ≤ c u a) (Gam : V → ℝ)
    (Gam0 : ∀ v, 0 ≤ Gam v)
    (hc : ∀ v, ∀ z ∈ S.Om, ∀ F : Finset A, (∀ a ∈ F, v ∈ S.supp a ∧ Img S a z) →
      ∑ a ∈ F, c v a * mu (undo S a z) ≤ Gam v * mu z)
    (U : Finset V) :
    ∀ z ∈ S.Om, ∀ I : Finset (Finset A), (∀ L ∈ I, Good S L z) →
      ∑ L ∈ I, (∏ a ∈ L, ∑ u ∈ U ∩ S.supp a, c u a) * mu (undoL S L z)
        ≤ mu z * ∏ v ∈ U, (1 + Gam v) := by
  classical
  induction U using Finset.induction with
  | empty =>
    intro z hz I _
    have h : ∀ L ∈ I, (∏ a ∈ L, ∑ u ∈ (∅ : Finset V) ∩ S.supp a, c u a) * mu (undoL S L z)
        ≤ if L = ∅ then mu z else 0 := by
      intro L _
      rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [if_pos rfl, prod_empty, one_mul, undoL_empty]
      · rw [if_neg (ne_empty_of_mem ha), prod_eq_zero ha (by simp), zero_mul]
    refine (sum_le_sum h).trans ?_
    rw [sum_ite_eq' I ∅ (fun _ => mu z), prod_empty, mul_one]
    split_ifs
    exacts [le_rfl, (mupos z hz).le]
  | insert v U hv ih =>
    intro z hz I hI
    set f : Finset A → ℝ := fun L => ∏ a ∈ L, ∑ u ∈ U ∩ S.supp a, c u a with hf
    have f0 : ∀ L, 0 ≤ f L := fun L => prod_nonneg fun a _ => sum_nonneg fun u _ => c0 u a
    have same : ∀ a, v ∉ S.supp a → ∑ u ∈ insert v U ∩ S.supp a, c u a
        = ∑ u ∈ U ∩ S.supp a, c u a := fun a h => by rw [insert_inter_of_notMem h]
    have split : ∀ L ∈ I, (∏ a ∈ L, ∑ u ∈ insert v U ∩ S.supp a, c u a)
        = f L + ∑ a ∈ L.filter (fun a => v ∈ S.supp a), c v a * f (L.erase a) := by
      intro L hL
      have d := (hI L hL).disj
      by_cases h : ∃ a ∈ L, v ∈ S.supp a
      · obtain ⟨a, ha, hav⟩ := h
        have other : ∀ b ∈ L, b ≠ a → v ∉ S.supp b := fun b hb hne c' =>
          disjoint_left.1 (d b hb a ha hne) c' hav
        have flt : L.filter (fun a => v ∈ S.supp a) = {a} := by
          ext b
          rw [mem_filter, mem_singleton]
          refine ⟨fun ⟨hb, hbv⟩ => by_contra fun ne => other b hb ne hbv, ?_⟩
          rintro rfl; exact ⟨ha, hav⟩
        have rest : (∏ b ∈ L.erase a, ∑ u ∈ insert v U ∩ S.supp b, c u b) = f (L.erase a) :=
          prod_congr rfl fun b hb =>
            same b (other b (mem_of_mem_erase hb) (ne_of_mem_erase hb))
        have head : ∑ u ∈ insert v U ∩ S.supp a, c u a = c v a + ∑ u ∈ U ∩ S.supp a, c u a := by
          rw [insert_inter_of_mem hav, sum_insert (fun c' => hv (mem_inter.1 c').1)]
        have whole : f L = (∑ u ∈ U ∩ S.supp a, c u a) * f (L.erase a) :=
          (mul_prod_erase L (fun a => ∑ u ∈ U ∩ S.supp a, c u a) ha).symm
        rw [flt, sum_singleton, ← mul_prod_erase L _ ha, rest, head, whole]
        ring
      · have flt : L.filter (fun a => v ∈ S.supp a) = ∅ :=
          filter_eq_empty_iff.2 fun a ha c' => h ⟨a, ha, c'⟩
        rw [flt, sum_empty, add_zero]
        exact prod_congr rfl fun a ha => same a fun c' => h ⟨a, ha, c'⟩
    set P := ∏ u ∈ U, (1 + Gam u) with hP
    have P0 : 0 ≤ P := prod_nonneg fun u _ => by linarith [Gam0 u]
    set Fv := univ.filter fun a => v ∈ S.supp a ∧ Img S a z with hFv
    have one : ∀ a ∈ Fv, ∑ L ∈ I.filter (fun L => a ∈ L), c v a * f (L.erase a) * mu (undoL S L z)
        ≤ c v a * mu (undo S a z) * P := by
      intro a ha
      obtain ⟨_, av, aim⟩ := mem_filter.1 ha
      set J := I.filter fun L => a ∈ L with hJ
      have memJ : ∀ L ∈ J, L ∈ I ∧ a ∈ L := fun L hL => mem_filter.1 hL
      have val : ∀ L ∈ J, c v a * f (L.erase a) * mu (undoL S L z)
          = c v a * (f (L.erase a) * mu (undoL S (L.erase a) (undo S a z))) := by
        intro L hL
        obtain ⟨hLI, haL⟩ := memJ L hL
        have e : undoL S L z = undoL S (L.erase a) (undo S a z) := by
          conv_lhs => rw [← insert_erase haL]
          exact undoL_insert (by rw [insert_erase haL]; exact (hI L hLI).disj) (notMem_erase _ _) z
        rw [e]; ring
      rw [sum_congr rfl val, ← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (c0 _ _)
      have inj : Set.InjOn (fun L : Finset A => L.erase a) J := by
        intro L hL K hK h
        have h1 := (memJ L hL).2
        have h2 := (memJ K hK).2
        rw [← insert_erase h1, ← insert_erase h2]
        exact congrArg (insert a) h
      rw [← sum_image (f := fun L => f L * mu (undoL S L (undo S a z))) inj]
      refine ih (undo S a z) aim.2 _ fun K hK => ?_
      obtain ⟨L, hL, rfl⟩ := mem_image.1 hK
      obtain ⟨hLI, haL⟩ := memJ L hL
      have g := hI L hLI
      have dis : ∀ b ∈ L.erase a, Disjoint (S.supp b) (S.supp a) := fun b hb =>
        g.disj b (mem_of_mem_erase hb) a haL (ne_of_mem_erase hb)
      refine ⟨g.disj.mono (erase_subset _ _), fun K hK => ?_, fun b hb u hu => ?_⟩
      · have haK : a ∉ K := fun c' => notMem_erase a L (hK c')
        have sub : insert a K ⊆ L := insert_subset haL (hK.trans (erase_subset _ _))
        rw [← undoL_insert (g.disj.mono sub) haK]
        exact g.mem _ sub
      · unfold undo
        rw [if_neg (disjoint_left.1 (dis b hb) hu)]
        exact g.aft b (mem_of_mem_erase hb) u hu
    have h1 : ∑ L ∈ I, (∑ a ∈ L.filter (fun a => v ∈ S.supp a), c v a * f (L.erase a))
          * mu (undoL S L z)
        ≤ ∑ a ∈ Fv, c v a * mu (undo S a z) * P := by
      refine le_trans ?_ (sum_le_sum one)
      simp only [sum_filter (fun L => _ ∈ L)]
      rw [sum_comm]
      refine sum_le_sum fun L hL => ?_
      have g := hI L hL
      have sub : L.filter (fun a => v ∈ S.supp a) ⊆ Fv := by
        intro a ha
        obtain ⟨haL, hav⟩ := mem_filter.1 ha
        refine mem_filter.2 ⟨mem_univ _, hav, g.aft a haL, ?_⟩
        have e : undoL S {a} z = undo S a z := by
          rw [← insert_empty_eq, undoL_insert (g.disj.mono (by simpa using haL)) (notMem_empty _),
            undoL_empty]
        rw [← e]
        exact g.mem _ (by simpa using haL)
      rw [sum_mul]
      refine le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => ?_)
      · rw [if_pos (mem_filter.1 ha).1]
      · split_ifs
        exacts [mul_nonneg (mul_nonneg (c0 _ _) (f0 _)) (mupos _ (g.mem L Subset.rfl)).le, le_rfl]
    have h2 : ∑ a ∈ Fv, c v a * mu (undo S a z) ≤ Gam v * mu z :=
      hc v z hz Fv fun a ha => (mem_filter.1 ha).2
    have h0 : ∑ L ∈ I, f L * mu (undoL S L z) ≤ mu z * P := ih z hz I hI
    rw [sum_congr rfl fun L hL => by rw [split L hL, add_mul], sum_add_distrib, prod_insert hv]
    rw [← sum_mul] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 P0
    linear_combination h0 + h1 + h3

/-! ## Heaps -/

/-- Every element above the lowest layer meets an element of the layer below. -/
def Layered (S : Sys V C A) (H : Heap A) : Prop :=
  ∀ k a, (k + 1, a) ∈ H → ∃ b, (k, b) ∈ H ∧ Meets S b a

/-- The heap without its lowest layer, depths shifted by one. -/
def up (H : Heap A) : Heap A := (H.filter fun x => x.1 ≠ 0).image fun x => (x.1 - 1, x.2)

lemma mem_up {H : Heap A} {k : ℕ} {a : A} : (k, a) ∈ up H ↔ (k + 1, a) ∈ H := by
  simp only [up, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨j, b⟩, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    change j ≠ 0 at h2
    change j - 1 = k at e1
    change b = a at e2
    have : j = k + 1 := by omega
    rw [← this, ← e2]; exact h1
  · exact fun h => ⟨(k + 1, a), ⟨h, Nat.succ_ne_zero k⟩, rfl⟩

lemma prod_split (p q : A → ℝ) (H : Heap A) :
    (∏ x ∈ H, if x.1 = 0 then p x.2 else q x.2)
      = (∏ a ∈ layer H 0, p a) * ∏ x ∈ up H, q x.2 := by
  have e1 : ∏ a ∈ layer H 0, p a
      = ∏ x ∈ H.filter (fun x => x.1 = 0), if x.1 = 0 then p x.2 else q x.2 := by
    unfold layer
    rw [prod_image]
    · exact prod_congr rfl fun x hx => (if_pos (mem_filter.1 hx).2).symm
    · intro x hx y hy e
      exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e
  have e2 : ∏ x ∈ up H, q x.2
      = ∏ x ∈ H.filter (fun x => x.1 ≠ 0), if x.1 = 0 then p x.2 else q x.2 := by
    unfold up
    rw [prod_image]
    · exact prod_congr rfl fun x hx => (if_neg (mem_filter.1 hx).2).symm
    · intro x hx y hy e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have a := (mem_filter.1 hx).2
      have b := (mem_filter.1 hy).2
      exact Prod.ext (by omega) e2
  rw [e1, e2, prod_filter_mul_prod_filter_not]

lemma Real.shift {R : Heap A} {w z : V → C} (h : Toolbox.Landmarks.Real S R w z) :
    (∀ x ∈ R, x.1 ≠ 0) →
      Toolbox.Landmarks.Real S (R.image fun x => (x.1 - 1, x.2)) w z := by
  induction h with
  | nil => intro _; exact Toolbox.Landmarks.Real.nil _
  | @cons R w z x hx ha hw _ ih =>
    intro h0
    have inj : ∀ y ∈ R, (y.1 - 1, y.2) = (x.1 - 1, x.2) → y = x := by
      intro y hy e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have := h0 y hy
      have := h0 x hx.1
      exact Prod.ext (by omega) e2
    refine Toolbox.Landmarks.Real.cons (x.1 - 1, x.2)
      ⟨mem_image_of_mem _ hx.1, fun y hy hm => ?_⟩ ha hw ?_
    · obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have := hx.2 y' hy' hm
      change y'.1 - 1 ≤ x.1 - 1
      omega
    · have e : (R.image fun y => (y.1 - 1, y.2)).erase (x.1 - 1, x.2)
          = (R.erase x).image fun y => (y.1 - 1, y.2) := by
        ext t
        simp only [mem_erase, mem_image]
        constructor
        · rintro ⟨hne, y, hy, rfl⟩
          exact ⟨y, ⟨fun c => hne (by rw [c]), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
          exact ⟨fun c => hne (inj y hy c), y, hy, rfl⟩
      rw [e]
      exact ih fun y hy => h0 y (mem_of_mem_erase hy)

/-- The lowest layer can be undone, and the rest is realized. -/
lemma low (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) {H : Heap A} {w z : V → C}
    (r : Toolbox.Landmarks.Real S H w z) (hw : w ∈ S.Om) (hf : Flat S H) :
    Good S (layer H 0) z ∧ Toolbox.Landmarks.Real S (up H) w (undoL S (layer H 0) z) := by
  have dis := hf.disj 0
  have gen : ∀ K ⊆ layer H 0, _ := fun K hK =>
    r.layer_good hclos hw 0 K H z hf (fun _ _ => Nat.zero_le _)
      (fun a ha => mem_layer.1 (hK ha)) (dis.mono hK)
  refine ⟨⟨dis, fun K hK => (gen K hK).2.mem_Om hw, (gen _ Subset.rfl).1⟩, ?_⟩
  have e : H \ (layer H 0).image (Prod.mk 0) = H.filter fun x => x.1 ≠ 0 := by
    ext ⟨k, a⟩
    rw [mem_sdiff, mem_filter, mem_image]
    refine and_congr_right fun h => ⟨fun c e => ?_, fun c => ?_⟩
    · change k = 0 at e
      exact c ⟨a, mem_layer.2 (e ▸ h), by rw [e]⟩
    · rintro ⟨b, _, e⟩
      exact c (Prod.mk.inj e).1.symm
  exact Real.shift (e ▸ (gen _ Subset.rfl).2) fun x hx => (mem_filter.1 hx).2

/-- For a given heap and final configuration there is at most one initial configuration. -/
lemma real_unique (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) :
    ∀ (n : ℕ) (H : Heap A) (w w' z : V → C), H.card = n → Flat S H → w ∈ S.Om → w' ∈ S.Om →
      Toolbox.Landmarks.Real S H w z → Toolbox.Landmarks.Real S H w' z → w = w' := by
  intro n
  induction n with
  | zero =>
    intro H w w' z hn _ _ _ h h'
    rw [card_eq_zero.1 hn] at h h'
    rw [h.eq_of_empty, h'.eq_of_empty]
  | succ n ih =>
    intro H w w' z hn hf hw hw' h h'
    obtain ⟨x, hx, hm⟩ := exists_min_image H Prod.fst (card_pos.1 (by omega))
    have p := (h.peel hclos hw hf hx hm).2
    have p' := (h'.peel hclos hw' hf hx hm).2
    exact ih _ w w' _ (by rw [card_erase_of_mem hx, hn, Nat.add_sub_cancel])
      (hf.mono (erase_subset _ _)) hw hw' p p'

/-! ## The sum over heaps -/

/-- Grouping by the lowest layer, given the bound `2 ^ |K|` for what lies above a layer `K`. -/
lemma peel_sum (mupos : ∀ w ∈ S.Om, 0 < mu w)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om)
    (p q : A → ℝ) (p0 : ∀ a, 0 ≤ p a) (q0 : ∀ a, 0 ≤ q a) (d : ℕ)
    (ih : ∀ z ∈ S.Om, ∀ (L : Finset A) (w : Heap A → V → C) (I : Finset (Heap A)),
      (∀ H ∈ I, (Flat S H ∧ (∀ x ∈ H, x.1 < d) ∧ (∀ a, (0, a) ∈ H → ∃ b ∈ L, Meets S b a) ∧
          Layered S H) ∧ w H ∈ S.Om ∧ Toolbox.Landmarks.Real S H (w H) z) →
      ∑ H ∈ I, (∏ x ∈ H, q x.2) * mu (w H) ≤ mu z * 2 ^ L.card)
    (z : V → C) (w : Heap A → V → C) (I : Finset (Heap A))
    (hI : ∀ H ∈ I, (Flat S H ∧ Layered S H ∧ ∀ x ∈ H, x.1 < d + 1) ∧ w H ∈ S.Om ∧
      Toolbox.Landmarks.Real S H (w H) z) :
    (∀ K ∈ I.image (fun H => layer H 0), Good S K z) ∧
    ∑ H ∈ I, (∏ x ∈ H, if x.1 = 0 then p x.2 else q x.2) * mu (w H)
      ≤ ∑ K ∈ I.image (fun H => layer H 0), (∏ a ∈ K, 2 * p a) * mu (undoL S K z) := by
  classical
  set J := I.image fun H => layer H 0 with hJ
  have lw : ∀ H ∈ I, Good S (layer H 0) z ∧
      Toolbox.Landmarks.Real S (up H) (w H) (undoL S (layer H 0) z) := fun H hH =>
    low hclos (hI H hH).2.2 (hI H hH).2.1 (hI H hH).1.1
  have good : ∀ K ∈ J, Good S K z := by
    intro K hK
    obtain ⟨H, hH, rfl⟩ := mem_image.1 hK
    exact (lw H hH).1
  refine ⟨good, ?_⟩
  have upB : ∀ H ∈ I, Flat S (up H) ∧ (∀ x ∈ up H, x.1 < d) ∧
      (∀ a, (0, a) ∈ up H → ∃ b ∈ layer H 0, Meets S b a) ∧ Layered S (up H) := by
    intro H hH
    obtain ⟨⟨f, below, depth⟩, _, _⟩ := hI H hH
    refine ⟨fun x hx y hy e ne => ?_, fun x hx => ?_, fun a ha => ?_, fun k a ha => ?_⟩
    · obtain ⟨j, a⟩ := x
      obtain ⟨j', b⟩ := y
      change j = j' at e
      exact f (j + 1, a) (mem_up.1 hx) (j' + 1, b) (mem_up.1 hy)
        (by change j + 1 = j' + 1; omega) fun c => ne (Prod.ext e (Prod.mk.inj c).2)
    · obtain ⟨j, a⟩ := x
      have := depth _ (mem_up.1 hx)
      change j < d
      change j + 1 < d + 1 at this
      omega
    · obtain ⟨b, hb, hm⟩ := below 0 a (mem_up.1 ha)
      exact ⟨b, mem_layer.2 hb, hm⟩
    · obtain ⟨b, hb, hm⟩ := below (k + 1) a (mem_up.1 ha)
      exact ⟨b, mem_up.2 hb, hm⟩
  have inner : ∀ K ∈ J, ∑ H ∈ I.filter (fun H => layer H 0 = K),
        (∏ x ∈ H, if x.1 = 0 then p x.2 else q x.2) * mu (w H)
      ≤ (∏ a ∈ K, 2 * p a) * mu (undoL S K z) := by
    intro K hK
    set IK := I.filter fun H => layer H 0 = K with hIK
    have gK := good K hK
    have inj : Set.InjOn up (IK : Set (Heap A)) := by
      intro H hH H' hH' e
      have h1 := (mem_filter.1 hH).2
      have h2 := (mem_filter.1 hH').2
      ext ⟨k, a⟩
      cases k with
      | zero => rw [← mem_layer, ← mem_layer, h1, h2]
      | succ k => rw [← mem_up, ← mem_up, e]
    have ex : ∀ R ∈ IK.image up, ∃ H ∈ IK, up H = R := fun R hR => mem_image.1 hR
    choose! pre hpre hpre' using ex
    have key := ih (undoL S K z) (gK.mem K Subset.rfl) K (fun R => w (pre R)) (IK.image up)
      (fun R hR => by
        obtain ⟨hI', hl⟩ := mem_filter.1 (hpre R hR)
        have ub := upB _ hI'
        rw [hl, hpre' R hR] at ub
        refine ⟨ub, (hI _ hI').2.1, ?_⟩
        have r := (lw _ hI').2
        rw [hl, hpre' R hR] at r
        exact r)
    have val : ∀ H ∈ IK, (∏ x ∈ H, if x.1 = 0 then p x.2 else q x.2) * mu (w H)
        = (∏ a ∈ K, p a) * ((∏ x ∈ up H, q x.2) * mu (w (pre (up H)))) := by
      intro H hH
      have hR : up H ∈ IK.image up := mem_image_of_mem _ hH
      have : pre (up H) = H := inj (hpre _ hR) hH (hpre' _ hR)
      rw [this, prod_split p q H, (mem_filter.1 hH).2]
      ring
    rw [sum_congr rfl val, ← mul_sum,
      ← sum_image (f := fun R => (∏ x ∈ R, q x.2) * mu (w (pre R))) inj]
    refine (mul_le_mul_of_nonneg_left key (prod_nonneg fun _ _ => p0 _)).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const]
    ring
  rw [← sum_fiberwise_of_maps_to (s := I) (t := J) (g := fun H => layer H 0)
    fun H hH => mem_image_of_mem _ hH]
  exact sum_le_sum inner

/-- What lies above a layer `L` costs at most `2 ^ |L|`. -/
lemma above_sum (mupos : ∀ w ∈ S.Om, 0 < mu w)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om)
    (hcard : ∀ a, (S.supp a).card ≤ s) (q : A → ℝ) (q0 : ∀ a, 0 ≤ q a) (G0 : 0 ≤ G)
    (hG : GammaLE S mu q G) (small : 4 * (s : ℝ) * G < 1) :
    ∀ d, ∀ z ∈ S.Om, ∀ (L : Finset A) (w : Heap A → V → C) (I : Finset (Heap A)),
      (∀ H ∈ I, (Flat S H ∧ (∀ x ∈ H, x.1 < d) ∧ (∀ a, (0, a) ∈ H → ∃ b ∈ L, Meets S b a) ∧
          Layered S H) ∧ w H ∈ S.Om ∧ Toolbox.Landmarks.Real S H (w H) z) →
      ∑ H ∈ I, (∏ x ∈ H, q x.2) * mu (w H) ≤ mu z * 2 ^ L.card := by
  classical
  have G2 : (1 + 2 * G) ^ s ≤ 2 := by
    have h1 : (1 + 2 * G) ^ s ≤ Real.exp (2 * G) ^ s := by
      refine pow_le_pow_left₀ (by linarith) ?_ s
      linarith [Real.add_one_le_exp (2 * G)]
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans ?_
    have h2 : (s : ℝ) * (2 * G) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      nlinarith
    have := Real.exp_le_exp.2 h2
    rwa [Real.exp_log two_pos] at this
  intro d
  induction d with
  | zero =>
    intro z hz L w I hI
    have : I ⊆ {∅} := fun H hH => by
      rw [mem_singleton, eq_empty_iff_forall_notMem]
      exact fun x hx => Nat.not_lt_zero _ ((hI H hH).1.2.1 x hx)
    have val : ∀ H ∈ I, (∏ x ∈ H, q x.2) * mu (w H) = mu z := by
      intro H hH
      have e := mem_singleton.1 (this hH)
      have r := (hI H hH).2.2
      rw [e] at r
      have : w ∅ = z := r.eq_of_empty
      rw [e, this, prod_empty, one_mul]
    rw [sum_congr rfl val, sum_const, nsmul_eq_mul]
    have c1 : (I.card : ℝ) ≤ 1 := by
      have := card_le_card this
      rw [card_singleton] at this
      exact_mod_cast this
    have m0 := (mupos z hz).le
    exact (mul_le_of_le_one_left m0 c1).trans (le_mul_of_one_le_right m0 (one_le_pow₀ one_le_two))
  | succ d ih =>
    intro z hz L w I hI
    obtain ⟨good, bnd⟩ := peel_sum mupos hclos q q q0 q0 d ih z w I
      (fun H hH => ⟨⟨(hI H hH).1.1, (hI H hH).1.2.2.2, (hI H hH).1.2.1⟩, (hI H hH).2⟩)
    simp only [ite_self] at bnd
    refine bnd.trans ?_
    set U := L.biUnion S.supp with hU
    have Ucard : U.card ≤ s * L.card := by
      refine card_biUnion_le.trans ?_
      rw [mul_comm]
      exact (sum_le_sum fun a _ => hcard a).trans (by simp)
    set J := I.image fun H => layer H 0 with hJ
    have meets : ∀ K ∈ J, ∀ a ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ ∑ _u ∈ U ∩ S.supp a, t := by
      intro K hK a ha t t0
      obtain ⟨H, hH, rfl⟩ := mem_image.1 hK
      obtain ⟨b, hb, hm⟩ := (hI H hH).1.2.2.1 a (mem_layer.1 ha)
      obtain ⟨x, xb, xa⟩ := not_disjoint_iff.1 hm
      have : (U ∩ S.supp a).Nonempty :=
        ⟨x, mem_inter.2 ⟨mem_biUnion.2 ⟨b, hb, xb⟩, xa⟩⟩
      rw [sum_const, nsmul_eq_mul]
      exact le_mul_of_one_le_left t0 (by exact_mod_cast this.card_pos)
    have F := sum_good mupos (fun _ a => 2 * q a) (fun _ a => by linarith [q0 a]) (fun _ => 2 * G)
      (fun _ => by linarith)
      (fun v z hz F hF => by
        have := hG v z hz F hF
        have e : ∑ a ∈ F, 2 * q a * mu (undo S a z) = 2 * ∑ a ∈ F, q a * mu (undo S a z) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        rw [e]; linarith)
      U z hz J good
    refine le_trans (sum_le_sum fun K hK => ?_) (F.trans ?_)
    · refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by linarith [q0 a])
        fun a ha => meets K hK a ha _ (by linarith [q0 a])) (mupos _ ((good K hK).mem K Subset.rfl)).le
    · refine mul_le_mul_of_nonneg_left ?_ (mupos z hz).le
      rw [prod_const]
      refine (pow_le_pow_right₀ (by linarith) Ucard).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) G2 _

/-- **The sum over heaps.** Elements of the lowest layer weigh `p`, the others `q`. -/
theorem heap_sum (mupos : ∀ w ∈ S.Om, 0 < mu w)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om)
    (hcard : ∀ a, (S.supp a).card ≤ s) (p q : A → ℝ) (p0 : ∀ a, 0 ≤ p a) (q0 : ∀ a, 0 ≤ q a)
    (G0 : 0 ≤ G) (hG : GammaLE S mu q G) (small : 4 * (s : ℝ) * G < 1)
    (z : V → C) (hz : z ∈ S.Om) (w : Heap A → V → C) (I : Finset (Heap A))
    (hI : ∀ H ∈ I, Flat S H ∧ Layered S H ∧ w H ∈ S.Om ∧ Toolbox.Landmarks.Real S H (w H) z) :
    ∃ J : Finset (Finset A), (∀ K ∈ J, Good S K z) ∧
      ∑ H ∈ I, (∏ x ∈ H, if x.1 = 0 then p x.2 else q x.2) * mu (w H)
        ≤ ∑ K ∈ J, (∏ a ∈ K, 2 * p a) * mu (undoL S K z) := by
  classical
  set d := I.sup fun H => H.sup Prod.fst with hd
  have key := peel_sum mupos hclos p q p0 q0 (d + 1)
    (above_sum mupos hclos hcard q q0 G0 hG small (d + 1)) z w I fun H hH => by
      obtain ⟨f, l, hw, r⟩ := hI H hH
      refine ⟨⟨f, l, fun x hx => ?_⟩, hw, r⟩
      have h1 : x.1 ≤ H.sup Prod.fst := le_sup (f := Prod.fst) hx
      have h2 : H.sup Prod.fst ≤ d := le_sup (f := fun H : Heap A => H.sup Prod.fst) hH
      omega
  exact ⟨_, key.1, key.2⟩

end

end Realization.Witness
