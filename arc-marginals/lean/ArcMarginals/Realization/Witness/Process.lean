module

public import ArcMarginals.Realization.Witness.Heaps

@[expose] public section

/-!
# The process and the heap of a run
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset Toolbox.Landmarks

noncomputable section

variable {V C A : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A]
  [DecidableEq A] {S : Sys V C A}

/-- Final configuration of the word `u` started at `w`. -/
def fin (S : Sys V C A) (w : V → C) (u : List A) : V → C := u.foldl (fun w a => act S a w) w

/-- Sites touched by the word `u`. -/
def touched (S : Sys V C A) : List A → Finset V
  | [] => ∅
  | a :: u => S.supp a ∪ touched S u

lemma fin_cons (w : V → C) (a : A) (u : List A) : fin S w (a :: u) = fin S (act S a w) u := rfl

lemma fin_outside (u : List A) : ∀ w : V → C, ∀ v, v ∉ touched S u → fin S w u v = w v := by
  induction u with
  | nil => intros; rfl
  | cons a u ih =>
    intro w v hv
    change v ∉ S.supp a ∪ touched S u at hv
    rw [mem_union, not_or] at hv
    rw [fin_cons, ih _ _ hv.2]
    exact if_neg hv.1

lemma fin_mem (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) (u : List A) :
    ∀ w ∈ S.Om, Legal S w u → fin S w u ∈ S.Om := by
  induction u with
  | nil => exact fun w hw _ => hw
  | cons a u ih => exact fun w hw h => ih _ (hclos a w hw h.1) h.2

/-! ## The heap of a run, rooted at the sites of `J` -/

def heapJ (S : Sys V C A) (J : Finset V) : List A → Heap A
  | [] => ∅
  | a :: u =>
    if (touching S a (heapJ S J u)).Nonempty then
      insert ((touching S a (heapJ S J u)).sup Prod.fst + 1, a) (heapJ S J u)
    else if Disjoint (S.supp a) J then heapJ S J u
    else insert (0, a) (heapJ S J u)

/-- Depth of a letter pushed on the heap `H`. -/
def newDepth (S : Sys V C A) (a : A) (H : Heap A) : ℕ :=
  if (touching S a H).Nonempty then (touching S a H).sup Prod.fst + 1 else 0

lemma heapJ_cases (J : Finset V) (a : A) (u : List A) :
    (heapJ S J (a :: u) = insert (newDepth S a (heapJ S J u), a) (heapJ S J u) ∧
        ((touching S a (heapJ S J u)).Nonempty ∨ ¬ Disjoint (S.supp a) J)) ∨
      (heapJ S J (a :: u) = heapJ S J u ∧ (∀ y ∈ heapJ S J u, ¬ Meets S y.2 a) ∧
        Disjoint (S.supp a) J) := by
  by_cases h : (touching S a (heapJ S J u)).Nonempty
  · refine Or.inl ⟨?_, Or.inl h⟩
    rw [newDepth, if_pos h]; exact if_pos h
  by_cases h2 : Disjoint (S.supp a) J
  · refine Or.inr ⟨?_, fun y hy c => h ⟨y, mem_touching.2 ⟨hy, c⟩⟩, h2⟩
    change (if _ then _ else _) = _
    rw [if_neg h, if_pos h2]
  · refine Or.inl ⟨?_, Or.inr h2⟩
    change (if _ then _ else _) = _
    rw [if_neg h, if_neg h2, newDepth, if_neg h]

lemma lt_newDepth {a : A} {H : Heap A} {y : ℕ × A} (hy : y ∈ H) (h : Meets S y.2 a) :
    y.1 < newDepth S a H := by
  rw [newDepth, if_pos ⟨y, mem_touching.2 ⟨hy, h⟩⟩]
  exact lt_new hy h

lemma new_notMem (hidx : ∀ a, S.idx a ∈ S.supp a) (a : A) (H : Heap A) :
    (newDepth S a H, a) ∉ H := fun h => lt_irrefl _ (lt_newDepth h (self_meets hidx a))

/-- Shape of the heap of a run. -/
structure HShape (S : Sys V C A) (J : Finset V) (n : ℕ) (H : Heap A) : Prop where
  flat : Flat S H
  layered : Layered S H
  roots : ∀ a, (0, a) ∈ H → ¬ Disjoint (S.supp a) J
  depth : ∀ x ∈ H, x.1 < n

lemma heapJ_shape (J : Finset V) (u : List A) : HShape S J u.length (heapJ S J u) := by
  induction u with
  | nil =>
    change HShape S J 0 ∅
    exact ⟨fun x hx => absurd hx (notMem_empty _), fun k a h => absurd h (notMem_empty _),
      fun a h => absurd h (notMem_empty _), fun x hx => absurd hx (notMem_empty _)⟩
  | cons a u ih =>
    rw [List.length_cons]
    rcases heapJ_cases (S := S) J a u with ⟨e, why⟩ | ⟨e, _, _⟩
    swap
    · rw [e]
      exact ⟨ih.flat, ih.layered, ih.roots, fun x hx => (ih.depth x hx).trans (by omega)⟩
    rw [e]
    set H := heapJ S J u with hH
    set d := newDepth S a H with hd
    have dpos : (touching S a H).Nonempty → ∃ y ∈ H, Meets S y.2 a ∧ d = y.1 + 1 := by
      intro ht
      obtain ⟨y, hy, hyd⟩ := exists_mem_eq_sup _ ht Prod.fst
      obtain ⟨yH, ym⟩ := mem_touching.1 hy
      exact ⟨y, yH, ym, by rw [hd, newDepth, if_pos ht, hyd]⟩
    have dle : d < u.length + 1 := by
      by_cases ht : (touching S a H).Nonempty
      · obtain ⟨y, yH, _, e'⟩ := dpos ht
        have := ih.depth y yH
        omega
      · rw [hd, newDepth, if_neg ht]; omega
    refine ⟨?_, fun k b hb => ?_, fun b hb => ?_, fun x hx => ?_⟩
    · intro x hx z hz hxz hne hmeet
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hz with rfl | hz
      · exact hne rfl
      · have := lt_newDepth (a := a) hz hmeet.symm
        change d = z.1 at hxz
        omega
      · have := lt_newDepth (a := a) hx hmeet
        change x.1 = d at hxz
        omega
      · exact ih.flat x hx z hz hxz hne hmeet
    · rcases mem_insert.1 hb with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have ht : (touching S a H).Nonempty := by
          by_contra ht
          rw [hd, newDepth, if_neg ht] at h1
          omega
        obtain ⟨y, yH, ym, e'⟩ := dpos ht
        have : k = y.1 := by omega
        exact ⟨y.2, mem_insert_of_mem (this ▸ yH), h2 ▸ ym⟩
      · obtain ⟨c, hc, hm⟩ := ih.layered k b h
        exact ⟨c, mem_insert_of_mem hc, hm⟩
    · rcases mem_insert.1 hb with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rcases why with ht | hJ
        · obtain ⟨y, _, _, e'⟩ := dpos ht
          omega
        · exact h2 ▸ hJ
      · exact ih.roots b h
    · rcases mem_insert.1 hx with rfl | hx
      · exact dle
      · exact (ih.depth x hx).trans (by omega)

/-- The touched sites of `J` are covered by the heap. -/
lemma heapJ_covers (hidx : ∀ a, S.idx a ∈ S.supp a) (J : Finset V) (u : List A) :
    ∀ v ∈ J, v ∈ touched S u → ∃ x ∈ heapJ S J u, v ∈ S.supp x.2 := by
  induction u with
  | nil => exact fun v _ h => absurd h (notMem_empty _)
  | cons a u ih =>
    intro v hv ht
    change v ∈ S.supp a ∪ touched S u at ht
    rcases heapJ_cases (S := S) J a u with ⟨e, _⟩ | ⟨e, _, d⟩
    · rcases mem_union.1 ht with h | h
      · exact ⟨_, e ▸ mem_insert_self _ _, h⟩
      · obtain ⟨x, hx, hxv⟩ := ih v hv h
        exact ⟨x, e ▸ mem_insert_of_mem hx, hxv⟩
    · rcases mem_union.1 ht with h | h
      · exact absurd hv (disjoint_left.1 d h)
      · obtain ⟨x, hx, hxv⟩ := ih v hv h
        exact ⟨x, e ▸ hx, hxv⟩

lemma heapJ_univ_cons (hidx : ∀ a, S.idx a ∈ S.supp a) (a : A) (u : List A) :
    heapJ S univ (a :: u)
      = insert (newDepth S a (heapJ S univ u), a) (heapJ S univ u) := by
  rcases heapJ_cases (S := S) univ a u with ⟨e, _⟩ | ⟨_, _, d⟩
  · exact e
  · exact absurd (mem_univ _) (disjoint_left.1 d (hidx a))

lemma heapJ_univ_card (hidx : ∀ a, S.idx a ∈ S.supp a) (u : List A) :
    (heapJ S univ u).card = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [heapJ_univ_cons hidx, card_insert_of_notMem (new_notMem hidx _ _), ih, List.length_cons]

/-- The heap of a legal run is realized from its initial configuration. -/
lemma heapJ_real (hidx : ∀ a, S.idx a ∈ S.supp a)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) (J : Finset V) (u : List A) :
    ∀ w ∈ S.Om, Legal S w u →
      ∃ z, Toolbox.Landmarks.Real S (heapJ S J u) w z ∧ (J = univ → z = fin S w u) := by
  induction u with
  | nil => exact fun w _ _ => ⟨w, Toolbox.Landmarks.Real.nil _, fun _ => rfl⟩
  | cons a u ih =>
    intro w hw h
    have hw' := hclos a w hw h.1
    obtain ⟨z, hz, hf⟩ := ih (act S a w) hw' h.2
    rcases heapJ_cases (S := S) J a u with ⟨e, _⟩ | ⟨e, dis, d⟩
    · refine ⟨z, ?_, hf⟩
      rw [e]
      refine Toolbox.Landmarks.Real.cons (newDepth S a (heapJ S J u), a)
        ⟨mem_insert_self _ _, fun y hy hm => ?_⟩ h.1 hw' ?_
      · rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact (lt_newDepth (a := a) hy hm).le
      · rw [erase_insert (new_notMem hidx _ _)]
        exact hz
    · refine ⟨undo S a z, ?_, fun hJ => ?_⟩
      · rw [e]
        exact (hz.transfer (fun y hy => not_meets_iff.1 (dis y hy)) rfl h.1 hw hclos).1
      · subst hJ
        exact absurd (mem_univ _) (disjoint_left.1 d (hidx a))

/-- The run consumes the prescriptions of its heap. -/
lemma heapJ_Cons (hidx : ∀ a, S.idx a ∈ S.supp a) (J : Finset V) (u : List A) :
    Toolbox.Landmarks.Cons S (heapJ S J u) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    refine Or.inr ?_
    rcases heapJ_cases (S := S) J a u with ⟨e, _⟩ | ⟨e, dis, _⟩
    · refine Or.inl ⟨newDepth S a (heapJ S J u), e ▸ mem_insert_self _ _, fun y hy hv => ?_, ?_⟩
      · rcases mem_insert.1 (e ▸ hy) with rfl | hy
        · exact le_rfl
        · exact (lt_newDepth (a := a) hy fun c => disjoint_left.1 c hv (hidx a)).le
      · rw [e, erase_insert (new_notMem hidx _ _)]
        exact ih
    · rw [e]
      exact Or.inr ⟨fun y hy hv => dis y hy fun c => disjoint_left.1 c hv (hidx a), ih⟩

/-! ## The process -/

open Classical in
/-- Expectation over the runs of at most `T` steps stopped at the first good configuration; a run still
alive after `T` steps is weighted by `h` of its configuration. -/
def proc (S : Sys V C A) (kap : (V → C) → A → ℝ) (good : (V → C) → Prop) (h : (V → C) → ℝ) :
    ℕ → (V → C) → (List A → ℝ) → ℝ
  | 0, w, g => h w * g []
  | T + 1, w, g =>
    if good w then g []
    else ∑ a, kap w a * proc S kap good h T (act S a w) fun u => g (a :: u)

/-- Hypotheses on the kernel used by all the bounds. -/
structure Kernel (S : Sys V C A) (kap : (V → C) → A → ℝ) (good : (V → C) → Prop) : Prop where
  hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om
  kap0 : ∀ w ∈ S.Om, ¬ good w → ∀ a, 0 ≤ kap w a
  kap1 : ∀ w ∈ S.Om, ¬ good w → ∑ a, kap w a = 1
  kapA : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≠ 0 → app S a w

variable {kap : (V → C) → A → ℝ} {good : (V → C) → Prop} {h : (V → C) → ℝ}

lemma proc_succ_bad (T : ℕ) {w : V → C} (hb : ¬ good w) (g : List A → ℝ) :
    proc S kap good h (T + 1) w g
      = ∑ a, kap w a * proc S kap good h T (act S a w) fun u => g (a :: u) := by
  simp [proc, hb]

lemma proc_succ_good (T : ℕ) {w : V → C} (hg : good w) (g : List A → ℝ) :
    proc S kap good h (T + 1) w g = g [] := by
  simp [proc, hg]

lemma proc_mono (K : Kernel S kap good) (h0 : ∀ w, 0 ≤ h w) :
    ∀ T, ∀ w ∈ S.Om, ∀ g g' : List A → ℝ,
      (∀ u, u.length ≤ T → Legal S w u → g u ≤ g' u) →
      proc S kap good h T w g ≤ proc S kap good h T w g' := by
  intro T
  induction T with
  | zero =>
    intro w _ g g' H
    exact mul_le_mul_of_nonneg_left (H [] le_rfl trivial) (h0 w)
  | succ T ih =>
    intro w hw g g' H
    by_cases hg : good w
    · rw [proc_succ_good T hg, proc_succ_good T hg]
      exact H [] (Nat.zero_le _) trivial
    rw [proc_succ_bad T hg, proc_succ_bad T hg]
    refine sum_le_sum fun a _ => ?_
    by_cases hk : kap w a = 0
    · simp [hk]
    have ha := K.kapA w hw hg a hk
    refine mul_le_mul_of_nonneg_left (ih _ (K.hclos a w hw ha) _ _ fun u hu hl => ?_)
      (K.kap0 w hw hg a)
    exact H (a :: u) (by simp [hu]) ⟨ha, hl⟩

lemma proc_zero : ∀ T (w : V → C), proc S kap good h T w (fun _ : List A => 0) = 0 := by
  intro T
  induction T with
  | zero => intro w; simp [proc]
  | succ T ih =>
    intro w
    by_cases hg : good w
    · rw [proc_succ_good T hg]
    rw [proc_succ_bad T hg]
    exact sum_eq_zero fun a _ => by rw [ih, mul_zero]

lemma proc_nonneg (K : Kernel S kap good) (h0 : ∀ w, 0 ≤ h w) (T : ℕ) {w : V → C} (hw : w ∈ S.Om)
    (g : List A → ℝ) (g0 : ∀ u, 0 ≤ g u) : 0 ≤ proc S kap good h T w g := by
  rw [← proc_zero (S := S) (kap := kap) (good := good) (h := h) T w]
  exact proc_mono K h0 T w hw _ _ fun u _ _ => g0 u

lemma proc_sum {ι : Type*} (I : Finset ι) : ∀ T (w : V → C) (g : ι → List A → ℝ),
    proc S kap good h T w (fun u => ∑ i ∈ I, g i u) = ∑ i ∈ I, proc S kap good h T w (g i) := by
  intro T
  induction T with
  | zero => intro w g; exact mul_sum _ _ _
  | succ T ih =>
    intro w g
    by_cases hg : good w
    · simp only [proc_succ_good T hg]
    simp only [proc_succ_bad T hg]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (act S a w) (fun i u => g i (a :: u)), mul_sum]

lemma proc_mul (c : ℝ) : ∀ T (w : V → C) (g : List A → ℝ),
    proc S kap good h T w (fun u => c * g u) = c * proc S kap good h T w g := by
  intro T
  induction T with
  | zero => intro w g; change h w * (c * g []) = c * (h w * g []); ring
  | succ T ih =>
    intro w g
    by_cases hg : good w
    · simp only [proc_succ_good T hg]
    simp only [proc_succ_bad T hg]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (act S a w) (fun u => g (a :: u))]; ring

/-- The prescriptions of a flat heap are consumed with probability at most the product of their weights. -/
lemma consume (K : Kernel S kap good) (h0 : ∀ w, 0 ≤ h w) (h1 : ∀ w, h w ≤ 1) (p : A → ℝ)
    (p0 : ∀ a, 0 ≤ p a) (ind : (V → C) → V) (hidx : ∀ a, S.idx a ∈ S.supp a)
    (kapI : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≠ 0 → S.idx a = ind w)
    (kapp : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≤ p a) :
    ∀ T, ∀ w ∈ S.Om, ∀ R : Heap A, Flat S R →
      proc S kap good h T w (fun u => open Classical in if Toolbox.Landmarks.Cons S R u then 1 else 0)
        ≤ ∏ x ∈ R, p x.2 := by
  classical
  have P0 : ∀ R : Heap A, 0 ≤ ∏ x ∈ R, p x.2 := fun R => prod_nonneg fun _ _ => p0 _
  have nil : ∀ R : Heap A, (if Toolbox.Landmarks.Cons S R [] then (1 : ℝ) else 0) ≤ ∏ x ∈ R, p x.2 := by
    intro R
    split_ifs with hc
    · rw [show R = ∅ from hc, prod_empty]
    · exact P0 R
  have le1 : ∀ T, ∀ w ∈ S.Om, ∀ g : List A → ℝ, (∀ u, g u ≤ 1) →
      proc S kap good h T w g ≤ 1 := by
    intro T
    induction T with
    | zero =>
      intro w _ g hg
      change h w * g [] ≤ 1
      exact (mul_le_mul_of_nonneg_left (hg []) (h0 w)).trans (by rw [mul_one]; exact h1 w)
    | succ T ih =>
      intro w hw g hg
      by_cases hb : good w
      · rw [proc_succ_good T hb]; exact hg []
      rw [proc_succ_bad T hb]
      refine le_trans (sum_le_sum fun a _ => ?_) (K.kap1 w hw hb).le
      by_cases hk : kap w a = 0
      · simp [hk]
      have ha := K.kapA w hw hb a hk
      exact mul_le_of_le_one_right (K.kap0 w hw hb a)
        (ih _ (K.hclos a w hw ha) _ fun u => hg _)
  intro T
  induction T with
  | zero =>
    intro w _ R _
    change h w * (if Toolbox.Landmarks.Cons S R [] then (1 : ℝ) else 0) ≤ _
    refine le_trans (mul_le_of_le_one_left ?_ (h1 w)) (nil R)
    split_ifs <;> norm_num
  | succ T ih =>
    intro w hw R hR
    by_cases hb : good w
    · rw [proc_succ_good T hb]; exact nil R
    by_cases hRe : R = ∅
    · rw [hRe, prod_empty]
      exact le1 _ w hw _ fun u => by split_ifs <;> norm_num
    rw [proc_succ_bad T hb]
    by_cases hv : ∃ y ∈ R, ind w ∈ S.supp y.2
    swap
    · push Not at hv
      have step : ∀ a, kap w a * proc S kap good h T (act S a w)
          (fun u => if Toolbox.Landmarks.Cons S R (a :: u) then (1 : ℝ) else 0)
          ≤ kap w a * ∏ x ∈ R, p x.2 := by
        intro a
        by_cases hk : kap w a = 0
        · simp [hk]
        have ha := K.kapA w hw hb a hk
        have hi := kapI w hw hb a hk
        have e : (fun u => if Toolbox.Landmarks.Cons S R (a :: u) then (1 : ℝ) else 0)
            = fun u => if Toolbox.Landmarks.Cons S R u then 1 else 0 := by
          funext u
          refine if_congr ?_ rfl rfl
          constructor
          · rintro (h | ⟨k, hk', _⟩ | ⟨_, h⟩)
            · exact absurd h hRe
            · exact absurd (hi ▸ hidx a) (hv _ hk')
            · exact h
          · exact fun h => Or.inr (Or.inr ⟨fun y hy => hi ▸ hv y hy, h⟩)
        rw [e]
        exact mul_le_mul_of_nonneg_left (ih _ (K.hclos a w hw ha) R hR) (K.kap0 w hw hb a)
      refine (sum_le_sum fun a _ => step a).trans (le_of_eq ?_)
      rw [← sum_mul, K.kap1 w hw hb, one_mul]
    · -- only the deepest element containing the index can be chosen
      obtain ⟨y0, hy0, hmax⟩ := exists_max_image (R.filter fun y => ind w ∈ S.supp y.2) Prod.fst
        (by obtain ⟨y, hy, h⟩ := hv; exact ⟨y, mem_filter.2 ⟨hy, h⟩⟩)
      obtain ⟨y0R, y0v⟩ := mem_filter.1 hy0
      have only : ∀ a, a ≠ y0.2 → kap w a * proc S kap good h T (act S a w)
          (fun u => if Toolbox.Landmarks.Cons S R (a :: u) then (1 : ℝ) else 0) = 0 := by
        intro a hne
        by_cases hk : kap w a = 0
        · simp [hk]
        have hi := kapI w hw hb a hk
        have e : (fun u => if Toolbox.Landmarks.Cons S R (a :: u) then (1 : ℝ) else 0)
            = fun _ => 0 := by
          funext u
          rw [if_neg]
          rintro (h | ⟨k, hk', hm, _⟩ | ⟨h, _⟩)
          · exact hRe h
          · have h1 : y0.1 ≤ k := hm y0 y0R (hi ▸ y0v)
            have h2 : k ≤ y0.1 := hmax (k, a) (mem_filter.2 ⟨hk', hi ▸ hidx a⟩)
            have e1 : k = y0.1 := le_antisymm h2 h1
            refine hR (k, a) hk' y0 y0R e1 (fun c => hne (by rw [← c])) ?_
            exact fun c => disjoint_left.1 c (hidx a) (hi ▸ y0v)
          · exact h y0 y0R (hi ▸ y0v)
        rw [e, proc_zero, mul_zero]
      rw [sum_eq_single y0.2 (fun a _ h => only a h) (fun h => absurd (mem_univ _) h)]
      by_cases hk : kap w y0.2 = 0
      · rw [hk, zero_mul]; exact P0 R
      have ha := K.kapA w hw hb y0.2 hk
      have hi := kapI w hw hb y0.2 hk
      have hw' := K.hclos _ w hw ha
      have hle : proc S kap good h T (act S y0.2 w)
          (fun u => if Toolbox.Landmarks.Cons S R (y0.2 :: u) then (1 : ℝ) else 0)
          ≤ ∏ x ∈ R.erase y0, p x.2 := by
        refine le_trans (proc_mono K h0 T _ hw' _ _ fun u _ _ => ?_)
          (ih _ hw' (R.erase y0) (hR.mono (erase_subset _ _)))
        by_cases hc : Toolbox.Landmarks.Cons S R (y0.2 :: u)
        swap
        · rw [if_neg hc]; split_ifs <;> norm_num
        rw [if_pos hc, if_pos]
        rcases hc with hc | ⟨k, hk', hm, hc⟩ | ⟨hc, _⟩
        · exact absurd hc hRe
        · have h1 : y0.1 ≤ k := hm y0 y0R (hi ▸ y0v)
          have h2 : k ≤ y0.1 := hmax (k, y0.2) (mem_filter.2 ⟨hk', hi ▸ hidx y0.2⟩)
          have e1 : (k, y0.2) = y0 := Prod.ext (le_antisymm h2 h1) rfl
          rwa [e1] at hc
        · exact absurd (hi ▸ y0v) (hc y0 y0R)
      refine (mul_le_mul (kapp w hw hb y0.2) hle
        (proc_nonneg K h0 T hw' _ fun u => by split_ifs <;> norm_num) (p0 _)).trans (le_of_eq ?_)
      exact mul_prod_erase R (fun x => p x.2) y0R

end

end Realization.Witness
