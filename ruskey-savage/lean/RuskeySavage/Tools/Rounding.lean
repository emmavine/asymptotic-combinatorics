module

public import RuskeySavage.Statements.ChoiceAndCuts

@[expose] public section

/-!
# The rounding lemma: simultaneous rounding of the edge weights and of the degrees

We keep every edge value and every degree between the floor and the ceiling of its initial value and we
maximise the number of integer quantities. A non-integer edge gives an alternating path or even cycle
along which one more quantity can be made integer.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset Combined

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Alternating weight along the sequence `f 0, ..., f m`. -/
def altW (f : ℕ → α) (m : ℕ) : Sym2 α → ℝ :=
  fun e => ∑ i ∈ range m, (-1) ^ i * if e = s(f i, f (i + 1)) then 1 else 0

lemma wdeg_single {a b : α} (hab : a ≠ b) (v : α) :
    wdeg (fun e => if e = s(a, b) then (1:ℝ) else 0) v =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  unfold wdeg
  by_cases ha : v = a
  · subst ha
    have : ∀ u, (s(v, u) = s(v, b)) = (u = b) := fun u => propext Sym2.congr_right
    simp only [this, sum_ite_eq', mem_univ, if_true, if_neg hab, add_zero]
  by_cases hb : v = b
  · subst hb
    have : ∀ u, (s(v, u) = s(a, v)) = (u = a) := fun u => by
      rw [Sym2.eq_swap (a := a)]; exact propext Sym2.congr_right
    simp only [this, sum_ite_eq', mem_univ, if_true, if_neg ha, zero_add]
  rw [if_neg ha, if_neg hb, add_zero]
  refine sum_eq_zero fun u _ => if_neg fun h => ?_
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [ha h1, hb h1]

lemma wdeg_altW {f : ℕ → α} {m : ℕ} (hf : ∀ i < m, f i ≠ f (i + 1)) (v : α) :
    wdeg (altW f m) v =
      (if v = f 0 then 1 else 0) - (-1) ^ m * if v = f m then 1 else 0 := by
  have h1 : wdeg (altW f m) v = ∑ i ∈ range m,
      (-1) ^ i * wdeg (fun e => if e = s(f i, f (i + 1)) then (1:ℝ) else 0) v := by
    unfold wdeg altW
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  have h2 := sum_range_sub' (fun i => (-1:ℝ) ^ i * if v = f i then 1 else 0) m
  simp only [pow_zero, one_mul] at h2
  rw [h1, ← h2]
  refine sum_congr rfl fun i hi => ?_
  rw [wdeg_single (hf i (mem_range.1 hi)), pow_succ]; ring

lemma altW_ne_zero {f : ℕ → α} {m : ℕ} (hm : 0 < m)
    (h : ∀ i < m, s(f i, f (i + 1)) = s(f 0, f 1) → i = 0) : altW f m s(f 0, f 1) = 1 := by
  unfold altW
  rw [sum_eq_single_of_mem 0 (mem_range.2 hm)]
  · simp
  · intro i hi hi0
    rw [if_neg (fun e => hi0 (h i (mem_range.1 hi) e.symm)), mul_zero]

lemma altW_supp {f : ℕ → α} {m : ℕ} {e : Sym2 α} (h : altW f m e ≠ 0) :
    ∃ i < m, e = s(f i, f (i + 1)) := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, mem_range.1 hi, ?_⟩
  by_contra hc
  exact hne (by rw [if_neg hc, mul_zero])

/-- The combinatorial core: a nonempty bipartite set of edges `F` such that no vertex of `C` has exactly
one `F`-neighbour carries a nonzero weight whose degree vanishes on `C`. -/
theorem exists_direction (left : α → Prop) (F : Finset (Sym2 α)) (C : α → Prop)
    (hbip : ∀ u v, s(u, v) ∈ F → (left u ↔ ¬ left v))
    (hC : ∀ v w, C v → s(v, w) ∈ F → ∃ w', w' ≠ w ∧ s(v, w') ∈ F) (hF : F.Nonempty) :
    ∃ P : Sym2 α → ℝ, (∃ e, P e ≠ 0) ∧ (∀ e, P e ≠ 0 → e ∈ F) ∧ ∀ v, C v → wdeg P v = 0 := by
  classical
  have hloop : ∀ u v, s(u, v) ∈ F → u ≠ v := fun u v h e => by
    subst e; exact iff_not_self (hbip u u h)
  -- paths
  let IsP : ℕ → (ℕ → α) → Prop := fun n f =>
    (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) ∧ ∀ i < n, s(f i, f (i + 1)) ∈ F
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with
  | h a b =>
  have h1 : ∃ f, IsP 1 f := by
    refine ⟨fun i => if i = 0 then a else b, fun i hi j hj h => ?_, fun i hi => ?_⟩
    · have hab := hloop a b he
      have : i = 0 ∨ i = 1 := by omega
      have : j = 0 ∨ j = 1 := by omega
      rcases ‹i = 0 ∨ i = 1› with rfl | rfl <;> rcases ‹j = 0 ∨ j = 1› with rfl | rfl <;>
        simp_all [eq_comm]
    · have : i = 0 := by omega
      subst this
      simpa using he
  have hbound : ∀ n f, IsP n f → n < Fintype.card α := by
    intro n f hf
    have : (range (n + 1)).card ≤ (univ : Finset α).card :=
      card_le_card_of_injOn f (fun _ _ => mem_univ _) (fun i hi j hj h =>
        hf.1 i (Nat.lt_succ_iff.1 (mem_range.1 hi)) j (Nat.lt_succ_iff.1 (mem_range.1 hj)) h)
    simpa using this
  set N := Nat.findGreatest (fun n => ∃ f, IsP n f) (Fintype.card α) with hN
  have hcard : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  have hN1 : 1 ≤ N := Nat.le_findGreatest hcard h1
  obtain ⟨f, hf⟩ : ∃ f, IsP N f := Nat.findGreatest_spec (P := fun n => ∃ f, IsP n f) hcard h1
  have hmax : ∀ f', ¬ IsP (N + 1) f' := by
    intro f' hf'
    have := hbound _ _ hf'
    exact Nat.findGreatest_is_greatest (P := fun n => ∃ f, IsP n f) (Nat.lt_succ_self N)
      (by omega) ⟨f', hf'⟩
  -- an end of a longest path either is free or closes an even cycle
  have hend : ∀ g, IsP N g → C (g N) →
      ∃ P : Sym2 α → ℝ, (∃ e, P e ≠ 0) ∧ (∀ e, P e ≠ 0 → e ∈ F) ∧ ∀ v, C v → wdeg P v = 0 := by
    intro g hg hCg
    have hlast : s(g N, g (N - 1)) ∈ F := by
      have := hg.2 (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at this
      rwa [Sym2.eq_swap]
    obtain ⟨w, hw, hwF⟩ := hC _ _ hCg hlast
    obtain ⟨j, hjN, rfl⟩ : ∃ j ≤ N, g j = w := by
      by_contra hno
      push Not at hno
      refine hmax (fun i => if i ≤ N then g i else w) ⟨fun i hi j hj h => ?_, fun i hi => ?_⟩
      · by_cases h1 : i ≤ N <;> by_cases h2 : j ≤ N <;> simp only [h1, h2, if_true, if_false] at h
        · exact hg.1 i h1 j h2 h
        · exact absurd h (hno i h1)
        · exact absurd h.symm (hno j h2)
        · omega
      · rcases Nat.lt_or_ge i N with h | h
        · simpa [h.le, Nat.succ_le_of_lt h] using hg.2 i h
        · have hi' : i = N := by omega
          subst hi'
          simpa using hwF
    have hjn : j ≠ N := fun h => hloop _ _ hwF (by rw [h])
    have hjn1 : j ≠ N - 1 := fun h => hw (by rw [h])
    set m := N - j + 1 with hm
    set c : ℕ → α := fun i => if i < m then g (j + i) else g j with hc
    have hcF : ∀ i < m, s(c i, c (i + 1)) ∈ F := by
      intro i hi
      by_cases h : i + 1 < m
      · simp only [hc, hi, h, if_true]
        rw [← Nat.add_assoc]
        exact hg.2 (j + i) (by omega)
      · simp only [hc, hi, h, if_true, if_false]
        rw [show j + i = N by omega]
        exact hwF
    have hc0 : c 0 = g j := by simp [hc, hm]
    have hcm : c m = g j := by simp [hc]
    have hceven : Even m := by
      have alt : ∀ i ≤ m, (left (c i) ↔ (left (c 0) ↔ Even i)) := by
        intro i
        induction i with
        | zero => simp
        | succ k ih =>
          intro hk
          have h1 := hbip _ _ (hcF k (by omega))
          have h2 := ih (by omega)
          rw [Nat.even_add_one]
          by_cases x : left (c k) <;> by_cases y : left (c (k + 1)) <;>
            by_cases z : left (c 0) <;> simp_all
      have := alt m le_rfl
      rw [hcm, ← hc0] at this
      by_cases z : left (c 0)
      · exact (this.1 z).1 z
      · by_contra hm'
        exact z (this.2 (iff_of_false z hm'))
    have hne : ∀ i < m, c i ≠ c (i + 1) := fun i hi => hloop _ _ (hcF i hi)
    refine ⟨altW c m, ⟨s(c 0, c 1), ?_⟩, fun e he' => ?_, fun v _ => ?_⟩
    · rw [altW_ne_zero (by omega)]
      · exact one_ne_zero
      intro i hi h
      have h3 : 3 ≤ m := by omega
      have c0 : c 0 = g (j + 0) := by simp [hc, hm]
      have c1 : c 1 = g (j + 1) := by simp [hc, show 1 < m by omega]
      have ci : c i = g (j + i) := by simp [hc, hi]
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [ci, c0] at h1
        have := hg.1 _ (by omega) _ (by omega) h1
        omega
      · rw [ci, c1] at h1
        have e1 := hg.1 _ (by omega) _ (by omega) h1
        have hi1 : i = 1 := by omega
        subst hi1
        have c2 : c 2 = g (j + 2) := by simp [hc, show 2 < m by omega]
        rw [show (1:ℕ) + 1 = 2 from rfl, c2, c0] at h2
        have := hg.1 _ (by omega) _ (by omega) h2
        omega
    · obtain ⟨i, hi, rfl⟩ := altW_supp he'
      exact hcF i hi
    · rw [wdeg_altW hne, hc0, hcm, hceven.neg_one_pow, one_mul, sub_self]
  by_cases hCn : C (f N)
  · exact hend f hf hCn
  by_cases hC0 : C (f 0)
  · -- reverse the path
    have hr : IsP N (fun i => f (N - i)) := by
      refine ⟨fun i hi j hj h => ?_, fun i hi => ?_⟩
      · have := hf.1 _ (by omega) _ (by omega) h
        omega
      · have := hf.2 (N - (i + 1)) (by omega)
        rw [show N - (i + 1) + 1 = N - i by omega, Sym2.eq_swap] at this
        exact this
    exact hend _ hr (by simpa using hC0)
  · have hne : ∀ i < N, f i ≠ f (i + 1) := fun i hi => hloop _ _ (hf.2 i hi)
    refine ⟨altW f N, ⟨s(f 0, f 1), ?_⟩, fun e he' => ?_, fun v hv => ?_⟩
    · rw [altW_ne_zero (by omega)]
      · exact one_ne_zero
      intro i hi h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hf.1 _ (by omega) _ (by omega) h1
      · have e1 := hf.1 i (by omega) 1 (by omega) h1
        have e2 := hf.1 (i + 1) (by omega) 0 (by omega) h2
        omega
    · obtain ⟨i, hi, rfl⟩ := altW_supp he'
      exact hf.2 i hi
    · have a1 : v ≠ f 0 := fun h => hC0 (h ▸ hv)
      have a2 : v ≠ f N := fun h => hCn (h ▸ hv)
      rw [wdeg_altW hne, if_neg a1, if_neg a2, mul_zero, sub_zero]

/-- `x` is an integer. -/
def IsInt (x : ℝ) : Prop := ∃ j : ℤ, x = j

lemma isInt_floor_eq {x : ℝ} (h : IsInt x) : (⌊x⌋ : ℝ) = x ∧ (⌈x⌉ : ℝ) = x := by
  obtain ⟨j, rfl⟩ := h; simp

lemma IsInt.add {x y : ℝ} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩

lemma IsInt.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A quantity that is rounded: an edge value or a degree. -/
def val (Z : Sym2 α → ℝ) : Sym2 α ⊕ α → ℝ := Sum.elim Z (wdeg Z)

lemma val_add (Z P : Sym2 α → ℝ) (t : ℝ) (i : Sym2 α ⊕ α) :
    val (fun e => Z e + t * P e) i = val Z i + t * val P i := by
  cases i with
  | inl e => rfl
  | inr v => simp [val, wdeg, sum_add_distrib, mul_sum]

/-- Rounding with mesh one. -/
theorem round_one (left : α → Prop) (E : Finset (Sym2 α)) (Y : Sym2 α → ℝ)
    (hbip : ∀ u v, s(u, v) ∈ E → (left u ↔ ¬ left v)) (hY : IsWeight E Y) :
    ∃ Z : Sym2 α → ℝ, (∀ e, IsInt (Z e)) ∧
      ∀ i, (⌊val Y i⌋ : ℝ) ≤ val Z i ∧ val Z i ≤ ⌈val Y i⌉ := by
  classical
  let Good : (Sym2 α → ℝ) → Prop := fun Z =>
    ∀ i, (⌊val Y i⌋ : ℝ) ≤ val Z i ∧ val Z i ≤ ⌈val Y i⌉
  let cnt : (Sym2 α → ℝ) → ℕ := fun Z => (univ.filter fun i => IsInt (val Z i)).card
  set K := Fintype.card (Sym2 α ⊕ α) with hK
  have hcnt : ∀ Z, cnt Z ≤ K := fun Z => card_le_univ _
  have hY0 : Good Y := fun i => ⟨Int.floor_le _, Int.le_ceil _⟩
  obtain ⟨Z, hZ, hcZ⟩ := Nat.findGreatest_spec (P := fun k => ∃ Z, Good Z ∧ cnt Z = k)
    (hcnt Y) ⟨Y, hY0, rfl⟩
  have hmax : ∀ Z', Good Z' → cnt Z' ≤ cnt Z := by
    intro Z' hZ'
    rw [hcZ]
    exact Nat.le_findGreatest (hcnt Z') ⟨Z', hZ', rfl⟩
  refine ⟨Z, ?_, hZ⟩
  by_contra hne
  push Not at hne
  set F := univ.filter fun e => ¬ IsInt (Z e) with hF
  have hFmem : ∀ e, e ∈ F ↔ ¬ IsInt (Z e) := fun e => by simp [hF]
  have hFE : ∀ e ∈ F, e ∈ E := by
    intro e he
    by_contra hc
    refine (hFmem e).1 he ⟨0, ?_⟩
    have := hZ (Sum.inl e)
    simp only [val, Sum.elim_inl, hY.off e hc, Int.floor_zero, Int.ceil_zero, Int.cast_zero] at this
    rw [Int.cast_zero]; exact le_antisymm this.2 this.1
  obtain ⟨P, ⟨e₀, he₀⟩, hPF, hPC⟩ := exists_direction left F (fun v => IsInt (wdeg Z v))
    (fun u v h => hbip u v (hFE _ h))
    (fun v w hv hw => by
      by_contra hc
      push Not at hc
      apply (hFmem _).1 hw
      have h1 : IsInt (∑ u ∈ univ.erase w, Z s(v, u)) := by
        refine IsInt.sum fun u hu => ?_
        by_contra hu'
        exact hc u (ne_of_mem_erase hu) ((hFmem _).2 hu')
      have h2 := sum_erase_add univ (fun u => Z s(v, u)) (mem_univ w)
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := h1
      refine ⟨a - b, ?_⟩
      unfold wdeg at ha
      push_cast
      linarith)
    (by
      obtain ⟨e, he⟩ := hne
      exact ⟨e, (hFmem e).2 he⟩)
  have hfix : ∀ i, IsInt (val Z i) → val P i = 0 := by
    rintro (e | v) h
    · by_contra hc
      exact (hFmem _).1 (hPF _ hc) h
    · exact hPC v h
  set S := univ.filter fun i => val P i ≠ 0 with hS
  have hSne : S.Nonempty := ⟨Sum.inl e₀, mem_filter.2 ⟨mem_univ _, he₀⟩⟩
  set tgt : Sym2 α ⊕ α → ℝ := fun i =>
    if 0 < val P i then (⌈val Z i⌉ : ℝ) else (⌊val Z i⌋ : ℝ) with htgt
  set τ : Sym2 α ⊕ α → ℝ := fun i => (tgt i - val Z i) / val P i with hτ
  have hτpos : ∀ i ∈ S, 0 < τ i := by
    intro i hi
    have hP : val P i ≠ 0 := (mem_filter.1 hi).2
    have hni : ¬ IsInt (val Z i) := fun h => hP (hfix i h)
    simp only [hτ, htgt]
    rcases lt_or_gt_of_ne hP with h | h
    · rw [if_neg (not_lt.2 h.le)]
      refine div_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne (Int.floor_le _) fun e => ?_)) h
      exact hni ⟨_, e.symm⟩
    · rw [if_pos h]
      refine div_pos (sub_pos.2 (lt_of_le_of_ne (Int.le_ceil _) fun e => ?_)) h
      exact hni ⟨_, e⟩
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image S τ hSne
  set t := τ i₀ with ht
  have ht0 : 0 < t := hτpos _ hi₀
  set Z' : Sym2 α → ℝ := fun e => Z e + t * P e with hZ'
  have hv' : ∀ i, val Z' i = val Z i + t * val P i := fun i => val_add Z P t i
  have hbox : ∀ i, (⌊val Z i⌋ : ℝ) ≤ val Z' i ∧ val Z' i ≤ ⌈val Z i⌉ := by
    intro i
    rw [hv']
    by_cases hP : val P i = 0
    · rw [hP, mul_zero, add_zero]; exact ⟨Int.floor_le _, Int.le_ceil _⟩
    have hi : i ∈ S := mem_filter.2 ⟨mem_univ _, hP⟩
    have hle := hmin i hi
    have h1 : τ i * val P i = tgt i - val Z i := div_mul_cancel₀ _ hP
    have hfl := Int.floor_le (val Z i)
    have hce := Int.le_ceil (val Z i)
    rcases lt_or_gt_of_ne hP with h | h
    · have h2 : τ i * val P i ≤ t * val P i := mul_le_mul_of_nonpos_right hle h.le
      have h3 : tgt i = ⌊val Z i⌋ := if_neg (not_lt.2 h.le)
      have h4 : t * val P i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le h.le
      constructor <;> linarith
    · have h2 : t * val P i ≤ τ i * val P i := mul_le_mul_of_nonneg_right hle h.le
      have h3 : tgt i = ⌈val Z i⌉ := if_pos h
      have h4 : 0 ≤ t * val P i := mul_nonneg ht0.le h.le
      constructor <;> linarith
  have hGood : Good Z' := by
    intro i
    refine ⟨le_trans ?_ (hbox i).1, le_trans (hbox i).2 ?_⟩
    · exact_mod_cast Int.le_floor.2 (hZ i).1
    · exact_mod_cast Int.ceil_le.2 (hZ i).2
  have hlt : cnt Z < cnt Z' := by
    refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · have h := (mem_filter.1 hi).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rwa [hv', hfix i h, mul_zero, add_zero]
    · have hP : val P i₀ ≠ 0 := (mem_filter.1 hi₀).2
      have hnew : i₀ ∈ univ.filter fun i => IsInt (val Z' i) := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have : val Z' i₀ = tgt i₀ := by
          rw [hv', ht]
          simp only [hτ]
          rw [div_mul_cancel₀ _ hP]; ring
        rw [this]
        simp only [htgt]
        split_ifs <;> exact ⟨_, rfl⟩
      exact hP (hfix _ (mem_filter.1 (hsub hnew)).2)
  exact absurd (hmax Z' hGood) (not_le.2 hlt)

/-- **The rounding lemma.** -/
theorem toolRounding : ToolRounding := by
  intro α _ _ E left Y h hbip hY hh
  obtain ⟨Z, hint, hbox⟩ := round_one left E (fun e => Y e / h) hbip
    ⟨fun e => div_nonneg (hY.nonneg e) hh.le, fun e he => by simp [hY.off e he]⟩
  have hdeg : ∀ (W : Sym2 α → ℝ) (c : ℝ) v, wdeg (fun e => W e * c) v = wdeg W v * c :=
    fun W c v => by simp [wdeg, sum_mul]
  have key : ∀ x z : ℝ, (⌊x / h⌋ : ℝ) ≤ z → z ≤ ⌈x / h⌉ → IsInt z →
      |z * h - x| < h ∧ ((∃ j : ℤ, x = j * h) → z * h = x) := by
    intro x z h1 h2 h3
    have hx : x / h * h = x := div_mul_cancel₀ _ hh.ne'
    have a : x / h - 1 < z := lt_of_lt_of_le (Int.sub_one_lt_floor _) h1
    have b : z < x / h + 1 := lt_of_le_of_lt h2 (Int.ceil_lt_add_one _)
    constructor
    · rw [abs_lt]
      have a' := mul_lt_mul_of_pos_right a hh
      have b' := mul_lt_mul_of_pos_right b hh
      rw [sub_mul, one_mul, hx] at a'
      rw [add_mul, one_mul, hx] at b'
      constructor <;> linarith
    · rintro ⟨j, hj⟩
      have e : x / h = j := by rw [hj, mul_div_assoc, div_self hh.ne', mul_one]
      rw [e, Int.floor_intCast] at h1
      rw [e, Int.ceil_intCast] at h2
      rw [le_antisymm h2 h1, hj]
  have hZ0 : ∀ e, 0 ≤ Z e := fun e => by
    refine le_trans ?_ (hbox (Sum.inl e)).1
    exact_mod_cast Int.floor_nonneg.2 (div_nonneg (hY.nonneg e) hh.le)
  refine ⟨fun e => Z e * h, ⟨fun e => mul_nonneg (hZ0 e) hh.le, fun e he => ?_⟩, fun e => ?_, fun v => ?_⟩
  · have := (hbox (Sum.inl e)).2
    simp only [val, Sum.elim_inl, hY.off e he, zero_div, Int.ceil_zero, Int.cast_zero] at this
    change Z e * h = 0
    rw [le_antisymm this (hZ0 e), zero_mul]
  · have k := key (Y e) (Z e) (hbox (Sum.inl e)).1 (hbox (Sum.inl e)).2 (hint e)
    obtain ⟨j, hj⟩ := hint e
    exact ⟨⟨j, show Z e * h = j * h by rw [hj]⟩, k⟩
  · have hd : wdeg (fun e => Y e / h) v = wdeg Y v / h := by
      simpa only [div_eq_mul_inv] using hdeg Y h⁻¹ v
    have b := hbox (Sum.inr v)
    simp only [val, Sum.elim_inr, hd] at b
    rw [hdeg]
    exact key _ _ b.1 b.2 (IsInt.sum fun u _ => hint _)

end Combined.Flow
