module

public import BoundedDegree.Local.Cumulants.Formula

@[expose] public section

/-!
# The vanishing rules (R1), (R2), (R3) and connectivity
-/

namespace BoundedDegree.Local

open Finset BoundedDegree.Cum
open scoped Classical

noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The number of powers of `ξ_u` carried by the items of `B`. -/
def dg (h : ι → Item V) (B : Finset ι) (u : V) : ℕ := ∑ i ∈ B, (vtx (h i)).count u

lemma count_degs (h : ι → Item V) (B : Finset ι) (u : V) :
    (degs (B.val.map h)).count u = dg h B u := by
  rw [degs, Multiset.bind_map, Multiset.count_bind]
  rfl

lemma Mf_momS (m : ℕ → ℂ) (h : ι → Item V) (B : Finset ι) :
    Mf (momS m) h B = if Valid (B.val.map h) then ∏ u, m (dg h B u) else 0 := by
  unfold Mf momS
  congr 1
  exact prod_congr rfl fun u _ => by
    rw [← count_degs]
    congr!

lemma valid_nodup {h : ι → Item V} {B : Finset ι} (hv : Valid (B.val.map h)) :
    (∀ i ∈ B, ∀ k ∈ B, ∀ e ∈ apair (h i), e ∈ apair (h k) → i = k)
      ∧ (∀ i ∈ B, ∀ e ∈ apair (h i), ¬e.IsDiag) := by
  obtain ⟨h1, h2⟩ := hv
  rw [Multiset.bind_map] at h1 h2
  rw [Multiset.nodup_bind] at h1
  refine ⟨fun i hi k hk e he he' => ?_, fun i hi e he => h2 e (Multiset.mem_bind.2 ⟨i, hi, he⟩)⟩
  by_contra hik
  have hsym : Std.Symm (fun a b : ι => Disjoint (apair (h a)) (apair (h b))) := ⟨fun _ _ h => h.symm⟩
  have := h1.2.forall hi hk hik
  exact Multiset.disjoint_left.1 this he he'

/-- (R1): a non-zero cumulant gives no vertex exactly one power. -/
lemma kap_dg_ne_one {m : ℕ → ℂ} (h1 : m 1 = 0) (h : ι → Item V) (hk : kap m h ≠ 0) (u : V) :
    dg h univ u ≠ 1 := by
  refine of_cum_ne_zero (Mf (momS m) h) (fun B => ∀ u, dg h B u ≠ 1) (fun B hB u hu => ?_)
    (fun B C hd hB hC u => ?_) univ hk u
  · refine hB ?_
    rw [Mf_momS]
    split_ifs
    · exact prod_eq_zero (mem_univ u) (by rw [hu, h1])
    · rfl
  · have e : dg h (B ∪ C) u = dg h B u + dg h C u := sum_union hd
    have := hB u
    have := hC u
    omega

/-- The number of marks in `B`. -/
def nmk (h : ι → Item V) (B : Finset ι) : ℕ := (B.filter fun i => (h i).isRight).card

/-- Some adjacency pair is carried by two items of `B`. -/
def Dup (h : ι → Item V) (B : Finset ι) (e : Sym2 V) : Prop :=
  ∃ i ∈ B, ∃ k ∈ B, i ≠ k ∧ e ∈ apair (h i) ∧ e ∈ apair (h k)

lemma vtx_of_apair {a : Item V} {e : Sym2 V} (he : e ∈ apair a) {u : V} (hu : u ∈ e) :
    u ∈ vtx a := by
  rcases a with ⟨b, x, y⟩ | x
  · cases b
    · simp [apair] at he
    · simp only [apair, Multiset.mem_singleton] at he
      subst he
      simpa [vtx] using hu
  · simp [apair] at he

/-- (R2): a repeated adjacency link forces four powers at each of its ends. -/
lemma kap_dup {m : ℕ → ℂ} (h1 : m 1 = 0) (h : ι → Item V) (hk : kap m h ≠ 0) {e : Sym2 V}
    (hd : Dup h univ e) : ¬e.IsDiag ∧ ∀ u ∈ e, 4 ≤ dg h univ u := by
  have key : (∀ u, dg h univ u ≠ 1) ∧ (∀ i ∈ (univ : Finset ι), ∀ e ∈ apair (h i), ¬e.IsDiag)
      ∧ ∀ e, Dup h univ e → ∀ u ∈ e, 4 ≤ dg h univ u := by
    refine of_cum_ne_zero (Mf (momS m) h) (fun B => (∀ u, dg h B u ≠ 1)
      ∧ (∀ i ∈ B, ∀ e ∈ apair (h i), ¬e.IsDiag) ∧ ∀ e, Dup h B e → ∀ u ∈ e, 4 ≤ dg h B u)
      (fun B hB => ?_) (fun B C hBC hB hC => ?_) univ hk
    · have hv : Valid (B.val.map h) := by
        by_contra hv
        exact hB (by rw [Mf_momS, if_neg hv])
      refine ⟨fun u hu => hB ?_, (valid_nodup hv).2, fun e ⟨i, hi, k, hk', hik, he, he'⟩ => ?_⟩
      · rw [Mf_momS, if_pos hv]
        exact prod_eq_zero (mem_univ u) (by rw [hu, h1])
      · exact absurd ((valid_nodup hv).1 i hi k hk' e he he') hik
    · have eu : ∀ u, dg h (B ∪ C) u = dg h B u + dg h C u := fun u => sum_union hBC
      refine ⟨fun u => ?_, fun i hi => ?_, fun e he u hu => ?_⟩
      · rw [eu]
        have := hB.1 u
        have := hC.1 u
        omega
      · rcases mem_union.1 hi with hi | hi
        exacts [hB.2.1 i hi, hC.2.1 i hi]
      · obtain ⟨i, hi, k, hk', hik, hei, hek⟩ := he
        rw [eu]
        have two : ∀ (A : Finset ι), (∀ u, dg h A u ≠ 1) → ∀ i ∈ A, e ∈ apair (h i) → 2 ≤ dg h A u := by
          intro A hA i hi he
          have h1 : 1 ≤ (vtx (h i)).count u := Multiset.count_pos.2 (vtx_of_apair he hu)
          have h2 : (vtx (h i)).count u ≤ dg h A u :=
            single_le_sum (f := fun i => (vtx (h i)).count u) (fun _ _ => Nat.zero_le _) hi
          have := hA u
          omega
        rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hk' with hk' | hk'
        · exact le_add_right (hB.2.2 e ⟨i, hi, k, hk', hik, hei, hek⟩ u hu)
        · exact add_le_add (two B hB.1 i hi hei) (two C hC.1 k hk' hek)
        · exact add_le_add (two B hB.1 k hk' hek) (two C hC.1 i hi hei)
        · exact le_add_left (hC.2.2 e ⟨i, hi, k, hk', hik, hei, hek⟩ u hu)
  refine ⟨?_, key.2.2 e hd⟩
  obtain ⟨i, hi, _, _, _, hei, _⟩ := hd
  exact key.2.1 i hi e hei

/-- A non-zero cumulant has no adjacency loop. -/
lemma kap_no_loop {m : ℕ → ℂ} (h : ι → Item V) (hk : kap m h ≠ 0) :
    ∀ i, ∀ e ∈ apair (h i), ¬e.IsDiag := by
  intro i
  have key : ∀ i ∈ (univ : Finset ι), ∀ e ∈ apair (h i), ¬e.IsDiag := by
    refine of_cum_ne_zero (Mf (momS m) h) (fun B => ∀ i ∈ B, ∀ e ∈ apair (h i), ¬e.IsDiag)
      (fun B hB => ?_) (fun B C _ hB hC i hi => ?_) univ hk
    · have hv : Valid (B.val.map h) := by
        by_contra hv
        exact hB (by rw [Mf_momS, if_neg hv])
      exact (valid_nodup hv).2
    · rcases mem_union.1 hi with hi | hi
      exacts [hB i hi, hC i hi]
  exact key i (mem_univ i)

/-- Factorisation: a cumulant over items with separated vertices vanishes. -/
lemma kap_split {m : ℕ → ℂ} (h0 : m 0 = 1) (h : ι → Item V) (P : V → Prop)
    (hP : ∀ i, (∀ u ∈ vtx (h i), P u) ∨ ∀ u ∈ vtx (h i), ¬P u)
    (h1 : ∃ i, ∀ u ∈ vtx (h i), P u) (h2 : ∃ i, ∀ u ∈ vtx (h i), ¬P u) : kap m h = 0 := by
  have hne : ∀ i, ∃ u, u ∈ vtx (h i) := by
    intro i
    rcases h i with ⟨b, x, y⟩ | x
    · exact ⟨x, by simp [vtx]⟩
    · exact ⟨x, by simp [vtx]⟩
  set Q : ι → Prop := fun i => ∀ u ∈ vtx (h i), P u with hQ
  have hnQ : ∀ i, ¬Q i → ∀ u ∈ vtx (h i), ¬P u := fun i hi => (hP i).resolve_left hi
  refine cum_eq_zero_of_factor (Mf (momS m) h)
    (Mf_empty (momS_zero h0) h) Q univ (fun B _ => ?_) ?_ ?_
  · have hz1 : ∀ u, ¬P u → dg h (B.filter Q) u = 0 := fun u hu =>
      sum_eq_zero fun i hi => Multiset.count_eq_zero.2 fun hm => hu ((mem_filter.1 hi).2 u hm)
    have hz2 : ∀ u, P u → dg h (B.filter fun i => ¬Q i) u = 0 := fun u hu =>
      sum_eq_zero fun i hi => Multiset.count_eq_zero.2 fun hm => hnQ i (mem_filter.1 hi).2 u hm hu
    have hsum : ∀ u, dg h B u = dg h (B.filter Q) u + dg h (B.filter fun i => ¬Q i) u := fun u =>
      (sum_filter_add_sum_filter_not B Q _).symm
    have hv : Valid (B.val.map h) ↔ Valid ((B.filter Q).val.map h)
        ∧ Valid ((B.filter fun i => ¬Q i).val.map h) := by
      have e : B.val.map h = (B.filter Q).val.map h + (B.filter fun i => ¬Q i).val.map h := by
        rw [← Multiset.map_add, filter_val, filter_val, Multiset.filter_add_not]
      unfold Valid
      rw [e, Multiset.add_bind, Multiset.nodup_add]
      have hdis : Disjoint (((B.filter Q).val.map h).bind apair)
          (((B.filter fun i => ¬Q i).val.map h).bind apair) := by
        rw [Multiset.disjoint_left]
        intro e he he'
        rw [Multiset.bind_map, Multiset.mem_bind] at he he'
        obtain ⟨i, hi, hei⟩ := he
        obtain ⟨k, hk, hek⟩ := he'
        induction e using Sym2.ind with
        | _ x y =>
          have a1 := (mem_filter.1 hi).2 x (vtx_of_apair hei (Sym2.mem_mk_left _ _))
          exact hnQ k (mem_filter.1 hk).2 x (vtx_of_apair hek (Sym2.mem_mk_left _ _)) a1
      simp only [Multiset.mem_add, or_imp, forall_and]
      tauto
    rw [Mf_momS, Mf_momS, Mf_momS]
    have hprod : ∏ u, m (dg h B u)
        = (∏ u, m (dg h (B.filter Q) u)) * ∏ u, m (dg h (B.filter fun i => ¬Q i) u) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun u _ => ?_
      rw [hsum]
      by_cases hu : P u
      · rw [hz2 u hu, h0, add_zero, mul_one]
      · rw [hz1 u hu, h0, zero_add, one_mul]
    by_cases hV : Valid (B.val.map h)
    · rw [if_pos hV, if_pos (hv.1 hV).1, if_pos (hv.1 hV).2, hprod]
    · rw [if_neg hV]
      by_cases hV1 : Valid ((B.filter Q).val.map h)
      · rw [if_neg fun h2 => hV (hv.2 ⟨hV1, h2⟩), mul_zero]
      · rw [if_neg hV1, zero_mul]
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  · obtain ⟨i, hi⟩ := h2
    obtain ⟨u, hu⟩ := hne i
    exact ⟨i, mem_filter.2 ⟨mem_univ _, fun h => hi u hu (h u hu)⟩⟩

/-! ## Links and marks -/

/-- The items of a shape with `r` marks. -/
def items {n r : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → V) (a : Fin r → V) :
    Fin n ⊕ Fin r → Item V :=
  Sum.elim (fun i => Sum.inl (lk τ s i)) fun k => Sum.inr (a k)

lemma sum_dg {n r : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → V) (a : Fin r → V) :
    ∑ u, dg (items τ s a) univ u = 2 * n + r := by
  unfold dg
  rw [sum_comm]
  have : ∀ i : Fin n ⊕ Fin r, ∑ u, (vtx (items τ s a i)).count u
      = Sum.elim (fun _ => 2) (fun _ => 1) i := by
    intro i
    rw [Multiset.sum_count_eq_card fun x _ => mem_univ x]
    cases i <;> simp [items, lk, vtx]
  rw [sum_congr rfl fun i _ => this i, Fintype.sum_sum_type]
  simp [mul_comm]

lemma dg_pos {n r : ℕ} (τ : Fin n → Bool) {s : Fin n × Fin 2 → V} (hs : Function.Surjective s)
    (a : Fin r → V) (u : V) : 0 < dg (items τ s a) univ u := by
  obtain ⟨⟨i, b⟩, hib⟩ := hs u
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨Sum.inl i, mem_univ _, Multiset.count_pos.2 ?_⟩
  fin_cases b <;> simp [items, lk, vtx, ← hib]

/-- A shape with non-zero cumulant is connected. -/
lemma closed_eq_univ {m : ℕ → ℂ} (h0 : m 0 = 1) {n r : ℕ} {τ : Fin n → Bool}
    {s : Fin n × Fin 2 → V} (hs : Function.Surjective s) {a : Fin r → V}
    (hk : kap m (items τ s a) ≠ 0) (P : V → Prop) (hP : ∀ i, P (s (i, 0)) ↔ P (s (i, 1)))
    (hne : ∃ u, P u) : ∀ u, P u := by
  by_contra hc
  push Not at hc
  obtain ⟨u1, h1⟩ := hne
  obtain ⟨u2, h2⟩ := hc
  apply hk
  have hlink : ∀ u, ∃ i, ∀ w ∈ vtx (items τ s a (Sum.inl i)), (P w ↔ P u) := by
    intro u
    obtain ⟨⟨i, b⟩, hib⟩ := hs u
    refine ⟨i, fun w hw => ?_⟩
    have hw' : w = s (i, 0) ∨ w = s (i, 1) := by simpa [items, lk, vtx] using hw
    have hu : P u ↔ P (s (i, 0)) := by
      rw [← hib]
      fin_cases b
      · rfl
      · exact (hP i).symm
    rcases hw' with rfl | rfl
    · exact hu.symm
    · exact (hP i).symm.trans hu.symm
  refine kap_split h0 _ P (fun i => ?_) ?_ ?_
  · rcases i with i | k
    · by_cases h : P (s (i, 0))
      · refine Or.inl fun w hw => ?_
        have : w = s (i, 0) ∨ w = s (i, 1) := by simpa [items, lk, vtx] using hw
        rcases this with rfl | rfl
        exacts [h, (hP i).1 h]
      · refine Or.inr fun w hw => ?_
        have : w = s (i, 0) ∨ w = s (i, 1) := by simpa [items, lk, vtx] using hw
        rcases this with rfl | rfl
        exacts [h, fun hw => h ((hP i).2 hw)]
    · by_cases h : P (a k)
      · exact Or.inl fun w hw => by
          have : w = a k := by simpa [items, vtx] using hw
          rwa [this]
      · exact Or.inr fun w hw => by
          have : w = a k := by simpa [items, vtx] using hw
          rwa [this]
  · obtain ⟨i, hi⟩ := hlink u1
    exact ⟨_, fun w hw => (hi w hw).2 h1⟩
  · obtain ⟨i, hi⟩ := hlink u2
    exact ⟨_, fun w hw h => h2 ((hi w hw).1 h)⟩

/-- The surplus of a shape with non-zero cumulant is non-negative. -/
lemma surplus_nonneg {m : ℕ → ℂ} (h1 : m 1 = 0) {n r v : ℕ} {τ : Fin n → Bool}
    {s : Fin n × Fin 2 → Fin v} (hs : Function.Surjective s) {a : Fin r → Fin v}
    (hk : kap m (items τ s a) ≠ 0) : 2 * v ≤ 2 * n + r := by
  have h : ∑ _u : Fin v, 2 ≤ ∑ u, dg (items τ s a) univ u := by
    refine sum_le_sum fun u _ => ?_
    have := dg_pos τ hs a u
    have := kap_dg_ne_one h1 _ hk u
    omega
  rw [sum_dg] at h
  simpa [mul_comm] using h

/-- Surplus at most one: a single block contributes. -/
lemma kap_eq_moment {m : ℕ → ℂ} (h0 : m 0 = 1) (h1 : m 1 = 0) {n r v : ℕ} (hn : 0 < n)
    {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (hs : Function.Surjective s) {a : Fin r → Fin v}
    (hr : 2 * n + r ≤ 2 * v + 1) (hk : kap m (items τ s a) ≠ 0) :
    kap m (items τ s a) = Mf (momS m) (items τ s a) univ := by
  set h := items τ s a with hh
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine cum_eq_moment _ _ univ_nonempty fun B _ hB hBne => ?_
  by_contra hc
  have hc1 := left_ne_zero_of_mul hc
  have hc2 := right_ne_zero_of_mul hc
  have d1 : ∀ u, dg h B u ≠ 1 := by
    refine of_cum_ne_zero (Mf (momS m) h) (fun B => ∀ u, dg h B u ≠ 1) (fun C hC u hu => ?_)
      (fun C D hd hC hD u => ?_) B hc1
    · refine hC ?_
      rw [Mf_momS]
      split_ifs
      · exact prod_eq_zero (mem_univ u) (by rw [hu, h1])
      · rfl
    · have e : dg h (C ∪ D) u = dg h C u + dg h D u := sum_union hd
      have := hC u
      have := hD u
      omega
  have d2 : ∀ u, dg h (univ \ B) u ≠ 1 := by
    intro u hu
    apply hc2
    rw [Mf_momS]
    split_ifs
    · exact prod_eq_zero (mem_univ u) (by rw [hu, h1])
    · rfl
  have hsum : ∀ u, dg h univ u = dg h (univ \ B) u + dg h B u := fun u =>
    (sum_sdiff (subset_univ B)).symm
  have hshared : ∃ u, dg h B u ≠ 0 ∧ dg h (univ \ B) u ≠ 0 := by
    by_contra hno
    push Not at hno
    have hne : ∀ i, ∃ u, u ∈ vtx (h i) := by
      intro i
      rcases i with i | k
      · exact ⟨s (i, 0), by simp [hh, items, lk, vtx]⟩
      · exact ⟨a k, by simp [hh, items, vtx]⟩
    have pos : ∀ (C : Finset (Fin n ⊕ Fin r)), ∀ i ∈ C, ∀ u ∈ vtx (h i), dg h C u ≠ 0 := by
      intro C i hi u hu h0'
      exact absurd (sum_eq_zero_iff.1 h0' i hi) (Multiset.count_pos.2 hu).ne'
    obtain ⟨i0, hi0⟩ := hB
    obtain ⟨k0, hk0⟩ : (univ \ B).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hBne (univ_subset_iff.1 h)
    apply hk
    refine kap_split h0 h (fun u => dg h B u ≠ 0) (fun i => ?_) ?_ ?_
    · by_cases hi : i ∈ B
      · exact Or.inl fun u hu => pos B i hi u hu
      · exact Or.inr fun u hu hu' =>
          pos (univ \ B) i (mem_sdiff.2 ⟨mem_univ _, hi⟩) u hu (hno u hu')
    · exact ⟨i0, fun u hu => pos B i0 hi0 u hu⟩
    · exact ⟨k0, fun u hu hu' => pos (univ \ B) k0 hk0 u hu (hno u hu')⟩
  obtain ⟨u0, a1, a2⟩ := hshared
  have hbig : ∑ u : Fin v, (2 + if u = u0 then 2 else 0) ≤ ∑ u, dg h univ u := by
    refine sum_le_sum fun u _ => ?_
    have p := dg_pos τ hs a u
    rw [← hh] at p
    have := d1 u
    have := d2 u
    have := hsum u
    split_ifs with hu
    · subst hu
      have := d1 u
      have := d2 u
      omega
    · omega
  rw [sum_add_distrib, sum_ite_eq' univ u0, if_pos (mem_univ _), hh, sum_dg] at hbig
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hbig
  omega

end

end BoundedDegree.Local
