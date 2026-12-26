module

public import Schedules.PairBound

/-!
# Lemma 11 (c): the generic fourth moment of a sum of configurations of one or two edges
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-- The vertices of a list of edges. -/
def vl (l : List (Fin N × Fin N)) : Finset (Fin N) := l.toFinset.biUnion verts

theorem vl_append (a b : List (Fin N × Fin N)) : vl (a ++ b) = vl a ∪ vl b := by
  unfold vl; rw [List.toFinset_append, union_biUnion]

theorem verts_card_le (e : Fin N × Fin N) : (verts e).card ≤ 2 := card_le_two

theorem vl_card_le (l : List (Fin N × Fin N)) : (vl l).card ≤ 2 * l.length := by
  unfold vl
  refine (card_biUnion_le_card_mul _ _ 2 fun e _ => verts_card_le e).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (List.toFinset_card_le l)

theorem mem_vl {l : List (Fin N × Fin N)} {e : Fin N × Fin N} (he : e ∈ l) : verts e ⊆ vl l :=
  subset_biUnion_of_mem verts (List.mem_toFinset.2 he)

/-- Weight according to the number of fresh configurations. -/
noncomputable def gw (N : ℕ) (R : ℝ) (d : ℕ) : ℝ :=
  if d ≤ 2 then 10 ^ 13 else if d = 3 then 10 ^ 16 / N else 10 ^ 19 * (R + 1) / (N : ℝ) ^ 2

/-- An edge of a configuration which is far from all the other configurations is isolated. -/
theorem isolated_of_far {X O : List (Fin N × Fin N)} (hX : X.Pairwise Apart2) {e : Fin N × Fin N} (he : e ∈ X)
    (far : Disjoint (verts e) (vl O)) {L : List (Fin N × Fin N)} (perm : L.Perm (X ++ O)) :
    (∀ f ∈ L.toFinset, f ≠ e → Apart2 e f) ∧ L.count e = 1 := by
  have eO : e ∉ O := by
    intro c
    have : e.1 ∈ verts e := by unfold verts; exact mem_insert_self _ _
    exact disjoint_left.1 far this (mem_vl c this)
  have nd : X.Nodup := hX.imp fun h q => h.1 (by rw [q])
  refine ⟨fun f hf ne => ?_, ?_⟩
  · have f' : f ∈ X ++ O := perm.mem_iff.1 (List.mem_toFinset.1 hf)
    rcases List.mem_append.1 f' with f' | f'
    · have : Std.Symm (Apart2 (N := N)) := ⟨fun _ _ h => apart2_symm h⟩
      exact hX.forall he f' ne.symm
    · exact apart2_iff.2 (far.mono_right (mem_vl f'))
  · rw [perm.count_eq, List.count_append, List.count_eq_one_of_mem nd he, List.count_eq_zero_of_not_mem eO]

/-- Three far configurations and a fourth one: some edge is isolated. -/
theorem exists_far {X Y Z W : List (Fin N × Fin N)} {c : ℕ} (c0 : 0 < c) (lX : X.length = c) (lY : Y.length = c)
    (lZ : Z.length = c) (lW : W.length = c) (mX : X.Pairwise Apart2) (mY : Y.Pairwise Apart2)
    (mZ : Z.Pairwise Apart2) (XY : Disjoint (vl X) (vl Y)) (XZ : Disjoint (vl X) (vl Z))
    (YZ : Disjoint (vl Y) (vl Z)) : ∃ e ∈ X ++ Y ++ Z, Disjoint (verts e) (vl W) := by
  by_contra no
  push Not at no
  set T := X ++ Y ++ Z with hT
  have pw : T.Pairwise fun a b => Disjoint (verts a) (verts b) := by
    have conv : ∀ {l : List (Fin N × Fin N)}, l.Pairwise Apart2 →
        l.Pairwise fun a b => Disjoint (verts a) (verts b) := fun h => h.imp fun q => apart2_iff.1 q
    rw [hT, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨conv mX, conv mY, fun a ha b hb => XY.mono (mem_vl ha) (mem_vl hb)⟩, conv mZ, fun a ha b hb => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact XZ.mono (mem_vl ha) (mem_vl hb)
    · exact YZ.mono (mem_vl ha) (mem_vl hb)
  have nd : T.Nodup := pw.imp fun {a b} h q => by
    subst q
    have : a.1 ∈ verts a := by unfold verts; exact mem_insert_self _ _
    exact disjoint_left.1 h this this
  have len : T.toFinset.card = 3 * c := by
    rw [List.toFinset_card_of_nodup nd, hT]; simp only [List.length_append, lX, lY, lZ]; ring
  have sub : T.toFinset.biUnion (fun a => verts a ∩ vl W) ⊆ vl W := by
    intro v hv
    obtain ⟨a, _, q⟩ := mem_biUnion.1 hv
    exact (mem_inter.1 q).2
  have dj : (↑T.toFinset : Set (Fin N × Fin N)).PairwiseDisjoint fun a => verts a ∩ vl W := by
    intro a ha b hb ne
    have sym : Std.Symm fun a b : Fin N × Fin N => Disjoint (verts a) (verts b) := ⟨fun _ _ h => h.symm⟩
    have d := pw.forall (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) ne
    exact d.mono inter_subset_left inter_subset_left
  have this : T.toFinset.card ≤ (vl W).card := by
    have le := card_le_card sub
    rw [card_biUnion dj] at le
    refine le_trans ?_ le
    have one : ∀ a ∈ T.toFinset, 1 ≤ (verts a ∩ vl W).card := by
      intro a ha
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 (no a (List.mem_toFinset.1 ha))
      exact card_pos.2 ⟨v, mem_inter.2 ⟨v1, v2⟩⟩
    refine le_trans ?_ (sum_le_sum one)
    rw [sum_const, smul_eq_mul, mul_one]
  have w := vl_card_le W
  rw [lW] at w
  omega

set_option maxHeartbeats 1600000 in
/-- `|E|` for four configurations of `c ≤ 2` edges. -/
theorem abs_ex_four_le {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (R0 : 0 ≤ R)
    (RN : R ≤ N) {a1 a2 a3 a4 : List (Fin N × Fin N)} {c : ℕ} (c0 : 0 < c) (c2 : c ≤ 2)
    (H : ∀ a ∈ [a1, a2, a3, a4], a.length = c ∧ a.Pairwise Apart2 ∧ ∀ e ∈ a, e ∈ edges G) :
    |ex G (fun σ => ((a1 ++ a2 ++ a3 ++ a4).map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤
      gw N R (1 + (if Disjoint (vl a2) (vl a1) then 1 else 0) + (if Disjoint (vl a3) (vl (a1 ++ a2)) then 1 else 0) +
          (if Disjoint (vl a4) (vl (a1 ++ a2 ++ a3)) then 1 else 0)) /
        (N : ℝ) ^ (a1 ++ a2 ++ a3 ++ a4).toFinset.card := by
  have hN0 : (0 : ℝ) < N := by
    have := s.large
    exact_mod_cast (show 0 < N by omega)
  obtain ⟨l1, m1, e1⟩ := H a1 (by simp)
  obtain ⟨l2, m2, e2⟩ := H a2 (by simp)
  obtain ⟨l3, m3, e3⟩ := H a3 (by simp)
  obtain ⟨l4, m4, e4⟩ := H a4 (by simp)
  set L := a1 ++ a2 ++ a3 ++ a4 with hL
  have mem : ∀ e ∈ L, e ∈ edges G := by
    intro e he
    simp only [hL, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    exacts [e1 e he, e2 e he, e3 e he, e4 e he]
  have len : L.length ≤ 8 := by
    simp only [hL, List.length_append, l1, l2, l3, l4]; omega
  have lem := fun (I : Finset (Fin N × Fin N)) (hI : Isolated L.toFinset I) (hI1 : ∀ e ∈ I, L.count e = 1) =>
    abs_ex_list_le h s hev L mem len I hI hI1
  set d : ℕ := 1 + (if Disjoint (vl a2) (vl a1) then 1 else 0) + (if Disjoint (vl a3) (vl (a1 ++ a2)) then 1 else 0) +
    (if Disjoint (vl a4) (vl (a1 ++ a2 ++ a3)) then 1 else 0) with hd
  -- one isolated edge from three far configurations
  have three : ∀ X Y Z W : List (Fin N × Fin N), X.length = c → Y.length = c → Z.length = c → W.length = c →
      X.Pairwise Apart2 → Y.Pairwise Apart2 → Z.Pairwise Apart2 → Disjoint (vl X) (vl Y) →
      Disjoint (vl X) (vl Z) → Disjoint (vl Y) (vl Z) → L.Perm (X ++ Y ++ Z ++ W) →
      |ex G (fun σ => (L.map fun e => me ((N : ℝ) - 1 - t) e σ).prod)| ≤
        10 ^ 16 / (N : ℝ) ^ (L.toFinset.card + 1) := by
    intro X Y Z W lX lY lZ lW mX mY mZ XY XZ YZ perm
    obtain ⟨e, he, far⟩ := exists_far (W := W) c0 lX lY lZ lW mX mY mZ XY XZ YZ
    have eL : e ∈ L := perm.mem_iff.2 (List.mem_append_left _ he)
    have iso : (∀ f ∈ L.toFinset, f ≠ e → Apart2 e f) ∧ L.count e = 1 := by
      rcases List.mem_append.1 he with he | he
      rcases List.mem_append.1 he with he | he
      · refine isolated_of_far mX he (O := Y ++ Z ++ W) ?_ (by simpa only [List.append_assoc] using perm)
        rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
        exact ⟨⟨XY.mono_left (mem_vl he), XZ.mono_left (mem_vl he)⟩, far⟩
      · refine isolated_of_far mY he (O := X ++ Z ++ W) ?_ (perm.trans ?_)
        · rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨XY.symm.mono_left (mem_vl he), YZ.mono_left (mem_vl he)⟩, far⟩
        · have : (X ++ Y ++ Z ++ W).Perm (Y ++ X ++ Z ++ W) :=
            (List.perm_append_comm.append_right _).append_right _
          simpa only [List.append_assoc] using this
      · refine isolated_of_far mZ he (O := X ++ Y ++ W) ?_ (perm.trans ?_)
        · rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨XZ.symm.mono_left (mem_vl he), YZ.symm.mono_left (mem_vl he)⟩, far⟩
        · have : (X ++ Y ++ Z ++ W).Perm (Z ++ (X ++ Y) ++ W) := List.perm_append_comm.append_right _
          simpa only [List.append_assoc] using this
    refine (lem {e} ⟨singleton_subset_iff.2 (List.mem_toFinset.2 eL), fun i hi f hf ne => ?_⟩
      (fun f hf => by rw [mem_singleton] at hf; rw [hf]; exact iso.2)).2.1 (singleton_nonempty _)
    rw [mem_singleton] at hi
    subst hi
    exact iso.1 f hf ne
  have triv := (lem ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
  unfold gw
  have r3 : ∀ x : ℝ, x ≤ 10 ^ 16 / (N : ℝ) ^ (L.toFinset.card + 1) →
      x ≤ 10 ^ 16 / N / (N : ℝ) ^ L.toFinset.card := by
    intro x q
    rwa [div_div, mul_comm, ← pow_succ]
  by_cases f2 : Disjoint (vl a2) (vl a1) <;> by_cases f3 : Disjoint (vl a3) (vl (a1 ++ a2)) <;>
    by_cases f4 : Disjoint (vl a4) (vl (a1 ++ a2 ++ a3)) <;>
    simp only [f2, f3, f4, if_true, if_false] at hd <;> rw [hd] <;>
    simp only [vl_append, disjoint_union_right] at f3 f4 <;> norm_num only [if_true, if_false, ↓reduceIte]
  -- all four far
  · have d21 := f2.symm
    have d31 := f3.1.symm
    have d32 := f3.2.symm
    have d41 := f4.1.1.symm
    have d42 := f4.1.2.symm
    have d43 := f4.2.symm
    have iso : ∀ e ∈ L, (∀ f ∈ L.toFinset, f ≠ e → Apart2 e f) ∧ L.count e = 1 := by
      intro e he
      simp only [hL, List.mem_append] at he
      rcases he with ((he | he) | he) | he
      · refine isolated_of_far m1 he (O := a2 ++ a3 ++ a4) ?_ (by simp only [hL, List.append_assoc]; exact List.Perm.refl _)
        rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
        exact ⟨⟨d21.mono_left (mem_vl he), d31.mono_left (mem_vl he)⟩, d41.mono_left (mem_vl he)⟩
      · refine isolated_of_far m2 he (O := a1 ++ a3 ++ a4) ?_ ?_
        · rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨d21.symm.mono_left (mem_vl he), d32.mono_left (mem_vl he)⟩, d42.mono_left (mem_vl he)⟩
        · have : (a1 ++ a2 ++ a3 ++ a4).Perm (a2 ++ a1 ++ a3 ++ a4) :=
            (List.perm_append_comm.append_right _).append_right _
          simpa only [hL, List.append_assoc] using this
      · refine isolated_of_far m3 he (O := a1 ++ a2 ++ a4) ?_ ?_
        · rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨d31.symm.mono_left (mem_vl he), d32.symm.mono_left (mem_vl he)⟩, d43.mono_left (mem_vl he)⟩
        · have : (a1 ++ a2 ++ a3 ++ a4).Perm (a3 ++ (a1 ++ a2) ++ a4) := List.perm_append_comm.append_right _
          simpa only [hL, List.append_assoc] using this
      · refine isolated_of_far m4 he (O := a1 ++ a2 ++ a3) ?_ ?_
        · rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨d41.symm.mono_left (mem_vl he), d42.symm.mono_left (mem_vl he)⟩, d43.symm.mono_left (mem_vl he)⟩
        · have : (a1 ++ a2 ++ a3 ++ a4).Perm (a4 ++ (a1 ++ a2 ++ a3)) := List.perm_append_comm
          simpa only [hL, List.append_assoc] using this
    have isoI : Isolated L.toFinset L.toFinset :=
      ⟨Subset.rfl, fun i hi f hf ne => (iso i (List.mem_toFinset.1 hi)).1 f hf ne⟩
    have big : 3 ≤ L.toFinset.card := by
      have nd : L.Nodup := List.nodup_iff_count_eq_one.2 fun e he => (iso e he).2
      rw [List.toFinset_card_of_nodup nd]
      simp only [hL, List.length_append, l1, l2, l3, l4]; omega
    have r := (lem _ isoI (fun e he => (iso e (List.mem_toFinset.1 he)).2)).2.2 big R hR R0 RN
    refine r.trans (le_of_eq ?_)
    rw [div_div, ← pow_add, add_comm 2]
    all_goals norm_num
  -- exactly three far
  · refine (r3 _ (three a1 a2 a3 a4 l1 l2 l3 l4 m1 m2 m3 f2.symm f3.1.symm f3.2.symm (List.Perm.refl _))).trans
      (le_of_eq (by norm_num))
  · refine (fun q => le_trans (r3 _ q) (le_of_eq (by norm_num))) (three a1 a2 a4 a3 l1 l2 l4 l3 m1 m2 m4 f2.symm f4.1.1.symm f4.1.2.symm ?_)
    have : (a1 ++ a2 ++ a3 ++ a4).Perm (a1 ++ a2 ++ a4 ++ a3) := by
      simp only [List.append_assoc]
      exact (List.perm_append_comm.append_left _).append_left _
    exact this
  · exact triv.trans (le_of_eq (by norm_num))
  · refine (fun q => le_trans (r3 _ q) (le_of_eq (by norm_num))) (three a1 a3 a4 a2 l1 l3 l4 l2 m1 m3 m4 f3.1.symm f4.1.1.symm f4.2.symm ?_)
    have : (a1 ++ a2 ++ a3 ++ a4).Perm (a1 ++ a3 ++ a4 ++ a2) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      have := List.perm_append_comm (l₁ := a2) (l₂ := a3 ++ a4)
      simpa only [List.append_assoc] using this
    exact this
  · exact triv.trans (le_of_eq (by norm_num))
  · exact triv.trans (le_of_eq (by norm_num))
  · exact triv.trans (le_of_eq (by norm_num))

/-- One summation step. -/
theorem sum_step {γ : Type*} (S : Finset γ) (el : γ → List (Fin N × Fin N)) (c : ℕ) (N0 : 0 < N)
    (hc : ∀ α ∈ S, (el α).length = c ∧ (el α).Pairwise Apart2) (M C : ℝ)
    (F : (S.card : ℝ) / (N : ℝ) ^ c ≤ M) (P : List (Fin N × Fin N))
    (meet : ∑ α ∈ S.filter (fun α => ¬Disjoint (vl (el α)) (vl P)),
      1 / (N : ℝ) ^ ((el α).toFinset \ P.toFinset).card ≤ C)
    (f : γ → ℝ) (X Y : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hf : ∀ α ∈ S, f α ≤ (if Disjoint (vl (el α)) (vl P) then X else Y) / (N : ℝ) ^ (P ++ el α).toFinset.card) :
    ∑ α ∈ S, f α ≤ (M * X + C * Y) / (N : ℝ) ^ P.toFinset.card := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast N0
  have pw : (0 : ℝ) < (N : ℝ) ^ P.toFinset.card := pow_pos hN0 _
  have cardU : ∀ α, (P ++ el α).toFinset.card = P.toFinset.card + ((el α).toFinset \ P.toFinset).card := by
    intro α
    rw [List.toFinset_append, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  rw [← sum_filter_add_sum_filter_not S (fun α => Disjoint (vl (el α)) (vl P)), add_div]
  refine add_le_add ?_ ?_
  · have each : ∀ α ∈ S.filter (fun α => Disjoint (vl (el α)) (vl P)),
        f α ≤ X / (N : ℝ) ^ c / (N : ℝ) ^ P.toFinset.card := by
      intro α hα
      obtain ⟨m, far⟩ := mem_filter.1 hα
      have h := hf α m
      rw [if_pos far] at h
      have card : ((el α).toFinset \ P.toFinset).card = c := by
        have nd : (el α).Nodup := (hc α m).2.imp fun h q => h.1 (by rw [q])
        rw [sdiff_eq_self_of_disjoint, List.toFinset_card_of_nodup nd, (hc α m).1]
        rw [disjoint_left]
        intro e he hp
        have v : e.1 ∈ verts e := by unfold verts; exact mem_insert_self _ _
        exact disjoint_left.1 far (mem_vl (List.mem_toFinset.1 he) v) (mem_vl (List.mem_toFinset.1 hp) v)
      rw [cardU, card, pow_add, mul_comm, ← div_div] at h
      exact h
    refine (sum_le_card_nsmul _ _ _ each).trans ?_
    rw [nsmul_eq_mul, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ pw.le
    have q : ((S.filter fun α => Disjoint (vl (el α)) (vl P)).card : ℝ) ≤ S.card := by
      exact_mod_cast card_filter_le _ _
    refine (mul_le_mul_of_nonneg_right q (div_nonneg X0 (pow_nonneg hN0.le _))).trans ?_
    rw [show (S.card : ℝ) * (X / (N : ℝ) ^ c) = (S.card : ℝ) / (N : ℝ) ^ c * X by ring]
    exact mul_le_mul_of_nonneg_right F X0
  · have each : ∀ α ∈ S.filter (fun α => ¬Disjoint (vl (el α)) (vl P)),
        f α ≤ 1 / (N : ℝ) ^ ((el α).toFinset \ P.toFinset).card * (Y / (N : ℝ) ^ P.toFinset.card) := by
      intro α hα
      obtain ⟨m, near⟩ := mem_filter.1 hα
      have h := hf α m
      rw [if_neg near, cardU, pow_add] at h
      refine h.trans (le_of_eq ?_)
      field_simp
    refine (sum_le_sum each).trans ?_
    rw [← sum_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right meet (div_nonneg Y0 pw.le)

/-- **Fourth moment** of the sum of the configurations. -/
theorem ex_fourth_le {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (R1 : 1 ≤ R)
    (RN : R ≤ N) {γ : Type*} (S : Finset γ) (el : γ → List (Fin N × Fin N)) (c : ℕ) (c0 : 0 < c) (c2 : c ≤ 2)
    (hc : ∀ α ∈ S, (el α).length = c ∧ (el α).Pairwise Apart2 ∧ ∀ e ∈ el α, e ∈ edges G)
    (F : (S.card : ℝ) / (N : ℝ) ^ c ≤ N)
    (meet : ∀ P : List (Fin N × Fin N), P.length ≤ 6 →
      ∑ α ∈ S.filter (fun α => ¬Disjoint (vl (el α)) (vl P)),
        1 / (N : ℝ) ^ ((el α).toFinset \ P.toFinset).card ≤ 4000)
    (d : γ → ℝ) (d0 : ∀ α ∈ S, 0 ≤ d α) (d1 : ∀ α ∈ S, d α ≤ 1) :
    ex G (fun σ => (∑ α ∈ S, d α * ((el α).map fun e => me ((N : ℝ) - 1 - t) e σ).prod) ^ 4) ≤
      10000000000000000000000 * ((N : ℝ) ^ 2 * R) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have N0 : 0 < N := by have := s.large; omega
  have R0 : 0 ≤ R := by linarith
  set F' : γ → Perm (Fin N) → ℝ := fun α σ => ((el α).map fun e => me ((N : ℝ) - 1 - t) e σ).prod with hF
  set E : γ → γ → γ → γ → ℝ := fun a b c' e =>
    |ex G (fun σ => ((el a ++ el b ++ el c' ++ el e).map fun x => me ((N : ℝ) - 1 - t) x σ).prod)| with hE
  have expand : ex G (fun σ => (∑ α ∈ S, d α * F' α σ) ^ 4) ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S, E a b c' e := by
    have ex4 : ex G (fun σ => (∑ α ∈ S, d α * F' α σ) ^ 4) = ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S,
        (d a * d b * d c' * d e) *
          ex G (fun σ => ((el a ++ el b ++ el c' ++ el e).map fun x => me ((N : ℝ) - 1 - t) x σ).prod) := by
      have pt : ∀ σ : Perm (Fin N), (∑ α ∈ S, d α * F' α σ) ^ 4 = ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S,
          (d a * d b * d c' * d e) *
            ((el a ++ el b ++ el c' ++ el e).map fun x => me ((N : ℝ) - 1 - t) x σ).prod := by
        intro σ
        set Z := ∑ α ∈ S, d α * F' α σ with hZ
        rw [show Z ^ 4 = Z * Z * Z * Z by ring]
        conv_lhs => rw [hZ]
        rw [sum_mul_sum]
        simp only [sum_mul]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun c' _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp only [hF, List.map_append, List.prod_append]
        ring
      rw [ex_congr (fun σ _ => pt σ), ex_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [ex_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [ex_sum]
      refine sum_congr rfl fun c' _ => ?_
      rw [ex_sum]
      exact sum_congr rfl fun e _ => ex_const_mul _ _
    rw [ex4]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c' hc' => sum_le_sum fun e he => ?_
    have p0 : 0 ≤ d a * d b * d c' * d e :=
      mul_nonneg (mul_nonneg (mul_nonneg (d0 a ha) (d0 b hb)) (d0 c' hc')) (d0 e he)
    have p1 : d a * d b * d c' * d e ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (d1 a ha) (d0 b hb) (d1 b hb)) (d0 c' hc') (d1 c' hc')) (d0 e he)
        (d1 e he)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg p0]
    exact mul_le_of_le_one_left (abs_nonneg _) p1
  refine expand.trans ?_
  set g := gw N R with hg
  have g0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg, gw]
    split_ifs
    exacts [by norm_num, by positivity, div_nonneg (by positivity) (by positivity)]
  set C : ℝ := 4000 with hC
  set B1 : ℕ → ℝ := fun k => N * g (k + 1) + C * g k with hB1
  set B2 : ℕ → ℝ := fun k => N * B1 (k + 1) + C * B1 k with hB2
  set B3 : ℕ → ℝ := fun k => N * B2 (k + 1) + C * B2 k with hB3
  have C0 : 0 ≤ C := by norm_num [hC]
  have b10 : ∀ k, 0 ≤ B1 k := fun k => add_nonneg (mul_nonneg hN0.le (g0 _)) (mul_nonneg C0 (g0 _))
  have b20 : ∀ k, 0 ≤ B2 k := fun k => add_nonneg (mul_nonneg hN0.le (b10 _)) (mul_nonneg C0 (b10 _))
  have b30 : ∀ k, 0 ≤ B3 k := fun k => add_nonneg (mul_nonneg hN0.le (b20 _)) (mul_nonneg C0 (b20 _))
  have hc2 : ∀ α ∈ S, (el α).length = c ∧ (el α).Pairwise Apart2 := fun α hα => ⟨(hc α hα).1, (hc α hα).2.1⟩
  have len : ∀ α ∈ S, (el α).length ≤ 2 := fun α hα => (hc α hα).1 ▸ c2
  have l4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c' ∈ S, ∑ e ∈ S, E a b c' e ≤
      B1 (1 + (if Disjoint (vl (el b)) (vl (el a)) then 1 else 0) +
        (if Disjoint (vl (el c')) (vl (el a ++ el b)) then 1 else 0)) /
        (N : ℝ) ^ (el a ++ el b ++ el c').toFinset.card := by
    intro a ha b hb c' hc'
    set k := 1 + (if Disjoint (vl (el b)) (vl (el a)) then 1 else 0) +
      (if Disjoint (vl (el c')) (vl (el a ++ el b)) then 1 else 0) with hk
    refine sum_step S el c N0 hc2 N C F (el a ++ el b ++ el c') (meet _ ?_) _ (g (k + 1)) (g k) (g0 _) (g0 _)
      fun e he => ?_
    · simp only [List.length_append]
      have := len a ha
      have := len b hb
      have := len c' hc'
      omega
    have r := abs_ex_four_le h s hev hR R0 RN (a1 := el a) (a2 := el b) (a3 := el c') (a4 := el e) c0 c2
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [hc a ha, hc b hb, hc c' hc', hc e he])
    rw [← hk, ← hg] at r
    refine r.trans (le_of_eq ?_)
    congr 1
    split_ifs <;> rfl
  have l3 : ∀ a ∈ S, ∀ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S, E a b c' e ≤
      B2 (1 + (if Disjoint (vl (el b)) (vl (el a)) then 1 else 0)) / (N : ℝ) ^ (el a ++ el b).toFinset.card := by
    intro a ha b hb
    set k := 1 + (if Disjoint (vl (el b)) (vl (el a)) then 1 else 0) with hk
    refine sum_step S el c N0 hc2 N C F (el a ++ el b) (meet _ ?_) _ (B1 (k + 1)) (B1 k) (b10 _) (b10 _)
      fun c' hc' => ?_
    · simp only [List.length_append]
      have := len a ha
      have := len b hb
      omega
    refine (l4 a ha b hb c' hc').trans (le_of_eq ?_)
    rw [← hk]
    congr 1
    split_ifs <;> rfl
  have l2 : ∀ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S, E a b c' e ≤ B3 1 / (N : ℝ) ^ (el a).toFinset.card := by
    intro a ha
    refine sum_step S el c N0 hc2 N C F (el a) (meet _ ((len a ha).trans (by norm_num))) _ (B2 2) (B2 1) (b20 _) (b20 _)
      fun b hb => ?_
    refine (l3 a ha b hb).trans (le_of_eq ?_)
    congr 1
    split_ifs <;> rfl
  have l1 : ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ e ∈ S, E a b c' e ≤ (N * B3 1 + C * B3 0) / (N : ℝ) ^ ([] : List (Fin N × Fin N)).toFinset.card := by
    have v0 : vl ([] : List (Fin N × Fin N)) = ∅ := by simp [vl]
    refine sum_step S el c N0 hc2 N C F [] (meet _ (by simp)) _ (B3 1) (B3 0) (b30 _) (b30 _) fun a ha => ?_
    refine (l2 a ha).trans (le_of_eq ?_)
    rw [v0, if_pos (disjoint_empty_right _), List.nil_append]
  refine l1.trans ?_
  rw [List.toFinset_nil, card_empty, pow_zero, div_one]
  have v0 : g 0 = 10 ^ 13 := by simp [hg, gw]
  have v1 : g 1 = 10 ^ 13 := by simp [hg, gw]
  have v2 : g 2 = 10 ^ 13 := by simp [hg, gw]
  have v3 : g 3 = 10 ^ 16 / N := by simp [hg, gw]
  have v4 : g 4 = 10 ^ 19 * (R + 1) / (N : ℝ) ^ 2 := by simp [hg, gw]
  have eq : N * B3 1 + C * B3 0 = C ^ 4 * g 0 + 4 * C ^ 3 * N * g 1 + 6 * C ^ 2 * (N : ℝ) ^ 2 * g 2 +
      4 * C * (N : ℝ) ^ 3 * g 3 + (N : ℝ) ^ 4 * g 4 := by
    simp only [hB1, hB2, hB3]; ring
  have eq2 : N * B3 1 + C * B3 0 = 10 ^ 13 * (C ^ 4 + 4 * C ^ 3 * N + 6 * C ^ 2 * (N : ℝ) ^ 2) +
      4 * C * 10 ^ 16 * (N : ℝ) ^ 2 + 10 ^ 19 * (R + 1) * (N : ℝ) ^ 2 := by
    rw [eq, v0, v1, v2, v3, v4]; field_simp
  rw [eq2, hC]
  have N2 : (N : ℝ) * 10000000000 ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hN hN0.le
  have z : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * R := le_mul_of_one_le_right (sq_nonneg _) R1
  have z0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * R := by positivity
  nlinarith

end Schedules
