module

public import Tours.Merge
public import Tours.Relabel
public import Tours.Statement

/-!
# From permutations to families of cycles, and from a cycle to a tour
-/

@[expose] public section

open Finset

namespace Tours

section perm
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The cost of a cycle, as a sum over its vertices. -/
lemma ccost_formPerm (ℓ : V → V → ℝ) {c : List V} (hc : c.Nodup) :
    ccost ℓ c = ∑ x ∈ c.toFinset, ℓ x (c.formPerm x) := by
  cases c with
  | nil => simp [ccost]
  | cons a t =>
    have hz : ∀ l : List V, lcost ℓ l = (List.zipWith ℓ l l.tail).sum := by
      intro l
      induction l with
      | nil => simp [lcost]
      | cons a l ih =>
        cases l with
        | nil => simp [lcost]
        | cons b l => simp only [lcost, List.tail_cons] at ih ⊢; rw [ih]; simp
    set c := a :: t with hcdef
    rw [List.sum_toFinset _ hc]
    have h2 : c.map (fun x => ℓ x (c.formPerm x)) = List.zipWith ℓ c (c.map c.formPerm) := by
      rw [List.zipWith_map_right, List.zipWith_self]
    have h2' : c.map c.formPerm = c.rotate 1 := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_rotate, List.formPerm_apply_getElem _ hc]
    rw [h2, h2']
    change lcost ℓ (c ++ [a]) = _
    rw [hz]
    have h3 : c.rotate 1 = t ++ [a] := by simp [hcdef]
    have h4 : (c ++ [a]).tail = t ++ [a] := by simp [hcdef]
    rw [h3, h4]
    have h5 : c.length = (t ++ [a]).length := by simp [hcdef]
    conv_lhs => rw [← List.append_nil (t ++ [a])]
    rw [List.zipWith_append h5]
    simp

/-- The cycle of `v` as a list. -/
lemma exists_cycle_list (σ : Equiv.Perm V) (v : V) : ∃ c : List V, c.Nodup ∧ v ∈ c ∧
    (∀ u, u ∈ c ↔ σ.SameCycle v u) ∧ ∀ u ∈ c, c.formPerm u = σ u := by
  by_cases h : σ v = v
  · refine ⟨[v], by simp, by simp, fun u => ?_, fun u hu => ?_⟩
    · rw [List.mem_singleton]
      constructor
      · rintro rfl; exact Equiv.Perm.SameCycle.refl _ _
      · intro hs
        exact ((Equiv.Perm.SameCycle.eq_of_left hs h)).symm
    · rw [List.mem_singleton] at hu; subst hu; simp [h]
  · have hsup : v ∈ σ.support := Equiv.Perm.mem_support.2 h
    refine ⟨σ.toList v, Equiv.Perm.nodup_toList σ v, ?_, fun u => ?_, fun u hu => ?_⟩
    · rw [Equiv.Perm.mem_toList_iff]; exact ⟨Equiv.Perm.SameCycle.refl _ _, hsup⟩
    · rw [Equiv.Perm.mem_toList_iff]; exact and_iff_left hsup
    · rw [Equiv.Perm.formPerm_toList]
      exact (Equiv.Perm.mem_toList_iff.1 hu).1.cycleOf_apply

/-- **The cycles of a permutation** as a family of lists. -/
theorem exists_cov (σ : Equiv.Perm V) : ∃ C : List (List V), Cov C ∧ 2 ^ C.length ≤ cyc2 σ ∧
    ∀ ℓ : V → V → ℝ, scost ℓ C = ∑ u, ℓ u (σ u) := by
  classical
  have key : ∀ (N : ℕ) (S : Finset V), #S = N → (∀ u, σ u ∈ S ↔ u ∈ S) →
      ∃ C : List (List V), (∀ c ∈ C, c ≠ []) ∧ C.flatten.Nodup ∧ (∀ v, v ∈ C.flatten ↔ v ∈ S) ∧
        2 ^ C.length ≤ #{f : V → Bool | (∀ v, f (σ v) = f v) ∧ ∀ v ∉ S, f v = false} ∧
        ∀ ℓ : V → V → ℝ, scost ℓ C = ∑ u ∈ S, ℓ u (σ u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro S hN hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · refine ⟨[], by simp, by simp, by simp, ?_, fun ℓ => by simp [scost]⟩
        simp only [List.length_nil, pow_zero]
        exact card_pos.2 ⟨fun _ => false, by simp⟩
      · obtain ⟨c, hnd, hvc, hmem, hform⟩ := exists_cycle_list σ v
        have hσc : ∀ u, σ u ∈ c ↔ u ∈ c := fun u => by
          rw [hmem, hmem]; exact Equiv.Perm.sameCycle_apply_right
        have hcS : c.toFinset ⊆ S := by
          intro u hu
          rw [List.mem_toFinset, hmem] at hu
          obtain ⟨i, rfl⟩ := hu
          have hz : ∀ i : ℤ, (σ ^ i) v ∈ S := by
            intro i
            induction i using Int.induction_on with
            | zero => simpa using hv
            | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hS]; exact ih
            | pred i ih =>
              rw [← hS, ← Equiv.Perm.mul_apply, ← zpow_one_add]
              rwa [show (1:ℤ) + (-(i:ℤ) - 1) = -i by ring]
          exact hz i
        set S' := S \ c.toFinset with hS'
        have hlt : #S' < N := by
          rw [← hN]
          exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).2
            ⟨v, hv, by simp [hS', hvc]⟩)
        have hS'σ : ∀ u, σ u ∈ S' ↔ u ∈ S' := fun u => by
          simp only [hS', mem_sdiff, List.mem_toFinset, hS, hσc]
        obtain ⟨C, h1, h2, h3, h4, h5⟩ := ih _ hlt S' rfl hS'σ
        refine ⟨c :: C, ?_, ?_, ?_, ?_, fun ℓ => ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | h
          · exact List.ne_nil_of_mem hvc
          · exact h1 c' h
        · rw [List.flatten_cons]
          refine List.Nodup.append hnd h2 ?_
          intro u hu hu'
          rw [h3, hS', mem_sdiff, List.mem_toFinset] at hu'
          exact hu'.2 hu
        · intro u
          rw [List.flatten_cons, List.mem_append, h3, hS', mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (h | h)
            · exact hcS (List.mem_toFinset.2 h)
            · exact h.1
          · intro h
            by_cases hc : u ∈ c
            · exact Or.inl hc
            · exact Or.inr ⟨h, hc⟩
        · -- two choices for the colour of the new cycle
          rw [List.length_cons, pow_succ]
          refine (Nat.mul_le_mul_right 2 h4).trans ?_
          rw [mul_comm, ← Fintype.card_bool, ← card_univ (α := Bool), ← card_product]
          refine card_le_card_of_injOn
            (fun q : Bool × (V → Bool) => fun u => if u ∈ c then q.1 else q.2 u) ?_ ?_
          · rintro ⟨b, f⟩ hq
            have hf := (mem_filter.1 (mem_product.1 hq).2).2
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
            constructor
            · intro u
              change (if σ u ∈ c then b else f (σ u)) = if u ∈ c then b else f u
              rw [show f (σ u) = f u from hf.1 u]; exact if_congr (hσc u) rfl rfl
            · intro u hu
              have : u ∉ c := fun h => hu (hcS (List.mem_toFinset.2 h))
              rw [if_neg this]
              exact hf.2 u fun h => hu (mem_sdiff.1 h).1
          · rintro ⟨b, f⟩ hq ⟨b', f'⟩ hq' h
            have hf := (mem_filter.1 (mem_product.1 hq).2).2.2
            have hf' := (mem_filter.1 (mem_product.1 hq').2).2.2
            have e1 := congrFun h v
            simp only [hvc, if_true] at e1
            refine Prod.ext e1 (funext fun u => ?_)
            by_cases hu : u ∈ c
            · have : u ∉ S' := by simp [hS', hu]
              exact (hf u this).trans (hf' u this).symm
            · have e2 := congrFun h u
              simpa only [hu, if_false] using e2
        · have e1 : scost ℓ (c :: C) = ccost ℓ c + scost ℓ C := by simp [scost]
          rw [e1, h5, ccost_formPerm ℓ hnd, ← sum_sdiff hcS, add_comm]
          congr 1
          exact sum_congr rfl fun u hu => by rw [hform u (List.mem_toFinset.1 hu)]
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := key _ univ rfl (by simp)
  refine ⟨C, ⟨h1, h2, fun v => (h3 v).2 (mem_univ v)⟩, h4.trans (le_of_eq ?_), h5⟩
  unfold cyc2
  congr 1; ext f; simp

end perm

/-! ## A cycle through all the vertices is a tour -/

lemma exists_walk {V : Type*} : ∀ (l : List V) (a : V), (a :: l).IsChain (· ≠ ·) →
    ∃ b, (a :: l).getLast? = some b ∧ ∃ p : (⊤ : SimpleGraph V).Walk a b, p.support = a :: l ∧
      p.edges = (prs (a :: l)).map fun q => s(q.1, q.2)
  | [], a, _ => ⟨a, rfl, .nil, rfl, rfl⟩
  | b :: l, a, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨c, hc, p, hp1, hp2⟩ := exists_walk l b h.2
    refine ⟨c, by simpa using hc, .cons (by simpa using h.1) p, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, hp1]
    · rw [SimpleGraph.Walk.edges_cons, hp2]; rfl

lemma sum_prs {V : Type*} (z : Sym2 V → ℝ) : ∀ l : List V,
    (((prs l).map fun q => s(q.1, q.2)).map z).sum = lcost (fun u v => z s(u, v)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := sum_prs z (b :: l)
    simp only [prs, List.map_cons, List.sum_cons, lcost] at this ⊢
    rw [this]

theorem tour_of_cycle {n : ℕ} (hn : 3 ≤ n) {c : List (Fin n)} (hc : Cov [c])
    (z : Sym2 (Fin n) → ℝ) : ∃ M, IsTour M ∧ ∑ e ∈ M, z e = ccost (fun u v => z s(u, v)) c := by
  have hnd : c.Nodup := by simpa using hc.nodup
  have hcov : ∀ v, v ∈ c := by simpa using hc.cover
  have hlen : c.length = n := by
    have h1 : c.toFinset = univ := eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hcov v)
    rw [← List.toFinset_card_of_nodup hnd, h1, card_univ, Fintype.card_fin]
  obtain ⟨a, b, b', t, rfl⟩ : ∃ a b b' t, c = a :: b :: b' :: t := by
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨b', t⟩⟩⟩ <;> simp at hlen
    all_goals first | omega | exact ⟨_, _, _, _, rfl⟩
  have hnd2 : (b :: b' :: t ++ [a]).Nodup := by
    have := (List.perm_append_comm (l₁ := b :: b' :: t) (l₂ := [a])).nodup_iff.2 hnd
    exact this
  obtain ⟨a', ha', p, hp1, hp2⟩ := exists_walk (b' :: t ++ [a]) b (hnd2.isChain)
  have haa : a' = a := by
    have : (b :: (b' :: t ++ [a])).getLast? = some a := by
      rw [show b :: (b' :: t ++ [a]) = (b :: b' :: t) ++ [a] by simp, List.getLast?_concat]
    rw [this] at ha'; exact (Option.some.inj ha').symm
  subst haa
  have hab : a' ≠ b := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
  have hpath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hp1]; exact hnd2)
  have hnot : s(a', b) ∉ p.edges := by
    rw [hp2]
    intro h
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
    have hbt : b ∉ b' :: t ++ [a'] := (List.nodup_cons.1 hnd2).1
    simp only [List.cons_append, prs, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rcases Sym2.eq_iff.1 hqe with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hab h1.symm
      · exact (List.nodup_cons.1 hnd).1 (by simp only at h2; simp [← h2])
    · have := prs_mem (l := b' :: (t ++ [a'])) hq
      rcases Sym2.eq_iff.1 hqe with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hbt (h2 ▸ this.2)
      · exact hbt (h1 ▸ this.1)
  set w : (⊤ : SimpleGraph (Fin n)).Walk a' a' := .cons (by simpa using hab) p with hw
  have hcyc : w.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p _).2 ⟨hpath, hnot⟩
  refine ⟨w.edges.toFinset, ⟨a', w, ?_, rfl⟩, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hcyc, fun v => ?_⟩
    rw [hw, SimpleGraph.Walk.support_cons, List.tail_cons, hp1]
    refine List.count_eq_one_of_mem hnd2 ?_
    have := hcov v
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.cons_append] at this ⊢
    tauto
  · rw [List.sum_toFinset _ hcyc.edges_nodup, hw, SimpleGraph.Walk.edges_cons, hp2]
    have := sum_prs z (a' :: b :: b' :: t ++ [a'])
    simp only [ccost]
    rw [← this]; rfl

end Tours
