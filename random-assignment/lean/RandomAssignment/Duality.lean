module

public import RandomAssignment.Hypotheses

/-!
# Duality for the assignment problem

The optimal prices are shortest path lengths in the exchange graph of an optimal matching.
-/

@[expose] public section

open Finset

namespace RandomAssignment

section Potential

variable {α : Type*} [Fintype α] [DecidableEq α] (ℓ : α → α → ℝ) (adj : α → α → Prop)

/-- Length of a path. -/
def plen : List α → ℝ
  | a :: b :: l => ℓ a b + plen (b :: l)
  | _ => 0

lemma plen_append (p : List α) (i : α) (q : List α) :
    plen ℓ (p ++ i :: q) = plen ℓ (p ++ [i]) + plen ℓ (i :: q) := by
  induction p with
  | nil => simp [plen]
  | cons a p ih =>
    cases p with
    | nil => simp [plen]
    | cons b p =>
      simp only [List.cons_append, plen] at ih ⊢
      rw [ih]; ring

lemma plen_eq_zipWith : ∀ l : List α, plen ℓ l = (List.zipWith ℓ l l.tail).sum
  | [] => by simp [plen]
  | [_] => by simp [plen]
  | a :: b :: l => by
    have := plen_eq_zipWith (b :: l)
    simp only [List.tail_cons] at this ⊢
    simp [plen, this]

lemma map_formPerm_eq_rotate (c : List α) (hc : c.Nodup) :
    c.map c.formPerm = c.rotate 1 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_rotate, List.formPerm_apply_getElem _ hc]

/-- The sum over the cycle of the permutation associated with a path. -/
lemma sum_formPerm (hℓ : ∀ x, ℓ x x = 0) (a : α) (t : List α) (hc : (a :: t).Nodup) :
    ∑ x, ℓ x ((a :: t).formPerm x) = plen ℓ (a :: t ++ [a]) := by
  set c := a :: t with hcdef
  have h1 : ∑ x, ℓ x (c.formPerm x) = ∑ x ∈ c.toFinset, ℓ x (c.formPerm x) := by
    refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
    rw [List.formPerm_apply_of_notMem (by simpa using hx), hℓ]
  rw [h1, List.sum_toFinset _ hc, plen_eq_zipWith]
  have h2 : c.map (fun x => ℓ x (c.formPerm x)) = List.zipWith ℓ c (c.map c.formPerm) := by
    rw [List.zipWith_map_right, List.zipWith_self]
  rw [h2, map_formPerm_eq_rotate c hc]
  have h3 : c.rotate 1 = t ++ [a] := by simp [hcdef]
  have h4 : (c ++ [a]).tail = t ++ [a] := by simp [hcdef]
  rw [h3, h4]
  congr 1
  have h5 : c.length = (t ++ [a]).length := by simp [hcdef]
  conv_rhs => rw [← List.append_nil (t ++ [a])]
  rw [List.zipWith_append h5]
  simp

/-- If there is no negative cycle then there are potentials. -/
lemma exists_potential
    (hcyc : ∀ a t, (a :: t).Nodup → (a :: t ++ [a]).IsChain adj → 0 ≤ plen ℓ (a :: t ++ [a])) :
    ∃ f : α → ℝ, ∀ k i, adj k i → f i ≤ f k + ℓ k i := by
  classical
  set paths : α → Finset {l : List α // l.Nodup} := fun i =>
    {l | l.1.IsChain adj ∧ l.1.getLast? = some i} with hpaths
  have hne : ∀ i, (paths i).Nonempty := fun i =>
    ⟨⟨[i], List.nodup_singleton i⟩, by simp [hpaths]⟩
  set f : α → ℝ := fun i => (paths i).inf' (hne i) fun l => plen ℓ l.1 with hf
  refine ⟨f, fun k i hki => ?_⟩
  obtain ⟨⟨p, hp⟩, hpk, hmin⟩ := exists_mem_eq_inf' (hne k) fun l => plen ℓ l.1
  simp only [hpaths, mem_filter, mem_univ, true_and] at hpk
  have hfk : f k = plen ℓ p := hmin
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hpk.2
  have hle : ∀ l : List α, l.Nodup → l.IsChain adj → l.getLast? = some i → f i ≤ plen ℓ l :=
    fun l h1 h2 h3 => inf'_le (fun l : {l : List α // l.Nodup} => plen ℓ l.1)
      (b := ⟨l, h1⟩) (by simp [hpaths, h2, h3])
  by_cases hi : i ∈ q ++ [k]
  · obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem hi
    have hchain : (p1 ++ i :: p2).IsChain adj := hsplit ▸ hpk.1
    have hnd : (p1 ++ i :: p2).Nodup := hsplit ▸ hp
    have hpre : p1 ++ i :: p2 = (p1 ++ [i]) ++ p2 := by simp
    have h1 : f i ≤ plen ℓ (p1 ++ [i]) := by
      refine hle _ ?_ ?_ (by simp)
      · rw [hpre] at hnd; exact hnd.of_append_left
      · rw [hpre] at hchain; exact hchain.left_of_append
    have hlast : (i :: p2).getLast? = some k := by
      have : (p1 ++ i :: p2).getLast? = some k := by rw [← hsplit]; simp
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    have h2 : 0 ≤ plen ℓ (i :: p2 ++ [i]) := by
      refine hcyc i p2 hnd.of_append_right ?_
      refine List.IsChain.append hchain.right_of_append (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      exact hki
    have h3 : plen ℓ (i :: p2 ++ [i]) = plen ℓ (i :: p2) + ℓ k i := by
      obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 hlast
      rw [hr, List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    have h4 : plen ℓ (q ++ [k]) = plen ℓ (p1 ++ [i]) + plen ℓ (i :: p2) := by
      rw [hsplit, plen_append]
    linarith
  · have h1 : f i ≤ plen ℓ (q ++ [k] ++ [i]) := by
      refine hle _ ?_ ?_ (by rw [List.getLast?_concat])
      · refine List.Nodup.append hp (List.nodup_singleton i) ?_
        exact List.disjoint_singleton.2 hi
      · refine List.IsChain.append hpk.1 (List.isChain_singleton _) ?_
        intro x hx y hy
        rw [List.getLast?_concat] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hki
    have h2 : plen ℓ (q ++ [k] ++ [i]) = plen ℓ (q ++ [k]) + ℓ k i := by
      rw [List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    linarith

end Potential

/-- LP duality for the assignment problem on a regular graph. -/
theorem duality : DualityStatement := by
  intro n d E w hd hE
  have hne := perfectMatchings_nonempty hd hE
  obtain ⟨σ, hσ, hmin⟩ := exists_mem_eq_inf' hne fun σ => ∑ i, w (i, σ i)
  have hσE : ∀ i, (i, σ i) ∈ E := (mem_filter.1 hσ).2
  have hC : minCost E w = ∑ i, w (i, σ i) := by
    rw [minCost, dif_pos hne, hmin]
  set c : Fin n → Fin n → ℝ := fun i j => d * w (i, j) with hc
  set ℓ : Fin n → Fin n → ℝ := fun k i => c i (σ k) - c k (σ k) with hℓ
  set adj : Fin n → Fin n → Prop := fun k i => (i, σ k) ∈ E
  have hℓ0 : ∀ x, ℓ x x = 0 := fun x => sub_self _
  have hcyc : ∀ a t, (a :: t).Nodup → (a :: t ++ [a]).IsChain adj →
      0 ≤ plen ℓ (a :: t ++ [a]) := by
    intro a t hnd hch
    set π := (a :: t).formPerm with hπ
    have hmem : ∀ x, (π x, σ x) ∈ E := by
      intro x
      by_cases hx : x ∈ a :: t
      swap
      · rw [hπ, List.formPerm_apply_of_notMem hx]; exact hσE x
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlen : (a :: t ++ [a]).length = (a :: t).length + 1 := by simp
      have h1 := hch.getElem i (by omega)
      have h2 : (a :: t ++ [a])[i]'(by omega) = (a :: t)[i] := List.getElem_append_left hi
      have h3 : (a :: t ++ [a])[i+1]'(by omega) = π ((a :: t)[i]) := by
        rw [hπ, List.formPerm_apply_getElem _ hnd]
        by_cases h : i + 1 < (a :: t).length
        · rw [List.getElem_append_left h]
          simp only [Nat.mod_eq_of_lt h]
        · have h' : i + 1 = (a :: t).length := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [h', Nat.mod_self, Nat.sub_self, List.getElem_cons_zero]
      rw [h2, h3] at h1
      exact h1
    have hσ' : π.symm.trans σ ∈ perfectMatchings E := by
      refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      have := hmem (π.symm i)
      rwa [π.apply_symm_apply] at this
    have hopt : ∑ i, w (i, σ i) ≤ ∑ i, w (i, (π.symm.trans σ) i) :=
      hmin ▸ inf'_le (fun σ : Equiv.Perm (Fin n) => ∑ i, w (i, σ i)) hσ'
    have hre : ∑ i, w (i, (π.symm.trans σ) i) = ∑ x, w (π x, σ x) := by
      rw [← Equiv.sum_comp π fun i => w (i, (π.symm.trans σ) i)]
      exact sum_congr rfl fun x _ => by simp
    rw [← sum_formPerm ℓ hℓ0 a t hnd, ← hπ]
    have h5 : ∑ x, ℓ x (π x) = d * (∑ x, w (π x, σ x) - ∑ i, w (i, σ i)) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [hℓ, hc]; ring
    rw [h5]
    exact mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 (hre ▸ hopt))
  obtain ⟨f, hf⟩ := exists_potential ℓ adj hcyc
  refine ⟨Sum.elim f fun j => f (σ.symm j) - c (σ.symm j) j, fun e he => ?_, ?_⟩
  · obtain ⟨i, j⟩ := e
    have h1 := hf (σ.symm j) i (show (i, σ (σ.symm j)) ∈ E by rwa [σ.apply_symm_apply])
    simp only [hℓ, σ.apply_symm_apply] at h1
    simp only [grad, Sum.elim_inl, Sum.elim_inr, hc] at h1 ⊢
    linarith
  · rw [hC, mul_sum]
    unfold Jd
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp σ fun j => f (σ.symm j) - c (σ.symm j) j, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [σ.symm_apply_apply, hc]; ring

end RandomAssignment
