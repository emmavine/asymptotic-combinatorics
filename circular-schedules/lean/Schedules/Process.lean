module

public import Schedules.LotE
public import Schedules.Lemma2Base

/-!
# The sequential process `Q`: valid histories, the host, one-step means
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N : ℕ}

/-- A valid history: pairwise disjoint perfect matchings. -/
def Sched (h : List (Perm (Fin N))) : Prop :=
  (∀ σ ∈ h, Sequential.IsMatching σ) ∧ h.Pairwise (fun σ τ => ∀ v, σ v ≠ τ v)

theorem sched_nil : Sched ([] : List (Perm (Fin N))) := ⟨by simp, List.Pairwise.nil⟩

theorem sched_take {h : List (Perm (Fin N))} (hh : Sched h) (s : ℕ) : Sched (h.take s) :=
  ⟨fun σ hσ => hh.1 σ (List.mem_of_mem_take hσ), hh.2.sublist (List.take_sublist s h)⟩

theorem mem_nextSet {h : List (Perm (Fin N))} {a : Perm (Fin N)} :
    a ∈ nextSet h ↔ (∀ v, a (a v) = v) ∧ ∀ v, (hostGraph h).Adj v (a v) := by
  simp [nextSet, mem_pm]

theorem sched_snoc {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h) :
    Sched (h ++ [a]) := by
  obtain ⟨h1, h2⟩ := mem_nextSet.1 ha
  constructor
  · intro σ hσ
    rcases List.mem_append.1 hσ with hσ | hσ
    · exact hh.1 σ hσ
    · rw [List.mem_singleton] at hσ
      subst hσ
      exact ⟨fun v => (h2 v).1.symm, h1⟩
  · refine List.pairwise_append.2 ⟨hh.2, List.pairwise_singleton _ _, fun σ hσ τ hτ v e => ?_⟩
    rw [List.mem_singleton] at hτ
    subst hτ
    exact ((h2 v).2 σ hσ).1 e

/-- `F`-neighbours of `x`: its partners in the rounds of the history. -/
theorem mem_fN_host {h : List (Perm (Fin N))} (hh : Sched h) {x w : Fin N} :
    w ∈ fN (hostGraph h) x ↔ ∃ σ ∈ h, σ x = w := by
  rw [mem_fN]
  constructor
  · rintro ⟨hne, hn⟩
    by_contra hc
    push Not at hc
    refine hn ⟨hne.symm, fun σ hσ => ⟨hc σ hσ, fun e => hc σ hσ ?_⟩⟩
    rw [← e, (hh.1 σ hσ).2]
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(hh.1 σ hσ).1 x, fun q => (q.2 σ hσ).1 rfl⟩

theorem fN_snoc {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h) (x : Fin N) :
    fN (hostGraph (h ++ [a])) x = insert (a x) (fN (hostGraph h) x) := by
  ext w
  rw [mem_insert, mem_fN_host (sched_snoc hh ha), mem_fN_host hh]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨σ, hσ | rfl, e⟩
    · exact Or.inr ⟨σ, hσ, e⟩
    · exact Or.inl e.symm
  · rintro (rfl | ⟨σ, hσ, e⟩)
    · exact ⟨a, Or.inr rfl, rfl⟩
    · exact ⟨σ, Or.inl hσ, e⟩

theorem next_notMem_fN {h : List (Perm (Fin N))} {a : Perm (Fin N)} (ha : a ∈ nextSet h) (x : Fin N) :
    a x ∉ fN (hostGraph h) x := fun q => (mem_fN.1 q).2 ((mem_nextSet.1 ha).2 x)

theorem isHost_of_sched {h : List (Perm (Fin N))} (hh : Sched h) : IsHost (hostGraph h) N h.length := by
  refine ⟨Fintype.card_fin N, fun v => ?_⟩
  have e : fN (hostGraph h) v = (h.map fun σ => σ v).toFinset := by
    ext w
    rw [mem_fN_host hh, List.mem_toFinset, List.mem_map]
  have nd : (h.map fun σ => σ v).Nodup :=
    List.pairwise_map.2 (hh.2.imp fun {σ τ} q => q v)
  have c1 : (fN (hostGraph h) v).card = h.length := by
    rw [e, List.toFinset_card_of_nodup nd, List.length_map]
  have c2 := nbr_card_add_miss (G := hostGraph h) (A := univ) (mem_univ v)
  have m : miss (hostGraph h) univ v = fN (hostGraph h) v := rfl
  rw [m, c1, card_univ, Fintype.card_fin] at c2
  exact c2

theorem nextSet_nonempty {h : List (Perm (Fin N))} (hh : Sched h) (s : Sizes N h.length) (hev : Even N) :
    (nextSet h).Nonempty :=
  host_nonempty (m := 0) (isHost_of_sched hh) s hev (by simp) (by simp)

theorem qKern_p_ne_zero {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hne : (nextSet h).Nonempty)
    (hp : (qKern N).p h a ≠ 0) : a ∈ nextSet h := by
  by_contra ha
  apply hp
  change (if (nextSet h).Nonempty then (if a ∈ nextSet h then ((nextSet h).card : ℝ)⁻¹ else 0)
    else (if a = 1 then 1 else 0)) = 0
  rw [if_pos hne, if_neg ha]

/-- One-step mean: the average over the available matchings. -/
theorem mean_qKern {h : List (Perm (Fin N))} (hne : (nextSet h).Nonempty) (f : Perm (Fin N) → ℝ) :
    (qKern N).mean f h = (∑ a ∈ nextSet h, f a) / (nextSet h).card := by
  unfold Kern.mean qKern
  simp only [if_pos hne, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, inv_mul_eq_div]

/-- Probability that the next matching sends `u` into `S`. -/
theorem mean_mem {h : List (Perm (Fin N))} (hne : (nextSet h).Nonempty) (u : Fin N) (S : Finset (Fin N)) :
    (qKern N).mean (fun a => if a u ∈ S then (1 : ℝ) else 0) h =
      ∑ w ∈ S ∩ nbr (hostGraph h) univ u, prE (hostGraph h) univ u w := by
  rw [mean_qKern hne]
  unfold prE pmE nextSet
  rw [← sum_div, sum_boole]
  congr 1
  have e : ((pm (hostGraph h) univ).filter fun a => a u ∈ S).card =
      ∑ w ∈ S ∩ nbr (hostGraph h) univ u, ((pm (hostGraph h) univ).filter fun a => a u = w).card := by
    rw [card_eq_sum_card_fiberwise (f := fun a : Perm (Fin N) => a u) (t := S ∩ nbr (hostGraph h) univ u)]
    · refine sum_congr rfl fun w hw => ?_
      rw [filter_filter]
      congr 1
      refine filter_congr fun a _ => ⟨fun q => q.2, fun q => ⟨q ▸ (mem_inter.1 hw).1, q⟩⟩
    · intro a ha
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      exact mem_inter.2 ⟨ha2, mem_filter.2 ⟨mem_univ _, (mem_pm.1 ha1).2.2 u (mem_univ _)⟩⟩
  exact_mod_cast e

/-- Monotonicity of `E` along valid histories. -/
theorem E_mono_sched {T : ℕ} (s : Sizes N T) (hev : Even N) :
    ∀ (n : ℕ) (f g : List (Perm (Fin N)) → ℝ) (h : List (Perm (Fin N))), Sched h → h.length + n ≤ T →
      (∀ h', Sched h' → h'.length = h.length + n → f h' ≤ g h') → (qKern N).E n f h ≤ (qKern N).E n g h := by
  intro n
  induction n with
  | zero => exact fun f g h hh _ H => H h hh rfl
  | succ n ih =>
    intro f g h hh hn H
    refine sum_le_sum fun a _ => ?_
    have s' : Sizes N h.length := ⟨s.large, by have := s.small; omega⟩
    have ne := nextSet_nonempty hh s' hev
    by_cases hp : (qKern N).p h a = 0
    · rw [hp]; simp
    have ha := qKern_p_ne_zero ne hp
    refine smul_le_smul_of_nonneg_left (ih f g (h ++ [a]) (sched_snoc hh ha) (by simp; omega)
      fun h' hh' e => H h' hh' (by simp at e; omega)) ((qKern N).nonneg _ _)

end Schedules
