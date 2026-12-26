module

public import Intercalates.Process

@[expose] public section

/-!
# Lemma 1: the probability of an edge in a uniform perfect matching of an almost complete bipartite host

`prE G A ρ u v` is the probability that the column `u` has the symbol `v` in a uniform perfect matching of `G` between
the columns `A` and the symbols `ρ(A)`. Explicit constants: `n ≥ 10^6`, at most `d ≤ n / 1000` non-neighbours per vertex,
constant `81`.
-/

namespace Intercalates

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

/-- Probability of the edge `uv`. -/
noncomputable def prE (A : Finset V) (ρ : Perm V) (u v : V) : ℝ := (pmE G A ρ u v).card / (pm G A ρ).card

variable {G} {A : Finset V} {ρ σ : Perm V} {u v v' w x s : V}

theorem prE_nonneg : 0 ≤ prE G A ρ u v := by unfold prE; positivity

theorem mem_nC : s ∈ nC G A ρ u ↔ s ∈ syms A ρ ∧ G u s := by simp [nC]

theorem mem_nS : x ∈ nS G A s ↔ x ∈ A ∧ G x s := by simp [nS]

theorem mem_diffS {a b : V} : x ∈ diffS G A a b ↔ (x ∈ A ∧ G x b) ∧ ¬G x a := by simp [diffS, nS]

theorem sum_card_pmE (hu : u ∈ A) : ∑ v ∈ nC G A ρ u, (pmE G A ρ u v).card = (pm G A ρ).card := by
  symm
  refine card_eq_sum_card_fiberwise fun σ hσ => ?_
  exact mem_nC.2 ⟨pm_apply_mem hσ hu, (mem_pm.1 hσ).2 u hu⟩

theorem sum_prE (hu : u ∈ A) (h : (pm G A ρ).Nonempty) : ∑ v ∈ nC G A ρ u, prE G A ρ u v = 1 := by
  unfold prE
  rw [← sum_div, ← Nat.cast_sum, sum_card_pmE hu, div_self (by exact_mod_cast (card_pos.2 h).ne')]

/-! ## The crude bound -/

theorem card_pmE_mul_le {d : ℕ} (hu : u ∈ A) (hv : v ∈ syms A ρ) (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d)
    (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d) :
    (pmE G A ρ u v).card * (A.card - 1 - 2 * d) ≤ (pm G A ρ).card := by
  classical
  let X : Perm V → Finset V := fun σ => A.filter fun x => x ≠ u ∧ G u (σ x) ∧ G x v
  have hX : ∀ σ ∈ pmE G A ρ u v, A.card - 1 - 2 * d ≤ (X σ).card := by
    intro σ hσ
    obtain ⟨hp, hs⟩ := mem_filter.1 hσ
    have hc : A ⊆ X σ ∪ ({u} ∪ (mC G A ρ u).image σ.symm ∪ mS G A v) := by
      intro x hx
      simp only [mem_union, mem_singleton]
      by_cases xu : x = u
      · exact Or.inr (Or.inl (Or.inl xu))
      by_cases gu : G u (σ x)
      swap
      · exact Or.inr (Or.inl (Or.inr (mem_image.2 ⟨σ x, mem_filter.2 ⟨pm_apply_mem hp hx, gu⟩, by simp⟩)))
      by_cases gv : G x v
      · exact Or.inl (mem_filter.2 ⟨hx, xu, gu, gv⟩)
      · exact Or.inr (Or.inr (mem_filter.2 ⟨hx, gv⟩))
    have c1 := (card_le_card hc).trans (card_union_le _ _)
    have c2 := card_union_le ({u} ∪ (mC G A ρ u).image σ.symm) (mS G A v)
    have c3 := card_union_le {u} ((mC G A ρ u).image σ.symm)
    have c4 : ({u} : Finset V).card = 1 := card_singleton u
    have c5 : ((mC G A ρ u).image σ.symm).card ≤ (mC G A ρ u).card := card_image_le
    have := hC u hu
    have := hS v hv
    omega
  have hinj : ((pmE G A ρ u v).sigma X).card ≤ (pm G A ρ).card := by
    have key : ∀ (τ : Perm V) (z : V), τ ∈ pmE G A ρ u v → (τ * swap u z) z = v := by
      intro τ z hτ
      rw [Perm.mul_apply, swap_apply_right]; exact (mem_filter.1 hτ).2
    refine card_le_card_of_injOn (fun p => p.1 * swap u p.2) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨σ, x⟩ := p
      obtain ⟨hσ, hx⟩ := mem_sigma.1 hp
      obtain ⟨hp', hs⟩ := mem_filter.1 hσ
      obtain ⟨hxA, -, gu, gv⟩ := mem_filter.1 hx
      exact mul_swap_mem hp' hu hxA gu (by rw [hs]; exact gv)
    · obtain ⟨σ, x⟩ := p
      obtain ⟨τ, y⟩ := q
      have hp' := (mem_sigma.1 (mem_coe.1 hp)).1
      have hq' := (mem_sigma.1 (mem_coe.1 hq)).1
      simp only at e hp' hq'
      have xy : x = y := by
        have a := key σ x hp'
        have b := key τ y hq'
        rw [e] at a
        exact (τ * swap u y).injective (a.trans b.symm)
      subst xy
      have : σ = τ := mul_right_cancel e
      subst this; rfl
  refine le_trans ?_ hinj
  rw [card_sigma]
  calc (pmE G A ρ u v).card * (A.card - 1 - 2 * d) = ∑ _σ ∈ pmE G A ρ u v, (A.card - 1 - 2 * d) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum hX

/-- **Lemma 1(a).** -/
theorem prE_le {n d : ℕ} (hN : 1000 ≤ n) (hdN : 1000 * d ≤ n) (hA : 2 * n ≤ 5 * A.card) (hu : u ∈ A)
    (hv : v ∈ syms A ρ) (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d) (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d) :
    prE G A ρ u v ≤ 5 / n := by
  have hNr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold prE
  rcases Nat.eq_zero_or_pos (pm G A ρ).card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; positivity
  have hposr : (0 : ℝ) < (pm G A ρ).card := by exact_mod_cast hpos
  rw [div_le_div_iff₀ hposr hNr]
  have h := card_pmE_mul_le (u := u) (v := v) hu hv hC hS
  have hk : n ≤ 5 * (A.card - 1 - 2 * d) := by omega
  have : (pmE G A ρ u v).card * n ≤ 5 * (pm G A ρ).card :=
    calc (pmE G A ρ u v).card * n ≤ (pmE G A ρ u v).card * (5 * (A.card - 1 - 2 * d)) :=
          Nat.mul_le_mul_left _ hk
      _ = 5 * ((pmE G A ρ u v).card * (A.card - 1 - 2 * d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  exact_mod_cast this

/-! ## The switching identity -/

theorem card_pm2_swap_le (hu : u ∈ A) (hx : x ∈ A) (xu : x ≠ u) (gv' : G u v') (gx : G x v) :
    (pm2 G A ρ u v x v').card ≤ (pm2 G A ρ u v' x v).card := by
  refine card_le_card_of_injOn (fun σ => σ * swap u x) (fun σ hσ => ?_) (fun σ _ τ _ e => mul_right_cancel e)
  obtain ⟨hp, hs, hs'⟩ := mem_filter.1 hσ
  refine mem_filter.2 ⟨mul_swap_mem hp hu hx (by rw [hs']; exact gv') (by rw [hs]; exact gx), ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, hs']
  · rw [Perm.mul_apply, swap_apply_right, hs]

theorem card_pmE_split (hu : u ∈ A) (gv : G u v) (hne : v ≠ v') (hv' : v' ∈ syms A ρ) :
    (pmE G A ρ u v).card =
      (∑ x ∈ A.filter (fun x => G x v ∧ G x v' ∧ x ≠ u), (pm2 G A ρ u v x v').card) +
        ∑ x ∈ diffS G A v v', (pm2 G A ρ u v x v').card := by
  have d : Disjoint (A.filter fun x => G x v ∧ G x v' ∧ x ≠ u) (diffS G A v v') :=
    disjoint_left.2 fun x h1 h2 => (mem_diffS.1 h2).2 (mem_filter.1 h1).2.1
  rw [← sum_union d]
  have e : ∀ x, pm2 G A ρ u v x v' = (pmE G A ρ u v).filter fun σ => σ.symm v' = x := by
    intro x; unfold pm2 pmE; rw [filter_filter]
    exact filter_congr fun σ _ => and_congr_right fun _ => ⟨fun q => by rw [← q, symm_apply_apply],
      fun q => by rw [← q, apply_symm_apply]⟩
  simp only [e]
  refine card_eq_sum_card_fiberwise fun σ hσ => ?_
  obtain ⟨hp, hs⟩ := mem_filter.1 hσ
  have hx : σ.symm v' ∈ A := symm_apply_mem hp hv'
  have ax : G (σ.symm v') v' := by simpa using (mem_pm.1 hp).2 _ hx
  have xu : σ.symm v' ≠ u := fun e => hne (by rw [← hs, ← e, apply_symm_apply])
  rw [mem_coe, mem_union]
  by_cases a : G (σ.symm v') v
  · exact Or.inl (mem_filter.2 ⟨hx, a, ax, xu⟩)
  · exact Or.inr (mem_diffS.2 ⟨⟨hx, ax⟩, a⟩)

/-- **The identity (1)** of the paper. -/
theorem prE_identity (hu : u ∈ A) (hv : v ∈ nC G A ρ u) (hv' : v' ∈ nC G A ρ u) (hne : v ≠ v')
    (h1 : (pm G (A.erase u) (rep ρ u v)).Nonempty) (h2 : (pm G (A.erase u) (rep ρ u v')).Nonempty) :
    prE G A ρ u v * (1 - ∑ x ∈ diffS G A v v', prE G (A.erase u) (rep ρ u v) x v') =
      prE G A ρ u v' * (1 - ∑ x ∈ diffS G A v' v, prE G (A.erase u) (rep ρ u v') x v) := by
  obtain ⟨sv, gv⟩ := mem_nC.1 hv
  obtain ⟨sv', gv'⟩ := mem_nC.1 hv'
  have key : ∀ a b : V, a ∈ syms A ρ → G u a → (pm G (A.erase u) (rep ρ u a)).Nonempty →
      prE G A ρ u a * (1 - ∑ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b) =
        ((pmE G A ρ u a).card - ∑ x ∈ diffS G A a b, ((pm2 G A ρ u a x b).card : ℝ)) / (pm G A ρ).card := by
    intro a b ha ga hne'
    have e1 : ∀ x, prE G (A.erase u) (rep ρ u a) x b = (pm2 G A ρ u a x b).card / (pmE G A ρ u a).card := by
      intro x
      unfold prE
      rw [pm2_eq hu ha ga, pmE_eq hu ha ga]
    have z : ((pmE G A ρ u a).card : ℝ) ≠ 0 := by
      rw [pmE_eq hu ha ga]; exact_mod_cast (card_pos.2 hne').ne'
    simp only [e1]
    rw [← sum_div]
    unfold prE
    field_simp
  rw [key v v' sv gv h1, key v' v sv' gv' h2]
  congr 1
  have s := card_pmE_split (G := G) (A := A) (ρ := ρ) (u := u) (v := v) (v' := v') hu gv hne sv'
  have s' := card_pmE_split (G := G) (A := A) (ρ := ρ) (u := u) (v := v') (v' := v) hu gv' hne.symm sv
  have m : ∑ x ∈ A.filter (fun x => G x v ∧ G x v' ∧ x ≠ u), (pm2 G A ρ u v x v').card =
      ∑ x ∈ A.filter (fun x => G x v' ∧ G x v ∧ x ≠ u), (pm2 G A ρ u v' x v).card := by
    refine sum_congr (filter_congr fun x _ => and_left_comm) fun x hx => ?_
    obtain ⟨hxA, a', a, xu⟩ := mem_filter.1 hx
    exact le_antisymm (card_pm2_swap_le hu hxA xu gv' a) (card_pm2_swap_le hu hxA xu gv a')
  rw [s, s', m]
  push_cast
  ring

theorem card_nS_sub (a b : V) :
    ((diffS G A a b).card : ℝ) - (diffS G A b a).card = (nS G A b).card - (nS G A a).card := by
  have key : ∀ a b : V, (nS G A b).card = (diffS G A a b).card + (A.filter fun x => G x a ∧ G x b).card := by
    intro a b
    have h1 := card_filter_add_card_filter_not (s := nS G A b) (fun x => G x a)
    have e1 : (nS G A b).filter (fun x => G x a) = A.filter fun x => G x a ∧ G x b := by
      unfold nS; rw [filter_filter]; exact filter_congr fun x _ => and_comm
    rw [e1] at h1
    unfold diffS
    omega
  have k1 := key a b
  have k2 := key b a
  have s : (A.filter fun x => G x a ∧ G x b) = A.filter fun x => G x b ∧ G x a :=
    filter_congr fun x _ => and_comm
  rw [s] at k1
  rw [k1, k2]
  push_cast
  ring

/-! ## The smaller host -/

theorem mC_erase_le (hu : u ∈ A) (hv : v ∈ syms A ρ) (c : V) :
    (mC G (A.erase u) (rep ρ u v) c).card ≤ (mC G A ρ c).card := by
  unfold mC
  rw [syms_erase hu hv]
  exact card_le_card (filter_subset_filter _ (erase_subset _ _))

theorem mS_erase_le (A : Finset V) (u s : V) : (mS G (A.erase u) s).card ≤ (mS G A s).card :=
  card_le_card (filter_subset_filter _ (erase_subset _ _))

theorem nC_erase (hu : u ∈ A) (hv : v ∈ syms A ρ) (c : V) :
    nC G (A.erase u) (rep ρ u v) c = (nC G A ρ c).erase v := by
  unfold nC
  rw [syms_erase hu hv, filter_erase]

theorem nS_erase (A : Finset V) (u s : V) : nS G (A.erase u) s = (nS G A s).erase u := by
  unfold nS
  rw [filter_erase]

theorem card_erase_bounds (S : Finset V) (a : V) : (S.erase a).card ≤ S.card ∧ S.card ≤ (S.erase a).card + 1 :=
  ⟨card_erase_le, by have := pred_card_le_card_erase (s := S) (a := a); omega⟩

/-! ## The fine estimate -/

set_option maxHeartbeats 1600000 in
private theorem induction_step {n d r : ℕ} (hN : 1000000 ≤ n) (hdN : 1000 * d ≤ n) (hr : 200 * r ≤ n) :
    ∀ (k m : ℕ) (A : Finset V) (ρ : Perm V) (D0 : ℝ), 200 * (m + k) ≤ n → n ≤ 2 * A.card + 2 * m →
      (∀ c ∈ A, (mC G A ρ c).card ≤ d) → (∀ s ∈ syms A ρ, (mS G A s).card ≤ d) →
      (∀ c ∈ A, |((nC G A ρ c).card : ℝ) - D0| ≤ r + m) → (∀ s ∈ syms A ρ, |((nS G A s).card : ℝ) - D0| ≤ r + m) →
      ∀ u ∈ A, ∀ v ∈ nC G A ρ u,
        |D0 * prE G A ρ u v - 1| ≤ 80 * (r + m + 1) / n + (1 / 2) * (1 / 100) ^ k := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro m A ρ D0 hm hA hC hS degC degS u hu v hv
    obtain ⟨hvA, auv⟩ := mem_nC.1 hv
    have hNr : (1000000 : ℝ) ≤ n := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < n := by linarith
    have hdr : 1000 * (d : ℝ) ≤ n := by exact_mod_cast hdN
    have hrr : 200 * (r : ℝ) ≤ n := by exact_mod_cast hr
    have hmr : 200 * (m : ℝ) ≤ n := by exact_mod_cast (show 200 * m ≤ n by omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hAr : (n : ℝ) ≤ 2 * A.card + 2 * m := by exact_mod_cast hA
    have h25 : 2 * n ≤ 5 * A.card := by omega
    have crude : ∀ x ∈ nC G A ρ u, prE G A ρ u x ≤ 5 / n := fun x hx =>
      prE_le (by omega) hdN h25 hu (mem_nC.1 hx).1 hC hS
    have sub : (A.erase u).card + 1 = A.card := card_erase_add_one hu
    have dC : ∀ a ∈ nC G A ρ u, ∀ c ∈ A.erase u, (mC G (A.erase u) (rep ρ u a) c).card ≤ d := fun a ha c hc =>
      (mC_erase_le hu (mem_nC.1 ha).1 c).trans (hC c (mem_erase.1 hc).2)
    have dS : ∀ a ∈ nC G A ρ u, ∀ s ∈ syms (A.erase u) (rep ρ u a), (mS G (A.erase u) s).card ≤ d := by
      intro a ha s hs
      rw [syms_erase hu (mem_nC.1 ha).1] at hs
      exact (mS_erase_le A u s).trans (hS s (mem_erase.1 hs).2)
    have exsub : ∀ a ∈ nC G A ρ u, (pm G (A.erase u) (rep ρ u a)).Nonempty := fun a ha =>
      pm_nonempty (dC a ha) (dS a ha) (by omega)
    have dN : (d : ℝ) * (5 / n) ≤ 5 / 1000 := by
      rw [mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]; nlinarith
    have card_le : ∀ a ∈ nC G A ρ u, ∀ b, (diffS G A a b).card ≤ d := by
      intro a ha b
      refine le_trans (card_le_card fun x hx => ?_) (hS a (mem_nC.1 ha).1)
      obtain ⟨h1, h2⟩ := mem_diffS.1 hx
      exact mem_filter.2 ⟨h1.1, h2⟩
    -- the edges which occur in the sums of the identity
    have edge : ∀ a ∈ nC G A ρ u, ∀ b ∈ nC G A ρ u, a ≠ b → ∀ x ∈ diffS G A a b,
        x ∈ A.erase u ∧ b ∈ nC G (A.erase u) (rep ρ u a) x := by
      intro a ha b hb hab x hx
      obtain ⟨⟨hxA, xb⟩, xa⟩ := mem_diffS.1 hx
      obtain ⟨sa, ga⟩ := mem_nC.1 ha
      refine ⟨mem_erase.2 ⟨fun e => xa (e ▸ ga), hxA⟩, ?_⟩
      rw [nC_erase hu sa]
      exact mem_erase.2 ⟨Ne.symm hab, mem_nC.2 ⟨(mem_nC.1 hb).1, xb⟩⟩
    -- the sums `s` of the identity are small
    have small : ∀ a ∈ nC G A ρ u, ∀ b ∈ nC G A ρ u,
        0 ≤ ∑ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b ∧
          ∑ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b ≤ 5 / 1000 := by
      intro a ha b hb
      refine ⟨sum_nonneg fun _ _ => prE_nonneg, ?_⟩
      by_cases hab : a = b
      · have : diffS G A a b = ∅ := by
          subst hab
          exact eq_empty_of_forall_notMem fun x hx => (mem_diffS.1 hx).2 (mem_diffS.1 hx).1.2
        rw [this, sum_empty]; norm_num
      have each : ∀ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b ≤ 5 / n := by
        intro x hx
        obtain ⟨h1, h2⟩ := edge a ha b hb hab x hx
        exact prE_le (by omega) hdN (by omega) h1 (mem_nC.1 h2).1 (dC a ha) (dS a ha)
      refine le_trans (sum_le_card_nsmul _ _ _ each) (le_trans ?_ dN)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le a ha b) (by positivity)
    have ident : ∀ b ∈ nC G A ρ u, b ≠ v →
        prE G A ρ u v * (1 - ∑ x ∈ diffS G A v b, prE G (A.erase u) (rep ρ u v) x b) =
          prE G A ρ u b * (1 - ∑ x ∈ diffS G A b v, prE G (A.erase u) (rep ρ u b) x v) := fun b hb hbv =>
      prE_identity hu hv hb hbv.symm (exsub v hv) (exsub b hb)
    have pex : (pm G A ρ).Nonempty := pm_nonempty hC hS (by omega)
    have hsum := sum_prE (G := G) hu pex
    have p0 : 0 ≤ prE G A ρ u v := prE_nonneg
    have p5 := crude v hv
    set p := prE G A ρ u v with hp
    set D := ((nC G A ρ u).card : ℝ) with hD
    have hdD := abs_le.1 (degC u hu)
    have hDlow : (48 / 100) * (n : ℝ) ≤ D := by
      have c := card_nC_add (G := G) A ρ u
      have := hC u hu
      have : A.card ≤ (nC G A ρ u).card + d + 1 := by omega
      have : (A.card : ℝ) ≤ D + d + 1 := by rw [hD]; exact_mod_cast this
      linarith
    -- `β` bounds the relative differences between the probabilities of the edges at `u`
    have total : ∀ β : ℝ, 0 ≤ β → (∀ b ∈ nC G A ρ u, |prE G A ρ u b - p| ≤ p * β) → |D * p - 1| ≤ D * p * β := by
      intro β _ h
      have e : D * p - 1 = ∑ b ∈ nC G A ρ u, (p - prE G A ρ u b) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (p * β) fun b hb => ?_).trans (le_of_eq ?_)
      · rw [abs_sub_comm]; exact h b hb
      · rw [nsmul_eq_mul, ← hD]; ring
    have ratio : ∀ b ∈ nC G A ρ u, b ≠ v → ∀ s s' : ℝ,
        s' = ∑ x ∈ diffS G A v b, prE G (A.erase u) (rep ρ u v) x b →
        s = ∑ x ∈ diffS G A b v, prE G (A.erase u) (rep ρ u b) x v →
          |prE G A ρ u b - p| ≤ p * (1006 / 1000 * |s' - s|) := by
      intro b hb hbv s s' es' es
      have h := ident b hb hbv
      rw [← es, ← es'] at h
      have hs := small b hb v hv
      rw [← es] at hs
      have pos : 0 < 1 - s := by linarith [hs.2]
      have e : (prE G A ρ u b - p) * (1 - s) = p * (s - s') := by linear_combination -h
      have : |prE G A ρ u b - p| * (1 - s) = p * |s' - s| := by
        rw [← abs_of_pos pos, ← abs_mul, e, abs_mul, abs_of_nonneg p0, abs_sub_comm]
      have a0 := abs_nonneg (prE G A ρ u b - p)
      have a1 := abs_nonneg (s' - s)
      have : |prE G A ρ u b - p| * (995 / 1000) ≤ p * |s' - s| :=
        this ▸ mul_le_mul_of_nonneg_left (by linarith [hs.2]) a0
      nlinarith [mul_nonneg p0 a1]
    have zero : prE G A ρ u v - p = 0 := by rw [hp, sub_self]
    -- the crude comparison, valid at every level
    have base : |D * p - 1| ≤ 2 / 100 * (D * p) := by
      have := total (1006 / 1000 * (1 / 100)) (by norm_num) (fun b hb => by
        by_cases hbv : b = v
        · rw [hbv, zero, abs_zero]; positivity
        refine (ratio b hb hbv _ _ rfl rfl).trans ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) p0
        have a := small v hv b hb
        have b' := small b hb v hv
        rw [abs_le]
        constructor <;> linarith [a.1, a.2, b'.1, b'.2])
      have : 0 ≤ D * p := mul_nonneg (by rw [hD]; positivity) p0
      nlinarith
    have Dp : D * p ≤ 1021 / 1000 := by
      have := (abs_le.1 base).2
      linarith
    have Dp0 : 0 ≤ D * p := mul_nonneg (by rw [hD]; positivity) p0
    have pD : |D0 * p - 1| ≤ |D * p - 1| + p * (r + m) := by
      have e : D0 * p - 1 = (D * p - 1) + p * (D0 - D) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg p0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (degC u hu) p0
    have pr : p * (r + m) ≤ 5 * (r + m) / n := by
      refine (mul_le_mul_of_nonneg_right p5 (by positivity)).trans (le_of_eq (by ring))
  case zero =>
    have a : |D * p - 1| ≤ 3 / 100 := base.trans (by linarith)
    have b : p * (r + m) ≤ 1 / 10 := pr.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)
    have c : (0 : ℝ) ≤ 80 * (r + m + 1) / n := by positivity
    rw [pow_zero]; linarith
  case succ =>
    set E := 80 * ((r : ℝ) + (m + 1 : ℕ) + 1) / n + (1 / 2) * (1 / 100) ^ k with hE
    have hpow : (0 : ℝ) ≤ (1 / 100) ^ k := by positivity
    have E0 : 0 ≤ E := by positivity
    have hD02 : (46 / 100) * (n : ℝ) ≤ D0 - 1 := by linarith [hdD.2]
    have D02 : 0 < D0 - 1 := by linarith
    have est : ∀ a ∈ nC G A ρ u, ∀ b ∈ nC G A ρ u, a ≠ b →
        |(∑ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b) * (D0 - 1) - (diffS G A a b).card| ≤ d * E := by
      intro a ha b hb hab
      obtain ⟨haA, aua⟩ := mem_nC.1 ha
      have shift : ∀ (S : Finset V) (z : V), |(S.card : ℝ) - D0| ≤ r + m →
          |((S.erase z).card : ℝ) - (D0 - 1)| ≤ r + (m + 1 : ℕ) := by
        intro S z h0
        have h0 := abs_le.1 h0
        obtain ⟨c1, c2⟩ := card_erase_bounds S z
        have c1 : ((S.erase z).card : ℝ) ≤ S.card := by exact_mod_cast c1
        have c2 : (S.card : ℝ) ≤ (S.erase z).card + 1 := by exact_mod_cast c2
        rw [abs_le]; push_cast; constructor <;> linarith [h0.1, h0.2]
      have degC' : ∀ c ∈ A.erase u, |((nC G (A.erase u) (rep ρ u a) c).card : ℝ) - (D0 - 1)| ≤ r + (m + 1 : ℕ) := by
        intro c hc
        rw [nC_erase hu haA]
        exact shift _ _ (degC c (mem_erase.1 hc).2)
      have degS' : ∀ s ∈ syms (A.erase u) (rep ρ u a),
          |((nS G (A.erase u) s).card : ℝ) - (D0 - 1)| ≤ r + (m + 1 : ℕ) := by
        intro s hs
        rw [syms_erase hu haA] at hs
        rw [nS_erase]
        exact shift _ _ (degS s (mem_erase.1 hs).2)
      have each : ∀ x ∈ diffS G A a b, |prE G (A.erase u) (rep ρ u a) x b * (D0 - 1) - 1| ≤ E := by
        intro x hx
        obtain ⟨h1, h2⟩ := edge a ha b hb hab x hx
        have := ih (m + 1) (A.erase u) (rep ρ u a) (D0 - 1) (by omega) (by omega) (dC a ha) (dS a ha) degC' degS'
          x h1 b h2
        rw [mul_comm]; exact this
      have e : (∑ x ∈ diffS G A a b, prE G (A.erase u) (rep ρ u a) x b) * (D0 - 1) - (diffS G A a b).card =
          ∑ x ∈ diffS G A a b, (prE G (A.erase u) (rep ρ u a) x b * (D0 - 1) - 1) := by
        rw [sum_sub_distrib, sum_mul, sum_const, nsmul_eq_mul, mul_one]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le a ha b) E0
    set X := (2 * (r : ℝ) + 2 * m + 2 * (d * E)) / (D0 - 1) with hX
    have X0 : 0 ≤ X := div_nonneg (by positivity) D02.le
    have diffs : ∀ b ∈ nC G A ρ u, b ≠ v → |prE G A ρ u b - p| ≤ p * (1006 / 1000 * X) := by
      intro b hb hbv
      refine (ratio b hb hbv _ _ rfl rfl).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) p0
      rw [hX, le_div_iff₀ D02]
      have e1 := abs_le.1 (est v hv b hb (Ne.symm hbv))
      have e2 := abs_le.1 (est b hb v hv hbv)
      have c := card_nS_sub (G := G) (A := A) v b
      have g1 := abs_le.1 (degS b (mem_nC.1 hb).1)
      have g2 := abs_le.1 (degS v hvA)
      rw [← abs_of_pos D02, ← abs_mul, abs_le, sub_mul]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, g1.1, g1.2, g2.1, g2.2]
    have main := total (1006 / 1000 * X) (by positivity) (fun b hb => by
      by_cases hbv : b = v
      · rw [hbv, zero, abs_zero]; exact mul_nonneg p0 (by positivity)
      exact diffs b hb hbv)
    have mb : |D * p - 1| ≤ 1028 / 1000 * X := by
      refine main.trans ?_
      have := mul_le_mul_of_nonneg_right Dp (show 0 ≤ 1006 / 1000 * X by positivity)
      linarith
    have XN : X * n ≤ 44 / 10 * r + 44 / 10 * m + 5 / 1000 * (E * n) := by
      have h1 : X * ((46 / 100) * n) ≤ 2 * r + 2 * m + 2 * (d * E) := by
        have := mul_le_mul_of_nonneg_left hD02 X0
        refine this.trans (le_of_eq ?_)
        rw [hX, div_mul_cancel₀ _ D02.ne']
      have h2 := mul_le_mul_of_nonneg_right hdr E0
      nlinarith
    have EN : E * n = 80 * (r + m + 2) + (1 / 2) * (1 / 100) ^ k * n := by
      rw [hE]; push_cast; field_simp; ring
    have goal : (|D0 * p - 1|) * n ≤ 80 * (r + m + 1) + (1 / 2) * (1 / 100) ^ (k + 1) * n := by
      have h1 := mul_le_mul_of_nonneg_right (pD.trans (add_le_add mb pr)) hN0.le
      rw [add_mul, div_mul_cancel₀ _ hN0.ne'] at h1
      rw [EN] at XN
      have h2 : 0 ≤ (1 / 100 : ℝ) ^ k * n := mul_nonneg hpow hN0.le
      rw [pow_succ]
      nlinarith
    rw [div_add' _ _ _ hN0.ne', le_div_iff₀ hN0]
    exact goal

/-- **Lemma 1(b).** In a host with `|A| ∈ [n/2, n]` columns and as many symbols, where every vertex has at most
`d ≤ n/1000` non-neighbours and degree within `r ≤ n/200` of `D0`, every edge has probability `(1 + O((r+1)/n)) / D0`. -/
theorem abs_mul_prE_sub_one_le {n d r : ℕ} (hN : 1000000 ≤ n) (hdN : 1000 * d ≤ n) (hr : 200 * r ≤ n) {D0 : ℝ}
    (hA : n ≤ 2 * A.card) (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d) (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d)
    (degC : ∀ c ∈ A, |((nC G A ρ c).card : ℝ) - D0| ≤ r) (degS : ∀ s ∈ syms A ρ, |((nS G A s).card : ℝ) - D0| ≤ r)
    (hu : u ∈ A) (hv : v ∈ nC G A ρ u) : |D0 * prE G A ρ u v - 1| ≤ 81 * (r + 1) / n := by
  have hNr : (1000000 : ℝ) ≤ n := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < n := by linarith
  set k := ⌈Real.log n⌉₊ with hk
  have hk200 : 200 * k ≤ n := by
    have l : Real.log n ≤ 2 * Real.sqrt n := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN0)
      rw [Real.log_sqrt hN0.le] at h
      linarith
    have s : 1000 ≤ Real.sqrt n := by
      rw [show (1000 : ℝ) = Real.sqrt 1000000 by
        rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hNr
    have ss := Real.mul_self_sqrt hN0.le
    have c := Nat.ceil_lt_add_one (Real.log_nonneg (show (1 : ℝ) ≤ n by linarith))
    have : (200 : ℝ) * k ≤ n := by
      rw [← hk] at c
      nlinarith
    exact_mod_cast this
  have h := induction_step (G := G) hN hdN hr k 0 A ρ D0 (by omega) (by omega) hC hS
    (by simpa using degC) (by simpa using degS) u hu v hv
  have small : ((1 : ℝ) / 100) ^ k ≤ 1 / n := by
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le hN0 ?_
    calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hN0).symm
      _ ≤ Real.exp k := Real.exp_le_exp.2 (hk ▸ Nat.le_ceil _)
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 100 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) k
  refine h.trans ?_
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have e : 81 * ((r : ℝ) + 1) / n = 80 * (r + (0 : ℕ) + 1) / n + (r + 1) / n := by push_cast; ring
  rw [e]
  refine add_le_add le_rfl ?_
  calc (1 / 2) * ((1 : ℝ) / 100) ^ k ≤ 1 * (1 / n) := mul_le_mul (by norm_num) small (by positivity) (by norm_num)
    _ ≤ (r + 1) / n := by rw [one_mul]; exact div_le_div_of_nonneg_right (by linarith) hN0.le

/-! ## The whole host -/

theorem mC_univ (ρ : Perm V) (c : V) : mC G univ ρ c = fC G c := by unfold mC fC; rw [syms_univ]

theorem prE_univ (ρ : Perm V) (e : V × V) : prE G univ ρ e.1 e.2 = PrS G {e} := by
  rw [prob_edge]
  unfold prE pmE ex
  rw [pm_univ, sum_boole]

theorem edgeProbability : EdgeProbability := by
  refine ⟨81, 1000000, fun n hn G _ t h ht e he => ?_⟩
  have col : ∀ c, (nC G univ 1 c).card + t = n := fun c => by
    have a := card_nC_add (G := G) univ 1 c
    rwa [mC_univ, h.col, card_univ, h.card] at a
  have sym : ∀ s, (nS G univ s).card + t = n := fun s => by
    have a := card_nS_add (G := G) univ s
    rwa [show mS G univ s = fS G s from rfl, h.sym, card_univ, h.card] at a
  have z : ∀ k : ℕ, k + t = n → |(k : ℝ) - ((n : ℝ) - t)| ≤ ((0 : ℕ) : ℝ) := by
    intro k hk
    have : (k : ℝ) + t = n := by exact_mod_cast hk
    rw [show (k : ℝ) - ((n : ℝ) - t) = 0 by linarith, abs_zero, Nat.cast_zero]
  have r := abs_mul_prE_sub_one_le (G := G) (A := univ) (ρ := 1) (u := e.1) (v := e.2) (n := n) (d := t) (r := 0)
    (D0 := (n : ℝ) - t) hn ht (by omega) (by rw [card_univ, h.card]; omega) (fun c _ => by rw [mC_univ, h.col])
    (fun s _ => (h.sym s).le) (fun c _ => z _ (col c)) (fun s _ => z _ (sym s)) (mem_univ _)
    (mem_nC.2 ⟨by rw [syms_univ]; exact mem_univ _, mem_edges.1 he⟩)
  rw [prE_univ] at r
  simpa using r

end Intercalates
