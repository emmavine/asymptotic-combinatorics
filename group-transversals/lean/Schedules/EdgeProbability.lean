module

public import Schedules.Host

/-!
# Lemma 1: the probability of an edge in a uniform perfect matching of an almost complete host

`prE G A u v` is the probability that `u` is matched to `v` in a uniform perfect matching of `G` induced on `A`.
Explicit constants: `N ≥ 10^6`, at most `d ≤ N / 1000` non-neighbours per vertex, constant `81`.
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Probability of the edge `uv`. -/
noncomputable def prE (A : Finset V) (u v : V) : ℝ := (pmE G A u v).card / (pm G A).card

/-- Matchings containing the edges `uv` and `wx`. -/
def pm2 (A : Finset V) (u v w x : V) : Finset (Perm V) := (pm G A).filter fun σ => σ u = v ∧ σ w = x

variable {G} {A : Finset V} {u v v' w x : V}

theorem prE_nonneg : 0 ≤ prE G A u v := by unfold prE; positivity

theorem adj_of_pmE (hu : u ∈ A) {σ : Perm V} (h : σ ∈ pmE G A u v) : G.Adj u v := by
  obtain ⟨hp, hs⟩ := mem_filter.1 h
  exact hs ▸ (mem_pm.1 hp).2.2 u hu

theorem sum_card_pmE (hu : u ∈ A) : ∑ v ∈ nbr G A u, (pmE G A u v).card = (pm G A).card := by
  symm
  refine card_eq_sum_card_fiberwise fun σ hσ => ?_
  exact mem_filter.2 ⟨pm_apply_mem hσ hu, (mem_pm.1 hσ).2.2 u hu⟩

theorem sum_prE (hu : u ∈ A) (h : (pm G A).Nonempty) : ∑ v ∈ nbr G A u, prE G A u v = 1 := by
  unfold prE
  rw [← sum_div, ← Nat.cast_sum, sum_card_pmE hu,
    div_self (by exact_mod_cast (card_pos.2 h).ne')]

/-! ## The crude bound -/

theorem card_pmE_mul_le {d : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hd : ∀ a ∈ A, (miss G A a).card ≤ d) :
    (pmE G A u v).card * (A.card - 2 - 2 * d) ≤ (pm G A).card := by
  classical
  by_cases huv : G.Adj u v
  swap
  · have : pmE G A u v = ∅ := eq_empty_of_forall_notMem fun σ h => huv (adj_of_pmE hu h)
    simp [this]
  have ne := huv.ne
  let X : Perm V → Finset V := fun σ => A.filter fun x => x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v (σ x)
  have hX : ∀ σ ∈ pmE G A u v, A.card - 2 - 2 * d ≤ (X σ).card := by
    intro σ hσ
    obtain ⟨hp, hs⟩ := mem_filter.1 hσ
    obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
    have hc : A ⊆ X σ ∪ ({u, v} ∪ miss G A u ∪ (miss G A v).image σ) := by
      intro x hx
      simp only [mem_union, mem_insert, mem_singleton]
      by_cases xu : x = u
      · exact Or.inr (Or.inl (Or.inl (Or.inl xu)))
      by_cases xv : x = v
      · exact Or.inr (Or.inl (Or.inl (Or.inr xv)))
      by_cases au : G.Adj u x
      swap
      · exact Or.inr (Or.inl (Or.inr (mem_filter.2 ⟨hx, xu, au⟩)))
      by_cases av : G.Adj v (σ x)
      · exact Or.inl (mem_filter.2 ⟨hx, xu, xv, au, av⟩)
      refine Or.inr (Or.inr (mem_image.2 ⟨σ x, mem_filter.2 ⟨pm_apply_mem hp hx, ?_, av⟩, h1 x⟩))
      intro e
      exact xu (by rw [← h1 x, e, ← hs, h1])
    have c1 := (card_le_card hc).trans (card_union_le _ _)
    have c2 := card_union_le ({u, v} ∪ miss G A u) ((miss G A v).image σ)
    have c3 := card_union_le {u, v} (miss G A u)
    have c4 : (({u, v} : Finset V)).card = 2 := card_pair ne
    have c5 : ((miss G A v).image σ).card ≤ (miss G A v).card := card_image_le
    have := hd u hu
    have := hd v hv
    omega
  have hinj : ((pmE G A u v).sigma X).card ≤ (pm G A).card := by
    refine card_le_card_of_injOn (fun p => cj v p.2 p.1) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨σ, x⟩ := p
      obtain ⟨hσ, hx⟩ := mem_sigma.1 hp
      obtain ⟨hp', hs⟩ := mem_filter.1 hσ
      obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp'
      obtain ⟨hxA, xu, xv, au, av⟩ := mem_filter.1 hx
      simp only at hσ hx ⊢
      have sv : σ v = u := by rw [← hs, h1]
      have yA : σ x ∈ A := pm_apply_mem hp' hxA
      have yu : σ x ≠ u := fun e => xv (by rw [← h1 x, e, hs])
      have yv : σ x ≠ v := fun e => xu (by rw [← h1 x, e, sv])
      have yx : σ x ≠ x := (h3 x hxA).ne'
      have c1 : cj v x σ u = x := by
        rw [cj_apply, swap_apply_of_ne_of_ne ne xu.symm, hs, swap_apply_left]
      have c2 : cj v x σ x = u := by
        rw [cj_apply, swap_apply_right, sv, swap_apply_of_ne_of_ne ne xu.symm]
      have c3 : cj v x σ v = σ x := by rw [cj_apply, swap_apply_left, swap_apply_of_ne_of_ne yv yx]
      have c4 : cj v x σ (σ x) = v := by
        rw [cj_apply, swap_apply_of_ne_of_ne yv yx, h1, swap_apply_right]
      have c5 : ∀ t, t ≠ u → t ≠ v → t ≠ x → t ≠ σ x → cj v x σ t = σ t := by
        intro t tu tv tx ty
        have a : σ t ≠ v := fun e => tu (by rw [← h1 t, e, sv])
        have b : σ t ≠ x := fun e => ty (by rw [← e, h1])
        rw [cj_apply, swap_apply_of_ne_of_ne tv tx, swap_apply_of_ne_of_ne a b]
      refine mem_pm.2 ⟨cj_invol _ _ h1, fun t ht => ?_, fun t ht => ?_⟩
      · have tu : t ≠ u := fun e => ht (e ▸ hu)
        have tv : t ≠ v := fun e => ht (e ▸ hv)
        have tx : t ≠ x := fun e => ht (e ▸ hxA)
        have ty : t ≠ σ x := fun e => ht (e ▸ yA)
        rw [c5 t tu tv tx ty, h2 t ht]
      · by_cases tu : t = u
        · rw [tu, c1]; exact au
        by_cases tx : t = x
        · rw [tx, c2]; exact au.symm
        by_cases tv : t = v
        · rw [tv, c3]; exact av
        by_cases ty : t = σ x
        · rw [ty, c4]; exact av.symm
        rw [c5 t tu tv tx ty]; exact h3 t ht
    · obtain ⟨σ, x⟩ := p
      obtain ⟨τ, y⟩ := q
      have key : ∀ (ρ : Perm V) (z : V), ρ ∈ pmE G A u v → z ∈ X ρ → cj v z ρ u = z := by
        intro ρ z hρ hz
        obtain ⟨-, hs⟩ := mem_filter.1 hρ
        obtain ⟨-, zu, -, -, -⟩ := mem_filter.1 hz
        rw [cj_apply, swap_apply_of_ne_of_ne ne zu.symm, hs, swap_apply_left]
      have hp' := mem_sigma.1 (mem_coe.1 hp)
      have hq' := mem_sigma.1 (mem_coe.1 hq)
      simp only at e hp' hq'
      have xy : x = y := by rw [← key σ x hp'.1 hp'.2, ← key τ y hq'.1 hq'.2, e]
      subst xy
      have : σ = τ := by rw [← cj_cj v x σ, e, cj_cj]
      subst this; rfl
  refine le_trans ?_ hinj
  rw [card_sigma]
  calc (pmE G A u v).card * (A.card - 2 - 2 * d) = ∑ _σ ∈ pmE G A u v, (A.card - 2 - 2 * d) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum hX

/-- **Lemma 1, crude bound.** -/
theorem prE_le {N d : ℕ} (hN : 1000 ≤ N) (hdN : 1000 * d ≤ N) (hA : 2 * N ≤ 5 * A.card) (hu : u ∈ A)
    (hv : v ∈ A) (hd : ∀ a ∈ A, (miss G A a).card ≤ d) : prE G A u v ≤ 5 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold prE
  rcases Nat.eq_zero_or_pos (pm G A).card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; positivity
  have hposr : (0 : ℝ) < (pm G A).card := by exact_mod_cast hpos
  rw [div_le_div_iff₀ hposr hNr]
  have h := card_pmE_mul_le (u := u) (v := v) hu hv hd
  have hk : N ≤ 5 * (A.card - 2 - 2 * d) := by omega
  have : (pmE G A u v).card * N ≤ 5 * (pm G A).card :=
    calc (pmE G A u v).card * N ≤ (pmE G A u v).card * (5 * (A.card - 2 - 2 * d)) :=
          Nat.mul_le_mul_left _ hk
      _ = 5 * ((pmE G A u v).card * (A.card - 2 - 2 * d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  exact_mod_cast this

/-! ## The switching identity -/

theorem card_pm2 (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) (wu : w ≠ u) (wv : w ≠ v) :
    (pm2 G A u v w x).card = (pmE G (A \ {u, v}) w x).card := by
  have e := card_pmE (G := G) hu hv h
  have fw : ∀ σ ∈ pmE G A u v, (swap u v * σ) w = σ w := by
    intro σ hσ
    obtain ⟨hp, hs⟩ := mem_filter.1 hσ
    have h1 := (mem_pm.1 hp).1
    have a : σ w ≠ u := fun e => wv (by rw [← h1 w, e, hs])
    have b : σ w ≠ v := fun e => wu (by rw [← h1 w, e, ← hs, h1])
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b]
  have f2 : pm2 G A u v w x = (pmE G A u v).filter fun σ => σ w = x := by
    unfold pm2 pmE; rw [filter_filter]
  have img : (pmE G A u v).image (fun σ => swap u v * σ) = pm G (A \ {u, v}) := by
    refine eq_of_subset_of_card_le (fun τ hτ => ?_) ?_
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
      obtain ⟨hp, hs⟩ := mem_filter.1 hσ
      obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
      have hsv : σ v = u := by rw [← hs, h1]
      have fu : (swap u v * σ) u = u := by rw [Perm.mul_apply, hs, swap_apply_right]
      have fv : (swap u v * σ) v = v := by rw [Perm.mul_apply, hsv, swap_apply_left]
      have fo : ∀ z, z ≠ u → z ≠ v → (swap u v * σ) z = σ z ∧ σ z ≠ u ∧ σ z ≠ v := by
        intro z zu zv
        have a : σ z ≠ u := fun e => zv (by rw [← h1 z, e, hs])
        have b : σ z ≠ v := fun e => zu (by rw [← h1 z, e, hsv])
        exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b], a, b⟩
      refine mem_pm.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
      · by_cases zu : z = u
        · rw [zu, fu, fu]
        by_cases zv : z = v
        · rw [zv, fv, fv]
        obtain ⟨e, a, b⟩ := fo z zu zv
        rw [e, (fo _ a b).1, h1]
      · by_cases zu : z = u
        · rw [zu, fu]
        by_cases zv : z = v
        · rw [zv, fv]
        rw [(fo z zu zv).1]
        exact h2 z fun hzA => hz (mem_sdiff.2 ⟨hzA, by simp [zu, zv]⟩)
      · obtain ⟨hzA, hz2⟩ := mem_sdiff.1 hz
        rw [mem_insert, mem_singleton, not_or] at hz2
        rw [(fo z hz2.1 hz2.2).1]
        exact h3 z hzA
    · rw [card_image_of_injective _ (mul_right_injective _), e]
  rw [f2]
  unfold pmE
  rw [show (pm G (A \ {u, v})).filter (fun τ => τ w = x) =
      ((pmE G A u v).filter fun σ => σ w = x).image (fun σ => swap u v * σ) from ?_,
    card_image_of_injective _ (mul_right_injective _)]
  · rfl
  rw [← img, filter_image]
  congr 1
  refine filter_congr fun σ hσ => ?_
  rw [fw σ hσ]

/-- Neighbours of `b` which are not neighbours of `a`, other than `a`. -/
def diffN (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (a b : V) : Finset V :=
  (nbr G A b).filter fun x => ¬G.Adj a x ∧ x ≠ a

theorem card_pm2_swap_le (hv : v ∈ A) (hv' : v' ∈ A) (au : G.Adj u v) (au' : G.Adj u v') (hne : v ≠ v')
    (hx : x ∈ A) (xu : x ≠ u) (ax : G.Adj v x) (ax' : G.Adj v' x) :
    (pm2 G A u v v' x).card ≤ (pm2 G A u v' v x).card := by
  refine card_le_card_of_injOn (cj v v') (fun σ hσ => ?_) (fun σ _ τ _ e => ?_)
  swap
  · rw [← cj_cj v v' σ, e, cj_cj]
  obtain ⟨hp, hs, hs'⟩ := mem_filter.1 hσ
  obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
  have sv : σ v = u := by rw [← hs, h1]
  have sx : σ x = v' := by rw [← hs', h1]
  have uv := au.ne
  have uv' := au'.ne
  have xv : x ≠ v := ax.ne'
  have xv' : x ≠ v' := ax'.ne'
  have c1 : cj v v' σ u = v' := by rw [cj_apply, swap_apply_of_ne_of_ne uv uv', hs, swap_apply_left]
  have c2 : cj v v' σ v' = u := by rw [cj_apply, swap_apply_right, sv, swap_apply_of_ne_of_ne uv uv']
  have c3 : cj v v' σ v = x := by rw [cj_apply, swap_apply_left, hs', swap_apply_of_ne_of_ne xv xv']
  have c4 : cj v v' σ x = v := by rw [cj_apply, swap_apply_of_ne_of_ne xv xv', sx, swap_apply_right]
  have c5 : ∀ t, t ≠ u → t ≠ v → t ≠ v' → t ≠ x → cj v v' σ t = σ t := by
    intro t tu tv tv' tx
    have a : σ t ≠ v := fun e => tu (by rw [← h1 t, e, sv])
    have b : σ t ≠ v' := fun e => tx (by rw [← h1 t, e, hs'])
    rw [cj_apply, swap_apply_of_ne_of_ne tv tv', swap_apply_of_ne_of_ne a b]
  refine mem_filter.2 ⟨mem_pm.2 ⟨cj_invol _ _ h1, fun t ht => ?_, fun t ht => ?_⟩, c1, c3⟩
  · have tv : t ≠ v := fun e => ht (e ▸ hv)
    have tv' : t ≠ v' := fun e => ht (e ▸ hv')
    have tx : t ≠ x := fun e => ht (e ▸ hx)
    by_cases tu : t = u
    · exact absurd (h2 t ht) (by rw [tu, hs]; exact uv.symm)
    rw [c5 t tu tv tv' tx, h2 t ht]
  · by_cases tu : t = u
    · rw [tu, c1]; exact au'
    by_cases tv' : t = v'
    · rw [tv', c2]; exact au'.symm
    by_cases tv : t = v
    · rw [tv, c3]; exact ax
    by_cases tx : t = x
    · rw [tx, c4]; exact ax.symm
    rw [c5 t tu tv tv' tx]; exact h3 t ht

theorem card_pmE_split (hu : u ∈ A) (hv : v ∈ A) (au : G.Adj u v) (au' : G.Adj u v') (hne : v ≠ v') (hv' : v' ∈ A) :
    (pmE G A u v).card =
      (∑ x ∈ A.filter (fun x => G.Adj v x ∧ G.Adj v' x ∧ x ≠ u), (pm2 G A u v v' x).card) +
        ∑ x ∈ diffN G A v v', (pm2 G A u v v' x).card := by
  have d : Disjoint (A.filter fun x => G.Adj v x ∧ G.Adj v' x ∧ x ≠ u) (diffN G A v v') := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2.1
  rw [← sum_union d]
  have e : ∀ x, pm2 G A u v v' x = (pmE G A u v).filter fun σ => σ v' = x := by
    intro x; unfold pm2 pmE; rw [filter_filter]
  simp only [e]
  refine card_eq_sum_card_fiberwise fun σ hσ => ?_
  obtain ⟨hp, hs⟩ := mem_filter.1 hσ
  obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
  have hx : σ v' ∈ A := pm_apply_mem hp hv'
  have ax : G.Adj v' (σ v') := h3 v' hv'
  have xu : σ v' ≠ u := fun e => hne (by rw [← hs, ← e, h1])
  have xv : σ v' ≠ v := fun e => au'.ne' (by rw [← h1 v', e, ← hs, h1])
  rw [mem_coe, mem_union]
  by_cases a : G.Adj v (σ v')
  · exact Or.inl (mem_filter.2 ⟨hx, a, ax, xu⟩)
  · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨hx, ax⟩, a, xv⟩)

/-- **The identity (1)** of the paper. -/
theorem prE_identity (hu : u ∈ A) (hv : v ∈ A) (hv' : v' ∈ A) (au : G.Adj u v) (au' : G.Adj u v') (hne : v ≠ v')
    (h1 : (pm G (A \ {u, v})).Nonempty) (h2 : (pm G (A \ {u, v'})).Nonempty) :
    prE G A u v * (1 - ∑ x ∈ diffN G A v v', prE G (A \ {u, v}) v' x) =
      prE G A u v' * (1 - ∑ x ∈ diffN G A v' v, prE G (A \ {u, v'}) v x) := by
  have key : ∀ a b : V, a ∈ A → G.Adj u a → G.Adj u b → a ≠ b → (pm G (A \ {u, a})).Nonempty →
      prE G A u a * (1 - ∑ x ∈ diffN G A a b, prE G (A \ {u, a}) b x) =
        ((pmE G A u a).card - ∑ x ∈ diffN G A a b, ((pm2 G A u a b x).card : ℝ)) / (pm G A).card := by
    intro a b ha aa ab hab hne'
    have e1 : ∀ x, prE G (A \ {u, a}) b x = (pm2 G A u a b x).card / (pmE G A u a).card := by
      intro x
      unfold prE
      rw [card_pm2 hu ha aa ab.ne' hab.symm, card_pmE hu ha aa]
    have z : ((pmE G A u a).card : ℝ) ≠ 0 := by
      rw [card_pmE hu ha aa]; exact_mod_cast (card_pos.2 hne').ne'
    simp only [e1]
    rw [← sum_div]
    unfold prE
    field_simp
  rw [key v v' hv au au' hne h1, key v' v hv' au' au hne.symm h2]
  congr 1
  have s := card_pmE_split (G := G) (A := A) (u := u) (v := v) (v' := v') hu hv au au' hne hv'
  have s' := card_pmE_split (G := G) (A := A) (u := u) (v := v') (v' := v) hu hv' au' au hne.symm hv
  have m : ∑ x ∈ A.filter (fun x => G.Adj v x ∧ G.Adj v' x ∧ x ≠ u), (pm2 G A u v v' x).card =
      ∑ x ∈ A.filter (fun x => G.Adj v' x ∧ G.Adj v x ∧ x ≠ u), (pm2 G A u v' v x).card := by
    refine sum_congr (filter_congr fun x _ => and_left_comm) fun x hx => ?_
    obtain ⟨hxA, a', a, xu⟩ := mem_filter.1 hx
    exact le_antisymm (card_pm2_swap_le hv hv' au au' hne hxA xu a a')
      (card_pm2_swap_le hv' hv au' au hne.symm hxA xu a' a)
  rw [s, s', m]
  push_cast
  ring

theorem card_nbr_sub (hv : v ∈ A) (hv' : v' ∈ A) :
    ((diffN G A v v').card : ℝ) - (diffN G A v' v).card = (nbr G A v').card - (nbr G A v).card := by
  have key : ∀ a b : V, a ∈ A → (nbr G A b).card = (diffN G A a b).card +
      (A.filter fun x => G.Adj a x ∧ G.Adj b x).card + (if G.Adj b a then 1 else 0) := by
    intro a b ha
    have h1 := card_filter_add_card_filter_not (s := nbr G A b) (fun x => G.Adj a x)
    have h2 := card_filter_add_card_filter_not (s := (nbr G A b).filter fun x => ¬G.Adj a x) (fun x => x ≠ a)
    rw [filter_filter, filter_filter] at h2
    have e1 : (nbr G A b).filter (fun x => G.Adj a x) = A.filter fun x => G.Adj a x ∧ G.Adj b x := by
      unfold nbr; rw [filter_filter]; exact filter_congr fun x _ => and_comm
    have e2 : ((nbr G A b).filter fun x => ¬G.Adj a x ∧ ¬x ≠ a) = if G.Adj b a then {a} else ∅ := by
      ext x
      simp only [nbr, mem_filter, not_not]
      split_ifs with h
      · rw [mem_singleton]
        constructor
        · exact fun q => q.2.2
        · rintro rfl
          exact ⟨⟨ha, h⟩, G.irrefl, rfl⟩
      · simp only [notMem_empty, iff_false]
        rintro ⟨⟨-, q⟩, -, rfl⟩
        exact h q
    have e3 : ((if G.Adj b a then {a} else ∅ : Finset V)).card = if G.Adj b a then 1 else 0 := by
      split_ifs <;> simp
    rw [e1] at h1
    rw [e2, e3] at h2
    unfold diffN
    omega
  have k1 := key v v' hv
  have k2 := key v' v hv'
  have s : (A.filter fun x => G.Adj v x ∧ G.Adj v' x) = A.filter fun x => G.Adj v' x ∧ G.Adj v x :=
    filter_congr fun x _ => and_comm
  have t : (if G.Adj v' v then 1 else 0 : ℕ) = if G.Adj v v' then 1 else 0 :=
    if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
  rw [s, t] at k1
  rw [k1, k2]
  push_cast
  ring

/-! ## The fine estimate -/

set_option maxHeartbeats 1600000 in
private theorem induction_step {N d r : ℕ} (hN : 1000000 ≤ N) (hdN : 1000 * d ≤ N) (hr : 200 * r ≤ N) :
    ∀ (k m : ℕ) (A : Finset V) (D0 : ℝ), 200 * (m + k) ≤ N → Even A.card → N ≤ 2 * A.card + 4 * m →
      (∀ a ∈ A, (miss G A a).card ≤ d) → (∀ a ∈ A, |((nbr G A a).card : ℝ) - D0| ≤ r + 2 * m) →
      ∀ u ∈ A, ∀ v ∈ nbr G A u,
        |D0 * prE G A u v - 1| ≤ 80 * (r + m + 1) / N + (1 / 2) * (1 / 100) ^ k := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro m A D0 hm hev hA hd hdeg u hu v hv
    obtain ⟨hvA, auv⟩ := mem_filter.1 hv
    have hNr : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hdr : 1000 * (d : ℝ) ≤ N := by exact_mod_cast hdN
    have hrr : 200 * (r : ℝ) ≤ N := by exact_mod_cast hr
    have hmr : 200 * (m : ℝ) ≤ N := by exact_mod_cast (show 200 * m ≤ N by omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hAr : (N : ℝ) ≤ 2 * A.card + 4 * m := by exact_mod_cast hA
    have h25 : 2 * N ≤ 5 * A.card := by omega
    have crude : ∀ x ∈ nbr G A u, prE G A u x ≤ 5 / N := fun x hx =>
      prE_le (by omega) hdN h25 hu (mem_filter.1 hx).1 hd
    have sub : ∀ x ∈ nbr G A u, (A \ {u, x}).card + 2 = A.card := by
      intro x hx
      obtain ⟨hxA, ax⟩ := mem_filter.1 hx
      have s : {u, x} ⊆ A := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hu
        · rw [mem_singleton] at hz; exact hz ▸ hxA
      have := card_sdiff_add_card_eq_card s
      rwa [card_pair ax.ne] at this
    have evsub : ∀ x ∈ nbr G A u, Even (A \ {u, x}).card := by
      intro x hx
      have := sub x hx
      obtain ⟨p, hp⟩ := hev
      exact ⟨p - 1, by omega⟩
    have dsub : ∀ x, ∀ a ∈ A \ {u, x}, (miss G (A \ {u, x}) a).card ≤ d := by
      intro x a ha
      refine le_trans (card_le_card ?_) (hd a (mem_sdiff.1 ha).1)
      exact filter_subset_filter _ sdiff_subset
    have exsub : ∀ x ∈ nbr G A u, (pm G (A \ {u, x})).Nonempty := by
      intro x hx
      have := sub x hx
      exact pm_nonempty (evsub x hx) (dsub x) (by omega)
    have dN : (d : ℝ) * (5 / N) ≤ 5 / 1000 := by
      rw [mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]; nlinarith
    -- the sums `s` of the identity are small
    have small : ∀ a ∈ nbr G A u, ∀ b ∈ nbr G A u,
        0 ≤ ∑ x ∈ diffN G A a b, prE G (A \ {u, a}) b x ∧
          ∑ x ∈ diffN G A a b, prE G (A \ {u, a}) b x ≤ 5 / 1000 := by
      intro a ha b hb
      refine ⟨sum_nonneg fun _ _ => prE_nonneg, ?_⟩
      by_cases hab : a = b
      · have : diffN G A a b = ∅ := by
          subst hab
          exact filter_eq_empty_iff.2 fun x hx h => h.1 (mem_filter.1 hx).2
        rw [this, sum_empty]; norm_num
      have card_le : (diffN G A a b).card ≤ d := by
        refine le_trans (card_le_card fun x hx => ?_) (hd a (mem_filter.1 ha).1)
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h3, h2⟩
      have each : ∀ x ∈ diffN G A a b, prE G (A \ {u, a}) b x ≤ 5 / N := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        obtain ⟨hxA, bx⟩ := mem_filter.1 h1
        have bu : b ≠ u := (mem_filter.1 hb).2.ne'
        have xu : x ≠ u := fun e => h2 (e ▸ (mem_filter.1 ha).2.symm)
        have := sub a ha
        refine prE_le (by omega) hdN (by omega) ?_ ?_ (dsub a)
        · exact mem_sdiff.2 ⟨(mem_filter.1 hb).1, by simp [bu, Ne.symm hab]⟩
        · exact mem_sdiff.2 ⟨hxA, by simp [xu, h3]⟩
      refine le_trans (sum_le_card_nsmul _ _ _ each) (le_trans ?_ dN)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le) (by positivity)
    have ident : ∀ b ∈ nbr G A u, b ≠ v →
        prE G A u v * (1 - ∑ x ∈ diffN G A v b, prE G (A \ {u, v}) b x) =
          prE G A u b * (1 - ∑ x ∈ diffN G A b v, prE G (A \ {u, b}) v x) := by
      intro b hb hbv
      obtain ⟨hbA, aub⟩ := mem_filter.1 hb
      exact prE_identity hu hvA hbA auv aub hbv.symm (exsub v hv) (exsub b hb)
    have pex : (pm G A).Nonempty := pm_nonempty hev hd (by omega)
    have hsum := sum_prE (G := G) hu pex
    have p0 : 0 ≤ prE G A u v := prE_nonneg
    have p5 := crude v hv
    set p := prE G A u v with hp
    set D := ((nbr G A u).card : ℝ) with hD
    have hdD := abs_le.1 (hdeg u hu)
    have hDlow : (48 / 100) * (N : ℝ) ≤ D := by
      have c := nbr_card_add_miss (G := G) hu
      have := hd u hu
      have : A.card ≤ (nbr G A u).card + d + 1 := by omega
      have : (A.card : ℝ) ≤ D + d + 1 := by rw [hD]; exact_mod_cast this
      linarith
    -- `β` bounds the relative differences between the probabilities of the edges at `u`
    have total : ∀ β : ℝ, 0 ≤ β → (∀ b ∈ nbr G A u, |prE G A u b - p| ≤ p * β) → |D * p - 1| ≤ D * p * β := by
      intro β _ h
      have e : D * p - 1 = ∑ b ∈ nbr G A u, (p - prE G A u b) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (p * β) fun b hb => ?_).trans (le_of_eq ?_)
      · rw [abs_sub_comm]; exact h b hb
      · rw [nsmul_eq_mul, ← hD]; ring
    have ratio : ∀ b ∈ nbr G A u, b ≠ v → ∀ s s' : ℝ,
        s' = ∑ x ∈ diffN G A v b, prE G (A \ {u, v}) b x →
        s = ∑ x ∈ diffN G A b v, prE G (A \ {u, b}) v x → |prE G A u b - p| ≤ p * (1006 / 1000 * |s' - s|) := by
      intro b hb hbv s s' es' es
      have h := ident b hb hbv
      rw [← es, ← es'] at h
      have hs := small b hb v hv
      rw [← es] at hs
      have pos : 0 < 1 - s := by linarith [hs.2]
      have e : (prE G A u b - p) * (1 - s) = p * (s - s') := by linear_combination -h
      have : |prE G A u b - p| * (1 - s) = p * |s' - s| := by
        rw [← abs_of_pos pos, ← abs_mul, e, abs_mul, abs_of_nonneg p0, abs_sub_comm]
      have a0 := abs_nonneg (prE G A u b - p)
      have a1 := abs_nonneg (s' - s)
      have : |prE G A u b - p| * (995 / 1000) ≤ p * |s' - s| :=
        this ▸ mul_le_mul_of_nonneg_left (by linarith [hs.2]) a0
      nlinarith [mul_nonneg p0 a1]
    have zero : prE G A u v - p = 0 := by rw [hp, sub_self]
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
    have pD : |D0 * p - 1| ≤ |D * p - 1| + p * (r + 2 * m) := by
      have e : D0 * p - 1 = (D * p - 1) + p * (D0 - D) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg p0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hdeg u hu) p0
    have pr : p * (r + 2 * m) ≤ 5 * (r + 2 * m) / N := by
      refine (mul_le_mul_of_nonneg_right p5 (by positivity)).trans (le_of_eq (by ring))
  case zero =>
    have a : |D * p - 1| ≤ 3 / 100 := base.trans (by linarith)
    have b : p * (r + 2 * m) ≤ 1 / 10 := pr.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)
    have c : (0 : ℝ) ≤ 80 * (r + m + 1) / N := by positivity
    rw [pow_zero]; linarith
  case succ =>
    set E := 80 * ((r : ℝ) + (m + 1 : ℕ) + 1) / N + (1 / 2) * (1 / 100) ^ k with hE
    have hpow : (0 : ℝ) ≤ (1 / 100) ^ k := by positivity
    have hpow1 : ((1 : ℝ) / 100) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have E0 : 0 ≤ E := by positivity
    have hD02 : (46 / 100) * (N : ℝ) ≤ D0 - 2 := by linarith [hdD.2]
    have D02 : 0 < D0 - 2 := by linarith
    have est : ∀ a ∈ nbr G A u, ∀ b ∈ nbr G A u, a ≠ b →
        |(∑ x ∈ diffN G A a b, prE G (A \ {u, a}) b x) * (D0 - 2) - (diffN G A a b).card| ≤ d * E := by
      intro a ha b hb hab
      obtain ⟨haA, aua⟩ := mem_filter.1 ha
      obtain ⟨hbA, aub⟩ := mem_filter.1 hb
      have card_le : (diffN G A a b).card ≤ d := by
        refine le_trans (card_le_card fun x hx => ?_) (hd a haA)
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h3, h2⟩
      have hdeg' : ∀ z ∈ A \ {u, a}, |((nbr G (A \ {u, a}) z).card : ℝ) - (D0 - 2)| ≤ r + 2 * (m + 1 : ℕ) := by
        intro z hz
        have h0 := abs_le.1 (hdeg z (mem_sdiff.1 hz).1)
        have le1 : (nbr G (A \ {u, a}) z).card ≤ (nbr G A z).card :=
          card_le_card (filter_subset_filter _ sdiff_subset)
        have le2 : (nbr G A z).card ≤ (nbr G (A \ {u, a}) z).card + 2 := by
          have : nbr G A z ⊆ nbr G (A \ {u, a}) z ∪ {u, a} := by
            intro t ht
            obtain ⟨htA, azt⟩ := mem_filter.1 ht
            rw [mem_union]
            by_cases h : t ∈ ({u, a} : Finset V)
            · exact Or.inr h
            · exact Or.inl (mem_filter.2 ⟨mem_sdiff.2 ⟨htA, h⟩, azt⟩)
          refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
          rw [card_pair aua.ne]
        have c1 : ((nbr G (A \ {u, a}) z).card : ℝ) ≤ (nbr G A z).card := by exact_mod_cast le1
        have c2 : ((nbr G A z).card : ℝ) ≤ (nbr G (A \ {u, a}) z).card + 2 := by exact_mod_cast le2
        rw [abs_le]; push_cast; constructor <;> linarith [h0.1, h0.2]
      have each : ∀ x ∈ diffN G A a b, |prE G (A \ {u, a}) b x * (D0 - 2) - 1| ≤ E := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        obtain ⟨hxA, bx⟩ := mem_filter.1 h1
        have bu : b ≠ u := aub.ne'
        have xu : x ≠ u := fun e => h2 (e ▸ aua.symm)
        have bm : b ∈ A \ {u, a} := mem_sdiff.2 ⟨hbA, by simp [bu, Ne.symm hab]⟩
        have xm : x ∈ nbr G (A \ {u, a}) b := mem_filter.2 ⟨mem_sdiff.2 ⟨hxA, by simp [xu, h3]⟩, bx⟩
        have card' := sub a ha
        have := ih (m + 1) (A \ {u, a}) (D0 - 2) (by omega) (evsub a ha) (by omega) (dsub a) hdeg' b bm x xm
        rw [mul_comm]; exact this
      have e : (∑ x ∈ diffN G A a b, prE G (A \ {u, a}) b x) * (D0 - 2) - (diffN G A a b).card =
          ∑ x ∈ diffN G A a b, (prE G (A \ {u, a}) b x * (D0 - 2) - 1) := by
        rw [sum_sub_distrib, sum_mul, sum_const, nsmul_eq_mul, mul_one]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le) E0
    set X := (2 * (r : ℝ) + 4 * m + 2 * (d * E)) / (D0 - 2) with hX
    have X0 : 0 ≤ X := div_nonneg (by positivity) D02.le
    have diffs : ∀ b ∈ nbr G A u, b ≠ v → |prE G A u b - p| ≤ p * (1006 / 1000 * X) := by
      intro b hb hbv
      refine (ratio b hb hbv _ _ rfl rfl).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) p0
      rw [hX, le_div_iff₀ D02]
      have e1 := abs_le.1 (est v hv b hb (Ne.symm hbv))
      have e2 := abs_le.1 (est b hb v hv hbv)
      have c := card_nbr_sub (G := G) (A := A) (v := v) (v' := b) hvA (mem_filter.1 hb).1
      have g1 := abs_le.1 (hdeg b (mem_filter.1 hb).1)
      have g2 := abs_le.1 (hdeg v hvA)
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
    have XN : X * N ≤ 44 / 10 * r + 88 / 10 * m + 5 / 1000 * (E * N) := by
      have h1 : X * ((46 / 100) * N) ≤ 2 * r + 4 * m + 2 * (d * E) := by
        have := mul_le_mul_of_nonneg_left hD02 X0
        refine this.trans (le_of_eq ?_)
        rw [hX, div_mul_cancel₀ _ D02.ne']
      have h2 := mul_le_mul_of_nonneg_right hdr E0
      nlinarith
    have EN : E * N = 80 * (r + m + 2) + (1 / 2) * (1 / 100) ^ k * N := by
      rw [hE]; push_cast; field_simp; ring
    have goal : (|D0 * p - 1|) * N ≤ 80 * (r + m + 1) + (1 / 2) * (1 / 100) ^ (k + 1) * N := by
      have h1 := mul_le_mul_of_nonneg_right (pD.trans (add_le_add mb pr)) hN0.le
      rw [add_mul, div_mul_cancel₀ _ hN0.ne'] at h1
      rw [EN] at XN
      have h2 : 0 ≤ (1 / 100 : ℝ) ^ k * N := mul_nonneg hpow hN0.le
      rw [pow_succ]
      nlinarith
    rw [div_add' _ _ _ hN0.ne', le_div_iff₀ hN0]
    exact goal

/-- **Lemma 1.** In a host on `|A| ∈ [N/2, N]` vertices (`|A|` even) where every vertex has at most `d ≤ N/1000`
non-neighbours and degree within `r ≤ N/200` of `D0`, every edge has probability `(1 + O((r+1)/N)) / D0`. -/
theorem abs_mul_prE_sub_one_le {N d r : ℕ} (hN : 1000000 ≤ N) (hdN : 1000 * d ≤ N) (hr : 200 * r ≤ N) {D0 : ℝ}
    (hev : Even A.card) (hA : N ≤ 2 * A.card) (hd : ∀ a ∈ A, (miss G A a).card ≤ d)
    (hdeg : ∀ a ∈ A, |((nbr G A a).card : ℝ) - D0| ≤ r) (hu : u ∈ A) (hv : v ∈ nbr G A u) :
    |D0 * prE G A u v - 1| ≤ 81 * (r + 1) / N := by
  have hNr : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set k := ⌈Real.log N⌉₊ with hk
  have hk200 : 200 * k ≤ N := by
    have l : Real.log N ≤ 2 * Real.sqrt N := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN0)
      rw [Real.log_sqrt hN0.le] at h
      linarith
    have s : 1000 ≤ Real.sqrt N := by
      rw [show (1000 : ℝ) = Real.sqrt 1000000 by
        rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hNr
    have ss := Real.mul_self_sqrt hN0.le
    have c := Nat.ceil_lt_add_one (Real.log_nonneg (show (1 : ℝ) ≤ N by linarith))
    have : (200 : ℝ) * k ≤ N := by
      rw [← hk] at c
      nlinarith
    exact_mod_cast this
  have h := induction_step (G := G) hN hdN hr k 0 A D0 (by omega) hev (by omega) hd
    (by simpa using hdeg) u hu v hv
  have small : ((1 : ℝ) / 100) ^ k ≤ 1 / N := by
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le hN0 ?_
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hN0).symm
      _ ≤ Real.exp k := Real.exp_le_exp.2 (hk ▸ Nat.le_ceil _)
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 100 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) k
  refine h.trans ?_
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have e : 81 * ((r : ℝ) + 1) / N = 80 * (r + (0 : ℕ) + 1) / N + (r + 1) / N := by push_cast; ring
  rw [e]
  refine add_le_add le_rfl ?_
  calc (1 / 2) * ((1 : ℝ) / 100) ^ k ≤ 1 * (1 / N) := mul_le_mul (by norm_num) small (by positivity) (by norm_num)
    _ ≤ (r + 1) / N := by rw [one_mul]; exact div_le_div_of_nonneg_right (by linarith) hN0.le

end Schedules
