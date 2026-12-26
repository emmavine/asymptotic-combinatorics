module

public import Intercalates.Host

/-!
# Perfect matchings between a set `A` of columns and a set `B` of symbols

`pms G A B` is the set of the permutations which send `A` onto `B` along edges of `G`. Each perfect matching between
`A` and `B` appears `(n - |A|)!` times, so averages of functions of `σ|_A` are averages over the matchings.
No representative is chosen, and the symmetry between columns and symbols is `σ ↦ σ⁻¹`.
-/

@[expose] public section


namespace Discrepancy

open Finset Equiv

variable {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]

def pms (A B : Finset (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => A.map σ.toEmbedding = B ∧ ∀ c ∈ A, G c (σ c)

/-- Every vertex has at most `d` non-neighbours. -/
structure Deg (d : ℕ) : Prop where
  col : ∀ c, (univ.filter fun s => ¬G c s).card ≤ d
  sym : ∀ s, (univ.filter fun c => ¬G c s).card ≤ d

/-- Average over the matchings. -/
noncomputable def av (A B : Finset (Fin n)) (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ ∈ pms G A B, f σ) / (pms G A B).card

variable {G} {A B : Finset (Fin n)} {σ : Perm (Fin n)} {a b : Fin n} {d : ℕ}

theorem mem_pms : σ ∈ pms G A B ↔ A.map σ.toEmbedding = B ∧ ∀ c ∈ A, G c (σ c) := by simp [pms]

theorem apply_mem (h : σ ∈ pms G A B) {c : Fin n} (hc : c ∈ A) : σ c ∈ B := by
  rw [← (mem_pms.1 h).1]; exact mem_map.2 ⟨c, hc, rfl⟩

theorem symm_mem (h : σ ∈ pms G A B) {s : Fin n} (hs : s ∈ B) : σ.symm s ∈ A := by
  rw [← (mem_pms.1 h).1] at hs
  obtain ⟨c, hc, e⟩ := mem_map.1 hs
  rw [← e]; simpa using hc

theorem pms_of {τ : Perm (Fin n)} (h : ∀ c ∈ A, τ c ∈ B) (card : A.card = B.card) (g : ∀ c ∈ A, G c (τ c)) :
    τ ∈ pms G A B := by
  refine mem_pms.2 ⟨eq_of_subset_of_card_le (fun s hs => ?_) (by rw [card_map, card]), g⟩
  obtain ⟨c, hc, rfl⟩ := mem_map.1 hs
  exact h c hc

theorem card_eq_of_mem (h : σ ∈ pms G A B) : A.card = B.card := by
  rw [← (mem_pms.1 h).1, card_map]

theorem nonempty_pms (D : Deg G d) (card : A.card = B.card) (big : 2 * d < A.card) : (pms G A B).Nonempty := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Perm (Fin n), A.map ρ.toEmbedding = B := by
    set e : A ≃ B := equivOfCardEq card with he
    refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun s hs => ?_) (by rw [card_map, card])⟩
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hs
    rw [Equiv.coe_toEmbedding, extendSubtype_apply_of_mem e c hc]
    exact (e ⟨c, hc⟩).2
  have s : Intercalates.syms A ρ = B := hρ
  obtain ⟨τ, hτ⟩ := Intercalates.pm_nonempty (G := G) (A := A) (ρ := ρ) (d := d)
    (fun c _ => (card_le_card (by
      intro x hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)).trans (D.col c))
    (fun x _ => (card_le_card (by
      intro c hc
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2⟩)).trans (D.sym x)) big
  refine ⟨τ, pms_of (fun c hc => s ▸ Intercalates.pm_apply_mem hτ hc) card (Intercalates.mem_pm.1 hτ).2⟩

/-- The matchings which contain the edge `ab`. -/
def fib (G : Fin n → Fin n → Prop) [DecidableRel G] (A B : Finset (Fin n)) (a b : Fin n) : Finset (Perm (Fin n)) :=
  (pms G A B).filter fun σ => σ a = b

theorem sum_col (ha : a ∈ A) (f : Perm (Fin n) → ℝ) :
    ∑ σ ∈ pms G A B, f σ = ∑ b ∈ B.filter (G a), ∑ σ ∈ fib G A B a b, f σ := by
  unfold fib
  rw [sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) => σ a) (t := B.filter (G a))]
  intro σ hσ
  exact mem_filter.2 ⟨apply_mem hσ ha, (mem_pms.1 hσ).2 a ha⟩

theorem sum_sym (hb : b ∈ B) (f : Perm (Fin n) → ℝ) :
    ∑ σ ∈ pms G A B, f σ = ∑ a ∈ A.filter (fun a => G a b), ∑ σ ∈ fib G A B a b, f σ := by
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) => σ.symm b) (t := A.filter fun a => G a b)]
  · refine sum_congr rfl fun a _ => sum_congr ?_ fun _ _ => rfl
    exact filter_congr fun σ _ => by rw [symm_apply_eq, eq_comm]
  intro σ hσ
  have m := symm_mem hσ hb
  refine mem_filter.2 ⟨m, ?_⟩
  have := (mem_pms.1 hσ).2 _ m
  rwa [apply_symm_apply] at this

/-- The matchings which contain `ab` are the matchings of the graph without `a` and `b`, up to a constant factor. -/
theorem sum_erase (ha : a ∈ A) (hb : b ∈ B) (card : A.card = B.card) (g : G a b) (f : Perm (Fin n) → ℝ)
    (hf : ∀ σ τ : Perm (Fin n), (∀ c ∈ A.erase a, σ c = τ c) → f σ = f τ) :
    ∑ σ ∈ pms G (A.erase a) (B.erase b), f σ = ((univ \ B.erase b).card : ℝ) * ∑ σ ∈ fib G A B a b, f σ := by
  have cardE : (A.erase a).card = (B.erase b).card := by
    rw [card_erase_of_mem ha, card_erase_of_mem hb, card]
  have out : ∀ σ ∈ pms G (A.erase a) (B.erase b), σ a ∉ B.erase b := by
    intro σ hσ h
    have := symm_mem hσ h
    rw [symm_apply_apply] at this
    exact (mem_erase.1 this).1 rfl
  have bn : b ∉ B.erase b := fun h => (mem_erase.1 h).1 rfl
  have fwd : ∀ σ ∈ pms G (A.erase a) (B.erase b), ∀ c ∈ A.erase a, (swap (σ a) b * σ) c = σ c := by
    intro σ hσ c hc
    have m := apply_mem hσ hc
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => out σ hσ (by rw [e] at m; exact m)) (fun e => bn (by rw [e] at m; exact m))]
  have bwd : ∀ σ ∈ fib G A B a b, ∀ s ∉ B.erase b, ∀ c ∈ A.erase a, (swap s b * σ) c = σ c := by
    intro σ hσ s hs c hc
    obtain ⟨hσ, hab⟩ := mem_filter.1 hσ
    have m : σ c ∈ B.erase b := mem_erase.2 ⟨fun e => (mem_erase.1 hc).1 (σ.injective (e.trans hab.symm)),
      apply_mem hσ (mem_erase.1 hc).2⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => hs (by rw [e] at m; exact m)) (fun e => bn (by rw [e] at m; exact m))]
  have key : ∑ σ ∈ pms G (A.erase a) (B.erase b), f σ =
      ∑ p ∈ (univ \ B.erase b) ×ˢ fib G A B a b, f p.2 := by
    refine sum_bij' (fun σ _ => (σ a, swap (σ a) b * σ)) (fun p _ => swap p.1 b * p.2) (fun σ hσ => ?_)
      (fun p hp => ?_) (fun σ _ => ?_) (fun p hp => ?_) (fun σ hσ => ?_)
    · refine mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, out σ hσ⟩, mem_filter.2 ⟨?_, ?_⟩⟩
      · refine pms_of (fun c hc => ?_) card (fun c hc => ?_)
        · by_cases ca : c = a
          · rw [ca, Perm.mul_apply, swap_apply_left]; exact hb
          · have m := mem_erase.2 ⟨ca, hc⟩
            rw [fwd σ hσ c m]; exact (mem_erase.1 (apply_mem hσ m)).2
        · by_cases ca : c = a
          · rw [ca, Perm.mul_apply, swap_apply_left]; exact g
          · have m := mem_erase.2 ⟨ca, hc⟩
            rw [fwd σ hσ c m]; exact (mem_pms.1 hσ).2 c m
      · rw [Perm.mul_apply, swap_apply_left]
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hs := (mem_sdiff.1 h1).2
      obtain ⟨h3, hab⟩ := mem_filter.1 h2
      refine pms_of (fun c hc => ?_) cardE (fun c hc => ?_)
      · rw [bwd p.2 h2 p.1 hs c hc]
        exact mem_erase.2 ⟨fun e => (mem_erase.1 hc).1 (p.2.injective (e.trans hab.symm)),
          apply_mem h3 (mem_erase.1 hc).2⟩
      · rw [bwd p.2 h2 p.1 hs c hc]; exact (mem_pms.1 h3).2 c (mem_erase.1 hc).2
    · ext c; simp
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hab := (mem_filter.1 h2).2
      have e : (swap p.1 b * p.2) a = p.1 := by rw [Perm.mul_apply, hab, swap_apply_right]
      refine Prod.ext e ?_
      change swap ((swap p.1 b * p.2) a) b * (swap p.1 b * p.2) = p.2
      rw [e, swap_mul_self_mul]
    · exact hf _ _ fun c hc => (fwd σ hσ c hc).symm
  rw [key, sum_product]
  dsimp only
  rw [sum_const, nsmul_eq_mul]

theorem factor_pos (hb : b ∈ B) : (0 : ℝ) < ((univ \ B.erase b).card : ℝ) := by
  have : b ∈ univ \ B.erase b := mem_sdiff.2 ⟨mem_univ _, fun h => (mem_erase.1 h).1 rfl⟩
  exact_mod_cast card_pos.2 ⟨b, this⟩

theorem card_erase_pms (ha : a ∈ A) (hb : b ∈ B) (card : A.card = B.card) (g : G a b) :
    ((pms G (A.erase a) (B.erase b)).card : ℝ) = ((univ \ B.erase b).card : ℝ) * (fib G A B a b).card := by
  have := sum_erase ha hb card g (fun _ => 1) (fun _ _ _ => rfl)
  simpa using this

/-- **Lemma 1 (i).** The switching. -/
theorem card_fib_mul (D : Deg G d) (ha : a ∈ A) (hb : b ∈ B) (g : G a b) :
    (fib G A B a b).card * (A.card - 1 - 2 * d) ≤ (pms G A B).card := by
  classical
  set X : Perm (Fin n) → Finset (Fin n) := fun σ => A.filter fun x => x ≠ a ∧ G a (σ x) ∧ G x b with hX
  have big : ∀ σ ∈ fib G A B a b, A.card - 1 - 2 * d ≤ (X σ).card := by
    intro σ _
    have sub : A ⊆ X σ ∪ ({a} ∪ (univ.filter fun s => ¬G a s).image σ.symm ∪ univ.filter fun c => ¬G c b) := by
      intro x hx
      simp only [mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and, hX]
      by_cases h1 : x = a
      · exact Or.inr (Or.inl (Or.inl h1))
      by_cases h2 : G a (σ x)
      swap
      · exact Or.inr (Or.inl (Or.inr ⟨σ x, h2, σ.symm_apply_apply x⟩))
      by_cases h3 : G x b
      · exact Or.inl ⟨hx, h1, h2, h3⟩
      · exact Or.inr (Or.inr h3)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have c2 := card_union_le ({a} ∪ (univ.filter fun s => ¬G a s).image σ.symm) (univ.filter fun c => ¬G c b)
    have c3 := card_union_le {a} ((univ.filter fun s => ¬G a s).image σ.symm)
    have c4 := (card_image_le (s := univ.filter fun s => ¬G a s) (f := σ.symm)).trans (D.col a)
    have c5 := D.sym b
    rw [card_singleton] at c3
    omega
  have inj : ((fib G A B a b).sigma X).card ≤ (pms G A B).card := by
    refine card_le_card_of_injOn (fun p => p.1 * swap a p.2) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      obtain ⟨hσ, hab⟩ := mem_filter.1 h1
      obtain ⟨hx, ne, ga, gb⟩ := mem_filter.1 h2
      have val : ∀ c, (p.1 * swap a p.2) c = p.1 (swap a p.2 c) := fun c => rfl
      have mem : ∀ c ∈ A, swap a p.2 c ∈ A := fun c hc => by
        rw [swap_apply_def]; split_ifs <;> assumption
      refine pms_of (fun c hc => ?_) (card_eq_of_mem hσ) (fun c hc => ?_)
      · rw [val]; exact apply_mem hσ (mem c hc)
      · rw [val]
        by_cases ca : c = a
        · rw [ca, swap_apply_left]; exact ga
        by_cases cx : c = p.2
        · rw [cx, swap_apply_right, hab]; exact gb
        rw [swap_apply_of_ne_of_ne ca cx]; exact (mem_pms.1 hσ).2 c hc
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      have key : ∀ σ x, σ a = b → (σ * swap a x) x = b := fun σ x h => by
        rw [Perm.mul_apply, swap_apply_right, h]
      have hp' := (mem_filter.1 (mem_sigma.1 hp).1).2
      have hq' := (mem_filter.1 (mem_sigma.1 hq).1).2
      have x : p2 = q2 := by
        refine (p1 * swap a p2).injective ?_
        rw [key p1 p2 hp']
        have : (p1 * swap a p2) q2 = (q1 * swap a q2) q2 := by
          have e' : p1 * swap a p2 = q1 * swap a q2 := e
          rw [e']
        rw [this, key q1 q2 hq']
      subst x
      have : p1 = q1 := mul_right_cancel e
      rw [this]
  rw [card_sigma] at inj
  refine le_trans ?_ inj
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum big

theorem card_fib_le (D : Deg G d) (ha : a ∈ A) (hb : b ∈ B) (g : G a b) (hn : 100 ≤ n) (hd : 1000 * d ≤ n)
    (size : n ≤ 3 * A.card) : ((fib G A B a b).card : ℝ) ≤ 4 / n * (pms G A B).card := by
  have c := card_fib_mul (A := A) (B := B) D ha hb g
  have q : n ≤ 4 * (A.card - 1 - 2 * d) := by omega
  have h : (fib G A B a b).card * n ≤ 4 * (pms G A B).card :=
    calc (fib G A B a b).card * n ≤ (fib G A B a b).card * (4 * (A.card - 1 - 2 * d)) := Nat.mul_le_mul_left _ q
      _ = 4 * ((fib G A B a b).card * (A.card - 1 - 2 * d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ c
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : ((fib G A B a b).card : ℝ) * n ≤ 4 * (pms G A B).card := by exact_mod_cast h
  rw [div_mul_eq_mul_div, le_div_iff₀ n0]
  exact h'

/-- Exchanging columns and symbols. -/
theorem av_swap (f : Perm (Fin n) → ℝ) : av G A B f = av (fun s c => G c s) B A (fun σ => f σ.symm) := by
  have mem : ∀ (H : Fin n → Fin n → Prop) [DecidableRel H] (X Y : Finset (Fin n)) (σ : Perm (Fin n)),
      σ ∈ pms H X Y → σ.symm ∈ pms (fun s c => H c s) Y X := by
    intro H _ X Y σ hσ
    refine pms_of (fun c hc => symm_mem hσ hc) (card_eq_of_mem hσ).symm (fun s hs => ?_)
    have := (mem_pms.1 hσ).2 _ (symm_mem hσ hs)
    rwa [apply_symm_apply] at this
  have s : ∑ σ ∈ pms G A B, f σ = ∑ σ ∈ pms (fun s c => G c s) B A, f σ.symm :=
    sum_bij' (fun σ _ => σ.symm) (fun σ _ => σ.symm) (fun σ h => mem G A B σ h)
      (fun σ h => mem (fun s c => G c s) B A σ h) (fun σ _ => symm_symm σ) (fun σ _ => symm_symm σ)
      (fun σ _ => by rw [symm_symm])
  have c : (pms G A B).card = (pms (fun s c => G c s) B A).card :=
    card_bij' (fun σ _ => σ.symm) (fun σ _ => σ.symm) (fun σ h => mem G A B σ h)
      (fun σ h => mem (fun s c => G c s) B A σ h) (fun σ _ => symm_symm σ) (fun σ _ => symm_symm σ)
  unfold av
  rw [s, c]

theorem Deg.swap (D : Deg G d) : Deg (fun s c => G c s) d := ⟨D.sym, D.col⟩

end Discrepancy
