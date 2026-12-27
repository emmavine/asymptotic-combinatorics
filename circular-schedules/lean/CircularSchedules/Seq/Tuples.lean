module

public import CircularSchedules.Seq.Ratio
public import CircularSchedules.Steps
public import Schedules.Process

/-!
# `K` given rounds of the sequential construction
-/

@[expose] public section

namespace CircularSchedules.Seq
open Finset Equiv Schedules Sequential
open scoped Classical

noncomputable section

variable {N n m : ℕ}

/-- The matchings disjoint from all the rounds of `σ`. -/
def nxt (σ : Fin m → Perm (Fin N)) : Finset (Perm (Fin N)) := univ.filter fun a => IsMatching a ∧ ∀ i v, a v ≠ σ i v

lemma mem_nxt {σ : Fin m → Perm (Fin N)} {a : Perm (Fin N)} : a ∈ nxt σ ↔ IsMatching a ∧ ∀ i v, a v ≠ σ i v := by simp [nxt]

lemma sched_ofFn {σ : Fin m → Perm (Fin N)} (h : IsSchedule σ) : Sched (List.ofFn σ) := by
  refine ⟨fun a ha => ?_, List.pairwise_ofFn.2 fun i j hij => h.2 i j hij.ne⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
  exact h.1 i

lemma host_adj {σ : Fin m → Perm (Fin N)} (h : IsSchedule σ) {a b : Fin N} :
    (hostGraph (List.ofFn σ)).Adj a b ↔ a ≠ b ∧ ∀ i, σ i a ≠ b := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => (h2 _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)).1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a' ha => ?_⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact ⟨h2 i, fun e => h2 i (by rw [← e, (h.1 i).2])⟩

lemma nxt_eq {σ : Fin m → Perm (Fin N)} (h : IsSchedule σ) : nxt σ = pm (hostGraph (List.ofFn σ)) univ := by
  ext a
  rw [mem_nxt, mem_pm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, fun v hv => absurd (mem_univ v) hv, fun v _ => (host_adj h).2 ⟨(h1 v).symm, fun i e => h3 i v e.symm⟩⟩
  · rintro ⟨h1, -, h3⟩
    exact ⟨⟨fun v => ((host_adj h).1 (h3 v (mem_univ _))).1.symm, h1⟩,
      fun i v e => ((host_adj h).1 (h3 v (mem_univ _))).2 i e.symm⟩

/-- Adding a round. -/
lemma sched_snoc' {σ : Fin m → Perm (Fin N)} {a : Perm (Fin N)} :
    IsSchedule (Fin.snoc (α := fun _ => Perm (Fin N)) σ a) ↔ IsSchedule σ ∧ a ∈ nxt σ := by
  rw [mem_nxt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => by simpa using h1 i.castSucc, fun i j hij v => ?_⟩, by simpa using h1 (Fin.last m), fun i v => ?_⟩
    · simpa using h2 i.castSucc j.castSucc (fun q => hij (Fin.castSucc_injective m q)) v
    · simpa using h2 (Fin.last m) i.castSucc (Fin.castSucc_lt_last i).ne' v
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => ?_, fun i j hij v => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h3
      · simpa using h1 i
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using h4 j v
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using (h4 i v).symm
        | cast j => simpa using h2 i j (fun q => hij (congrArg Fin.castSucc q)) v

/-- The expected number of choices for the round number `t`. -/
def zz (N t : ℕ) : ℝ := (nxt (N := N) (m := 0) Fin.elim0).card * ∏ s ∈ range t, gg N s

/-- The common error. -/
def xx (N l : ℕ) : ℝ := 40000 * (l + 1 : ℝ) / (N : ℝ) ^ 2

lemma sched_zero (σ : Fin 0 → Perm (Fin N)) : IsSchedule σ := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- **The number of choices depends on the past only through a factor close to one.** -/
theorem nxt_card {l : ℕ} (hn : N = 2 * n) (hl : 1000000 ≤ N) (hs : 1000 * (l + 1) ≤ N) (x1 : xx N l ≤ 1) :
    ∀ t ≤ l, ∀ σ : Fin t → Perm (Fin N), IsSchedule σ →
      zz N t * (1 - xx N l) ^ t ≤ (nxt σ).card ∧ ((nxt σ).card : ℝ) ≤ zz N t * (1 + xx N l) ^ t := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have x0 : 0 ≤ xx N l := by unfold xx; positivity
  intro t
  induction t with
  | zero =>
    intro _ σ _
    have : σ = Fin.elim0 := funext fun i => i.elim0
    subst this
    simp [zz]
  | succ t ih =>
    intro ht σ hσ
    obtain ⟨ρ, a, rfl⟩ : ∃ (ρ : Fin t → Perm (Fin N)) (a : Perm (Fin N)), σ = Fin.snoc (α := fun _ => Perm (Fin N)) ρ a :=
      ⟨Fin.init σ, σ (Fin.last t), (Fin.snoc_init_self σ).symm⟩
    obtain ⟨hρ, ha⟩ := sched_snoc'.1 hσ
    obtain ⟨lo, hi⟩ := ih (by omega) ρ hρ
    obtain ⟨a1, a2⟩ := mem_nxt.1 ha
    have hG : ∀ v, (hostGraph (List.ofFn ρ)).Adj v (a v) := fun v =>
      (host_adj hρ).2 ⟨(a1.1 v).symm, fun i e => a2 i v e.symm⟩
    have hd : ∀ x, (nbr (hostGraph (List.ofFn ρ)) univ x).card = N - 1 - t := fun x => by
      have h1 := nbr_card_add_miss (G := hostGraph (List.ofFn ρ)) (mem_univ x)
      have h2 : miss (hostGraph (List.ofFn ρ)) univ x = univ.image fun i => ρ i x := by
        ext y
        rw [miss, mem_filter, mem_image, host_adj hρ]
        constructor
        · rintro ⟨-, yx, h⟩
          push Not at h
          obtain ⟨i, hi⟩ := h yx.symm
          exact ⟨i, mem_univ _, hi⟩
        · rintro ⟨i, -, rfl⟩
          exact ⟨mem_univ _, (hρ.1 i).1 x, fun h => h.2 i rfl⟩
      rw [h2, card_image_of_injective, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h1
      · omega
      · intro i j e
        by_contra hij
        exact hρ.2 i j hij x e
    have R := ratio (G := hostGraph (List.ofFn ρ)) (σ₀ := a) hn (t := t) (j := N - 1 - t) (by omega) hd hl (by omega) a1 hG
    have e1 : pm (cut (hostGraph (List.ofFn ρ)) a univ) univ = nxt (Fin.snoc (α := fun _ => Perm (Fin N)) ρ a) := by
      rw [nxt_eq hσ]
      ext b
      rw [mem_pm, mem_pm]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun v _ => ?_
      rw [cut_adj a1 (by simp), host_adj hσ, host_adj hρ]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using h3
        · simpa using h2 i
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i => by simpa using h2 i.castSucc⟩, by simpa using h2 (Fin.last t)⟩
    rw [e1, ← nxt_eq hρ] at R
    have xt : 40000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 ≤ xx N l := by
      unfold xx
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (t : ℝ) ≤ l := by exact_mod_cast (by omega : t ≤ l)
      linarith
    have g0 : 0 < gg N t := gg_pos (by omega)
    have M0 : 0 ≤ gg N t * (nxt ρ).card := mul_nonneg g0.le (Nat.cast_nonneg _)
    obtain ⟨r1, r2⟩ := abs_le.1 (R.trans (mul_le_mul_of_nonneg_right xt M0))
    have zs : zz N (t + 1) = zz N t * gg N t := by unfold zz; rw [prod_range_succ, mul_assoc]
    rw [zs, pow_succ, pow_succ]
    constructor
    · calc _ = (zz N t * (1 - xx N l) ^ t) * (gg N t * (1 - xx N l)) := by ring
        _ ≤ (nxt ρ).card * (gg N t * (1 - xx N l)) := mul_le_mul_of_nonneg_right lo (mul_nonneg g0.le (by linarith))
        _ = gg N t * (nxt ρ).card - xx N l * (gg N t * (nxt ρ).card) := by ring
        _ ≤ _ := by linarith
    · calc _ ≤ gg N t * (nxt ρ).card + xx N l * (gg N t * (nxt ρ).card) := by linarith
        _ = (nxt ρ).card * (gg N t * (1 + xx N l)) := by ring
        _ ≤ (zz N t * (1 + xx N l) ^ t) * (gg N t * (1 + xx N l)) := mul_le_mul_of_nonneg_right hi (mul_nonneg g0.le (by linarith))
        _ = _ := by ring

/-- Schedules whose first rounds are given. -/
lemma ext_count {l : ℕ} (hn : N = 2 * n) (hl : 1000000 ≤ N) (hs : 1000 * (l + 1) ≤ N) (x1 : xx N l ≤ 1) {K : ℕ}
    (τ : Fin K → Perm (Fin N)) : ∀ r, K + r ≤ l →
    (((tuples N (K + r)).filter fun σ => ∀ i : Fin K, σ (Fin.castAdd r i) = τ i).card : ℝ) ≤
      ∏ i ∈ range r, (zz N (K + i) * (1 + xx N l) ^ l) := by
  have x0 : 0 ≤ xx N l := by unfold xx; positivity
  have z0 : ∀ t, t + 3 ≤ N → 0 ≤ zz N t := fun t ht =>
    mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun s hs => (gg_pos (by have := mem_range.1 hs; omega)).le)
  intro r
  induction r with
  | zero =>
    intro _
    rw [prod_range_zero]
    refine Nat.cast_le_one.2 (card_le_one.2 fun σ hσ ρ hρ => funext fun i => ?_)
    have h1 : ∀ i : Fin K, σ (Fin.castAdd 0 i) = τ i := (mem_filter.1 hσ).2
    have h2 : ∀ i : Fin K, ρ (Fin.castAdd 0 i) = τ i := (mem_filter.1 hρ).2
    exact (h1 i).trans (h2 i).symm
  | succ r ih =>
    intro hr
    rw [prod_range_succ]
    set B := (tuples N (K + r)).filter fun σ => ∀ i : Fin K, σ (Fin.castAdd r i) = τ i
    have maps : ∀ σ ∈ (tuples N (K + (r + 1))).filter (fun σ => ∀ i : Fin K, σ (Fin.castAdd (r + 1) i) = τ i),
        (Fin.init (α := fun _ => Perm (Fin N)) (n := K + r) σ) ∈ B := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      have h1 := (mem_filter.1 h1).2
      have h3 : IsSchedule (Fin.snoc (α := fun _ => Perm (Fin N)) (Fin.init (α := fun _ => Perm (Fin N)) (n := K + r) σ)
          (σ (Fin.last (K + r)))) := by rw [Fin.snoc_init_self]; exact h1
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (sched_snoc'.1 h3).1⟩, fun i => ?_⟩
      exact h2 i
    rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
    have each : ∀ ρ ∈ B, ((((tuples N (K + (r + 1))).filter fun σ => ∀ i : Fin K, σ (Fin.castAdd (r + 1) i) = τ i).filter
        fun σ => Fin.init (α := fun _ => Perm (Fin N)) (n := K + r) σ = ρ).card : ℝ) ≤ zz N (K + r) * (1 + xx N l) ^ l := by
      intro ρ hρ
      have hρ := (mem_filter.1 (mem_filter.1 hρ).1).2
      have h1 := (nxt_card hn hl hs x1 (K + r) (by omega) ρ hρ).2
      refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (z0 _ (by omega))))
      refine Nat.cast_le.2 (card_le_card_of_injOn (fun σ => σ (Fin.last (K + r))) (fun σ hσ => ?_) fun σ hσ σ' hσ' e => ?_)
      · obtain ⟨h2, h3⟩ := mem_filter.1 hσ
        have h2 := (mem_filter.1 (mem_filter.1 h2).1).2
        have h4 : IsSchedule (Fin.snoc (α := fun _ => Perm (Fin N)) ρ (σ (Fin.last (K + r)))) := by
          rw [← h3, Fin.snoc_init_self]; exact h2
        exact (sched_snoc'.1 h4).2
      · rw [← Fin.snoc_init_self (α := fun _ => Perm (Fin N)) (n := K + r) σ,
          ← Fin.snoc_init_self (α := fun _ => Perm (Fin N)) (n := K + r) σ', (mem_filter.1 hσ).2, (mem_filter.1 hσ').2]
        exact congrArg _ e
    refine (sum_le_sum each).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg (z0 _ (by omega)) (by positivity))

end
end CircularSchedules.Seq
