module

public import Mathlib

@[expose] public section

/-!
# Integral solutions of the balance equations, and pairing of gains and losses
-/

namespace Decomp.Absorb

open Finset Function

section TwoStep

variable {k : ℕ} (r : Fin (k + 1) → ℤ)

/-- The points `b + 1, b + 3, b + 5, …` of the cycle. -/
def odds (k b s : ℕ) : Fin (k + 1) := ⟨(b + 2 * s + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

lemma abs_partial_le {f : ℕ → Fin (k + 1)} {T t : ℕ} (hf : Set.InjOn f (range T)) (ht : t ≤ T) : |∑ s ∈ range t, r (f s)| ≤ ∑ i, |r i| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : Set.InjOn f (range t) := hf.mono (by exact_mod_cast range_subset_range.2 ht)
  rw [← sum_image (f := fun i => |r i|) h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

/-- The abstract form: `t i` is the number of steps from the origin to `i`. -/
lemma two_step_aux (b t : Fin (k + 1) → ℕ) (T : ℕ) (hinj : ∀ i, Set.InjOn (odds k (b i)) (range T)) (ht : ∀ i, t i < T)
    (h1 : ∀ i, odds k (b i) (t i) = i + 1) (h2 : ∀ i, (t i + 1 < T ∧ t (i + 1 + 1) = t i + 1 ∧ b (i + 1 + 1) = b i) ∨ (t i + 1 = T ∧ t (i + 1 + 1) = 0))
    (h0 : ∀ i, ∑ s ∈ range T, r (odds k (b i) s) = 0) :
    ∃ u : Fin (k + 1) → ℤ, (∀ i, u (i - 1) - u (i + 1) = r i) ∧ ∀ i, |u i| ≤ ∑ j, |r j| := by
  refine ⟨fun i => -∑ s ∈ range (t i), r (odds k (b i) s), fun i => ?_, fun i => ?_⟩
  · have key : ∀ j, -∑ s ∈ range (t j), r (odds k (b j) s) - -∑ s ∈ range (t (j + 1 + 1)), r (odds k (b (j + 1 + 1)) s) = r (j + 1) := by
      intro j
      rcases h2 j with ⟨_, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, sum_range_succ, h1]; ring
      · have := h0 j
        rw [← e1, sum_range_succ, h1] at this
        rw [e2, range_zero, sum_empty]; linarith
    have := key (i - 1)
    rwa [sub_add_cancel] at this
  · rw [abs_neg]; exact abs_partial_le r (hinj i) (ht i).le

lemma succ_val (i : Fin (k + 1)) : ((i + 1 : Fin (k + 1)) : ℕ) = if (i : ℕ) = k then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : i = Fin.last k
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
  · rw [if_neg h, if_neg fun c : (i : ℕ) = k => h (Fin.ext c)]

/-- The solution for an odd number of levels. -/
lemma two_step_odd (hk : Odd (k + 1)) (h0 : ∑ i, r i = 0) :
    ∃ u : Fin (k + 1) → ℤ, (∀ i, u (i - 1) - u (i + 1) = r i) ∧ ∀ i, |u i| ≤ ∑ j, |r j| := by
  obtain ⟨l, hl⟩ := hk
  have inj : Set.InjOn (odds k 0) (range (k + 1)) := by
    intro s hs s' hs' e
    have hs : s < k + 1 := by simpa using hs
    have hs' : s' < k + 1 := by simpa using hs'
    have e1 : (0 + 2 * s + 1) % (k + 1) = (0 + 2 * s' + 1) % (k + 1) := congrArg Fin.val e
    have e2 : 2 * s ≡ 2 * s' [MOD (k + 1)] := Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.ModEq] using e1)
    have e3 : s ≡ s' [MOD (k + 1)] := Nat.ModEq.cancel_left_of_coprime (by
      rw [hl]; simp) e2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at e3
  refine two_step_aux r (fun _ => 0) (fun i => if (i : ℕ) % 2 = 0 then (i : ℕ) / 2 else ((i : ℕ) + (k + 1)) / 2) (k + 1) (fun _ => inj) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) fun _ => ?_
  · have := i.2; split_ifs <;> omega
  · refine Fin.ext ?_
    rw [succ_val]
    have hi := i.2
    change (0 + 2 * _ + 1) % (k + 1) = _
    by_cases h : (i : ℕ) % 2 = 0
    · rw [if_pos h, show 0 + 2 * ((i : ℕ) / 2) + 1 = i + 1 by omega]
      split_ifs with c
      · rw [c, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg h, show 0 + 2 * (((i : ℕ) + (k + 1)) / 2) + 1 = i + 1 + (k + 1) by omega, Nat.add_mod_right, if_neg (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  · have hi := i.2
    have e1 := succ_val i
    have e2 := succ_val (i + 1)
    rcases eq_or_ne (i : ℕ) k with c | c
    · rw [if_pos c] at e1
      rw [e1] at e2
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · right
        rw [e2]
        subst k0
        simp only [c]; simp
      · rw [if_neg (by omega)] at e2
        left
        rw [e2]
        refine ⟨?_, ?_, rfl⟩ <;> split_ifs <;> omega
    · rw [if_neg c] at e1
      rw [e1] at e2
      rcases eq_or_ne ((i : ℕ) + 1) k with c' | c'
      · rw [if_pos c'] at e2
        right
        rw [e2]
        refine ⟨?_, ?_⟩
        · rw [if_neg (by omega)]; omega
        · simp
      · rw [if_neg c'] at e2
        left
        rw [e2]
        refine ⟨?_, ?_, rfl⟩ <;> split_ifs <;> omega
  · have im : (range (k + 1)).image (odds k 0) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_image_of_injOn inj, card_range, Fintype.card_fin]
    rw [← sum_image (f := r) inj, im, h0]

/-- The solution for an even number of levels. -/
lemma two_step_even (hk : Even (k + 1)) (h0 : ∑ i, r i = 0) (h1 : ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), r i = 0) :
    ∃ u : Fin (k + 1) → ℤ, (∀ i, u (i - 1) - u (i + 1) = r i) ∧ ∀ i, |u i| ≤ ∑ j, |r j| := by
  obtain ⟨l, hl⟩ := hk
  have h1' : ∑ i ∈ univ.filter (fun i : Fin (k + 1) => ¬ (i : ℕ) % 2 = 0), r i = 0 := by
    have := sum_filter_add_sum_filter_not univ (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0) r
    linarith
  have val : ∀ b s, b < 2 → s < l → (b + 2 * s + 1) % (k + 1) = if b + 2 * s + 1 = k + 1 then 0 else b + 2 * s + 1 := by
    intro b s hb hs
    split_ifs with c
    · rw [c, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have inj : ∀ b, b < 2 → Set.InjOn (odds k b) (range l) := by
    intro b hb s hs s' hs' e
    have hs : s < l := by simpa using hs
    have hs' : s' < l := by simpa using hs'
    have e1 : (b + 2 * s + 1) % (k + 1) = (b + 2 * s' + 1) % (k + 1) := congrArg Fin.val e
    rw [val b s hb hs, val b s' hb hs'] at e1
    split_ifs at e1 <;> omega
  have im : ∀ b, b < 2 → (range l).image (odds k b) = univ.filter (fun i : Fin (k + 1) => ¬ (i : ℕ) % 2 = b) := by
    intro b hb
    ext i
    simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      change ¬ ((b + 2 * s + 1) % (k + 1)) % 2 = b
      rw [val b s hb hs]
      split_ifs <;> omega
    · intro h
      have hi := i.2
      by_cases c : (i : ℕ) = 0
      · refine ⟨l - 1, by omega, Fin.ext ?_⟩
        change (b + 2 * (l - 1) + 1) % (k + 1) = _
        rw [val b _ hb (by omega), if_pos (by omega), c]
      · refine ⟨((i : ℕ) - b - 1) / 2, by omega, Fin.ext ?_⟩
        change (b + 2 * (((i : ℕ) - b - 1) / 2) + 1) % (k + 1) = _
        rw [val b _ hb (by omega), if_neg (by omega)]
        omega
  refine two_step_aux r (fun i => (i : ℕ) % 2) (fun i => (i : ℕ) / 2) l (fun i => inj _ (Nat.mod_lt _ two_pos)) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) fun i => ?_
  · have := i.2; omega
  · refine Fin.ext ?_
    rw [succ_val]
    have hi := i.2
    change ((i : ℕ) % 2 + 2 * ((i : ℕ) / 2) + 1) % (k + 1) = _
    rw [val _ _ (Nat.mod_lt _ two_pos) (by omega)]
    split_ifs <;> omega
  · have hi := i.2
    have e1 := succ_val i
    have e2 := succ_val (i + 1)
    rcases eq_or_ne (i : ℕ) k with c | c
    · rw [if_pos c] at e1
      rw [e1] at e2
      right
      rw [e2]
      split_ifs <;> omega
    · rw [if_neg c] at e1
      rw [e1] at e2
      rcases eq_or_ne ((i : ℕ) + 1) k with c' | c'
      · rw [if_pos c'] at e2
        right
        rw [e2]; omega
      · rw [if_neg c'] at e2
        left
        rw [e2]; omega
  · have hb : (i : ℕ) % 2 < 2 := Nat.mod_lt _ two_pos
    rw [← sum_image (f := r) (inj _ hb), im _ hb]
    rcases (by omega : (i : ℕ) % 2 = 0 ∨ (i : ℕ) % 2 = 1) with c | c
    · rw [c]; exact h1'
    · rw [c]; refine Eq.trans (sum_congr (filter_congr fun j _ => by omega) fun _ _ => rfl) h1

/-- **The balance equations for one colour.** -/
theorem two_step (h0 : ∑ i, r i = 0) (h1 : Even (k + 1) → ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), r i = 0) :
    ∃ u : Fin (k + 1) → ℤ, (∀ i, u (i - 1) - u (i + 1) = r i) ∧ ∀ i, |u i| ≤ ∑ j, |r j| := by
  rcases Nat.even_or_odd (k + 1) with h | h
  · exact two_step_even r h h0 (h1 h)
  · exact two_step_odd r h h0

end TwoStep

/-- **The balance equations for all colours**: the solutions add up to zero in each level. -/
theorem balance {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} (r : κ → Fin (k + 1) → ℤ) (h0 : ∀ c, ∑ i, r c i = 0)
    (h1 : Even (k + 1) → ∀ c, ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), r c i = 0) (h2 : ∀ i, ∑ c, r c i = 0) {M : ℤ}
    (hM : ∀ c i, |r c i| ≤ M) :
    ∃ u : κ → Fin (k + 1) → ℤ, (∀ c i, u c (i - 1) - u c (i + 1) = r c i) ∧ (∀ i, ∑ c, u c i = 0) ∧
      ∀ c i, |u c i| ≤ (Fintype.card κ + 1) * ((k + 1) * M) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨c₀⟩⟩
  · exact ⟨fun c => hκ.elim c, fun c => hκ.elim c, fun i => by simp, fun c => hκ.elim c⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM c₀ 0)
  choose v hv hb using fun c => two_step (r c) (h0 c) fun h => h1 h c
  have hb' : ∀ c i, |v c i| ≤ (k + 1) * M := fun c i => (hb c i).trans ((sum_le_sum fun j _ => hM c j).trans (by simp))
  have B0 : 0 ≤ (k + 1 : ℤ) * M := by positivity
  refine ⟨fun c i => if c = c₀ then -∑ d ∈ univ.erase c₀, v d i else v c i, fun c i => ?_, fun i => ?_, fun c i => ?_⟩
  · by_cases h : c = c₀
    · simp only [if_pos h]
      have e1 := h2 i
      rw [← add_sum_erase _ _ (mem_univ c₀)] at e1
      have e2 : ∑ d ∈ univ.erase c₀, r d i = ∑ d ∈ univ.erase c₀, v d (i - 1) - ∑ d ∈ univ.erase c₀, v d (i + 1) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun d _ => (hv d i).symm
      rw [h]; linarith
    · simp only [if_neg h]; exact hv c i
  · rw [← add_sum_erase _ _ (mem_univ c₀)]
    simp only [if_true]
    rw [sum_congr rfl fun d hd => if_neg (ne_of_mem_erase hd), neg_add_cancel]
  · simp only
    split_ifs with h
    · rw [abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => hb' d i).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ B0
      have : #(univ.erase c₀) ≤ Fintype.card κ := card_le_univ _
      exact_mod_cast this.trans (Nat.le_succ _)
    · refine (hb' c i).trans ?_
      have : (0 : ℤ) ≤ Fintype.card κ * ((k + 1) * M) := by positivity
      linarith

/-- **Pairing gains and losses.** -/
theorem pairing {C : Type} [Fintype C] [DecidableEq C] (u : C → ℤ) (h : ∑ c, u c = 0) :
    ∃ (m : ℕ) (lose gain : Fin m → C), (∀ c, (#{i | gain i = c} : ℤ) - #{i | lose i = c} = u c) ∧
      (∀ i, u (lose i) < 0 ∧ 0 < u (gain i)) ∧ (m : ℤ) ≤ ∑ c, |u c| := by
  have cnt : ∀ f : C → ℕ, ∀ c, #(univ.filter fun i : Σ c, Fin (f c) => i.1 = c) = f c := by
    intro f c
    rw [card_filter, Fintype.sum_sigma, sum_eq_single c (fun d _ hd => by simp [hd]) (by simp)]
    simp
  have e0 : Fintype.card (Σ c, Fin (u c).toNat) = Fintype.card (Σ c, Fin (-u c).toNat) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have : ∑ c, (((u c).toNat : ℤ) - (-u c).toNat) = 0 := by
      rw [← h]; exact sum_congr rfl fun c _ => by omega
    rw [sum_sub_distrib] at this
    exact_mod_cast sub_eq_zero.1 this
  let e := Fintype.equivOfCardEq e0
  let n := (Fintype.equivFin (Σ c, Fin (u c).toNat)).symm
  refine ⟨_, fun i => (e (n i)).1, fun i => (n i).1, fun c => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · have g1 : #{i | (n i).1 = c} = (u c).toNat := by
      rw [← cnt (fun c => (u c).toNat) c]
      exact card_bij (fun i _ => n i) (fun i hi => by simpa using hi) (fun i _ j _ h => n.injective h) fun j hj => ⟨n.symm j, by simpa using hj, by simp⟩
    have g2 : #{i | (e (n i)).1 = c} = (-u c).toNat := by
      rw [← cnt (fun c => (-u c).toNat) c]
      exact card_bij (fun i _ => e (n i)) (fun i hi => by simpa using hi) (fun i _ j _ h => n.injective (e.injective h))
        fun j hj => ⟨n.symm (e.symm j), by simpa using hj, by simp⟩
    rw [g1, g2]; omega
  · have := (e (n i)).2.2
    change u (e (n i)).1 < 0
    omega
  · have := (n i).2.2
    change 0 < u (n i).1
    omega
  · rw [Fintype.card_sigma]
    push_cast
    refine sum_le_sum fun c _ => ?_
    rw [Fintype.card_fin]
    have := le_abs_self (u c)
    have := abs_nonneg (u c)
    omega

end Decomp.Absorb
