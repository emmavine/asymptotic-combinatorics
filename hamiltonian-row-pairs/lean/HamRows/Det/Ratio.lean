module

public import HamRows.Steps
public import GrayCodes.VanDerWaerden

/-!
# Quotients of numbers of perfect matchings

`Zs S`: the number of the perfect matchings after the removal of the columns of `S` and of their symbols `β(S)`. The quotients
`j ^ |S| Zs S / Zs ∅` are close to `1` for small `S` (one pair is removed after the other; `Intercalates.abs_mul_prE_sub_one_le` is
applied to the graph with the additional edge `(u, β u)`), and at most `e ^ n` always (van der Waerden).
-/

@[expose] public section

namespace HamRows.Det

open Finset Equiv Intercalates
open scoped Classical

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] (β : Perm (Fin n))

/-- The matchings of the columns outside `S` with the symbols outside `β(S)`. -/
noncomputable def Zs (G : Fin n → Fin n → Prop) [DecidableRel G] (β : Perm (Fin n)) (S : Finset (Fin n)) : ℕ := (pm G Sᶜ β).card

/-- The graph with the additional edge `(u, β u)`. -/
def Gp (G : Fin n → Fin n → Prop) (β : Perm (Fin n)) (u : Fin n) (c s : Fin n) : Prop := G c s ∨ (c = u ∧ s = β u)

theorem mC_le (H : IsHost G n t) (u : Fin n) (A : Finset (Fin n)) (c : Fin n) : (mC (Gp G β u) A β c).card ≤ t := by
  rw [← H.col c]
  refine card_le_card fun s hs => ?_
  exact mem_filter.2 ⟨mem_univ _, fun g => (mem_filter.1 hs).2 (.inl g)⟩

theorem mS_le (H : IsHost G n t) (u : Fin n) (A : Finset (Fin n)) (s : Fin n) : (mS (Gp G β u) A s).card ≤ t := by
  rw [← H.sym s]
  refine card_le_card fun c hc => ?_
  exact mem_filter.2 ⟨mem_univ _, fun g => (mem_filter.1 hc).2 (.inl g)⟩

/-- The number of neighbours of a column in the host. -/
theorem card_col (H : IsHost G n t) (c : Fin n) : (univ.filter fun s => G c s).card + t = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun s => G c s)
  rw [card_univ, Fintype.card_fin] at h
  have : (univ.filter fun s => ¬G c s).card = t := H.col c
  omega

theorem card_sym (H : IsHost G n t) (s : Fin n) : (univ.filter fun c => G c s).card + t = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun c => G c s)
  rw [card_univ, Fintype.card_fin] at h
  have : (univ.filter fun c => ¬G c s).card = t := H.sym s
  omega

theorem Zs_pos (H : IsHost G n t) {S : Finset (Fin n)} (h : 2 * t + S.card < n) : 0 < Zs G β S := by
  unfold Zs
  refine card_pos.2 (pm_nonempty (d := t) (fun c _ => ?_) (fun s _ => ?_) ?_)
  · rw [← H.col c]
    exact card_le_card fun s hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩
  · rw [← H.sym s]
    exact card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2⟩
  · rw [card_compl, Fintype.card_fin]; omega

/-- **One step.** -/
theorem ratio (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S)
    (hk : 300 * (S.card + 1) ≤ n) :
    |((n : ℝ) - t) * Zs G β (insert u S) / Zs G β S - 1| ≤ 100 * (S.card + 2) / n := by
  set A := Sᶜ with hA
  have cA : A.card = n - S.card := by rw [hA, card_compl, Fintype.card_fin]
  have uA : u ∈ A := mem_compl.2 hu
  have vA : β u ∈ syms A β := apply_mem_syms uA
  have er : (insert u S)ᶜ = A.erase u := by rw [compl_insert]
  -- the matchings with the edge `(u, β u)`
  have z1 : pmE (Gp G β u) A β u (β u) = pm G (A.erase u) β := by
    rw [pmE_eq uA vA (.inr ⟨rfl, rfl⟩), show rep β u (β u) = β by unfold rep; rw [swap_self]; rfl]
    ext σ
    rw [mem_pm, mem_pm]
    refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
    exact ⟨fun h => h.resolve_right fun q => (mem_erase.1 hc).1 q.1, .inl⟩
  have zz : Zs G β (insert u S) = (pmE (Gp G β u) A β u (β u)).card := by unfold Zs; rw [er, z1]
  have y1 : (pm (Gp G β u) A β).card = Zs G β S + if G u (β u) then 0 else Zs G β (insert u S) := by
    by_cases g : G u (β u)
    · rw [if_pos g, add_zero]
      unfold Zs
      congr 1
      ext σ
      rw [mem_pm, mem_pm]
      refine and_congr_right fun _ => forall₂_congr fun c _ => ⟨fun h => ?_, .inl⟩
      rcases h with h | ⟨h1, h2⟩
      · exact h
      · rw [h1] at h2 ⊢; rw [h2]; exact g
    · rw [if_neg g, zz, ← card_filter_add_card_filter_not (s := pm (Gp G β u) A β) (fun σ => σ u = β u), add_comm]
      congr 1
      unfold Zs
      congr 1
      ext σ
      rw [mem_filter, mem_pm, mem_pm]
      constructor
      · rintro ⟨⟨h1, h2⟩, ne⟩
        refine ⟨h1, fun c hc => (h2 c hc).resolve_right fun q => ne ?_⟩
        rw [← q.1]; rw [q.2, q.1]
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun c hc => .inl (h2 c hc)⟩, fun e => g (e ▸ h2 u uA)⟩
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have tR : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have kR : 300 * ((S.card : ℝ) + 1) ≤ n := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have degree : ∀ m a : ℕ, m + a = A.card → a ≤ t → m ≤ n - t + 1 → |(m : ℝ) - ((n : ℝ) - t)| ≤ ((S.card + 1 : ℕ) : ℝ) := by
    intro m a h1 h2 h3
    have h1' : (m : ℝ) + a + S.card = n := by exact_mod_cast (by omega : m + a + S.card = n)
    have h2' : (a : ℝ) ≤ t := by exact_mod_cast h2
    have h3' : (m : ℝ) + t ≤ n + 1 := by exact_mod_cast (by omega : m + t ≤ n + 1)
    push_cast
    rw [abs_le]; constructor <;> linarith
  have main := abs_mul_prE_sub_one_le (G := Gp G β u) (A := A) (ρ := β) (u := u) (v := β u) (n := n) (d := t) (r := S.card + 1)
    (D0 := (n : ℝ) - t) hn ht (by omega) (by omega) (fun c _ => mC_le β H u A c) (fun s _ => mS_le β H u A s)
    (fun c _ => degree _ _ (card_nC_add A β c) (mC_le β H u A c) (by
      have sub : nC (Gp G β u) A β c ⊆ insert (β u) (univ.filter fun s => G c s) := by
        intro s hs
        rcases (mem_nC.1 hs).2 with g | g
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, g⟩)
        · exact mem_insert.2 (.inl g.2)
      have := (card_le_card sub).trans (card_insert_le _ _)
      have := card_col H c
      omega))
    (fun s _ => degree _ _ (card_nS_add A s) (mS_le β H u A s) (by
      have sub : nS (Gp G β u) A s ⊆ insert u (univ.filter fun c => G c s) := by
        intro c hc
        rcases (mem_nS.1 hc).2 with g | g
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, g⟩)
        · exact mem_insert.2 (.inl g.1)
      have := (card_le_card sub).trans (card_insert_le _ _)
      have := card_sym H s
      omega)) uA (mem_nC.2 ⟨vA, .inr ⟨rfl, rfl⟩⟩)
  have ypos : (0 : ℝ) < Zs G β S := by exact_mod_cast Zs_pos β H (S := S) (by omega)
  have zpos : (0 : ℝ) < Zs G β (insert u S) := by
    exact_mod_cast Zs_pos β H (S := insert u S) (by rw [card_insert_of_notMem hu]; omega)
  unfold prE at main
  rw [← zz, y1] at main
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Zs G β S := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Zs G β (insert u S) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (n : ℝ) - t := ⟨_, rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k : ℝ, k = S.card := ⟨_, rfl⟩
  push_cast at main
  rw [← hy] at ypos
  rw [← hz] at zpos
  rw [← hz, ← hj, ← hk'] at main
  rw [← hz, ← hj, ← hk', ← hy]
  rw [← hk'] at kR k0
  have j0 : 999 / 1000 * n ≤ j := by rw [hj]; linarith
  have jp : 0 < j := by linarith
  have eps : 81 * (k + 1 + 1) / n ≤ 100 * (k + 2) / n := div_le_div_of_nonneg_right (by linarith) n0.le
  by_cases g : G u (β u)
  · rw [if_pos g, add_zero, ← hy, ← mul_div_assoc] at main
    exact main.trans eps
  · rw [if_neg g, ← hy] at main
    -- `z = π (y + z)`
    have small : 81 * (k + 1 + 1) / n ≤ 28 / 100 := by rw [div_le_iff₀ n0]; linarith
    obtain ⟨lo, hi⟩ := abs_le.1 main
    have yz : 0 < y + z := by linarith
    have q1 : j * z ≤ 13 / 10 * (y + z) := by
      have : j * (z / (y + z)) ≤ 13 / 10 := by linarith
      rwa [← mul_div_assoc, div_le_iff₀ yz] at this
    have q2 : z ≤ 2 / n * (y + z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ n0]
      have := mul_le_mul_of_nonneg_right j0 zpos.le
      linarith
    have e : j * z / y - 1 = (j * (z / (y + z)) - 1) + j * z / (y + z) * (z / y) := by
      field_simp; ring
    have b : j * z / (y + z) ≤ 13 / 10 := (div_le_iff₀ yz).2 q1
    have c : z / y ≤ 3 / n := by
      rw [div_le_div_iff₀ ypos n0]
      have h1 : z * n ≤ 2 * (y + z) := by
        have := mul_le_mul_of_nonneg_right q2 n0.le
        have e : 2 / n * (y + z) * n = 2 * (y + z) := by field_simp
        linarith
      nlinarith
    have nn : 0 ≤ j * z / (y + z) * (z / y) := by positivity
    have d : j * z / (y + z) * (z / y) ≤ 13 / 10 * (3 / n) := mul_le_mul b c (by positivity) (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg nn]
    refine (add_le_add main d).trans ?_
    have e2 : 81 * (k + 1 + 1) / n + 13 / 10 * (3 / n) = (81 * (k + 2) + 39 / 10) / n := by field_simp; ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) n0.le

/-- The quotient `R_S`. -/
noncomputable def RS (G : Fin n → Fin n → Prop) [DecidableRel G] (β : Perm (Fin n)) (t : ℕ) (S : Finset (Fin n)) : ℝ :=
  ((n : ℝ) - t) ^ S.card * Zs G β S / Zs G β ∅

/-- **Small sets.** -/
theorem RS_small (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) (S : Finset (Fin n)) (hk : 300 * S.card ≤ n) :
    |RS G β t S - 1| ≤ Real.exp (200 * (S.card : ℝ) ^ 2 / n) - 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have z0 : (0 : ℝ) < Zs G β ∅ := by exact_mod_cast Zs_pos β H (S := ∅) (by rw [card_empty]; omega)
  induction S using Finset.induction_on with
  | empty =>
    unfold RS
    rw [card_empty, pow_zero, one_mul, div_self z0.ne', sub_self, abs_zero]; simp
  | insert u S hu ih =>
    rw [card_insert_of_notMem hu] at hk ⊢
    have ih := ih (by omega)
    have r := ratio β H hn ht hu hk
    have y0 : (0 : ℝ) < Zs G β S := by exact_mod_cast Zs_pos β H (S := S) (by omega)
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((n : ℝ) - t) * Zs G β (insert u S) / Zs G β S := ⟨_, rfl⟩
    have e : RS G β t (insert u S) = RS G β t S * q := by
      unfold RS
      rw [hq, card_insert_of_notMem hu, pow_succ]; field_simp
    rw [← hq] at r
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 100 * ((S.card : ℝ) + 2) / n := ⟨_, rfl⟩
    rw [← hη] at r
    have η0 : 0 ≤ η := by rw [hη]; positivity
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (200 * (S.card : ℝ) ^ 2 / n) := ⟨_, rfl⟩
    rw [← hE] at ih
    have E1 : 0 ≤ E - 1 := (abs_nonneg _).trans ih
    have aq : |q| ≤ 1 + η := by
      have := abs_add_le (q - 1) 1
      rw [sub_add_cancel, abs_one] at this
      linarith
    have s : |RS G β t (insert u S) - 1| ≤ E * (1 + η) - 1 := by
      have e2 : RS G β t (insert u S) - 1 = (RS G β t S - 1) * q + (q - 1) := by rw [e]; ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul ih aq (abs_nonneg _) E1
      linarith
    refine s.trans (sub_le_sub_right ?_ 1)
    have ee : 1 + η ≤ Real.exp η := by have := Real.add_one_le_exp η; linarith
    refine (mul_le_mul_of_nonneg_left ee (by linarith)).trans ?_
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hη, ← add_div]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    push_cast; nlinarith

/-- **All sets.** -/
theorem RS_large (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) (S : Finset (Fin n)) :
    0 ≤ RS G β t S ∧ RS G β t S ≤ Real.exp n := by
  have tR : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have j0 : 0 < (n : ℝ) - t := by linarith
  have z0 : (0 : ℝ) < Zs G β ∅ := by exact_mod_cast Zs_pos β H (S := ∅) (by rw [card_empty]; omega)
  have jn : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := by rw [Nat.cast_sub (by omega)]
  refine ⟨by unfold RS; positivity, ?_⟩
  -- each remaining column has at most `j` symbols
  have up : (Zs G β S : ℝ) ≤ ((n : ℝ) - t) ^ (n - S.card) := by
    have h : Zs G β S ≤ (n - t) ^ (n - S.card) := by
      have c : (Fintype.piFinset fun c : (Sᶜ : Finset (Fin n)) => univ.filter fun s => G c.1 s).card = (n - t) ^ (n - S.card) := by
        rw [Fintype.card_piFinset]
        have : ∀ c : (Sᶜ : Finset (Fin n)), (univ.filter fun s => G c.1 s).card = n - t := fun c => by
          have := card_col H c.1
          omega
        rw [prod_congr rfl fun c _ => this c, prod_const, card_univ, Fintype.card_coe, card_compl, Fintype.card_fin]
      rw [← c]
      refine card_le_card_of_injOn (fun σ c => σ c.1) (fun σ hσ => ?_) fun σ hσ τ hτ e => ?_
      · exact Fintype.mem_piFinset.2 fun c => mem_filter.2 ⟨mem_univ _, (mem_pm.1 hσ).2 c.1 c.2⟩
      · refine Perm.ext fun c => ?_
        by_cases hc : c ∈ Sᶜ
        · exact congrFun e ⟨c, hc⟩
        · rw [(mem_pm.1 hσ).1 c hc, (mem_pm.1 hτ).1 c hc]
    rw [← jn]; exact_mod_cast h
  have low : (((n : ℝ) - t) / Real.exp 1) ^ n ≤ Zs G β ∅ := by
    have v := GrayCodes.vdwBound_proved (Fin n) G (n - t) 
      (fun c => by
        have h : (univ.filter fun s => G c s).card = n - t := by have := card_col H c; omega
        convert h)
      (fun s => by
        have h : (univ.filter fun c => G c s).card = n - t := by have := card_sym H s; omega
        convert h)
    rw [Fintype.card_fin, jn] at v
    refine v.trans (le_of_eq ?_)
    unfold Zs
    rw [compl_empty, pm_univ]
    unfold matchings
    congr!
  unfold RS
  rw [div_le_iff₀ z0]
  have kn : S.card ≤ n := by have := card_le_univ S; rwa [Fintype.card_fin] at this
  calc ((n : ℝ) - t) ^ S.card * Zs G β S ≤ ((n : ℝ) - t) ^ S.card * ((n : ℝ) - t) ^ (n - S.card) := mul_le_mul_of_nonneg_left up (by positivity)
    _ = ((n : ℝ) - t) ^ n := by rw [← pow_add]; congr 1; omega
    _ = Real.exp n * (((n : ℝ) - t) / Real.exp 1) ^ n := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le

/-- **One bound for all sets.** -/
theorem RS_near (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) (S : Finset (Fin n)) :
    |RS G β t S - 1| ≤ 300 * (S.card : ℝ) ^ 2 / n * Real.exp 300 ^ S.card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have kn : (S.card : ℝ) ≤ n := by have := card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
  rw [← Real.exp_nat_mul]
  by_cases hk : 300 * S.card ≤ n
  · refine (RS_small β H hn ht S hk).trans ?_
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 200 * (S.card : ℝ) ^ 2 / n := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    rw [← hx]
    have a : Real.exp x - 1 ≤ x * Real.exp x := by
      have := Real.add_one_le_exp (-x)
      have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    refine a.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · rw [hx]; exact div_le_div_of_nonneg_right (by nlinarith) n0.le
    · refine Real.exp_le_exp.2 ?_
      rw [hx, div_le_iff₀ n0]
      nlinarith [mul_le_mul_of_nonneg_left kn k0]
  · obtain ⟨h1, h2⟩ := RS_large β H hn ht S
    have hk : (n : ℝ) ≤ 300 * S.card := by exact_mod_cast (by omega : n ≤ 300 * S.card)
    have e1 : 1 ≤ Real.exp n := Real.one_le_exp n0.le
    have a : |RS G β t S - 1| ≤ Real.exp n := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : (1 : ℝ) ≤ S.card := by
      have : 1 ≤ S.card := by
        by_contra q
        have : S.card = 0 := by omega
        rw [this, Nat.cast_zero] at hk; linarith
      exact_mod_cast this
    have b : 1 ≤ 300 * (S.card : ℝ) ^ 2 / n := by
      rw [le_div_iff₀ n0]; nlinarith
    calc _ ≤ Real.exp n := a
      _ ≤ Real.exp (S.card * 300) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le b

end HamRows.Det
