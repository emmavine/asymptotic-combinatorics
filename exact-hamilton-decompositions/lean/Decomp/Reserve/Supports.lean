module

public import Decomp.Reserve.Levels
public import Decomp.Thin.Assembly

@[expose] public section

/-!
# Disjoint supports

`supports`: the sparsification is applied to three copies (deterministic, free, backward) of every sector between two levels of consecutive stages. A class consists of all entries with the
same physical edge. The new supports have no physical edge in common.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Decomp.Thin Realization Realization.Slicing

noncomputable section

/-- The demands: stage, two words, and the kind (`0` deterministic, `1` free, `2` backward). -/
abbrev Dem {T : ℕ} (L : Layout T) : Type := Fin L.K × Word T × Word T × Fin 3

/-- The dispersion exponent after the first sparsification. -/
def a4 (a : ℝ) : ℝ := min (a / 3 / 2) (1 / 2 / 16)

/-- The degree of the supports. -/
def m0 (n : ℕ) (κ : ℝ) : ℝ := (n : ℝ) ^ (1 - 2 * κ)

set_option maxHeartbeats 800000 in
theorem supports (a β D κ : ℝ) (T : ℕ) (ha : 0 < a) (hβ : 0 ≤ β) (hD : 0 < D) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V σ' : Type) [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] (Cₑ : ℝ) (M : ℕ) (G : SimpleGraph V) (I J : Finset V) (sd : ℕ → σ') (i₀ j₀ : σ') (pt : V → σ')
      (μ : (Vertex → V) → ℝ) (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (vt : Fin L.K × Word T → Finset V) (mt : Fin 3 → V → V)
      (l : Fin T) (e : ℕ) (z₀ : Word T), Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ →
      ∃ W : Dem L → V → V → ℝ,
        (∀ k : Dem L, Blk G (Des cell mt) (Ex cell vt (k.1, k.2.1)) (Ex cell vt (k.1 + 1, k.2.2.1)) (2 / m0 n κ) (a4 a) (β + a + 1) D 4 nn n (W k)) ∧
        ∀ k k' v w v' w', W k v w ≠ 0 → W k' v' w' ≠ 0 → s(v, w) = s(v', w') → k = k' ∧ v = v' ∧ w = w' := by
  classical
  obtain ⟨K₀, K0, hsp⟩ := sparsification (a / 3) (β + a) D 3 (by linarith) (by linarith) hD (by norm_num)
  obtain ⟨n₁, h₁⟩ := hsp (1 / 2) 3 (by norm_num) (by norm_num) nn
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 2 (2 * (9 ^ T * 3)))).and ((ev_pow 1 (show -a / 20 < 0 by linarith)).and ((ev_pow 1 (show -a / 10 < 0 by linarith)).and
    ((ev_pow (48 * 3 ^ T) (show -κ < 0 by linarith)).and (ev_pow K₀ (show -(1 / 8 : ℝ) < 0 by norm_num))))))
  refine ⟨max n₁ n₂, fun n hn V σ' _ _ _ _ Cₑ M G I J sd i₀ j₀ pt μ L _ cell copies vt mt l e z₀ H => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := h₂ n ((le_max_right _ _).trans hn)
  rw [Real.rpow_zero] at e2 e3 e4 e5
  rw [one_mul] at e2 e3
  have n2 : 2 ≤ n := (le_max_left _ _).trans e1
  have nT : 2 * (9 ^ T * 3) ≤ n := (le_max_right _ _).trans e1
  have n1 : 1 ≤ n := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  choose Y hY using fun k : Dem L => H.next_block ha e2 e3 n1 k.1 k.2.1 k.2.2.1
  set g := m0 n κ with hg
  have g0 : 0 < g := pp _
  have g1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ g := rpow_mono n1 (by linarith)
  have g2 : g ≤ (n : ℝ) ^ (3 : ℝ) := rpow_mono n1 (by linarith)
  have gb : 24 * (g * entB T n κ) ≤ 1 := by
    have : g * entB T n κ = 2 * 3 ^ T * (n : ℝ) ^ (-κ) := by
      unfold entB
      have h1 : g * (n : ℝ) ^ κ = (n : ℝ) ^ (-κ) * n := by
        rw [hg]; unfold m0
        nth_rewrite 4 [← Real.rpow_one (n : ℝ)]
        rw [rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 1; ring
      calc g * (2 * (3 ^ T * (n : ℝ) ^ κ) / n) = 2 * 3 ^ T * (g * (n : ℝ) ^ κ) / n := by ring
        _ = _ := by rw [h1]; field_simp
    rw [this]; linarith
  have b0 : 0 ≤ entB T n κ := by unfold entB; positivity
  -- the number of demands
  have cK : (Fintype.card (Dem L) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    have c1 : Fintype.card (Dem L) = L.K * (3 ^ T * (3 ^ T * 3)) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Layout.card_word, Fintype.card_fin, Fintype.card_fin]
    have c2 : ((3 ^ T * (3 ^ T * 3) : ℕ) : ℝ) * 2 ≤ n := by
      have : 3 ^ T * (3 ^ T * 3) * 2 = 2 * (9 ^ T * 3) := by rw [show 9 = 3 * 3 by norm_num, mul_pow]; ring
      exact_mod_cast this.trans_le nT
    have c3 := H.sizes.Khigh
    have c4 : (n : ℝ) ^ κ ≤ n := by nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; exact rpow_mono n1 (by linarith)
    have c5 : (n : ℝ) ^ (3 : ℝ) = n * n * n := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [c1, c5]; push_cast at c2 ⊢
    calc (L.K : ℝ) * (3 ^ T * (3 ^ T * 3)) ≤ (2 * n) * (3 ^ T * (3 ^ T * 3)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = n * (3 ^ T * (3 ^ T * 3) * 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left c2 r0.le
      _ ≤ n * n * n := le_mul_of_one_le_right (by positivity) r1
  let cls : ∀ k : Dem L, {v // v ∈ Ex cell vt (k.1, k.2.1)} → {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)} → Sym2 V := fun k v w => s((v : V), (w : V))
  -- the demands which contain an edge, with a given direction
  have dcount : ∀ v w : V, (#(univ.filter fun k : Dem L => v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1)) : ℝ) ≤ 12 := by
    intro v w
    have h1 := (edge_mult H.virt H.choice v w).1
    have h2 : #(univ.filter fun k : Dem L => v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1)) ≤
        #((univ.filter fun z : (Fin L.K × Word T) × (Fin L.K × Word T) => v ∈ Place.ext cell vt z.1 ∧ w ∈ Place.ext cell vt z.2) ×ˢ (univ : Finset (Fin 3))) := by
      refine card_le_card_of_injOn (fun k => (((k.1, k.2.1), (k.1 + 1, k.2.2.1)), k.2.2.2)) (fun k hk => ?_) fun k _ k' _ h => ?_
      · exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩, mem_univ _⟩
      · obtain ⟨s, z, z', i⟩ := k
        obtain ⟨s', y, y', i'⟩ := k'
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, -, rfl⟩, rfl⟩ := h; rfl
    rw [card_product, card_univ, Fintype.card_fin] at h2
    exact_mod_cast h2.trans (Nat.mul_le_mul_right 3 h1)
  have sum1 : ∀ q : Sym2 V, ∑ k, ∑ x, ∑ y, (if cls k x y = q then g * Y k (x : V) (y : V) else 0) ≤ 1 := by
    intro q
    induction q using Sym2.ind with
    | _ v w =>
      have one : ∀ (k : Dem L) (v w : V), ∑ x : {v // v ∈ Ex cell vt (k.1, k.2.1)}, ∑ y : {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)}, (if (x : V) = v ∧ (y : V) = w then g * entB T n κ else 0) =
          if v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1) then g * entB T n κ else 0 := by
        intro k v w
        split_ifs with h
        · rw [sum_eq_single (⟨v, h.1⟩ : {v // v ∈ Ex cell vt (k.1, k.2.1)}) (fun x _ hx => sum_eq_zero fun y _ => if_neg fun h' => hx (Subtype.ext h'.1)) (fun h => absurd (mem_univ _) h),
            sum_eq_single (⟨w, h.2⟩ : {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)}) (fun y _ hy => if_neg fun h' => hy (Subtype.ext h'.2)) (fun h => absurd (mem_univ _) h), if_pos ⟨rfl, rfl⟩]
        · exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg fun (h' : (x : V) = v ∧ (y : V) = w) => h ⟨h'.1 ▸ x.2, h'.2 ▸ y.2⟩
      have tot : ∀ v w : V, ∑ k : Dem L, (if v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1) then g * entB T n κ else 0) ≤ 12 * (g * entB T n κ) := by
        intro v w
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (dcount v w) (mul_nonneg g0.le b0)
      calc ∑ k, ∑ x, ∑ y, (if cls k x y = s(v, w) then g * Y k (x : V) (y : V) else 0)
          ≤ ∑ k : Dem L, ∑ x : {v // v ∈ Ex cell vt (k.1, k.2.1)}, ∑ y : {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)}, ((if (x : V) = v ∧ (y : V) = w then g * entB T n κ else 0) + if (x : V) = w ∧ (y : V) = v then g * entB T n κ else 0) := by
            refine sum_le_sum fun k _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            have q0 : 0 ≤ g * entB T n κ := mul_nonneg g0.le b0
            have q1 : g * Y k (x : V) (y : V) ≤ g * entB T n κ := mul_le_mul_of_nonneg_left ((hY k).le _ _) g0.le
            split_ifs with h h1 h2 h2 <;> try linarith
            exact absurd (Sym2.eq_iff.1 h) (by tauto)
        _ = ∑ k : Dem L, (if v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1) then g * entB T n κ else 0) +
              ∑ k : Dem L, (if w ∈ Ex cell vt (k.1, k.2.1) ∧ v ∈ Ex cell vt (k.1 + 1, k.2.2.1) then g * entB T n κ else 0) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun k _ => ?_
            rw [← one k v w, ← one k w v, ← sum_add_distrib]
            exact sum_congr rfl fun x _ => sum_add_distrib
        _ ≤ 12 * (g * entB T n κ) + 12 * (g * entB T n κ) := add_le_add (tot v w) (tot w v)
        _ ≤ 1 := by linarith
  obtain ⟨A, A1, A2⟩ := h₁ n ((le_max_left _ _).trans hn) (Dem L) (fun k => {v // v ∈ Ex cell vt (k.1, k.2.1)}) (fun k => {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)})
    (fun k v w => Y k v w) (fun _ => g) (Sym2 V) cls cK (fun k => (hY k).sec) (fun _ => g1) (fun _ => g2) (fun k q => by
      induction q using Sym2.ind with
      | _ v w =>
        have : #(univ.filter fun z : {v // v ∈ Ex cell vt (k.1, k.2.1)} × {w // w ∈ Ex cell vt (k.1 + 1, k.2.2.1)} => Y k z.1 z.2 ≠ 0 ∧ cls k z.1 z.2 = s(v, w)) ≤ #({(v, w), (w, v)} : Finset (V × V)) := by
          refine card_le_card_of_injOn (fun z => ((z.1 : V), (z.2 : V))) (fun z hz => ?_) fun z _ z' _ h => ?_
          · rcases Sym2.eq_iff.1 (mem_filter.1 hz).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2, true_or]
            · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2, or_true]
          · obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        have h2 := this.trans card_le_two
        have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := r2.trans (by nth_rewrite 1 [← Real.rpow_one (n : ℝ)]; exact rpow_mono n1 (by norm_num))
        exact le_trans (by exact_mod_cast h2) h3) sum1
  -- the new matrices
  choose Y' y1 y2 y3 using fun k => (A2 k).sector
  have small : K₀ * g ^ (-(1 / 4) : ℝ) ≤ 1 := by
    have : g ^ (-(1 / 4) : ℝ) ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (pp _) g1 (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul r0.le]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left this K0.le).trans e5
  have R0 : ∀ k x y, 0 ≤ scaled (A k) g x y ∧ scaled (A k) g x y ≤ 1 / g := fun k x y =>
    ⟨div_nonneg (ones_nonneg _ _ _) g0.le, div_le_div_of_nonneg_right (ones_le _ _ _) g0.le⟩
  have yb : ∀ k x y, 0 ≤ Y' k x y ∧ Y' k x y ≤ 2 / g ∧ (Y' k x y ≠ 0 → A k x y) := fun k x y => by
    obtain ⟨c0, c1⟩ := R0 k x y
    have h1 := (y1 k x y).trans (mul_le_mul_of_nonneg_right small c0)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have e : 2 / g = 1 / g + 1 / g := by ring
    refine ⟨by linarith, by rw [e]; linarith, fun h => ?_⟩
    by_contra c
    have : scaled (A k) g x y = 0 := by unfold scaled ones; rw [if_neg c, zero_div]
    rw [this] at h2 h3
    exact h (le_antisymm (by linarith) (by linarith))
  let W : Dem L → V → V → ℝ := fun k v w => if h : v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1) then Y' k ⟨v, h.1⟩ ⟨w, h.2⟩ else 0
  have ne : ∀ k v w, W k v w ≠ 0 → ∃ (hv : v ∈ Ex cell vt (k.1, k.2.1)) (hw : w ∈ Ex cell vt (k.1 + 1, k.2.2.1)), A k ⟨v, hv⟩ ⟨w, hw⟩ := fun k v w h => by
    by_cases c : v ∈ Ex cell vt (k.1, k.2.1) ∧ w ∈ Ex cell vt (k.1 + 1, k.2.2.1)
    · exact ⟨c.1, c.2, (yb k _ _).2.2 (by simpa only [W, dif_pos c] using h)⟩
    · exact absurd (dif_neg c) h
  have neY : ∀ k v w, W k v w ≠ 0 → Y k v w ≠ 0 := fun k v w h => by
    obtain ⟨hv, hw, hA⟩ := ne k v w h
    exact (A2 k).sub _ _ hA
  refine ⟨W, fun k => ⟨fun v w h => (hY k).adj _ _ (neY k v w h), fun v w h => (hY k).des _ _ (neY k v w h), fun v w h => (ne k v w h).1, fun v w h => (ne k v w h).2.1,
    fun v w => ?_, fun v w => ?_, ?_⟩, fun k k' v w v' w' h h' hs => ?_⟩
  · simp only [W]; split_ifs
    exacts [(yb k _ _).1, le_rfl]
  · simp only [W]; split_ifs
    exacts [(yb k _ _).2.1, by positivity]
  · have h4 := (y2 k).mono (a' := a4 a) (B' := β + a + 1) (D' := D) (F' := 4) n1 le_rfl le_rfl le_rfl (by norm_num)
    refine (congrArg _ ?_).mp h4
    funext v w
    simp only [W, dif_pos (show (v : V) ∈ _ ∧ (w : V) ∈ _ from ⟨v.2, w.2⟩)]
  · obtain ⟨hv, hw, hA⟩ := ne k v w h
    obtain ⟨hv', hw', hA'⟩ := ne k' v' w' h'
    have key := A1 k ⟨v, hv⟩ ⟨w, hw⟩ k' ⟨v', hv'⟩ ⟨w', hw'⟩ hA hA' hs
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj key
    have h2 := eq_of_heq h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact ⟨rfl, congrArg Subtype.val h3, congrArg Subtype.val h4⟩

end

end Decomp.Reserve
