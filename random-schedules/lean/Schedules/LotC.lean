module

public import Schedules.LotFBlocks
public import Schedules.Process

/-!
# Lot C: theorem 4, first part (no proper sub-factorization of order at least 6)

* `card_stable_le`: crude bound for the probability that a set `W` is stable under a uniform matching;
* `E_pow_count_le`: generating function of the number of rounds which leave `W` stable;
* `Q_event_le`: under `Q`, few rounds leave a common set of size `6, ..., n` stable five times;
* `theoremNoSubfactorization`: colours are cut into `K` blocks, five colours of a sub-factorization lie in five blocks.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

/-! ## Stable sets under one matching -/

/-- `W` is a union of edges. -/
def Stab {V : Type*} (W : Finset V) (σ : Perm V) : Prop := ∀ w ∈ W, σ w ∈ W

instance {V : Type*} [DecidableEq V] (W : Finset V) : DecidablePred (Stab W) := fun σ => by unfold Stab; infer_instance

/-- `(2h-1)(2h-3)... / ((2a-1)(2a-3)...)`, `h` factors. -/
noncomputable def rr : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, h + 1 => (2 * h + 1) / (2 * a + 1) * rr a h

theorem rr_nonneg : ∀ a h, 0 ≤ rr a h
  | _, 0 => by simp [rr]
  | 0, _ + 1 => by simp [rr]
  | a + 1, h + 1 => by rw [rr]; exact mul_nonneg (by positivity) (rr_nonneg a h)

theorem rr_pos : ∀ a h, h ≤ a → 0 < rr a h
  | _, 0, _ => by simp [rr]
  | 0, _ + 1, h => by omega
  | a + 1, h + 1, hh => by rw [rr]; exact mul_pos (by positivity) (rr_pos a h (by omega))

theorem choose_mul_rr : ∀ a h, h ≤ a → ((2 * a).choose (2 * h) : ℝ) * rr a h = a.choose h
  | a, 0, _ => by simp [rr]
  | 0, _ + 1, h => by omega
  | a + 1, h + 1, hh => by
    have ih := choose_mul_rr a h (by omega)
    have h1 : ((2 * a + 1 : ℕ) + 1) * (2 * a + 1).choose (2 * h + 1) = (2 * a + 1 + 1).choose (2 * h + 1 + 1) * (2 * h + 1 + 1) :=
      Nat.add_one_mul_choose_eq _ _
    have h2 : (2 * a + 1) * (2 * a).choose (2 * h) = (2 * a + 1).choose (2 * h + 1) * (2 * h + 1) :=
      Nat.add_one_mul_choose_eq _ _
    have h3 : (a + 1) * a.choose h = (a + 1).choose (h + 1) * (h + 1) := Nat.add_one_mul_choose_eq _ _
    have h1' : (2 * a + 2 : ℝ) * ((2 * a + 1).choose (2 * h + 1) : ℝ) = ((2 * (a + 1)).choose (2 * (h + 1)) : ℝ) * (2 * h + 2) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h1
      push_cast at this ⊢
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, show 2 * (h + 1) = 2 * h + 1 + 1 by ring]
      linarith
    have h2' : (2 * a + 1 : ℝ) * ((2 * a).choose (2 * h) : ℝ) = ((2 * a + 1).choose (2 * h + 1) : ℝ) * (2 * h + 1) := by
      exact_mod_cast h2
    have h3' : (a + 1 : ℝ) * (a.choose h : ℝ) = ((a + 1).choose (h + 1) : ℝ) * (h + 1) := by exact_mod_cast h3
    have p1 : (0 : ℝ) < 2 * a + 1 := by positivity
    have p2 : (0 : ℝ) < h + 1 := by positivity
    rw [rr]
    have e1 : ((2 * (a + 1)).choose (2 * (h + 1)) : ℝ) * ((2 * h + 1) / (2 * a + 1) * rr a h) * (h + 1) =
        (a + 1) * (((2 * a).choose (2 * h) : ℝ) * rr a h) := by
      have e2 : ((2 * (a + 1)).choose (2 * (h + 1)) : ℝ) * (h + 1) = (a + 1) * ((2 * a + 1).choose (2 * h + 1) : ℝ) := by linarith
      have e3 : ((2 * a + 1).choose (2 * h + 1) : ℝ) * ((2 * h + 1) / (2 * a + 1)) = ((2 * a).choose (2 * h) : ℝ) := by
        field_simp; linarith
      calc _ = (((2 * (a + 1)).choose (2 * (h + 1)) : ℝ) * (h + 1)) * ((2 * h + 1) / (2 * a + 1)) * rr a h := by ring
        _ = (a + 1) * (((2 * a + 1).choose (2 * h + 1) : ℝ) * ((2 * h + 1) / (2 * a + 1))) * rr a h := by rw [e2]; ring
        _ = _ := by rw [e3]; ring
    rw [ih, h3'] at e1
    exact mul_right_cancel₀ p2.ne' e1

theorem choose_rr_le_one : ∀ a h, h ≤ a → (a.choose h : ℝ) * rr a h ≤ 1
  | a, 0, _ => by simp [rr]
  | 0, _ + 1, h => by omega
  | a + 1, h + 1, hh => by
    have ih := choose_rr_le_one a h (by omega)
    have h3 : (a + 1) * a.choose h = (a + 1).choose (h + 1) * (h + 1) := Nat.add_one_mul_choose_eq _ _
    have h3' : (a + 1 : ℝ) * (a.choose h : ℝ) = ((a + 1).choose (h + 1) : ℝ) * (h + 1) := by exact_mod_cast h3
    have hle : (h : ℝ) ≤ a := by exact_mod_cast (by omega : h ≤ a)
    have p1 : (0 : ℝ) < 2 * a + 1 := by positivity
    have p2 : (0 : ℝ) < h + 1 := by positivity
    have e1 : ((a + 1).choose (h + 1) : ℝ) = (a + 1) * (a.choose h : ℝ) / (h + 1) := by rw [h3']; field_simp
    have e2 : ((a + 1).choose (h + 1) : ℝ) * rr (a + 1) (h + 1) =
        ((a + 1) * (2 * h + 1)) / ((h + 1) * (2 * a + 1)) * ((a.choose h : ℝ) * rr a h) := by
      rw [e1, rr]; field_simp
    rw [e2]
    refine mul_le_one₀ ?_ (mul_nonneg (Nat.cast_nonneg _) (rr_nonneg _ _)) ih
    rw [div_le_one (by positivity)]; nlinarith

section Host
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem swap_mul_mem_pmE {A : Finset V} {v w : V} {τ : Perm V} (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w)
    (hτ : τ ∈ pm G (A \ {v, w})) : swap v w * τ ∈ pmE G A v w := by
  obtain ⟨h1, h2, h3⟩ := mem_pm.1 hτ
  have hne : v ≠ w := hvw.ne
  have tv : τ v = v := h2 v (by simp)
  have tw : τ w = w := h2 w (by simp)
  have ev : (swap v w * τ) v = w := by rw [Perm.mul_apply, tv, swap_apply_left]
  have ew : (swap v w * τ) w = v := by rw [Perm.mul_apply, tw, swap_apply_right]
  have eo : ∀ z, z ≠ v → z ≠ w → (swap v w * τ) z = τ z ∧ τ z ≠ v ∧ τ z ≠ w := fun z hz hz' => by
    have a : τ z ≠ v := fun e => hz (by rw [← h1 z, e, tv])
    have b : τ z ≠ w := fun e => hz' (by rw [← h1 z, e, tw])
    exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b], a, b⟩
  refine mem_filter.2 ⟨mem_pm.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ev⟩
  · by_cases hzv : z = v
    · rw [hzv, ev, ew]
    by_cases hzw : z = w
    · rw [hzw, ew, ev]
    obtain ⟨e, a, b⟩ := eo z hzv hzw
    rw [e, (eo _ a b).1, h1]
  · have hzv : z ≠ v := fun e => hz (e ▸ hv)
    have hzw : z ≠ w := fun e => hz (e ▸ hw)
    rw [(eo z hzv hzw).1]
    exact h2 z fun h => hz (Finset.mem_sdiff.1 h).1
  · by_cases hzv : z = v
    · rw [hzv, ev]; exact hvw
    by_cases hzw : z = w
    · rw [hzw, ew]; exact hvw.symm
    rw [(eo z hzv hzw).1]
    exact h3 z (Finset.mem_sdiff.2 ⟨hz, by simp [hzv, hzw]⟩)

/-- Crude bound for the number of matchings of `A` which leave `W` stable. -/
theorem card_stable_le {d S₀ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ s : ℕ, S₀ ≤ s → (s : ℝ) - 1 ≤ c * ((s - 2 - 2 * d : ℕ) : ℝ)) :
    ∀ (h a : ℕ) (A W : Finset V), W ⊆ A → W.card = 2 * h → A.card = 2 * a → S₀ + 2 * h ≤ 2 * a + 2 →
      (∀ v ∈ A, (miss G A v).card ≤ d) →
      (((pm G A).filter (Stab W)).card : ℝ) ≤ c ^ h * rr a h * (pm G A).card := by
  intro h
  induction h with
  | zero =>
    intro a A W _ hW _ _ _
    simp only [pow_zero, one_mul, rr]
    exact_mod_cast card_filter_le _ _
  | succ h ih =>
    intro a A W hWA hW hA hSa hd
    obtain ⟨v, hv⟩ : W.Nonempty := card_pos.1 (by omega)
    have hvA := hWA hv
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := card_le_card hWA; omega⟩
    -- split according to the partner of `v`
    have h1 : ((pm G A).filter (Stab W)).card = ∑ w ∈ W.erase v, ((pmE G A v w).filter (Stab W)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun σ : Perm V => σ v) (t := W.erase v)]
      · refine sum_congr rfl fun w _ => ?_
        congr 1; ext σ
        simp only [pmE, mem_filter]; tauto
      · intro σ hσ
        obtain ⟨hp, hs⟩ := mem_filter.1 hσ
        exact mem_erase.2 ⟨((mem_pm.1 hp).2.2 v hvA).ne', hs v hv⟩
    have h2 : ∀ w ∈ W.erase v, (((pmE G A v w).filter (Stab W)).card : ℝ) * (2 * b + 1) ≤
        c * (c ^ h * rr b h) * (pm G A).card := by
      intro w hw
      obtain ⟨hwv, hwW⟩ := mem_erase.1 hw
      have hwA := hWA hwW
      by_cases hadj : G.Adj v w
      swap
      · have : pmE G A v w = ∅ := eq_empty_of_forall_notMem fun σ hσ => hadj (adj_of_pmE hvA hσ)
        rw [this]; simp only [filter_empty, card_empty, Nat.cast_zero, zero_mul]
        have := rr_nonneg b h
        positivity
      -- remove the edge
      have himg : (pm G (A \ {v, w})).image (fun τ => swap v w * τ) = pmE G A v w := by
        refine eq_of_subset_of_card_le (fun σ hσ => ?_) ?_
        · obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hσ
          exact swap_mul_mem_pmE hvA hwA hadj hτ
        · rw [card_pmE hvA hwA hadj, card_image_of_injective _ (mul_right_injective _)]
      have h3 : ((pmE G A v w).filter (Stab W)).card ≤ ((pm G (A \ {v, w})).filter (Stab (W \ {v, w}))).card := by
        rw [← himg, filter_image, card_image_of_injective _ (mul_right_injective _)]
        refine card_le_card fun τ hτ => ?_
        obtain ⟨hp, hs⟩ := mem_filter.1 hτ
        refine mem_filter.2 ⟨hp, fun z hz => ?_⟩
        obtain ⟨hzW, hz2⟩ := Finset.mem_sdiff.1 hz
        have hm := pm_apply_mem hp (Finset.mem_sdiff.2 ⟨hWA hzW, hz2⟩)
        have hm2 := (Finset.mem_sdiff.1 hm).2
        have hs := hs z hzW
        rw [mem_insert, mem_singleton, not_or] at hm2
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hm2.1 hm2.2] at hs
        exact Finset.mem_sdiff.2 ⟨hs, by simp [hm2]⟩
      have cA : (A \ {v, w}).card = 2 * b := by
        have : ({v, w} : Finset V) ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset this, card_pair hwv.symm]; omega
      have cW : (W \ {v, w}).card = 2 * h := by
        have : ({v, w} : Finset V) ⊆ W := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset this, card_pair hwv.symm]; omega
      have h4 := ih b (A \ {v, w}) (W \ {v, w}) (sdiff_subset_sdiff hWA subset_rfl) cW cA (by omega) fun z hz =>
        (card_le_card (filter_subset_filter _ (sdiff_subset (s := A) (t := {v, w})))).trans (hd z (Finset.mem_sdiff.1 hz).1)
      rw [← card_pmE hvA hwA hadj] at h4
      have h5 : ((pmE G A v w).card : ℝ) * ((A.card - 2 - 2 * d : ℕ) : ℝ) ≤ (pm G A).card := by
        exact_mod_cast card_pmE_mul_le hvA hwA hd
      have h6 := hS A.card (by omega)
      have e : (A.card : ℝ) - 1 = 2 * b + 1 := by rw [hA]; push_cast; ring
      rw [e] at h6
      have h7 : 0 ≤ c ^ h * rr b h := mul_nonneg (pow_nonneg hc h) (rr_nonneg b h)
      calc _ ≤ c ^ h * rr b h * (pmE G A v w).card * (2 * b + 1) := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ h4) (by positivity)
            exact_mod_cast h3
        _ ≤ c ^ h * rr b h * (pmE G A v w).card * (c * ((A.card - 2 - 2 * d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg h7 (Nat.cast_nonneg _))
        _ = c * (c ^ h * rr b h) * ((pmE G A v w).card * ((A.card - 2 - 2 * d : ℕ) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc h7)
    have p1 : (0 : ℝ) < 2 * b + 1 := by positivity
    have h3 : (((pm G A).filter (Stab W)).card : ℝ) * (2 * b + 1) ≤ (2 * h + 1) * (c * (c ^ h * rr b h) * (pm G A).card) := by
      rw [h1]; push_cast
      rw [sum_mul]
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem hv, hW, nsmul_eq_mul, show 2 * (h + 1) - 1 = 2 * h + 1 by omega]
      push_cast; ring
    rw [← le_div_iff₀ p1] at h3
    refine h3.trans (le_of_eq ?_)
    rw [rr, pow_succ]; field_simp

end Host

/-! ## Many rounds of the process -/

variable {N : ℕ}

theorem mean_stab_le {h : List (Perm (Fin N))} (hh : Sched h) (s : Sizes N h.length) (hev : Even N) {n k d : ℕ}
    (hN : N = 2 * n) (hd : h.length ≤ d) (W : Finset (Fin N)) (hW : W.card = 2 * k) {S₀ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ s : ℕ, S₀ ≤ s → (s : ℝ) - 1 ≤ c * ((s - 2 - 2 * d : ℕ) : ℝ)) (hk : S₀ + 2 * k ≤ 2 * n + 2) :
    (qKern N).mean (fun a => if Stab W a then (1 : ℝ) else 0) h ≤ c ^ k * rr n k := by
  have hne := nextSet_nonempty hh s hev
  rw [mean_qKern hne, sum_boole]
  have hpos : (0 : ℝ) < (nextSet h).card := by exact_mod_cast card_pos.2 hne
  rw [div_le_iff₀ hpos]
  exact card_stable_le hc hS k n univ W (subset_univ _) hW (by rw [card_univ, Fintype.card_fin, hN]) hk
    fun v _ => (card_miss_le (isHost_of_sched hh) v).trans hd

/-- Generating function of the number of rounds which leave `W` stable. -/
theorem E_pow_count_le {T : ℕ} (s : Sizes N T) (hev : Even N) (W : Finset (Fin N)) {p z : ℝ} (hp : 0 ≤ p) (hz : 1 ≤ z)
    (H : ∀ h : List (Perm (Fin N)), Sched h → h.length < T →
      (qKern N).mean (fun a => if Stab W a then (1 : ℝ) else 0) h ≤ p) :
    ∀ n ≤ T, (qKern N).E n (fun h => z ^ h.countP (Stab W)) [] ≤ Real.exp (n * (z * p)) := by
  intro n
  induction n with
  | zero => intro _; simp [Kern.E_zero]
  | succ n ih =>
    intro hn
    rw [Kern.E_succ_real]
    calc _ ≤ (qKern N).E n (fun h => Real.exp (z * p) * z ^ h.countP (Stab W)) [] := by
          refine E_mono_sched s hev n _ _ [] sched_nil (by simp; omega) fun h hh hl => ?_
          have hl : h.length < T := by simp at hl; omega
          have e : (fun a => z ^ (h ++ [a]).countP (Stab W)) = fun a => z ^ h.countP (Stab W) +
              z ^ h.countP (Stab W) * (z - 1) * if Stab W a then 1 else 0 := by
            funext a
            rw [List.countP_append, pow_add]
            by_cases ha : Stab W a
            · simp [ha]; ring
            · simp [ha]
          rw [e, Kern.mean_add, Kern.mean_const, Kern.mean_mul]
          have h1 := H h hh hl
          have h2 : 0 ≤ z ^ h.countP (Stab W) := by positivity
          have h3 := Real.add_one_le_exp (z * p)
          calc _ ≤ z ^ h.countP (Stab W) + z ^ h.countP (Stab W) * (z - 1) * p := by
                have : 0 ≤ z ^ h.countP (Stab W) * (z - 1) := mul_nonneg h2 (by linarith)
                gcongr
            _ ≤ z ^ h.countP (Stab W) * (z * p + 1) := by nlinarith [mul_nonneg h2 hp]
            _ ≤ z ^ h.countP (Stab W) * Real.exp (z * p) := mul_le_mul_of_nonneg_left h3 h2
            _ = _ := mul_comm _ _
      _ ≤ Real.exp (z * p) * Real.exp (n * (z * p)) := by
          rw [Kern.E_mul]
          exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Five stable rounds among the first `T`. -/
theorem E_five_le {T : ℕ} (s : Sizes N T) (hev : Even N) (hT : 0 < T) (W : Finset (Fin N)) {p : ℝ} (hp : 0 < p)
    (H : ∀ h : List (Perm (Fin N)), Sched h → h.length < T →
      (qKern N).mean (fun a => if Stab W a then (1 : ℝ) else 0) h ≤ p) :
    (qKern N).E T (fun h => if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) [] ≤ 3 * (T * p) ^ 5 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hTp : 0 < T * p := by positivity
  rcases le_total (T * p) 1 with h1 | h1
  · set z := 1 / (T * p) with hz
    have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hTp]; linarith
    have hz0 : 0 < z := by linarith
    have h2 := E_pow_count_le s hev W hp.le hz1 H T le_rfl
    have e1 : (T : ℝ) * (z * p) = 1 := by rw [hz]; field_simp
    rw [e1] at h2
    calc _ ≤ (qKern N).E T (fun h => (T * p) ^ 5 * z ^ h.countP (Stab W)) [] := by
          refine Kern.E_mono _ fun h _ => ?_
          split_ifs with h5
          · have e2 : (T * p) ^ 5 * z ^ 5 = 1 := by rw [← mul_pow, hz]; field_simp
            rw [← e2]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 h5) (by positivity)
          · positivity
      _ ≤ (T * p) ^ 5 * Real.exp 1 := by rw [Kern.E_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (T * p) ^ 5 * 3 := by gcongr; exact Real.exp_one_lt_three.le
      _ = _ := mul_comm _ _
  · calc _ ≤ (qKern N).E T (fun _ => (1 : ℝ)) [] := by
          refine Kern.E_mono _ fun h _ => ?_
          split_ifs <;> norm_num
      _ = 1 := Kern.E_const _ _ _ _
      _ ≤ _ := by have := one_le_pow₀ h1 (n := 5); linarith

/-! ## Binomial estimates -/

theorem two_pow_le_choose : ∀ (h n : ℕ), 2 * h ≤ n → 2 ^ h ≤ n.choose h
  | 0, n, _ => by simp
  | h + 1, 0, hh => by omega
  | h + 1, n + 1, hh => by
    have ih := two_pow_le_choose h n (by omega)
    have h3 : (n + 1) * n.choose h = (n + 1).choose (h + 1) * (h + 1) := Nat.add_one_mul_choose_eq _ _
    refine Nat.le_of_mul_le_mul_right (c := h + 1) ?_ (Nat.succ_pos h)
    rw [← h3, pow_succ]
    calc 2 ^ h * 2 * (h + 1) = (2 * (h + 1)) * 2 ^ h := by ring
      _ ≤ (n + 1) * n.choose h := Nat.mul_le_mul hh ih

theorem choose_three_le {n h : ℕ} (h3 : 3 ≤ h) (hh : 2 * h ≤ n) : n.choose 3 ≤ n.choose h := by
  induction h, h3 using Nat.le_induction with
  | base => exact le_rfl
  | succ h h3 ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem cube_le_choose_three {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ 3 / 24 ≤ n.choose 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : (m + 4).choose 3 * 6 = (m + 4) * (m + 3) * (m + 2) := by
    have := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at this
    have e1 : m + 4 - 2 = m + 2 := by omega
    have e2 : m + 4 - 1 = m + 3 := by omega
    rw [e1, e2] at this
    simp only [Nat.sub_zero, mul_one, Nat.succ_eq_add_one, Nat.zero_add] at this
    ring_nf at this ⊢
    omega
  have h2 : ((m + 4).choose 3 : ℝ) * 6 = (m + 4) * (m + 3) * (m + 2) := by exact_mod_cast h1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith [mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm]

/-- The bad event: a set of size `6, 8, ..., ≤ n`, stable under five rounds of the list. -/
def Bad (n : ℕ) (h : List (Perm (Fin (2 * n)))) : Prop :=
  ∃ k ∈ Icc 3 (n / 2), ∃ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k), 5 ≤ h.countP (Stab W)

open scoped Classical in
/-- Under `Q` the bad event has probability `O(1 / n)`. -/
theorem Q_event_le {n T : ℕ} (hn : 5000000000 ≤ n) (hT : 0 < T) (hT2 : 1000 * T ≤ 2 * n) :
    (qKern (2 * n)).E T (fun h => if Bad n h then (1 : ℝ) else 0) [] ≤ 6912 / n := by
  have s : Sizes (2 * n) T := ⟨by omega, hT2⟩
  have hev : Even (2 * n) := even_two_mul n
  have hnR : (5000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hTR : (1000 * T : ℝ) ≤ 2 * n := by exact_mod_cast hT2
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set c : ℝ := 21 / 20 with hc
  have hS : ∀ s : ℕ, n + 2 ≤ s → (s : ℝ) - 1 ≤ c * ((s - 2 - 2 * T : ℕ) : ℝ) := by
    intro s hs
    have h1 : (n + 2 : ℝ) ≤ s := by exact_mod_cast hs
    have h2 : ((s - 2 - 2 * T : ℕ) : ℝ) = s - 2 - 2 * T := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2, hc]; linarith
  set B := (n.choose 3 : ℝ) with hB
  have hB1 : (n : ℝ) ^ 3 / 24 ≤ B := cube_le_choose_three (by omega)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  -- one size
  have hone : ∀ k ∈ Icc 3 (n / 2), ∀ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
      (qKern (2 * n)).E T (fun h => if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) [] ≤ 3 * (T * (c ^ k * rr n k)) ^ 5 := by
    intro k hk W hW
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have hWc := (mem_powersetCard.1 hW).2
    refine E_five_le s hev hT W (mul_pos (by positivity) (rr_pos n k (by omega))) fun h hh hl => ?_
    exact mean_stab_le hh ⟨s.large, by have := s.small; omega⟩ hev rfl hl.le W hWc (by norm_num [hc]) hS (by omega)
  have hsize : ∀ k ∈ Icc 3 (n / 2), ∑ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
      (qKern (2 * n)).E T (fun h => if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) [] ≤ 3 * T ^ 5 / B ^ 2 * (3 / 4) ^ k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have hkn : k ≤ n := by omega
    refine (sum_le_sum (hone k hk)).trans ?_
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    set b := (n.choose k : ℝ) with hb
    have b1 : B ≤ b := by
      rw [hB, hb]; exact_mod_cast choose_three_le hk1 (by omega : 2 * k ≤ n)
    have b2 : (2 : ℝ) ^ k ≤ b := by
      rw [hb]; exact_mod_cast two_pow_le_choose k n (by omega)
    have hb0 : 0 < b := hB0.trans_le b1
    have r0 := rr_nonneg n k
    have r1 : rr n k ≤ 1 / b := by rw [le_div_iff₀ hb0, mul_comm]; exact choose_rr_le_one n k hkn
    have r2 : ((2 * n).choose (2 * k) : ℝ) * rr n k = b := choose_mul_rr n k hkn
    have hc5 : (c ^ 5) ^ k ≤ (3 / 2) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num [hc]) k
    calc _ = 3 * T ^ 5 * (c ^ 5) ^ k * ((((2 * n).choose (2 * k) : ℝ) * rr n k) * rr n k ^ 4) := by
          rw [← pow_mul, mul_comm 5 k, pow_mul c k 5]; ring
      _ ≤ 3 * T ^ 5 * (3 / 2) ^ k * (b * (1 / b) ^ 4) := by rw [r2]; gcongr
      _ = 3 * T ^ 5 * (3 / 2) ^ k * (1 / (b * b * b)) := by field_simp
      _ ≤ 3 * T ^ 5 * (3 / 2) ^ k * (1 / (B * B * 2 ^ k)) := by gcongr
      _ = _ := by
          have : (3 / 4 : ℝ) ^ k = (3 / 2) ^ k / 2 ^ k := by rw [← div_pow]; norm_num
          rw [this]; field_simp
  calc _ ≤ (qKern (2 * n)).E T (fun h => ∑ k ∈ Icc 3 (n / 2), ∑ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
        if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) [] := by
        refine Kern.E_mono _ fun h _ => ?_
        have h0 : ∀ (k : ℕ) (W : Finset (Fin (2 * n))), (0 : ℝ) ≤ if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0 := fun _ W => by split_ifs <;> norm_num
        split_ifs with hbad
        · obtain ⟨k, hk, W, hW, h5⟩ := hbad
          have h1 := single_le_sum (f := fun W : Finset (Fin (2 * n)) => if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0)
            (fun W _ => h0 k W) hW
          have h2 := single_le_sum (f := fun k => ∑ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
            if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) (fun k _ => sum_nonneg fun W _ => h0 k W) hk
          simp only [if_pos h5] at h1
          exact h1.trans h2
        · exact sum_nonneg fun k _ => sum_nonneg fun W _ => h0 k W
    _ = ∑ k ∈ Icc 3 (n / 2), ∑ W ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
        (qKern (2 * n)).E T (fun h => if 5 ≤ h.countP (Stab W) then (1 : ℝ) else 0) [] := by simp only [Kern.E_sum]
    _ ≤ ∑ k ∈ Icc 3 (n / 2), 3 * T ^ 5 / B ^ 2 * (3 / 4) ^ k := sum_le_sum hsize
    _ ≤ 3 * T ^ 5 / B ^ 2 * 4 := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum_of_subset_of_nonneg (t := range (n / 2 + 1)) (fun k hk => by
          rw [mem_range]; have := (mem_Icc.1 hk).2; omega) fun _ _ _ => by positivity).trans ?_
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (3 / 4) ^ (n / 2 + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
    _ ≤ 3 * n ^ 5 / (n ^ 3 / 24) ^ 2 * 4 := by
        have : (T : ℝ) ≤ n := by linarith
        gcongr
    _ = _ := by field_simp; norm_num

/-! ## Sub-factorizations -/

/-- A stable set of a fixed-point-free involution has even size. -/
theorem even_card_of_stab {W : Finset (Fin N)} {σ : Perm (Fin N)} (hσ : Sequential.IsMatching σ) (h : Stab W σ) :
    Even W.card := by
  have h1 : ∑ _v ∈ W, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => σ v) (fun _ _ => by decide) (fun v _ _ => hσ.1 v) (fun v hv => h v hv) fun v _ => hσ.2 v
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

/-- A proper sub-factorization covers at most half of the vertices. -/
theorem two_mul_card_le {F : Fin (N - 1) → Perm (Fin N)} (hF : Sequential.IsOneFactorization F) {W : Finset (Fin N)}
    {C : Finset (Fin (N - 1))} (h : IsSubfactorization F W C) (hW : W.card < N) : 2 * W.card ≤ N := by
  classical
  obtain ⟨hC, hs⟩ := h
  obtain ⟨c', hc'⟩ : ∃ c', c' ∉ C := by
    by_contra hcon
    push Not at hcon
    have h1 : C = univ := eq_univ_iff_forall.2 hcon
    rw [h1, card_univ, Fintype.card_fin] at hC; omega
  -- the colours of `C` cover the pairs of `W`
  have hout : ∀ v ∈ W, F c' v ∉ W := by
    intro v hv hmem
    have hinj : Set.InjOn (fun c => F c v) C := fun a _ b _ e =>
      (hF.2 v (F b v) ((hF.1 b).1 v).symm).unique e rfl
    have himg : C.image (fun c => F c v) = W.erase v := by
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hw
        exact mem_erase.2 ⟨(hF.1 c).1 v, hs c hc v hv⟩
      · rw [card_erase_of_mem hv, card_image_of_injOn hinj]; omega
    have h1 : F c' v ∈ C.image (fun c => F c v) := by
      rw [himg]; exact mem_erase.2 ⟨(hF.1 c').1 v, hmem⟩
    obtain ⟨c, hc, e⟩ := mem_image.1 h1
    have : c = c' := (hF.2 v (F c' v) ((hF.1 c').1 v).symm).unique e rfl
    exact hc' (this ▸ hc)
  have h2 : (W.image (F c')).card = W.card := card_image_of_injective _ (F c').injective
  have h3 : Disjoint W (W.image (F c')) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw'
    exact hout v hv hw
  have h4 := card_le_card (subset_univ (W ∪ W.image (F c')))
  rw [card_union_of_disjoint h3, h2, card_univ, Fintype.card_fin] at h4
  omega

theorem countP_ofFn {α : Type*} (P : α → Prop) [DecidablePred P] : ∀ (T : ℕ) (f : Fin T → α),
    (List.ofFn f).countP P = (univ.filter fun i => P (f i)).card := by
  intro T
  induction T with
  | zero => intro f; simp
  | succ T ih =>
    intro f
    rw [List.ofFn_succ, List.countP_cons, ih, card_filter, card_filter, Fin.sum_univ_succ, add_comm]
    simp

/-- Colours whose block belongs to `J`. -/
def blockSet (K D : ℕ) (J : Finset ℕ) : Finset (Fin D) := univ.filter fun c => (c : ℕ) % K ∈ J

theorem card_blockSet_le {K n : ℕ} (hK : 0 < K) (J : Finset ℕ) :
    (blockSet K (2 * n - 1) J).card * K ≤ J.card * (2 * n + K) := by
  classical
  have h1 : (blockSet K (2 * n - 1) J).card = ∑ a : Fin K, if (a : ℕ) ∈ J then sz K (2 * n - 1) a else 0 := by
    unfold blockSet
    rw [card_filter, Fin.sum_univ_eq_sum_range fun c => if c % K ∈ J then 1 else 0, sum_blocks hK]
    refine sum_congr rfl fun a _ => ?_
    have h2 : ∀ i, ((a : ℕ) + i * K) % K = a := fun i => by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
    simp only [h2]
    split_ifs <;> simp
  rw [h1, ← sum_filter, sum_mul]
  calc _ ≤ ∑ _a ∈ univ.filter (fun a : Fin K => (a : ℕ) ∈ J), (2 * n + K) := sum_le_sum fun a _ => sz_mul_le a.2
    _ = (univ.filter (fun a : Fin K => (a : ℕ) ∈ J)).card * (2 * n + K) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ?_
        rw [← card_map Fin.valEmbedding]
        refine card_le_card fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
        exact (mem_filter.1 ha).2

/-- Any small set of colours can be placed at the beginning. -/
theorem exists_perm_begin {D T : ℕ} (hT : T ≤ D) (S : Finset (Fin D)) (hS : S.card ≤ T) :
    ∃ ρ : Perm (Fin D), ∀ c ∈ S, ∃ i : Fin T, ρ ⟨i, i.2.trans_le hT⟩ = c := by
  let p : Fin S.card ↪ Fin D := ⟨fun i => ⟨i, i.2.trans_le (hS.trans hT)⟩, fun i j h => Fin.ext (by simpa using h)⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_comp p (S.orderEmbOfFin rfl).toEmbedding
  refine ⟨ρ, fun c hc => ?_⟩
  obtain ⟨i, hi⟩ : c ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hc
  exact ⟨⟨i, i.2.trans_le hS⟩, (hρ i).trans hi⟩

/-- A sub-factorization is seen by the first `T` rounds after one of finitely many permutations of the colours. -/
theorem exists_bad {n K T : ℕ} (hK : 0 < K) (hT : T ≤ 2 * n - 1) (hsz : 5 * (2 * n + K) ≤ T * K)
    (ρ : Finset ℕ → Perm (Fin (2 * n - 1)))
    (hρ : ∀ J : Finset ℕ, J.card ≤ 5 → ∀ c ∈ blockSet K (2 * n - 1) J, ∃ i : Fin T, ρ J ⟨i, i.2.trans_le hT⟩ = c)
    {F : Fin (2 * n - 1) → Perm (Fin (2 * n))} (hF : Sequential.IsOneFactorization F)
    (h : ∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) :
    ∃ J ∈ (range K).powerset, Bad n (rounds T (F ∘ ρ J)) := by
  classical
  obtain ⟨W, C, hW6, hWn, hsub⟩ := h
  have hhalf := two_mul_card_le hF hsub hWn
  obtain ⟨C₅, hC5, hc5⟩ := exists_subset_card_eq (s := C) (n := 5) (by have := hsub.1; omega)
  obtain ⟨c₀, hc₀⟩ : C₅.Nonempty := card_pos.1 (by omega)
  obtain ⟨k, hk⟩ := even_card_of_stab (hF.1 c₀) (hsub.2 c₀ (hC5 hc₀))
  let J : Finset ℕ := C₅.image fun c : Fin (2 * n - 1) => (c : ℕ) % K
  have hJ : J.card ≤ 5 := card_image_le.trans hc5.le
  refine ⟨J, mem_powerset.2 fun x hx => ?_, k, mem_Icc.2 ⟨by omega, by omega⟩, W,
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩, ?_⟩
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ hK)
  · unfold rounds
    rw [countP_ofFn, ← hc5]
    -- each of the five colours is one of the first rounds
    have hT0 : T ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hsz; omega
    have : Nonempty (Fin T) := ⟨⟨0, Nat.pos_of_ne_zero hT0⟩⟩
    choose! i hi using hρ J hJ
    have hmem : ∀ c ∈ C₅, c ∈ blockSet K (2 * n - 1) J := fun c hc =>
      mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨c, hc, rfl⟩⟩
    refine card_le_card_of_injOn i (fun c hc => ?_) fun a ha b hb hab => ?_
    · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h1 : ext (F ∘ ρ J) (i c) = F c := by
        rw [ext_of_lt _ ((i c).2.trans_le hT), Function.comp_apply, hi c (hmem c hc)]
      rw [h1]
      exact hsub.2 c (hC5 hc)
    · rw [← hi a (hmem a ha), ← hi b (hmem b hb), hab]

/-- **Theorem 4, first part.** -/
theorem theoremNoSubfactorization : TheoremNoSubfactorization := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 10000 := ⟨_, rfl⟩
  have hK0 : 0 < K := by omega
  unfold TheoremNoSubfactorization
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ((range K).powerset.card : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨n₀, hn₀⟩ := transfer (ε := ε / (2 * (M + 1))) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (6912 * (2 * (M + 1)) / ε)
  refine ⟨max (max n₀ n₁) 5000000000, fun n hn => ?_⟩
  have hnl : 5000000000 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hne, htr⟩ := hn₀ n (by omega)
  -- the first rounds
  obtain ⟨T, hTdef⟩ : ∃ T, T = 2 * n / 1000 := ⟨_, rfl⟩
  have hT1 : 1000 * T ≤ 2 * n := by omega
  have hT2 : 2 * n < 1000 * (T + 1) := by omega
  have hTn : T ≤ 2 * n - 1 := by omega
  have hsz : 5 * (2 * n + K) ≤ T * K := by
    have h10 : 5 * (2 * n + 10000) ≤ T * 10000 := by linarith
    rwa [← hK] at h10
  have hρ : ∀ J : Finset ℕ, ∃ ρ : Perm (Fin (2 * n - 1)), J.card ≤ 5 → ∀ c ∈ blockSet K (2 * n - 1) J,
      ∃ i : Fin T, ρ ⟨i, i.2.trans_le hTn⟩ = c := by
    intro J
    by_cases hJ : J.card ≤ 5
    · have h1 := card_blockSet_le (n := n) hK0 J
      have h2 : (blockSet K (2 * n - 1) J).card ≤ T := by
        refine Nat.le_of_mul_le_mul_right (h1.trans (le_trans ?_ hsz)) hK0
        exact Nat.mul_le_mul_right _ hJ
      obtain ⟨ρ, hρ⟩ := exists_perm_begin hTn _ h2
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨1, fun h => absurd h hJ⟩
  choose ρ hρ using hρ
  let f : List (Perm (Fin (2 * n))) → ℝ := fun h => if Bad n h then 1 else 0
  have hf0 : ∀ h, 0 ≤ f h := fun h => by simp only [f]; split_ifs <;> norm_num
  have hc0 : (0 : ℝ) ≤ ((factorizations (2 * n)).card : ℝ)⁻¹ := by positivity
  -- union over the choices of blocks
  have h1 : prob (2 * n) (fun F => ∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) ≤
      ∑ J ∈ (range K).powerset, EU (2 * n) fun F => f (rounds T (F ∘ ρ J)) := by
    have e : prob (2 * n) (fun F => ∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) =
        ((factorizations (2 * n)).card : ℝ)⁻¹ * ∑ F ∈ factorizations (2 * n),
          if (∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) then (1 : ℝ) else 0 := by
      unfold prob
      rw [sum_boole, div_eq_inv_mul]
      congr 3
      ext F; simp
    rw [e]
    simp only [EU, smul_eq_mul]
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun F hF => ?_) hc0
    split_ifs with h
    · obtain ⟨J, hJ, hbad⟩ := exists_bad hK0 hTn hsz ρ hρ (mem_factorizations.1 hF) h
      have h2 := single_le_sum (f := fun J => f (rounds T (F ∘ ρ J))) (fun J _ => hf0 _) hJ
      have h3 : f (rounds T (F ∘ ρ J)) = 1 := if_pos hbad
      simp only [h3] at h2
      exact h2
    · exact sum_nonneg fun J _ => hf0 _
  have h2 : ∀ J, EU (2 * n) (fun F => f (rounds T (F ∘ ρ J))) = EU (2 * n) fun F => f (rounds T F) := fun J =>
    EU_comp_perm (ρ J) fun F => f (rounds T F)
  simp only [h2, sum_const, nsmul_eq_mul] at h1
  have h3 := htr T (by omega) f fun h => by
    rw [Real.norm_of_nonneg (hf0 h)]; simp only [f]; split_ifs <;> norm_num
  have h4 : (qKern (2 * n)).E T f [] ≤ 6912 / n := by
    have := Q_event_le hnl (by omega : 0 < T) hT1
    convert this
  have h5 : (6912 : ℝ) / n < ε / (2 * (M + 1)) := by
    have h6 : 6912 * (2 * (M + 1)) / ε < n := hn₁.trans_le (by exact_mod_cast (by omega : n₁ ≤ n))
    rw [div_lt_iff₀ hε] at h6
    rw [div_lt_div_iff₀ hnR (by positivity)]; linarith
  have h7 : EU (2 * n) (fun F => f (rounds T F)) ≤ 2 * (ε / (2 * (M + 1))) := by
    have := (abs_le.1 (Real.norm_eq_abs _ ▸ h3)).2
    linarith
  have h8 : 0 ≤ prob (2 * n) (fun F => ∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) := by
    unfold prob; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h8]
  calc _ ≤ M * (2 * (ε / (2 * (M + 1)))) := h1.trans (mul_le_mul_of_nonneg_left h7 hM0)
    _ = ε * (M / (M + 1)) := by field_simp
    _ < ε * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hε
    _ = ε := mul_one _

end Schedules
