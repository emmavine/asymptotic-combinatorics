module

public import Splitting.SmallRoom
public import Splitting.Absorb
public import Splitting.Crossing.Run
public import Splitting.Crossing.Large

@[expose] public section

/-! # The one-sided inequality for every large Latin square -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Crossing
open ProperPlex.LatinParity (line mem_line)

variable {n r : ℕ} {L : Square n} {X : Finset (Fin 3 × Fin n)} {G : Finset (Fin n × Fin n)}

/-- Powers of the scale, in the integers. -/
theorem power_step (hs : Scale n r) {c i k : ℕ} (hc : c ≤ 1000) (h : i < k) :
    c * r ^ i ≤ r ^ k := hs.pow_step (hc.trans hs.large) h

section
variable [NeZero n] (d : Labels (Fin n × Fin n) n)

/-- Sizes of all exceptional sets, when no label is frequent. -/
theorem sizes_of_rare (hs : Scale n r) (hK : (∑ e, |d.j e|) ≤ (n * (8 * r ^ 50) : ℕ))
    (hrare : ∀ a t, d.mult a t ≤ r ^ 60) :
    d.Sizes (r ^ 5) (8 * r ^ 50) (r ^ 60) (r ^ 470) (r ^ 130)
      (r ^ 492 + r ^ 246 * (n / r ^ 419)) (n / r ^ 419) (r ^ 246) := by
  have hr := hs.large
  have hp (i : ℕ) : 0 < r ^ i := Nat.pow_pos hs.r_pos
  have hmult : ∀ a t, (univ.filter fun x => d.ψ a x = t).card ≤ r ^ 60 := hrare
  refine ⟨hK, hmult, ?_, ?_, ?_, ?_, hp _, fun a => ?_, fun c => ?_, ?_, Nat.le_add_left _ _⟩
  · exact (show 8 ≤ r by omega).trans (Nat.le_self_pow (by decide) r)
  · exact hs.pow_budget (by omega) (by decide)
  · calc
      _ = 256 * r ^ 50 := by ring
      _ ≤ n := hs.pow_budget (by omega) (by decide)
  · calc
      _ = 64 * r ^ 110 := by ring
      _ ≤ n := hs.pow_budget (by omega) (by decide)
  · refine (d.nearLetters_card hK (r ^ 5) (r ^ 130) a (hmult a)).trans ?_
    calc
      _ ≤ r ^ 5 * (8 * r ^ 50) * (3 * r ^ 130) * r ^ 60 := by
        have := hp 130
        gcongr
        omega
      _ = 24 * r ^ 245 := by ring
      _ ≤ _ := power_step hs (by norm_num) (by decide)
  · rw [Nat.le_div_iff_mul_le (hp _)]
    apply Nat.le_of_mul_le_mul_right _ (hp 51)
    have h₁ := d.heavy_card hK (r ^ 470) c
    calc
      _ = r ^ 470 * (d.heavy (r ^ 470) c).card := by ring
      _ ≤ n * (8 * r ^ 50) := h₁
      _ ≤ n * r ^ 51 := Nat.mul_le_mul_left _ (power_step hs (by norm_num) (by decide))
  · exact (le_of_eq (by ring)).trans (Nat.le_add_right _ _)

/-- Arithmetic of the error term. -/
theorem error_budget (hs : Scale n r) :
    (3 * (r ^ 130 * ((n / r ^ 419) * (8 * r ^ 50))) +
      30 * ((r ^ 5 * (8 * r ^ 50)) * (r ^ 130 * (8 * r ^ 50) + n * (8 * r ^ 50)) +
        r ^ 130 * (r ^ 130 * (r ^ 492 + r ^ 246 * (n / r ^ 419))))) * r ^ 16 ≤
      r ^ 130 * (2 * n) := by
  have hp (i : ℕ) : 0 < r ^ i := Nat.pow_pos hs.r_pos
  set h := n / r ^ 419
  have hh : h * r ^ 419 ≤ n := Nat.div_mul_le_self n _
  have hhp (i : ℕ) (hi : i ≤ 418) : 1000 * (h * r ^ i) ≤ n := by
    calc
      _ = h * (1000 * r ^ i) := by ring
      _ ≤ h * r ^ 419 := Nat.mul_le_mul_left _ (power_step hs le_rfl (by omega))
      _ ≤ n := hh
  have b₁ : 24 * (h * r ^ 66) ≤ n := by have := hhp 66 (by decide); omega
  have b₂ : 1920 * r ^ 121 ≤ n := by
    have h₁ := power_step hs (show 1000 ≤ 1000 from le_rfl) (show 121 < 122 by decide)
    have h₂ := hs.pow_budget hs.large (show 122 < 1000 by decide)
    omega
  have b₃ : 4 * (1920 * (n * r ^ 121)) ≤ r ^ 130 * n := by
    have h₁ := power_step hs (show 1000 ≤ 1000 from le_rfl) (show 121 < 122 by decide)
    have h₂ := power_step hs (show 1000 ≤ 1000 from le_rfl) (show 122 < 130 by decide)
    calc
      _ = n * (7680 * r ^ 121) := by ring
      _ ≤ n * r ^ 130 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b₄ : 30 * (r ^ 638 + h * r ^ 392) ≤ n := by
    have h₁ := hs.pow_budget hs.large (show 638 < 1000 by decide)
    have h₂ := hhp 392 (by decide)
    omega
  have four : 4 ≤ r ^ 130 := by
    have := hs.large
    have := Nat.le_self_pow (show 130 ≠ 0 by decide) r
    omega
  calc
    _ = r ^ 130 * (24 * (h * r ^ 66)) + r ^ 130 * (1920 * r ^ 121) + 1920 * (n * r ^ 121) +
        r ^ 130 * (30 * (r ^ 638 + h * r ^ 392)) := by ring
    _ ≤ _ := by
      have c₁ : 24 * (h * r ^ 66) * 4 ≤ n := by have := hhp 66 (by decide); omega
      have c₂ : 1920 * r ^ 121 * 4 ≤ n := by
        have h₁ := power_step hs (show 1000 ≤ 1000 from le_rfl) (show 121 < 122 by decide)
        have h₂ := hs.pow_budget hs.large (show 122 < 1000 by decide)
        omega
      have c₄ : 30 * (r ^ 638 + h * r ^ 392) * 4 ≤ n := by
        have h₁ := hs.pow_budget hs.large (show 638 < 1000 by decide)
        have h₂ := hhp 392 (by decide)
        omega
      have d₁ := Nat.mul_le_mul_left (r ^ 130) c₁
      have d₂ := Nat.mul_le_mul_left (r ^ 130) c₂
      have d₄ := Nat.mul_le_mul_left (r ^ 130) c₄
      rw [← mul_assoc] at d₁ d₂ d₄
      have e₁ : r ^ 130 * (2 * n) = 2 * (r ^ 130 * n) := by ring
      rw [e₁]
      omega

end

theorem latin_core : LatinCore := by
  classical
  refine ⟨0, fun n r hs _ L hL X G hc hG θ δ P j J hl hR hz => ?_⟩
  have hn := hs.n_pos
  have hr := hs.large
  have hp (i : ℕ) : 0 < r ^ i := Nat.pow_pos hs.r_pos
  let _ : NeZero n := ⟨hn.ne'⟩
  have hg := latin_geometry hL
  obtain ⟨ψ, hψ⟩ := latin_labels hn _ (hL.phase_const hl P hn)
    (hR.adjusted (latin_triples L) hn hl)
  have starline (i : Fin 3) (v : Fin n) :
      star (latin L) (i, v) = line (label L) i v := by
    ext e
    simp [mem_latin]
  let d : Labels (Fin n × Fin n) n :=
    { p := label L
      hp := hL.labels
      ψ := ψ
      J := J
      j := j
      hmod := hψ
      hstar := fun i v => by
        rw [← starline]
        exact hR.same (i, v) }
  have hK : (∑ e, |d.j e|) ≤ (n * (8 * r ^ 50) : ℕ) := by
    have h₁ : ∑ e, |j e| = ((∑ e, (j e).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun e _ => (Int.natCast_natAbs _).symm
    change ∑ e, |j e| ≤ _
    rw [h₁]
    exact_mod_cast hR.small
  by_cases hbig : ∃ a t, r ^ 60 ≤ d.mult a t
  · -- a frequent label
    obtain ⟨N, hN, z, hz₁, hz₂, hz₃⟩ := d.letter_values hK (by have := hp 50; omega) hbig (by
      calc
        _ = 32768 * r ^ 50 := by ring
        _ ≤ 1000 * (1000 * r ^ 50) := by have := hp 50; omega
        _ ≤ 1000 * r ^ 51 := Nat.mul_le_mul_left _ (power_step hs le_rfl (by decide))
        _ ≤ r ^ 60 := power_step hs le_rfl (by decide))
    let Ξ : Finset (Fin n × Fin n) := univ.filter fun e => (N : ℤ) ≤ |j e| + 6 * (8 * r ^ 50 : ℕ)
    have cell (e : Fin n × Fin n) : cellSum (latin L) (fun x => (z x.1 x.2 : ℝ)) e =
        ((∑ i, z i (d.p i e) : ℤ) : ℝ) := by
      rw [latin_sum_labels, Int.cast_sum]
    refine absorbs_of_exact hs hg hc hG hR.same hz (β₀ := fun x => (z x.1 x.2 : ℝ))
      ?_ Ξ ?_ ?_
    · rintro ⟨i, v⟩ hv
      have hheavy (l : Fin 3) : 32 * (d.heavy (32 * (8 * r ^ 50)) l).card ≤ n := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 * r ^ 50 by have := hp 50; omega)
        calc
          _ = (32 * (8 * r ^ 50)) * (d.heavy (32 * (8 * r ^ 50)) l).card := by ring
          _ ≤ _ := d.heavy_card hK _ l
      obtain ⟨b, c, ht⟩ := ProperPlex.LatinParity.triple_from i
      have h₁ := d.jumps_at hheavy i v ht.ib
      have h₂ := d.jumps_at hheavy i v ht.ic
      have h₃ := (Nat.mul_le_mul_left (star (latin L) (i, v) \ G).card
        (hr.trans (Nat.le_self_pow (by decide : 3 ≠ 0) r))).trans (hc.outside (i, v) hv)
      have h₄ := d.line_card i v
      have hex : ∃ e ∈ line d.p i v, e ∈ G ∧
          d.p b e ∉ d.heavy (32 * (8 * r ^ 50)) b ∧ d.p c e ∉ d.heavy (32 * (8 * r ^ 50)) c := by
        by_contra! hbad
        have hsub : line d.p i v ⊆ (star (latin L) (i, v) \ G) ∪
            (((line d.p i v).filter fun e => d.p b e ∈ d.heavy (32 * (8 * r ^ 50)) b) ∪
            ((line d.p i v).filter fun e => d.p c e ∈ d.heavy (32 * (8 * r ^ 50)) c)) := by
          intro e he
          by_cases h₅ : e ∈ G
          · by_cases h₆ : d.p b e ∈ d.heavy (32 * (8 * r ^ 50)) b
            · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he, h₆⟩))
            · exact mem_union_right _ (mem_union_right _
                (mem_filter.mpr ⟨he, hbad e he h₅ h₆⟩))
          · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, h₅⟩)
            rw [starline]
            exact he
        have h₅ := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _))
        omega
      obtain ⟨e, he, heG, hb, hc'⟩ := hex
      have : z i v = 0 := by
        refine hz₂ i v ⟨e, he, hz e heG, fun l hl => ?_⟩
        have hm : l ∈ ({i, b, c} : Finset (Fin 3)) := by rw [ht.cover]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd rfl hl
        · exact hb
        · exact hc'
      change ((z i v : ℤ) : ℝ) = 0
      rw [this, Int.cast_zero]
    · intro e _ _ he
      rw [cell e]
      have hlt : |j e| + 6 * (8 * r ^ 50 : ℕ) < (N : ℤ) := by
        by_contra hle
        exact he (mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩)
      have hsum : |∑ i, z i (d.p i e)| ≤ 6 * (8 * r ^ 50 : ℕ) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun i _ => hz₁ i (d.p i e)).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have hzero := Int.eq_zero_of_abs_lt_dvd (hz₃ e)
        (((abs_sub _ _).trans (add_le_add_right hsum _)).trans_lt hlt)
      have : j e = ∑ i, z i (d.p i e) := sub_eq_zero.mp hzero
      rw [← this]
    · have small : 12 * (8 * r ^ 50) ≤ N := by
        have h₁ := power_step hs (show 1000 ≤ 1000 from le_rfl) (show 50 < 60 by decide)
        omega
      have h₁ : Ξ.card * N ≤ 2 * (n * (8 * r ^ 50)) := by
        have h₂ : ((Ξ.card * N : ℕ) : ℤ) ≤ 2 * ∑ e, |j e| := by
          calc
            _ = ∑ _e ∈ Ξ, (N : ℤ) := by rw [sum_const, nsmul_eq_mul]; push_cast; ring
            _ ≤ ∑ e ∈ Ξ, 2 * |j e| := by
              refine sum_le_sum fun e he => ?_
              have h₃ := (mem_filter.mp he).2
              have h₄ : (12 * (8 * r ^ 50 : ℕ) : ℤ) ≤ N := by exact_mod_cast small
              linarith
            _ ≤ ∑ e, 2 * |j e| :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
            _ = _ := (mul_sum _ _ _).symm
        have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hK (by norm_num))
        exact_mod_cast h₃
      apply Nat.le_of_mul_le_mul_right _ (hp 52)
      calc
        _ = Ξ.card * r ^ 60 := by ring
        _ ≤ Ξ.card * (2 * N) := Nat.mul_le_mul_left _ hN.le
        _ = 2 * (Ξ.card * N) := by ring
        _ ≤ 2 * (2 * (n * (8 * r ^ 50))) := Nat.mul_le_mul_left _ h₁
        _ = n * (32 * r ^ 50) := by ring
        _ ≤ n * r ^ 52 := Nat.mul_le_mul_left _ (power_step hs (by norm_num) (by decide))
  · -- all labels are rare
    push Not at hbig
    intro b
    by_cases hroom : room (latin L) X G j b * (r : ℝ) ^ 12 ≤ n
    · exact small_room hs hg hc hG hR.same hz b hroom
    have sz := sizes_of_rare d hs hK fun a t => (hbig a t).le
    have hRK : r ^ 5 * (8 * r ^ 50) < n := by
      calc
        _ = 8 * r ^ 55 := by ring
        _ < 1000 * r ^ 55 := by have := hp 55; omega
        _ ≤ n := hs.pow_budget hr (by decide)
    obtain ⟨k, hk₁, hk₂, hk₃⟩ := Labels.runs (R := r ^ 5) d hK hRK
    refine absorb hs hg hc hG hz (g := d.cut (r ^ 5)) (k := fun x => k x.1 x.2)
      ⟨fun e he => Labels.cut_nonneg he, fun e he => Labels.cut_neg he, fun e he hne => ?_,
        ?_, fun x => ?_, fun e => ?_, ?_⟩ b (not_le.mp hroom)
    · have h₁ := hk₃ e he hne
      have h₂ : ∑ v ∈ latin L e, ((k v.1 v.2 : ℕ) : ℤ) = ∑ i, (k i (d.p i e) : ℤ) := by
        have := latin_sum_labels L (fun x => ((k x.1 x.2 : ℕ) : ℝ)) e
        simp only [cellSum] at this
        exact_mod_cast this
      rw [h₂]
      exact h₁
    · rintro ⟨i, v⟩
      have h₁ := (hk₂ i v).le
      rw [starline, line, filter_filter]
      exact h₁
    · refine (hk₁ _ _).trans ?_
      calc
        _ = 8 * r ^ 55 := by ring
        _ ≤ _ := power_step hs (by norm_num) (by decide)
    · refine (Labels.cut_size hK e).trans ?_
      have h₁ : 3 * ((r ^ 5 * (8 * r ^ 50)) * (8 * r ^ 50 + 1)) ≤ r ^ 120 := by
        calc
          _ ≤ 3 * ((r ^ 5 * (8 * r ^ 50)) * (9 * r ^ 50)) := by
            have := hp 50
            gcongr
            omega
          _ = 216 * r ^ 105 := by ring
          _ ≤ _ := power_step hs (by norm_num) (by decide)
      exact_mod_cast h₁
    · have h₁ := sz.cut_total
      have h₂ := error_budget hs
      have h₃ : ((r ^ 130 : ℕ) : ℤ) *
          (|2 * (∑ e, d.cut (r ^ 5) e) - 3 * (n * d.J)| * (r : ℤ) ^ 16) ≤
          ((r ^ 130 : ℕ) : ℤ) * (2 * n) := by
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
        unfold Labels.waste
        exact_mod_cast h₂
      have h₄ := le_of_mul_le_mul_left h₃ (by exact_mod_cast hp 130)
      have h₅ : |2 * (∑ e, (d.cut (r ^ 5) e : ℝ)) - 3 * (n * (J : ℝ))| * (r : ℝ) ^ 16 ≤
          2 * n := by exact_mod_cast h₄
      have h₆ : 2 * (∑ e, (d.cut (r ^ 5) e : ℝ)) - 3 * (n * (J : ℝ)) =
          2 * ((∑ e, (d.cut (r ^ 5) e : ℝ)) - (3 * (n : ℝ) / (2 : ℕ)) * J) := by
        push_cast
        ring
      rw [h₆, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₅
      linarith

end Splitting

end
