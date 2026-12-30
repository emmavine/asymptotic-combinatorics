module

public import Decomp.Sector.Slow

@[expose] public section

/-!
# Slow forms after the tests (Lemma 6.2 of the article)

A sum of random positive forms with polynomial dependencies, each one bounded by a polynomial times the mass on a set of
polynomially many places, differs for the final outcome from its initial expectation by at most `n ^ (-L)` times the energy, on all
centred slow functions at once, except with probability `n ^ (-L')`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Sector

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Realization.Slicing

noncomputable section

/-- The forms `X k`: positive, local, bounded by the mass on `T k`, with polynomial dependencies of exponent `C`. -/
structure LocalForms {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (C : ℝ) (n : ℕ) (P : FinProd) {κ : Type} [Fintype κ]
    (X : κ → P.Outcome → Matrix (α ⊕ β) (α ⊕ β) ℝ) (T : κ → Finset (α ⊕ β)) (reads : κ → Finset P.ι) : Prop where
  psd : ∀ k ω, (X k ω).PosSemidef
  dep : ∀ k, P.DependsOn (X k) ↑(reads k)
  poly : PolyReads C n reads
  bound : ∀ k ω g, qf (X k ω) g ≤ (n : ℝ) ^ C * ∑ x ∈ T k, g x ^ 2
  card : ∀ k, (#(T k) : ℝ) ≤ (n : ℝ) ^ C
  cover : ∀ x, (#(univ.filter fun k => x ∈ T k) : ℝ) ≤ (n : ℝ) ^ C

lemma ratio_pow_le {x t : ℝ} (x0 : 0 ≤ x) (hx : x ≤ t / 2) (t1 : t ≤ 1) (q : ℕ) : ((1 + x) / (1 + t)) ^ q ≤ Real.exp (-(q * t / 4)) := by
  have t0 : 0 ≤ t := by linarith
  have h1 : (1 + x) / (1 + t) ≤ Real.exp (-(t / 4)) := by
    refine le_trans ?_ (Real.add_one_le_exp (-(t / 4)))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 q).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; ring

section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- The change of the forms between two outcomes which agree off `Rd`. -/
lemma change_forms {C : ℝ} {κ : Type} [Fintype κ] {X : κ → P.Outcome → Matrix (α ⊕ β) (α ⊕ β) ℝ} {T : κ → Finset (α ⊕ β)}
    {reads : κ → Finset P.ι} (H : LocalForms C n P X T reads) {ω ω' : P.Outcome} {Rd : Finset P.ι} (hR : ∀ i ∉ Rd, ω' i = ω i) (g : α ⊕ β → ℝ) :
    |∑ k, qf (X k ω') g - ∑ k, qf (X k ω) g| ≤ (n : ℝ) ^ C * ((n : ℝ) ^ C * ∑ x, ind (hitSet reads T Rd) x * g x ^ 2) := by
  classical
  have q0 : ∀ k ω, 0 ≤ qf (X k ω) g := fun k ω => quad_nonneg_of_psd (H.psd k ω) g
  have p0 : 0 ≤ (n : ℝ) ^ C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← sum_sub_distrib]
  calc |∑ k, (qf (X k ω') g - qf (X k ω) g)| ≤ ∑ k, if Disjoint Rd (reads k) then 0 else (n : ℝ) ^ C * ∑ x ∈ T k, g x ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        split_ifs with d
        · rw [H.dep k ω' ω fun i hi => hR i fun c => disjoint_left.1 d c hi, sub_self, abs_zero]
        · exact abs_le.2 ⟨by linarith [q0 k ω', H.bound k ω g], by linarith [q0 k ω, H.bound k ω' g]⟩
    _ = (n : ℝ) ^ C * ∑ k, ∑ x, if ¬ Disjoint Rd (reads k) ∧ x ∈ T k then g x ^ 2 else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        by_cases d : Disjoint Rd (reads k)
        · simp [d]
        · simp only [d, if_false, not_false_eq_true, true_and, sum_ite_mem, univ_inter]
    _ ≤ (n : ℝ) ^ C * ((n : ℝ) ^ C * ∑ x, ind (hitSet reads T Rd) x * g x ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ p0
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ hitSet reads T Rd
        · have e : ind (hitSet reads T Rd) x = 1 := if_pos hx
          rw [e, one_mul, ← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (H.cover x)) (sq_nonneg _)
          refine Nat.cast_le.2 (card_le_card fun k hk => ?_)
          have h := (mem_filter.1 hk).2
          exact mem_filter.2 ⟨mem_univ _, h.2⟩
        · have e : ind (hitSet reads T Rd) x = 0 := if_neg hx
          rw [e, zero_mul, mul_zero]
          refine (sum_eq_zero fun k _ => if_neg fun c => hx ?_).le
          exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, c.1⟩, c.2⟩

end

set_option maxHeartbeats 1000000 in
/-- **Slow forms after the tests.** -/
theorem slow_forms (a B D F C e ρ L L' : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F) (hC : 0 ≤ C) (he : 0 ≤ e) (hρ : 0 < ρ)
    (hL : 0 ≤ L) (hL' : 0 ≤ L') : ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ), IsSector a B D F nn n Y →
    ∀ (P : FinProd) (J : P.Outcome × P.Outcome × Finset P.ι → ℝ), PolyLaw e ρ n P J →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : κ → P.Outcome → Matrix (α ⊕ β) (α ⊕ β) ℝ) (T : κ → Finset (α ⊕ β)) (reads : κ → Finset P.ι),
      LocalForms C n P X T reads → ∀ θ : ℝ, (n : ℝ) ^ (-a / 8) ≤ θ → θ ≤ 1 →
        finalProb J (fun ω => ¬ ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
          |∑ k, qf (X k ω) g - ∑ k, P.expect fun ω => qf (X k ω) g| ≤ (n : ℝ) ^ (-L) * En Y g) ≤ (n : ℝ) ^ (-L') := by
  intro nn
  set Wt : ℝ := 8 * (L + L' + 4 * C + B + D + e + 6) with hWt
  set j : ℕ := ⌈Wt / a⌉₊ with hj
  set p : ℝ := a * j with hp
  have pW : Wt ≤ p := by
    have := (div_le_iff₀ ha).1 (Nat.le_ceil (Wt / a))
    rw [hp]; linarith
  set τ : ℝ := L + 4 * C + B + 2 with hτ
  have τ0 : 0 ≤ τ := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev_exp_pow 4 (2 * C + 1) L' (show 0 < D + 1 by linarith)).and
    ((ev_exp_pow 16 0 (p / 2) hρ).and (eventually_ge_atTop (max 16 (nn ⌈(F + 1) * j⌉₊)))))
  refine ⟨n₀, fun n hn α β _ _ _ _ Y hY P J ⟨s, G, s0, hs, G0, hG, R⟩ κ _ _ X T reads H θ hθ hθ1 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hn₀ n hn
  have n16 : 16 ≤ n := (le_max_left _ _).trans a3
  have n1 : 1 ≤ n := by omega
  have r16 : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have mono : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y := fun h => rpow_mono n1 h
  -- one power of `n` absorbs the constant 16
  have gain : ∀ {x y : ℝ}, x + 1 ≤ y → 16 * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := by
    intro x y h
    refine le_trans ?_ (mono h)
    rw [Real.rpow_add r0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left r16 (pp x).le
  have θ0 : 0 < θ := (pp _).trans_le hθ
  have entry : ∀ u v, (Mw Y ^ j) u v ≤ (n : ℝ) ^ (-p) := by
    intro u v
    refine (hY.Mpow_le (by omega) hF j ((le_max_right _ _).trans a3) u v).trans (le_of_eq ?_)
    rw [rpow_pow, hp]; congr 1; ring
  have inv : (θ⁻¹ ^ j) ^ 2 ≤ (n : ℝ) ^ (p / 4) := by
    have h1 : θ⁻¹ ≤ (n : ℝ) ^ (a / 8) := by
      refine (inv_anti₀ (pp _) hθ).trans (le_of_eq ?_)
      rw [← Real.rpow_neg r0.le]; congr 1; ring
    refine (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.2 θ0.le) _) (pow_le_pow_left₀ (inv_nonneg.2 θ0.le) h1 j) 2).trans (le_of_eq ?_)
    rw [rpow_pow, rpow_pow, hp]; congr 1; push_cast; ring
  have E0 := fun g => En_nonneg hY.bisto.nonneg g
  -- mass on sets which are spread out
  have mass : ∀ (S : Finset (α ⊕ β)) (y : ℝ), (∀ x, ((Mw Y ^ j) *ᵥ ind S) x ≤ (n : ℝ) ^ y) → ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
      ∑ x, ind S x * g x ^ 2 ≤ (n : ℝ) ^ (y + p / 4 + B) * En Y g := by
    intro S y hS g hg g0
    refine (slow_mass hY.toIsWeakSector n1 θ0 j hg g0 (ind_nonneg S) (pp y).le hS).trans ?_
    calc (n : ℝ) ^ y * ((θ⁻¹ ^ j) ^ 2 * ((n : ℝ) ^ B * En Y g)) ≤ (n : ℝ) ^ y * ((n : ℝ) ^ (p / 4) * ((n : ℝ) ^ B * En Y g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right inv (mul_nonneg (pp _).le (E0 g))) (pp y).le
      _ = _ := by rw [← mul_assoc, ← mul_assoc, rpow_mul_rpow n1, rpow_mul_rpow n1]
  -- the initial draw
  set d : ℕ := ⌊(n : ℝ) ^ (2 * C)⌋₊ with hd
  have hd1 : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * C + 1) := degN_le (by linarith) (by omega)
  set t : ℝ := (n : ℝ) ^ (-τ) with ht
  have t1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set q : ℕ := ⌈(n : ℝ) ^ (τ + D + 2)⌉₊ with hq
  have q1 : (n : ℝ) ^ (τ + D + 2) ≤ q := Nat.le_ceil _
  have q2 : (q : ℝ) ≤ 2 * (n : ℝ) ^ (τ + D + 2) := by
    have h1 := Nat.ceil_lt_add_one (pp (τ + D + 2)).le
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (τ + D + 2) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have q3 : 2 ≤ q := by
    have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (τ + D + 2) := mono (by linarith)
    rw [Real.rpow_one] at h1
    have : (2 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have init := forms_initial (P := P) hY.toIsWeakSector n1 hθ1 X T reads H.psd H.dep (K := (n : ℝ) ^ C) (cv := (n : ℝ) ^ C)
    (z := (n : ℝ) ^ (C - p + p / 4 + B)) (t := t) (d := d) (q := q) (pp C) (pp C) (pp _).le H.bound H.cover
    (fun k g hg g0 => by
      have h1 := mass (T k) (C - p) (fun x => ?_) g hg g0
      · refine le_trans (le_of_eq ?_) h1
        simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
      · change ∑ y, (Mw Y ^ j) x y * ind (T k) y ≤ _
        simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
        refine (sum_le_card_nsmul _ _ _ fun y _ => entry x y).trans ?_
        rw [nsmul_eq_mul, sub_eq_add_neg, ← rpow_mul_rpow n1]
        exact mul_le_mul_of_nonneg_right (H.card k) (pp _).le)
    (fun k => by
      refine Nat.le_floor ?_
      have sub : (univ.filter fun l => ¬ Disjoint (reads k) (reads l)) ⊆ (reads k).biUnion fun i => univ.filter fun l => i ∈ reads l := by
        intro l hl
        obtain ⟨i, u, v⟩ := not_disjoint_iff.1 (mem_filter.1 hl).2
        exact mem_biUnion.2 ⟨i, u, mem_filter.2 ⟨mem_univ _, v⟩⟩
      calc (#(univ.filter fun l => ¬ Disjoint (reads k) (reads l)) : ℝ)
          ≤ ∑ i ∈ reads k, (#(univ.filter fun l => i ∈ reads l) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
        _ ≤ #(reads k) * (n : ℝ) ^ C := (sum_le_sum fun i _ => H.poly.deg i).trans (by rw [sum_const, nsmul_eq_mul])
        _ ≤ (n : ℝ) ^ C * (n : ℝ) ^ C := mul_le_mul_of_nonneg_right (H.poly.card k) (pp C).le
        _ = _ := by rw [rpow_mul_rpow n1]; congr 1; ring)
    (pp _).le q3
  have expo : Real.exp ((n : ℝ) ^ D) * Real.exp (-((n : ℝ) ^ (D + 2) / 4)) ≤ Real.exp (-(n : ℝ) ^ (D + 1)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := gain (show D + 1 ≤ D + 1 from le_rfl)
    have h2 := gain (show D + 1 + 1 ≤ D + 2 by linarith)
    linarith [pp D]
  have init' : P.prob (fun ω => ¬ ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
        |∑ k, (qf (X k ω) g - P.expect fun ω => qf (X k ω) g)| ≤ (n : ℝ) ^ (-L - 1) * En Y g) ≤ (n : ℝ) ^ (-L') / 2 := by
    refine ((prob_mono' P ?_).trans init).trans ?_
    · intro ω h1 h2
      refine h1 fun g hg g0 => (h2 g hg g0).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (E0 g)
      calc (n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ B * ((d + 1 : ℕ) * t) ≤ (n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ B * ((n : ℝ) ^ (2 * C + 1) * t) := by
            gcongr
        _ = (n : ℝ) ^ (-L - 1) := by
            rw [ht, rpow_mul_rpow n1, rpow_mul_rpow n1, rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 1; rw [hτ]; ring
    · have x0 : 0 ≤ 4 * (q : ℝ) * ((n : ℝ) ^ (C - p + p / 4 + B) / ((n : ℝ) ^ C * (n : ℝ) ^ B)) := by positivity
      have x1 : 4 * (q : ℝ) * ((n : ℝ) ^ (C - p + p / 4 + B) / ((n : ℝ) ^ C * (n : ℝ) ^ B)) ≤ t / 2 := by
        have e1 : (n : ℝ) ^ (C - p + p / 4 + B) / ((n : ℝ) ^ C * (n : ℝ) ^ B) = (n : ℝ) ^ (-(3 / 4 * p)) := by
          rw [rpow_mul_rpow n1, ← Real.rpow_sub r0]; congr 1; ring
        rw [e1]
        have h2 := gain (show τ + D + 2 + -(3 / 4 * p) + 1 ≤ -τ by rw [hτ]; linarith)
        rw [← rpow_mul_rpow n1] at h2
        have h3 := mul_le_mul_of_nonneg_right q2 (pp (-(3 / 4 * p))).le
        linarith
      have h1 := ratio_pow_le x0 x1 t1 q
      have h2 : Real.exp (-(q * t / 4)) ≤ Real.exp (-((n : ℝ) ^ (D + 2) / 4)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right q1 (pp (-τ)).le)
        rw [rpow_mul_rpow n1]; congr 1; ring
      have h3 := h1.trans h2
      have c0 : (0 : ℝ) ≤ Fintype.card (α ⊕ β) := Nat.cast_nonneg _
      calc _ ≤ (n : ℝ) ^ (2 * C + 1) * (2 * Real.exp ((n : ℝ) ^ D) * Real.exp (-((n : ℝ) ^ (D + 2) / 4))) := by
            have := hY.size
            gcongr
        _ ≤ (n : ℝ) ^ (2 * C + 1) * (2 * Real.exp (-(n : ℝ) ^ (D + 1))) := by
            rw [mul_assoc 2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left expo zero_le_two) (pp _).le
        _ ≤ _ := by linarith
  -- the places near the redrawn variables
  have hit := hit_tail hY.bisto R s0 G0 reads T j (e₁ := (n : ℝ) ^ C) (e₂ := (n : ℝ) ^ C) (c₁ := (n : ℝ) ^ C) (c₂ := (n : ℝ) ^ C)
    (m := (n : ℝ) ^ (-p)) (δ := (n : ℝ) ^ (-(p / 2))) entry (pp _).le H.poly.card H.poly.deg H.card H.cover (pp C) (pp C) (pp C).le (pp _)
    (le_of_eq (by ring)) (by
      rw [Real.rpow_zero, mul_one] at a2
      exact (mul_le_mul_of_nonneg_left hG (by norm_num)).trans a2)
  have hit' : (Fintype.card (α ⊕ β) : ℝ) * Real.exp (-(n : ℝ) ^ (-(p / 2)) / (8 * s * (n : ℝ) ^ (-p))) ≤ (n : ℝ) ^ (-L') / 2 := by
    have sr : (0 : ℝ) < s := by exact_mod_cast s0
    have h1 : (n : ℝ) ^ (D + 2) / 4 ≤ (n : ℝ) ^ (-(p / 2)) / (8 * s * (n : ℝ) ^ (-p)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) (pp _))]
      have h2 := gain (show D + 2 + e + -p + 1 ≤ -(p / 2) by linarith)
      have e2 : (n : ℝ) ^ (D + 2 + e + -p) = (n : ℝ) ^ (D + 2) * (n : ℝ) ^ e * (n : ℝ) ^ (-p) := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1]
      rw [e2] at h2
      have h3 : (n : ℝ) ^ (D + 2) * s * (n : ℝ) ^ (-p) ≤ (n : ℝ) ^ (D + 2) * (n : ℝ) ^ e * (n : ℝ) ^ (-p) := by gcongr
      have h4 : 0 ≤ (n : ℝ) ^ (D + 2) * s * (n : ℝ) ^ (-p) := by positivity
      calc (n : ℝ) ^ (D + 2) / 4 * (8 * s * (n : ℝ) ^ (-p)) = 2 * ((n : ℝ) ^ (D + 2) * s * (n : ℝ) ^ (-p)) := by ring
        _ ≤ 16 * ((n : ℝ) ^ (D + 2) * s * (n : ℝ) ^ (-p)) := mul_le_mul_of_nonneg_right (by norm_num) h4
        _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans h2
    have h2 : Real.exp (-(n : ℝ) ^ (-(p / 2)) / (8 * s * (n : ℝ) ^ (-p))) ≤ Real.exp (-((n : ℝ) ^ (D + 2) / 4)) := by
      rw [Real.exp_le_exp, neg_div]; linarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * C + 1) := Real.one_le_rpow (by linarith) (by linarith)
    calc _ ≤ Real.exp ((n : ℝ) ^ D) * Real.exp (-((n : ℝ) ^ (D + 2) / 4)) := by
          have := hY.size
          gcongr
      _ ≤ Real.exp (-(n : ℝ) ^ (D + 1)) := expo
      _ ≤ (n : ℝ) ^ (2 * C + 1) * Real.exp (-(n : ℝ) ^ (D + 1)) := le_mul_of_one_le_left (Real.exp_pos _).le h3
      _ = 4 * (n : ℝ) ^ (2 * C + 1) * Real.exp (-(n : ℝ) ^ (D + 1)) / 4 := by ring
      _ ≤ (n : ℝ) ^ (-L') / 4 := div_le_div_of_nonneg_right a1 (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left (pp _).le (by norm_num) (by norm_num)
  classical
  refine (R.compare _ _ (fun Rd => ¬ ∀ x, ((Mw Y ^ j) *ᵥ ind (hitSet reads T Rd)) x ≤ (n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ (-(p / 2)))
    fun o ho bad => ?_).trans ((add_le_add init' (hit.trans hit')).trans (add_halves _).le)
  by_contra c
  rw [not_or, not_not, not_not] at c
  obtain ⟨c1, c2⟩ := c
  refine bad fun g hg g0 => ?_
  have b1 := c1 g hg g0
  rw [sum_sub_distrib] at b1
  have b2 := change_forms H (R.agree o ho) g
  have b3 := mass _ (C + C + -(p / 2)) (fun x => by rw [← rpow_mul_rpow n1, ← rpow_mul_rpow n1]; exact c2 x) g hg g0
  have b4 : (n : ℝ) ^ C * ((n : ℝ) ^ C * ∑ x, ind (hitSet reads T o.2.2) x * g x ^ 2) ≤ (n : ℝ) ^ (-L - 1) * En Y g := by
    calc _ ≤ (n : ℝ) ^ C * ((n : ℝ) ^ C * ((n : ℝ) ^ (C + C + -(p / 2) + p / 4 + B) * En Y g)) := by gcongr
      _ = (n : ℝ) ^ (C + (C + (C + C + -(p / 2) + p / 4 + B))) * En Y g := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc ((n : ℝ) ^ C), rpow_mul_rpow n1, rpow_mul_rpow n1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mono (by linarith)) (E0 g)
  have b5 := gain (show -L - 1 + 1 ≤ -L by linarith)
  have b6 := mul_le_mul_of_nonneg_right b5 (E0 g)
  have b7 := mul_nonneg (pp (-L - 1)).le (E0 g)
  have b8 := abs_sub_le (∑ k, qf (X k o.2.1) g) (∑ k, qf (X k o.1) g) (∑ k, P.expect fun ω => qf (X k ω) g)
  linarith

end

end Decomp.Sector
