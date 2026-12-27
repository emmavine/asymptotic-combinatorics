module

public import CircularSchedules.Spec.Numbers
public import CircularSchedules.Spec.Norm

/-! # The spectrum: `TheoremDegrees → TheoremSpectrum` -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Equiv Sequential Schedules Filter Kernel Cycles
open scoped Classical Topology

noncomputable section

/-! ## The probability of a bad direction -/

/-- `c √N`. -/
def dl (n : ℕ) : ℝ := c * Real.sqrt (2 * n : ℕ)

/-- All degrees are right. -/
def Good (η : ℝ) (n : ℕ) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop :=
  ∀ a, (1 - η) * dl n ≤ ∑ b, adj F a b ∧ ∑ b, adj F a b ≤ (1 + η) * dl n

/-- Not all degrees are right. -/
def NG (η : ℝ) (n : ℕ) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop := ¬ Good η n F

/-- A large degree in the sample. -/
def LB {n l : ℕ} (Δ : ℝ) (σ : Fin l → Perm (Fin (2 * n))) : Prop := ∃ i, Δ ≤ ∑ k, mat σ i k
/-- At least `t` closed walks of length 20 without repetition. -/
def TH {n l : ℕ} (t : ℝ) (σ : Fin l → Perm (Fin (2 * n))) : Prop := t ≤ inj 17 (mat σ)
/-- Fewer than `t`. -/
def nTH {n l : ℕ} (t : ℝ) (σ : Fin l → Perm (Fin (2 * n))) : Prop := ¬ TH t σ

/-- A bad direction. -/
def Bad (θ : ℝ) (n : ℕ) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop :=
  ∃ g : Fin (2 * n - 1) → ℝ, ∑ a, g a = 0 ∧ ∑ a, g a ^ 2 ≤ 1 ∧ θ * dl n ≤ |∑ a, ∑ b, adj F a b * g a * g b|

lemma EQ_mono {n l : ℕ} {f g : (Fin l → Perm (Fin (2 * n))) → ℝ} (h : ∀ σ, f σ ≤ g σ) : EQ n l f ≤ EQ n l g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (seqLaw_nonneg σ)

lemma inj_nonneg {l m : ℕ} {M : Matrix (Fin l) (Fin l) ℝ} (h : ∀ u v, 0 ≤ M u v) : 0 ≤ inj m M :=
  sum_nonneg fun w _ => by split_ifs; exacts [prod_nonneg fun _ _ => h _ _, le_rfl]

lemma pow61 {η : ℝ} (h : η ≤ 1) : 1 - 61 * η ≤ (1 - η) * (1 - η) ^ 60 := by
  have b := one_add_mul_le_pow (a := -η) (by linarith) 61
  rw [← sub_eq_add_neg 1 η, pow_succ' (1 - η) 60] at b
  refine le_trans (le_of_eq ?_) b
  push_cast; ring

/-- The arithmetic for one sample; `P` is `(1 - η)^60`. -/
lemma arith {η β I d20 P : ℝ} (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) (hηβ : η ≤ β / 1000) (hd : 0 < d20)
    (hP : 1 - 61 * η ≤ (1 - η) * P) :
    ((1 - η) * (P * d20) ≤ I + η * d20 → (1 - 62 * η) * d20 ≤ I) ∧
    ((1 - η) * (P * d20 + β * d20) ≤ (1 + η) * (I + η * d20) → (1 + β / 4) * d20 ≤ I) := by
  have b2 := mul_le_mul_of_nonneg_right hP hd.le
  constructor
  · intro h; linarith
  · intro h
    have h2 : (1 - 61 * η + (1 - η) * β) * d20 ≤ (1 + η) * (I + η * d20) := by linarith
    have h3 : (1 + η) * ((1 + β / 4 + η) * d20) ≤ (1 - 61 * η + (1 - η) * β) * d20 := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      nlinarith [mul_pos hη hβ]
    have h4 : (1 + β / 4 + η) * d20 ≤ I + η * d20 := le_of_mul_le_mul_left (h3.trans h2) (by linarith)
    linarith

lemma fin_arith {β η pG x : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) (hη : 0 < η) (pG' : 0 ≤ pG)
    (f1 : x ≤ 4 / 3 * (pG + (η + 2 * η + (4 / β * (68 * η + pG) + η)))) : x ≤ 1000 / β * (η + pG) := by
  have ib : 1 ≤ 1 / β := by rw [le_div_iff₀ β0]; linarith
  have e : 4 / β * (68 * η + pG) = 1 / β * (272 * η + 4 * pG) := by ring
  have e' : 1000 / β * (η + pG) = 1000 * (1 / β * η) + 1000 * (1 / β * pG) := by ring
  have g1 : pG + 4 * η ≤ 1 / β * (pG + 4 * η) := le_mul_of_one_le_left (by positivity) ib
  have g2 : 0 ≤ 1 / β * η := by positivity
  have g3 : 0 ≤ 1 / β * pG := by positivity
  rw [e] at f1
  rw [e']
  linarith

set_option maxHeartbeats 1600000 in
/-- **A bad direction is unlikely.** -/
theorem bad_small {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) {η : ℝ} (hη : 0 < η) (hηβ : η ≤ (θ / 32) ^ 20 / 1000) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    prob (2 * n) (Bad θ n) ≤ 1000 / (θ / 32) ^ 20 * (η + prob (2 * n) (NG η n)) := by
  generalize hβ : (θ / 32) ^ 20 = β at hηβ ⊢
  have β0 : 0 < β := by rw [← hβ]; positivity
  have β1 : β ≤ 1 := by rw [← hβ]; exact pow_le_one₀ (by positivity) (by linarith)
  have η1 : η ≤ 1 / 1000 := by linarith
  obtain ⟨n₁, h1⟩ := numbers hη (max (8192 / θ ^ 2) (max (1280 / η ^ 3) (max (2 / η ^ 2) 40)))
  obtain ⟨n₂, h2⟩ := compare hη
  obtain ⟨n₃, h3⟩ := EQ_inj 17 hη
  obtain ⟨n₄, h4⟩ := deg_large 20
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ 100))), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨m1, m2, m3, m4, m5⟩ := hn
  obtain ⟨num, star, Kd, Kl, KD, d0⟩ := h1 n m1
  obtain ⟨ne, ln, mass, cmp⟩ := h2 n m2
  have mean := h3 n m3
  simp only [max_le_iff] at Kd Kl KD
  set l := 2 * ss n with hl
  set d := dd n with hdd
  set Δ := DD n with hΔ
  have l0 : (0 : ℝ) < l := by linarith [Kl.2.2.2]
  have l4 : 4 ≤ l := by have : (4 : ℝ) ≤ l := by linarith [Kl.2.2.2]
                        exact_mod_cast this
  have Δ0 : 0 < Δ := by linarith [KD.2.2.2]
  have lD : l ≤ 2 * n - 1 := by omega
  have d20 : 0 < d ^ 20 := by positivity
  have δ0 : 0 < dl n := mul_pos c_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < 2 * n)))
  have dN : d * ((2 * n : ℕ) : ℝ) = dl n * l := by
    have x0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have s := Real.mul_self_sqrt x0.le
    have s0 := Real.sqrt_pos.2 x0
    rw [hdd]; unfold dd p0 dl
    rw [← hl]
    nth_rewrite 2 [← s]
    field_simp
  -- events on a sample
  let L1 : (Fin l → Perm (Fin (2 * n))) → Prop := LB Δ
  let H2 : (Fin l → Perm (Fin (2 * n))) → Prop := TH ((1 - 62 * η) * d ^ 20)
  let H3 : (Fin l → Perm (Fin (2 * n))) → Prop := TH ((1 + β / 4) * d ^ 20)
  let nH2 : (Fin l → Perm (Fin (2 * n))) → Prop := nTH ((1 - 62 * η) * d ^ 20)
  let pG := prob (2 * n) (NG η n)
  have cV : Fintype.card (Fin (2 * n - 1)) = 2 * n - 1 := Fintype.card_fin _
  have qδ : (l / ((2 * n - 1 : ℕ) : ℝ)) * dl n ≥ d := by
    have D0 : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ D0]
    have : ((2 * n - 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    calc _ ≤ d * ((2 * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left this d0.le
      _ = _ := by rw [dN]; ring
  -- what a good factorization gives
  have big : ∀ F ∈ factorizations (2 * n), Good η n F → Big (adj F) (dl n) := by
    intro F hF hG
    have hm := ((mem_factorizations).1 hF).1
    refine ⟨fun a b => by unfold adj; rw [con_comm], fun a b => by unfold adj; split_ifs <;> simp, fun a => ?_, fun a => ?_, δ0⟩
    · unfold adj; exact if_neg fun q => con_ne (by omega) q (hm a) (hm a) ⟨0, by omega⟩ rfl
    · exact (hG a).2.trans (mul_le_mul_of_nonneg_right (by linarith) δ0.le)
  let ed : (Fin (2 * n - 1) → Perm (Fin (2 * n))) → Finset (Fin (2 * n - 1)) → Prop := fun F S =>
    qS (adj F) S ≤ (1 - η) ^ 2 * (Pk (2 * n - 1) l 2 * ((2 * n - 1 : ℕ) * dl n))
  have edge : ∀ F ∈ factorizations (2 * n), Good η n F → Ex (Fin (2 * n - 1)) l (fun S => if ed F S then 1 else 0) ≤ η := by
    intro F hF hG
    have := edges (l := l) (big F hF hG) l4 (by rw [cV]; exact lD) hη (by linarith) (fun a => (hG a).1)
      (by rw [cV]; linarith [Kd.2.2.2])
    rw [cV] at this
    refine this.trans ?_
    have h5 : 1280 / η ^ 3 ≤ l := Kl.2.1
    rw [div_le_iff₀ (by positivity)] at h5 ⊢
    calc (1280 : ℝ) ≤ l * η ^ 3 := h5
      _ = _ := by ring
  have sample : ∀ F ∈ factorizations (2 * n), ∀ S : Finset (Fin (2 * n - 1)), S.card = l → ¬ ed F S → ¬ L1 (pick F S) →
      H2 (pick F S) ∧ ∀ g : Fin (2 * n - 1) → ℝ, ∑ a ∈ S, g a ^ 2 ≤ 8 * (l / (2 * n - 1 : ℕ)) →
        (∑ a ∈ S, g a) ^ 2 ≤ 16 * (l / (2 * n - 1 : ℕ)) →
        Pk (2 * n - 1) l 2 * (θ * dl n) / 2 ≤ |qS (fun a b => adj F a b * g a * g b) S| → H3 (pick F S) := by
    intro F hF S hS he hL
    have hm := ((mem_factorizations).1 hF).1
    have hrow : ∀ u, ∑ v, mat (pick (l := l) F S) u v ≤ Δ := fun u => by
      by_contra hc; exact hL ⟨u, (not_le.1 hc).le⟩
    obtain ⟨o1, o2⟩ := one_sample (θ := θ) (by omega) hm hS l4 lD Δ0 hη (by linarith) δ0 d0 θ0 hrow num dN.le Kl.2.2.1 (not_le.1 he).le
    obtain ⟨a1, a2⟩ := arith (I := inj 17 (mat (pick (l := l) F S))) hη β0 β1 hηβ d20 (pow61 (by linarith))
    have e1 : ((1 - η) ^ 3 * d) ^ 20 = (1 - η) ^ 60 * d ^ 20 := by rw [mul_pow, ← pow_mul]
    have e2 : (θ / 32 * d) ^ 20 = β * d ^ 20 := by rw [mul_pow, hβ]
    rw [e1] at o1 o2
    refine ⟨a1 o1, fun g g1 g2 g3 => a2 ?_⟩
    have := o2 g g1 g2 g3
    rw [e2] at this
    exact this
  -- step 1
  have pG0 : pG = EU (2 * n) fun F => if NG η n F then (1 : ℝ) else 0 := by
    exact prob_eq_EU _
  have s1 : u (2 * n) l nH2 ≤ pG + (η + u (2 * n) l L1) := by
    rw [u_avg lD, u_avg lD, pG0]
    have : EU (2 * n) (fun F => (if NG η n F then (1 : ℝ) else 0) + (η + Ex (Fin (2 * n - 1)) l fun S => if L1 (pick F S) then 1 else 0)) =
        EU (2 * n) (fun F => if NG η n F then (1 : ℝ) else 0) + (η + EU (2 * n) fun F => Ex (Fin (2 * n - 1)) l fun S => if L1 (pick F S) then 1 else 0) := by
      rw [EU_add', EU_add', EU_const' ne]
    rw [← this]
    refine EU_mono' fun F hF => ?_
    have x0 : ∀ E : Finset (Fin (2 * n - 1)) → Prop, 0 ≤ Ex (Fin (2 * n - 1)) l fun S => if E S then 1 else 0 := fun E =>
      div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    by_cases hG : Good η n F
    · rw [if_neg (show ¬ NG η n F from not_not.2 hG), zero_add]
      refine le_trans ?_ (add_le_add_left (edge F hF hG) _)
      rw [← Ex_add]
      refine Ex_mono fun S hS => ?_
      by_cases he : ed F S <;> by_cases hL : L1 (pick F S)
      · simp only [he, hL, if_true]; split_ifs <;> norm_num
      · simp only [he, hL, if_true, if_false]; split_ifs <;> norm_num
      · simp only [he, hL, if_true, if_false]; split_ifs <;> norm_num
      · have := (sample F hF S hS he hL).1
        rw [if_neg (show ¬ nH2 _ from not_not.2 this)]; simp [he, hL]
    · rw [if_pos (show NG η n F from hG)]
      have : (Ex (Fin (2 * n - 1)) l fun S => if nH2 (pick F S) then 1 else 0) ≤ 1 := by
        refine (Ex_mono (g := fun _ => 1) fun S _ => by split_ifs <;> norm_num).trans (le_of_eq (Ex_const (by rw [cV]; exact lD) 1))
      linarith [x0 fun S => L1 (pick F S)]
  -- step 2
  have s2 : 3 / 4 * prob (2 * n) (Bad θ n) ≤ pG + (η + u (2 * n) l L1 + u (2 * n) l H3) := by
    rw [u_avg lD, u_avg lD, pG0, prob_eq_EU, ← EU_mul']
    have : EU (2 * n) (fun F => (if NG η n F then (1 : ℝ) else 0) + (η + (Ex (Fin (2 * n - 1)) l fun S => if L1 (pick F S) then 1 else 0) +
          Ex (Fin (2 * n - 1)) l fun S => if H3 (pick F S) then 1 else 0)) =
        EU (2 * n) (fun F => if NG η n F then (1 : ℝ) else 0) + (η + (EU (2 * n) fun F => Ex (Fin (2 * n - 1)) l fun S => if L1 (pick F S) then 1 else 0) +
          EU (2 * n) fun F => Ex (Fin (2 * n - 1)) l fun S => if H3 (pick F S) then 1 else 0) := by
      rw [EU_add', EU_add', EU_add', EU_const' ne]
    rw [← this]
    refine EU_mono' fun F hF => ?_
    have x0 : ∀ E : Finset (Fin (2 * n - 1)) → Prop, 0 ≤ Ex (Fin (2 * n - 1)) l fun S => if E S then 1 else 0 := fun E =>
      div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    have y1 := x0 fun S => L1 (pick F S)
    have y2 := x0 fun S => H3 (pick F S)
    by_cases hG : Good η n F
    swap
    · rw [if_pos (show NG η n F from hG)]; split_ifs <;> linarith
    rw [if_neg (show ¬ NG η n F from not_not.2 hG), zero_add]
    by_cases hB : Bad θ n F
    swap
    · rw [if_neg hB, mul_zero]; linarith
    rw [if_pos hB, mul_one]
    obtain ⟨g, g0, g1, g2⟩ := hB
    have dir := direction (l := l) (big F hF hG) l4 (by rw [cV]; exact lD) θ0 θ1 (by rw [cV]; linarith [Kd.1]) g0 g1 g2
    rw [cV] at dir
    have ed1 := edge F hF hG
    have one : (1 : ℝ) = Ex (Fin (2 * n - 1)) l fun _ => 1 := (Ex_const (by rw [cV]; exact lD) 1).symm
    have cover : (Ex (Fin (2 * n - 1)) l fun _ => (1 : ℝ)) ≤ Ex (Fin (2 * n - 1)) l fun S =>
        (if ∑ a ∈ S, g a ^ 2 ≤ 8 * (l / (2 * n - 1 : ℕ)) ∧ (∑ a ∈ S, g a) ^ 2 ≤ 16 * (l / (2 * n - 1 : ℕ)) ∧
          Pk (2 * n - 1) l 2 * (θ * dl n) / 2 ≤ |qS (fun a b => adj F a b * g a * g b) S| then 0 else 1) +
        ((if ed F S then 1 else 0) + ((if L1 (pick F S) then 1 else 0) + if H3 (pick F S) then 1 else 0)) := by
      refine Ex_mono fun S hS => ?_
      have n1 : (0 : ℝ) ≤ if ed F S then 1 else 0 := by split_ifs <;> norm_num
      have n2 : (0 : ℝ) ≤ if L1 (pick F S) then 1 else 0 := by split_ifs <;> norm_num
      have n3 : (0 : ℝ) ≤ if H3 (pick F S) then 1 else 0 := by split_ifs <;> norm_num
      by_cases hc : ∑ a ∈ S, g a ^ 2 ≤ 8 * (l / (2 * n - 1 : ℕ)) ∧ (∑ a ∈ S, g a) ^ 2 ≤ 16 * (l / (2 * n - 1 : ℕ)) ∧
          Pk (2 * n - 1) l 2 * (θ * dl n) / 2 ≤ |qS (fun a b => adj F a b * g a * g b) S|
      swap
      · rw [if_neg hc]; linarith
      rw [if_pos hc]
      by_cases he : ed F S
      · rw [if_pos he]; linarith
      by_cases hL : L1 (pick F S)
      · rw [if_pos hL]; linarith
      rw [if_pos ((sample F hF S hS he hL).2 g hc.1 hc.2.1 hc.2.2)]; linarith
    rw [← one, Ex_add, Ex_add, Ex_add] at cover
    linarith
  -- comparison with the sequential construction
  have c1 := (abs_le.1 (cmp L1)).2
  have c2 := (abs_le.1 (cmp nH2)).1
  have c3 := (abs_le.1 (cmp H3)).2
  have e1 : EQ n l (fun σ => if L1 σ then 1 else 0) ≤ η := by
    refine le_trans (le_of_eq ?_) ((h4 n m4 Δ Δ0 (by push_cast; linarith [KD.2.2.2])).trans star)
    unfold EQ
    refine sum_congr rfl fun σ _ => ?_
    beta_reduce
    by_cases h : L1 σ
    · have h' : ∃ i, Δ ≤ ∑ k, mat σ i k := h
      rw [if_pos h]; exact congrArg _ (if_pos h').symm
    · have h' : ¬ ∃ i, Δ ≤ ∑ k, mat σ i k := h
      rw [if_neg h]; exact congrArg _ (if_neg h').symm
  have nonneg : ∀ σ : Fin l → Perm (Fin (2 * n)), 0 ≤ inj 17 (mat σ) := fun σ =>
    inj_nonneg fun u v => by unfold mat; split_ifs <;> norm_num
  -- the mean number of cycles
  have pt : ∀ σ : Fin l → Perm (Fin (2 * n)), (1 - 62 * η) * d ^ 20 + (-1 * d ^ 20) * (if nH2 σ then 1 else 0) +
      (β / 4 * d ^ 20) * (if H3 σ then 1 else 0) ≤ inj 17 (mat σ) := by
    intro σ
    have p := nonneg σ
    by_cases h3 : H3 σ
    · have h3' : (1 + β / 4) * d ^ 20 ≤ inj 17 (mat σ) := h3
      have : H2 σ := le_trans (mul_le_mul_of_nonneg_right (by linarith) d20.le) h3'
      rw [if_neg (show ¬ nH2 _ from not_not.2 this), if_pos h3]
      have : 0 ≤ η * d ^ 20 := by positivity
      linarith
    · rw [if_neg h3]
      by_cases h2 : H2 σ
      · rw [if_neg (show ¬ nH2 _ from not_not.2 h2)]
        have : (1 - 62 * η) * d ^ 20 ≤ inj 17 (mat σ) := h2
        linarith
      · rw [if_pos (show nH2 σ from h2)]
        have : 0 ≤ η * d ^ 20 := by positivity
        linarith
  have low : (1 - 62 * η) * d ^ 20 * (∑ σ, seqLaw (2 * n) l σ) - d ^ 20 * EQ n l (fun σ => if nH2 σ then 1 else 0) +
      β / 4 * d ^ 20 * EQ n l (fun σ => if H3 σ then 1 else 0) ≤ (1 + η) * d ^ 20 := by
    refine le_trans (le_of_eq ?_) ((EQ_mono pt).trans mean)
    unfold EQ
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  have low2 : (1 - 63 * η) - EQ n l (fun σ => if nH2 σ then 1 else 0) + β / 4 * EQ n l (fun σ => if H3 σ then 1 else 0) ≤ 1 + η := by
    refine le_of_mul_le_mul_right ?_ d20
    refine le_trans ?_ low
    have h5 : (1 - 63 * η) ≤ (1 - 62 * η) * ∑ σ, seqLaw (2 * n) l σ := by
      calc _ ≤ (1 - 62 * η) * (1 - η) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left mass (by linarith)
    have := mul_le_mul_of_nonneg_right h5 d20.le
    linarith
  have e3 : EQ n l (fun σ => if H3 σ then 1 else 0) ≤ 4 / β * (68 * η + pG) := by
    have : β / 4 * EQ n l (fun σ => if H3 σ then 1 else 0) ≤ 68 * η + pG := by linarith
    calc _ = 4 / β * (β / 4 * EQ n l (fun σ => if H3 σ then 1 else 0)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have pG' : 0 ≤ pG := by simp only [pG]; unfold prob; positivity
  exact fin_arith β0 β1 hη pG' (by linarith)

/-- The sum of a row is the degree in the graph of the statement. -/
lemma deg_eq {n : ℕ} (hn : 2 ≤ n) {F : Fin (2 * n - 1) → Perm (Fin (2 * n))} (hF : IsOneFactorization F) :
    (∀ a b, (if (compat F).Adj a b then (1 : ℝ) else 0) = adj F a b) ∧ ∀ a, (((compat F).degree a : ℕ) : ℝ) = ∑ b, adj F a b := by
  have key : ∀ a b, (compat F).Adj a b ↔ con (F a) (F b) := by
    intro a b
    unfold compat
    rw [SimpleGraph.fromRel_adj, ← Degrees.con_iff_hamiltonian (by omega) (hF.1 a) (hF.1 b),
      ← Degrees.con_iff_hamiltonian (by omega) (hF.1 b) (hF.1 a), con_comm (σ := F b), or_self]
    refine ⟨fun h => h.2, fun h => ⟨fun q => ?_, h⟩⟩
    subst q
    exact con_ne (by omega) h (hF.1 a) (hF.1 a) ⟨0, by omega⟩ rfl
  have e : ∀ a b, (if (compat F).Adj a b then (1 : ℝ) else 0) = adj F a b := fun a b => by
    unfold adj; by_cases h : con (F a) (F b)
    · rw [if_pos h, if_pos ((key a b).2 h)]
    · rw [if_neg h, if_neg fun q => h ((key a b).1 q)]
  refine ⟨e, fun a => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun b _ => by rw [← e a b]; push_cast; rfl

lemma prob_le_one' {N : ℕ} (P : (Fin (N - 1) → Perm (Fin N)) → Prop) : prob N P ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

lemma prob_compl {N : ℕ} (h : (factorizations N).Nonempty) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) :
    prob N P + prob N (fun F => ¬ P F) = 1 := by
  unfold prob
  have c : ((factorizations N).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
  rw [← add_div, div_eq_one_iff_eq c]
  have := card_filter_add_card_filter_not (s := factorizations N) P
  rw [← this]; push_cast; congr

theorem spectrum_of_degrees (H : TheoremDegrees) : TheoremSpectrum := by
  intro ε hε
  have c0 := c_pos
  set θ : ℝ := min 1 (ε / (2 * c)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θc : θ * c ≤ ε / 2 := by
    calc _ ≤ ε / (2 * c) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) c0.le
      _ = _ := by field_simp
  rw [Metric.tendsto_atTop]
  intro ζ hζ
  generalize hβ : (θ / 32) ^ 20 = β
  have β0 : 0 < β := by rw [← hβ]; positivity
  set η : ℝ := min (β / 1000) (min (ζ * β / 8000) (min (ζ / 8) (ε / (12 * c)))) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ β / 1000 := min_le_left _ _
  have η2 : η ≤ ζ * β / 8000 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ ζ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have η4 : η * c ≤ ε / 12 := by
    calc _ ≤ ε / (12 * c) * c := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) c0.le
      _ = _ := by field_simp
  obtain ⟨n₁, h1⟩ := bad_small θ0 θ1 η0 (by rw [hβ]; exact η1)
  have degs := H (η * c) (by positivity)
  rw [Metric.tendsto_atTop] at degs
  obtain ⟨n₂, h2⟩ := degs η η0
  obtain ⟨n₃, h3⟩ := eventually_atTop.1 eventually_nonempty
  obtain ⟨n₄, h4⟩ := exists_nat_ge (12 * c / ε)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ 2))), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨m1, m2, m3, m4, m5⟩ := hn
  have ne := h3 n m3
  have g1 := h1 n m1
  rw [hβ] at g1
  have x0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  set X := Real.sqrt ((2 * n : ℕ) : ℝ) with hX
  have X0 : 0 < X := Real.sqrt_pos.2 x0
  have XX : X * X = ((2 * n : ℕ) : ℝ) := Real.mul_self_sqrt x0.le
  have edl : dl n = c * X := rfl
  -- good degrees
  have g2 : prob (2 * n) (NG η n) ≤ η := by
    have := h2 n m2
    rw [Real.dist_eq] at this
    have p1 := prob_compl ne fun F => ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * Real.sqrt (2 * n : ℕ)| ≤ η * c * Real.sqrt (2 * n : ℕ)
    have p2 : prob (2 * n) (NG η n) ≤ prob (2 * n) fun F => ¬ ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * Real.sqrt (2 * n : ℕ)| ≤
        η * c * Real.sqrt (2 * n : ℕ) := by
      rw [prob_eq_EU, prob_eq_EU]
      refine EU_mono' fun F hF => ?_
      by_cases hG : Good η n F
      · rw [if_neg (show ¬ NG η n F from not_not.2 hG)]; split_ifs <;> norm_num
      · rw [if_pos (show NG η n F from hG), if_pos]
        intro hc
        apply hG
        intro a
        have := hc a
        rw [(deg_eq m5 (mem_factorizations.1 hF)).2 a, ← hX, abs_le] at this
        rw [edl]
        constructor <;> linarith
    have := (abs_lt.1 this).1
    linarith
  have small : prob (2 * n) (Bad θ n) + prob (2 * n) (NG η n) ≤ 3 / 8 * ζ := by
    have a1 : 1000 / β * (η + prob (2 * n) (NG η n)) ≤ 1000 / β * (2 * (ζ * β / 8000)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : 1000 / β * (2 * (ζ * β / 8000)) = ζ / 4 := by field_simp; norm_num
    rw [a2] at a1
    linarith
  set T : (Fin (2 * n - 1) → Perm (Fin (2 * n))) → Prop := fun F => ∀ f g : Fin (2 * n - 1) → ℝ,
    |∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - c / Real.sqrt (2 * n : ℕ)) * f i * g k| ≤
      ε * Real.sqrt (2 * n : ℕ) * (Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ k, g k ^ 2)) with hT
  have main : prob (2 * n) (fun F => ¬ T F) ≤ prob (2 * n) (Bad θ n) + prob (2 * n) (NG η n) := by
    rw [prob_eq_EU, prob_eq_EU, prob_eq_EU, ← EU_add']
    refine EU_mono' fun F hF => ?_
    have hO := mem_factorizations.1 hF
    by_cases hB : Bad θ n F
    · rw [if_pos hB]; split_ifs <;> norm_num
    by_cases hG : Good η n F
    swap
    · rw [if_neg hB, if_pos (show NG η n F from hG)]; split_ifs <;> norm_num
    rw [if_neg hB, if_neg (show ¬ NG η n F from not_not.2 hG), add_zero]
    refine le_of_eq (if_neg (not_not.2 ?_))
    intro f g
    have cV : Fintype.card (Fin (2 * n - 1)) = 2 * n - 1 := Fintype.card_fin _
    have nb := norm_bound (A := adj F) (fun a b => by unfold adj; rw [con_comm]) (s := c / X) (κ := η * (c * X) + c / X) (τ := θ * (c * X))
      (by rw [cV]; omega) (fun a => ?_) (fun g g0 g1 => ?_) f g
    · have e : ∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - c / Real.sqrt (2 * n : ℕ)) * f i * g k =
          bf (fun a b => adj F a b - c / X) f g :=
        sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [(deg_eq m5 hO).1]
      rw [e]
      refine nb.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (nm_nonneg f) (nm_nonneg g))
      -- the numbers
      have b1 : c / X ≤ ε / 12 * X := by
        rw [div_le_iff₀ X0, mul_assoc, XX]
        have : 12 * c / ε ≤ n := h4.trans (by exact_mod_cast m4)
        rw [div_le_iff₀ hε] at this
        push_cast; nlinarith [mul_pos hε (by linarith [x0] : (0 : ℝ) < ((2 * n : ℕ) : ℝ))]
      have b2 : η * (c * X) ≤ ε / 12 * X := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right η4 X0.le
      have b3 : θ * (c * X) ≤ ε / 2 * X := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right θc X0.le
      linarith
    · -- rows
      rw [sum_sub_distrib, sum_const, card_univ, cV, nsmul_eq_mul]
      obtain ⟨l1, l2⟩ := hG a
      rw [edl] at l1 l2
      have e : ((2 * n - 1 : ℕ) : ℝ) * (c / X) = c * X - c / X := by
        rw [Nat.cast_sub (by omega), ← XX]; field_simp; push_cast; ring
      rw [e, abs_le]
      have : 0 < c / X := by positivity
      constructor <;> linarith
    · by_contra hc
      exact hB ⟨g, g0, g1, (not_le.1 hc).le⟩
  have pc := prob_compl ne T
  rw [Real.dist_eq, abs_lt]
  have := prob_le_one' (N := 2 * n) T
  constructor
  · change -ζ < prob (2 * n) T - 1; linarith
  · change prob (2 * n) T - 1 < ζ; linarith

end
end CircularSchedules.Spec
