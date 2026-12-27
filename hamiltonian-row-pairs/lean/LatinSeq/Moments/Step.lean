module

public import LatinSeq.Moments.Basic

@[expose] public section

/-!
# The trivial bound and one switching step

* `abs_moment_le`: `|E a_H| ≤ (9 p)^|H|`.
* `Lev.recursion`: `p q E a_{H + uv} = - E a_{H + ub + ab + av}`, up to an error which gains one factor `1/n`.
-/

namespace LatinSeq.Moments

open Finset Equiv
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-! ## The trivial bound -/

/-- The indicator of an edge. -/
def ix (G : Bip n) (e : Fin n × Fin n) : ℝ := if G e.1 e.2 then 1 else 0

/-- The indicator that `G` contains `H`. -/
def hs (H : Finset (Fin n × Fin n)) (G : Bip n) : ℝ := ∏ e ∈ H, ix G e

lemma ix_nonneg (G : Bip n) (e) : 0 ≤ ix G e := by unfold ix; split_ifs <;> norm_num

lemma ix_le_one (G : Bip n) (e) : ix G e ≤ 1 := by unfold ix; split_ifs <;> norm_num

lemma hs_nonneg (H : Finset (Fin n × Fin n)) (G : Bip n) : 0 ≤ hs H G := prod_nonneg fun _ _ => ix_nonneg _ _

lemma hs_le_one (H : Finset (Fin n × Fin n)) (G : Bip n) : hs H G ≤ 1 :=
  prod_le_one₀ (fun _ _ => ix_nonneg _ _) fun _ _ => ix_le_one _ _

lemma sum_ix_row {G : Bip n} (hG : G ∈ regs n j) (c : Fin n) : ∑ s, ix G (c, s) = j := by
  unfold ix; rw [sum_boole]; exact_mod_cast (mem_regs.1 hG).1 c

lemma sum_ix_col {G : Bip n} (hG : G ∈ regs n j) (s : Fin n) : ∑ c, ix G (c, s) = j := by
  unfold ix; rw [sum_boole]; exact_mod_cast (mem_regs.1 hG).2 s

lemma count_switch {G : Bip n} (hG : G ∈ regs n j) {VL VR : Finset (Fin n)} (hj : 8 * j ≤ n) (hL : 8 * VL.card ≤ n)
    (hR : 8 * VR.card ≤ n) (u v : Fin n) :
    (n : ℝ) * j / 2 ≤ ∑ a ∈ VLᶜ, ∑ b ∈ VRᶜ, if G a b ∧ ¬G u b ∧ ¬G a v then (1 : ℝ) else 0 := by
  have e1 : ∑ a ∈ VLᶜ, ∑ b ∈ VRᶜ, (if G a b ∧ ¬G u b ∧ ¬G a v then (1 : ℝ) else 0) =
      ∑ a, ∑ b, if a ∈ VL ∨ b ∈ VR then 0 else if G a b ∧ ¬G u b ∧ ¬G a v then (1 : ℝ) else 0 := by
    rw [← sum_subset (subset_univ VLᶜ)]
    · refine sum_congr rfl fun a ha => ?_
      rw [← sum_subset (subset_univ VRᶜ)]
      · refine sum_congr rfl fun b hb => ?_
        have q : ¬(a ∈ VL ∨ b ∈ VR) := not_or.2 ⟨mem_compl.1 ha, mem_compl.1 hb⟩
        rw [if_neg q]
      · intro b _ hb
        rw [if_pos (Or.inr (by simpa using hb))]
    · intro a _ ha
      exact sum_eq_zero fun b _ => by rw [if_pos (Or.inl (by simpa using ha))]
  have pt : ∀ a b, ix G (a, b) - ix G (a, b) * ix G (u, b) - ix G (a, b) * ix G (a, v) -
      (if a ∈ VL then ix G (a, b) else 0) - (if b ∈ VR then ix G (a, b) else 0) ≤
      if a ∈ VL ∨ b ∈ VR then 0 else if G a b ∧ ¬G u b ∧ ¬G a v then (1 : ℝ) else 0 := by
    intro a b
    unfold ix
    by_cases h1 : G a b <;> by_cases h2 : G u b <;> by_cases h3 : G a v <;> by_cases h4 : a ∈ VL <;>
      by_cases h5 : b ∈ VR <;> simp [h1, h2, h3, h4, h5]
    norm_num
  have s1 : ∑ a, ∑ b, ix G (a, b) = n * j := by
    rw [sum_congr rfl fun a _ => sum_ix_row hG a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∑ a, ∑ b, ix G (a, b) * ix G (u, b) = j * j := by
    rw [sum_comm]
    simp only [← sum_mul, sum_ix_col hG]
    rw [← mul_sum, sum_ix_row hG]
  have s3 : ∑ a, ∑ b, ix G (a, b) * ix G (a, v) = j * j := by
    simp only [← sum_mul, sum_ix_row hG]
    rw [← mul_sum, sum_ix_col hG]
  have s4 : ∑ a, ∑ b, (if a ∈ VL then ix G (a, b) else 0) = VL.card * j := by
    have : ∀ a, ∑ b, (if a ∈ VL then ix G (a, b) else 0) = if a ∈ VL then (j : ℝ) else 0 := fun a => by
      split_ifs
      exacts [sum_ix_row hG a, sum_const_zero]
    rw [sum_congr rfl fun a _ => this a, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have s5 : ∑ a, ∑ b, (if b ∈ VR then ix G (a, b) else 0) = VR.card * j := by
    rw [sum_comm]
    have : ∀ b, ∑ a, (if b ∈ VR then ix G (a, b) else 0) = if b ∈ VR then (j : ℝ) else 0 := fun a => by
      split_ifs
      exacts [sum_ix_col hG a, sum_const_zero]
    rw [sum_congr rfl fun a _ => this a, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [e1]
  refine le_trans ?_ (sum_le_sum fun a _ => sum_le_sum fun b _ => pt a b)
  simp only [sum_sub_distrib, s1, s2, s3, s4, s5]
  have a1 : (8 : ℝ) * j ≤ n := by exact_mod_cast hj
  have a2 : (8 : ℝ) * VL.card ≤ n := by exact_mod_cast hL
  have a3 : (8 : ℝ) * VR.card ≤ n := by exact_mod_cast hR
  have a0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith

lemma hs_step {VL VR : Finset (Fin n)} (hj1 : 1 ≤ j) (hj : 8 * j ≤ n) (hL : 8 * VL.card ≤ n) (hR : 8 * VR.card ≤ n)
    {H : Finset (Fin n × Fin n)} (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) {u v : Fin n} (hu : u ∈ VL)
    (hv : v ∈ VR) (he : (u, v) ∉ H) :
    EL n j (hs (insert (u, v) H)) ≤ 2 * pdens n j * EL n j (hs H) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos u)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : ∀ a ∈ VLᶜ, ∀ b ∈ VRᶜ,
      EL n j (fun G => if (G u v ∧ G a b) ∧ ¬G u b ∧ ¬G a v then hs H G else 0) ≤
        EL n j fun G => hs H G * (ix G (u, b) * ix G (a, v)) := by
    intro a ha b hb
    have ha' := mem_compl.1 ha
    have hb' := mem_compl.1 hb
    have hf : ∀ G, hs H (sw u a v b G) = hs H G := by
      intro G
      refine prod_congr rfl fun e he' => ?_
      obtain ⟨c, s⟩ := e
      have : sw u a v b G c s = G c s := by
        unfold sw
        split_ifs with h
        · have q1 := h1 _ he'
          have q2 := h2 _ he'
          simp only at q1 q2
          rcases h with rfl | rfl
          · rw [swap_apply_of_ne_of_ne (fun e => he (by rwa [← e])) fun e => hb' (by rwa [← e])]
          · exact absurd q1 ha'
        · rfl
      simp only [ix, this]
    rw [switch (fun e => ha' (by rwa [← e])) (fun e => hb' (by rwa [← e])) _ hf]
    refine EL_mono fun G _ => ?_
    unfold ix
    have := hs_nonneg H G
    by_cases c1 : G u b <;> by_cases c2 : G a v <;> by_cases c3 : G u v <;> by_cases c4 : G a b <;>
      simp [c1, c2, c3, c4, this]
  have tot := sum_le_sum fun a ha => sum_le_sum (key a ha)
  simp only [← P_sum] at tot
  have lo : (n : ℝ) * j / 2 * EL n j (hs (insert (u, v) H)) ≤ EL n j fun G => ∑ a ∈ VLᶜ, ∑ b ∈ VRᶜ,
      if (G u v ∧ G a b) ∧ ¬G u b ∧ ¬G a v then hs H G else 0 := by
    rw [← P_mul]
    refine EL_mono fun G hG => ?_
    have c := count_switch hG (VL := VL) (VR := VR) hj hL hR u v
    have h0 : 0 ≤ hs (insert (u, v) H) G := hs_nonneg _ _
    refine (mul_le_mul_of_nonneg_right c h0).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [hs, prod_insert he]
    unfold ix hs
    by_cases c1 : G u b <;> by_cases c2 : G a v <;> by_cases c3 : G u v <;> by_cases c4 : G a b <;>
      simp [c1, c2, c3, c4, ix]
  have up : (EL n j fun G => ∑ a ∈ VLᶜ, ∑ b ∈ VRᶜ, hs H G * (ix G (u, b) * ix G (a, v))) ≤
      j * j * EL n j (hs H) := by
    rw [← P_mul]
    refine EL_mono fun G hG => ?_
    have : ∑ a ∈ VLᶜ, ∑ b ∈ VRᶜ, hs H G * (ix G (u, b) * ix G (a, v)) =
        hs H G * ((∑ b ∈ VRᶜ, ix G (u, b)) * ∑ a ∈ VLᶜ, ix G (a, v)) := by
      rw [sum_mul_sum, sum_comm, mul_sum]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]
    rw [this, mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => ix_nonneg _ _) hj0.le) (hs_nonneg _ _)
    · rw [← sum_ix_row hG u]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ix_nonneg _ _
    · rw [← sum_ix_col hG v]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ix_nonneg _ _
  have h := (lo.trans tot).trans up
  have hp : pdens n j = j / n := rfl
  rw [hp, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hn]
  have : (j : ℝ) / 2 * (EL n j (hs (insert (u, v) H)) * n) ≤ j / 2 * (2 * j * EL n j (hs H)) := by
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma hs_moment (hj1 : 1 ≤ j) (hjn : j ≤ n) (H : Finset (Fin n × Fin n)) (hH : 8 * H.card ≤ n) :
    EL n j (hs H) ≤ (8 * pdens n j) ^ H.card := by
  have hp := pdens_pos hj1 hjn
  by_cases hj : 8 * j ≤ n
  · have : EL n j (hs H) ≤ (2 * pdens n j) ^ H.card := by
      induction H using Finset.induction with
      | empty => rw [card_empty, pow_zero]; exact (EL_const hjn 1).le
      | insert e s he ih =>
        rw [card_insert_of_notMem he] at hH ⊢
        have ih' := ih (by omega)
        have c1 : ((insert e s).image Prod.fst).card ≤ s.card + 1 :=
          card_image_le.trans (card_insert_of_notMem he).le
        have c2 : ((insert e s).image Prod.snd).card ≤ s.card + 1 :=
          card_image_le.trans (card_insert_of_notMem he).le
        have h := hs_step (VL := (insert e s).image Prod.fst) (VR := (insert e s).image Prod.snd) hj1 hj
          (by omega) (by omega) (H := s) (fun x hx => mem_image_of_mem _ (mem_insert_of_mem hx))
          (fun x hx => mem_image_of_mem _ (mem_insert_of_mem hx)) (u := e.1) (v := e.2)
          (mem_image_of_mem _ (mem_insert_self _ _)) (mem_image_of_mem _ (mem_insert_self _ _)) he
        refine h.trans ((mul_le_mul_of_nonneg_left ih' (by positivity)).trans_eq ?_)
        rw [pow_succ]; ring
    exact this.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have h1 : EL n j (hs H) ≤ 1 := (EL_mono fun G _ => hs_le_one H G).trans_eq (EL_const hjn 1)
    refine h1.trans (one_le_pow₀ ?_)
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h8 : (n : ℝ) ≤ 8 * j := by exact_mod_cast (by omega : n ≤ 8 * j)
    rw [pdens, mul_div_assoc', le_div_iff₀ hn]
    linarith

/-- The trivial bound. -/
lemma abs_moment_le (hj1 : 1 ≤ j) (hjn : j ≤ n) (H : Finset (Fin n × Fin n)) (hH : 8 * H.card ≤ n) :
    |EL n j (aH j H)| ≤ (9 * pdens n j) ^ H.card := by
  have hp := pdens_pos hj1 hjn
  have pt : ∀ G : Bip n, |aH j H G| ≤ ∑ T ∈ H.powerset, pdens n j ^ (H \ T).card * hs T G := by
    intro G
    have e : (∑ T ∈ H.powerset, pdens n j ^ (H \ T).card * hs T G) = ∏ e ∈ H, (ix G e + pdens n j) := by
      rw [prod_add]
      exact sum_congr rfl fun T _ => by rw [prod_const, mul_comm]; rfl
    rw [e, aH, abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_pos hp, ix]
    split_ifs <;> simp
  refine (EL_abs _).trans ((EL_mono fun G _ => pt G).trans ?_)
  rw [P_sum]
  have e : (9 * pdens n j) ^ H.card =
      ∑ T ∈ H.powerset, (8 * pdens n j) ^ T.card * pdens n j ^ (H.card - T.card) := by
    rw [sum_pow_mul_eq_add_pow (8 * pdens n j) (pdens n j) H]
    congr 1; ring
  rw [e]
  refine sum_le_sum fun T hT => ?_
  have hsub := mem_powerset.1 hT
  have hc := card_le_card hsub
  rw [P_mul _ _ (hs T), card_sdiff_of_subset hsub, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs_moment hj1 hjn T (by omega)) (pow_nonneg hp.le _)

/-! ## One switching step -/

/-- The bounds of the previous level. -/
structure Lev (n j K : ℕ) (B : ℕ → ℝ) : Prop where
  j1 : 1 ≤ j
  jn : j ≤ n
  B0 : ∀ k, 0 ≤ B k
  anti : Antitone B
  mom : ∀ H : Finset (Fin n × Fin n), H.card ≤ K → |EL n j (aH j H)| ≤ pdens n j ^ H.card * B H.card

section
variable {K : ℕ} {B : ℕ → ℝ}

lemma abs_one_sub_two_mul {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : |1 - 2 * p| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

/-- One more factor, possibly repeated. -/
lemma Lev.ext (L : Lev n j K B) {H : Finset (Fin n × Fin n)} (e : Fin n × Fin n) (hK : H.card + 1 ≤ K) :
    |EL n j fun G => aH j H G * cen j G e| ≤ 2 * (pdens n j ^ H.card * B (H.card - 1)) := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  have hp1 := pdens_le_one L.jn
  have mono : ∀ a b : ℕ, H.card ≤ a → H.card - 1 ≤ b →
      pdens n j ^ a * B b ≤ pdens n j ^ H.card * B (H.card - 1) := fun a b ha hb =>
    mul_le_mul (pow_le_pow_of_le_one hp0 hp1 ha) (L.anti hb) (L.B0 _) (pow_nonneg hp0 _)
  by_cases he : e ∈ H
  · have hc := card_erase_add_one he
    have e1 : (fun G => aH j H G * cen j G e) = fun G => (1 - 2 * pdens n j) * aH j H G +
        pdens n j * (1 - pdens n j) * aH j (H.erase e) G := by
      ext G
      have h1 : aH j H G = aH j (H.erase e) G * cen j G e := by
        rw [← aH_insert (notMem_erase e H), insert_erase he]
      rw [h1]
      linear_combination aH j (H.erase e) G * cen_sq G e
    rw [e1, P_add _ (fun G => (1 - 2 * pdens n j) * aH j H G), P_mul _ _ (aH j H), P_mul _ _ (aH j (H.erase e)),
      two_mul (pdens n j ^ H.card * B (H.card - 1))]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_one_sub_two_mul hp0 hp1)).trans
        ((L.mom H (by omega)).trans (mono _ _ le_rfl (by omega)))
    · have c0 : 0 ≤ pdens n j * (1 - pdens n j) := mul_nonneg hp0 (by linarith)
      have c1 : pdens n j * (1 - pdens n j) ≤ pdens n j := mul_le_of_le_one_right hp0 (by linarith)
      rw [abs_mul, abs_of_nonneg c0]
      refine (mul_le_mul c1 (L.mom (H.erase e) (by omega)) (abs_nonneg _) hp0).trans ?_
      refine le_trans (le_of_eq ?_) (mono H.card (H.erase e).card le_rfl (by omega))
      rw [← hc, pow_succ]
      ring
  · have hc := card_insert_of_notMem he
    have e1 : (fun G => aH j H G * cen j G e) = aH j (insert e H) := by ext G; rw [aH_insert he]
    rw [e1, two_mul]
    have h := L.mom (insert e H) (by omega)
    rw [hc] at h
    have h2 := mono (H.card + 1) (H.card + 1) (by omega) (by omega)
    have h3 := mul_nonneg (pow_nonneg hp0 H.card) (L.B0 (H.card - 1))
    linarith

lemma div_out {V ν : ℕ} {X c : ℝ} (hn : 0 < n) (hV : 2 * V ≤ n) (hν : V ≤ ν) (hc : 0 ≤ c)
    (h : |((n : ℝ) - V) * X| ≤ V * (2 * c)) : |X| ≤ 4 * ν / n * c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (2 : ℝ) * V ≤ n := by exact_mod_cast hV
  have hν' : (V : ℝ) ≤ ν := by exact_mod_cast hν
  rw [abs_mul, abs_of_nonneg (by linarith)] at h
  have h3 : (n : ℝ) / 2 * |X| ≤ ν * (2 * c) :=
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_right hν' (by positivity)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  linarith

/-- A factor at a new symbol costs `1/n`. -/
lemma Lev.errR (L : Lev n j K B) {H : Finset (Fin n × Fin n)} {V : Finset (Fin n)} {ν m : ℕ}
    (hV : ∀ e ∈ H, e.2 ∈ V) (h2 : 2 * V.card ≤ n) (hν : V.card ≤ ν) (x : Fin n) {y : Fin n} (hy : y ∉ V)
    (hK : H.card + 1 ≤ K) (hm : m ≤ H.card - 1) :
    |EL n j fun G => aH j H G * cen j G (x, y)| ≤ 4 * ν / n * (pdens n j ^ H.card * B m) := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  refine div_out (Fin.pos x) h2 hν (mul_nonneg (pow_nonneg hp0 _) (L.B0 _)) ?_
  rw [exch_EL.centR (invR_aH hV) x hy, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => (L.ext (x, z) hK).trans ?_).trans_eq
    (nsmul_eq_mul _ _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.anti hm) (pow_nonneg hp0 _)) zero_le_two

/-- A factor at a new column costs `1/n`. -/
lemma Lev.errL (L : Lev n j K B) {H : Finset (Fin n × Fin n)} {V : Finset (Fin n)} {ν m : ℕ}
    (hV : ∀ e ∈ H, e.1 ∈ V) (h2 : 2 * V.card ≤ n) (hν : V.card ≤ ν) (y : Fin n) {x : Fin n} (hx : x ∉ V)
    (hK : H.card + 1 ≤ K) (hm : m ≤ H.card - 1) :
    |EL n j fun G => aH j H G * cen j G (x, y)| ≤ 4 * ν / n * (pdens n j ^ H.card * B m) := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  refine div_out (Fin.pos x) h2 hν (mul_nonneg (pow_nonneg hp0 _) (L.B0 _)) ?_
  rw [exch_EL.centL (invL_aH hV) y hx, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => (L.ext (z, y) hK).trans ?_).trans_eq
    (nsmul_eq_mul _ _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.anti hm) (pow_nonneg hp0 _)) zero_le_two

/-- **One switching step** at the edge `uv`, with a new column `a` and a new symbol `b`. -/
lemma Lev.recursion (L : Lev n j K B) {VL VR : Finset (Fin n)} {ν : ℕ} (hL : 2 * VL.card ≤ n)
    (hR : 2 * VR.card ≤ n) (hνL : VL.card ≤ ν) (hνR : VR.card ≤ ν) {H : Finset (Fin n × Fin n)}
    (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) {u v a b : Fin n} (hu : u ∈ VL) (hv : v ∈ VR)
    (ha : a ∉ VL) (hb : b ∉ VR) (he : (u, v) ∉ H) (hK : H.card + 3 ≤ K) {m : ℕ} (hm : m ≤ H.card - 1) :
    |pdens n j * (1 - pdens n j) * EL n j (aH j (insert (u, v) H)) +
        EL n j (aH j (insert (u, b) (insert (a, b) (insert (a, v) H))))| ≤
      32 * ν / n * (pdens n j ^ (H.card + 1) * B m) := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  have hp1 := pdens_le_one L.jn
  set p := pdens n j with hp
  set h := H.card with hh
  have hua : u ≠ a := fun e => ha (e ▸ hu)
  have hvb : v ≠ b := fun e => hb (e ▸ hv)
  have nab : (a, b) ∉ H := fun q => ha (h1 _ q)
  have nub : (u, b) ∉ H := fun q => hb (h2 _ q)
  have nav : (a, v) ∉ H := fun q => ha (h1 _ q)
  -- the sets with one or two more edges
  have cuv : (insert (u, v) H).card = h + 1 := card_insert_of_notMem he
  have cav : (insert (a, v) H).card = h + 1 := card_insert_of_notMem nav
  have n1 : (a, v) ∉ insert (u, v) H := by simp [nav, hua.symm]
  have n2 : (u, b) ∉ insert (u, v) H := by simp [nub, hvb.symm]
  have cuvav : (insert (a, v) (insert (u, v) H)).card = h + 2 := by rw [card_insert_of_notMem n1, cuv]
  have cuvub : (insert (u, b) (insert (u, v) H)).card = h + 2 := by rw [card_insert_of_notMem n2, cuv]
  set δ : ℝ := 4 * ν / n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set X : ℝ := δ * (p ^ (h + 1) * B m) with hX
  have hX0 : 0 ≤ X := mul_nonneg hδ0 (mul_nonneg (pow_nonneg hp0 _) (L.B0 _))
  have le2 : δ * (p ^ (h + 2) * B m) ≤ X :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp0 hp1 (by omega)) (L.B0 _)) hδ0
  have in1 : ∀ e ∈ insert (u, v) H, e.1 ∈ VL := by
    intro e q; rcases mem_insert.1 q with rfl | q; exacts [hu, h1 e q]
  have in2 : ∀ e ∈ insert (u, v) H, e.2 ∈ VR := by
    intro e q; rcases mem_insert.1 q with rfl | q; exacts [hv, h2 e q]
  -- one centred factor
  have T2 : |EL n j fun G => aH j H G * cen j G (a, b)| ≤ δ * (p ^ h * B m) :=
    L.errR h2 hR hνR a hb (by omega) hm
  have T3 : |EL n j fun G => aH j H G * cen j G (u, b)| ≤ δ * (p ^ h * B m) :=
    L.errR h2 hR hνR u hb (by omega) hm
  have T4 : |EL n j fun G => aH j H G * cen j G (a, v)| ≤ δ * (p ^ h * B m) :=
    L.errL h1 hL hνL v ha (by omega) hm
  -- two
  have T12 : |EL n j fun G => aH j (insert (u, v) H) G * cen j G (a, b)| ≤ X := by
    have := L.errR in2 hR hνR a hb (by omega) (m := m) (by omega)
    rwa [cuv] at this
  have T34 : |EL n j fun G => aH j (insert (a, v) H) G * cen j G (u, b)| ≤ X := by
    have := L.errR (H := insert (a, v) H)
      (by intro e q; rcases mem_insert.1 q with rfl | q; exacts [hv, h2 e q]) hR hνR u hb (by omega) (m := m)
      (by omega)
    rwa [cav] at this
  -- three
  have T134 : |EL n j fun G => aH j (insert (a, v) (insert (u, v) H)) G * cen j G (u, b)| ≤ X := by
    have := L.errR (H := insert (a, v) (insert (u, v) H))
      (by intro e q; rcases mem_insert.1 q with rfl | q; exacts [hv, in2 e q]) hR hνR u hb (by omega) (m := m)
      (by omega)
    rw [cuvav] at this
    exact this.trans le2
  have T124 : |EL n j fun G => aH j (insert (a, v) (insert (u, v) H)) G * cen j G (a, b)| ≤ X := by
    have := L.errR (H := insert (a, v) (insert (u, v) H))
      (by intro e q; rcases mem_insert.1 q with rfl | q; exacts [hv, in2 e q]) hR hνR a hb (by omega) (m := m)
      (by omega)
    rw [cuvav] at this
    exact this.trans le2
  have T123 : |EL n j fun G => aH j (insert (u, b) (insert (u, v) H)) G * cen j G (a, b)| ≤ X := by
    have := L.errL (H := insert (u, b) (insert (u, v) H))
      (by intro e q; rcases mem_insert.1 q with rfl | q; exacts [hu, in1 e q]) hL hνL b ha (by omega) (m := m)
      (by omega)
    rw [cuvub] at this
    exact this.trans le2
  -- the identity
  have main : aH j (insert (u, b) (insert (a, b) (insert (a, v) H))) = fun G =>
      aH j H G * (cen j G (a, v) * cen j G (a, b) * cen j G (u, b)) := by
    ext G
    have m1 : (a, b) ∉ insert (a, v) H := by simp [nab, hvb.symm]
    have m2 : (u, b) ∉ insert (a, b) (insert (a, v) H) := by simp [nub, hua]
    rw [aH_insert m2, aH_insert m1, aH_insert nav]; ring
  have id := switch_centred (j := j) hua hvb he nab nub nav
  have dec : (fun G => aH j H G * (p * (1 - p) *
        (cen j G (u, v) + cen j G (a, b) - cen j G (u, b) - cen j G (a, v)) +
        (1 - 2 * p) * (cen j G (u, v) * cen j G (a, b) - cen j G (u, b) * cen j G (a, v)) +
        (cen j G (u, v) + cen j G (a, b)) * (cen j G (u, b) * cen j G (a, v)) -
        cen j G (u, v) * cen j G (a, b) * (cen j G (u, b) + cen j G (a, v)))) = fun G =>
      (p * (1 - p)) * aH j (insert (u, v) H) G +
      (aH j (insert (u, b) (insert (a, b) (insert (a, v) H))) G +
      ((p * (1 - p)) * ((aH j H G * cen j G (a, b)) - (aH j H G * cen j G (u, b) + aH j H G * cen j G (a, v))) +
      ((1 - 2 * p) * (aH j (insert (u, v) H) G * cen j G (a, b) - aH j (insert (a, v) H) G * cen j G (u, b)) +
      (aH j (insert (a, v) (insert (u, v) H)) G * cen j G (u, b) -
      (aH j (insert (u, b) (insert (u, v) H)) G * cen j G (a, b) +
        aH j (insert (a, v) (insert (u, v) H)) G * cen j G (a, b)))))) := by
    ext G
    rw [main, aH_insert n1, aH_insert n2, aH_insert he, aH_insert nav]
    ring
  rw [dec] at id
  simp only [P_add, P_mul, P_sub] at id
  have q0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have q1 : p * (1 - p) ≤ p := mul_le_of_le_one_right hp0 (by linarith)
  have q2 := abs_one_sub_two_mul hp0 hp1
  have pX : p * (δ * (p ^ h * B m)) = X := by rw [hX, pow_succ]; ring
  set Y := δ * (p ^ h * B m) with hY
  have hY0 : 0 ≤ Y := mul_nonneg hδ0 (mul_nonneg (pow_nonneg hp0 _) (L.B0 _))
  have goal : 32 * (ν : ℝ) / n * (p ^ (h + 1) * B m) = 8 * X := by rw [hX, hδ]; ring
  rw [goal]
  have e : p * (1 - p) * EL n j (aH j (insert (u, v) H)) +
      EL n j (aH j (insert (u, b) (insert (a, b) (insert (a, v) H)))) =
      -(p * (1 - p) * (EL n j (fun G => aH j H G * cen j G (a, b)) - (EL n j (fun G => aH j H G * cen j G (u, b)) +
        EL n j fun G => aH j H G * cen j G (a, v))) +
      (1 - 2 * p) * (EL n j (fun G => aH j (insert (u, v) H) G * cen j G (a, b)) -
        EL n j fun G => aH j (insert (a, v) H) G * cen j G (u, b)) +
      (EL n j (fun G => aH j (insert (a, v) (insert (u, v) H)) G * cen j G (u, b)) -
      (EL n j (fun G => aH j (insert (u, b) (insert (u, v) H)) G * cen j G (a, b)) +
        EL n j fun G => aH j (insert (a, v) (insert (u, v) H)) G * cen j G (a, b)))) := by
    linear_combination id
  rw [e, abs_neg]
  have b1 : |p * (1 - p) * (EL n j (fun G => aH j H G * cen j G (a, b)) - (EL n j (fun G => aH j H G * cen j G (u, b)) +
        EL n j fun G => aH j H G * cen j G (a, v)))| ≤ 3 * X := by
    rw [abs_mul, abs_of_nonneg q0]
    refine (mul_le_mul q1 ((abs_sub _ _).trans (add_le_add T2 ((abs_add_le _ _).trans (add_le_add T3 T4))))
      (abs_nonneg _) hp0).trans_eq ?_
    rw [← pX]; ring
  have b2 : |(1 - 2 * p) * (EL n j (fun G => aH j (insert (u, v) H) G * cen j G (a, b)) -
        EL n j fun G => aH j (insert (a, v) H) G * cen j G (u, b))| ≤ 2 * X := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) q2).trans (((abs_sub _ _).trans (add_le_add T12 T34)).trans_eq ?_)
    ring
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) ((abs_sub _ _).trans
    (add_le_add T134 ((abs_add_le _ _).trans (add_le_add T123 T124))))).trans_eq ?_)
  ring

end

end

end LatinSeq.Moments
