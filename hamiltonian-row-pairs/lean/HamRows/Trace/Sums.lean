module

public import HamRows.Steps
public import Intercalates.Fourth.Main
public import Intercalates.Moments.Main
public import Intercalates.Lemma2C

/-!
# Sums of moments of the centred indicators

`∑ |E[ξ_{e_1} ⋯ ξ_{e_q}]|` over all `q`-tuples of edges is `O(n)`, `O(n²)` for `q = 2, 3` and for every history, and `O(n² R)` for `q = 4`.
The tuples are classified by the number of the edges which are disjoint from the edges before them (`Intercalates.Fourth.step`).
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates Intercalates.Cov Intercalates.Fourth

variable {n : ℕ} {h : List (Perm (Fin n))}

theorem Rn_bd (hn : 1 ≤ n) : 1 ≤ Rn n ∧ Rn n ≤ n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Rn
  refine ⟨Real.one_le_rpow n1 (by norm_num), ?_⟩
  calc (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    _ = n := Real.rpow_one _

/-- The moment bounds in list form, for every history with `R = n`, and for the regular ones with `R = n ^ (3/5)`. -/
theorem lists : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
    Lists h ((n : ℝ) - h.length) Cm n ∧ (Reg (hostG h) n h.length (Rn n) → Lists h ((n : ℝ) - h.length) Cm (Rn n)) := by
  obtain ⟨Cm₀, n₁, mom⟩ := Moments.stepMoments expansion
  refine ⟨max Cm₀ 0, le_max_right _ _, max n₁ 1, fun n hn h hh ht => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨R1, RN⟩ := Rn_bd n1
  have all : ∀ L : List (Fin n × Fin n), (∀ e ∈ L, e ∈ edges (hostG h)) → L.length ≤ 8 →
      ∀ I : Finset (Fin n × Fin n), Isolated L.toFinset I → (∀ e ∈ I, L.count e = 1) → _ := fun L hL ll I hI one =>
    abs_ex_list (C := max Cm₀ 0) (fun H hH c I hI k k1 kI => by
      obtain ⟨r1, r2, r3⟩ := mom n ((le_max_left _ _).trans hn) (hostG h) h.length (isHost_of_rect hh) ht H hH c I hI k k1 kI
      refine ⟨r1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
        fun x => (r2 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
        fun x R hR hRn reg => (r3 x R hR hRn reg).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))⟩) L hL ll I hI one
  refine ⟨fun L hL ll I hI one => ?_, fun reg L hL ll I hI one => ?_⟩
  · have r := all L hL ll I hI one
    refine ⟨r.1, r.2.1, fun h3 => (r.2.1 (card_pos.1 (by omega))).trans (le_of_eq ?_)⟩
    rw [pow_succ _ (L.toFinset.card + 1)]; field_simp
  · have r := all L hL ll I hI one
    exact ⟨r.1, r.2.1, fun h3 => r.2.2 h3 (Rn n) R1 RN reg⟩

/-! ## Two or three factors -/

/-- The weight: `1 / n` if all the `k` edges are fresh. -/
noncomputable def gg (n k d : ℕ) : ℝ := if k ≤ d then 1 / (n : ℝ) else 1

theorem gg_nonneg (k d : ℕ) : 0 ≤ gg n k d := by unfold gg; split_ifs <;> positivity

theorem fr_le (P a : List (Fin n × Fin n)) : fr P a ≤ 1 := by unfold fr; split_ifs <;> omega

theorem fr_one {P a : List (Fin n × Fin n)} (q : fr P a = 1) : Disjoint (vl P) (vl a) := by
  unfold fr at q
  split_ifs at q with z
  exact z.symm

theorem apart_of_vl {P Q : List (Fin n × Fin n)} (d : Disjoint (vl P) (vl Q)) {e f : Fin n × Fin n} (he : e ∈ P) (hf : f ∈ Q) : Apart e f :=
  apart_iff.2 (d.mono (mem_vl he) (mem_vl hf))

/-- A nonempty list of pairwise disjoint edges. -/
theorem far_all {j Cm R : ℝ} (lem : Lists h j Cm R) {L : List (Fin n × Fin n)} (hL : ∀ e ∈ L, e ∈ edges (hostG h)) (ll : L.length ≤ 8)
    (ne : L ≠ []) (pw : L.Pairwise Apart) :
    |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ (L.toFinset.card + 1) := by
  refine (lem L hL ll L.toFinset ⟨Subset.refl _, fun i hi e he q => ?_⟩ fun e he => ?_).2.1 (List.toFinset_nonempty_iff L |>.2 ne)
  · have : Std.Symm (Apart : Fin n × Fin n → Fin n × Fin n → Prop) := ⟨fun _ _ h => apart_symm h⟩
    exact pw.forall (List.mem_toFinset.1 hi) (List.mem_toFinset.1 he) q.symm
  · exact List.count_eq_one_of_mem (nodup_of_apart pw) (List.mem_toFinset.1 he)

theorem abs_gen {j Cm R : ℝ} (Cm0 : 0 ≤ Cm) (lem : Lists h j Cm R) {L : List (Fin n × Fin n)} (hL : ∀ e ∈ L, e ∈ edges (hostG h))
    (ll : L.length ≤ 8) (ne : L ≠ []) {k d : ℕ} (pw : k ≤ d → L.Pairwise Apart) :
    |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm * (gg n k d * (1 / (n : ℝ)) ^ L.toFinset.card) := by
  unfold gg
  split_ifs with q
  · refine (far_all lem hL ll ne (pw q)).trans (le_of_eq ?_)
    rw [pow_succ, one_div_pow]; ring
  · refine ((lem L hL ll ∅ ⟨empty_subset _, by simp⟩ (by simp)).1).trans (le_of_eq ?_)
    rw [one_div_pow]; ring

/-! ## The sums -/

/-- One more edge. -/
theorem one_step (n0 : (0 : ℝ) < n) (P : List (Fin n × Fin n)) (lP : P.length ≤ 6) (G : ℕ → ℝ) (G0 : ∀ d, 0 ≤ G d) (d : ℕ) :
    ∑ a ∈ edges (hostG h), G (d + fr P [a]) * (1 / (n : ℝ)) ^ (P ++ [a]).toFinset.card ≤
      ((n : ℝ) * G (d + 1) + 54 * G d) * (1 / (n : ℝ)) ^ P.toFinset.card := by
  refine step (edges (hostG h)) (fun e => [e]) 1 n0 (K := 54) (fun a _ => ⟨rfl, List.pairwise_singleton _ _⟩) ?_ P (meet_one n0 P lP) G G0 d
  have h1 := card_le_univ (edges (hostG h))
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  rw [sq]; exact_mod_cast h1

/-- The operator of `step`. -/
def TT (n : ℕ) (G : ℕ → ℝ) (d : ℕ) : ℝ := (n : ℝ) * G (d + 1) + 54 * G d

theorem TT_nonneg {G : ℕ → ℝ} (G0 : ∀ d, 0 ≤ G d) (d : ℕ) : 0 ≤ TT n G d :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (G0 _)) (mul_nonneg (by norm_num) (G0 _))

theorem fr_nil (a : Fin n × Fin n) : fr [] [a] = 1 := by simp [fr, vl]

theorem first_step (n0 : (0 : ℝ) < n) (G : ℕ → ℝ) (G0 : ∀ d, 0 ≤ G d) :
    ∑ a ∈ edges (hostG h), G 1 * (1 / (n : ℝ)) ^ [a].toFinset.card ≤ TT n G 0 := by
  have r := one_step (h := h) n0 [] (by simp) G G0 0
  simpa only [TT, fr_nil, zero_add, List.nil_append, List.toFinset_nil, card_empty, pow_zero, mul_one] using r

variable {j Cm R : ℝ}

theorem sig1 (lem : Lists h j Cm R) {a : Fin n × Fin n} (ha : a ∈ edges (hostG h)) : |ex (hostG h) (me j a)| ≤ Cm / (n : ℝ) ^ 2 := by
  have r := far_all lem (L := [a]) (by simpa using ha) (by simp) (by simp) (List.pairwise_singleton _ _)
  simpa using r

theorem sig2 (n0 : (0 : ℝ) < n) (Cm0 : 0 ≤ Cm) (lem : Lists h j Cm R) :
    ∑ a ∈ edges (hostG h), ∑ b ∈ edges (hostG h), |ex (hostG h) (fun σ => me j a σ * me j b σ)| ≤ Cm * (55 ^ 2 * n) := by
  have term : ∀ a ∈ edges (hostG h), ∀ b ∈ edges (hostG h), |ex (hostG h) (fun σ => me j a σ * me j b σ)| ≤
      Cm * (gg n 2 (1 + fr [a] [b]) * (1 / (n : ℝ)) ^ ([a] ++ [b]).toFinset.card) := by
    intro a ha b hb
    have r := abs_gen Cm0 lem (L := [a] ++ [b]) (by simp [ha, hb]) (by simp) (by simp) (k := 2) (d := 1 + fr [a] [b]) fun q => by
      have := fr_one (show fr [a] [b] = 1 by have := fr_le [a] [b]; omega)
      simpa using apart_of_vl this (List.mem_singleton_self a) (List.mem_singleton_self b)
    simpa using r
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => term a ha b hb).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ Cm0
  have G0 : ∀ d, 0 ≤ gg n 2 d := gg_nonneg 2
  refine (sum_le_sum fun a _ => one_step n0 [a] (by simp) _ G0 1).trans ((first_step n0 _ (TT_nonneg G0)).trans ?_)
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast this
  have v : TT n (TT n (gg n 2)) 0 = n + 108 * n + 54 ^ 2 := by simp [TT, gg]; field_simp; ring
  rw [v]; linarith

theorem sig3 (n0 : (0 : ℝ) < n) (Cm0 : 0 ≤ Cm) (lem : Lists h j Cm R) :
    ∑ a ∈ edges (hostG h), ∑ b ∈ edges (hostG h), ∑ c ∈ edges (hostG h), |ex (hostG h) (fun σ => me j a σ * me j b σ * me j c σ)| ≤
      Cm * (55 ^ 3 * (n : ℝ) ^ 2) := by
  have term : ∀ a ∈ edges (hostG h), ∀ b ∈ edges (hostG h), ∀ c ∈ edges (hostG h), |ex (hostG h) (fun σ => me j a σ * me j b σ * me j c σ)| ≤
      Cm * (gg n 3 (1 + fr [a] [b] + fr ([a] ++ [b]) [c]) * (1 / (n : ℝ)) ^ ([a] ++ [b] ++ [c]).toFinset.card) := by
    intro a ha b hb c hc
    have r := abs_gen Cm0 lem (L := [a] ++ [b] ++ [c]) (by simp [ha, hb, hc]) (by simp) (by simp) (k := 3)
      (d := 1 + fr [a] [b] + fr ([a] ++ [b]) [c]) fun q => by
      have q1 := fr_le [a] [b]
      have q2 := fr_le ([a] ++ [b]) [c]
      have f1 := fr_one (show fr [a] [b] = 1 by omega)
      have f2 := fr_one (show fr ([a] ++ [b]) [c] = 1 by omega)
      have ab := apart_of_vl f1 (List.mem_singleton_self a) (List.mem_singleton_self b)
      have ac := apart_of_vl f2 (show a ∈ [a] ++ [b] by simp) (List.mem_singleton_self c)
      have bc := apart_of_vl f2 (show b ∈ [a] ++ [b] by simp) (List.mem_singleton_self c)
      simp [ab, ac, bc]
    simpa [mul_assoc] using r
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => term a ha b hb c hc).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ Cm0
  have G0 : ∀ d, 0 ≤ gg n 3 d := gg_nonneg 3
  refine (sum_le_sum fun a _ => (sum_le_sum fun b _ => one_step n0 ([a] ++ [b]) (by simp) _ G0 _).trans
    (one_step n0 [a] (by simp) _ (TT_nonneg G0) 1)).trans ((first_step n0 _ (TT_nonneg (TT_nonneg G0))).trans ?_)
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast this
  have v : TT n (TT n (TT n (gg n 3))) 0 = (n : ℝ) ^ 2 + 3 * 54 * (n : ℝ) ^ 2 + 3 * 54 ^ 2 * n + 54 ^ 3 := by
    simp [TT, gg]; field_simp; ring
  rw [v]; nlinarith

theorem sig4 (n0 : (0 : ℝ) < n) (Cm0 : 0 ≤ Cm) (R1 : 1 ≤ R) (lem : Lists h j Cm R) :
    ∑ a ∈ edges (hostG h), ∑ b ∈ edges (hostG h), ∑ c ∈ edges (hostG h), ∑ d ∈ edges (hostG h),
      |ex (hostG h) (fun σ => me j a σ * me j b σ * (me j c σ * me j d σ))| ≤ Cm * (55 ^ 4 * ((n : ℝ) ^ 2 * R)) := by
  have R0 : 0 ≤ R := by linarith
  have term : ∀ a ∈ edges (hostG h), ∀ b ∈ edges (hostG h), ∀ c ∈ edges (hostG h), ∀ d ∈ edges (hostG h),
      |ex (hostG h) (fun σ => me j a σ * me j b σ * (me j c σ * me j d σ))| ≤
      Cm * (gw n R (1 + fr [a] [b] + fr ([a] ++ [b]) [c] + fr ([a] ++ [b] ++ [c]) [d]) * (1 / (n : ℝ)) ^ ([a] ++ [b] ++ [c] ++ [d]).toFinset.card) := by
    intro a ha b hb c hc d hd
    have r := abs_ex_four (h := h) Cm0 R0 lem n0 (a1 := [a]) (a2 := [b]) (a3 := [c]) (a4 := [d]) one_pos (by norm_num) (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨rfl, List.pairwise_singleton _ _, ?_⟩ <;> simpa)
    simpa [mul_assoc] using r
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => sum_le_sum fun d hd => term a ha b hb c hc d hd).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ Cm0
  have G0 : ∀ d, 0 ≤ gw n R d := gw_nonneg R0
  refine (sum_le_sum fun a _ => (sum_le_sum fun b _ => (sum_le_sum fun c _ => one_step n0 ([a] ++ [b] ++ [c]) (by simp) _ G0 _).trans
    (one_step n0 ([a] ++ [b]) (by simp) _ (TT_nonneg G0) _)).trans
    (one_step n0 [a] (by simp) _ (TT_nonneg (TT_nonneg G0)) 1)).trans ((first_step n0 _ (TT_nonneg (TT_nonneg (TT_nonneg G0)))).trans ?_)
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast this
  have v : TT n (TT n (TT n (TT n (gw n R)))) 0 = (n : ℝ) ^ 2 * R + 4 * 54 * (n : ℝ) ^ 2 + 6 * 54 ^ 2 * (n : ℝ) ^ 2 + 4 * 54 ^ 3 * n + 54 ^ 4 := by
    simp [TT, gw]; field_simp; ring
  rw [v]
  have nn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * R := le_mul_of_one_le_right (sq_nonneg _) R1
  have nl : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ n1 (by norm_num)
  linarith

end HamRows.Trc
