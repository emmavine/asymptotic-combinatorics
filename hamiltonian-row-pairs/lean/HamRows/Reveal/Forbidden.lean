module

public import HamRows.Reveal.Regular

/-!
# The forbidden pairs

`B` is the number of remaining columns `c` for which `(c, β c)` is a used cell, `M` the number of remaining columns. A step loses the
pair of the column `x` and the pair of the symbol `y`, each with probability exactly `B / M`, and creates at most one, with probability
at most `2.04 κ`. So `θ_M B + D_M` is an exponential supermartingale for `θ_M = θ (m / M)^(3/2)`. At the beginning
`θ_n B = θ m (m / n)^(1/2)`, which is small if `m ≤ c₀ n`.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)} {β : Perm (Fin n)}

/-! ## The ends of the paths -/

/-- The two permutations have the revealed values. -/
def Agr (β : Perm (Fin n)) (l : List (Stp n)) : Prop := ∀ c ∉ (st l).1, bet β l c = (st l).2 c

theorem agr_nil : Agr β [] := fun c hc => absurd (mem_univ c) hc

theorem mem_syms_symm {A : Finset (Fin n)} {ρ : Perm (Fin n)} {s : Fin n} : s ∈ syms A ρ ↔ ρ.symm s ∈ A := by
  rw [mem_syms]
  constructor
  · rintro ⟨c, hc, rfl⟩; rwa [symm_apply_apply]
  · intro h; exact ⟨_, h, apply_symm_apply _ _⟩

theorem syms_congr {A : Finset (Fin n)} {ρ σ : Perm (Fin n)} (h : ∀ c ∉ A, σ c = ρ c) : syms A σ = syms A ρ := by
  ext s
  rw [mem_syms_symm, mem_syms_symm]
  constructor
  · intro hs
    by_contra q
    have e := h _ q
    rw [apply_symm_apply] at e
    exact q (by rw [← e, symm_apply_apply] at hs; exact hs)
  · intro hs
    by_contra q
    have e := h _ q
    rw [apply_symm_apply] at e
    exact q (by rw [e, symm_apply_apply] at hs; exact hs)

theorem Agr.syms (h : Agr β l) : syms (st l).1 (bet β l) = syms (st l).1 (st l).2 := syms_congr h

theorem bet_some (β : Perm (Fin n)) (l : List (Stp n)) (x y : Fin n) : bet β (l ++ [some (x, y)]) = rep (bet β l) x y := bet_append β l _

theorem Agr.step (h : Agr β l) {x y : Fin n} (hx : x ∈ (st l).1) (hy : y ∈ Intercalates.syms (st l).1 (st l).2) :
    Agr β (l ++ [some (x, y)]) := by
  intro c hc
  rw [st_some] at hc ⊢
  rw [bet_some]
  change c ∉ (st l).1.erase x at hc
  change rep (bet β l) x y c = rep (st l).2 x y c
  by_cases cx : c = x
  · rw [cx, rep_self, rep_self]
  · have hA : c ∉ (st l).1 := fun q => hc (mem_erase.2 ⟨cx, q⟩)
    rw [rep_of_notMem hx hy hA, rep_of_notMem hx (by rw [h.syms]; exact hy) hA, h c hA]

/-- The values after a step, for the remaining columns. -/
theorem rep_other {b : Perm (Fin n)} {x y c : Fin n} (cx : c ≠ x) (cz : b c ≠ y) : rep b x y c = b c := by
  rw [rep, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => cx (b.injective e)) cz]

theorem rep_end {b : Perm (Fin n)} {x y c : Fin n} (cz : b c = y) : rep b x y c = b x := by
  rw [rep, Perm.mul_apply, cz, swap_apply_right]

/-! ## One step -/

/-- The change of the number of forbidden pairs. -/
theorem forb_step (h : Agr β l) {x y : Fin n} (hx : x ∈ (st l).1) (hy : y ∈ Intercalates.syms (st l).1 (st l).2) (g : G x y) :
    (forb G β (l ++ [some (x, y)]) : ℝ) + ((if ¬G x (bet β l x) then 1 else 0) + if ¬G ((bet β l).symm y) y then 1 else 0) ≤
      forb G β l + if ¬G ((bet β l).symm y) (bet β l x) then 1 else 0 := by
  have next : forb G β (l ++ [some (x, y)]) = (((st l).1.erase x).filter fun c => ¬G c (rep (bet β l) x y c)).card := by
    unfold forb; rw [st_some, bet_some]
  rw [next]
  unfold forb
  set b := bet β l
  set A := (st l).1
  set z := b.symm y with hz
  have bz : b z = y := b.apply_symm_apply y
  have zA : z ∈ A := mem_syms_symm.1 (by rw [h.syms]; exact hy)
  by_cases zx : z = x
  · have bx : b x = y := by rw [← zx]; exact bz
    have same : ∀ c, rep b x y c = b c := fun c => by rw [rep, bx, swap_self]; rfl
    simp only [same]
    rw [if_neg (not_not.2 (by rw [bx]; exact g)), if_neg (not_not.2 (by rw [zx]; exact g)), if_neg (not_not.2 (by rw [zx, bx]; exact g))]
    simp only [add_zero]
    exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset _ _))
  · have zx' : z ∈ A.erase x := mem_erase.2 ⟨zx, zA⟩
    have e1 : ∀ f : Fin n → ℝ, ∑ c ∈ A, f c = f x + (f z + ∑ c ∈ (A.erase x).erase z, f c) := fun f => by
      rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ zx']
    have e2 : ∀ f : Fin n → ℝ, ∑ c ∈ A.erase x, f c = f z + ∑ c ∈ (A.erase x).erase z, f c := fun f => (add_sum_erase _ _ zx').symm
    rw [← sum_boole, ← sum_boole, e1, e2, rep_end bz, bz]
    have e3 : ∑ c ∈ (A.erase x).erase z, (if ¬G c (rep b x y c) then (1 : ℝ) else 0) =
        ∑ c ∈ (A.erase x).erase z, (if ¬G c (b c) then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨c1, c2⟩ := mem_erase.1 hc
      rw [rep_other (mem_erase.1 c2).1 fun e => c1 (b.injective (e.trans bz.symm))]
    rw [e3]
    refine le_of_eq ?_
    ring

theorem forb_col (h : Ok G l) : mn G l (fun x _ => if ¬G x (bet β l x) then 1 else 0) = (forb G β l : ℝ) / (st l).1.card := by
  rw [mn_col h fun x => if ¬G x (bet β l x) then (1 : ℝ) else 0, sum_boole]; rfl

theorem forb_sym (h : Ok G l) (ag : Agr β l) :
    mn G l (fun _ y => if ¬G ((bet β l).symm y) y then 1 else 0) = (forb G β l : ℝ) / (st l).1.card := by
  rw [mn_sym h fun y => if ¬G ((bet β l).symm y) y then (1 : ℝ) else 0, ← ag.syms, sum_boole]
  congr 2
  unfold forb
  symm
  refine card_bij (fun c _ => bet β l c) (fun c hc => ?_) (fun _ _ _ _ e => (bet β l).injective e) fun y hy => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨apply_mem_syms h1, by rwa [symm_apply_apply]⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact ⟨(bet β l).symm y, mem_filter.2 ⟨mem_syms_symm.1 h1, by rwa [apply_symm_apply]⟩, apply_symm_apply _ _⟩

theorem forb_new {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (h : Ok G l) (ag : Agr β l) :
    mn G l (fun x y => if ¬G ((bet β l).symm y) (bet β l x) then 1 else 0) ≤ 51 / 25 * κ := by
  have M0 : (0 : ℝ) < (st l).1.card := by exact_mod_cast (by omega : 0 < (st l).1.card)
  refine (mn_ind_le h0 h1 reg big h (fun x y => ¬G ((bet β l).symm y) (bet β l x)) (D := 2 * κ * (st l).1.card) fun x hx => ?_).trans
    (le_of_eq ?_)
  · refine le_trans ?_ (reg.2 (bet β l x) (by rw [← ag.syms]; exact apply_mem_syms hx))
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun y => (bet β l).symm y) (fun y hy => ?_) fun _ _ _ _ e => (bet β l).symm.injective e)
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
    exact mem_coe.2 (mem_filter.2 ⟨mem_syms_symm.1 (by rw [ag.syms]; exact h1), h2⟩)
  · field_simp; ring

theorem exp_point {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 16) (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    Real.exp (θ * ((if R then 1 else 0) - ((if P then 1 else 0) + if Q then 1 else 0))) ≤
      1 + (9 / 8 * θ * (if R then 1 else 0) + -(7 / 8 * θ) * ((if P then 1 else 0) + if Q then 1 else 0)) := by
  have key : ∀ u : ℝ, |u| ≤ 1 → Real.exp u ≤ 1 + u + u ^ 2 := fun u hu => by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu)).2; linarith
  have b : ∀ u : ℝ, -(1 / 8) ≤ u → u ≤ 1 / 8 → |u| ≤ 1 := fun u a b => abs_le.2 ⟨by linarith, by linarith⟩
  refine (key _ (b _ ?_ ?_)).trans ?_
  all_goals split_ifs <;> nlinarith

/-- The exponential moment of one step. -/
theorem exp_step {κ θ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (t0 : 0 ≤ θ) (t1 : θ ≤ 1 / 16) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card)
    (h : Ok G l) (hl : l.length < n) (ag : Agr β l) :
    mn G l (fun x y => Real.exp (θ * ((if ¬G ((bet β l).symm y) (bet β l x) then 1 else 0) -
      ((if ¬G x (bet β l x) then 1 else 0) + if ¬G ((bet β l).symm y) y then 1 else 0)))) ≤
      Real.exp (23 / 10 * κ * θ - 7 / 4 * θ * (forb G β l / (st l).1.card)) := by
  refine (mn_mono fun x _ y _ => exp_point t0 t1 _ _ _).trans ?_
  rw [mn_add, mn_const h hl, mn_add, mn_mul, mn_mul, mn_add, forb_col h, forb_sym h ag]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have := mul_le_mul_of_nonneg_left (forb_new h0 h1 reg big h ag) (by positivity : 0 ≤ 9 / 8 * θ)
  have k : 0 ≤ κ * θ := mul_nonneg h0 t0
  linarith

/-! ## The weights -/

/-- `(m / M)^(3/2)`. -/
def wt (m M : ℝ) : ℝ := (√m / √M) ^ 3

theorem sqrt_pred {M : ℝ} (hM : 1001 ≤ M) : 0 < √(M - 1) ∧ √(M - 1) ≤ √M ∧ 31 ≤ √M ∧ √M ≤ 101 / 100 * √(M - 1) ∧
    √M ^ 3 - 7 / 4 * √M ≤ √(M - 1) ^ 3 := by
  set a := √(M - 1) with ha
  set b := √M with hb
  have a2 : a ^ 2 = M - 1 := Real.sq_sqrt (by linarith)
  have b2 : b ^ 2 = M := Real.sq_sqrt (by linarith)
  have a0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have b31 : 31 ≤ b := Real.le_sqrt_of_sq_le (by linarith)
  have c1 : b ≤ 101 / 100 * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, a2, b2]; linarith
  have c2 : b - 51 / 100 / b ≤ a := by
    refine abs_le_of_sq_le_sq' ?_ a0.le |>.2
    have b0 : 0 < b := by linarith
    have e : (b - 51 / 100 / b) ^ 2 = b ^ 2 - 51 / 50 + (51 / 100) ^ 2 / b ^ 2 := by field_simp; ring
    rw [e, a2, b2]
    have : (51 / 100 : ℝ) ^ 2 / M ≤ 1 / 50 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  refine ⟨a0, ab, b31, c1, ?_⟩
  have b0 : 0 < b := by linarith
  have e : a ^ 3 = a * (b ^ 2 - 1) := by rw [b2, ← a2]; ring
  have k : (b - 51 / 100 / b) * (b ^ 2 - 1) ≤ a * (b ^ 2 - 1) := mul_le_mul_of_nonneg_right c2 (by nlinarith)
  have f : (b - 51 / 100 / b) * (b ^ 2 - 1) = b ^ 3 - 151 / 100 * b + 51 / 100 / b := by field_simp; ring
  have g : 0 < 51 / 100 / b := by positivity
  rw [e]; rw [f] at k; linarith

theorem wt_step {m M : ℝ} (hM : 1001 ≤ M) : wt m (M - 1) * (1 - 7 / 4 / M) ≤ wt m M := by
  obtain ⟨a0, -, b31, -, k⟩ := sqrt_pred hM
  have b0 : 0 < √M := by linarith
  have b2 : √M ^ 2 = M := Real.sq_sqrt (by linarith)
  unfold wt
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (1 - 7 / 4 / M) * √M ^ 3 = √M ^ 3 - 7 / 4 * √M := by
        rw [show 7 / 4 / M = 7 / 4 / √M ^ 2 by rw [b2]]; field_simp
    _ ≤ _ := k

/-- The drift. -/
def dr (m M : ℝ) : ℝ := 5 * m * (1 - √m / √M)

theorem dr_step {m M : ℝ} (hm : 0 ≤ m) (hM : 1001 ≤ M) : 23 / 10 * wt m (M - 1) + dr m (M - 1) ≤ dr m M := by
  obtain ⟨a0, ab, b31, k, -⟩ := sqrt_pred hM
  have b0 : 0 < √M := by linarith
  have a2 : √(M - 1) ^ 2 = M - 1 := Real.sq_sqrt (by linarith)
  have b2 : √M ^ 2 = M := Real.sq_sqrt (by linarith)
  have m2 : √m ^ 2 = m := Real.sq_sqrt hm
  set a := √(M - 1)
  set b := √M
  set c := √m with hc
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have e : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    have : b ^ 2 - a ^ 2 = 1 := by rw [a2, b2]; ring
    field_simp
    linarith [this, sq_sub_sq b a]
  have key : 23 / 10 / a ^ 3 ≤ 5 * (1 / a - 1 / b) := by
    rw [e, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : a * b * (a + b) ≤ a * (101 / 100 * a) * (a + 101 / 100 * a) := by gcongr
    nlinarith [pow_pos a0 3]
  have := mul_le_mul_of_nonneg_left key (pow_nonneg c0 3)
  unfold wt dr
  rw [← m2]
  have e1 : 23 / 10 * (√(c ^ 2) / a) ^ 3 = c ^ 3 * (23 / 10 / a ^ 3) := by rw [Real.sqrt_sq c0]; field_simp
  have e2 : 5 * c ^ 2 * (1 - √(c ^ 2) / b) - 5 * c ^ 2 * (1 - √(c ^ 2) / a) = c ^ 3 * (5 * (1 / a - 1 / b)) := by
    rw [Real.sqrt_sq c0]; field_simp; ring
  linarith

theorem wt_nonneg (m M : ℝ) : 0 ≤ wt m M := by unfold wt; positivity

theorem wt_le_one {m M : ℝ} (hm : 0 < m) (h : m ≤ M) : wt m M ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (Real.sqrt_pos.2 (by linarith))).2 (Real.sqrt_le_sqrt h))

/-! ## The potential -/

/-- `θ = 1/16`. -/
def potB (κ m : ℝ) (G : Fin n → Fin n → Prop) (β : Perm (Fin n)) (l : List (Stp n)) : ℝ :=
  if Good κ G l then Real.exp (1 / 16 * (wt m (st l).1.card * forb G β l + κ * dr m (st l).1.card)) else 0

theorem potB_dec {κ m : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hm : 1000 ≤ m) (h : Ok G l) (hl : l.length < n) (ag : Agr β l)
    (hM : m + 1 ≤ ((st l).1.card : ℝ)) : (rKern G).mean (fun a => potB κ m G β (l ++ [a])) l ≤ potB κ m G β l := by
  by_cases good : Good κ G l
  swap
  · refine (mean_le_mn (f := fun _ _ => 0) h hl fun x hx y hy _ => ?_).trans ((mn_const h hl 0).le.trans ?_)
    · unfold potB; rw [if_neg fun q => good q.of_append]
    · unfold potB; rw [if_neg good]
  have M1 : (1001 : ℝ) ≤ (st l).1.card := by linarith
  have big : 1000 ≤ (st l).1.card := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ (st l).1.card)
  set M : ℝ := (((st l).1.card : ℕ) : ℝ) with hMd
  set θ := 1 / 16 * wt m (M - 1) with hθ
  have t0 : 0 ≤ θ := mul_nonneg (by norm_num) (wt_nonneg _ _)
  have t1 : θ ≤ 1 / 16 := by
    have := wt_le_one (m := m) (M := M - 1) (by linarith) (by linarith)
    rw [hθ]; linarith
  set B : ℝ := ((forb G β l : ℕ) : ℝ) with hB
  have B0 : 0 ≤ B := Nat.cast_nonneg _
  set E : Fin n → Fin n → ℝ := fun x y => (if ¬G ((bet β l).symm y) (bet β l x) then 1 else 0) -
      ((if ¬G x (bet β l x) then 1 else 0) + if ¬G ((bet β l).symm y) y then 1 else 0) with hE
  refine (mean_le_mn (f := fun x y => Real.exp (θ * B + 1 / 16 * (κ * dr m (M - 1))) * Real.exp (θ * E x y)) h hl
    fun x hx y hy g => ?_).trans ?_
  · unfold potB
    split_ifs
    · rw [← Real.exp_add, card_next y hx]
      refine Real.exp_le_exp.2 ?_
      have s := forb_step ag hx hy g
      have : (forb G β (l ++ [some (x, y)]) : ℝ) ≤ B + E x y := by simp only [hE]; linarith
      have := mul_le_mul_of_nonneg_left this t0
      rw [hθ] at this ⊢
      linarith
    · positivity
  · rw [mn_mul]
    refine (mul_le_mul_of_nonneg_left (exp_step h0 h1 t0 t1 good.at_ big h hl ag) (Real.exp_pos _).le).trans ?_
    unfold potB
    rw [if_pos good, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_right (wt_step (m := m) M1) B0
    have b := mul_le_mul_of_nonneg_left (dr_step (m := m) (by linarith) M1) h0
    have e : wt m (M - 1) * (1 - 7 / 4 / M) * B = wt m (M - 1) * B - 7 / 4 * wt m (M - 1) * (B / M) := by ring
    rw [e] at a
    rw [hθ]
    linarith

/-! ## The tail -/

theorem agr_step {s : ℕ} (hs : s ≤ n) (l : List (Stp n)) (a : Stp n) (hl : l.length < s) (i : Ok G l ∧ Agr β l)
    (p : (rKern G).p l a ≠ 0) : Ok G (l ++ [a]) ∧ Agr β (l ++ [a]) := by
  refine ⟨ok_step i.1 (by omega) p, ?_⟩
  obtain ⟨x, y, rfl, hx, hy⟩ := step_of_ne i.1 (by omega) p
  obtain ⟨σ, hσ⟩ := hy
  obtain ⟨q1, q2⟩ := mem_filter.1 hσ
  exact i.2.step hx (q2 ▸ pm_apply_mem q1 hx)

theorem forb_at {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (hn : 0 < n)
    (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) (β : Perm (Fin n)) {s : ℕ} (hs : s ≤ n) (hm : 1000 ≤ n - s) :
    (rKern G).pr s (fun l => Good κ G l ∧ ((n - s : ℕ) : ℝ) ≤ (δ / 20) ^ 2 * n ∧ δ / 5 * ((n - s : ℕ) : ℝ) < forb G β l) ≤
      Real.exp (-(δ / 320 * ((n - s : ℕ) : ℝ))) := by
  set m : ℝ := ((n - s : ℕ) : ℝ) with hmd
  have m1 : (1000 : ℝ) ≤ m := by rw [hmd]; exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases small : m ≤ (δ / 20) ^ 2 * n
  swap
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    unfold Kern.pr
    exact (Kern.E_congr (rKern G) (g := fun _ => (0 : ℝ)) fun l _ => if_neg fun q => small q.2.1).trans ((rKern G).E_const s (0 : ℝ) [])
  refine (tail_le (rKern G) (I := fun l => Ok G l ∧ Agr β l) (φ := potB κ m G β) s ⟨ok_nil ne, agr_nil⟩ (agr_step hs)
    (fun l hl i => potB_dec hκ.le h1 m1 i.1 (by omega) i.2 ?_) (fun l => ?_) (w := Real.exp (-(1 / 16 * (δ / 5 * m))))
    (Real.exp_pos _).le fun l hl i q => ?_).trans ?_
  · rw [hmd]
    exact_mod_cast (by have := i.1.1; omega : n - s + 1 ≤ (st l).1.card)
  · unfold potB; split_ifs <;> positivity
  · have e : ((st l).1.card : ℝ) = m := by rw [hmd]; exact_mod_cast (by have := i.1.1; omega : (st l).1.card = n - s)
    have sm : √m ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    unfold potB
    rw [if_pos q.1, e, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have w1 : wt m m = 1 := by unfold wt; rw [div_self sm, one_pow]
    have d0 : dr m m = 0 := by unfold dr; rw [div_self sm]; ring
    rw [w1, d0]
    have := q.2.2
    linarith
  · have st0 : potB κ m G β [] ≤ Real.exp (1 / 16 * (m * (δ / 20) + κ * (5 * m))) := by
      unfold potB
      split_ifs
      · refine Real.exp_le_exp.2 ?_
        rw [st_nil, card_univ, Fintype.card_fin]
        have r0 : 0 ≤ √m / √n := by positivity
        have r1 : √m / √n ≤ δ / 20 := by
          rw [div_le_iff₀ (Real.sqrt_pos.2 n0), ← Real.sqrt_sq (by positivity : 0 ≤ δ / 20), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt small
        have r2 : (√m / √n) ^ 2 * n = m := by
          rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt n0.le]; field_simp
        have f : (forb G β [] : ℝ) ≤ n := by
          have : forb G β [] ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
          rw [card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        have a : wt m n * forb G β [] ≤ m * (δ / 20) := by
          calc wt m n * forb G β [] ≤ wt m n * n := mul_le_mul_of_nonneg_left f (wt_nonneg _ _)
            _ = (√m / √n) ^ 2 * n * (√m / √n) := by unfold wt; ring
            _ = m * (√m / √n) := by rw [r2]
            _ ≤ _ := mul_le_mul_of_nonneg_left r1 (by linarith)
        have b : dr m n ≤ 5 * m := by unfold dr; nlinarith
        have := mul_le_mul_of_nonneg_left b hκ.le
        linarith
      · positivity
    refine (mul_le_mul_of_nonneg_left st0 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : κ * (5 * m) ≤ δ / 10 * m := by nlinarith
    linarith

/-- The first condition of the statements, at one time. -/
theorem good_take {κ : ℝ} {s : ℕ} (h : ∀ s' ≤ s, RegAt κ G (l.take s')) : Good κ G (l.take s) := by
  intro s' hs'
  rw [List.take_take]
  exact h _ (min_le_right _ _)

theorem pr_mono (T : ℕ) {P Q : List (Stp n) → Prop} (H : ∀ l, P l → Q l) : (rKern G).pr T P ≤ (rKern G).pr T Q := by
  unfold Kern.pr
  refine Kern.E_mono _ fun l _ => ?_
  split_ifs with p q
  · exact le_rfl
  · exact absurd (H l p) q
  · norm_num
  · exact le_rfl

theorem cube_num' {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ n) {E : ℝ} (hE : 0 ≤ E) : (((n - m : ℕ) : ℝ) + 1) * E ≤ (n : ℝ) ^ 3 * E := by
  refine le_trans ?_ (cube_num hn hm hE)
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-- **Forbidden pairs.** -/
theorem forbiddenReveal : ForbiddenReveal := by
  intro δ hδ hδ1 κ hκ h1 hκδ
  refine ⟨(δ / 20) ^ 2, by positivity, δ / 1000, by positivity, 4, fun n hn h hh ht r hr m hm => ?_⟩
  have n0 : 0 < n := by omega
  rcases Nat.lt_or_ge m 1000 with small | big
  · refine small_m (by omega) ?_ _ _ _
    have : (m : ℝ) ≤ 1000 := by exact_mod_cast small.le
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have ne := rect_matching hh (two_len h1 n0 ht)
  refine le_trans (le_trans (pr_mono _ fun l p => ?_) (pr_exists_time (rKern (hostG h)) (T := n - m)
    (Q := fun s l => Good κ (hostG h) l ∧ ((n - s : ℕ) : ℝ) ≤ (δ / 20) ^ 2 * n ∧
      δ / 5 * ((n - s : ℕ) : ℝ) < forb (hostG h) (row h r) l) (B := Real.exp (-(δ / 1000 * m))) fun s hs => ?_))
      (cube_num' hn hm (Real.exp_pos _).le)
  · obtain ⟨s, hs, a, b, c⟩ := p
    exact ⟨s, hs, good_take a, b, c⟩
  refine (forb_at hδ hκ h1 hκδ n0 ne (row h r) (by omega) (by omega)).trans (Real.exp_le_exp.2 ?_)
  have : (m : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ n - s)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

end

end HamRows.Reveal
