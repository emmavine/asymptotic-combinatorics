module

public import RuskeySavage.Landmarks.ChainSums
public import RuskeySavage.Landmarks.ReplacementActions

@[expose] public section

/-!
# The landmark theorem: segment actions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (R t : ℕ)

/-- Start, ranks of the three windows, the `6t` circuits. -/
abbrev Ds (ι κ : Type) (R t : ℕ) := ι × (Fin 3 → Fin (R + 1)) × (Fin 3 × Fin (2 * t) → κ)

variable (ht : 0 < t)

/-- The circuit number `s` of the window `q`. -/
def cq (c : Fin 3 × Fin (2 * t) → κ) (q : Fin 3) (s : ℕ) : κ :=
  c (q, ⟨s % (2 * t), Nat.mod_lt _ (by omega)⟩)

lemma cq_val (c : Fin 3 × Fin (2 * t) → κ) (q : Fin 3) (s : Fin (2 * t)) :
    cq t ht c q s = c (q, s) := by
  unfold cq; congr 1; refine Prod.ext rfl (Fin.ext ?_); exact Nat.mod_eq_of_lt s.2

/-- Forward trajectory. -/
def al (w : Equiv.Perm ι) (a : ℕ → κ) (g : ι) : ℕ → ι
  | 0 => g
  | s + 1 => w (F.sg (a s) (al w a g s))

/-- Backward trajectory. -/
def be (w : Equiv.Perm ι) (b : ℕ → κ) (d : ι) : ℕ → ι
  | 0 => d
  | e + 1 => (F.sg (b e))⁻¹ (w⁻¹ (be w b d e))

variable (A Z : Finset ι)

structure SegValid (w : Equiv.Perm ι) (d : Ds ι κ R t) : Prop where
  sep01 : (d.2.1 0 : ℕ) + 2 * t ≤ d.2.1 1
  sep12 : (d.2.1 1 : ℕ) + 2 * t ≤ d.2.1 2
  sep2 : (d.2.1 2 : ℕ) + 2 * t ≤ R
  inj : ∀ i ≤ R, ∀ j ≤ R, (w : ι → ι)^[i] d.1 = (w : ι → ι)^[j] d.1 → i = j
  free : ∀ m < R, ¬ F.ex ((w : ι → ι)^[m] d.1)
  lv : Function.Injective fun j : Fin 3 × Fin (2 * t) =>
    (((d.2.1 j.1 : ℕ) + (j.2 : ℕ) : ℕ) : ZMod k)
  fw : ∀ q, ∀ s < t,
    al F w (cq t ht d.2.2 q) ((w : ι → ι)^[d.2.1 q] d.1) s ∈ F.rows (cq t ht d.2.2 q s)
  fwA : ∀ q, al F w (cq t ht d.2.2 q) ((w : ι → ι)^[d.2.1 q] d.1) t ∈ A
  bw : ∀ q, ∀ e < t,
    w⁻¹ (be F w (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
      ((w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) e) ∈ F.rows (cq t ht d.2.2 q (2 * t - 1 - e))
  bwZ : ∀ q, be F w (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
    ((w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) t ∈ Z
  avoid : ∀ (q : Fin 3) (s : Fin (2 * t)), ∀ v ∈ F.rows (d.2.2 (q, s)), ∀ m < R,
    v = (w : ι → ι)^[m] d.1 →
      ((s : ℕ) = 0 ∧ m = d.2.1 q) ∨ ((s : ℕ) = 2 * t - 1 ∧ m = d.2.1 q + 2 * t - 1)
  live : ∀ j, F.K w (d.2.2 j) ≠ 0

lemma SegValid.sepR {w : Equiv.Perm ι} {d : Ds ι κ R t} (h : SegValid F R t ht A Z w d) (q : Fin 3) :
    (d.2.1 q : ℕ) + 2 * t ≤ R := by
  have h1 := h.sep01; have h2 := h.sep12; have h3 := h.sep2
  match q with
  | 0 => omega
  | 1 => omega
  | 2 => omega

def segSet (w : Equiv.Perm ι) (x : ι) : Finset ι := (range R).image fun m => (w : ι → ι)^[m] x

def segSupp (w : Equiv.Perm ι) (d : Ds ι κ R t) : Finset ι :=
  segSet R w d.1 ∪ univ.biUnion fun j => F.U (d.2.2 j)

def segCirc (d : Ds ι κ R t) : List κ := List.ofFn fun j => d.2.2 (finProdFinEquiv.symm j)

lemma segSet_mem {w : Equiv.Perm ι} {x : ι} {m : ℕ} (h : m < R) :
    (w : ι → ι)^[m] x ∈ segSet R w x := mem_image.2 ⟨m, mem_range.2 h, rfl⟩

lemma wt_segCirc (w : Equiv.Perm ι) (d : Ds ι κ R t) :
    wt F w (segCirc R t d) = ∏ j, F.K w (d.2.2 j) := by
  unfold wt segCirc
  rw [List.map_ofFn, List.prod_ofFn]
  exact finProdFinEquiv.symm.prod_comp fun j => F.K w (d.2.2 j)

lemma mem_segCirc {d : Ds ι κ R t} {c : κ} : c ∈ segCirc R t d ↔ ∃ j, d.2.2 j = c := by
  unfold segCirc
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, h⟩; exact ⟨_, h⟩
  · rintro ⟨j, h⟩; exact ⟨finProdFinEquiv j, by simpa using h⟩

/-- Levels of the circuits of a segment action. -/
lemma seg_lvl {w : Equiv.Perm ι} (hw : w ∈ F.Om) {d : Ds ι κ R t} (h : SegValid F R t ht A Z w d)
    (q : Fin 3) (s : Fin (2 * t)) :
    F.lvl (d.2.2 (q, s)) = F.lev d.1 + (((d.2.1 q : ℕ) + (s : ℕ) : ℕ) : ZMod k) := by
  have keep : ∀ (c : κ) (x : ι), x ∈ F.rows c → F.lev (F.sg c x) = F.lev x := fun c x hx => by
    rw [F.rows_lev c _ (F.sg_in c x hx), F.rows_lev c x hx]
  rw [← cq_val t ht d.2.2 q s]
  rcases lt_or_ge (s : ℕ) t with hs | hs
  · have lv : ∀ m ≤ t, F.lev (al F w (cq t ht d.2.2 q) ((w : ι → ι)^[d.2.1 q] d.1) m) =
        F.lev d.1 + ((d.2.1 q : ℕ) : ZMod k) + (m : ZMod k) := by
      intro m
      induction m with
      | zero => intro _; rw [al, lev_iter F hw]; simp
      | succ m ih =>
        intro hm
        rw [al, F.levw w hw, keep _ _ (h.fw q m (by omega)), ih (by omega)]
        push_cast; ring
    rw [← F.rows_lev _ _ (h.fw q s hs), lv s hs.le]
    push_cast; ring
  · set b := fun e => cq t ht d.2.2 q (2 * t - 1 - e) with hb
    set d' := (w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1 with hd'
    have inv : ∀ x, F.lev (w⁻¹ x) = F.lev x - 1 := fun x => by
      have := F.levw w hw (w⁻¹ x)
      rw [show w (w⁻¹ x) = x from w.apply_symm_apply x] at this
      rw [this]; ring
    have lv : ∀ e ≤ t, F.lev (be F w b d' e) = F.lev d' - (e : ZMod k) := by
      intro e
      induction e with
      | zero => intro _; simp [be]
      | succ e ih =>
        intro he
        have h1 := h.bw q e (by omega)
        have h2 : (F.sg (b e))⁻¹ (w⁻¹ (be F w b d' e)) ∈ F.rows (b e) := by
          by_contra hc
          have h3 := F.sg_out _ _ hc
          rw [show F.sg (b e) ((F.sg (b e))⁻¹ (w⁻¹ (be F w b d' e))) = w⁻¹ (be F w b d' e) from
            (F.sg (b e)).apply_symm_apply _] at h3
          exact hc (h3 ▸ h1)
        have h4 := keep _ _ h2
        rw [show F.sg (b e) ((F.sg (b e))⁻¹ (w⁻¹ (be F w b d' e))) = w⁻¹ (be F w b d' e) from
          (F.sg (b e)).apply_symm_apply _] at h4
        change F.lev ((F.sg (b e))⁻¹ (w⁻¹ (be F w b d' e))) = _
        rw [← h4, inv, ih (by omega)]
        push_cast; ring
    have hs2 := s.2
    have he : 2 * t - 1 - (s : ℕ) < t := by omega
    have h1 := h.bw q _ he
    have e1 : 2 * t - 1 - (2 * t - 1 - (s : ℕ)) = s := by omega
    change w⁻¹ (be F w b d' (2 * t - 1 - (s : ℕ))) ∈ F.rows (cq t ht d.2.2 q _) at h1
    rw [e1] at h1
    rw [← F.rows_lev _ _ h1, inv, lv _ he.le, hd', lev_iter F hw]
    have e2 : ((2 * t - 1 - (s : ℕ) : ℕ) : ZMod k) = ((2 * t : ℕ) : ZMod k) - 1 - ((s : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [e2]
    push_cast; ring

include ht in
def segDefects (cc : ℝ) (cc0 : 0 ≤ cc) : Defects F (Ds ι κ R t) where
  valid w d := w ∈ F.Om ∧ SegValid F R t ht A Z w d
  supp := segSupp F R t
  circ := segCirc R t
  coef _ := cc
  idx d := d.1
  coef0 _ := cc0
  nodup := by
    rintro w d ⟨hw, h⟩
    unfold segCirc
    rw [List.map_ofFn, List.nodup_ofFn]
    intro a b e
    apply finProdFinEquiv.symm.injective
    apply h.lv
    simp only [Function.comp_apply] at e
    rw [seg_lvl F R t ht A Z hw h, seg_lvl F R t ht A Z hw h] at e
    exact add_left_cancel e
  live := by
    rintro w d ⟨_, h⟩ c hc
    obtain ⟨j, rfl⟩ := (mem_segCirc R t).1 hc
    refine ⟨h.live j, F.rows_U _ (F.K_adm w _ (h.live j)), fun x hx => ?_⟩
    exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, hx⟩)
  idx_mem := by
    rintro w d ⟨_, h⟩
    have := h.sep2
    exact mem_union_left _ (segSet_mem R (m := 0) (by omega))
  loc := by
    rintro w _ w' hw' d ⟨hw, h⟩ agree
    have onS : ∀ m < R, w' ((w : ι → ι)^[m] d.1) = w ((w : ι → ι)^[m] d.1) := fun m hm =>
      (agree _ (mem_union_left _ (segSet_mem R hm))).symm
    have onU : ∀ j, ∀ x ∈ F.U (d.2.2 j), w' x = w x := fun j x hx =>
      (agree x (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, hx⟩))).symm
    have onR : ∀ j, ∀ x ∈ F.rows (d.2.2 j), w' x = w x := fun j x hx =>
      onU j x (F.rows_U _ (F.K_adm w _ (h.live j)) hx)
    have it : ∀ m ≤ R, (w' : ι → ι)^[m] d.1 = (w : ι → ι)^[m] d.1 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact onS m (by omega)
    have hK : ∀ j, F.K w' (d.2.2 j) = F.K w (d.2.2 j) := fun j =>
      F.K_loc _ hw' _ hw _ (onU j)
    have hr : ∀ q, (d.2.1 q : ℕ) + 2 * t ≤ R := h.sepR
    have hr' : ∀ q, (d.2.1 q : ℕ) ≤ R := fun q => by have := hr q; omega
    have alq : ∀ q, ∀ s ≤ t, al F w' (cq t ht d.2.2 q) ((w' : ι → ι)^[d.2.1 q] d.1) s =
        al F w (cq t ht d.2.2 q) ((w : ι → ι)^[d.2.1 q] d.1) s := by
      intro q s
      induction s with
      | zero => intro _; exact it _ (hr' q)
      | succ s ih =>
        intro hs
        rw [al, al, ih (by omega)]
        exact onR _ _ (F.sg_in _ _ (h.fw q s (by omega)))
    have beq : ∀ q, ∀ e ≤ t, be F w' (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
          ((w' : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) e =
        be F w (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
          ((w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) e := by
      intro q e
      induction e with
      | zero => intro _; exact it _ (hr q)
      | succ e ih =>
        intro he
        rw [be, be, ih (by omega)]
        congr 1
        apply w'.injective
        rw [show ∀ x, w' (w'⁻¹ x) = x from w'.apply_symm_apply,
          onR _ _ (h.bw q e (by omega)),
          show ∀ x, w (w⁻¹ x) = x from w.apply_symm_apply]
    have winv : ∀ q, ∀ e < t, w'⁻¹ (be F w (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
          ((w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) e) =
        w⁻¹ (be F w (fun e => cq t ht d.2.2 q (2 * t - 1 - e))
          ((w : ι → ι)^[(d.2.1 q : ℕ) + 2 * t] d.1) e) := by
      intro q e he
      apply w'.injective
      rw [show ∀ x, w' (w'⁻¹ x) = x from w'.apply_symm_apply, onR _ _ (h.bw q e he),
        show ∀ x, w (w⁻¹ x) = x from w.apply_symm_apply]
    refine ⟨⟨hw', ⟨h.sep01, h.sep12, h.sep2, ?_, ?_, h.lv, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
    · intro a ha b hb e
      rw [it a ha, it b hb] at e
      exact h.inj a ha b hb e
    · intro m hm; rw [it m hm.le]; exact h.free m hm
    · intro q s hs; rw [alq q s hs.le]; exact h.fw q s hs
    · intro q; rw [alq q t le_rfl]; exact h.fwA q
    · intro q e he; rw [beq q e he.le, winv q e he]; exact h.bw q e he
    · intro q; rw [beq q t le_rfl]; exact h.bwZ q
    · intro q s v hv m hm e
      rw [it m hm.le] at e
      exact h.avoid q s v hv m hm e
    · intro j; rw [hK]; exact h.live j
    · unfold segSupp segSet
      congr 1
      exact image_congr fun m hm => it m (mem_range.1 hm).le

lemma segSupp_card {w : Equiv.Perm ι} {d : Ds ι κ R t} :
    (segSupp F R t w d).card ≤ R + 3 * (2 * t) * F.N := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans_eq (card_range _)
  · refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun j _ => F.U_card (d.2.2 j)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

end

end Combined.Landmarks
