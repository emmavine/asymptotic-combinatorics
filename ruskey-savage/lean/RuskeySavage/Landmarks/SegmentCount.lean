module

public import RuskeySavage.Landmarks.SegmentRead

@[expose] public section

/-!
# The landmark theorem: weighted count of the segment actions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (A Z : Finset ι) (R t : ℕ)

/-- Gap, inside a window, or in the support of a circuit (with the index of the row used). -/
abbrev Tag (t L : ℕ) := Fin 4 ⊕ (Fin 3 × Fin (2 * t)) ⊕ (Fin 3 × Fin (2 * t) × Fin (2 * L))

variable (y : Equiv.Perm ι) (v : ι) (L : ℕ)

def rowAt (c : κ) (ρ : ℕ) : ι := (F.rows c).toList.getD ρ v

/-- The window that is read first. -/
def seedQ : Tag t L → Fin 3
  | .inl j => if h : (j : ℕ) < 3 then ⟨j, h⟩ else 2
  | .inr (.inl p) => p.1
  | .inr (.inr p) => p.1

def seedK : Tag t L → Fin 3
  | .inl j => if (j : ℕ) < 3 then 0 else 1
  | .inr (.inl _) => 2
  | .inr (.inr p) => if (p.2.1 : ℕ) < t then 0 else 1

def seedX (c : Fin 3 × Fin (2 * t) → κ) : Tag t L → ι
  | .inl j => if (j : ℕ) < 3 then (y.symm : ι → ι)^[t] (ffirst F y v)
      else (y : ι → ι)^[t] (bfirst F y v)
  | .inr (.inl p) => (y.symm : ι → ι)^[(p.2 : ℕ) - 1] v
  | .inr (.inr p) =>
      if (p.2.1 : ℕ) < t then (y.symm : ι → ι)^[(p.2.1 : ℕ)] (rowAt F v (c (p.1, p.2.1)) p.2.2)
      else (y : ι → ι)^[2 * t - (p.2.1 : ℕ)] (rowAt F v (c (p.1, p.2.1)) p.2.2)

/-- The circuit that is only known to have `v` in its support. -/
def special (τ : Tag t L) (j : Fin 3 × Fin (2 * t)) : Prop :=
  ∃ ρ, τ = .inr (.inr (j.1, j.2, ρ))

variable (ht : 0 < t)

def winT (τ : Tag t L) (c : Fin 3 × Fin (2 * t) → κ) (q : Fin 3) : Win ι :=
  winAt F t y (fun q s => cq t ht c q s) (seedK t L τ) (seedQ t L τ) (seedX F t y v L c τ) q

def rowT (τ : Tag t L) (c : Fin 3 × Fin (2 * t) → κ) (j : Fin 3 × Fin (2 * t)) : ι :=
  rowW t y (kindAt (seedK t L τ) (seedQ t L τ) j.1) (winT F t y v L ht τ c j.1) j.2

/-- Order of the windows. -/
def wr (q0 q : Fin 3) : ℕ := if q0 ≤ q then (q : ℕ) - q0 else 3 + ((q0 : ℕ) - q)

open Classical in
def rkT (τ : Tag t L) (j : Fin 3 × Fin (2 * t)) : ℕ :=
  wr (seedQ t L τ) j.1 * (2 * t + 1) +
    if special t L τ j then 0 else rkW t (kindAt (seedK t L τ) (seedQ t L τ) j.1) j.2 + 1

include ht in
lemma rkT_inj (τ : Tag t L) : Function.Injective (rkT t L τ) := by
  classical
  intro a b h
  unfold rkT at h
  set q0 := seedQ t L τ with hq0
  have bound : ∀ j : Fin 3 × Fin (2 * t),
      (if special t L τ j then 0 else rkW t (kindAt (seedK t L τ) q0 j.1) j.2 + 1) < 2 * t + 1 := by
    intro j
    split_ifs
    · omega
    · have := rkW_lt t (kindAt (seedK t L τ) q0 j.1) j.2.2
      omega
  have dm : ∀ (a x : ℕ), x < 2 * t + 1 → (a * (2 * t + 1) + x) / (2 * t + 1) = a ∧
      (a * (2 * t + 1) + x) % (2 * t + 1) = x := by
    intro a x hx
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hx,
      Nat.mod_eq_of_lt hx]
    exact ⟨rfl, rfl⟩
  have h1 := congrArg (· / (2 * t + 1)) h
  have h2 := congrArg (· % (2 * t + 1)) h
  simp only [(dm _ _ (bound a)).1, (dm _ _ (bound b)).1] at h1
  simp only [(dm _ _ (bound a)).2, (dm _ _ (bound b)).2] at h2
  have q : a.1 = b.1 := by
    have : ∀ q0 x y : Fin 3, wr q0 x = wr q0 y → x = y := by unfold wr; decide
    exact this _ _ _ h1
  refine Prod.ext q (Fin.ext ?_)
  have spec : ∀ a b : Fin 3 × Fin (2 * t), a.1 = b.1 → special t L τ a → special t L τ b →
      a.2 = b.2 := by
    rintro a b _ ⟨ρ, h1⟩ ⟨ρ', h2⟩
    rw [h1] at h2
    exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h2))).2).1
  by_cases sa : special t L τ a
  · by_cases sb : special t L τ b
    · exact congrArg _ (spec a b q sa sb)
    · rw [if_pos sa, if_neg sb] at h2; omega
  · by_cases sb : special t L τ b
    · rw [if_neg sa, if_pos sb] at h2; omega
    · rw [if_neg sa, if_neg sb, q] at h2
      exact rkW_inj t _ a.2.2 b.2.2 (Nat.add_right_cancel h2)

include ht in
/-- The required row reads only the circuits of smaller rank. -/
lemma rowT_dep (τ : Tag t L) (j : Fin 3 × Fin (2 * t)) (nsp : ¬ special t L τ j)
    (c c' : Fin 3 × Fin (2 * t) → κ)
    (h : ∀ j', rkT t L τ j' < rkT t L τ j → c j' = c' j') :
    rowT F t y v L ht τ c j = rowT F t y v L ht τ c' j := by
  classical
  set q0 := seedQ t L τ with hq0
  -- the circuits of the windows read before
  have earlier : ∀ q, wr q0 q < wr q0 j.1 → (fun s => cq t ht c q s) = fun s => cq t ht c' q s := by
    intro q hq
    funext s
    refine h _ ?_
    unfold rkT
    rw [← hq0]
    have h1 : (wr q0 q + 1) * (2 * t + 1) ≤ wr q0 j.1 * (2 * t + 1) := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, one_mul] at h1
    have : ∀ (s' : Fin (2 * t)), (if special t L τ (q, s') then 0
        else rkW t (kindAt (seedK t L τ) q0 q) s' + 1) < 2 * t + 1 := by
      intro s'
      split_ifs
      · omega
      · have := rkW_lt t (kindAt (seedK t L τ) q0 q) s'.2
        omega
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (this ⟨s % (2 * t), Nat.mod_lt _ (by omega)⟩) _)
      (h1.trans (Nat.le_add_right _ _))
  -- the circuits of the same window
  have same : ∀ s' < 2 * t, rkW t (kindAt (seedK t L τ) q0 j.1) s' <
      rkW t (kindAt (seedK t L τ) q0 j.1) j.2 → cq t ht c j.1 s' = cq t ht c' j.1 s' := by
    intro s' hs' hr
    unfold cq
    refine h _ ?_
    unfold rkT
    rw [← hq0, if_neg nsp]
    have e : s' % (2 * t) = s' := Nat.mod_eq_of_lt hs'
    refine Nat.add_lt_add_left ?_ _
    split_ifs
    · omega
    · simp only [e]; omega
  -- the known value
  have seed : j.1 = q0 → seedX F t y v L c τ = seedX F t y v L c' τ := by
    intro e
    rcases τ with g | p | p
    · rfl
    · rfl
    · have key : c (p.1, p.2.1) = c' (p.1, p.2.1) := by
        refine h _ ?_
        have sp : special t L (.inr (.inr p)) (p.1, p.2.1) := ⟨p.2.2, rfl⟩
        have q0p : q0 = p.1 := rfl
        have hw : ∀ x : Fin 3, wr x x = 0 := by unfold wr; decide
        unfold rkT
        rw [← hq0, if_pos sp, if_neg nsp]
        change wr q0 p.1 * _ + 0 < _
        rw [e, ← q0p]
        omega
      simp only [seedX, key]
  have K3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  unfold rowT winT winAt
  rw [← hq0]
  by_cases e : j.1 = q0
  · have hk : kindAt (seedK t L τ) q0 j.1 = seedK t L τ := by rw [kindAt, if_pos e]
    rw [hk] at same ⊢
    rw [if_pos (le_of_eq e.symm), if_pos (le_of_eq e.symm), e, Nat.sub_self, ← seed e]
    exact row_dep F t y ht _ _ _ _ _ j.2.2 (by rw [← e]; exact same)
  · -- another window: its known end comes from the windows before
    have cw : ∀ (c : Fin 3 × Fin (2 * t) → κ) (q : Fin 3),
        cwin (fun q s => cq t ht c q s) q = (fun s => cq t ht c q s) := by
      intro c q
      exact congrArg (fun q s => cq t ht c q s) (Fin.ext (Nat.mod_eq_of_lt q.2) :
        (⟨(q : ℕ) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = q)
    have upeq : ∀ (m : ℕ), (q0 : ℕ) + m < j.1 →
        upW F t y (fun q s => cq t ht c q s) q0 (winK F t y (seedK t L τ)
            (fun s => cq t ht c q0 s) (seedX F t y v L c τ)) m =
          upW F t y (fun q s => cq t ht c' q s) q0 (winK F t y (seedK t L τ)
            (fun s => cq t ht c' q0 s) (seedX F t y v L c' τ)) m := by
      intro m hm
      have hq0j : q0 ≤ j.1 := by
        rw [Fin.le_def]; omega
      have before : ∀ q : Fin 3, q0 ≤ q → q < j.1 →
          (fun s => cq t ht c q s) = fun s => cq t ht c' q s := by
        intro q h1 h2
        refine earlier q ?_
        rw [wr, if_pos h1, wr, if_pos hq0j]
        rw [Fin.le_def] at h1
        rw [Fin.lt_def] at h2
        omega
      induction m with
      | zero =>
        have hlt : q0 < j.1 := by rw [Fin.lt_def]; omega
        have eq0 := before q0 le_rfl hlt
        have sx : seedX F t y v L c τ = seedX F t y v L c' τ := by
          rcases τ with g | p | p
          · rfl
          · rfl
          · have key : c (p.1, p.2.1) = c' (p.1, p.2.1) := by
              have := congrFun eq0 p.2.1
              rw [show q0 = p.1 from rfl, cq_val, cq_val] at this
              exact this
            simp only [seedX, key]
        change winK F t y _ _ _ = winK F t y _ _ _
        rw [eq0, sx]
      | succ m ih =>
        simp only [upW]
        rw [ih (by omega)]
        have h3 : (q0 : ℕ) + m + 1 < 3 := by have := j.1.2; omega
        have a := before ⟨q0 + m + 1, h3⟩ (by rw [Fin.le_def]; dsimp only; omega)
          (by rw [Fin.lt_def]; dsimp only; omega)
        have b := cw c ⟨q0 + m + 1, h3⟩
        have b' : cwin (fun q s => cq t ht c' q s) (q0 + m + 1) =
            fun s => cq t ht c' ⟨q0 + m + 1, h3⟩ s := by
          unfold cwin; funext s; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h3)
        rw [show cwin (fun q s => cq t ht c q s) (q0 + m + 1) =
          fun s => cq t ht c ⟨q0 + m + 1, h3⟩ s from b, b', a]
    have downeq : ∀ (m : ℕ), (j.1 : ℕ) + m < q0 →
        downW F t y (fun q s => cq t ht c q s) q0 (winK F t y (seedK t L τ)
            (fun s => cq t ht c q0 s) (seedX F t y v L c τ)) m =
          downW F t y (fun q s => cq t ht c' q s) q0 (winK F t y (seedK t L τ)
            (fun s => cq t ht c' q0 s) (seedX F t y v L c' τ)) m := by
      intro m hm
      have hjq : ¬ q0 ≤ j.1 := by rw [Fin.le_def]; omega
      have before : ∀ q : Fin 3, j.1 < q → q ≤ q0 →
          (fun s => cq t ht c q s) = fun s => cq t ht c' q s := by
        intro q h1 h2
        refine earlier q ?_
        rw [Fin.lt_def] at h1
        rw [Fin.le_def] at h2
        rw [wr, wr, if_neg hjq]
        have := q0.2
        split_ifs with h3
        · rw [Fin.le_def] at h3; omega
        · rw [Fin.le_def] at h3; omega
      induction m with
      | zero =>
        have hlt : j.1 < q0 := by rw [Fin.lt_def]; omega
        have eq0 := before q0 hlt le_rfl
        have sx : seedX F t y v L c τ = seedX F t y v L c' τ := by
          rcases τ with g | p | p
          · rfl
          · rfl
          · have key : c (p.1, p.2.1) = c' (p.1, p.2.1) := by
              have := congrFun eq0 p.2.1
              rw [show q0 = p.1 from rfl, cq_val, cq_val] at this
              exact this
            simp only [seedX, key]
        change winK F t y _ _ _ = winK F t y _ _ _
        rw [eq0, sx]
      | succ m ih =>
        simp only [downW]
        rw [ih (by omega)]
        have h3 : (q0 : ℕ) - (m + 1) < 3 := by have := q0.2; omega
        have a := before ⟨q0 - (m + 1), h3⟩ (by rw [Fin.lt_def]; dsimp only; omega)
          (by rw [Fin.le_def]; dsimp only; omega)
        have b : ∀ c : Fin 3 × Fin (2 * t) → κ, cwin (fun q s => cq t ht c q s) (q0 - (m + 1)) =
            fun s => cq t ht c ⟨q0 - (m + 1), h3⟩ s := by
          intro c; unfold cwin; funext s; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h3)
        rw [b, b, a]
    have hk : kindAt (seedK t L τ) q0 j.1 = if q0 < j.1 then 0 else 1 := by
      rw [kindAt, if_neg e]
    have ne : (j.1 : ℕ) ≠ q0 := fun h => e (Fin.ext h)
    rw [hk] at same ⊢
    by_cases hlt : q0 < j.1
    · have hle : q0 ≤ j.1 := hlt.le
      rw [if_pos hlt] at same ⊢
      rw [if_pos hle, if_pos hle]
      have hlt' := Fin.lt_def.1 hlt
      obtain ⟨m, hm⟩ : ∃ m, (j.1 : ℕ) - q0 = m + 1 := ⟨j.1 - q0 - 1, by omega⟩
      rw [hm]
      simp only [upW]
      rw [upeq m (by omega), show (q0 : ℕ) + m + 1 = j.1 by omega, cw c, cw c']
      exact row_dep F t y ht 0 _ _ _ _ j.2.2 same
    · have hle : ¬ q0 ≤ j.1 := by rw [Fin.le_def]; rw [Fin.lt_def] at hlt; omega
      rw [if_neg hlt] at same ⊢
      rw [if_neg hle, if_neg hle]
      have hlt' : (j.1 : ℕ) < q0 := by rw [Fin.le_def] at hle; omega
      obtain ⟨m, hm⟩ : ∃ m, (q0 : ℕ) - j.1 = m + 1 := ⟨q0 - j.1 - 1, by omega⟩
      rw [hm]
      simp only [downW]
      rw [downeq m (by omega), show (q0 : ℕ) - (m + 1) = j.1 by omega, cw c, cw c']
      exact row_dep F t y ht 1 _ _ _ _ j.2.2 same

open Classical in
def QT (τ : Tag t L) (j : Fin 3 × Fin (2 * t)) (c : Fin 3 × Fin (2 * t) → κ) (x : κ) : Prop :=
  if special t L τ j then v ∈ F.U x else rowT F t y v L ht τ c j ∈ F.rows x

open Classical in
/-- The sum over the circuits compatible with a tag. -/
lemma tag_sum (hy : y ∈ F.Om) (τ : Tag t L) :
    ∑ c ∈ univ.filter (fun c : Fin 3 × Fin (2 * t) → κ =>
        ∀ j, QT F t y v L ht τ j c (c j)), ∏ j, F.K y (c j) ≤
      ∏ j, (if special t L τ j then (F.N : ℝ) * F.C₂ else F.C₂) := by
  have C0 := F.C₂0
  refine seq_sum (F.K y) (F.K0 y) (rkT t L τ) (rkT_inj t L ht τ) (QT F t y v L ht τ) ?_ _ ?_ ?_
  · intro j c c' h x hx
    unfold QT at hx ⊢
    split_ifs at hx ⊢ with sp
    · exact hx
    · rwa [← rowT_dep F t y v L ht τ j sp c c' h]
  · intro j
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) C0
    · exact C0
  · intro j c
    split_ifs with sp
    · refine le_trans (le_of_eq (sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl))
        (sum_U_le F hy v)
      unfold QT; rw [if_pos sp]
    · refine le_trans (le_of_eq (sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl))
        (F.sum_le y hy (rowT F t y v L ht τ c j))
      unfold QT; rw [if_neg sp]

/-! ## The true segment satisfies the constraints of its tag -/

open Classical in
lemma classify (hy : y ∈ F.Om) {h : Equiv.Perm ι} (hh : h ∈ F.Om) {d : Ds ι κ R t}
    (hv : SegValid F R t ht A Z h d) (hz : h * tl F (segCirc R t d) = y)
    (vm : v ∈ segSupp F R t h d) (hZ : ∀ z ∈ Z, F.en z) (hA : ∀ a ∈ A, F.ex a)
    (hL : 1 ≤ F.L) :
    ∃ τ : Tag t F.L, (∀ j, QT F t y v F.L ht τ j (fun j => F.rev (d.2.2 j))
        (F.rev (d.2.2 j))) ∧
      (∀ q, (winT F t y v F.L ht τ (fun j => F.rev (d.2.2 j)) q).g =
        (h : ι → ι)^[d.2.1 q] d.1) ∧
      (y : ι → ι)^[d.2.1 0] d.1 = (h : ι → ι)^[d.2.1 0] d.1 := by
  obtain ⟨x0, i, c⟩ := d
  dsimp only at hz vm ⊢
  set c' : Fin 3 × Fin (2 * t) → κ := fun j => F.rev (c j) with hc'
  set u : ℕ → ι := fun m => (h : ι → ι)^[m] x0 with hu
  have s01 : (i 0 : ℕ) + 2 * t ≤ i 1 := hv.sep01
  have s12 : (i 1 : ℕ) + 2 * t ≤ i 2 := hv.sep12
  have s2 : (i 2 : ℕ) + 2 * t ≤ R := hv.sep2
  have sR : ∀ q, (i q : ℕ) + 2 * t ≤ R := hv.sepR
  have free : ∀ m < R, ¬ F.ex (u m) := hv.free
  have lvnd : ((segCirc R t (x0, i, c)).map F.lvl).Nodup :=
    (segDefects F R t ht A Z 0 le_rfl).nodup h (x0, i, c) ⟨hh, hv⟩
  have lvrows : ∀ (cc : κ) (x : ι), x ∈ F.rows cc → F.lev (F.sg cc x) = F.lvl cc := fun cc x hx =>
    F.rows_lev cc _ (F.sg_in cc x hx)
  have revmem : ∀ j, F.rev (c j) ∈ (segCirc R t (x0, i, c)).map F.rev := fun j =>
    List.mem_map_of_mem ((mem_segCirc R t).2 ⟨j, rfl⟩)
  have nd' : (((segCirc R t (x0, i, c)).map F.rev).map F.lvl).Nodup := by
    rw [map_lvl_rev]; exact lvnd
  have hyh : ∀ a, y (tl F ((segCirc R t (x0, i, c)).map F.rev) a) = h a := fun a => by
    rw [← hz, Equiv.Perm.mul_apply, tl_rev_cancel F lvnd]
  have rowstep : ∀ j, ∀ a ∈ F.rows (c j), h a = y (F.sg (c' j) a) := by
    intro j a ha
    rw [← hyh, tl_level F nd' (revmem j)]
    rw [F.lvl_rev]; exact F.rows_lev _ _ ha
  have rowback : ∀ j, ∀ a ∈ F.rows (c j), h (F.sg (c j) a) = y a := by
    intro j a ha
    rw [rowstep j _ (F.sg_in _ _ ha)]
    change y (F.sg (F.rev (c j)) (F.sg (c j) a)) = y a
    rw [F.sg_rev]
    exact congrArg y ((F.sg (c j)).symm_apply_apply a)
  have rows' : ∀ j, F.rows (c' j) = F.rows (c j) := fun j => F.rows_rev _
  have cqc : ∀ q (s : ℕ) (hs : s < 2 * t), cq t ht c q s = c (q, ⟨s, hs⟩) := fun q s hs => by
    rw [← cq_val t ht c q ⟨s, hs⟩]
  have cqc' : ∀ q s, cq t ht c' q s = F.rev (cq t ht c q s) := fun q s => rfl
  -- intact rows
  have intact : ∀ m < R, (∀ q, m ≠ (i q : ℕ) ∧ m ≠ (i q : ℕ) + 2 * t - 1) → y (u m) = u (m + 1) := by
    intro m hm hne
    have : tl F ((segCirc R t (x0, i, c)).map F.rev) (u m) = u m := by
      refine tl_notmem F fun e he hmem => ?_
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      obtain ⟨j, rfl⟩ := (mem_segCirc R t).1 he0
      rw [F.rows_rev] at hmem
      rcases hv.avoid j.1 j.2 _ hmem m hm rfl with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (hne j.1).1 h1
      · exact (hne j.1).2 h1
    have h2 := hyh (u m)
    rw [this] at h2
    rw [h2]
    exact (Function.iterate_succ_apply' _ _ _).symm
  have run : ∀ (a e : ℕ), (∀ j < e, a + j < R ∧ ∀ q, a + j ≠ (i q : ℕ) ∧ a + j ≠ (i q : ℕ) + 2 * t - 1) →
      (y : ι → ι)^[e] (u a) = u (a + e) := by
    intro a e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro H
      rw [Function.iterate_succ_apply', ih fun j hj => H j (by omega)]
      obtain ⟨h1, h2⟩ := H e (by omega)
      rw [intact _ h1 h2]; rfl
  -- forward and backward trajectories
  set g : Fin 3 → ι := fun q => u (i q) with hg
  set dd : Fin 3 → ι := fun q => u ((i q : ℕ) + 2 * t) with hdd
  have fwd : ∀ q, ∀ s ≤ t, al F h (cq t ht c q) (g q) s = (y : ι → ι)^[s] (g q) := by
    intro q s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hm := hv.fw q s (by omega)
      change al F h (cq t ht c q) (g q) s ∈ F.rows (cq t ht c q s) at hm
      rw [al, Function.iterate_succ_apply', ← ih (by omega)]
      rw [cqc q s (by omega)] at hm ⊢
      exact rowback _ _ hm
  have alrow : ∀ q, ∀ s (hs : s < t), (y : ι → ι)^[s] (g q) ∈ F.rows (c (q, ⟨s, by omega⟩)) := by
    intro q s hs
    have hm := hv.fw q s hs
    change al F h (cq t ht c q) (g q) s ∈ F.rows (cq t ht c q s) at hm
    rwa [fwd q s hs.le, cqc q s (by omega)] at hm
  set b : Fin 3 → ℕ → κ := fun q e => cq t ht c q (2 * t - 1 - e) with hb
  have bwm : ∀ q, ∀ e < t, h⁻¹ (be F h (b q) (dd q) e) ∈ F.rows (b q e) := fun q e he => hv.bw q e he
  have bcm : ∀ q, ∀ e < t, b q e = c (q, ⟨2 * t - 1 - e, by omega⟩) := fun q e _ =>
    cqc q _ (by omega)
  have bstep : ∀ q, ∀ e < t, y (be F h (b q) (dd q) (e + 1)) = be F h (b q) (dd q) e := by
    intro q e he
    have hm := bwm q e he
    set z := h⁻¹ (be F h (b q) (dd q) e) with hz'
    have hz2 : h z = be F h (b q) (dd q) e := h.apply_symm_apply _
    have h1 := rowstep (q, ⟨2 * t - 1 - e, by omega⟩) z (by rw [← bcm q e he]; exact hm)
    rw [hz2] at h1
    have e3 : F.sg (c' (q, ⟨2 * t - 1 - e, by omega⟩)) = (F.sg (b q e))⁻¹ := by
      rw [bcm q e he]; exact F.sg_rev _
    rw [h1, e3, be, ← hz']
  have bwd : ∀ q, ∀ e ≤ t, be F h (b q) (dd q) e = (y.symm : ι → ι)^[e] (dd q) := by
    intro q e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro he
      rw [Function.iterate_succ_apply', ← ih (by omega), ← bstep q e (by omega)]
      exact (y.symm_apply_apply _).symm
  have berow : ∀ q (s : ℕ) (hs : t ≤ s) (hs2 : s < 2 * t),
      (y.symm : ι → ι)^[2 * t - s] (dd q) ∈ F.rows (c (q, ⟨s, hs2⟩)) := by
    intro q s hs hs2
    have he : 2 * t - 1 - s < t := by omega
    have hm := bwm q _ he
    have e1 : 2 * t - s = (2 * t - 1 - s) + 1 := by omega
    have e2 : b q (2 * t - 1 - s) = c (q, ⟨s, hs2⟩) := by
      rw [bcm q _ he]; congr 1; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    rw [e1, ← bwd q _ (by omega), be, e2]
    rw [e2] at hm
    have := F.sg_in (c (q, ⟨s, hs2⟩))
    by_contra hcon
    have h3 := F.sg_out _ _ hcon
    rw [show F.sg (c (q, ⟨s, hs2⟩)) ((F.sg (c (q, ⟨s, hs2⟩)))⁻¹
        (h⁻¹ (be F h (b q) (dd q) (2 * t - 1 - s)))) = h⁻¹ (be F h (b q) (dd q) (2 * t - 1 - s))
        from (F.sg _).apply_symm_apply _] at h3
    exact hcon (h3 ▸ hm)
  -- the two ends and the two inner rows of a window
  have u1eq : ∀ q, u ((i q : ℕ) + 1) = y (F.sg (c' (q, ⟨0, by omega⟩)) (g q)) := by
    intro q
    have h0 : g q ∈ F.rows (c (q, ⟨0, by omega⟩)) := alrow q 0 ht
    have := rowstep _ _ h0
    change h (g q) = _ at this
    rw [← this]
    exact Function.iterate_succ_apply' _ _ _
  have uleq : ∀ q, (y : ι → ι)^[2 * t - 2] (u ((i q : ℕ) + 1)) = u ((i q : ℕ) + 2 * t - 1) := by
    intro q
    rw [run ((i q : ℕ) + 1) (2 * t - 2) fun j hj => ?_]
    · congr 1; omega
    have := sR q
    refine ⟨by omega, fun q' => ?_⟩
    have := sR q'
    have H : ∀ a b : Fin 3, a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
    rcases H q q' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> omega
  have ddstep : ∀ q, dd q = h (u ((i q : ℕ) + 2 * t - 1)) := by
    intro q
    have e : (i q : ℕ) + 2 * t = ((i q : ℕ) + 2 * t - 1) + 1 := by omega
    change u ((i q : ℕ) + 2 * t) = _
    rw [e]; exact Function.iterate_succ_apply' _ _ _
  have ulrow : ∀ q, u ((i q : ℕ) + 2 * t - 1) ∈ F.rows (c (q, ⟨2 * t - 1, by omega⟩)) := by
    intro q
    have hm := bwm q 0 ht
    rw [bcm q 0 ht] at hm
    change h⁻¹ (dd q) ∈ _ at hm
    rw [ddstep q] at hm
    rwa [show h⁻¹ (h (u ((i q : ℕ) + 2 * t - 1))) = u ((i q : ℕ) + 2 * t - 1) from
      h.symm_apply_apply _] at hm
  have dstep : ∀ q, dd q = y (F.sg (c' (q, ⟨2 * t - 1, by omega⟩)) (u ((i q : ℕ) + 2 * t - 1))) :=
    fun q => (ddstep q).trans (rowstep _ _ (ulrow q))
  -- the three ways to compute a window
  set cw : Fin 3 → ℕ → κ := fun q s => cq t ht c' q s with hcw
  have cw0 : ∀ q, cw q 0 = c' (q, ⟨0, by omega⟩) := fun q => by
    rw [hcw]; exact cq_val t ht c' q ⟨0, by omega⟩
  have cwl : ∀ q, cw q (2 * t - 1) = c' (q, ⟨2 * t - 1, by omega⟩) := fun q => by
    rw [hcw]; exact cq_val t ht c' q ⟨2 * t - 1, by omega⟩
  set tru : Fin 3 → Win ι := fun q =>
    ⟨g q, dd q, u ((i q : ℕ) + 1), u ((i q : ℕ) + 2 * t - 1)⟩ with htru
  have WG : ∀ q, winG F t y (cw q) (g q) = tru q := by
    intro q
    simp only [winG, htru, cw0, cwl]
    rw [← u1eq q, uleq q, ← dstep q]
  have gstep : ∀ q, (F.sg (c' (q, ⟨0, by omega⟩))).symm (y.symm (u ((i q : ℕ) + 1))) = g q := by
    intro q
    rw [u1eq q, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have WU : ∀ q, winU F t y (cw q) (u ((i q : ℕ) + 1)) = tru q := by
    intro q
    unfold winU
    rw [cw0, gstep]; exact WG q
  have WD : ∀ q, winD F t y (cw q) (dd q) = tru q := by
    intro q
    have e1 : (F.sg (c' (q, ⟨2 * t - 1, by omega⟩))).symm (y.symm (dd q)) =
        u ((i q : ℕ) + 2 * t - 1) := by
      rw [dstep q, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have e2 : (y.symm : ι → ι)^[2 * t - 2] (u ((i q : ℕ) + 2 * t - 1)) = u ((i q : ℕ) + 1) := by
      rw [← uleq q, symm_iter]
    simp only [winD, htru, cw0, cwl, e1, e2, gstep]
  -- reading the neighbour windows
  have fwdfirst : ∀ q (m : ℕ), m ≤ (i q : ℕ) →
      (∀ j, m ≤ j → j < (i q : ℕ) → ∀ q', j ≠ (i q' : ℕ) ∧ j ≠ (i q' : ℕ) + 2 * t - 1) →
      (y.symm : ι → ι)^[t] (ffirst F y (u m)) = g q := by
    intro q m hm H
    have := sR q
    have go : ∀ e ≤ (i q : ℕ) - m, (y : ι → ι)^[e] (u m) = u (m + e) := fun e he =>
      run m e fun j hj => ⟨by omega, H _ (by omega) (by omega)⟩
    have far : ∀ s, (y : ι → ι)^[(i q : ℕ) - m + s] (u m) = (y : ι → ι)^[s] (g q) := by
      intro s
      rw [Nat.add_comm, Function.iterate_add_apply, go _ le_rfl, Nat.add_sub_cancel' hm]
    have : ffirst F y (u m) = (y : ι → ι)^[(i q : ℕ) - m + t] (u m) := by
      refine ffirst_eq F y (fun j hj => ?_) ?_
      · rcases lt_or_ge j ((i q : ℕ) - m) with h1 | h1
        · rw [go j h1.le]; exact free _ (by omega)
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [far]
          exact F.rows_free _ _ (alrow q s (by omega))
      · rw [far, ← fwd q t le_rfl]; exact hA _ (hv.fwA q)
    rw [this, far, symm_iter]
  have bwdfirst : ∀ q (m : ℕ), (i q : ℕ) + 2 * t ≤ m → m ≤ R →
      (∀ j, (i q : ℕ) + 2 * t ≤ j → j < m → ∀ q', j ≠ (i q' : ℕ) ∧ j ≠ (i q' : ℕ) + 2 * t - 1) →
      (y : ι → ι)^[t] (bfirst F y (u m)) = dd q := by
    intro q m hm hmR H
    set e0 := m - ((i q : ℕ) + 2 * t) with he0
    have go : ∀ e ≤ e0, (y.symm : ι → ι)^[e] (u m) = u (m - e) := by
      intro e he
      have h1 : (y : ι → ι)^[e] (u (m - e)) = u m := by
        rw [run (m - e) e fun j hj => ⟨by omega, H _ (by omega) (by omega)⟩]
        congr 1; omega
      rw [← h1, symm_iter]
    have far : ∀ s, (y.symm : ι → ι)^[e0 + s] (u m) = (y.symm : ι → ι)^[s] (dd q) := by
      intro s
      rw [Nat.add_comm, Function.iterate_add_apply, go _ le_rfl,
        show m - e0 = (i q : ℕ) + 2 * t by omega]
    have entry : ∀ j, 1 ≤ j → j ≤ R → ¬ F.en (u j) := by
      intro j h1 h2 hen
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.add_comm] at hen
      have : u (j' + 1) = h (u j') := Function.iterate_succ_apply' _ _ _
      rw [this, ← F.exen h hh] at hen
      exact free _ (by omega) hen
    have : bfirst F y (u m) = (y.symm : ι → ι)^[e0 + t] (u m) := by
      refine bfirst_eq F y (fun j hj => ?_) ?_
      · rcases lt_or_ge j e0 with h1 | h1
        · rw [go j h1.le]; exact entry _ (by omega) (by omega)
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
          have hs : s < t := by omega
          rw [far, ← bwd q s hs.le]
          have hm' := bwm q s hs
          intro hen
          have hz2 : h (h⁻¹ (be F h (b q) (dd q) s)) = be F h (b q) (dd q) s := h.apply_symm_apply _
          rw [← hz2, ← F.exen h hh] at hen
          exact F.rows_free _ _ hm' hen
      · rw [far, ← bwd q t le_rfl]; exact hZ _ (hv.bwZ q)
    rw [this, far, iter_symm]
  -- the gaps between the windows contain only intact rows
  have gapfree : ∀ j : ℕ, (∀ q, j < (i q : ℕ) ∨ (i q : ℕ) + 2 * t ≤ j) →
      ∀ q', j ≠ (i q' : ℕ) ∧ j ≠ (i q' : ℕ) + 2 * t - 1 := by
    intro j H q'
    rcases H q' with h1 | h1 <;> omega
  have F3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ q, P q := by
    intro P h0 h1 h2 q
    match q with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have next : ∀ q q' : Fin 3, (q' : ℕ) = q + 1 →
      (y.symm : ι → ι)^[t] (ffirst F y (dd q)) = g q' := by
    intro q q' e
    have H : ∀ q q' : Fin 3, (q' : ℕ) = q + 1 → (q = 0 ∧ q' = 1) ∨ (q = 1 ∧ q' = 2) := by decide
    rcases H q q' e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine fwdfirst 1 _ s01 fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
    · refine fwdfirst 2 _ s12 fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  have prev : ∀ q q' : Fin 3, (q' : ℕ) = q + 1 →
      (y : ι → ι)^[t] (bfirst F y (g q')) = dd q := by
    intro q q' e
    have H : ∀ q q' : Fin 3, (q' : ℕ) = q + 1 → (q = 0 ∧ q' = 1) ∨ (q = 1 ∧ q' = 2) := by decide
    rcases H q q' e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine bwdfirst 0 _ s01 (by omega) fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
    · refine bwdfirst 1 _ s12 (by omega) fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  -- all windows from one
  have cwinq : ∀ q : Fin 3, cwin cw q = cw q := by
    intro q; unfold cwin; exact congrArg cw (Fin.ext (Nat.mod_eq_of_lt q.2))
  have all : ∀ (K q0 : Fin 3) (x : ι), winK F t y K (cw q0) x = tru q0 →
      ∀ q, winAt F t y cw K q0 x q = tru q := by
    intro K q0 x base q
    have up : ∀ (m : ℕ) (q : Fin 3), (q : ℕ) = q0 + m →
        upW F t y cw q0 (tru q0) m = tru q := by
      intro m
      induction m with
      | zero =>
        intro q e
        rw [show q = q0 from Fin.ext (by omega)]; rfl
      | succ m ih =>
        intro q e
        have h3 : (q0 : ℕ) + m < 3 := by have := q.2; omega
        rw [upW, ih ⟨q0 + m, h3⟩ rfl, show (q0 : ℕ) + m + 1 = q by omega, cwinq]
        change winG F t y (cw q) ((y.symm : ι → ι)^[t] (ffirst F y (dd ⟨q0 + m, h3⟩))) = _
        rw [next ⟨q0 + m, h3⟩ q (by dsimp only; omega)]
        exact WG q
    have down : ∀ (m : ℕ) (q : Fin 3), (q : ℕ) + m = q0 →
        downW F t y cw q0 (tru q0) m = tru q := by
      intro m
      induction m with
      | zero =>
        intro q e
        rw [show q = q0 from Fin.ext (by omega)]; rfl
      | succ m ih =>
        intro q e
        have h3 : (q : ℕ) + 1 < 3 := by have := q0.2; omega
        rw [downW, ih ⟨q + 1, h3⟩ (by dsimp only; omega),
          show (q0 : ℕ) - (m + 1) = q by omega, cwinq]
        change winD F t y (cw q) ((y : ι → ι)^[t] (bfirst F y (g ⟨q + 1, h3⟩))) = _
        rw [prev q ⟨q + 1, h3⟩ rfl]
        exact WD q
    unfold winAt
    rw [base]
    split_ifs with hle
    · rw [Fin.le_def] at hle
      exact up _ q (by omega)
    · rw [Fin.le_def] at hle
      exact down _ q (by omega)
  -- conclusion for a given tag
  have finish : ∀ τ : Tag t F.L,
      winK F t y (seedK t F.L τ) (cw (seedQ t F.L τ)) (seedX F t y v F.L c' τ) =
        tru (seedQ t F.L τ) →
      (∀ j, special t F.L τ j → v ∈ F.U (c' j)) →
      ∃ τ : Tag t F.L, (∀ j, QT F t y v F.L ht τ j c' (c' j)) ∧
        (∀ q, (winT F t y v F.L ht τ c' q).g = u (i q)) ∧ (y : ι → ι)^[i 0] x0 = u (i 0) := by
    intro τ base sp
    have W : ∀ q, winT F t y v F.L ht τ c' q = tru q := all _ _ _ base
    refine ⟨τ, fun j => ?_, fun q => by rw [W], ?_⟩
    swap
    · have := run 0 (i 0) fun j hj => ⟨by omega, gapfree _ (F3 _ (by omega) (by omega) (by omega))⟩
      simpa [hu] using this
    unfold QT
    split_ifs with s
    · exact sp j s
    unfold rowT
    rw [W, rows']
    obtain ⟨q, s'⟩ := j
    have hs := s'.2
    set K := kindAt (seedK t F.L τ) (seedQ t F.L τ) q with hK
    have K3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have r0 : g q ∈ F.rows (c (q, ⟨0, by omega⟩)) := alrow q 0 ht
    have yu1 : y.symm (u ((i q : ℕ) + 1)) ∈ F.rows (c (q, ⟨0, by omega⟩)) := by
      rw [u1eq q, Equiv.symm_apply_apply]
      have := F.sg_in (c' (q, ⟨0, by omega⟩)) (g q) (by rw [rows']; exact r0)
      rwa [rows'] at this
    have ylow : ∀ s < t, ∀ hs : s < 2 * t, (y : ι → ι)^[s] (g q) ∈ F.rows (c (q, ⟨s, hs⟩)) :=
      fun s h _ => alrow q s h
    dsimp only
    unfold rowW
    by_cases hK1 : K = 1
    · rw [if_pos hK1]
      split_ifs with h1 h2
      · exact berow q s' h1 hs
      · rw [show s' = ⟨0, by omega⟩ from Fin.ext h2]; exact yu1
      · exact ylow s' (by omega) hs
    · rw [if_neg hK1]
      split_ifs with h1 h2 h3 h4
      · rw [show s' = ⟨0, by omega⟩ from Fin.ext h1]; exact r0
      · rw [show s' = ⟨0, by omega⟩ from Fin.ext h1]; exact yu1
      · exact ylow s' h3 hs
      · rw [show s' = ⟨2 * t - 1, by omega⟩ from Fin.ext h4]; exact ulrow q
      · exact berow q s' (by omega) hs
  -- the circuit case
  have circ : ∀ (q : Fin 3) (s : Fin (2 * t)), v ∈ F.U (c' (q, s)) →
      ∃ τ : Tag t F.L, (∀ j, QT F t y v F.L ht τ j c' (c' j)) ∧
        (∀ q, (winT F t y v F.L ht τ c' q).g = u (i q)) ∧ (y : ι → ι)^[i 0] x0 = u (i 0) := by
    intro q s hvU
    have card : (F.rows (c' (q, s))).card ≤ 2 * F.L := by
      rw [rows']
      rcases F.K_adm h _ (hv.live (q, s)) with h1 | ⟨_, h1⟩
      · have h1' : (F.rows (c (q, s))).card = 1 := h1
        omega
      · exact h1
    have pick : ∀ x ∈ F.rows (c (q, s)), ∃ ρ : Fin (2 * F.L), rowAt F v (c' (q, s)) ρ = x := by
      intro x hx
      rw [← rows' (q, s)] at hx
      obtain ⟨ρ, hρ, e⟩ := List.getElem_of_mem (mem_toList.2 hx)
      refine ⟨⟨ρ, lt_of_lt_of_le (by rwa [length_toList] at hρ) card⟩, ?_⟩
      unfold rowAt
      rw [List.getD_eq_getElem _ _ hρ, e]
    have sp : ∀ ρ, ∀ j, special t F.L (.inr (.inr (q, s, ρ))) j → v ∈ F.U (c' j) := by
      rintro ρ j ⟨ρ', e⟩
      have e' := Sum.inr.inj (Sum.inr.inj e)
      have : j = (q, s) := by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        exact Prod.ext e1.symm (Prod.mk.inj e2).1.symm
      rw [this]; exact hvU
    have hs := s.2
    by_cases hst : (s : ℕ) < t
    · obtain ⟨ρ, hρ⟩ := pick _ (alrow q s hst)
      refine finish (.inr (.inr (q, s, ρ))) ?_ (sp ρ)
      have k0 : seedK t F.L (.inr (.inr (q, s, ρ))) = 0 := if_pos hst
      have x : seedX F t y v F.L c' (.inr (.inr (q, s, ρ))) = g q := by
        simp only [seedX, if_pos hst]
        rw [show (s : Fin (2 * t)) = ⟨s, hs⟩ from rfl] at hρ
        rw [hρ, symm_iter]
      rw [k0, x]
      exact WG q
    · obtain ⟨ρ, hρ⟩ := pick _ (berow q s (by omega) hs)
      refine finish (.inr (.inr (q, s, ρ))) ?_ (sp ρ)
      have k1 : seedK t F.L (.inr (.inr (q, s, ρ))) = 1 := if_neg hst
      have x : seedX F t y v F.L c' (.inr (.inr (q, s, ρ))) = dd q := by
        simp only [seedX, if_neg hst]
        rw [hρ, iter_symm]
      rw [k1, x]
      exact WD q
  have nsp : ∀ (τ : Tag t F.L), (∀ p, τ ≠ .inr (.inr p)) → ∀ j, special t F.L τ j →
      v ∈ F.U (c' j) := fun τ h j ⟨ρ, e⟩ => absurd e (h _)
  have gap : ∀ (z : Fin 4),
      winK F t y (seedK t F.L (.inl z)) (cw (seedQ t F.L (.inl z)))
        (seedX F t y v F.L c' (.inl z)) = tru (seedQ t F.L (.inl z)) →
      ∃ τ : Tag t F.L, (∀ j, QT F t y v F.L ht τ j c' (c' j)) ∧
        (∀ q, (winT F t y v F.L ht τ c' q).g = u (i q)) ∧ (y : ι → ι)^[i 0] x0 = u (i 0) :=
    fun z h => finish (.inl z) h (nsp _ fun p => by simp)
  rcases mem_union.1 vm with hs | hs
  swap
  · obtain ⟨j, _, hj⟩ := mem_biUnion.1 hs
    exact circ j.1 j.2 (by rw [show F.U (c' j) = F.U (c j) from F.U_rev _]; exact hj)
  obtain ⟨m, hm, hmv⟩ := mem_image.1 hs
  rw [mem_range] at hm
  change u m = v at hmv
  have inU : ∀ j, v ∈ F.rows (c j) → v ∈ F.U (c' j) := by
    intro j hj
    rw [show F.U (c' j) = F.U (c j) from F.U_rev _]
    exact F.rows_U _ (F.K_adm h _ (hv.live j)) hj
  by_cases hstart : ∃ q, m = (i q : ℕ)
  · obtain ⟨q, rfl⟩ := hstart
    exact circ q ⟨0, by omega⟩ (inU _ (hmv ▸ (show u (i q) ∈ F.rows (c (q, ⟨0, by omega⟩)) from alrow q 0 ht)))
  by_cases hlast : ∃ q, m = (i q : ℕ) + 2 * t - 1
  · obtain ⟨q, rfl⟩ := hlast
    exact circ q ⟨2 * t - 1, by omega⟩ (inU _ (hmv ▸ ulrow q))
  push Not at hstart hlast
  by_cases hmid : ∃ q, (i q : ℕ) < m ∧ m < (i q : ℕ) + 2 * t - 1
  · obtain ⟨q, h1, h2⟩ := hmid
    set e : Fin (2 * t) := ⟨m - i q, by omega⟩ with he
    refine finish (.inr (.inl (q, e))) ?_ (nsp _ fun p => by simp)
    have x : seedX F t y v F.L c' (.inr (.inl (q, e))) = u ((i q : ℕ) + 1) := by
      change (y.symm : ι → ι)^[m - (i q : ℕ) - 1] v = _
      have r : (y : ι → ι)^[m - (i q : ℕ) - 1] (u ((i q : ℕ) + 1)) = u m := by
        rw [run _ _ fun j hj => ?_]
        · congr 1; omega
        have := sR q
        refine ⟨by omega, fun q' => ?_⟩
        have H : ∀ a b : Fin 3, a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
            (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
        have := sR q'
        rcases H q q' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [← hmv, ← r, symm_iter]
    have k2 : seedK t F.L (.inr (.inl (q, e))) = 2 := rfl
    rw [k2, x]
    exact WU q
  push Not at hmid
  have out : ∀ q : Fin 3, m < (i q : ℕ) ∨ (i q : ℕ) + 2 * t ≤ m := by
    intro q
    have := hstart q
    have := hlast q
    have := hmid q
    omega
  have gapv : ∀ (z : Fin 4) (q : Fin 3), (z : ℕ) < 3 → seedQ t F.L (.inl z) = q → m ≤ (i q : ℕ) →
      (∀ j, m ≤ j → j < (i q : ℕ) → ∀ q', j ≠ (i q' : ℕ) ∧ j ≠ (i q' : ℕ) + 2 * t - 1) →
      ∃ τ : Tag t F.L, (∀ j, QT F t y v F.L ht τ j c' (c' j)) ∧
        (∀ q, (winT F t y v F.L ht τ c' q).g = u (i q)) ∧ (y : ι → ι)^[i 0] x0 = u (i 0) := by
    intro z q hz' hq hle H
    refine gap z ?_
    have k0 : seedK t F.L (.inl z) = 0 := if_pos hz'
    have x : seedX F t y v F.L c' (.inl z) = g q := by
      simp only [seedX, if_pos hz']
      rw [← hmv]; exact fwdfirst q m hle H
    rw [k0, x, hq]
    exact WG q
  have o0 := out 0
  have o1 := out 1
  have o2 := out 2
  by_cases c0 : m < (i 0 : ℕ)
  · refine gapv 0 0 (by decide) rfl c0.le fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  by_cases c1 : m < (i 1 : ℕ)
  · refine gapv 1 1 (by decide) rfl c1.le fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  by_cases c2 : m < (i 2 : ℕ)
  · refine gapv 2 2 (by decide) rfl c2.le fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  refine gap 3 ?_
  have k1 : seedK t F.L (.inl 3) = 1 := rfl
  have q2 : seedQ t F.L (.inl 3) = 2 := rfl
  have x : seedX F t y v F.L c' (.inl 3) = dd 2 := by
    change (y : ι → ι)^[t] (bfirst F y v) = _
    rw [← hmv]
    refine bwdfirst 2 m (by omega) hm.le fun j h1 h2 => gapfree j (F3 _ ?_ ?_ ?_) <;> omega
  rw [k1, q2, x]
  exact WD 2

/-! ## The count -/

def mult (N : ℕ) : Tag t L → ℝ
  | .inr (.inr _) => (N : ℝ)
  | _ => 1

open Classical in
lemma prod_bound (τ : Tag t L) :
    ∏ j, (if special t L τ j then (F.N : ℝ) * F.C₂ else F.C₂) =
      mult t L F.N τ * F.C₂ ^ (6 * t) := by
  have card : Fintype.card (Fin 3 × Fin (2 * t)) = 6 * t := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have none : ∀ τ : Tag t L, (∀ j, ¬ special t L τ j) →
      ∏ j, (if special t L τ j then (F.N : ℝ) * F.C₂ else F.C₂) = F.C₂ ^ (6 * t) := by
    intro τ h
    rw [prod_congr rfl fun j _ => if_neg (h j), prod_const, card_univ, card]
  rcases τ with z | p | p
  · rw [none _ fun j ⟨ρ, e⟩ => (by cases e)]; exact (one_mul _).symm
  · rw [none _ fun j ⟨ρ, e⟩ => (by cases e)]; exact (one_mul _).symm
  · have sp : ∀ j, special t L (.inr (.inr p)) j ↔ j = (p.1, p.2.1) := by
      intro j
      constructor
      · rintro ⟨ρ, e⟩
        have e' := Sum.inr.inj (Sum.inr.inj e)
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        exact Prod.ext e1.symm (Prod.mk.inj e2).1.symm
      · rintro rfl
        exact ⟨p.2.2, rfl⟩
    have : ∀ j, (if special t L (.inr (.inr p)) j then (F.N : ℝ) * F.C₂ else F.C₂) =
        (if j = (p.1, p.2.1) then (F.N : ℝ) else 1) * F.C₂ := by
      intro j
      by_cases h : j = (p.1, p.2.1)
      · rw [if_pos ((sp j).2 h), if_pos h]
      · rw [if_neg (mt (sp j).1 h), if_neg h, one_mul]
    rw [prod_congr rfl fun j _ => this j, prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _),
      prod_const, card_univ, card]
    rfl

include ht in
open Classical in
lemma seg_count (hy : y ∈ F.Om) (hZ : ∀ z ∈ Z, F.en z) (hA : ∀ a ∈ A, F.ex a) (hL : 1 ≤ F.L)
    (Df : Finset (Ds ι κ R t))
    (hD : ∀ d ∈ Df, ∃ h ∈ F.Om, SegValid F R t ht A Z h d ∧ v ∈ segSupp F R t h d ∧
      h * tl F (segCirc R t d) = y) :
    ∑ d ∈ Df, wt F y ((segCirc R t d).map F.rev) ≤
      (R + 1) * (F.C₂ ^ (6 * t) * (4 + 6 * t + 12 * t * F.L * F.N)) := by
  have C0 := F.C₂0
  set rv : Ds ι κ R t → (Fin 3 × Fin (2 * t) → κ) := fun d j => F.rev (d.2.2 j) with hrv
  have ew : ∀ d : Ds ι κ R t, wt F y ((segCirc R t d).map F.rev) = ∏ j, F.K y (rv d j) := by
    intro d
    have : (segCirc R t d).map F.rev = segCirc R t (d.1, d.2.1, rv d) := by
      unfold segCirc; rw [List.map_ofFn]; rfl
    rw [this, wt_segCirc]
  have key : ∀ d ∈ Df, ∃ τ : Tag t F.L, ∃ h ∈ F.Om, SegValid F R t ht A Z h d ∧
      h * tl F (segCirc R t d) = y ∧ (∀ j, QT F t y v F.L ht τ j (rv d) (rv d j)) ∧
      (∀ q, (winT F t y v F.L ht τ (rv d) q).g = (h : ι → ι)^[d.2.1 q] d.1) ∧
      (y : ι → ι)^[d.2.1 0] d.1 = (h : ι → ι)^[d.2.1 0] d.1 := by
    intro d hd
    obtain ⟨h, hh, hv, vm, hz⟩ := hD d hd
    obtain ⟨τ, h1, h2, h3⟩ := classify F A Z R t y v ht hy hh hv hz vm hZ hA hL
    exact ⟨τ, h, hh, hv, hz, h1, h2, h3⟩
  set τ0 : Tag t F.L := .inl 0 with hτ0
  set tg : Ds ι κ R t → Tag t F.L := fun d => if h : d ∈ Df then (key d h).choose else τ0 with htg
  set φ : Ds ι κ R t → (Tag t F.L × Fin (R + 1)) × (Fin 3 × Fin (2 * t) → κ) :=
    fun d => ((tg d, d.2.1 0), rv d) with hφ
  have spec : ∀ d ∈ Df, ∃ h ∈ F.Om, SegValid F R t ht A Z h d ∧
      h * tl F (segCirc R t d) = y ∧ (∀ j, QT F t y v F.L ht (tg d) j (rv d) (rv d j)) ∧
      (∀ q, (winT F t y v F.L ht (tg d) (rv d) q).g = (h : ι → ι)^[d.2.1 q] d.1) ∧
      (y : ι → ι)^[d.2.1 0] d.1 = (h : ι → ι)^[d.2.1 0] d.1 := by
    intro d hd
    have : tg d = (key d hd).choose := dif_pos hd
    rw [this]
    exact (key d hd).choose_spec
  have inj : Set.InjOn φ Df := by
    intro a ha b hb e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    obtain ⟨h1, h3⟩ := Prod.mk.inj h1
    have hc : a.2.2 = b.2.2 := by
      funext j
      have := congrArg F.rev (congrFun h2 j)
      simpa [hrv, F.rev_rev] using this
    obtain ⟨ha1, _, va, za, _, ga, xa⟩ := spec a ha
    obtain ⟨hb1, _, vb, zb, _, gb, xb⟩ := spec b hb
    have hs : ha1 = hb1 := by
      have : segCirc R t a = segCirc R t b := by unfold segCirc; rw [hc]
      refine mul_right_cancel (b := tl F (segCirc R t a)) ?_
      rw [za, this, zb]
    subst hs
    have gq : ∀ q, (ha1 : ι → ι)^[a.2.1 q] a.1 = (ha1 : ι → ι)^[b.2.1 q] b.1 := by
      intro q
      rw [← ga q, ← gb q, h1, h2]
    have x : a.1 = b.1 := by
      have h4 : (y : ι → ι)^[a.2.1 0] a.1 = (y : ι → ι)^[a.2.1 0] b.1 := by
        conv_rhs => rw [h3]
        rw [xa, xb, gq 0]
      exact (y.injective.iterate _) h4
    have i : a.2.1 = b.2.1 := by
      funext q
      have h4 := gq q
      rw [← x] at h4
      have sA : ∀ q : Fin 3, (a.2.1 q : ℕ) + 2 * t ≤ R := va.sepR
      have sB : ∀ q : Fin 3, (b.2.1 q : ℕ) + 2 * t ≤ R := vb.sepR
      have l1 := sA q
      have l2 := sB q
      exact Fin.ext (va.inj _ (by omega) _ (by omega) h4)
    exact Prod.ext x (Prod.ext i hc)
  set G : (Tag t F.L × Fin (R + 1)) × (Fin 3 × Fin (2 * t) → κ) → ℝ := fun p =>
    if ∀ j, QT F t y v F.L ht p.1.1 j p.2 (p.2 j) then ∏ j, F.K y (p.2 j) else 0 with hG
  have G0 : ∀ p, 0 ≤ G p := fun p => by
    simp only [hG]; split_ifs
    · exact prod_nonneg fun _ _ => F.K0 _ _
    · exact le_rfl
  have s1 : ∑ d ∈ Df, wt F y ((segCirc R t d).map F.rev) ≤ ∑ p, G p := by
    have h1 : ∀ d ∈ Df, wt F y ((segCirc R t d).map F.rev) = G (φ d) := by
      intro d hd
      obtain ⟨_, _, _, _, q, _⟩ := spec d hd
      rw [ew]
      exact (if_pos q).symm
    rw [sum_congr rfl h1, ← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => G0 _
  refine s1.trans ?_
  rw [Fintype.sum_prod_type]
  have s2 : ∀ p : Tag t F.L × Fin (R + 1), ∑ c, G (p, c) ≤
      mult t F.L F.N p.1 * F.C₂ ^ (6 * t) := by
    intro p
    refine le_trans (le_of_eq ?_) ((tag_sum F t y v F.L ht hy p.1).trans_eq (prod_bound F t F.L p.1))
    simp only [hG]
    rw [sum_filter]
  refine (sum_le_sum fun p _ => s2 p).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mult, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end

end Combined.Landmarks
