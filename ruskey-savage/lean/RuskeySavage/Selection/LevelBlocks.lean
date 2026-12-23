module

public import RuskeySavage.Selection.ReadingDanger
public import RuskeySavage.Selection.Flip
public import RuskeySavage.Selection.GlobalLaw

@[expose] public section

/-!
# The positions of all levels: one block per level

For a rooted forest `F` whose edges stay inside the levels `lv : V → Fin R`, the block of level `r` is made of
the reading word of the odd parity followed by the reading word of the even parity written backwards. The two
words are independent given the common selection. `Pi` is the product of the blocks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SForest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The forest of one level -/

/-- `F` with the edges outside `p` removed; `p` is stable along the edges. -/
def SForest.restrict (F : SForest V) (p : V → Prop) [DecidablePred p]
    (hp : ∀ v u, F.par v = some u → (p v ↔ p u)) : SForest V where
  par v := if p v then F.par v else none
  depth := F.depth
  depth_par v u h := by
    split_ifs at h
    exact F.depth_par v u h
  isP := F.isP
  isP_par v u h := by
    split_ifs at h
    exact F.isP_par v u h
  w v := if p v then F.w v else 0
  q v := if p v then F.q v else 0
  w_nonneg v := by
    split_ifs
    exacts [F.w_nonneg v, le_rfl]
  w_le v := by
    split_ifs
    exacts [F.w_le v, zero_le_one]
  q_nonneg v := by
    split_ifs
    exacts [F.q_nonneg v, le_rfl]
  root v h := by
    split_ifs at h ⊢
    exacts [F.root v h, ⟨rfl, rfl⟩]
  ord v h := by
    have kids : univ.filter (fun j => (if p j then F.par j else none) = some v) =
        if p v then univ.filter (fun j => F.par j = some v) else ∅ := by
      ext j
      by_cases c : F.par j = some v
      · by_cases pv : p v
        · simp [c, pv, (hp j v c).2 pv]
        · simp [c, pv, mt (hp j v c).1 pv]
      · split_ifs <;> simp [c]
    have sums : ∑ j ∈ univ.filter (fun j => F.par j = some v), (if p j then F.w j else 0) =
        if p v then ∑ j ∈ univ.filter (fun j => F.par j = some v), F.w j else 0 := by
      split_ifs with pv
      · exact sum_congr rfl fun j hj => if_pos ((hp j v (mem_filter.1 hj).2).2 pv)
      · exact sum_eq_zero fun j hj => if_neg (mt (hp j v (mem_filter.1 hj).2).1 pv)
    rw [kids]
    by_cases pv : p v
    · simp only [if_pos pv] at h sums ⊢
      rw [sums]
      exact F.ord v h
    · simp [pv]
  reg v h := by
    have pv : p v := by
      by_contra c
      rw [if_neg c] at h
      exact lt_irrefl _ h
    have kids : univ.filter (fun j => (if p j then F.par j else none) = some v) =
        univ.filter (fun j => F.par j = some v) := by
      ext j
      by_cases c : F.par j = some v
      · simp [c, (hp j v c).2 pv]
      · simp [c]
    simp only [if_pos pv] at h ⊢
    rw [kids, sum_congr rfl fun j hj => if_pos ((hp j v (mem_filter.1 hj).2).2 pv)]
    exact F.reg v h
  q_le v := by
    split_ifs
    exacts [F.q_le v, le_rfl]
  q_small v h := by
    split_ifs
    exacts [F.q_small v h, by norm_num]

section Restrict

variable (F : SForest V) (p : V → Prop) [DecidablePred p] (hp : ∀ v u, F.par v = some u → (p v ↔ p u))

lemma restrict_par (v : V) : (F.restrict p hp).par v = if p v then F.par v else none := rfl

lemma restrict_q (v : V) : (F.restrict p hp).q v = if p v then F.q v else 0 := rfl

lemma restrict_nonroot : (F.restrict p hp).nonroot = F.nonroot.filter p := by
  ext j
  simp only [mem_nonroot, mem_filter, restrict_par]
  split_ifs with c <;> simp [c]

lemma restrict_pe {j : V} (h : p j) : (F.restrict p hp).pe j = F.pe j := by
  unfold pe
  rw [restrict_par, if_pos h]

lemma restrict_ch (u : V) : (F.restrict p hp).ch u = if p u then F.ch u else ∅ := by
  ext j
  have m : j ∈ (F.restrict p hp).ch u ↔ (if p j then F.par j else none) = some u := by
    simp [ch, restrict_par]
  rw [m]
  by_cases c : F.par j = some u
  · by_cases pu : p u
    · simp [c, pu, (hp j u c).2 pu, F.mem_ch]
    · simp [pu, mt (hp j u c).1 pu]
  · split_ifs <;> simp [c, F.mem_ch]

/-- Outside `p` the decision is trivial. -/
lemma restrict_kern_out {u : V} (pu : ¬ p u) (a : Bool) (S : Finset V) : (F.restrict p hp).kern u a S = 1 := by
  unfold kern
  have e : (F.restrict p hp).ch u = ∅ := by rw [restrict_ch, if_neg pu]
  have : ∀ z : Option V × Bool,
      (∀ j ∈ (F.restrict p hp).ch u, (F.restrict p hp).outv u a z.1 z.2 j = decide (j ∈ S)) := by
    intro z j hj
    rw [e] at hj
    exact absurd hj (notMem_empty _)
  simp only [if_pos (this _)]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, (F.restrict p hp).muCoin_sum, mul_one, (F.restrict p hp).muPick_sum]

lemma restrict_muPick {u : V} (pu : p u) (x : Option V) : (F.restrict p hp).muPick u x = F.muPick u x := by
  have m : (F.restrict p hp).mass u = F.mass u := by
    unfold mass
    rw [restrict_ch, if_pos pu]
    exact sum_congr rfl fun j hj => if_pos ((hp j u (F.mem_ch.1 hj)).2 pu)
  have q : (F.restrict p hp).q u = F.q u := if_pos pu
  have w : (F.restrict p hp).w u = F.w u := if_pos pu
  cases x with
  | none => simp only [muPick, m, q, w]
  | some j =>
    simp only [muPick, m, q, w]
    by_cases c : F.par j = some u
    · have pj := (hp j u c).2 pu
      have e1 : (F.restrict p hp).par j = some u := by rw [restrict_par, if_pos pj]; exact c
      have e2 : (F.restrict p hp).w j = F.w j := if_pos pj
      rw [if_pos e1, if_pos c, e2]
    · have e1 : (F.restrict p hp).par j ≠ some u := by
        rw [restrict_par]; split_ifs
        exacts [c, by simp]
      rw [if_neg e1, if_neg c]

lemma restrict_kern_in {u : V} (pu : p u) (a : Bool) (S : Finset V) :
    (F.restrict p hp).kern u a S = F.kern u a S := by
  unfold kern
  have e : (F.restrict p hp).ch u = F.ch u := by rw [restrict_ch, if_pos pu]
  have q : (F.restrict p hp).q u = F.q u := if_pos pu
  have w : (F.restrict p hp).w u = F.w u := if_pos pu
  have mc : ∀ b, (F.restrict p hp).muCoin u b = F.muCoin u b := fun b => by simp only [muCoin, q, w]
  have o : ∀ x c j, (F.restrict p hp).outv u a x c j = F.outv u a x c j := fun x c j => by
    simp only [outv, q]
  simp only [e, o, mc, restrict_muPick F p hp pu]

end Restrict

/-! ## The setting -/

variable {F : SForest V} {R : ℕ} {lv : V → Fin R}

lemma lv_stable (hlv : ∀ v u, F.par v = some u → lv v = lv u) (r : Fin R) :
    ∀ v u, F.par v = some u → (lv v = r ↔ lv u = r) := fun v u h => by rw [hlv v u h]

/-- The forest of the level `r`. -/
def lf (F : SForest V) (lv : V → Fin R) (hlv : ∀ v u, F.par v = some u → lv v = lv u) (r : Fin R) :
    SForest V := F.restrict (fun v => lv v = r) (lv_stable hlv r)

/-- The forest of the level `r`, read in the other parity. -/
def lfo (F : SForest V) (lv : V → Fin R) (hlv : ∀ v u, F.par v = some u → lv v = lv u)
    (h36 : ∀ v, F.q v ≤ 1 / 36) (r : Fin R) : SForest V :=
  (lf F lv hlv r).flip fun v => by
    change (if lv v = r then F.q v else 0) ≤ _
    split_ifs
    exacts [h36 v, by norm_num]

/-- Everything that fixes the positions. -/
structure Setup (V : Type*) [Fintype V] [DecidableEq V] where
  F : SForest V
  R : ℕ
  lv : V → Fin R
  hlv : ∀ v u, F.par v = some u → lv v = lv u
  h36 : ∀ v, F.q v ≤ 1 / 36
  qb : ℝ
  Ke : ∀ r, CertFam (lf F lv hlv r) qb
  Ko : ∀ r, CertFam (lfo F lv hlv h36 r) qb
  up : List V
  down : List V
  O : F.Orders up down
  m : ℕ
  Δ : ℝ
  Δ0 : 0 ≤ Δ
  Δ1 : Δ ≤ 1

namespace Setup

variable (S : Setup V)

def es : List (Trial V) := trials S.up S.down

/-- The length of one reading word. -/
def H : ℕ := rlen S.es S.m

lemma H_pos : 0 < S.H := Nat.succ_pos _

abbrev Word := Fin S.H → Letter V

lemma Oe (r : Fin S.R) : (lf S.F S.lv S.hlv r).Orders S.up S.down :=
  ⟨S.O.up_all, S.O.down_all, S.O.up_sorted, S.O.down_sorted⟩

lemma Oo (r : Fin S.R) : (lfo S.F S.lv S.hlv S.h36 r).Orders S.up S.down :=
  ⟨S.O.up_all, S.O.down_all, S.O.up_sorted, S.O.down_sorted⟩

noncomputable def Pe (r : Fin S.R) (w : S.Word) : ℝ := rp (S.Ke r) S.es S.m S.Δ w

noncomputable def Po (r : Fin S.R) (w : S.Word) : ℝ := rp (S.Ko r) S.es S.m S.Δ w

lemma Pe_nonneg (r w) : 0 ≤ S.Pe r w := rp_nonneg _ _ _ _ S.Δ0 S.Δ1 _
lemma Po_nonneg (r w) : 0 ≤ S.Po r w := rp_nonneg _ _ _ _ S.Δ0 S.Δ1 _
lemma Pe_sum (r) : ∑ w, S.Pe r w = 1 := rp_sum _ _ _ _
lemma Po_sum (r) : ∑ w, S.Po r w = 1 := rp_sum _ _ _ _

/-- The selection of a word. -/
noncomputable def sl (w : S.Word) : Finset V := fsel S.es S.m w

/-- The law of the selection in level `r`. -/
noncomputable def Wr (r : Fin S.R) (T : Finset V) : ℝ := ∑ a, S.Po r a * (if S.sl a = T then 1 else 0)

lemma po_sel (r : Fin S.R) (h : Finset V → ℝ) :
    ∑ a, S.Po r a * h (S.sl a) =
      ∑ T ∈ (S.F.nonroot.filter fun v => S.lv v = r).powerset,
        (∏ u, (lf S.F S.lv S.hlv r).kern u (decide (u ∈ T)) T) * h T := by
  have := law_sel (S.Ko r) S.m S.Δ (S.Oo r) h
  refine this.trans ?_
  have e : (lfo S.F S.lv S.hlv S.h36 r).nonroot = S.F.nonroot.filter fun v => S.lv v = r :=
    restrict_nonroot S.F (fun v => S.lv v = r) (lv_stable S.hlv r)
  rw [e]
  rfl

lemma pe_sel (r : Fin S.R) (h : Finset V → ℝ) :
    ∑ a, S.Pe r a * h (S.sl a) =
      ∑ T ∈ (S.F.nonroot.filter fun v => S.lv v = r).powerset,
        (∏ u, (lf S.F S.lv S.hlv r).kern u (decide (u ∈ T)) T) * h T := by
  have := law_sel (S.Ke r) S.m S.Δ (S.Oe r) h
  refine this.trans ?_
  have e : (lf S.F S.lv S.hlv r).nonroot = S.F.nonroot.filter fun v => S.lv v = r :=
    restrict_nonroot S.F (fun v => S.lv v = r) (lv_stable S.hlv r)
  rw [e]

lemma pe_Wr (r : Fin S.R) (T : Finset V) : ∑ b, S.Pe r b * (if T = S.sl b then 1 else 0) = S.Wr r T := by
  unfold Wr
  have a := S.pe_sel r fun U => if T = U then 1 else 0
  have b := S.po_sel r fun U => if T = U then 1 else 0
  rw [a, ← b]
  exact sum_congr rfl fun x _ => by simp only [eq_comm]

lemma Po_le_Wr (r : Fin S.R) (a : S.Word) : S.Po r a ≤ S.Wr r (S.sl a) := by
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun a' => S.Po r a' * (if S.sl a' = S.sl a then (1 : ℝ) else 0))
    (fun _ _ => mul_nonneg (S.Po_nonneg _ _) (by split_ifs <;> norm_num)) (mem_univ a))
  simp

lemma Pe_le_Wr (r : Fin S.R) (b : S.Word) : S.Pe r b ≤ S.Wr r (S.sl b) := by
  rw [← S.pe_Wr]
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun b' => S.Pe r b' * (if S.sl b = S.sl b' then (1 : ℝ) else 0))
    (fun _ _ => mul_nonneg (S.Pe_nonneg _ _) (by split_ifs <;> norm_num)) (mem_univ b))
  simp

/-! ## The block law -/

/-- The law of the block of level `r`: the two words are independent given the selection. -/
noncomputable def Pb (r : Fin S.R) (z : S.Word × S.Word) : ℝ :=
  S.Po r z.1 * S.Pe r z.2 * (if S.sl z.1 = S.sl z.2 then 1 else 0) / S.Wr r (S.sl z.1)

lemma Wr_nonneg (r T) : 0 ≤ S.Wr r T :=
  sum_nonneg fun _ _ => mul_nonneg (S.Po_nonneg _ _) (by split_ifs <;> norm_num)

lemma Pb_nonneg (r z) : 0 ≤ S.Pb r z :=
  div_nonneg (mul_nonneg (mul_nonneg (S.Po_nonneg _ _) (S.Pe_nonneg _ _)) (by split_ifs <;> norm_num))
    (S.Wr_nonneg _ _)

lemma Pb_left (r : Fin S.R) (a : S.Word) : ∑ b, S.Pb r (a, b) = S.Po r a := by
  unfold Pb
  dsimp only
  rw [← sum_div]
  simp only [mul_assoc]
  rw [← mul_sum, S.pe_Wr]
  rcases eq_or_ne (S.Po r a) 0 with h | h
  · simp [h]
  · have : 0 < S.Wr r (S.sl a) := lt_of_lt_of_le ((S.Po_nonneg r a).lt_of_ne' h) (S.Po_le_Wr r a)
    field_simp

lemma Pb_right (r : Fin S.R) (b : S.Word) : ∑ a, S.Pb r (a, b) = S.Pe r b := by
  unfold Pb
  dsimp only
  have : ∀ a, S.Po r a * S.Pe r b * (if S.sl a = S.sl b then (1 : ℝ) else 0) / S.Wr r (S.sl a) =
      S.Po r a * (if S.sl a = S.sl b then 1 else 0) * (S.Pe r b / S.Wr r (S.sl b)) := by
    intro a
    split_ifs with c
    · rw [c]; ring
    · simp
  simp only [this]
  rw [← sum_mul]
  change S.Wr r (S.sl b) * _ = _
  rcases eq_or_ne (S.Pe r b) 0 with h | h
  · simp [h]
  · have : 0 < S.Wr r (S.sl b) := lt_of_lt_of_le ((S.Pe_nonneg r b).lt_of_ne' h) (S.Pe_le_Wr r b)
    field_simp

lemma Pb_fst (r : Fin S.R) (f : S.Word → ℝ) : ∑ z, S.Pb r z * f z.1 = ∑ a, S.Po r a * f a := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  change ∑ b, S.Pb r (a, b) * f a = _
  rw [← sum_mul, S.Pb_left]

lemma Pb_snd (r : Fin S.R) (f : S.Word → ℝ) : ∑ z, S.Pb r z * f z.2 = ∑ b, S.Pe r b * f b := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  change ∑ a, S.Pb r (a, b) * f b = _
  rw [← sum_mul, S.Pb_right]

lemma Pb_sum (r : Fin S.R) : ∑ z, S.Pb r z = 1 := by
  have := S.Pb_fst r fun _ => 1
  simpa [S.Po_sum] using this

lemma Pb_pos {r : Fin S.R} {z : S.Word × S.Word} (h : 0 < S.Pb r z) :
    0 < S.Po r z.1 ∧ 0 < S.Pe r z.2 ∧ S.sl z.1 = S.sl z.2 := by
  unfold Pb at h
  refine ⟨(S.Po_nonneg _ _).lt_of_ne' fun c => ?_, (S.Pe_nonneg _ _).lt_of_ne' fun c => ?_, ?_⟩
  · rw [c] at h; simp at h
  · rw [c] at h; simp at h
  · by_contra c
    rw [if_neg c] at h; simp at h

/-! ## Positions -/

abbrev N : ℕ := S.R * (S.H + S.H)

/-- The position `z` of the block `r`: the odd word, then the even word backwards. -/
def pos : Fin S.R × (Fin S.H ⊕ Fin S.H) ≃ Fin S.N :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv)).trans
    finProdFinEquiv

lemma pos_inl (r : Fin S.R) (t : Fin S.H) : (S.pos (r, Sum.inl t)).val = t.val + (S.H + S.H) * r.val := rfl

lemma pos_inr (r : Fin S.R) (t : Fin S.H) :
    (S.pos (r, Sum.inr t)).val = S.H + (S.H - (t.val + 1)) + (S.H + S.H) * r.val := by
  change (finSumFinEquiv (Sum.inr (Fin.rev t) : Fin S.H ⊕ Fin S.H)).val + (S.H + S.H) * r.val = _
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_rev]

def blk (p : Fin S.N) : ℕ := p.val / (S.H + S.H)

lemma blk_pos (r : Fin S.R) (z : Fin S.H ⊕ Fin S.H) : S.blk (S.pos (r, z)) = r.val := by
  have H0 := S.H_pos
  unfold blk
  rcases z with t | t
  · rw [pos_inl, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  · rw [pos_inr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

/-- The two words of the block `r`. -/
def words (ω : Fin S.N → Letter V) (r : Fin S.R) : S.Word × S.Word :=
  (fun t => ω (S.pos (r, Sum.inl t)), fun t => ω (S.pos (r, Sum.inr t)))

def glue (W : Fin S.R → S.Word × S.Word) (p : Fin S.N) : Letter V :=
  Sum.elim (W (S.pos.symm p).1).1 (W (S.pos.symm p).1).2 (S.pos.symm p).2

def wordsEquiv : (Fin S.N → Letter V) ≃ (Fin S.R → S.Word × S.Word) where
  toFun := S.words
  invFun := S.glue
  left_inv ω := by
    funext p
    obtain ⟨⟨r, z⟩, rfl⟩ := S.pos.surjective p
    unfold glue words
    rw [S.pos.symm_apply_apply]
    rcases z with t | t <;> rfl
  right_inv W := by
    funext r
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · change S.glue W (S.pos (r, Sum.inl t)) = _
      unfold glue; rw [S.pos.symm_apply_apply]; rfl
    · change S.glue W (S.pos (r, Sum.inr t)) = _
      unfold glue; rw [S.pos.symm_apply_apply]; rfl

noncomputable def Pi (ω : Fin S.N → Letter V) : ℝ := ∏ r, S.Pb r (S.words ω r)

lemma Pi_nonneg (ω) : 0 ≤ S.Pi ω := prod_nonneg fun _ _ => S.Pb_nonneg _ _

lemma sum_Pi (f : (Fin S.N → Letter V) → ℝ) (g : (Fin S.R → S.Word × S.Word) → ℝ)
    (h : ∀ ω, f ω = g (S.words ω)) :
    ∑ ω, S.Pi ω * f ω = ∑ W, (∏ r, S.Pb r (W r)) * g W :=
  Fintype.sum_equiv S.wordsEquiv _ _ fun ω => by rw [h]; rfl

lemma sum_one_block (r₀ : Fin S.R) (g : S.Word × S.Word → ℝ) :
    ∑ W : Fin S.R → S.Word × S.Word, (∏ r, S.Pb r (W r)) * g (W r₀) = ∑ z, S.Pb r₀ z * g z := by
  have e : ∀ W : Fin S.R → S.Word × S.Word, (∏ r, S.Pb r (W r)) * g (W r₀) =
      ∏ r, S.Pb r (W r) * (if r = r₀ then g (W r) else 1) := by
    intro W
    rw [prod_mul_distrib, prod_ite_eq' univ r₀ (fun r => g (W r)), if_pos (mem_univ _)]
  simp only [e]
  rw [← Fintype.prod_sum fun r z => S.Pb r z * (if r = r₀ then g z else 1),
    Fintype.prod_eq_single r₀ fun r hr => by simp [hr, S.Pb_sum]]
  simp

/-- A function of the block `r`. -/
lemma sum_block (r : Fin S.R) (f : (Fin S.N → Letter V) → ℝ) (g : S.Word × S.Word → ℝ)
    (h : ∀ ω, f ω = g (S.words ω r)) : ∑ ω, S.Pi ω * f ω = ∑ z, S.Pb r z * g z := by
  rw [S.sum_Pi f (fun W => g (W r)) h, S.sum_one_block]

lemma Pi_sum : ∑ ω, S.Pi ω = 1 := by
  have := S.sum_Pi (fun _ => 1) (fun _ => 1) fun _ => rfl
  simp only [mul_one] at this
  rw [this, ← Fintype.prod_sum fun r z => S.Pb r z]
  exact prod_eq_one fun r _ => S.Pb_sum r

/-! ## The marginals used by the local probabilities -/

lemma marg_right (r : Fin S.R) (k : ℕ) (hk : k ≤ S.H) (T : Finset (Fin S.N))
    (hT : ∀ p, p ∈ T ↔ ∃ t : Fin S.H, t.val < k ∧ S.pos (r, Sum.inr t) = p) (ω : Fin S.N → Letter V) :
    marg T S.Pi ω = cpre (rk (S.Ke r) S.es S.m S.Δ) (ru S.m) RS.init (S.words ω r).2 k := by
  classical
  have iff : ∀ σ : Fin S.N → Letter V, (∀ i ∈ T, σ i = ω i) ↔
      ∀ t : Fin S.H, t.val < k → (S.words σ r).2 t = (S.words ω r).2 t := by
    intro σ
    constructor
    · intro h t ht
      exact h _ ((hT _).2 ⟨t, ht, rfl⟩)
    · intro h i hi
      obtain ⟨t, ht, rfl⟩ := (hT i).1 hi
      exact h t ht
  have e1 : marg T S.Pi ω = ∑ σ, S.Pi σ *
      (if ∀ t : Fin S.H, t.val < k → (S.words σ r).2 t = (S.words ω r).2 t then 1 else 0) := by
    unfold marg
    refine sum_congr rfl fun σ _ => ?_
    simp only [iff, mul_ite, mul_one, mul_zero]
  rw [e1, S.sum_block r _ (fun z => if ∀ t : Fin S.H, t.val < k → z.2 t = (S.words ω r).2 t then 1 else 0)
    fun _ => rfl, S.Pb_snd r fun b => if ∀ t : Fin S.H, t.val < k → b t = (S.words ω r).2 t then 1 else 0]
  have := sum_prefix (rk (S.Ke r) S.es S.m S.Δ) (ru S.m) (rk_sum (S.Ke r) S.es S.m S.Δ) RS.init hk
    (S.words ω r).2
  rw [← this]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rfl

lemma marg_left (r : Fin S.R) (k : ℕ) (hk : k ≤ S.H) (T : Finset (Fin S.N))
    (hT : ∀ p, p ∈ T ↔ ∃ t : Fin S.H, t.val < k ∧ S.pos (r, Sum.inl t) = p) (ω : Fin S.N → Letter V) :
    marg T S.Pi ω = cpre (rk (S.Ko r) S.es S.m S.Δ) (ru S.m) RS.init (S.words ω r).1 k := by
  classical
  have iff : ∀ σ : Fin S.N → Letter V, (∀ i ∈ T, σ i = ω i) ↔
      ∀ t : Fin S.H, t.val < k → (S.words σ r).1 t = (S.words ω r).1 t := by
    intro σ
    constructor
    · intro h t ht
      exact h _ ((hT _).2 ⟨t, ht, rfl⟩)
    · intro h i hi
      obtain ⟨t, ht, rfl⟩ := (hT i).1 hi
      exact h t ht
  have e1 : marg T S.Pi ω = ∑ σ, S.Pi σ *
      (if ∀ t : Fin S.H, t.val < k → (S.words σ r).1 t = (S.words ω r).1 t then 1 else 0) := by
    unfold marg
    refine sum_congr rfl fun σ _ => ?_
    simp only [iff, mul_ite, mul_one, mul_zero]
  rw [e1, S.sum_block r _ (fun z => if ∀ t : Fin S.H, t.val < k → z.1 t = (S.words ω r).1 t then 1 else 0)
    fun _ => rfl, S.Pb_fst r fun a => if ∀ t : Fin S.H, t.val < k → a t = (S.words ω r).1 t then 1 else 0]
  have := sum_prefix (rk (S.Ko r) S.es S.m S.Δ) (ru S.m) (rk_sum (S.Ko r) S.es S.m S.Δ) RS.init hk
    (S.words ω r).1
  rw [← this]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rfl

/-! ## The interval data -/

/-- The early positions of a reading word. -/
def Early (t : ℕ) : Prop := t ≠ 0 ∧ (t - 1) % (S.m + 1) < S.m

/-- The data of the interval law, for a given relation of forbidden pairs. -/
noncomputable def D (G : Fin S.N → Fin S.N → (Fin S.N → Letter V) → Finset (Letter V × Letter V)) :
    IData S.N (Letter V) where
  blk := S.blk
  Pi := S.Pi
  isE p := ∃ r t, S.pos (r, Sum.inr t) = p ∧ S.Early t.val
  isO p := ∃ r t, S.pos (r, Sum.inl t) = p ∧ S.Early t.val
  G := G

variable (G : Fin S.N → Fin S.N → (Fin S.N → Letter V) → Finset (Letter V × Letter V))

lemma mono : Monotone S.blk := fun _ _ h => Nat.div_le_div_right h

/-- The positions of the block of `r`, from the position `t` of the even word on. -/
lemma mem_right (r : Fin S.R) (t : Fin S.H) (k : ℕ) (hk : k = t.val ∨ k = t.val + 1) (p : Fin S.N) :
    p ∈ ivl (N := S.N) ((S.pos (r, Sum.inr t)).val + (t.val + 1 - k)) ((S.D G).bEnd (S.pos (r, Sum.inr t))) ↔
      ∃ t' : Fin S.H, t'.val < k ∧ S.pos (r, Sum.inr t') = p := by
  obtain ⟨⟨r', z⟩, rfl⟩ := S.pos.surjective p
  have H0 := S.H_pos
  have tl := t.isLt
  have b : ((S.pos (r', z)).val < (S.D G).bEnd (S.pos (r, Sum.inr t))) ↔ r'.val ≤ r.val := by
    rw [(S.D G).lt_bEnd S.mono]
    change S.blk _ ≤ S.blk _ ↔ _
    rw [S.blk_pos, S.blk_pos]
  have mem : ∀ a, S.pos (r', z) ∈ ivl (N := S.N) a ((S.D G).bEnd (S.pos (r, Sum.inr t))) ↔
      a ≤ (S.pos (r', z)).val ∧ r'.val ≤ r.val := by
    intro a
    simp only [ivl, mem_filter, mem_univ, true_and, b]
  rw [mem]
  have eqv : ∀ t' : Fin S.H, S.pos (r, Sum.inr t') = S.pos (r', z) ↔ r = r' ∧ z = Sum.inr t' := by
    intro t'
    rw [S.pos.apply_eq_iff_eq, Prod.mk.injEq, eq_comm (a := Sum.inr t')]
  simp only [eqv]
  have big : r'.val < r.val → (S.H + S.H) * r'.val + (S.H + S.H) ≤ (S.H + S.H) * r.val := by
    intro c
    have := Nat.mul_le_mul_left (S.H + S.H) (Nat.succ_le_of_lt c)
    rwa [Nat.mul_succ] at this
  rcases z with u | u
  · have ul := u.isLt
    have v := S.pos_inl r' u
    have w := S.pos_inr r t
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with c | c
      · have := big c; omega
      · rw [c] at v; omega
    · rintro ⟨t', -, -, h⟩
      exact absurd h (by simp)
  · have ul := u.isLt
    have v := S.pos_inr r' u
    have w := S.pos_inr r t
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with c | c
      · have := big c; omega
      · have rr : r' = r := Fin.ext c
        subst rr
        exact ⟨u, by omega, rfl, rfl⟩
    · rintro ⟨t', h1, rfl, h2⟩
      rw [Sum.inr.injEq] at h2
      subst h2
      exact ⟨by omega, le_rfl⟩

lemma mem_left (r : Fin S.R) (t : Fin S.H) (k : ℕ) (p : Fin S.N) (hk : k ≤ t.val + 1) :
    p ∈ ivl (N := S.N) ((S.D G).bStart (S.pos (r, Sum.inl t))) ((S.H + S.H) * r.val + k) ↔
      ∃ t' : Fin S.H, t'.val < k ∧ S.pos (r, Sum.inl t') = p := by
  obtain ⟨⟨r', z⟩, rfl⟩ := S.pos.surjective p
  have H0 := S.H_pos
  have tl := t.isLt
  have b : ((S.D G).bStart (S.pos (r, Sum.inl t)) ≤ (S.pos (r', z)).val) ↔ r.val ≤ r'.val := by
    rw [(S.D G).bStart_le S.mono]
    change S.blk _ ≤ S.blk _ ↔ _
    rw [S.blk_pos, S.blk_pos]
  have mem : ∀ a, S.pos (r', z) ∈ ivl (N := S.N) ((S.D G).bStart (S.pos (r, Sum.inl t))) a ↔
      r.val ≤ r'.val ∧ (S.pos (r', z)).val < a := by
    intro a
    simp only [ivl, mem_filter, mem_univ, true_and, b]
  rw [mem]
  have eqv : ∀ t' : Fin S.H, S.pos (r, Sum.inl t') = S.pos (r', z) ↔ r = r' ∧ z = Sum.inl t' := by
    intro t'
    rw [S.pos.apply_eq_iff_eq, Prod.mk.injEq, eq_comm (a := Sum.inl t')]
  simp only [eqv]
  have big : r.val < r'.val → (S.H + S.H) * r.val + (S.H + S.H) ≤ (S.H + S.H) * r'.val := by
    intro c
    have := Nat.mul_le_mul_left (S.H + S.H) (Nat.succ_le_of_lt c)
    rwa [Nat.mul_succ] at this
  have lo : r.val ≤ r'.val → r'.val ≠ r.val → (S.H + S.H) * r.val + (S.H + S.H) ≤ (S.H + S.H) * r'.val :=
    fun a c => big (by omega)
  rcases z with u | u
  · have ul := u.isLt
    have v := S.pos_inl r' u
    constructor
    · rintro ⟨h1, h2⟩
      by_cases c : r'.val = r.val
      · have rr : r' = r := Fin.ext c
        subst rr
        exact ⟨u, by omega, rfl, rfl⟩
      · have := lo h1 c; omega
    · rintro ⟨t', h1, rfl, h2⟩
      rw [Sum.inl.injEq] at h2
      subst h2
      exact ⟨le_rfl, by omega⟩
  · have ul := u.isLt
    have v := S.pos_inr r' u
    constructor
    · rintro ⟨h1, h2⟩
      by_cases c : r'.val = r.val
      · rw [c] at v; omega
      · have := lo h1 c; omega
    · rintro ⟨t', -, -, h⟩
      exact absurd h (by simp)

lemma ratio_le {a k : ℝ} (hk : 0 ≤ k) : a * k / a ≤ k := by
  rcases eq_or_ne a 0 with h | h
  · simp [h, hk]
  · rw [mul_div_cancel_left₀ k h]

/-- The local probability of an even letter is at most its kernel. -/
lemma pR_le (r : Fin S.R) (t : Fin S.H) (ω : Fin S.N → Letter V) (h : Letter V) :
    (S.D G).pR (S.pos (r, Sum.inr t)) (Function.update ω (S.pos (r, Sum.inr t)) h) ≤
      rk (S.Ke r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω r).2 t.val) h := by
  set i := S.pos (r, Sum.inr t) with hi
  set ω' := Function.update ω i h with hω'
  have m1 := S.marg_right r (t.val + 1) t.isLt (ivl i.val ((S.D G).bEnd i)) (fun p => by
    have := S.mem_right G r t (t.val + 1) (Or.inr rfl) p
    simpa [← hi] using this) ω'
  have m0 := S.marg_right r t.val t.isLt.le (ivl (i.val + 1) ((S.D G).bEnd i)) (fun p => by
    have := S.mem_right G r t t.val (Or.inl rfl) p
    simpa [← hi] using this) ω'
  have ag : ∀ u : Fin S.H, u.val < t.val → (S.words ω' r).2 u = (S.words ω r).2 u := by
    intro u hu
    refine Function.update_of_ne (fun c => ?_) _ _
    rw [hi, S.pos.apply_eq_iff_eq] at c
    have := Sum.inr.inj (Prod.mk.inj c).2
    rw [this] at hu
    exact lt_irrefl _ hu
  have at_t : (S.words ω' r).2 t = h := by
    change ω' i = h
    rw [hω', Function.update_self]
  change marg (ivl i.val ((S.D G).bEnd i)) S.Pi ω' / marg (ivl (i.val + 1) ((S.D G).bEnd i)) S.Pi ω' ≤ _
  rw [m1, m0, cpre_succ, at_t, cpre_congr _ _ _ ag, cst_congr (ru S.m) RS.init fun u hu => ag u hu]
  exact ratio_le (rk_nonneg _ _ _ _ S.Δ0 S.Δ1 _ _ _)

/-- The local probability of an odd letter is at most its kernel. -/
lemma pL_le (r : Fin S.R) (t : Fin S.H) (ω : Fin S.N → Letter V) (h : Letter V) :
    (S.D G).pL (S.pos (r, Sum.inl t)) (Function.update ω (S.pos (r, Sum.inl t)) h) ≤
      rk (S.Ko r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω r).1 t.val) h := by
  set j := S.pos (r, Sum.inl t) with hj
  set ω' := Function.update ω j h with hω'
  have v : j.val = (S.H + S.H) * r.val + t.val := by rw [hj, S.pos_inl, add_comm]
  have m1 := S.marg_left r (t.val + 1) t.isLt (ivl ((S.D G).bStart j) (j.val + 1)) (fun p => by
    have := S.mem_left G r t (t.val + 1) p le_rfl
    rw [← hj] at this
    rwa [v, add_assoc]) ω'
  have m0 := S.marg_left r t.val t.isLt.le (ivl ((S.D G).bStart j) j.val) (fun p => by
    have := S.mem_left G r t t.val p (Nat.le_succ _)
    rw [← hj] at this
    rwa [v]) ω'
  have ag : ∀ u : Fin S.H, u.val < t.val → (S.words ω' r).1 u = (S.words ω r).1 u := by
    intro u hu
    refine Function.update_of_ne (fun c => ?_) _ _
    rw [hj, S.pos.apply_eq_iff_eq] at c
    have := Sum.inl.inj (Prod.mk.inj c).2
    rw [this] at hu
    exact lt_irrefl _ hu
  have at_t : (S.words ω' r).1 t = h := by
    change ω' j = h
    rw [hω', Function.update_self]
  change marg (ivl ((S.D G).bStart j) (j.val + 1)) S.Pi ω' / marg (ivl ((S.D G).bStart j) j.val) S.Pi ω' ≤ _
  rw [m1, m0, cpre_succ, at_t, cpre_congr _ _ _ ag, cst_congr (ru S.m) RS.init fun u hu => ag u hu]
  exact ratio_le (rk_nonneg _ _ _ _ S.Δ0 S.Δ1 _ _ _)

/-- A state of positive local mass gives words of positive mass. -/
lemma possible_words {ω : Fin S.N → Letter V} (h : (S.D G).Possible ω) (r : Fin S.R) :
    0 < S.Po r (S.words ω r).1 ∧ 0 < S.Pe r (S.words ω r).2 ∧
      S.sl (S.words ω r).1 = S.sl (S.words ω r).2 := by
  classical
  have := h (S.pos (r, Sum.inl ⟨0, S.H_pos⟩))
  unfold marg at this
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
  split_ifs at hσ with q
  swap
  · exact absurd rfl hσ
  have mem : ∀ z, σ (S.pos (r, z)) = ω (S.pos (r, z)) := by
    intro z
    refine q _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    change S.blk _ = S.blk _
    rw [S.blk_pos, S.blk_pos]
  have e : S.words σ r = S.words ω r := Prod.ext (funext fun t => mem _) (funext fun t => mem _)
  have pos : 0 < S.Pb r (S.words σ r) := by
    refine (S.Pb_nonneg _ _).lt_of_ne' fun c => hσ ?_
    exact prod_eq_zero (mem_univ r) c
  rw [e] at pos
  exact S.Pb_pos pos

/-- The mass of the nonzero letters at an early position is at most `Δ`. -/
lemma rk_early {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) {t : ℕ} (ht : S.Early t) (σ : RS V) :
    ∑ a ∈ univ.erase (0 : Letter V), rk K S.es S.m S.Δ t σ a ≤ S.Δ := by
  have s := rk_sum K S.es S.m S.Δ t σ
  rw [← add_sum_erase univ _ (mem_univ (0 : Letter V))] at s
  have z : 1 - S.Δ ≤ rk K S.es S.m S.Δ t σ 0 := by
    change 1 - S.Δ ≤ rk K S.es S.m S.Δ t σ none
    unfold rk
    rw [if_neg ht.1]
    have := S.Δ0
    split
    · rw [if_pos rfl]; linarith
    · rw [if_pos ht.2]
      split_ifs <;> first
        | (exfalso; simp_all; done)
        | (simp; done)
        | (simp; linarith)
        | linarith
  linarith

lemma sumR_le (i : Fin S.N) (hi : (S.D G).isE i) (ω : Fin S.N → Letter V) :
    ∑ h ∈ univ.erase (0 : Letter V), (S.D G).pR i (Function.update ω i h) ≤ S.Δ := by
  obtain ⟨r, t, rfl, ht⟩ := hi
  exact (sum_le_sum fun h _ => S.pR_le G r t ω h).trans (S.rk_early (S.Ke r) ht _)

lemma sumL_le (j : Fin S.N) (hj : (S.D G).isO j) (ω : Fin S.N → Letter V) :
    ∑ h ∈ univ.erase (0 : Letter V), (S.D G).pL j (Function.update ω j h) ≤ S.Δ := by
  obtain ⟨r, t, rfl, ht⟩ := hj
  exact (sum_le_sum fun h _ => S.pL_le G r t ω h).trans (S.rk_early (S.Ko r) ht _)

/-! ## The dangers -/

/-- The early announcements of `z` occur only in the level of `z`. -/
lemma early_off {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) {z : V} (hz : F'.q z = 0) (t : ℕ) (σ : RS V) :
    early K S.es S.m S.Δ z t σ = 0 := by
  unfold early
  split_ifs with c
  swap
  · rfl
  refine sum_eq_zero fun a _ => ?_
  split_ifs with h
  swap
  · rfl
  have zero : ∀ s e o, o.2 = some z → (K.G σ.c).pE s e o = 0 := by
    intro s e o ho
    unfold pE
    refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans (by simp [Dist.ex])
    rw [if_neg]
    intro c'
    have a : x.2.ann = some z := by rw [← ho, ← c']
    have q := ((K.G σ.c).ann_run z s e x hx a).1
    exact absurd (K.qpos σ.c z q) (by rw [hz]; exact lt_irrefl _)
  rcases a with _ | (o | c')
  · exact absurd h (by simp [annOf])
  swap
  · exact absurd h (by simp [annOf])
  unfold rk
  rw [if_neg c.1]
  split
  · simp
  · simp [zero σ.s _ o h]

/-- The sum of the early probabilities of `z` over all levels, for words of positive mass. -/
lemma danger_all {Fr : Fin S.R → SForest V} (K : ∀ r, CertFam (Fr r) S.qb) (z : V)
    (hq : ∀ r, r ≠ S.lv z → (Fr r).q z = 0) (w : Fin S.R → S.Word)
    (hw : ∀ r, 0 < rp (K r) S.es S.m S.Δ (w r)) (qb0 : 0 ≤ S.qb) :
    ∑ r, ∑ t : Fin S.H, early (K r) S.es S.m S.Δ z t.val (cst (ru S.m) RS.init (w r) t.val) ≤
      S.m * S.Δ * (3 * S.qb) := by
  rw [Fintype.sum_eq_single (S.lv z) fun r hr => sum_eq_zero fun t _ => S.early_off (K r) (hq r hr) _ _]
  exact danger (K _) S.es S.m S.Δ S.Δ0 S.Δ1 qb0 z (hw _)

/-- The term of `dangerR`/`dangerL` at one position is bounded by the early probability of `z`. -/
lemma term_le {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) (z : V) {t : ℕ} (ht : S.Early t) (σ : RS V)
    (p : Letter V → ℝ) (c : Letter V → Prop) [∀ g, Decidable (c g)] (hp : ∀ g, p g ≤ rk K S.es S.m S.Δ t σ g)
    (p0 : ∀ g, 0 ≤ p g) (w : ∀ g, c g → 0 < p g → annOf g = some z) :
    ∑ g, (if c g then p g else 0) ≤ early K S.es S.m S.Δ z t σ := by
  unfold early
  rw [if_pos (show t ≠ 0 ∧ (t - 1) % (S.m + 1) < S.m from ht)]
  refine sum_le_sum fun g _ => ?_
  have nn := rk_nonneg K S.es S.m S.Δ S.Δ0 S.Δ1 t σ g
  by_cases h : c g
  swap
  · rw [if_neg h]; split_ifs
    exacts [nn, le_rfl]
  rw [if_pos h]
  by_cases q : 0 < p g
  · rw [if_pos (w g h q)]; exact hp g
  · exact le_trans (not_lt.1 q) (by split_ifs; exacts [nn, le_rfl])

lemma sum_positions (f : Fin S.N → ℝ) (side : Fin S.H → Fin S.H ⊕ Fin S.H)
    (h : ∀ p, (∀ r t, S.pos (r, side t) ≠ p) → f p = 0) (inj : Function.Injective side) :
    ∑ p, f p = ∑ r, ∑ t, f (S.pos (r, side t)) := by
  rw [← Fintype.sum_prod_type' fun r t => f (S.pos (r, side t))]
  symm
  have i : Function.Injective fun x : Fin S.R × Fin S.H => S.pos (x.1, side x.2) := by
    intro x y e
    have := S.pos.injective e
    exact Prod.ext (Prod.mk.inj this).1 (inj (Prod.mk.inj this).2)
  refine Fintype.sum_of_injective _ i _ _ (fun p hp => h p fun r t c => hp ⟨(r, t), c⟩) fun _ => rfl

end Setup

end Combined.Draw
