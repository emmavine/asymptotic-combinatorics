module

public import RuskeySavage.Crossing.Data
public import RuskeySavage.Crossing.Designs
public import RuskeySavage.Crossing.SmallChange

@[expose] public section

/-!
# The crossing proposition: one call of the small-change lemma, and the doubling

`Stage P Z s f W e gp θ`: `W` is a horizontal weight with degrees `bet - f`, `f` being the vertical weight
of the current step.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

structure Stage (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (s : Fin n) (f : V n → ℝ)
    (W : Sym2 (V n) → ℝ) (e gp θ : ℝ) : Prop where
  sym : ∀ x, f (fl s x) = f x
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1 / 8
  cand : ∀ x, f x ≠ 0 → vp Z s x ≠ 0
  weight : IsWeight (cubeHor (some s)) W
  deg : ∀ x, wdeg W x = bet P x - f x
  trans : ∀ u v, W s(u, v) ≤ (n : ℝ) ^ (-e) * wdeg W u
  gap : ∀ j, HasGap (restrictTo W (region (some s) j)) gp
  supp : ∀ d, W d = 0 ↔ hz s Z d = 0
  low : ∀ d, θ * hz s Z d ≤ W d

/-- The active positions. -/
noncomputable def act (P : Finset (Sym2 (V n))) : Finset (V n) := univ.filter fun x => deg P x ≤ 1

lemma mem_act {P : Finset (Sym2 (V n))} {x : V n} : x ∈ act P ↔ deg P x ≤ 1 := by simp [act]

lemma bet_le (P : Finset (Sym2 (V n))) (x : V n) : bet P x ≤ 2 := by
  have : (0 : ℝ) ≤ deg P x := Nat.cast_nonneg _
  unfold bet; linarith

lemma one_le_bet {P : Finset (Sym2 (V n))} {x : V n} (h : deg P x ≤ 1) : 1 ≤ bet P x := by
  have : (deg P x : ℝ) ≤ 1 := by exact_mod_cast h
  unfold bet; linarith

lemma restrict_wdeg_nonneg {W : Sym2 (V n) → ℝ} (h : ∀ e, 0 ≤ W e) (A : Finset (V n)) (v : V n) :
    0 ≤ wdeg (restrictTo W A) v := sum_nonneg fun u _ => by
  rw [restrictTo_mk]; split_ifs <;> [exact h _; exact le_rfl]

section

variable {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

lemma Stage.act_of_ne (c : Ctx a B M F P Z s) {f : V n → ℝ} {W : Sym2 (V n) → ℝ} {e gp θ : ℝ}
    (h : Stage P Z s f W e gp θ) {u v : V n} (hne : W s(u, v) ≠ 0) : u ∈ act P := by
  have h1 : hz s Z s(u, v) ≠ 0 := fun h' => hne ((h.supp _).2 h')
  have h2 : Z s(u, v) ≠ 0 := fun h' => h1 (by unfold hz; rw [h']; split_ifs <;> rfl)
  exact mem_act.2 (c.deg_of_Z h2)

lemma cand_act (c : Ctx a B M F P Z s) {x : V n} (h : vp Z s x ≠ 0) : x ∈ act P :=
  mem_act.2 (c.deg_of_Z h)

/-- **One call of the small-change lemma** that changes the vertical weight only. -/
theorem vertical_call (c : Ctx a B M F P Z s) {e e' Bg C : ℝ} {n₁ : ℕ} {K : ℝ}
    (hcall : ∀ n ≥ n₁, ∀ h : ℝ, 0 < h → h ≤ 1 / (2 * K) → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp e Bg C 2 h o act W Pr I z →
      ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), IsWeight (cubeHor o) W' ∧
        (∀ d, W' d = 0 ↔ W d = 0) ∧ (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧
        (∀ d, |W' d - W d| ≤ K * h * W d) ∧
        (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-e) * wdeg W' u) ∧
        ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
          HasGap (restrictTo W' (region o j)) (c / 3))
    (hn : n₁ ≤ n) {h : ℝ} (h0 : 0 < h) (hK : h ≤ 1 / (2 * K)) (hKh : K * h ≤ 1 / 2)
    {f : V n → ℝ} {W : Sym2 (V n) → ℝ} {gp θ : ℝ} (hSt : Stage P Z s f W e gp θ)
    (hgp : (n : ℝ) ^ (-Bg) ≤ gp) (hgp0 : 0 ≤ gp) (hθ : 0 ≤ θ)
    (hee : 3 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-e'))
    (Pr : FinProd) (hpos : ∀ i x, 0 < Pr.p i x) (f' : V n → Pr.Outcome → ℝ)
    (hsym : ∀ x ω, f' (fl s x) ω = f' x ω) (hnn : ∀ x ω, 0 ≤ f' x ω) (hle : ∀ x ω, f' x ω ≤ 1 / 8)
    (hcand : ∀ x ω, f' x ω ≠ 0 → vp Z s x ≠ 0) (hsmall : ∀ x ω, |f' x ω - f x| ≤ 2 * h)
    (hbal : ∀ ω, ∑ x ∈ region (some s) false, sgn x * (f' x ω - f x) = 0)
    (R : V n → Finset Pr.ι) (hdep : ∀ x, Pr.DependsOn (f' x) (R x))
    (hR : ∀ x, ((R x).card : ℝ) ≤ (n : ℝ) ^ C)
    (hmult : ∀ i, ((univ.filter fun x => i ∈ R x).card : ℝ) ≤ (n : ℝ) ^ C)
    (T : Finset (V n)) (hT : (T.card : ℝ) ≤ (n : ℝ) ^ C) (hmean : ∀ x ∉ T, Pr.expect (f' x) = f x) :
    ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), Stage P Z s (fun x => f' x ω) W' e' (gp / 3) (θ / 2) := by
  classical
  set z : V n → Pr.Outcome → ℝ := fun x ω => f x - f' x ω with hzdef
  have hz0 : ∀ x ∉ act P, ∀ ω, z x ω = 0 ∧ f x = 0 ∧ f' x ω = 0 := by
    intro x hx ω
    have h1 : f x = 0 := by
      by_contra h'; exact hx (cand_act c (hSt.cand x h'))
    have h2 : f' x ω = 0 := by
      by_contra h'; exact hx (cand_act c (hcand x ω h'))
    exact ⟨by simp [hzdef, h1, h2], h1, h2⟩
  have hH : SmallHyp e Bg C 2 h (some s) (act P) W Pr R z := by
    refine
      { pos := hpos, weight := hSt.weight, active := fun u v hne => ?_, deg_low := fun v hv => ?_,
        deg_high := fun v _ => ?_, trans := hSt.trans, gap := fun j => ?_, reads := fun v _ => ?_,
        small := fun ω v _ => ?_, balance := fun ω j => ?_, read_card := fun v _ => hR v,
        read_mult := fun i => ?_, mean := ?_ }
    · exact ⟨hSt.act_of_ne c hne, hSt.act_of_ne c (by rwa [Sym2.eq_swap])⟩
    · rw [hSt.deg]
      have := one_le_bet (mem_act.1 hv)
      have := hSt.le v
      linarith
    · rw [hSt.deg]
      have := bet_le P v
      have := hSt.nonneg v
      linarith
    · exact (hSt.gap j).mono hgp (restrict_wdeg_nonneg hSt.weight.nonneg _)
    · intro ω η he
      simp only [hzdef]
      rw [hdep v ω η he]
    · simp only [hzdef]; rw [abs_sub_comm]; exact hsmall v ω
    · have h1 : ∑ v ∈ act P ∩ region (some s) j, sgn v * z v ω =
          ∑ v ∈ region (some s) j, sgn v * z v ω := by
        refine sum_subset inter_subset_right fun x hx hxn => ?_
        rw [(hz0 x (fun h' => hxn (mem_inter.2 ⟨h', hx⟩)) ω).1, mul_zero]
      rw [h1]
      refine sum_sgn_sym s (f := fun x => z x ω) (fun x => by
        simp only [hzdef]; rw [hSt.sym, hsym]) j ?_
      have h2 : ∀ x, sgn x * z x ω = -(sgn x * (f' x ω - f x)) := fun x => by
        simp only [hzdef]; ring
      rw [sum_congr rfl fun x _ => h2 x, sum_neg_distrib, hbal ω, neg_zero]
    · refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) (hmult i)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · refine le_trans (Nat.cast_le.2 ?_) hT
      have : Nat.card {v // v ∈ act P ∧ Pr.expect (z v) ≠ 0} ≤ Nat.card {v // v ∈ T} := by
        refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩) fun x y hxy => ?_
        · by_contra hxT
          refine x.2.2 ?_
          have h3 : Pr.expect (z x.1) = f x.1 - Pr.expect (f' x.1) := by
            unfold FinProd.expect
            simp only [hzdef, mul_sub, sum_sub_distrib]
            rw [← sum_mul, Pr.sum_weight, one_mul]
          rw [h3, hmean _ hxT, sub_self]
        · exact Subtype.ext (by simpa using hxy)
      simpa using this
  obtain ⟨ω, W', hW', hsupp, hdeg, hclose, htr, hgap⟩ :=
    hcall n hn h h0 hK (some s) (act P) W Pr R z hH
  have hhalf : ∀ d, W d / 2 ≤ W' d := fun d => by
    have h1 := (abs_le.1 (hclose d)).1
    have h2 := mul_le_mul_of_nonneg_right hKh (hSt.weight.nonneg d)
    linarith
  refine ⟨ω, W', fun x => hsym x ω, fun x => hnn x ω, fun x => hle x ω, fun x => hcand x ω, hW', fun x => ?_, fun u v => ?_,
    fun j => hgap j gp hgp0 (hSt.gap j), fun d => (hsupp d).trans (hSt.supp d), fun d => ?_⟩
  · by_cases hx : x ∈ act P
    · rw [hdeg x hx, hSt.deg]; simp only [hzdef]; ring
    · have h1 : wdeg W' x = 0 := sum_eq_zero fun u _ => by
        rw [hsupp]; by_contra h'; exact hx (hSt.act_of_ne c h')
      have h2 : deg P x = 2 := by
        have := c.hS.forest.2.1 x
        rw [mem_act] at hx; omega
      rw [h1, (hz0 x hx ω).2.2]; unfold bet; rw [h2]; norm_num
  · exact (htr u v).trans (mul_le_mul_of_nonneg_right hee (hW'.wdeg_nonneg _))
  · have h1 := hSt.low d
    have h2 := hhalf d
    linarith

end

/-! ## Coins -/

/-- Independent fair coins indexed by the positions. -/
@[reducible] noncomputable def coinP (n : ℕ) : FinProd where
  ι := V n
  Ω := fun _ => Bool
  p := fun _ _ => 1 / 2
  p_nonneg := fun _ _ => by norm_num
  p_sum := fun _ => by simp

lemma coinP_pos (i : (coinP n).ι) (x : (coinP n).Ω i) : 0 < (coinP n).p i x := by
  change (0 : ℝ) < 1 / 2; norm_num

/-- The value of the coin `i`. -/
def cval (ω : (coinP n).Outcome) (i : V n) : Bool := ω i

/-- The outcomes in which the coin `i` is flipped. -/
def flipAt (i : V n) (ω : (coinP n).Outcome) : (coinP n).Outcome :=
  fun k => if k = i then (!cval ω k : Bool) else cval ω k

lemma cval_flip_ne (i k : V n) (ω : (coinP n).Outcome) :
    cval (flipAt i ω) k = if k = i then !cval ω k else cval ω k := rfl

lemma cval_flip (i : V n) (ω : (coinP n).Outcome) : cval (flipAt i ω) i = !cval ω i := by
  rw [cval_flip_ne, if_pos rfl]

lemma flipAt_invol (i : V n) : Function.Involutive (flipAt (n := n) i) := fun ω => by
  funext k
  change cval (flipAt i (flipAt i ω)) k = cval ω k
  rw [cval_flip_ne, cval_flip_ne]
  split_ifs <;> simp

/-- A coin takes each value with probability one half. -/
lemma expect_coin (i : V n) (b : Bool) (A c : ℝ) :
    (coinP n).expect (fun ω => if cval ω i = b then A else c) = (A + c) / 2 := by
  have h1 : (coinP n).expect (fun ω => if cval ω i = b then A else c) =
      (coinP n).expect (fun ω => if cval ω i = b then c else A) := by
    unfold FinProd.expect
    refine Fintype.sum_equiv (Function.Involutive.toPerm _ (flipAt_invol i)) _ _ fun ω => ?_
    refine congrArg₂ (· * ·) rfl ?_
    change (if cval ω i = b then A else c) = (if cval (flipAt i ω) i = b then c else A)
    rw [cval_flip]
    cases cval ω i <;> cases b <;> simp
  have h2 : (coinP n).expect (fun ω => if cval ω i = b then A else c) +
      (coinP n).expect (fun ω => if cval ω i = b then c else A) = A + c := by
    unfold FinProd.expect
    rw [← sum_add_distrib]
    have : ∀ ω : (coinP n).Outcome, (coinP n).weight ω * (if cval ω i = b then A else c) +
        (coinP n).weight ω * (if cval ω i = b then c else A) =
        (coinP n).weight ω * (A + c) := fun ω => by split_ifs <;> ring
    rw [sum_congr rfl fun ω _ => this ω, ← sum_mul, (coinP n).sum_weight, one_mul]
  linarith

/-! ## The doubling -/

/-- The vertical weight `h m`. -/
def vw (h : ℝ) (m : V n → ℕ) (x : V n) : ℝ := h * (m x : ℝ)

/-- The signed count of a region. -/
def scount (s : Fin n) (m : V n → ℕ) : ℤ :=
  ∑ x ∈ region (some s) false, (if IsEvenV x then (1 : ℤ) else -1) * (m x : ℤ)

def isgn (x : V n) : ℤ := if IsEvenV x then 1 else -1

lemma sgn_isgn (x : V n) : sgn x = (isgn x : ℝ) := by unfold sgn isgn; split_ifs <;> norm_num

lemma isgn_or (x : V n) : isgn x = 1 ∨ isgn x = -1 := by unfold isgn; split_ifs <;> simp

/-- The coin design of a doubling: who is taken. -/
def take (s : Fin n) (m : V n → ℕ) (S K : Finset (V n)) (g : V n → V n) (side : V n → Bool)
    (ω : (coinP n).Outcome) (x : V n) : ℕ :=
  if m x = 2 then 1
  else if base s x ∈ S ∧ base s x ∉ K ∧ cval ω (g (base s x)) = side (base s x) then 1 else 0

lemma take_le (s : Fin n) (m : V n → ℕ) (S K : Finset (V n)) (g : V n → V n) (side : V n → Bool)
    (ω : (coinP n).Outcome) (x : V n) : take s m S K g side ω x ≤ 1 := by
  unfold take; split_ifs <;> omega

/-- The positions of one group of the design. -/
lemma card_group_pos {s : Fin n} {S : Finset (V n)} {g : V n → V n} {N : ℕ}
    (hfib : ∀ r, (S.filter fun x => g x = r).card ≤ N) (i : V n) :
    (univ.filter fun x : V n => base s x ∈ S ∧ g (base s x) = i).card ≤ 2 * N := by
  have hsub : (univ.filter fun x : V n => base s x ∈ S ∧ g (base s x) = i) ⊆
      (S.filter fun x => g x = i) ∪ (S.filter fun x => g x = i).image (fl s) := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    have h3 : base s x ∈ S.filter fun x => g x = i := mem_filter.2 ⟨h1, h2⟩
    rcases base_or s x with h | h
    · rw [h] at h3; exact mem_union_left _ h3
    · exact mem_union_right _ (mem_image.2 ⟨_, h3, by rw [h, fl_fl']⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := hfib i
  have := card_image_le (s := S.filter fun x => g x = i) (f := fl s)
  omega

/-- The new vertical weight is balanced, and its mean is the old one away from the deleted elements. -/
lemma take_balance {s : Fin n} {m : V n → ℕ} (hm : ∀ x, m x ≤ 2) {S K : Finset (V n)}
    (hS : S = (region (some s) false).filter fun x => m x = 1) {R : V n → V n → Prop} {g : V n → V n}
    {side : V n → Bool} (hd : Halving S isgn R g side K) (ω : (coinP n).Outcome) :
    2 * ∑ x ∈ region (some s) false, isgn x * (take s m S K g side ω x : ℤ) = scount s m := by
  classical
  have hmemS : ∀ x, x ∈ S ↔ x ∈ region (some s) false ∧ m x = 1 := fun x => by rw [hS, mem_filter]
  have hbase : ∀ x ∈ region (some s) false, base s x = x := fun x hx => base_self (mem_reg.1 hx)
  set T := (region (some s) false).filter fun x => m x = 2 with hT
  -- the two parts of the sum
  have h1 : ∑ x ∈ region (some s) false, isgn x * (take s m S K g side ω x : ℤ) =
      ∑ x ∈ T, isgn x + ∑ x ∈ (S \ K).filter (fun x => cval ω (g x) = side x), isgn x := by
    have e : ∀ x ∈ region (some s) false, isgn x * (take s m S K g side ω x : ℤ) =
        (if x ∈ T then isgn x else 0) +
          (if x ∈ (S \ K).filter (fun x => cval ω (g x) = side x) then isgn x else 0) := by
      intro x hx
      have eT : x ∈ T ↔ m x = 2 := by rw [hT, mem_filter]; simp [hx]
      have eS : x ∈ (S \ K).filter (fun x => cval ω (g x) = side x) ↔
          m x = 1 ∧ x ∉ K ∧ cval ω (g x) = side x := by
        rw [mem_filter, mem_sdiff, hmemS]; simp [hx, and_assoc]
      unfold take
      rw [hbase x hx]
      by_cases h2 : m x = 2
      · rw [if_pos h2, if_pos (eT.2 h2), if_neg (fun h' => by have := (eS.1 h').1; omega)]
        simp
      · rw [if_neg h2, if_neg (fun h' => h2 (eT.1 h'))]
        by_cases h3 : x ∈ (S \ K).filter (fun x => cval ω (g x) = side x)
        · have h4 := eS.1 h3
          rw [if_pos h3, if_pos ⟨(hmemS x).2 ⟨hx, h4.1⟩, h4.2⟩]; simp
        · rw [if_neg h3, if_neg (fun h' => h3 (eS.2 ⟨((hmemS x).1 h'.1).2, h'.2⟩))]; simp
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_mem, sum_ite_mem]
    have s1 : region (some s) false ∩ T = T := inter_eq_right.2 (filter_subset _ _)
    have s2 : region (some s) false ∩ (S \ K).filter (fun x => cval ω (g x) = side x) =
        (S \ K).filter (fun x => cval ω (g x) = side x) := inter_eq_right.2 fun x hx =>
      ((hmemS x).1 (mem_sdiff.1 (mem_filter.1 hx).1).1).1
    rw [s1, s2]
  have h2 : scount s m = 2 * ∑ x ∈ T, isgn x + ∑ x ∈ S, isgn x := by
    have e : ∀ x ∈ region (some s) false, (if IsEvenV x then (1 : ℤ) else -1) * (m x : ℤ) =
        2 * (if m x = 2 then isgn x else 0) + (if m x = 1 then isgn x else 0) := by
      intro x _
      have := hm x
      change isgn x * (m x : ℤ) = _
      interval_cases h : m x <;> simp [mul_comm]
    unfold scount
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter, ← hT, ← hS]
  have h3 : 2 * ∑ x ∈ (S \ K).filter (fun x => cval ω (g x) = side x), isgn x = ∑ x ∈ S \ K, isgn x := by
    have hsplit : ∀ b : V n → Bool, ∑ x ∈ (S \ K).filter (fun x => b (g x) = side x), isgn x =
        ∑ r, ∑ x ∈ (S \ K).filter (fun x => g x = r ∧ side x = b r), isgn x := by
      intro b
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun r _ => sum_congr ?_ fun _ _ => rfl
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h1, h2]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h1⟩
    have hnot : ∑ x ∈ (S \ K).filter (fun x => cval ω (g x) = side x), isgn x =
        ∑ x ∈ (S \ K).filter (fun x => (!cval ω (g x)) = side x), isgn x := by
      rw [hsplit (cval ω), hsplit fun r => !cval ω r]
      refine sum_congr rfl fun r _ => ?_
      cases cval ω r
      · exact (hd.bal r).symm
      · exact hd.bal r
    have htot := sum_filter_add_sum_filter_not (S \ K) (fun x => cval ω (g x) = side x) isgn
    have e : (S \ K).filter (fun x => ¬ cval ω (g x) = side x) =
        (S \ K).filter (fun x => (!cval ω (g x)) = side x) :=
      filter_congr fun x _ => by cases cval ω (g x) <;> cases side x <;> simp
    rw [e, ← hnot] at htot
    linarith
  have h4 : ∑ x ∈ S \ K, isgn x = ∑ x ∈ S, isgn x := by
    have := sum_sdiff (f := isgn) hd.sub
    rw [hd.kbal, add_zero] at this
    exact this
  rw [h1, h2, mul_add, h3, h4]

end Combined.Proofs.Cr
