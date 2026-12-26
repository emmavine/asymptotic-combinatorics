module

public import Spectrum.Small.Local
public import GrayCodes.VanDerWaerden

/-!
# From small excesses to an interval (proposition 4.1): `StepAmplify`

Instead of the bound of van der Waerden for all factorizations, one factor at a time is chosen with many symbols: a `j`-regular
graph has at least `(j / e) ^ n` perfect matchings (van der Waerden), and few of them have at most `j / 6` symbols.
-/

@[expose] public section

namespace Spectrum

open Finset Equiv

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-! ## Steps and intervals -/

/-- The factorization of the graph of `S` from a factorization indexed by `Fin h`. -/
noncomputable def ext (F : Fin n → Perm (Fin n)) (S : Finset (Fin n)) {h : ℕ} (e : {c // c ∈ S} ≃ Fin h)
    (H : Fin h → Perm (Fin n)) : Fin n → Perm (Fin n) := fun c => if hc : c ∈ S then H (e ⟨c, hc⟩) else F c

theorem card_names (S : Finset (Fin n)) {h : ℕ} (e : {c // c ∈ S} ≃ Fin h) (H : Fin h → Perm (Fin n))
    (x y : Fin n) : (S.filter fun c => ext F S e H c x = y).card = mult H x y := by
  unfold mult
  refine card_bij (fun c hc => e ⟨c, (mem_filter.1 hc).1⟩) (fun c hc => ?_) (fun a _ b _ q => ?_) fun i _ => ?_
  · obtain ⟨c1, c2⟩ := mem_filter.1 hc
    simp only [ext, dif_pos c1] at c2
    exact mem_filter.2 ⟨mem_univ _, c2⟩
  · exact congrArg Subtype.val (e.injective q)
  · have c1 := (e.symm i).2
    refine ⟨(e.symm i).1, mem_filter.2 ⟨c1, ?_⟩, e.apply_symm_apply i⟩
    simp only [ext, dif_pos c1, Subtype.coe_eta, Equiv.apply_symm_apply]
    rename_i hi
    exact (mem_filter.1 hi).2

theorem fz_ext (S : Finset (Fin n)) {h : ℕ} (e : {c // c ∈ S} ≃ Fin h) (H : Fin h → Perm (Fin n))
    (m : ∀ x y, mult H x y = (S.filter fun c => F c x = y).card) : Fz F S (ext F S e H) := by
  refine ⟨fun c hc => dif_neg hc, fun x y => ?_⟩
  rw [mult_split (ext F S e H) S, mult_split F S, card_names, m]
  congr 1
  exact congrArg card (filter_congr fun c hc => by simp [ext, mem_compl.1 hc])

theorem exc_ext (Sq : Square J F) (n0 : 0 < n) (S : Finset (Fin n)) {h : ℕ} (e : {c // c ∈ S} ≃ Fin h)
    (H : Fin h → Perm (Fin n)) (fz : Fz F S (ext F S e H)) : exc J (ext F S e H) = ∑ i, (nsym J (H i) - 1) := by
  rw [fz.exc Sq n0, ← sum_coe_sort S]
  refine Fintype.sum_equiv e _ _ fun c => ?_
  simp [ext, c.2]

/-- The lemmas `steps` and `interval`. -/
theorem interval (Sq : Square J F) (n0 : 0 < n) (am : AsratianMirumian) {S T : Finset (Fin n)} (d : Disjoint S T)
    {u v E : ℕ} (uv : ∀ w, u ≤ w → w ≤ v → Realises J F S w) (len : u + 3 * T.card ≤ v + 4) (uv' : u ≤ v)
    (r : Realises J F T E) : ∀ w, u ≤ w → w ≤ v + E → Realises J F (S ∪ T) w := by
  obtain ⟨G, gout, gm, gE⟩ := r
  have fzG : Fz F T G := ⟨gout, gm⟩
  set h := T.card with hh
  set e : {c // c ∈ T} ≃ Fin h := T.equivFin with he
  set H0 : Fin h → Perm (Fin n) := fun i => F (e.symm i).1 with hH0
  set H1 : Fin h → Perm (Fin n) := fun i => G (e.symm i).1 with hH1
  have ext0 : ext F T e H0 = F := by
    funext c
    unfold ext
    split_ifs with hc
    · simp [hH0]
    · rfl
  have ext1 : ext F T e H1 = G := by
    funext c
    unfold ext
    split_ifs with hc
    · simp [hH1]
    · exact (gout c hc).symm
  have m0 : ∀ x y, mult H0 x y = (T.filter fun c => F c x = y).card := by
    intro x y
    rw [← card_names (F := F) T e H0, ext0]
  have m1 : ∀ x y, mult H1 x y = (T.filter fun c => F c x = y).card := by
    intro x y
    rw [← card_names (F := F) T e H1, ext1]
    have a := gm x y
    rw [mult_split G T, mult_split F T] at a
    have b : (Tᶜ.filter fun c => G c x = y) = Tᶜ.filter fun c => F c x = y :=
      filter_congr fun c hc => by rw [gout c (mem_compl.1 hc)]
    rw [b] at a
    omega
  have chain := am n h H0 H1 fun x y => (m0 x y).trans (m1 x y).symm
  -- what is realised along the chain
  set val : (Fin h → Perm (Fin n)) → ℕ := fun H => ∑ i, (nsym J (H i) - 1) with hval
  have range : ∀ H : Fin h → Perm (Fin n), (∀ x y, mult H x y = (T.filter fun c => F c x = y).card) →
      ∀ i, 1 ≤ nsym J (H i) ∧ nsym J (H i) ≤ h := by
    intro H m i
    have fz := fz_ext (F := F) T e H m
    have s := fz.syms Sq (c := (e.symm i).1) (e.symm i).2
    have q : ext F T e H (e.symm i).1 = H i := by
      unfold ext
      rw [dif_pos (e.symm i).2]
      simp
    rw [q] at s
    exact ⟨nsym_pos _ n0, card_le_card s⟩
  have main : ∀ H, Relation.ReflTransGen Step H0 H → (∀ x y, mult H x y = (T.filter fun c => F c x = y).card) ∧
      ∀ w, u ≤ w → w ≤ v + val H → Realises J F (S ∪ T) w := by
    intro H c
    induction c with
    | refl =>
      refine ⟨m0, fun w a b => ?_⟩
      have z : val H0 = 0 := by
        refine sum_eq_zero fun i _ => ?_
        simp [hH0, nsym_eq, syms_F Sq n0]
      rw [z, Nat.add_zero] at b
      exact (uv w a b).mono subset_union_left
    | @tail H H' _ st ih =>
      obtain ⟨mH, rH⟩ := ih
      obtain ⟨same, K, cK, o⟩ := st
      have mH' : ∀ x y, mult H' x y = (T.filter fun c => F c x = y).card := fun x y => (same x y).symm.trans (mH x y)
      refine ⟨mH', fun w a b => ?_⟩
      by_cases q : w ≤ v + val H
      · exact rH w a q
      have fz := fz_ext (F := F) T e H' mH'
      have ex := exc_ext (J := J) Sq n0 T e H' fz
      change exc J (ext F T e H') = val H' at ex
      -- the step changes at most three factors
      have diff : val H' ≤ val H + 3 * (h - 1) := by
        have s : ∑ i ∈ univ \ K, (nsym J (H' i) - 1) = ∑ i ∈ univ \ K, (nsym J (H i) - 1) :=
          sum_congr rfl fun i hi => by rw [o i (mem_sdiff.1 hi).2]
        have a1 := sum_sdiff (f := fun i => nsym J (H' i) - 1) (subset_univ K)
        have a2 := sum_sdiff (f := fun i => nsym J (H i) - 1) (subset_univ K)
        have b1 : ∑ i ∈ K, (nsym J (H' i) - 1) ≤ 3 * (h - 1) := by
          refine (sum_le_card_nsmul K _ (h - 1) fun i _ => ?_).trans ?_
          · have := range H' mH' i
            omega
          · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ cK
        simp only [hval]
        omega
      have r1 : Realises J F T (val H') := fz.realises ex
      have low : u + val H' ≤ w := by omega
      have r2 := uv (w - val H') (by omega) (by omega)
      have := Realises.add Sq n0 d r2 r1
      rwa [show w - val H' + val H' = w by omega] at this
  intro w a b
  have fin := (main H1 chain).2 w a
  have vE : val H1 = E := by
    have fz := fz_ext (F := F) T e H1 m1
    have ex := exc_ext (J := J) Sq n0 T e H1 fz
    rw [ext1, gE] at ex
    exact ex.symm
  rw [vE] at fin
  exact fin b

/-! ## A large excess -/

/-- A regular subgraph of the cells of the symbols of `S` splits into factors with many symbols. -/
theorem many_symbols (Sq : Square J F) (n0 : 0 < n) (S : Finset (Fin n)) (j : ℕ) :
    ∀ (R : Fin n → Fin n → Prop) [DecidableRel R], (∀ x y, R x y → J x y ∈ S) → (∀ x, (univ.filter fun y => R x y).card = j) →
      (∀ y, (univ.filter fun x => R x y).card = j) → ∃ H : Fin j → Perm (Fin n),
        (∀ x y, mult H x y = if R x y then 1 else 0) ∧ ∑ i ∈ range j, (i + 1) / 6 ≤ ∑ i, (nsym J (H i) - 1) := by
  induction j with
  | zero =>
    intro R _ _ row _
    refine ⟨fun i => i.elim0, fun x y => ?_, by simp⟩
    have : ¬R x y := fun h => by
      have := card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, h⟩⟩
      rw [row x] at this
      exact lt_irrefl _ this
    simp [mult, this]
  | succ j ih =>
    intro R _ sub row col
    -- a perfect matching with many symbols
    have pick : ∃ σ : Perm (Fin n), (∀ x, R x (σ x)) ∧ (j + 1) / 6 < nsym J σ := by
      set k := (j + 1) / 6 with hk
      have many : (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ n ≤ (univ.filter fun σ : Perm (Fin n) => ∀ x, R x (σ x)).card := by
        have h := GrayCodes.vdwBound_proved (Fin n) R (j + 1) row col
        rw [Fintype.card_fin] at h
        convert h
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · have pos : 0 < (univ.filter fun σ : Perm (Fin n) => ∀ x, R x (σ x)).card := by
          exact_mod_cast (pow_pos (div_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity) (Real.exp_pos 1)) n).trans_le many
        obtain ⟨σ, hσ⟩ := card_pos.1 pos
        exact ⟨σ, (mem_filter.1 hσ).2, by rw [k0]; exact nsym_pos _ n0⟩
      by_contra no
      push Not at no
      have jn : j + 1 ≤ n := by
        have h := card_le_univ (univ.filter fun y => R ⟨0, n0⟩ y)
        rwa [row, Fintype.card_fin] at h
      have kS : k ≤ S.card := by
        have h : (univ.filter fun y => R ⟨0, n0⟩ y).card ≤ S.card :=
          card_le_card_of_injOn (fun y => J ⟨0, n0⟩ y) (fun y hy => sub _ _ (mem_filter.1 (mem_coe.1 hy)).2)
            (Sq.latin.1 _).injOn
        rw [row] at h
        omega
      have cover : (univ.filter fun σ : Perm (Fin n) => ∀ x, R x (σ x)) ⊆ (S.powersetCard k).biUnion fun K =>
          univ.filter fun σ : Perm (Fin n) => ∀ x, J x (σ x) ∈ K := by
        intro σ hσ
        have good := (mem_filter.1 hσ).2
        have ss : syms J σ ⊆ S := by
          intro a ha
          obtain ⟨x, -, rfl⟩ := mem_image.1 ha
          exact sub _ _ (good x)
        obtain ⟨K, a, b, c⟩ := exists_subsuperset_card_eq ss (no σ good) kS
        exact mem_biUnion.2 ⟨K, mem_powersetCard.2 ⟨b, c⟩,
          mem_filter.2 ⟨mem_univ _, fun x => a (mem_image.2 ⟨x, mem_univ _, rfl⟩)⟩⟩
      have few : ∀ K ∈ S.powersetCard k, (univ.filter fun σ : Perm (Fin n) => ∀ x, J x (σ x) ∈ K).card ≤ k ^ n := by
        intro K hK
        have c := (mem_powersetCard.1 hK).2
        have h : (univ.filter fun σ : Perm (Fin n) => ∀ x, J x (σ x) ∈ K).card ≤
            (Fintype.piFinset fun _ : Fin n => K).card := by
          refine card_le_card_of_injOn (fun σ x => J x (σ x)) (fun σ hσ => ?_) fun a _ b _ q => ?_
          · exact mem_coe.2 (Fintype.mem_piFinset.2 (mem_filter.1 (mem_coe.1 hσ)).2)
          · exact Equiv.ext fun x => Sq.latin.1 x (congrFun q x)
        rwa [Fintype.card_piFinset_const, c] at h
      have total : ((univ.filter fun σ : Perm (Fin n) => ∀ x, R x (σ x))).card ≤ 2 ^ n * k ^ n := by
        refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum few).trans ?_))
        rw [sum_const, card_powersetCard, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_))
        have := card_le_univ S
        rwa [Fintype.card_fin] at this
      -- compare
      have d0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have low := many
      have up : (((univ.filter fun σ : Perm (Fin n) => ∀ x, R x (σ x))).card : ℝ) ≤ (2 * k : ℝ) ^ n := by
        rw [mul_pow]; exact_mod_cast total
      have lt : (2 * k : ℝ) < ((j + 1 : ℕ) : ℝ) / Real.exp 1 := by
        rw [lt_div_iff₀ (Real.exp_pos 1)]
        have e3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have six : (6 : ℝ) * k ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le (j + 1) 6
        have k0' : (0 : ℝ) < k := by exact_mod_cast k0
        have := mul_lt_mul_of_pos_left e3 (show (0 : ℝ) < 2 * k by positivity)
        linarith
      have := pow_lt_pow_left₀ lt (by positivity) (show n ≠ 0 by omega)
      linarith
    obtain ⟨σ, σR, big⟩ := pick
    set R' : Fin n → Fin n → Prop := fun x y => R x y ∧ σ x ≠ y with hR'
    have row' : ∀ x, (univ.filter fun y => R' x y).card = j := by
      intro x
      have e : (univ.filter fun y => R' x y) = (univ.filter fun y => R x y).erase (σ x) := by
        ext y
        simp only [hR', mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩
      rw [e, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, σR x⟩), row]
      rfl
    have col' : ∀ y, (univ.filter fun x => R' x y).card = j := by
      intro y
      have e : (univ.filter fun x => R' x y) = (univ.filter fun x => R x y).erase (σ.symm y) := by
        ext x
        simp only [hR', mem_filter, mem_univ, true_and, mem_erase]
        have q : x = σ.symm y ↔ σ x = y := ⟨fun h => by rw [h, apply_symm_apply], fun h => by rw [← h, symm_apply_apply]⟩
        rw [Ne, Ne, q]
        exact and_comm
      have m : σ.symm y ∈ univ.filter fun x => R x y := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have := σR (σ.symm y)
        rwa [apply_symm_apply] at this
      rw [e, card_erase_of_mem m, col]
      rfl
    obtain ⟨H, mH, sH⟩ := ih R' (fun x y h => sub x y h.1) row' col'
    refine ⟨Fin.cons σ H, fun x y => ?_, ?_⟩
    · have split : mult (Fin.cons σ H : Fin (j + 1) → Perm (Fin n)) x y = (if σ x = y then 1 else 0) + mult H x y := by
        unfold mult
        rw [card_filter, card_filter, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [split, mH]
      by_cases q : σ x = y
      · rw [if_pos q, if_neg (fun h : R' x y => h.2 q), if_pos (q ▸ σR x)]
      · rw [if_neg q, Nat.zero_add]
        exact if_congr ⟨And.left, fun h => ⟨h, q⟩⟩ rfl rfl
    · rw [sum_range_succ, Fin.sum_univ_succ, add_comm]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact Nat.add_le_add (by omega) sH

theorem sum_sixth (h : ℕ) : h * h ≤ 12 * (∑ i ∈ range h, (i + 1) / 6) + 12 * h := by
  have key : ∀ h, h * (h + 1) ≤ 12 * (∑ i ∈ range h, (i + 1) / 6) + 11 * h := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [sum_range_succ]
      have d := Nat.lt_div_mul_add (a := h + 1) (b := 6) (by norm_num)
      have e : (h + 1) * (h + 1 + 1) = h * (h + 1) + 2 * (h + 1) := by ring
      omega
  have := key h
  have e : h * (h + 1) = h * h + h := by ring
  omega

/-- A set of `h` symbols realises an excess of about `h² / 12`. -/
theorem large_excess (Sq : Square J F) (n0 : 0 < n) (S : Finset (Fin n)) :
    ∃ E, Realises J F S E ∧ S.card * S.card ≤ 12 * E + 12 * S.card := by
  set h := S.card with hh
  set e : {c // c ∈ S} ≃ Fin h := S.equivFin with he
  set R : Fin n → Fin n → Prop := fun x y => J x y ∈ S with hR
  have rowc : ∀ x, (univ.filter fun y => R x y).card = h := by
    intro x
    refine card_bij (fun y _ => J x y) (fun y hy => (mem_filter.1 hy).2) (fun a _ b _ q => Sq.latin.1 x q) fun a ha => ?_
    exact ⟨F a x, mem_filter.2 ⟨mem_univ _, show J x (F a x) ∈ S by rwa [Sq.cell]⟩, Sq.cell a x⟩
  have colc : ∀ y, (univ.filter fun x => R x y).card = h := by
    intro y
    refine card_bij (fun x _ => J x y) (fun x hx => (mem_filter.1 hx).2) (fun a _ b _ q => Sq.latin.2 y q) fun a ha => ?_
    have inj : Function.Injective fun x => J x y := Sq.latin.2 y
    obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.1 inj).2 a
    refine ⟨x, mem_filter.2 ⟨mem_univ _, ?_⟩, hx⟩
    change J x y ∈ S
    rw [show J x y = a from hx]; exact ha
  obtain ⟨H, mH, sH⟩ := many_symbols Sq n0 S h R (fun _ _ q => q) rowc colc
  have m : ∀ x y, mult H x y = (S.filter fun c => F c x = y).card := by
    intro x y
    rw [mH]
    have q : (S.filter fun c => F c x = y) = if R x y then {J x y} else ∅ := by
      ext c
      rw [mem_filter]
      split_ifs with r
      · rw [mem_singleton]
        constructor
        · rintro ⟨-, t⟩; rw [← t, Sq.cell]
        · rintro rfl
          exact ⟨r, ((sym_iff Sq x y _).1 rfl).symm⟩
      · simp only [notMem_empty, iff_false, not_and]
        intro cS t
        exact r (show J x y ∈ S by rw [← t, Sq.cell]; exact cS)
    rw [q]
    split_ifs <;> simp
  have fz := fz_ext (F := F) S e H m
  have ex := exc_ext (J := J) Sq n0 S e H fz
  refine ⟨_, fz.realises ex, ?_⟩
  have a := sum_sixth h
  have b := Nat.mul_le_mul_left 12 sH
  omega

/-! ## The proposition -/

/-- Some set inside any three symbols realises at least `2`. -/
theorem two_from_three (Sq : Square J F) (n2 : 2 ≤ n) (T : Finset (Fin n)) (c3 : T.card = 3) :
    ∃ S ⊆ T, ∃ E, 2 ≤ E ∧ Realises J F S E := by
  obtain ⟨t, a, g, ta, tg, ag, rfl⟩ := card_eq_three.1 c3
  have n0 : 0 < n := by omega
  by_cases h1 : Ham F t a
  swap
  · exact ⟨{t, a}, by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto, 2, le_rfl,
      ham_two Sq n0 ta h1⟩
  by_cases h2 : Ham F t g
  swap
  · exact ⟨{t, g}, by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto, 2, le_rfl,
      ham_two Sq n0 tg h2⟩
  by_cases h3 : Ham F a g
  swap
  · exact ⟨{a, g}, by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto, 2, le_rfl,
      ham_two Sq n0 ag h3⟩
  exact ⟨{t, a, g}, Subset.rfl, 6, by norm_num, ham_three Sq n2 ta tg ag h1 h2 h3⟩

theorem stepAmplify : StepAmplify := by
  intro am small
  obtain ⟨M, n₀, small⟩ := small
  refine ⟨max n₀ ((M + 1000) ^ 2), fun n hn J F Sq => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have big : (M + 1000) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have M1000 : M + 1000 ≤ n := (Nat.le_self_pow two_ne_zero _).trans big
  have n0 : 0 < n := by omega
  have n2 : 2 ≤ n := by omega
  set s := Nat.sqrt n with hs
  have s1 : s * s ≤ n := Nat.sqrt_le n
  have s2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have sM : M + 1000 ≤ s := Nat.le_sqrt'.2 big
  obtain ⟨S0, c0, r0⟩ := small n hn0 J F Sq
  -- an interval
  set Int : ℕ → ℕ → Prop := fun k v => ∃ S : Finset (Fin n), S.card ≤ k ∧ Realises J F S 6 ∧
    ∀ w, 8 ≤ w → w ≤ v → Realises J F S w with hInt
  have start : Int M 13 := by
    refine ⟨S0, c0, r0 6 (by simp), fun w a b => r0 w ?_⟩
    simp only [mem_insert, mem_singleton]
    omega
  -- add a set of symbols
  have grow : ∀ k v h, 8 ≤ v → Int k v → k + h ≤ n → 3 * h + 4 ≤ v → ∀ T : Finset (Fin n), T.card = h →
      ∀ S : Finset (Fin n), S.card ≤ k → Disjoint S T → Realises J F S 6 → (∀ w, 8 ≤ w → w ≤ v → Realises J F S w) →
      ∀ T' ⊆ T, ∀ E, Realises J F T' E → Int (k + h) (v + E) := by
    intro k v h v8 _ _ len T cT S cS d six int T' sub E r
    have d' : Disjoint S T' := d.mono_right sub
    refine ⟨S ∪ T', (card_union_le _ _).trans (Nat.add_le_add cS (cT ▸ card_le_card sub)),
      six.mono subset_union_left, interval Sq n0 am d' int ?_ v8 r⟩
    have := card_le_card sub
    omega
  -- choose new symbols
  have fresh : ∀ (S : Finset (Fin n)) (h : ℕ), S.card + h ≤ n → ∃ T : Finset (Fin n), T.card = h ∧ Disjoint S T := by
    intro S h le
    have c : h ≤ Sᶜ.card := by
      rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨T, sub, cT⟩ := exists_subset_card_eq c
    exact ⟨T, cT, disjoint_left.2 fun a ha hT => mem_compl.1 (sub hT) ha⟩
  have triples : ∀ i ≤ 150, Int (M + 3 * i) (13 + 2 * i) := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      have I := ih (by omega)
      obtain ⟨S, cS, six, int⟩ := I
      obtain ⟨T, cT, d⟩ := fresh S 3 (by omega)
      obtain ⟨T', sub, E, E2, r⟩ := two_from_three Sq n2 T cT
      obtain ⟨U, cU, six', int'⟩ := grow (M + 3 * i) (13 + 2 * i) 3 (by omega) ⟨S, cS, six, int⟩ (by omega)
        (by omega) T cT S cS d six int T' sub E r
      exact ⟨U, by omega, six', fun w a b => int' w a (by omega)⟩
  have doubling : ∀ i, 100 * 2 ^ i ≤ 20 * s + 200 → Int (M + 450 + 100 * 2 ^ i) (6 + 300 * 2 ^ i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨S, cS, six, int⟩ := triples 150 le_rfl
      exact ⟨S, by omega, six, fun w a b => int w a (by norm_num at b; omega)⟩
    | succ i ih =>
      intro hi
      have p : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
      have p1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      obtain ⟨S, cS, six, int⟩ := ih (by omega)
      set h := 100 * 2 ^ i with hh
      have hs' : h ≤ 10 * s + 100 := by omega
      have room : M + 450 + h + h ≤ n := by
        have : 100 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
        omega
      obtain ⟨T, cT, d⟩ := fresh S h (by omega)
      obtain ⟨E, r, eb⟩ := large_excess Sq n0 T
      rw [cT] at eb
      have E3 : 3 * h ≤ E := by
        have : 48 * h ≤ h * h := Nat.mul_le_mul_right h (by omega)
        omega
      obtain ⟨U, cU, six', int'⟩ := grow (M + 450 + h) (6 + 300 * 2 ^ i + 1) h (by omega) ⟨S, cS, six, int⟩ room
        (by omega) T cT S cS d six int T Subset.rfl E r
      exact ⟨U, by omega, six', fun w a b => int' w a (by omega)⟩
  -- the last step
  obtain ⟨i, hi, lo⟩ : ∃ i, 100 * 2 ^ i ≤ 20 * s + 200 ∧ 10 * s + 100 ≤ 100 * 2 ^ i := by
    have ex : ∃ i, 10 * s + 100 ≤ 100 * 2 ^ i := by
      refine ⟨s + 1, ?_⟩
      have := (s + 1).lt_two_pow_self
      omega
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h, pow_zero]; omega
    have prev := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    have p : 2 ^ Nat.find ex = 2 * 2 ^ (Nat.find ex - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  obtain ⟨S, cS, six, int⟩ := doubling i hi
  set h := 100 * 2 ^ i with hh
  have room : M + 450 + h + h ≤ n := by
    have : 100 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  obtain ⟨T, cT, d⟩ := fresh S h (by omega)
  obtain ⟨E, r, eb⟩ := large_excess Sq n0 T
  rw [cT] at eb
  have En : 4 * n ≤ E := by
    have a : (10 * s + 100) * (10 * s + 100) ≤ h * h := Nat.mul_le_mul lo lo
    have b : (10 * s + 100) * (10 * s + 100) = 100 * (s * s) + 2000 * s + 10000 := by ring
    have c : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have d' : 12 * h ≤ 240 * s + 2400 := by omega
    omega
  obtain ⟨U, cU, six', int'⟩ := grow (M + 450 + h) (6 + 300 * 2 ^ i + 1) h
    (by have := Nat.one_le_two_pow (n := i); omega) ⟨S, cS, six, int⟩ room
    (by have := Nat.one_le_two_pow (n := i); omega) T cT S cS d six int T Subset.rfl E r
  refine ⟨U, ?_, six', fun w a b => int' w a (by omega)⟩
  have nat : U.card ≤ 50 * s := by omega
  have sr : (s : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have : (U.card : ℝ) ≤ 50 * s := by exact_mod_cast nat
  linarith

end Spectrum
