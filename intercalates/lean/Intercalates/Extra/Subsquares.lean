module

public import Intercalates.Statement2
public import Intercalates.Containing
public import Intercalates.Assembly.Transfer
public import Intercalates.Process
public import LatinSeq.Theorem

@[expose] public section

/-!
# Theorem C (a theorem of Allsop and Wanless): no proper subsquare of order `≥ 4`

A subsquare of order `m < n` has `m ≤ n / 2`. Four of its rows have the same image `S` of the column set `C`. The four
rows lie in four classes modulo `1000`; by exchangeability these classes may be placed first, among the first `n / 100`
rows, where the uniform law is close to the row by row construction `Q`. Under `Q` one row maps `C` into `S` with
probability at most `(20/19)^m / binom(n, m)`.
-/

namespace Intercalates.Extra

open Finset Equiv Filter
open Intercalates Intercalates.Assembly
open Schedules (Kern)
open scoped Topology

variable {n : ℕ}

/-! ## One row -/

theorem card_cont_insert_mul {G : Fin n → Fin n → Prop} [DecidableRel G] {t : ℕ} (h : IsHost G n t)
    {S : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∉ S) :
    (cont G (insert e S)).card * (n - S.card - 1 - 2 * t) ≤ (cont G S).card := by
  rcases (cont G (insert e S)).eq_empty_or_nonempty with q | q
  · rw [q, card_empty, Nat.zero_mul]; exact Nat.zero_le _
  obtain ⟨sub, mat⟩ := matched_of_cont q
  obtain ⟨m, hc, hs⟩ := (matched_insert_iff he).1 mat
  obtain ⟨ρ, h1, h2⟩ := exists_host (fun a ha => sub (mem_insert_of_mem ha)) m
  have hs' : e.2 ∈ syms (freeC S) ρ := by rw [h2]; exact hs
  have c := card_pmE_mul_le (G := G) (d := t) hc hs' (fun c _ => (h.col c).symm ▸
    card_le_card fun s hs => mem_fC.2 (mem_filter.1 hs).2) (fun s _ => (h.sym s).symm ▸
    card_le_card fun c hc => mem_fS.2 (mem_filter.1 hc).2)
  rw [show pmE G (freeC S) ρ e.1 e.2 = cont G (insert e S) by rw [cont_insert, h1]; rfl, ← h1] at c
  have card := card_freeC m
  rw [Fintype.card_fin] at card
  rwa [show (freeC S).card = n - S.card by omega] at c

theorem card_cont_le {G : Fin n → Fin n → Prop} [DecidableRel G] {t : ℕ} (h : IsHost G n t) (hn : 1000 ≤ n)
    (ht : 100 * t ≤ n) (W : Finset (Fin n × Fin n)) (hW : 2 * W.card ≤ n) :
    ((cont G W).card : ℝ) * ((19 / 20) ^ W.card * (n.descFactorial W.card : ℝ)) ≤ (matchings G).card := by
  induction W using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
    exact_mod_cast card_filter_le (matchings G) _
  | insert e W he ih =>
    rw [card_insert_of_notMem he] at hW ⊢
    refine le_trans ?_ (ih (by omega))
    have c := card_cont_insert_mul h he
    set i := W.card with hi
    have c' : ((cont G (insert e W)).card : ℝ) * ((n - i - 1 - 2 * t : ℕ) : ℝ) ≤ (cont G W).card := by
      exact_mod_cast c
    have big : (19 / 20 : ℝ) * ((n - i : ℕ) : ℝ) ≤ ((n - i - 1 - 2 * t : ℕ) : ℝ) := by
      have q : 19 * (n - i) ≤ 20 * (n - i - 1 - 2 * t) := by omega
      have : (19 : ℝ) * ((n - i : ℕ) : ℝ) ≤ 20 * ((n - i - 1 - 2 * t : ℕ) : ℝ) := by exact_mod_cast q
      linarith
    have F0 : (0 : ℝ) ≤ (19 / 20) ^ i * (n.descFactorial i : ℝ) := by positivity
    have step : ((cont G (insert e W)).card : ℝ) * ((19 / 20) * ((n - i : ℕ) : ℝ)) ≤ (cont G W).card :=
      (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _)).trans c'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right step F0)
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul]; ring

/-- The bound for one row. -/
noncomputable def pv (n v : ℕ) : ℝ := (20 / 19) ^ v / (n.choose v : ℝ)

theorem pv_nonneg (n v : ℕ) : 0 ≤ pv n v := by unfold pv; positivity

theorem ex_maps_le {G : Fin n → Fin n → Prop} [DecidableRel G] {t v : ℕ} (h : IsHost G n t) (hn : 1000 ≤ n)
    (ht : 100 * t ≤ n) (hv : 2 * v ≤ n) {W1 W2 : Finset (Fin n)} (h1 : W1.card = v) (h2 : W2.card = v) :
    ex G (fun σ => if ∀ c ∈ W1, σ c ∈ W2 then 1 else 0) ≤ pv n v := by
  classical
  set F := (matchings G).filter fun σ => ∀ c ∈ W1, σ c ∈ W2 with hF
  set S : (W1 ↪ W2) → Finset (Fin n × Fin n) := fun g => W1.attach.image fun c => (c.1, (g c).1) with hS
  have cardS : ∀ g, (S g).card = v := by
    intro g
    rw [hS]
    simp only
    rw [card_image_of_injective _ (fun a b q => Subtype.ext (congrArg Prod.fst q)), card_attach, h1]
  have sub : F ⊆ (univ : Finset (W1 ↪ W2)).biUnion fun g => cont G (S g) := by
    intro σ hσ
    obtain ⟨m, q⟩ := mem_filter.1 hσ
    refine mem_biUnion.2 ⟨⟨fun c => ⟨σ c.1, q _ c.2⟩, fun a b e => Subtype.ext (σ.injective (congrArg Subtype.val e))⟩,
      mem_univ _, mem_filter.2 ⟨m, fun e he => ?_⟩⟩
    obtain ⟨c, _, rfl⟩ := mem_image.1 he
    rfl
  have emb : Fintype.card (W1 ↪ W2) = v.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, h1, h2, Nat.descFactorial_self]
  set D : ℝ := (19 / 20) ^ v * (n.descFactorial v : ℝ) with hD
  have vn : v ≤ n := by omega
  have D0 : 0 < D := by
    have : 0 < n.descFactorial v := Nat.pos_of_ne_zero fun z => absurd (Nat.descFactorial_eq_zero_iff_lt.1 z) (by omega)
    exact mul_pos (by positivity) (by exact_mod_cast this)
  have total : (F.card : ℝ) * D ≤ v.factorial * (matchings G).card := by
    have a : (F.card : ℝ) ≤ ∑ g : W1 ↪ W2, ((cont G (S g)).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    refine (mul_le_mul_of_nonneg_right a D0.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (g := fun _ => ((matchings G).card : ℝ)) fun g _ => ?_).trans (le_of_eq (by
      rw [sum_const, card_univ, emb, nsmul_eq_mul]))
    have r := card_cont_le h hn ht (S g) (by rw [cardS]; exact hv)
    rwa [cardS, ← hD] at r
  have e : ex G (fun σ => if ∀ c ∈ W1, σ c ∈ W2 then 1 else 0) = (F.card : ℝ) / (matchings G).card := by
    unfold ex; rw [sum_boole]
  have key : pv n v = (v.factorial : ℝ) / D := by
    have c : (n.descFactorial v : ℝ) = v.factorial * n.choose v := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n v
    have ch : (0 : ℝ) < n.choose v := by exact_mod_cast Nat.choose_pos vn
    have f0 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast v.factorial_pos.ne'
    have q : (20 / 19 : ℝ) ^ v * (19 / 20) ^ v = 1 := by rw [← mul_pow]; norm_num
    unfold pv
    rw [div_eq_div_iff ch.ne' D0.ne', hD, c]
    linear_combination ((v.factorial : ℝ) * n.choose v) * q
  rw [e, key]
  rcases Nat.eq_zero_or_pos (matchings G).card with z | z
  · rw [z, Nat.cast_zero, div_zero]; exact div_nonneg (Nat.cast_nonneg _) D0.le
  rw [div_le_div_iff₀ (by exact_mod_cast z) D0]
  exact total

/-! ## Four rows under `Q` -/

/-- Indicator that the rows of `I` present in the history map `W1` into `W2`. -/
def ind (I : Finset ℕ) (W1 W2 : Finset (Fin n)) (h : List (Perm (Fin n))) : ℝ :=
  ∏ i ∈ I.filter (· < h.length), if ∀ c ∈ W1, row h i c ∈ W2 then 1 else 0

theorem ind_nonneg (I : Finset ℕ) (W1 W2 : Finset (Fin n)) (h : List (Perm (Fin n))) : 0 ≤ ind I W1 W2 h :=
  prod_nonneg fun _ _ => by split_ifs <;> norm_num

theorem ind_snoc (I : Finset ℕ) (W1 W2 : Finset (Fin n)) (h : List (Perm (Fin n))) (a : Perm (Fin n)) :
    ind I W1 W2 (h ++ [a]) =
      ind I W1 W2 h * (if h.length ∈ I then (if ∀ c ∈ W1, a c ∈ W2 then 1 else 0) else 1) := by
  have old : ∀ i < h.length, row (h ++ [a]) i = row h i := fun i hi => by
    unfold row; rw [List.getD_append _ _ _ _ hi]
  have new : row (h ++ [a]) h.length = a := by
    unfold row; simp
  unfold ind
  have len : (h ++ [a]).length = h.length + 1 := by simp
  have rest : ∏ i ∈ I.filter (· < h.length), (if ∀ c ∈ W1, row (h ++ [a]) i c ∈ W2 then (1 : ℝ) else 0) =
      ∏ i ∈ I.filter (· < h.length), if ∀ c ∈ W1, row h i c ∈ W2 then 1 else 0 :=
    prod_congr rfl fun i hi => by rw [old i (mem_filter.1 hi).2]
  rw [len]
  by_cases m : h.length ∈ I
  · have e : I.filter (· < h.length + 1) = insert h.length (I.filter (· < h.length)) := by
      ext i
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hi, l⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
        exacts [Or.inr ⟨hi, l⟩, Or.inl l]
      · rintro (rfl | ⟨hi, l⟩)
        exacts [⟨m, Nat.lt_succ_self _⟩, ⟨hi, Nat.lt_succ_of_lt l⟩]
    rw [e, prod_insert (by simp), new, rest, if_pos m, mul_comm]
  · have e : I.filter (· < h.length + 1) = I.filter (· < h.length) := by
      refine filter_congr fun i hi => ⟨fun l => ?_, Nat.lt_succ_of_lt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
      exacts [l, absurd (l ▸ hi) m]
    rw [e, rest, if_neg m, mul_one]

theorem E_ind_le (hn : 1000 ≤ n) {v : ℕ} (hv : 2 * v ≤ n) (I : Finset ℕ) {W1 W2 : Finset (Fin n)} (h1 : W1.card = v)
    (h2 : W2.card = v) : ∀ k, 100 * k ≤ n → (qKern n).E k (ind I W1 W2) [] ≤ pv n v ^ (I.filter (· < k)).card := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Kern.E_zero]
    have e : I.filter (· < 0) = ∅ := filter_false_of_mem fun i _ => Nat.not_lt_zero i
    simp [ind, e]
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    set q : ℝ := if k ∈ I then pv n v else 1 with hq
    have q0 : 0 ≤ q := by rw [hq]; split_ifs <;> [exact pv_nonneg _ _; norm_num]
    have step : (qKern n).E (k + 1) (ind I W1 W2) [] ≤ (qKern n).E k (fun h => q * ind I W1 W2 h) [] := by
      rw [Kern.E_succ']
      refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
      have host := isHost_of_rect rect
      rw [len] at host
      have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
      have m : ∑ a, (qKern n).p h a • ind I W1 W2 (h ++ [a]) =
          (qKern n).mean (fun a => ind I W1 W2 (h ++ [a])) h := rfl
      rw [m, mean_ex ne]
      have e : (fun a => ind I W1 W2 (h ++ [a])) =
          fun a => ind I W1 W2 h * (if k ∈ I then (if ∀ c ∈ W1, a c ∈ W2 then 1 else 0) else 1) := by
        funext a; rw [ind_snoc, len]
      rw [e, ex_const_mul, mul_comm q]
      refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _ _ _)
      rw [hq]
      by_cases kI : k ∈ I
      · simp only [if_pos kI]
        exact ex_maps_le host hn (by omega) hv h1 h2
      · simp only [if_neg kI]
        exact (ex_const ne 1).le
    refine step.trans ?_
    rw [Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left IH q0).trans (le_of_eq ?_)
    rw [hq]
    by_cases kI : k ∈ I
    · have e : I.filter (· < k + 1) = insert k (I.filter (· < k)) := by
        ext i
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hi, l⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
          exacts [Or.inr ⟨hi, l⟩, Or.inl l]
        · rintro (rfl | ⟨hi, l⟩)
          exacts [⟨kI, Nat.lt_succ_self _⟩, ⟨hi, Nat.lt_succ_of_lt l⟩]
      rw [if_pos kI, e, card_insert_of_notMem (by simp), pow_succ']
    · have e : I.filter (· < k + 1) = I.filter (· < k) := by
        refine filter_congr fun i hi => ⟨fun l => ?_, Nat.lt_succ_of_lt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
        exacts [l, absurd (l ▸ hi) kI]
      rw [if_neg kI, e, one_mul]

/-! ## The union bound -/

/-- Four of the first `τ` rows map a set `W1` of size `v` into the same set `W2` of size `v`. -/
def Bad (τ : ℕ) (h : List (Perm (Fin n))) : Prop :=
  ∃ v ∈ Icc 4 (n / 2), ∃ I ∈ (range τ).powersetCard 4, ∃ W1 ∈ (univ : Finset (Fin n)).powersetCard v,
    ∃ W2 ∈ (univ : Finset (Fin n)).powersetCard v, ∀ i ∈ I, ∀ c ∈ W1, row h i c ∈ W2

open scoped Classical in
noncomputable def badInd (τ : ℕ) (h : List (Perm (Fin n))) : ℝ := if Bad τ h then 1 else 0

theorem badInd_le {τ : ℕ} {h : List (Perm (Fin n))} (len : h.length = τ) :
    badInd τ h ≤ ∑ v ∈ Icc 4 (n / 2), ∑ I ∈ (range τ).powersetCard 4, ∑ W1 ∈ (univ : Finset (Fin n)).powersetCard v,
      ∑ W2 ∈ (univ : Finset (Fin n)).powersetCard v, ind I W1 W2 h := by
  have nn : ∀ (v : ℕ) (I : Finset ℕ) (W1 : Finset (Fin n)), 0 ≤ ∑ W2 ∈ (univ : Finset (Fin n)).powersetCard v,
      ind I W1 W2 h := fun _ _ _ => sum_nonneg fun _ _ => ind_nonneg _ _ _ _
  unfold badInd
  split_ifs with b
  swap
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _
  obtain ⟨v, hv, I, hI, W1, h1, W2, h2, q⟩ := b
  have one : ind I W1 W2 h = 1 := by
    refine prod_eq_one fun i hi => ?_
    rw [if_pos (q i (mem_filter.1 hi).1)]
  rw [← one]
  refine le_trans ?_ (single_le_sum (fun v _ => sum_nonneg fun I _ => sum_nonneg fun W1 _ => nn v I W1) hv)
  refine le_trans ?_ (single_le_sum (fun I _ => sum_nonneg fun W1 _ => nn v I W1) hI)
  refine le_trans ?_ (single_le_sum (fun W1 _ => nn v I W1) h1)
  exact single_le_sum (f := fun W2 => ind I W1 W2 h) (fun _ _ => ind_nonneg _ _ _ _) h2

theorem two_pow_le_centralBinom (v : ℕ) : 2 ^ v ≤ Nat.centralBinom v := by
  induction v with
  | zero => simp
  | succ k ih =>
    have e := Nat.succ_mul_centralBinom_succ k
    have : 2 * Nat.centralBinom k ≤ Nat.centralBinom (k + 1) := by
      refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (Nat.succ_pos _)
      rw [e]
      have q : (k + 1) * (2 * Nat.centralBinom k) = 2 * (k + 1) * Nat.centralBinom k := by ring
      rw [q]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans this

theorem choose_four_le {n v : ℕ} (h4 : 4 ≤ v) (hv : v ≤ n / 2) : n.choose 4 ≤ n.choose v := by
  induction v, h4 using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem term_le {n v : ℕ} (hn : 1000 ≤ n) (h4 : 4 ≤ v) (hv : v ≤ n / 2) :
    (n : ℝ) ^ 4 * ((n.choose v : ℝ) * (n.choose v : ℝ) * pv n v ^ 4) ≤ 336 / (n : ℝ) ^ 2 * (7 / 8) ^ v := by
  set C : ℝ := (n.choose v : ℝ) with hC
  set D : ℝ := (n.choose 4 : ℝ) with hD
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have C0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos (show v ≤ n by omega)
  have D48 : (n : ℝ) ^ 4 / 48 ≤ D := by
    have a := Nat.pow_le_choose (α := ℝ) 4 n
    have e : ((n + 1 - 4 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [show n + 1 - 4 = n - 3 by omega, Nat.cast_sub (by omega)]; norm_num
    have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e, f] at a
    refine le_trans ?_ a
    have nr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have b : (99 / 100 : ℝ) * n ≤ (n : ℝ) - 3 := by linarith
    have c := pow_le_pow_left₀ (by positivity) b 4
    rw [mul_pow] at c
    have d := pow_nonneg n0.le 4
    have c' : (1 / 2 : ℝ) * (n : ℝ) ^ 4 ≤ ((n : ℝ) - 3) ^ 4 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ (99 / 100) ^ 4) d).trans c
    linarith
  have D0 : 0 < D := lt_of_lt_of_le (div_pos (pow_pos n0 4) (by norm_num)) D48
  have DC : D ≤ C := by rw [hC, hD]; exact_mod_cast choose_four_le h4 hv
  have twoC : (2 : ℝ) ^ v ≤ C := by
    have a := (two_pow_le_centralBinom v).trans (Nat.choose_le_choose v (show 2 * v ≤ n by omega))
    rw [hC]; exact_mod_cast a
  have sD : (n : ℝ) ^ 2 / 7 ≤ Real.sqrt D := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (show ((n : ℝ) ^ 2 / 7) ^ 2 = (n : ℝ) ^ 4 / 49 by ring)) ?_)
    have := pow_nonneg n0.le 4
    linarith
  have s2 : (141 / 100 : ℝ) ^ v ≤ Real.sqrt (2 ^ v) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) v
  have C2 : (n : ℝ) ^ 6 / 336 * (141 / 100) ^ v ≤ C ^ 2 := by
    have a : D * Real.sqrt D * Real.sqrt (2 ^ v) ≤ C ^ 2 := by
      have h1 : D * Real.sqrt D ≤ C * Real.sqrt C :=
        mul_le_mul DC (Real.sqrt_le_sqrt DC) (Real.sqrt_nonneg _) C0.le
      have h2 : Real.sqrt (2 ^ v) ≤ Real.sqrt C := Real.sqrt_le_sqrt twoC
      refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg C0.le (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
      rw [mul_assoc, Real.mul_self_sqrt C0.le, sq]
    refine le_trans ?_ a
    refine mul_le_mul ?_ s2 (by positivity) (mul_nonneg D0.le (Real.sqrt_nonneg _))
    refine le_trans (le_of_eq (show (n : ℝ) ^ 6 / 336 = (n : ℝ) ^ 4 / 48 * ((n : ℝ) ^ 2 / 7) by ring)) ?_
    exact mul_le_mul D48 sD (by positivity) D0.le
  have lhs : (n : ℝ) ^ 4 * (C * C * pv n v ^ 4) = (n : ℝ) ^ 4 * ((20 / 19) ^ 4) ^ v / C ^ 2 := by
    unfold pv
    rw [← hC, div_pow, ← pow_mul, ← pow_mul, mul_comm v 4]
    field_simp
  rw [lhs, div_le_iff₀ (pow_pos C0 2)]
  have r : ((20 / 19 : ℝ) ^ 4) ^ v ≤ (7 / 8) ^ v * (141 / 100) ^ v := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) v
  have m := mul_le_mul_of_nonneg_left C2 (show 0 ≤ 336 / (n : ℝ) ^ 2 * (7 / 8) ^ v by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left r (pow_nonneg n0.le 4)) (le_trans (le_of_eq ?_) m)
  field_simp

theorem E_badInd_le (hn : 1000 ≤ n) : (qKern n).E (n / 100) (badInd (n / 100)) [] ≤ 2688 / (n : ℝ) ^ 2 := by
  set τ := n / 100 with hτ
  have τn : 100 * τ ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a : (qKern n).E τ (badInd τ) [] ≤ (qKern n).E τ (fun h => ∑ v ∈ Icc 4 (n / 2), ∑ I ∈ (range τ).powersetCard 4,
      ∑ W1 ∈ (univ : Finset (Fin n)).powersetCard v, ∑ W2 ∈ (univ : Finset (Fin n)).powersetCard v,
        ind I W1 W2 h) [] := E_mono_rect (by omega) fun h len _ => badInd_le len
  simp only [Kern.E_sum] at a
  have b : ∀ v ∈ Icc 4 (n / 2), ∑ I ∈ (range τ).powersetCard 4, ∑ W1 ∈ (univ : Finset (Fin n)).powersetCard v,
      ∑ W2 ∈ (univ : Finset (Fin n)).powersetCard v, (qKern n).E τ (ind I W1 W2) [] ≤
      336 / (n : ℝ) ^ 2 * (7 / 8) ^ v := by
    intro v hv
    obtain ⟨v4, vn⟩ := mem_Icc.1 hv
    have each : ∀ I ∈ (range τ).powersetCard 4, ∑ W1 ∈ (univ : Finset (Fin n)).powersetCard v,
        ∑ W2 ∈ (univ : Finset (Fin n)).powersetCard v, (qKern n).E τ (ind I W1 W2) [] ≤
        (n.choose v : ℝ) * (n.choose v : ℝ) * pv n v ^ 4 := by
      intro I hI
      obtain ⟨sub, card⟩ := mem_powersetCard.1 hI
      have c4 : (I.filter (· < τ)).card = 4 := by
        rw [filter_true_of_mem fun i hi => mem_range.1 (sub hi), card]
      refine (sum_le_sum (g := fun _ => (n.choose v : ℝ) * pv n v ^ 4) fun W1 h1 => ?_).trans (le_of_eq ?_)
      · refine (sum_le_sum (g := fun _ => pv n v ^ 4) fun W2 h2 => ?_).trans (le_of_eq ?_)
        · have r := E_ind_le hn (v := v) (by omega) I (mem_powersetCard.1 h1).2 (mem_powersetCard.1 h2).2 τ τn
          rwa [c4] at r
        · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    refine (sum_le_sum each).trans ?_
    rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
    have c : ((τ.choose 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      have q : τ.choose 4 ≤ n ^ 4 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast q
    exact (mul_le_mul_of_nonneg_right c (mul_nonneg (by positivity) (pow_nonneg (pv_nonneg _ _) _))).trans
      (term_le hn v4 vn)
  refine a.trans ((sum_le_sum b).trans ?_)
  rw [← mul_sum]
  have geo : ∑ v ∈ Icc 4 (n / 2), (7 / 8 : ℝ) ^ v ≤ 8 := by
    have s := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 7 / 8 by norm_num) (by norm_num)
    refine (s.sum_le_tsum _ fun _ _ => by positivity).trans (le_of_eq ?_)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine (mul_le_mul_of_nonneg_left geo (by positivity)).trans (le_of_eq ?_)
  ring

/-! ## From a subsquare to four rows -/

/-- A proper subsquare has order at most `n / 2`. -/
theorem order_le_half {F : Fin n → Perm (Fin n)} (hF : LatinSeq.IsLatinSquare F) {m : ℕ} (m0 : 0 < m) (mn : m < n)
    {R C S : Finset (Fin n)} (hR : R.card = m) (hC : C.card = m) (hS : S.card = m) (h : ∀ i ∈ R, ∀ c ∈ C, F i c ∈ S) :
    2 * m ≤ n := by
  obtain ⟨c, hc⟩ := card_pos.1 (show 0 < C.card by omega)
  have inj : ∀ c, Function.Injective fun i => F i c := by
    intro c i k q
    obtain ⟨j, _, u⟩ := hF c (F k c)
    exact (u i q).trans (u k rfl).symm
  obtain ⟨s, hs⟩ : ∃ s, s ∉ R := by
    by_contra no
    push Not at no
    have : R = univ := eq_univ_iff_forall.2 no
    rw [this, card_univ, Fintype.card_fin] at hR
    omega
  have out : ∀ c ∈ C, F s c ∉ S := by
    intro c hc hin
    have im : R.image (fun i => F i c) = S := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_image_of_injective _ (inj c), hR, hS])
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact h i hi c hc
    rw [← im] at hin
    obtain ⟨i, hi, q⟩ := mem_image.1 hin
    exact hs (inj c q ▸ hi)
  have sub : C.image (F s) ⊆ Sᶜ := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    exact mem_compl.2 (out c hc)
  have := card_le_card sub
  rw [card_image_of_injective _ (F s).injective, card_compl, Fintype.card_fin, hC, hS] at this
  omega

/-- The rows whose class modulo `1000` is in `T`. -/
def classes (n : ℕ) (T : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.val % 1000 ∈ T

theorem card_classes {T : Finset ℕ} (hT : T.card = 4) : (classes n T).card ≤ 4 * (n / 1000 + 1) := by
  have sub : (classes n T).image Fin.val ⊆ (T ×ˢ range (n / 1000 + 1)).image fun p => p.1 + 1000 * p.2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine mem_image.2 ⟨(i.val % 1000, i.val / 1000), mem_product.2 ⟨(mem_filter.1 hi).2, mem_range.2 ?_⟩,
      Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_product, hT, card_range] at this

/-- A permutation which puts the rows of `U` first. -/
theorem exists_first (U : Finset (Fin n)) : ∃ ρ : Perm (Fin n), ∀ s ∈ U, (ρ.symm s).val < U.card := by
  classical
  have le : U.card ≤ n := (card_le_univ U).trans (Fintype.card_fin n).le
  set P : Finset (Fin n) := univ.filter fun j => j.val < U.card with hP
  have cP : P.card = U.card := by
    have e : P = univ.map (Fin.castLEEmb le) := by
      ext j
      simp only [hP, mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h
        exact ⟨⟨j.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    rw [e, card_map, card_univ, Fintype.card_fin]
  set g : P ≃ U := equivOfCardEq cP with hg
  set ρ : Perm (Fin n) := g.extendSubtype with hρ
  refine ⟨ρ, fun s hs => ?_⟩
  set j := g.symm ⟨s, hs⟩ with hj
  have e : ρ j.1 = s := by
    rw [hρ, extendSubtype_apply_of_mem g j.1 j.2]
    simp [hj]
  rw [← e, symm_apply_apply]
  exact (mem_filter.1 j.2).2

/-- The fixed permutation attached to `T`. -/
noncomputable def rho (n : ℕ) (T : Finset ℕ) : Perm (Fin n) := (exists_first (classes n T)).choose

theorem cover {F : Fin n → Perm (Fin n)} (hF : LatinSeq.IsLatinSquare F) (hn : 100000 ≤ n)
    (h : ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) :
    ∃ T ∈ (range 1000).powersetCard 4, Bad (n / 100) (rounds (n / 100) (F ∘ rho n T)) := by
  obtain ⟨m, m4, mn, R, C, S, hR, hC, hS, q⟩ := h
  have half := order_le_half hF (by omega) mn hR hC hS q
  obtain ⟨Q, QR, cQ⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
  have res : Q.image (fun i => i.val % 1000) ⊆ range 1000 := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ (by norm_num))
  obtain ⟨T, T1, T2, T3⟩ := exists_subsuperset_card_eq res (show (Q.image fun i => i.val % 1000).card ≤ 4 from
    card_image_le.trans cQ.le) (by rw [card_range]; norm_num)
  refine ⟨T, mem_powersetCard.2 ⟨T2, T3⟩, m, mem_Icc.2 ⟨m4, by omega⟩, ?_⟩
  set ρ := rho n T with hρ
  have small : ∀ s ∈ Q, (ρ.symm s).val < n / 100 := by
    intro s hs
    have m : s ∈ classes n T := mem_filter.2 ⟨mem_univ _, T1 (mem_image_of_mem _ hs)⟩
    have a := (exists_first (classes n T)).choose_spec s m
    have b := card_classes (n := n) T3
    exact lt_of_lt_of_le a (by omega)
  set I := Q.image fun s => (ρ.symm s).val with hI
  have cI : I.card = 4 := by
    rw [hI, card_image_of_injective _ (fun a b q => ρ.symm.injective (Fin.val_injective q)), cQ]
  refine ⟨I, mem_powersetCard.2 ⟨fun x hx => ?_, cI⟩, C, mem_powersetCard.2 ⟨subset_univ _, hC⟩, S,
    mem_powersetCard.2 ⟨subset_univ _, hS⟩, fun i hi c hc => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (small s hs)
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
  have e : row (rounds (n / 100) (F ∘ ρ)) (ρ.symm s).val = F s := by
    unfold row
    rw [getD_rounds (small s hs), ext_of_lt _ (ρ.symm s).isLt]
    simp
  rw [e]
  exact q s (QR hs) c hc

open scoped Classical in
theorem prob_eq_EU (P : (Fin n → Perm (Fin n)) → Prop) :
    prob n P = EU n (fun F => if P F then (1 : ℝ) else 0) := by
  unfold prob EU
  rw [sum_boole, smul_eq_mul, inv_mul_eq_div]

theorem theoremSubsquares : TheoremSubsquares := by
  classical
  set K : ℝ := (((range 1000).powersetCard 4).card : ℝ) with hK
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  unfold TheoremSubsquares
  rw [Metric.tendsto_atTop]
  intro ε ε0
  set δ := ε / (2 * (K + 1)) with hδ
  have δ0 : 0 < δ := div_pos ε0 (by linarith)
  obtain ⟨n₁, tr⟩ := transfer LatinSeq.theoremTVLinear δ0
  have lim : Tendsto (fun n : ℕ => 2688 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 (lim.eventually_lt_const δ0)
  refine ⟨max (max n₁ n₂) 100000, fun n hn => ?_⟩
  have n5 : 100000 ≤ n := le_of_max_le_right hn
  have t := tr n (le_of_max_le_left (le_of_max_le_left hn)) (E := ℝ) (n / 100) (by omega) (badInd (n / 100))
    (fun h => by
      unfold badInd
      split_ifs <;> simp)
  have Q := (E_badInd_le (n := n) (by omega)).trans (h2 n (le_of_max_le_right (le_of_max_le_left hn))).le
  have U : EU n (fun F => badInd (n / 100) (rounds (n / 100) F)) ≤ 2 * δ := by
    have := (abs_le.1 (by simpa [Real.norm_eq_abs] using t)).2
    linarith
  have le : prob n (fun F => ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) ≤ K * (2 * δ) := by
    have pt : ∀ F ∈ latinSquares n, (if ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m then (1 : ℝ) else 0) ≤
        ∑ T ∈ (range 1000).powersetCard 4, badInd (n / 100) (rounds (n / 100) (F ∘ rho n T)) := by
      intro F hF
      have nn : ∀ T : Finset ℕ, 0 ≤ badInd (n / 100) (rounds (n / 100) (F ∘ rho n T)) := fun T => by
        unfold badInd; split_ifs <;> norm_num
      split_ifs with h
      swap
      · exact sum_nonneg fun T _ => nn T
      obtain ⟨T, hT, b⟩ := cover (mem_latinSquares.1 hF) n5 h
      refine le_trans (le_of_eq ?_) (single_le_sum (fun T _ => nn T) hT)
      unfold badInd
      rw [if_pos b]
    have sum : prob n (fun F => ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) ≤
        ∑ T ∈ (range 1000).powersetCard 4, EU n (fun F => badInd (n / 100) (rounds (n / 100) (F ∘ rho n T))) := by
      rw [prob_eq_EU]
      unfold EU
      rw [← smul_sum, sum_comm, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum pt) (inv_nonneg.2 (Nat.cast_nonneg _))
    refine sum.trans ?_
    rw [hK, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun T _ => ?_
    rw [EU_comp_perm (rho n T) (fun F => badInd (n / 100) (rounds (n / 100) F))]
    exact U
  have p0 : 0 ≤ prob n (fun F => ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg p0]
  have e : (K + 1) * (2 * δ) = ε := by
    rw [hδ]; field_simp
  nlinarith only [le, e, δ0, K0]

end Intercalates.Extra
