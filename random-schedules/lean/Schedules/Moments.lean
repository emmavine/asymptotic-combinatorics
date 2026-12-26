module

public import Schedules.Lemma2C

/-!
# Lemmas 3 and 4: centred moments of the edge indicators of a uniform matching of the host
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-- Expectation over a uniform perfect matching of `G`. -/
noncomputable def ex (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (f : Perm (Fin N) → ℝ) : ℝ :=
  (∑ σ ∈ pm G univ, f σ) / (pm G univ).card

/-- Centred indicator of the edge `e`. -/
noncomputable def me (j : ℝ) (e : Fin N × Fin N) (σ : Perm (Fin N)) : ℝ := (if σ e.1 = e.2 then 1 else 0) - 1 / j

/-- The edges of `G`, each once. -/
def edges (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : Finset (Fin N × Fin N) :=
  univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- No common vertex. -/
def Apart2 (e f : Fin N × Fin N) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

instance : DecidableRel (Apart2 (N := N)) := fun e f => by unfold Apart2; infer_instance

theorem apart2_symm {e f : Fin N × Fin N} (h : Apart2 e f) : Apart2 f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

def Matched (S : Finset (Fin N × Fin N)) : Prop := ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Apart2 e f

instance (S : Finset (Fin N × Fin N)) : Decidable (Matched S) := by unfold Matched; infer_instance

noncomputable def PrS (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (S : Finset (Fin N × Fin N)) : ℝ :=
  ex G fun σ => if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0

/-- Number of `F`-edges between `a` and `b`. -/
def cross (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (a b : Fin N × Fin N) : ℕ :=
  (if G.Adj b.1 a.1 then 0 else 1) + (if G.Adj b.1 a.2 then 0 else 1) +
    (if G.Adj b.2 a.1 then 0 else 1) + (if G.Adj b.2 a.2 then 0 else 1)

theorem cross_comm (a b : Fin N × Fin N) : cross G a b = cross G b a := by
  unfold cross
  simp only [G.adj_comm a.1, G.adj_comm a.2]
  omega

theorem cross_le (a b : Fin N × Fin N) : cross G a b ≤ 4 := by
  unfold cross; split_ifs <;> omega

/-- The first order coefficient `c(S)`. -/
noncomputable def coef (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (q : ℝ) (S : Finset (Fin N × Fin N)) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S.erase a, ((1 + q) - cross G a b / 2)

theorem two_eF {l : List (Fin N × Fin N)} (nd : l.Nodup) :
    2 * eF G l = ∑ a ∈ l.toFinset, ∑ b ∈ l.toFinset.erase a, cross G a b := by
  induction l with
  | nil => simp [eF]
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
    have hp' : (u, v) ∉ l.toFinset := by simpa using hp
    have m : (l.map fun e => (if G.Adj e.1 u then 0 else 1) + (if G.Adj e.1 v then 0 else 1) +
        (if G.Adj e.2 u then 0 else 1) + (if G.Adj e.2 v then 0 else 1)).sum =
        ∑ b ∈ l.toFinset, cross G (u, v) b := by
      rw [List.sum_toFinset _ nd']; rfl
    have h1 : ∑ b ∈ (insert (u, v) l.toFinset).erase (u, v), cross G (u, v) b =
        ∑ b ∈ l.toFinset, cross G (u, v) b := by rw [erase_insert hp']
    have h2 : ∀ a ∈ l.toFinset, ∑ b ∈ (insert (u, v) l.toFinset).erase a, cross G a b =
        cross G (u, v) a + ∑ b ∈ l.toFinset.erase a, cross G a b := by
      intro a ha
      have ne : (u, v) ≠ a := fun q => hp' (q ▸ ha)
      rw [erase_insert_of_ne ne, sum_insert (fun q => hp' (mem_of_mem_erase q)), cross_comm]
    rw [List.toFinset_cons, sum_insert hp', h1, sum_congr rfl h2, sum_add_distrib, ← ih nd']
    simp only [eF, m]
    omega

theorem isMatchingList_of {l : List (Fin N × Fin N)} (A : Finset (Fin N))
    (h : ∀ e ∈ l, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2) (ap : l.Pairwise Apart2) : IsMatchingList G A l := by
  induction l generalizing A with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, huv⟩ := h (u, v) List.mem_cons_self
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 ap
    refine ⟨hu, mem_filter.2 ⟨hv, huv⟩, ih _ (fun e he => ?_) a2⟩
    obtain ⟨h1, h2, h3⟩ := h e (List.mem_cons_of_mem _ he)
    have q := a1 e he
    refine ⟨mem_sdiff.2 ⟨h1, ?_⟩, mem_sdiff.2 ⟨h2, ?_⟩, h3⟩
    · rw [mem_insert, mem_singleton, not_or]; exact ⟨q.1.symm, q.2.2.1.symm⟩
    · rw [mem_insert, mem_singleton, not_or]; exact ⟨q.2.1.symm, q.2.2.2.symm⟩

theorem PrS_of_not_matched {S : Finset (Fin N × Fin N)} (hS : S ⊆ edges G) (h : ¬Matched S) : PrS G S = 0 := by
  unfold PrS ex
  rw [sum_eq_zero, zero_div]
  intro σ hσ
  rw [if_neg]
  intro all
  refine h fun e he f hf ne => ?_
  have inv := (mem_pm.1 hσ).1
  have oe := (mem_filter.1 (hS he)).2.1
  have of := (mem_filter.1 (hS hf)).2.1
  have se := all e he
  have sf := all f hf
  have se' : σ e.2 = e.1 := by rw [← se, inv]
  have sf' : σ f.2 = f.1 := by rw [← sf, inv]
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact ne (Prod.ext q (by rw [← se, ← sf, q]))
  · have : e.2 = f.1 := by rw [← se, q, sf']
    rw [q, this] at oe
    exact lt_asymm of oe
  · have : e.1 = f.2 := by rw [← se', q, sf]
    rw [q, this] at oe
    exact lt_asymm of oe
  · exact ne (Prod.ext (by rw [← se', ← sf', q]) q)

/-- `j^k Pr(S) = 1 + c(S)/j + ε` for a matching of at most 8 edges. -/
theorem abs_PrS_sub_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {S : Finset (Fin N × Fin N)}
    (hS : S ⊆ edges G) (hm : Matched S) (h8 : S.card ≤ 8) :
    |((N : ℝ) - 1 - t) ^ S.card * PrS G S - 1 - coef G 0 S / ((N : ℝ) - 1 - t)| ≤
        3000000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) ∧
      ∀ R : ℝ, Reg G N t R → 0 ≤ R → R ≤ N →
        |((N : ℝ) - 1 - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / N) S / ((N : ℝ) - 1 - t)| ≤
          3000000 * ((R + 1) / (N : ℝ) ^ 2) := by
  set l := S.toList with hl
  have nd : l.Nodup := nodup_toList S
  have tf : l.toFinset = S := toList_toFinset S
  have len : l.length = S.card := length_toList S
  have ml : IsMatchingList G univ l := by
    refine isMatchingList_of univ (fun e he => ⟨mem_univ _, mem_univ _, ?_⟩) ?_
    · exact (mem_filter.1 (hS (mem_toList.1 he))).2.2
    · refine nd.imp_of_mem fun {a b} ha hb ne => hm a (mem_toList.1 ha) b (mem_toList.1 hb) ne
  have pr : PrS G S = prS G univ l := by
    unfold PrS ex prS pmS
    rw [sum_boole]
    congr 3
    refine filter_congr fun σ _ => ?_
    simp [hl]
  have co : ∀ q : ℝ, (l.length : ℝ) * (l.length - 1) * (1 + q) - eF G l = coef G q S := by
    intro q
    have e2 := two_eF (G := G) nd
    rw [tf] at e2
    have e2' : (2 : ℝ) * eF G l = ∑ a ∈ S, ∑ b ∈ S.erase a, (cross G a b : ℝ) := by exact_mod_cast e2
    have c1 : ∑ a ∈ S, ∑ b ∈ S.erase a, (1 + q) = (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 + q) := by
      have : ∀ a ∈ S, ∑ b ∈ S.erase a, (1 + q) = ((S.card : ℝ) - 1) * (1 + q) := by
        intro a ha
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub (card_pos.2 ⟨a, ha⟩)]
        simp
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    unfold coef
    simp only [sum_sub_distrib]
    rw [c1, len]
    simp only [← sum_div]
    rw [← e2']; ring
  constructor
  · have r := lemma2a h s hev (l := l) (len ▸ h8) ml
    rw [show (l.length : ℝ) * (l.length - 1) = (l.length : ℝ) * (l.length - 1) * (1 + 0) by ring, co 0] at r
    rw [pr, ← len]; exact r
  · intro R hR hR0 hRN
    have r := lemma2b h s hev hR hR0 hRN (l := l) (len ▸ h8) ml
    rw [co] at r
    rw [pr, ← len]; exact r

/-! ## Alternating sums -/

/-- An alternating sum vanishes when the function ignores one element. -/
theorem alt_sum_zero {α : Type*} [DecidableEq α] {H : Finset α} {i : α} (hi : i ∈ H) (f : Finset α → ℝ)
    (hf : ∀ S ⊆ H.erase i, f (insert i S) = f S) : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * f S = 0 := by
  have e : H = insert i (H.erase i) := (insert_erase hi).symm
  have ni : i ∉ H.erase i := notMem_erase i H
  conv_lhs => arg 1; rw [e]
  rw [sum_powerset_insert ni, ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.1 hS
  have niS : i ∉ S := fun q => ni (sub q)
  have c1 : (H \ S).card = (H \ insert i S).card + 1 := by
    have : H \ S = insert i (H \ insert i S) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨a, b⟩
        by_cases q : x = i
        · exact Or.inl q
        · exact Or.inr ⟨a, fun c => c.elim q b⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨hi, niS⟩
        · exact ⟨a, fun c => b (Or.inr c)⟩
    rw [this, card_insert_of_notMem]
    simp
  rw [c1, hf S sub, pow_succ]; ring

theorem prod_me (j : ℝ) (H : Finset (Fin N × Fin N)) (σ : Perm (Fin N)) :
    ∏ e ∈ H, me j e σ = ∑ S ∈ H.powerset, (-(1 / j)) ^ (H \ S).card * if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0 := by
  have e1 : ∀ e : Fin N × Fin N, me j e σ = (if σ e.1 = e.2 then (1 : ℝ) else 0) + -(1 / j) := fun e => by
    unfold me; ring
  simp only [e1, prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const, mul_comm, prod_boole]
  congr

theorem ex_prod_me (j : ℝ) (H : Finset (Fin N × Fin N)) :
    ex G (fun σ => ∏ e ∈ H, me j e σ) = ∑ S ∈ H.powerset, (-(1 / j)) ^ (H \ S).card * PrS G S := by
  unfold PrS ex
  simp only [prod_me]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, mul_div_assoc]

/-- The edges of `H` which share no vertex with the other edges of `H`. -/
def Isolated (H I : Finset (Fin N × Fin N)) : Prop := I ⊆ H ∧ ∀ i ∈ I, ∀ e ∈ H, e ≠ i → Apart2 i e

theorem matched_insert {H I S : Finset (Fin N × Fin N)} (hI : Isolated H I) {i : Fin N × Fin N} (hi : i ∈ I)
    (hS : S ⊆ H.erase i) : Matched (insert i S) ↔ Matched S := by
  constructor
  · exact fun h e he f hf ne => h e (mem_insert_of_mem he) f (mem_insert_of_mem hf) ne
  · intro h e he f hf ne
    rcases mem_insert.1 he with q | q
    · rcases mem_insert.1 hf with r | r
      · exact absurd (q.trans r.symm) ne
      · rw [q]
        exact hI.2 i hi f (mem_of_mem_erase (hS r)) (mem_erase.1 (hS r)).1
    · rcases mem_insert.1 hf with r | r
      · rw [r]
        exact apart2_symm (hI.2 i hi e (mem_of_mem_erase (hS q)) (mem_erase.1 (hS q)).1)
      · exact h e q f r ne

theorem alt_matched {H I : Finset (Fin N × Fin N)} (hI : Isolated H I) (ne : I.Nonempty) :
    ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * (if Matched S then 1 else 0) = 0 := by
  obtain ⟨i, hi⟩ := ne
  exact alt_sum_zero (hI.1 hi) _ fun S hS => if_congr (matched_insert hI hi hS) rfl rfl

theorem alt_coef {H I : Finset (Fin N × Fin N)} (hI : Isolated H I) (h3 : 3 ≤ I.card) (q : ℝ) :
    ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S) = 0 := by
  set w : Fin N × Fin N → Fin N × Fin N → ℝ := fun a b => (1 + q) - cross G a b / 2 with hw
  have e : ∀ S ∈ H.powerset, coef G q S =
      ∑ a ∈ H, ∑ b ∈ H.erase a, if a ∈ S ∧ b ∈ S then w a b else 0 := by
    intro S hS
    have sub := mem_powerset.1 hS
    unfold coef
    rw [← sum_subset sub (fun a _ na => sum_eq_zero fun b _ => if_neg fun q' => na q'.1)]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_subset (erase_subset_erase a sub) (fun b hb nb => if_neg fun q' => nb
      (mem_erase.2 ⟨(mem_erase.1 hb).1, q'.2⟩))]
    exact sum_congr rfl fun b hb => (if_pos ⟨ha, mem_of_mem_erase hb⟩).symm
  have e' : ∀ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S) =
      ∑ a ∈ H, ∑ b ∈ H.erase a, (-1 : ℝ) ^ (H \ S).card *
        ((if Matched S then 1 else 0) * if a ∈ S ∧ b ∈ S then w a b else 0) := by
    intro S hS
    rw [e S hS]
    simp only [mul_sum]
  rw [sum_congr rfl e', sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have : (I \ {a, b}).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff {a, b} I
    have : ({a, b} : Finset (Fin N × Fin N)).card ≤ 2 := card_le_two
    omega
  obtain ⟨i, hi⟩ := this
  obtain ⟨hiI, hiab⟩ := mem_sdiff.1 hi
  rw [mem_insert, mem_singleton, not_or] at hiab
  refine alt_sum_zero (hI.1 hiI) _ fun S hS => ?_
  have m1 : (a ∈ insert i S) ↔ a ∈ S := by rw [mem_insert]; exact or_iff_right (Ne.symm hiab.1)
  have m2 : (b ∈ insert i S) ↔ b ∈ S := by rw [mem_insert]; exact or_iff_right (Ne.symm hiab.2)
  rw [if_congr (matched_insert hI hiI hS) rfl rfl, if_congr (and_congr m1 m2) rfl rfl]

theorem abs_coef_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {S : Finset (Fin N × Fin N)} (h8 : S.card ≤ 8) :
    |coef G q S| ≤ 256 := by
  have each : ∀ a b : Fin N × Fin N, |(1 + q) - cross G a b / 2| ≤ 4 := by
    intro a b
    have c : (cross G a b : ℝ) ≤ 4 := by exact_mod_cast cross_le a b
    have c0 : (0 : ℝ) ≤ cross G a b := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have inner : ∀ a ∈ S, |∑ b ∈ S.erase a, ((1 + q) - (cross G a b : ℝ) / 2)| ≤ 32 := by
    intro a _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4 fun b _ => each a b).trans ?_)
    rw [nsmul_eq_mul]
    have : ((S.erase a).card : ℝ) ≤ 8 := by exact_mod_cast (card_erase_le).trans h8
    linarith
  unfold coef
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 32 inner).trans ?_)
  rw [nsmul_eq_mul]
  have : (S.card : ℝ) ≤ 8 := by exact_mod_cast h8
  linarith

/-! ## Lemma 3, distinct edges -/

theorem j_pow_le (s : Sizes N t) {r : ℕ} (hr : r ≤ 8) :
    1 / ((N : ℝ) - 1 - t) ^ r ≤ 2 / (N : ℝ) ^ r := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ (N : ℝ) - 1 - t := by linarith
  have j0 : (0 : ℝ) < (N : ℝ) - 1 - t := by linarith
  rw [div_le_div_iff₀ (pow_pos j0 r) (pow_pos hN0 r), one_mul]
  have a := pow_le_pow_left₀ (by positivity) jN r
  rw [mul_pow] at a
  have b : (1 : ℝ) / 2 ≤ (998 / 1000) ^ r :=
    le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  have := mul_le_mul_of_nonneg_right b (pow_nonneg hN0.le r)
  linarith

/-- The reduction of the alternating sum to a bound on the terms. -/
private theorem abs_alt_le {H : Finset (Fin N × Fin N)} (h8 : H.card ≤ 8) (f : Finset (Fin N × Fin N) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ S ⊆ H, |f S| ≤ B) :
    |∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * f S| ≤ 256 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun S hS => ?_).trans ?_)
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hf S (mem_powerset.1 hS)
  · rw [nsmul_eq_mul, card_powerset]
    have : (2 : ℝ) ^ H.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hB

theorem abs_ex_prod_me_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {H I : Finset (Fin N × Fin N)}
    (hH : H ⊆ edges G) (h8 : H.card ≤ 8) (hI : Isolated H I) :
    |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ)| ≤ 10000 / (N : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ)| ≤
        10000000 / (N : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, Reg G N t R → 0 ≤ R → R ≤ N →
        |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ)| ≤
          10000000000 * (R + 1) / (N : ℝ) ^ (H.card + 2)) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have small : ∀ S ⊆ H, S.card ≤ 8 := fun S hS => (card_le_card hS).trans h8
  -- `ind S (j^|S| Pr S)`
  set g : Finset (Fin N × Fin N) → ℝ := fun S => j ^ S.card * PrS G S with hg
  have main : ex G (fun σ => ∏ e ∈ H, me j e σ) =
      (1 / j ^ H.card) * ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S := by
    rw [ex_prod_me, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have sub := mem_powerset.1 hS
    have c : (H \ S).card + S.card = H.card := card_sdiff_add_card_eq_card sub
    have jne := j0.ne'
    simp only [hg]
    rw [← c, pow_add, neg_pow (1 / j), div_pow, one_pow]
    field_simp
  have bnd : ∀ B : ℝ, 0 ≤ B → |∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S| ≤ B →
      |ex G (fun σ => ∏ e ∈ H, me j e σ)| ≤ 2 * B / (N : ℝ) ^ H.card := by
    intro B hB hs
    rw [main, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (j_pow_le s h8) hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  -- the decomposition of each term
  have dec : ∀ (q : ℝ), ∀ S ⊆ H, g S = (if Matched S then 1 else 0) + (if Matched S then 1 else 0) * coef G q S / j +
      (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
    intro q S sub
    simp only [hg]
    by_cases m : Matched S
    · simp only [if_pos m]; ring
    · rw [PrS_of_not_matched (sub.trans hH) m]; simp [if_neg m]
  have ca : ∀ S ⊆ H, |coef G 0 S / j| ≤ 260 / N := by
    intro S sub
    rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
    have := mul_le_mul_of_nonneg_right (abs_coef_le (G := G) (q := 0) le_rfl zero_le_one (small S sub)) hN0.le
    linarith
  have eps : ∀ S ⊆ H, |if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0| ≤ 3004 / N := by
    intro S sub
    split_ifs with m
    · refine (abs_PrS_sub_le h s hev (sub.trans hH) m (small S sub)).1.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have := mul_le_mul_of_nonneg_right (show 3000000 * ((t : ℝ) + 1) ≤ 3004 * N by linarith) hN0.le
      nlinarith
    · rw [abs_zero]; positivity
  refine ⟨?_, fun ne => ?_, fun h3 R hR hR0 hRN => ?_⟩
  · have each : ∀ S ⊆ H, |g S| ≤ 2 := by
      intro S sub
      rw [dec 0 S sub]
      have e1 := eps S sub
      have c1 := ca S sub
      have w1 : (260 : ℝ) / N ≤ 1 / 4 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
      have w2 : (3004 : ℝ) / N ≤ 1 / 4 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
      have i1 : |(if Matched S then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have i2 : |(if Matched S then (1 : ℝ) else 0) * coef G 0 S / j| ≤ 1 / 4 := by
        split_ifs
        · rw [one_mul]; exact c1.trans w1
        · rw [zero_mul, zero_div, abs_zero]; norm_num
      refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add i1 i2))
        (e1.trans w2)) (by norm_num))
    have := bnd 512 (by norm_num) ((abs_alt_le h8 g (B := 2) (by norm_num) each).trans (by norm_num))
    refine this.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · have split : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
        ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G 0 S / j +
          (if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0)) := by
      have z := alt_matched hI ne
      rw [← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl fun S hS => ?_) z
      rw [dec 0 S (mem_powerset.1 hS)]; ring
    have each : ∀ S ⊆ H, |(if Matched S then 1 else 0) * coef G 0 S / j +
        (if Matched S then j ^ S.card * PrS G S - 1 - coef G 0 S / j else 0)| ≤ 3264 / N := by
      intro S sub
      have e : (3264 : ℝ) / N = 260 / N + 3004 / N := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ (eps S sub))
      split_ifs
      · rw [one_mul]; exact ca S sub
      · rw [zero_mul, zero_div, abs_zero]; positivity
    have := bnd (256 * (3264 / N)) (by positivity)
      (split ▸ abs_alt_le h8 _ (B := 3264 / N) (by positivity) each)
    refine this.trans ?_
    have e : 2 * (256 * (3264 / (N : ℝ))) / (N : ℝ) ^ H.card = 1671168 / (N : ℝ) ^ (H.card + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · set q := (t : ℝ) / N with hq
    have ne : I.Nonempty := card_pos.1 (by omega)
    have split : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
        ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card *
          (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
      have z1 := alt_matched hI ne
      have z2 := alt_coef (G := G) hI h3 q
      have : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * g S =
          (∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * (if Matched S then 1 else 0)) +
          (∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * ((if Matched S then 1 else 0) * coef G q S)) / j +
          ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card *
            (if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0) := by
        rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun S hS => ?_
        rw [dec q S (mem_powerset.1 hS)]; ring
      rw [this, z1, z2, zero_div, add_zero, zero_add]
    have each : ∀ S ⊆ H, |if Matched S then j ^ S.card * PrS G S - 1 - coef G q S / j else 0| ≤
        3000000 * ((R + 1) / (N : ℝ) ^ 2) := by
      intro S sub
      split_ifs with m
      · exact (abs_PrS_sub_le h s hev (sub.trans hH) m (small S sub)).2 R hR hR0 hRN
      · rw [abs_zero]; positivity
    have := bnd (256 * (3000000 * ((R + 1) / (N : ℝ) ^ 2))) (by positivity)
      (split ▸ abs_alt_le h8 _ (B := 3000000 * ((R + 1) / (N : ℝ) ^ 2)) (by positivity) each)
    refine this.trans ?_
    have e : 2 * (256 * (3000000 * ((R + 1) / (N : ℝ) ^ 2))) / (N : ℝ) ^ H.card =
        1536000000 * (R + 1) / (N : ℝ) ^ (H.card + 2) := by
      rw [pow_add]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (by positivity)

end Schedules
