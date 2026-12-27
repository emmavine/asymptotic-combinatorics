module

public import OneFactorizations.Inclusion.Step
public import OneFactorizations.Inclusion.Tail

@[expose] public section

/-!
# The chord closing a path of twelve new vertices, bounded through the operator norm
-/

namespace OneFactorizations.Inclusion

open Finset
open scoped Classical

noncomputable section

variable {N j M : ℕ}

/-! ## Cherries -/

/-- The number of pairs of adjacent edges. -/
def iota (F : Finset (Sym2 (Fin N))) : ℕ := ∑ x, (dg' F x).choose 2

lemma iota_chord {F : Finset (Sym2 (Fin N))} {a b : Fin N} (hab : a ≠ b) (h : s(a, b) ∉ F) :
    iota (insert s(a, b) F) = iota F + dg' F a + dg' F b := by
  have e : ∀ x, (dg' (insert s(a, b) F) x).choose 2 = (dg' F x).choose 2
      + ((if x = a then dg' F a else 0) + (if x = b then dg' F b else 0)) := by
    intro x
    rw [dg'_insert h]
    have pas : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := by
      intro n
      rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
    by_cases ha : x = a
    · subst ha
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hab, add_zero, pas]
    by_cases hb : x = b
    · subst hb
      rw [if_pos (Or.inr rfl), if_neg hab.symm, if_pos rfl, zero_add, pas]
    simp [ha, hb]
  unfold iota
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ a,
    sum_ite_eq' univ b, if_pos (mem_univ _), if_pos (mem_univ _), add_assoc]

/-- The pairs of edges at `x` in `U`. -/
lemma choose_dg' {F U : Finset (Sym2 (Fin N))} (h : F ⊆ U) (x : Fin N) :
    (dg' F x).choose 2 = (((U.filter fun e => x ∈ e).powersetCard 2).filter fun P => P ⊆ F).card := by
  rw [dg', ← card_powersetCard]
  congr 1
  ext P
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => mem_filter.2 ⟨h (mem_filter.1 (h1 he)).1, (mem_filter.1 (h1 he)).2⟩, h2⟩,
      fun e he => (mem_filter.1 (h1 he)).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => mem_filter.2 ⟨h3 he, (mem_filter.1 (h1 he)).2⟩, h2⟩

lemma alt_zero {α : Type*} [DecidableEq α] {T : Finset α} {i : α} (hi : i ∈ T)
    (g : Finset α → ℝ) (hg : ∀ S, g (insert i S) = g S) :
    ∑ S ∈ T.powerset, (-1) ^ (T.card - S.card) * g S = 0 := by
  obtain ⟨T', hi', rfl⟩ : ∃ T', i ∉ T' ∧ insert i T' = T :=
    ⟨T.erase i, notMem_erase _ _, insert_erase hi⟩
  rw [sum_powerset_insert hi', ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  rw [mem_powerset] at hS
  have hiS : i ∉ S := fun h => hi' (hS h)
  have := card_le_card hS
  rw [card_insert_of_notMem hi', card_insert_of_notMem hiS, hg,
    show T'.card + 1 - S.card = (T'.card + 1 - (S.card + 1)) + 1 by omega, pow_succ]
  ring

/-! ## Iterated matrices -/

def chain (B : Fin N → Fin N → ℝ) (v : Fin N) : Fin N → List (Fin N) → ℝ
  | z, [] => B z v
  | z, y :: ys => B z y * chain B v y ys

def iter (B : Fin N → Fin N → ℝ) (v : Fin N) (s : ℕ) :
    (n : ℕ) → (Fin n → Fin s → Fin N) → Fin N → ℝ
  | 0, _, z => B z v
  | n + 1, g, z => ∑ k, B z (g 0 k) * iter B v s n (fun i => g i.succ) (g 0 k)

lemma sum_chain (B : Fin N → Fin N → ℝ) (v : Fin N) (s n : ℕ) (g : Fin n → Fin s → Fin N)
    (z : Fin N) :
    ∑ κ : Fin n → Fin s, chain B v z (List.ofFn fun i => g i (κ i)) = iter B v s n g z := by
  induction n generalizing z with
  | zero => simp [iter, chain]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin s).sum_comp, Fintype.sum_prod_type]
    unfold iter
    refine sum_congr rfl fun k _ => ?_
    rw [← ih, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, chain]

lemma iter_norm (B : Fin N → Fin N → ℝ) (v : Fin N) (s : ℕ) (t : ℝ)
    (hB : ∀ h : Fin N → ℝ, ∑ x, (∑ y, B x y * h y) ^ 2 ≤ t ^ 2 * ∑ y, h y ^ 2)
    (n : ℕ) (g : Fin n → Fin s → Fin N) (hg : ∀ i, (g i).Injective) :
    ∑ z, iter B v s n g z ^ 2 ≤ (t ^ 2) ^ (n + 1) := by
  induction n with
  | zero =>
    have := hB (fun y => if y = v then 1 else 0)
    simpa [iter, mul_ite, ite_pow] using this
  | succ n ih =>
    set h := iter B v s n (fun i => g i.succ) with hh
    set I := univ.image (g 0) with hI
    have e : ∀ z, iter B v s (n + 1) g z = ∑ y, B z y * (if y ∈ I then h y else 0) := by
      intro z
      unfold iter
      simp only [mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, hI, sum_image fun a _ b _ e => hg 0 e]
    rw [sum_congr rfl fun z _ => by rw [e z]]
    refine (hB _).trans ?_
    rw [pow_succ' (t ^ 2) (n + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    have le : ∑ y, (if y ∈ I then h y else 0) ^ 2 ≤ ∑ y, h y ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    exact le.trans (ih (fun i => g i.succ) fun i => hg i.succ)

/-! ## Paths -/

/-- The vertices of the path: `u`, then the values of `a`. -/
def pt (u : Fin N) (a : ℕ → Fin N) : ℕ → Fin N
  | 0 => u
  | i + 1 => a i

/-- The thirteen edges of the closed path. -/
def eP (u v : Fin N) (a : ℕ → Fin N) (i : ℕ) : Sym2 (Fin N) :=
  if i < 12 then s(pt u a i, pt u a (i + 1)) else s(pt u a 12, v)

def Vm (V : Finset (Fin N)) (a : ℕ → Fin N) (m : ℕ) : Finset (Fin N) := V ∪ (range m).image a

def Em (E : Finset (Sym2 (Fin N))) (u v : Fin N) (a : ℕ → Fin N) (m : ℕ) :
    Finset (Sym2 (Fin N)) := E ∪ (range m).image (eP u v a)

/-- The data of a chord `uv` of `(V, E)` together with twelve new vertices. -/
structure Path (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) (u v : Fin N)
    (a : ℕ → Fin N) : Prop where
  good : Good V E
  hu : u ∈ V
  hv : v ∈ V
  huv : u ≠ v
  hE : s(u, v) ∉ E
  inj : ∀ i < 12, ∀ k < 12, a i = a k → i = k
  out : ∀ i < 12, a i ∉ V

variable {V : Finset (Fin N)} {E : Finset (Sym2 (Fin N))} {u v : Fin N} {a : ℕ → Fin N}

lemma Path.pt_out (P : Path V E u v a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 12) : pt u a i ∉ V := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact P.out k (by omega)

lemma Path.pt_inj (P : Path V E u v a) {i k : ℕ} (hi : i ≤ 12) (hk : k ≤ 12)
    (h : pt u a i = pt u a k) : i = k := by
  rcases i with _ | i <;> rcases k with _ | k
  · rfl
  · have e : u = a k := h
    exact absurd (e ▸ P.hu) (P.out k (by omega))
  · have e : a i = u := h
    exact absurd (e.symm ▸ P.hu) (P.out i (by omega))
  · rw [P.inj i (by omega) k (by omega) h]

lemma Path.v_ne (P : Path V E u v a) {i : ℕ} (hi : i ≤ 12) : pt u a i ≠ v := by
  intro h
  rcases i with _ | i
  · exact P.huv h
  · have e : a i = v := h
    exact P.out i (by omega) (e.symm ▸ P.hv)

/-- Which edges of the closed path contain the `m`-th vertex. -/
lemma Path.mem_eP (P : Path V E u v a) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 12) (hk : k ≤ 12) :
    pt u a m ∈ eP u v a k ↔ k = m ∨ k + 1 = m := by
  unfold eP
  split_ifs with h
  · rw [Sym2.mem_iff]
    constructor
    · rintro (e | e)
      · exact Or.inl (P.pt_inj h2 (by omega) e).symm
      · exact Or.inr (P.pt_inj h2 (by omega) e).symm
    · rintro (rfl | rfl)
      exacts [Or.inl rfl, Or.inr rfl]
  · have : k = 12 := by omega
    rw [Sym2.mem_iff]
    constructor
    · rintro (e | e)
      · have := P.pt_inj h2 le_rfl e
        omega
      · exact absurd e (P.v_ne h2)
    · rintro (rfl | h')
      · rw [this]; exact Or.inl rfl
      · omega

lemma Path.eP_inj (P : Path V E u v a) {i k : ℕ} (hi : i ≤ 12) (hk : k ≤ 12)
    (h : eP u v a i = eP u v a k) : i = k := by
  have key : ∀ i k, i ≤ 12 → k ≤ 12 → i < k → eP u v a i = eP u v a k → False := by
    intro i k hi hk hik h
    have hm : pt u a k ∈ eP u v a i := h ▸ (P.mem_eP (by omega) hk hk).2 (Or.inl rfl)
    have := (P.mem_eP (by omega) hk hi).1 hm
    have hk1 : i + 1 = k := by omega
    rcases lt_or_ge k 12 with h' | h'
    · have hm' : pt u a (k + 1) ∈ eP u v a i :=
        h ▸ (P.mem_eP (by omega) (by omega) hk).2 (Or.inr rfl)
      have := (P.mem_eP (by omega) (by omega) hi).1 hm'
      omega
    · have hk12 : k = 12 := by omega
      have hv : v ∈ eP u v a i := by
        rw [h, eP, if_neg (by omega)]
        exact Sym2.mem_mk_right _ _
      rw [eP, if_pos (by omega), Sym2.mem_iff] at hv
      rcases hv with e | e
      · exact P.v_ne hi e.symm
      · exact P.v_ne (by omega) e.symm
  rcases lt_trichotomy i k with h' | h' | h'
  · exact (key i k hi hk h' h).elim
  · exact h'
  · exact (key k i hk hi h' h.symm).elim

lemma Path.card_Vm (V : Finset (Fin N)) (a : ℕ → Fin N) (m : ℕ) : (Vm V a m).card ≤ V.card + m :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_range m).le) _)

lemma Path.pt_mem (P : Path V E u v a) {i m : ℕ} (h : i ≤ m) : pt u a i ∈ Vm V a m := by
  rcases i with _ | i
  · exact mem_union_left _ P.hu
  · exact mem_union_right _ (mem_image_of_mem a (mem_range.2 (by omega)))

lemma Path.v_mem (P : Path V E u v a) (m : ℕ) : v ∈ Vm V a m := mem_union_left _ P.hv

lemma Path.good_edge (P : Path V E u v a) {k m : ℕ} (hk : k ≤ 12) (hm : ∀ i ≤ k + 1, i ≤ 12 → i ≤ m) :
    ¬(eP u v a k).IsDiag ∧ ∀ x ∈ eP u v a k, x ∈ Vm V a m := by
  unfold eP
  split_ifs with h
  · refine ⟨fun hd => ?_, fun x hx => ?_⟩
    · have := P.pt_inj (by omega : k ≤ 12) (by omega : k + 1 ≤ 12) (Sym2.mk_isDiag_iff.1 hd)
      omega
    · rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [P.pt_mem (hm k (by omega) (by omega)), P.pt_mem (hm (k + 1) le_rfl (by omega))]
  · refine ⟨fun hd => P.v_ne le_rfl (Sym2.mk_isDiag_iff.1 hd), fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [P.pt_mem (hm 12 (by omega) le_rfl), P.v_mem _]

lemma Path.good_m (P : Path V E u v a) {m : ℕ} (hm : m ≤ 12) : Good (Vm V a m) (Em E u v a m) := by
  intro e he
  rcases mem_union.1 he with he | he
  · exact ⟨(P.good e he).1, fun x hx => mem_union_left _ ((P.good e he).2 x hx)⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    rw [mem_range] at hk
    exact P.good_edge (by omega) fun i hi _ => by omega

lemma Path.chord_new (P : Path V E u v a) {m : ℕ} (hm : m ≤ 12) :
    s(pt u a m, v) ∉ Em E u v a m := by
  intro h
  rcases mem_union.1 h with h | h
  · rcases m with _ | m
    · exact P.hE h
    · exact P.pt_out (by omega) hm ((P.good _ h).2 _ (Sym2.mem_mk_left _ _))
  · obtain ⟨k, hk, e⟩ := mem_image.1 h
    rw [mem_range] at hk
    have hv : v ∈ eP u v a k := e ▸ Sym2.mem_mk_right _ _
    rw [eP, if_pos (by omega), Sym2.mem_iff] at hv
    rcases hv with e' | e'
    · exact P.v_ne (by omega) e'.symm
    · exact P.v_ne (by omega) e'.symm

/-! ## Adding the edges of a proper part of the closed path -/

lemma dg'_le_card {V : Finset (Fin N)} {F : Finset (Sym2 (Fin N))} (h : Good V F) {x : Fin N}
    (hx : x ∈ V) : dg' F x ≤ V.card := by
  have := dg'_lt h hx
  omega

lemma Path.proper (P : Path V E u v a) {ε α : ℝ} (hB : Big N j M) (hε : 0 ≤ ε)
    (hC : ChordBound N j M ε) (hα : α = al N j M ε) (hV : V.card + 12 ≤ M)
    (hmd : (M : ℝ) * de N j ≤ 1 / 48)
    (hκ : 12 * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2) ≤ 1 / 4)
    (S : Finset ℕ) (hS : S ⊆ range 13) (hne : S ≠ range 13) :
    iota (E ∪ S.image (eP u v a)) ≤ iota E + S.card * M ∧
    |W j (E ∪ S.image (eP u v a)) - pr N j ^ S.card
        * (1 - ((iota (E ∪ S.image (eP u v a)) : ℝ) - iota E) * de N j) * W j E|
      ≤ pr N j ^ S.card * (S.card * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2)) * W j E := by
  have hp := hB.p_pos
  have hδ := hB.de_nonneg
  have hw := W_nonneg (j := j) E
  have hα0 : 0 ≤ α := by rw [hα]; unfold al; positivity
  set c := 2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with h0 | h0
    · subst h0
      rw [card_empty] at hn
      subst hn
      simp
    obtain ⟨r, hr, hrS⟩ : ∃ r ∈ range 13, r ∉ S := by
      by_contra h
      push Not at h
      exact hne (Subset.antisymm hS h)
    rw [mem_range] at hr
    have hS13 : ∀ k ∈ S, k ≤ 12 := fun k hk => by have := mem_range.1 (hS hk); omega
    -- an edge of `S` with a private end
    obtain ⟨i, hiS, m, o, m1, m2, heq, hom, hoV, hpriv⟩ : ∃ i ∈ S, ∃ m o, 1 ≤ m ∧ m ≤ 12 ∧
        eP u v a i = s(o, pt u a m) ∧ o ≠ pt u a m ∧ o ∈ Vm V a 12 ∧
        ∀ k ∈ S, k ≠ i → pt u a m ∉ eP u v a k := by
      by_cases hlow : (S.filter (· < r)).Nonempty
      · obtain ⟨i, hi, hmax⟩ := (S.filter (· < r)).exists_max_image id hlow
        rw [mem_filter] at hi
        have hi12 : i < 12 := by omega
        refine ⟨i, hi.1, i + 1, pt u a i, by omega, by omega, by rw [eP, if_pos hi12], fun e => ?_,
          P.pt_mem (by omega), fun k hk hki hm => ?_⟩
        · have := P.pt_inj (by omega) (by omega) e
          omega
        · rcases (P.mem_eP (by omega) (by omega) (hS13 k hk)).1 hm with h | h
          · have hkr : k ≠ r := fun e => hrS (e ▸ hk)
            have : k ≤ i := hmax k (mem_filter.2 ⟨hk, by omega⟩)
            omega
          · omega
      · have habove : ∀ k ∈ S, r < k := by
          intro k hk
          rcases lt_trichotomy k r with h | h | h
          · exact absurd ⟨k, mem_filter.2 ⟨hk, h⟩⟩ hlow
          · exact absurd (h ▸ hk) hrS
          · exact h
        obtain ⟨i, hi, hmin⟩ := S.exists_min_image id h0
        have hir := habove i hi
        have hi12 := hS13 i hi
        have priv : ∀ k ∈ S, k ≠ i → pt u a i ∉ eP u v a k := by
          intro k hk hki hm
          rcases (P.mem_eP (by omega) hi12 (hS13 k hk)).1 hm with h | h
          · exact hki h
          · have : i ≤ k := hmin k hk
            omega
        rcases lt_or_ge i 12 with h | h
        · refine ⟨i, hi, i, pt u a (i + 1), by omega, hi12, by rw [eP, if_pos h, Sym2.eq_swap],
            fun e => ?_, P.pt_mem (by omega), priv⟩
          have := P.pt_inj (by omega) (by omega) e
          omega
        · have : i = 12 := by omega
          refine ⟨i, hi, i, v, by omega, hi12, ?_, (P.v_ne hi12).symm, P.v_mem _, priv⟩
          rw [eP, if_neg (by omega), this, Sym2.eq_swap]
    set F := E ∪ (S.erase i).image (eP u v a) with hF
    have hSF : E ∪ S.image (eP u v a) = insert s(o, pt u a m) F := by
      rw [hF, ← heq]
      conv_lhs => rw [← insert_erase hiS]
      rw [image_insert, union_insert]
    set V' := (Vm V a 12).erase (pt u a m) with hV'
    have hV'M : V'.card ≤ M := by
      have := Path.card_Vm V a 12
      exact (card_erase_le.trans this).trans hV
    have gF : Good V' F := by
      intro e he
      have both : ¬e.IsDiag ∧ (∀ x ∈ e, x ∈ Vm V a 12) ∧ pt u a m ∉ e := by
        rcases mem_union.1 he with he | he
        · exact ⟨(P.good e he).1, fun x hx => mem_union_left _ ((P.good e he).2 x hx),
            fun hm => P.pt_out m1 m2 ((P.good e he).2 _ hm)⟩
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 he
          rw [mem_erase] at hk
          have g := P.good_edge (m := 12) (hS13 k hk.2) (fun _ _ h => h)
          exact ⟨g.1, g.2, hpriv k hk.2 hk.1⟩
      exact ⟨both.1, fun x hx => mem_erase.2 ⟨fun h => both.2.2 (h ▸ hx), both.2.1 x hx⟩⟩
    have hoV' : o ∈ V' := mem_erase.2 ⟨hom, hoV⟩
    have hmV' : pt u a m ∉ V' := notMem_erase _ _
    have eF : s(o, pt u a m) ∉ F := gF.notMem hmV'
    have hcard : (S.erase i).card + 1 = n := by rw [card_erase_add_one hiS, hn]
    have hsub : S.erase i ⊆ range 13 := (erase_subset _ _).trans hS
    have hne' : S.erase i ≠ range 13 := by
      intro h
      have : r ∈ S.erase i := h ▸ mem_range.2 hr
      exact hrS (mem_of_mem_erase this)
    have IH := ih (S.erase i).card (by omega) (S.erase i) hsub hne' rfl
    rw [← hF] at IH
    have hn12 : n ≤ 12 := by
      have h1 := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS, hne⟩)
      rw [card_range] at h1
      omega
    have hio : iota (insert s(o, pt u a m) F) = iota F + dg' F o := by
      rw [iota_chord hom eF, dg'_out gF hmV', add_zero]
    have hfM : dg' F o ≤ M := (dg'_le_card gF hoV').trans hV'M
    have hDn : iota (insert s(o, pt u a m) F) ≤ iota E + n * M := by
      rw [hio, ← hcard, add_mul, one_mul, ← add_assoc]
      exact Nat.add_le_add IH.1 hfM
    refine ⟨by rw [hSF]; exact hDn, ?_⟩
    rw [hSF]
    have pe := pend hB hε hC hV'M gF hoV' hmV'
    rw [← hα] at pe
    obtain ⟨θ, hθ, e1⟩ := theta hp (W_nonneg (j := j) F) hα0 pe
    set k := (S.erase i).card with hk
    set D : ℝ := (iota F : ℝ) - iota E with hD
    have IH2 : |W j F - pr N j ^ k * (1 - D * de N j) * W j E|
        ≤ pr N j ^ k * (k * c) * W j E := IH.2
    obtain ⟨φ, hφ, e2⟩ := theta (pow_pos hp k) hw (mul_nonneg (Nat.cast_nonneg k) c0) IH2
    set f : ℝ := (dg' F o : ℝ) with hf
    have f0 : 0 ≤ f := Nat.cast_nonneg _
    have fM : f ≤ M := by rw [hf]; exact_mod_cast hfM
    have D0 : 0 ≤ D := by
      have : iota E ≤ iota F := by
        refine sum_le_sum fun x _ => Nat.choose_le_choose 2 ?_
        exact card_le_card (filter_subset_filter _ subset_union_left)
      rw [hD, sub_nonneg]; exact_mod_cast this
    have hk11 : k ≤ 11 := by omega
    have DM : D ≤ 12 * M := by
      have : iota F ≤ iota E + 12 * M :=
        IH.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      have : (iota F : ℝ) ≤ iota E + 12 * M := by exact_mod_cast this
      rw [hD]; linarith
    have hMδ0 : 0 ≤ (M : ℝ) * de N j := mul_nonneg (Nat.cast_nonneg _) hδ
    have hDδ : D * de N j ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right DM hδ
      linarith
    have hfδ : f * de N j ≤ 1 / 48 := (mul_le_mul_of_nonneg_right fM hδ).trans hmd
    have hkc : (k : ℝ) * c ≤ 1 / 4 := by
      refine le_trans ?_ hκ
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 12)) c0
    have ecast : (iota (insert s(o, pt u a m) F) : ℝ) - iota E = D + f := by
      rw [hio, hD, hf]; push_cast; ring
    have en : n = k + 1 := hcard.symm
    have main : W j (insert s(o, pt u a m) F) - pr N j ^ n
          * (1 - ((iota (insert s(o, pt u a m) F) : ℝ) - iota E) * de N j) * W j E
        = pr N j ^ n * (f * D * de N j ^ 2 + θ * (1 - D * de N j + φ)
          + φ * (1 - f * de N j)) * W j E := by
      rw [ecast, e1, e2, en]; ring
    rw [main, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp.le n), abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le n)) hw
    have t1 : |f * D * de N j ^ 2| ≤ 12 * (M : ℝ) ^ 2 * de N j ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg f0 D0) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := mul_le_mul fM DM D0 (Nat.cast_nonneg M)
      nlinarith
    have t2 : |θ * (1 - D * de N j + φ)| ≤ 2 * α := by
      rw [abs_mul, mul_comm 2]
      refine mul_le_mul hθ ?_ (abs_nonneg _) hα0
      have b := abs_le.1 (hφ.trans hkc)
      have := mul_nonneg D0 hδ
      rw [abs_le]; constructor <;> linarith [b.1, b.2]
    have t3 : |φ * (1 - f * de N j)| ≤ k * c := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hφ
      have := mul_nonneg f0 hδ
      rw [abs_le]; constructor <;> linarith
    have enc : (n : ℝ) * c = k * c + c := by rw [en]; push_cast; ring
    have h1 := abs_add_le (f * D * de N j ^ 2 + θ * (1 - D * de N j + φ)) (φ * (1 - f * de N j))
    have h2 := abs_add_le (f * D * de N j ^ 2) (θ * (1 - D * de N j + φ))
    rw [enc, hc] at *
    linarith

/-! ## The closing chord -/

/-- The signed count of the closed path. -/
def cyc (j : ℕ) (E : Finset (Sym2 (Fin N))) (u v : Fin N) (a : ℕ → Fin N) : ℝ :=
  ∑ G ∈ regs N j, has G E * ∏ i ∈ range 13, (ind G (eP u v a i) - pr N j)

lemma Path.expand (P : Path V E u v a) :
    cyc j E u v a = ∑ S ∈ (range 13).powerset,
      (-pr N j) ^ (13 - S.card) * W j (E ∪ S.image (eP u v a)) := by
  unfold cyc W
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  have e : ∀ i ∈ range 13, ind G (eP u v a i) - pr N j = ind G (eP u v a i) + -pr N j :=
    fun _ _ => sub_eq_add_neg _ _
  rw [prod_congr rfl e, prod_add, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  rw [prod_const, card_sdiff_of_subset hS, card_range, has_union]
  have : ∏ i ∈ S, ind G (eP u v a i) = has G (S.image (eP u v a)) := by
    refine (prod_image (g := eP u v a) (f := ind G) fun x hx y hy h => ?_).symm
    have h1 := mem_range.1 (hS hx)
    have h2 := mem_range.1 (hS hy)
    exact P.eP_inj (by omega) (by omega) h
  rw [this]; ring

lemma Path.alt (P : Path V E u v a) :
    ∑ S ∈ (range 13).powerset, (-1 : ℝ) ^ (13 - S.card)
      * (1 - ((iota (E ∪ S.image (eP u v a)) : ℝ) - iota E) * de N j) = 0 := by
  set U := E ∪ (range 13).image (eP u v a) with hU
  have h13 : (range 13).card = 13 := card_range 13
  have z1 : ∑ S ∈ (range 13).powerset, (-1 : ℝ) ^ (13 - S.card) = 0 := by
    have := alt_zero (mem_range.2 (by norm_num : 0 < 13)) (fun _ => (1 : ℝ)) (fun _ => rfl)
    simpa only [mul_one, h13] using this
  have z2 : ∑ S ∈ (range 13).powerset, (-1 : ℝ) ^ (13 - S.card)
      * (iota (E ∪ S.image (eP u v a)) : ℝ) = 0 := by
    have e : ∀ S ∈ (range 13).powerset, (iota (E ∪ S.image (eP u v a)) : ℝ) =
        ∑ x, ∑ Q ∈ (U.filter fun e => x ∈ e).powersetCard 2,
          if Q ⊆ E ∪ S.image (eP u v a) then (1 : ℝ) else 0 := by
      intro S hS
      rw [mem_powerset] at hS
      have sub : E ∪ S.image (eP u v a) ⊆ U :=
        union_subset_union Subset.rfl (image_subset_image hS)
      unfold iota
      push_cast
      refine sum_congr rfl fun x _ => ?_
      rw [choose_dg' sub x, sum_boole]
    rw [sum_congr rfl fun S hS => by rw [e S hS, mul_sum], sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun Q hQ => ?_
    have hQ2 := (mem_powersetCard.1 hQ).2
    have : ∃ i ∈ range 13, eP u v a i ∉ Q := by
      by_contra h
      push Not at h
      have sub : (range 13).image (eP u v a) ⊆ Q := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        exact h i hi
      have := card_le_card sub
      rw [card_image_of_injOn, h13, hQ2] at this
      · omega
      intro x hx y hy hxy
      have h1 := mem_range.1 (mem_coe.1 hx)
      have h2 := mem_range.1 (mem_coe.1 hy)
      exact P.eP_inj (by omega) (by omega) hxy
    obtain ⟨i, hi, hiQ⟩ := this
    have := alt_zero hi (fun S => if Q ⊆ E ∪ S.image (eP u v a) then (1 : ℝ) else 0) (fun S => by
      refine if_congr ?_ rfl rfl
      rw [image_insert, union_insert]
      exact subset_insert_iff_of_notMem hiQ)
    simpa only [h13] using this
  have e : ∀ S ∈ (range 13).powerset, (-1 : ℝ) ^ (13 - S.card)
      * (1 - ((iota (E ∪ S.image (eP u v a)) : ℝ) - iota E) * de N j)
      = (-1 : ℝ) ^ (13 - S.card) * (1 + iota E * de N j)
        - ((-1 : ℝ) ^ (13 - S.card) * (iota (E ∪ S.image (eP u v a)) : ℝ)) * de N j :=
    fun _ _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, ← sum_mul, z1, z2, zero_mul, zero_mul,
    sub_zero]

lemma Path.close {ε α τ : ℝ} (P : Path V E u v a) (hB : Big N j M) (hε : 0 ≤ ε)
    (hC : ChordBound N j M ε) (hα : α = al N j M ε) (hV : V.card + 12 ≤ M)
    (hmd : (M : ℝ) * de N j ≤ 1 / 48)
    (hκ : 12 * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2) ≤ 1 / 4) (hτ : 0 ≤ τ)
    (hcyc : |cyc j E u v a| ≤ τ * pr N j ^ 13 * W j E) :
    Rb (M := M) N j (Vm V a 12) (Em E u v a 12) (pt u a 12) v
      (2 * (τ + 8193 * (12 * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2))
        + 12 * (M : ℝ) ^ 2 * de N j ^ 2)) := by
  refine ⟨(Path.card_Vm V a 12).trans hV, ?_⟩
  set κ := 12 * (2 * α + 12 * (M : ℝ) ^ 2 * de N j ^ 2) with hκd
  set p := pr N j with hpd
  have hp := hB.p_pos
  rw [← hpd] at hp
  have hδ := hB.de_nonneg
  have hw := W_nonneg (j := j) E
  have hα0 : 0 ≤ α := by rw [hα]; unfold al; positivity
  have κ0 : 0 ≤ κ := by positivity
  set X : Finset ℕ → ℝ := fun S =>
    1 - ((iota (E ∪ S.image (eP u v a)) : ℝ) - iota E) * de N j with hX
  have prop : ∀ S ∈ (range 13).powerset, S ≠ range 13 →
      |W j (E ∪ S.image (eP u v a)) - p ^ S.card * X S * W j E| ≤ p ^ S.card * κ * W j E := by
    intro S hS hne
    rw [mem_powerset] at hS
    refine (P.proper hB hε hC hα hV hmd hκ S hS hne).2.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) hw
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := card_le_card hS
    have h2 := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS, hne⟩)
    rw [card_range] at h2
    exact_mod_cast (by omega : S.card ≤ 12)
  have hfull : |W j (E ∪ (range 13).image (eP u v a)) - p ^ 13 * X (range 13) * W j E|
      ≤ (τ + 8192 * κ) * p ^ 13 * W j E := by
    set R : Finset ℕ → ℝ := fun S =>
      (-p) ^ (13 - S.card) * (W j (E ∪ S.image (eP u v a)) - p ^ S.card * X S * W j E) with hR
    have total : ∑ S ∈ (range 13).powerset, R S = cyc j E u v a := by
      have e : ∀ S ∈ (range 13).powerset, R S =
          (-p) ^ (13 - S.card) * W j (E ∪ S.image (eP u v a))
            - ((-1) ^ (13 - S.card) * X S) * (p ^ 13 * W j E) := by
        intro S hS
        rw [mem_powerset] at hS
        have h1 := card_le_card hS
        rw [card_range] at h1
        have : p ^ 13 = p ^ (13 - S.card) * p ^ S.card := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : S.card ≤ 13)]
        simp only [hR]
        rw [this, neg_pow p]; ring
      have alt := P.alt (j := j)
      rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, P.expand, hpd]
      simp only [hX]
      rw [alt, zero_mul, sub_zero]
    have last : R (range 13) = W j (E ∪ (range 13).image (eP u v a))
        - p ^ 13 * X (range 13) * W j E := by
      simp only [hR, card_range, Nat.sub_self, pow_zero, one_mul]
    have rest : |∑ S ∈ (range 13).powerset.erase (range 13), R S| ≤ 8192 * κ * p ^ 13 * W j E := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have each : ∀ S ∈ (range 13).powerset.erase (range 13), |R S| ≤ κ * p ^ 13 * W j E := by
        intro S hS
        rw [mem_erase] at hS
        have h1 := card_le_card (mem_powerset.1 hS.2)
        rw [card_range] at h1
        simp only [hR]
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos hp]
        refine (mul_le_mul_of_nonneg_left (prop S hS.2 hS.1) (pow_nonneg hp.le _)).trans_eq ?_
        have : p ^ 13 = p ^ (13 - S.card) * p ^ S.card := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : S.card ≤ 13)]
        rw [this]; ring
      refine (sum_le_sum each).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : ((range 13).powerset.erase (range 13)).card ≤ 8192 := by
        refine card_erase_le.trans ?_
        rw [card_powerset, card_range]
        norm_num
      have := mul_le_mul_of_nonneg_right (show ((((range 13).powerset.erase (range 13)).card : ℕ) : ℝ)
        ≤ 8192 by exact_mod_cast this)
        (show 0 ≤ κ * p ^ 13 * W j E by positivity)
      linarith
    have split := add_sum_erase (range 13).powerset R (mem_powerset.2 (Subset.refl (range 13)))
    rw [total, last] at split
    have e : W j (E ∪ (range 13).image (eP u v a)) - p ^ 13 * X (range 13) * W j E
        = cyc j E u v a - ∑ S ∈ (range 13).powerset.erase (range 13), R S := by linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add hcyc rest).trans_eq ?_
    ring
  -- the path itself
  have h12 : range 12 ⊆ range 13 := range_subset_range.2 (by norm_num)
  have hne12 : range 12 ≠ range 13 := by
    intro h
    have := congrArg card h
    simp at this
  have P12 := P.proper hB hε hC hα hV hmd hκ (range 12) h12 hne12
  rw [card_range] at P12
  have Em12 : E ∪ (range 12).image (eP u v a) = Em E u v a 12 := rfl
  have Efull : E ∪ (range 13).image (eP u v a) = insert s(pt u a 12, v) (Em E u v a 12) := by
    rw [range_add_one, image_insert, union_insert, Em12]
    rw [eP, if_neg (by norm_num : ¬12 < 12)]
  have gm := P.good_m (m := 12) le_rfl
  have newc := P.chord_new (m := 12) le_rfl
  have d1 : dg' (Em E u v a 12) (pt u a 12) = 1 := by
    have : (Em E u v a 12).filter (fun e => pt u a 12 ∈ e) = {eP u v a 11} := by
      ext e
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨he, hm⟩
        rcases mem_union.1 he with he | he
        · exact absurd ((P.good e he).2 _ hm) (P.pt_out (by norm_num) le_rfl)
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 he
          rw [mem_range] at hk
          rcases (P.mem_eP (by norm_num) le_rfl (by omega)).1 hm with h | h
          · omega
          · rw [show k = 11 by omega]
      · rintro rfl
        exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_range.2 (by norm_num))),
          (P.mem_eP (by norm_num) le_rfl (by norm_num)).2 (Or.inr rfl)⟩
    rw [dg', this, card_singleton]
  have d2 : dg' (Em E u v a 12) v = dg' E v := by
    refine congrArg card ?_
    ext e
    rw [mem_filter, mem_filter]
    refine ⟨fun ⟨he, hm⟩ => ⟨?_, hm⟩, fun ⟨he, hm⟩ => ⟨mem_union_left _ he, hm⟩⟩
    rcases mem_union.1 he with he | he
    · exact he
    obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    rw [mem_range] at hk
    rw [eP, if_pos hk, Sym2.mem_iff] at hm
    rcases hm with e | e
    · exact absurd e.symm (P.v_ne (by omega))
    · exact absurd e.symm (P.v_ne (by omega))
  have io : iota (insert s(pt u a 12, v) (Em E u v a 12))
      = iota (Em E u v a 12) + 1 + dg' E v := by
    rw [iota_chord (P.v_ne le_rfl) newc, d1, d2]
  rw [d1, Nat.cast_one, d2]
  set f : ℝ := (dg' E v : ℝ) with hf
  set D : ℝ := (iota (Em E u v a 12) : ℝ) - iota E with hD
  have hf1 : 1 + f ≤ M := by
    have := dg'_lt P.good P.hv
    rw [hf]; exact_mod_cast (by omega : 1 + dg' E v ≤ M)
  have D0 : 0 ≤ D := by
    have : iota E ≤ iota (Em E u v a 12) := by
      refine sum_le_sum fun x _ => Nat.choose_le_choose 2 ?_
      exact card_le_card (filter_subset_filter _ subset_union_left)
    rw [hD, sub_nonneg]; exact_mod_cast this
  have DM : D ≤ 12 * M := by
    have := P12.1
    rw [Em12] at this
    have : (iota (Em E u v a 12) : ℝ) ≤ iota E + 12 * M := by exact_mod_cast this
    rw [hD]; linarith
  have Xfull : X (range 13) = 1 - (D + 1 + f) * de N j := by
    simp only [hX]
    rw [Efull, io, hD, hf]; push_cast; ring
  have bound12 : |W j (Em E u v a 12) - p ^ 12 * (1 - D * de N j) * W j E|
      ≤ p ^ 12 * κ * W j E := by
    have := P12.2
    rw [Em12] at this
    refine this.trans_eq ?_
    rw [hκd, hpd]; norm_num
  obtain ⟨φ, hφ, e12⟩ := theta (pow_pos hp 12) hw κ0 bound12
  rw [Efull, Xfull] at hfull
  set x := W j (insert s(pt u a 12, v) (Em E u v a 12)) with hx
  have hMδ0 : 0 ≤ (M : ℝ) * de N j := mul_nonneg (Nat.cast_nonneg _) hδ
  have hDδ : D * de N j ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right DM hδ
    linarith
  have hfδ : (1 + f) * de N j ≤ 1 / 48 := (mul_le_mul_of_nonneg_right hf1 hδ).trans hmd
  have f0 : 0 ≤ f := Nat.cast_nonneg _
  have W12low : p ^ 12 * W j E / 2 ≤ W j (Em E u v a 12) := by
    have b := abs_le.1 (hφ.trans hκ)
    have h1 : 1 / 2 ≤ 1 - D * de N j + φ := by linarith [b.1]
    have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hp.le 12)
    have := mul_le_mul_of_nonneg_right this hw
    rw [e12]; linarith
  set η := 2 * (τ + 8193 * κ + 12 * (M : ℝ) ^ 2 * de N j ^ 2) with hη
  have η0 : 0 ≤ η := by positivity
  have main : x - p * (1 - (1 + f) * de N j) * W j (Em E u v a 12)
      = (x - p ^ 13 * (1 - (D + 1 + f) * de N j) * W j E)
        - p ^ 13 * W j E * ((1 + f) * D * de N j ^ 2 + φ * (1 - (1 + f) * de N j)) := by
    rw [e12]; ring
  have err : |(1 + f) * D * de N j ^ 2 + φ * (1 - (1 + f) * de N j)|
      ≤ 12 * (M : ℝ) ^ 2 * de N j ^ 2 + κ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) D0) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := mul_le_mul hf1 DM D0 (Nat.cast_nonneg M)
      nlinarith
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hφ
      have := mul_nonneg (show 0 ≤ 1 + f by positivity) hδ
      rw [abs_le]; constructor <;> linarith
  have total : |x - p * (1 - (1 + f) * de N j) * W j (Em E u v a 12)|
      ≤ p ^ 13 * W j E * (η / 2) := by
    rw [main]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (p ^ 13 * W j E), abs_of_nonneg (mul_nonneg (pow_nonneg hp.le 13) hw)]
    refine (add_le_add hfull (mul_le_mul_of_nonneg_left err
      (mul_nonneg (pow_nonneg hp.le 13) hw))).trans_eq ?_
    rw [hη]; ring
  refine total.trans ?_
  have := mul_le_mul_of_nonneg_left W12low (mul_nonneg hp.le η0)
  refine le_of_eq_of_le ?_ this
  ring

/-! ## The norm estimate -/

lemma chain_prod (B : Fin N → Fin N → ℝ) (v z : Fin N) (l : ℕ → Fin N) (n : ℕ)
    (q : ℕ → Fin N) (q0 : q 0 = z) (qs : ∀ i < n, q (i + 1) = l i) (qn : q (n + 1) = v) :
    chain B v z (List.ofFn fun i : Fin n => l i) = ∏ i ∈ range (n + 1), B (q i) (q (i + 1)) := by
  induction n generalizing z l q with
  | zero => simp [chain, q0, qn]
  | succ n ih =>
    rw [List.ofFn_succ, prod_range_succ']
    simp only [chain, Fin.val_succ, Fin.val_zero]
    rw [ih (l 0) (fun i => l (i + 1)) (fun i => q (i + 1)) (qs 0 (by omega))
      (fun i hi => qs (i + 1) (by omega)) qn, q0, qs 0 (by omega)]
    ring

lemma Path.cyc_bound (P : Path V E u v a) (hB : Big N j M) (hV : V.card ≤ M)
    {s : ℕ} (hs : 12 * s + M ≤ N) (hs0 : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    |cyc j E u v a| ≤ t ^ 13 / (s : ℝ) ^ 12 * W j E
      + ((regs N j).filter fun G => ¬Nice (pr N j) t G.edgeFinset).card := by
  have hp := hB.p_pos
  have hp1 := hB.p_le_one
  obtain ⟨g⟩ : Nonempty (Fin 12 × Fin s ↪ (Vᶜ : Finset (Fin N))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, card_compl,
      Fintype.card_fin]
    omega
  set G0 : Fin 12 → Fin s → Fin N := fun i k => (g (i, k) : Fin N) with hG0
  have ginj : ∀ i k i' k', G0 i k = G0 i' k' → i = i' ∧ k = k' := by
    intro i k i' k' h
    have := g.injective (Subtype.ext h)
    exact Prod.mk.inj this
  have gout : ∀ i k, G0 i k ∉ V := fun i k => mem_compl.1 (g (i, k)).2
  set A : (Fin 12 → Fin s) → ℕ → Fin N := fun κ i =>
    if h : i < 12 then G0 ⟨i, h⟩ (κ ⟨i, h⟩) else u with hA
  have sym : ∀ κ, cyc j E u v (A κ) = cyc j E u v a := by
    intro κ
    have fi : (fun i : Fin 12 => a i).Injective := fun i k h =>
      Fin.ext (P.inj _ i.2 _ k.2 h)
    have gi : (fun i : Fin 12 => G0 i (κ i)).Injective := fun i k h => (ginj _ _ _ _ h).1
    obtain ⟨σ, hσ, hi⟩ := exists_perm V _ _ fi gi (fun i => P.out _ i.2) (fun i => gout _ _)
    have hpt : ∀ i ≤ 12, σ (pt u a i) = pt u (A κ) i := by
      intro i hi12
      rcases i with _ | i
      · exact hσ u P.hu
      · have : i < 12 := by omega
        change σ (a i) = A κ i
        simp only [hA, dif_pos this]
        exact hi ⟨i, this⟩
    have he : ∀ i ∈ range 13, (eP u v a i).map σ = eP u v (A κ) i := by
      intro i hi13
      rw [mem_range] at hi13
      unfold eP
      split_ifs with h
      · rw [Sym2.map_mk, hpt i (by omega), hpt (i + 1) (by omega)]
      · rw [Sym2.map_mk, hpt 12 le_rfl, hσ v P.hv]
    unfold cyc
    rw [← sum_regs_comap σ (fun G => has G E * ∏ i ∈ range 13, (ind G (eP u v a i) - pr N j))]
    refine sum_congr rfl fun G _ => ?_
    rw [has_comap_fix P.good σ hσ]
    congr 1
    exact prod_congr rfl fun i hi13 => by rw [ind_comap_map, he i hi13]
  have path_eq : ∀ (G : SimpleGraph (Fin N)) (κ : Fin 12 → Fin s),
      ∏ i ∈ range 13, (ind G (eP u v (A κ) i) - pr N j)
        = chain (fun x y => ind G s(x, y) - pr N j) v u (List.ofFn fun i => G0 i (κ i)) := by
    intro G κ
    have e : (List.ofFn fun i => G0 i (κ i)) = List.ofFn fun i : Fin 12 => A κ i := by
      congr 1
      funext i
      simp only [hA, dif_pos i.2, Fin.eta]
    rw [e, chain_prod (fun x y => ind G s(x, y) - pr N j) v u (A κ) 12
      (fun i => if i < 13 then pt u (A κ) i else v) (by simp [pt])
      (fun i hi => by simp [show i + 1 < 13 by omega, pt]) (by simp)]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold eP
    split_ifs with h h1 h2 h3
    all_goals first
      | omega
      | rfl
      | (have : i = 12 := by omega
         subst this; rfl)
  have each : ∀ G ∈ regs N j,
      |∑ κ : Fin 12 → Fin s, ∏ i ∈ range 13, (ind G (eP u v (A κ) i) - pr N j)|
        ≤ t ^ 13 + if Nice (pr N j) t G.edgeFinset then 0 else (s : ℝ) ^ 12 := by
    intro G _
    split_ifs with hn
    · rw [add_zero, sum_congr rfl fun κ _ => path_eq G κ, sum_chain]
      have hBm : ∀ h : Fin N → ℝ, ∑ x, (∑ y, (ind G s(x, y) - pr N j) * h y) ^ 2
          ≤ t ^ 2 * ∑ y, h y ^ 2 := by
        intro h
        have e : ∀ x y : Fin N, ind G s(x, y) = if s(x, y) ∈ G.edgeFinset then 1 else 0 := by
          intro x y
          unfold ind
          simp only [SimpleGraph.mem_edgeFinset]
        simp only [e]
        exact hn h
      have nb := iter_norm _ v s t hBm 12 G0 (fun i x y h => (ginj _ _ _ _ h).2)
      have h1 := (single_le_sum
        (f := fun z => iter (fun x y => ind G s(x, y) - pr N j) v s 12 G0 z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ u)).trans nb
      rw [← pow_mul, mul_comm, pow_mul] at h1
      exact abs_le_of_sq_le_sq h1 (pow_nonneg ht 13)
    · have one : ∀ κ : Fin 12 → Fin s,
          |∏ i ∈ range 13, (ind G (eP u v (A κ) i) - pr N j)| ≤ 1 := by
        intro κ
        rw [abs_prod]
        refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        have := ind_nonneg G (eP u v (A κ) i)
        have := ind_le_one G (eP u v (A κ) i)
        rw [abs_le]; constructor <;> linarith
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun κ _ => one κ).trans ?_
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
      have := pow_nonneg ht 13
      linarith
  have sum_eq : (s : ℝ) ^ 12 * cyc j E u v a = ∑ G ∈ regs N j, has G E *
      ∑ κ : Fin 12 → Fin s, ∏ i ∈ range 13, (ind G (eP u v (A κ) i) - pr N j) := by
    have : ∑ κ : Fin 12 → Fin s, cyc j E u v (A κ) = (s : ℝ) ^ 12 * cyc j E u v a := by
      rw [sum_congr rfl fun κ _ => sym κ, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [← this]
    unfold cyc
    rw [sum_comm]
    exact sum_congr rfl fun G _ => (mul_sum _ _ _).symm
  have s0 : (0 : ℝ) < (s : ℝ) ^ 12 := pow_pos (by exact_mod_cast hs0) 12
  set bad := (regs N j).filter fun G => ¬Nice (pr N j) t G.edgeFinset with hbad
  have main : (s : ℝ) ^ 12 * |cyc j E u v a| ≤ t ^ 13 * W j E + (s : ℝ) ^ 12 * bad.card := by
    have : (s : ℝ) ^ 12 * |cyc j E u v a| = |(s : ℝ) ^ 12 * cyc j E u v a| := by
      rw [abs_mul, abs_of_pos s0]
    rw [this, sum_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have term : ∀ G ∈ regs N j, |has G E *
        ∑ κ : Fin 12 → Fin s, ∏ i ∈ range 13, (ind G (eP u v (A κ) i) - pr N j)|
          ≤ t ^ 13 * has G E + if ¬Nice (pr N j) t G.edgeFinset then (s : ℝ) ^ 12 else 0 := by
      intro G hG
      rw [abs_mul, abs_of_nonneg (has_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (each G hG) (has_nonneg _ _)).trans ?_
      rw [mul_add, mul_comm (has G E)]
      refine add_le_add le_rfl ?_
      by_cases hn : Nice (pr N j) t G.edgeFinset
      · rw [if_pos hn, if_neg (not_not_intro hn), mul_zero]
      · rw [if_neg hn, if_pos hn]
        exact mul_le_of_le_one_left s0.le (has_le_one _ _)
    refine (sum_le_sum term).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm (bad.card : ℝ)]
    rfl
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ s0]
  nlinarith

end

end OneFactorizations.Inclusion
