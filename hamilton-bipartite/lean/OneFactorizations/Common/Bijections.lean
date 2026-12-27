module

public import Mathlib

@[expose] public section

/-!
# A uniform bijection keeps two bounded degree graphs disjoint

For `b`-regular graphs `G` and `H` on `α`, `|α| = N`, `1 ≤ b`, `1000 b² ≤ N`:
the number of permutations `π` mapping no edge of `H` to an edge of `G` is
`N! exp (-b²/2 ± 100 b⁴/N)` (`card_disjoint_bounds`), by switchings, one event
"`π p = r` and `π q = s`" (`p q ∈ H` with `p < q`, `r s ∈ G`) at a time.
-/

namespace OneFactorizations.Common

open Finset Equiv
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {G H : SimpleGraph α} {b : ℕ}

/-- The neighbours of `v`. -/
def nb (G : SimpleGraph α) (v : α) : Finset α := univ.filter (G.Adj v)

omit [DecidableEq α] [LinearOrder α] in
lemma mem_nb {v w : α} : w ∈ nb G v ↔ G.Adj v w := by simp [nb]

/-- The events: the edge `p q` of `H` is mapped to the oriented edge `r s` of `G`. -/
def Evb (G H : SimpleGraph α) : Finset (α × α × α × α) :=
  univ.filter fun t => t.1 < t.2.1 ∧ H.Adj t.1 t.2.1 ∧ G.Adj t.2.2.1 t.2.2.2

/-- Permutations realising no event of `D`. -/
def XP (D : Finset (α × α × α × α)) : Finset (Perm α) :=
  univ.filter fun π => ∀ t ∈ D, ¬ (π t.1 = t.2.2.1 ∧ π t.2.1 = t.2.2.2)

variable {D : Finset (α × α × α × α)}

lemma mem_Evb {p q r s : α} : (p, q, r, s) ∈ Evb G H ↔ p < q ∧ H.Adj p q ∧ G.Adj r s := by
  simp [Evb]

/-- A permutation which agrees with an element of `XP D` away from `W` and maps no edge of `H`
at `W` into `G` is in `XP D`. -/
lemma mem_XP_of_agree (hD : D ⊆ Evb G H) {π ρ : Perm α} (hπ : π ∈ XP D) (W : Finset α)
    (agree : ∀ v ∉ W, ρ v = π v)
    (good : ∀ a ∈ W, ∀ z, H.Adj a z → G.Adj (ρ a) (ρ z) → ∀ r s, (a, z, r, s) ∈ D ∨
      (z, a, s, r) ∈ D → ¬ (ρ a = r ∧ ρ z = s)) : ρ ∈ XP D := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rintro ⟨p, q, r, s⟩ ht ⟨h1, h2⟩
  dsimp only at h1 h2
  obtain ⟨_, hH, hG⟩ := mem_Evb.1 (hD ht)
  by_cases hp : p ∈ W
  · exact good p hp q hH (by rwa [h1, h2]) r s (Or.inl ht) ⟨h1, h2⟩
  by_cases hq : q ∈ W
  · exact good q hq p hH.symm (by rw [h1, h2]; exact hG.symm) s r (Or.inr ht) ⟨h2, h1⟩
  rw [agree p hp] at h1
  rw [agree q hq] at h2
  exact (mem_filter.1 hπ).2 _ ht ⟨h1, h2⟩

variable (hG : ∀ v, (nb G v).card ≤ b) (hH : ∀ v, (nb H v).card ≤ b)
include hG hH

omit hG hH in
/-- Permutations of `XP D` with prescribed values `w` on `S`. -/
def YP (D : Finset (α × α × α × α)) (S : Finset α) (w : α → α) : Finset (Perm α) :=
  (XP D).filter fun π => ∀ a ∈ S, π a = w a

/-- **One more prescribed value**, by switching. -/
lemma switch_value (hD : D ⊆ Evb G H) (S : Finset α) (w : α → α) {a : α} (ha : a ∉ S)
    (w0 : α) :
    ((YP D S w).filter fun π => π a = w0).card
        * (Fintype.card α - (S.card + 1 + b + 2 * b ^ 2)) ≤ (YP D S w).card := by
  set bad : Perm α → Finset α := fun π =>
    insert a S ∪ nb H a ∪ ((nb H a).biUnion fun z => (nb G (π z)).image π.symm)
      ∪ ((nb G w0).biUnion fun v => nb H (π.symm v)) with hbad
  set good : Perm α → Finset α := fun π => univ \ bad π with hgood
  have hcard : ∀ π, Fintype.card α - (S.card + 1 + b + 2 * b ^ 2) ≤ (good π).card := by
    intro π
    rw [hgood]
    dsimp only
    rw [card_univ_diff]
    refine Nat.sub_le_sub_left ?_ _
    have h1 : ((nb H a).biUnion fun z => (nb G (π z)).image π.symm).card ≤ b * b :=
      le_trans (card_biUnion_le_card_mul _ _ b fun z _ => card_image_le.trans (hG _))
        (Nat.mul_le_mul_right _ (hH a))
    have h2 : ((nb G w0).biUnion fun v => nb H (π.symm v)).card ≤ b * b :=
      le_trans (card_biUnion_le_card_mul _ _ b fun v _ => hH _)
        (Nat.mul_le_mul_right _ (hG w0))
    have h3 := hH a
    have h4 := card_insert_le a S
    have u1 := card_union_le (insert a S ∪ nb H a
      ∪ ((nb H a).biUnion fun z => (nb G (π z)).image π.symm))
      ((nb G w0).biUnion fun v => nb H (π.symm v))
    have u2 := card_union_le (insert a S ∪ nb H a)
      ((nb H a).biUnion fun z => (nb G (π z)).image π.symm)
    have u3 := card_union_le (insert a S) (nb H a)
    have e : 2 * b ^ 2 = b * b + b * b := by ring
    change (bad π).card ≤ _
    rw [hbad]
    dsimp only
    omega
  set E := (YP D S w).filter fun π => π a = w0 with hE
  have h1 : E.card * (Fintype.card α - (S.card + 1 + b + 2 * b ^ 2)) ≤ (E.sigma good).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun π _ => hcard π
  refine h1.trans (card_le_card_of_injOn (fun z => z.1 * swap a z.2) (fun z hz => ?_)
    (fun c hc d hd h => ?_))
  · obtain ⟨π, x⟩ := z
    rw [mem_coe, mem_sigma, hE, mem_filter] at hz
    obtain ⟨⟨hY, hπa⟩, hx⟩ := hz
    dsimp only at hY hπa hx ⊢
    rw [YP, mem_filter] at hY
    obtain ⟨hX, hS⟩ := hY
    simp only [hgood, hbad, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hx
    obtain ⟨⟨⟨hxS, hxH⟩, hx1⟩, hx2⟩ := hx
    rw [mem_insert, not_or] at hxS
    have ra : (π * swap a x) a = π x := by rw [Perm.mul_apply, swap_apply_left]
    have rx : (π * swap a x) x = w0 := by rw [Perm.mul_apply, swap_apply_right, hπa]
    have ro : ∀ v, v ≠ a → v ≠ x → (π * swap a x) v = π v := fun v h1 h2 => by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    rw [mem_coe, YP, mem_filter]
    refine ⟨mem_XP_of_agree hD hX {a, x} (fun v hv => ?_) (fun c hc z hz hadj r s _ => ?_),
      fun v hv => ?_⟩
    · rw [mem_insert, mem_singleton, not_or] at hv
      exact ro v hv.1 hv.2
    · exfalso
      rw [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      · by_cases hzx : z = x
        · subst hzx
          exact hxH (mem_nb.2 hz)
        rw [ra, ro z hz.ne' hzx] at hadj
        refine hx1 (mem_biUnion.2 ⟨z, mem_nb.2 hz, mem_image.2 ⟨π x, mem_nb.2 hadj.symm, ?_⟩⟩)
        exact π.symm_apply_apply x
      · by_cases hza : z = a
        · subst hza
          exact hxH (mem_nb.2 hz.symm)
        rw [rx, ro z hza hz.ne'] at hadj
        refine hx2 (mem_biUnion.2 ⟨π z, mem_nb.2 hadj, ?_⟩)
        rw [π.symm_apply_apply]
        exact mem_nb.2 hz.symm
    · rw [ro v (fun h => ha (h ▸ hv)) (fun h => hxS.2 (h ▸ hv))]
      exact hS v hv
  · have key : ∀ z ∈ E.sigma good, (z.1 * swap a z.2) z.2 = w0 := by
      intro z hz
      rw [mem_sigma, hE, mem_filter] at hz
      rw [Perm.mul_apply, swap_apply_right]
      exact hz.1.2
    have k1 := key c hc
    have k2 := key d hd
    obtain ⟨π, x⟩ := c
    obtain ⟨π', x'⟩ := d
    dsimp only at h k1 k2
    have hx : x = x' := (π * swap a x).injective (by rw [k1, h, k2])
    subst hx
    have : π = π' := mul_right_cancel h
    rw [this]

variable (hb : 1 ≤ b) (hN : 1000 * b ^ 2 ≤ Fintype.card α)

omit hG hH in
/-- The number of choices at each switching. -/
def bet (b : ℕ) (N : ℕ) : ℝ := (N : ℝ) - 6 * (b : ℝ) ^ 2

omit hG hH in
omit [Fintype α] [DecidableEq α] [LinearOrder α] in
lemma bet_facts {N : ℕ} (hb : 1 ≤ b) (hN : 1000 * b ^ 2 ≤ N) :
    1 ≤ (b : ℝ) ∧ 1000 * (b : ℝ) ^ 2 ≤ N ∧ (N : ℝ) / 2 ≤ bet b N ∧ 0 < bet b N := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2 : 1000 * (b : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
  have h3 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ h1
  unfold bet
  exact ⟨h1, h2, by linarith, by linarith⟩

include hb hN

lemma step_value (hD : D ⊆ Evb G H) (S : Finset α) (hS : S.card ≤ 2) (w : α → α) {a : α}
    (ha : a ∉ S) (w0 : α) :
    (((YP D S w).filter fun π => π a = w0).card : ℝ) * bet b (Fintype.card α)
      ≤ (YP D S w).card := by
  have h := switch_value hG hH hD S w ha w0
  have hb2 : b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
  have h1b : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  have hle : S.card + 1 + b + 2 * b ^ 2 ≤ 6 * b ^ 2 := by omega
  have h' : ((YP D S w).filter fun π => π a = w0).card * (Fintype.card α - 6 * b ^ 2)
      ≤ (YP D S w).card :=
    le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle _)) h
  have e : ((Fintype.card α - 6 * b ^ 2 : ℕ) : ℝ) = bet b (Fintype.card α) := by
    unfold bet
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← e]
  exact_mod_cast h'

lemma one_value (hD : D ⊆ Evb G H) (a w : α) :
    (((XP D).filter fun π => π a = w).card : ℝ) * bet b (Fintype.card α) ≤ (XP D).card := by
  have h := step_value hG hH hb hN hD ∅ (by simp) id (a := a) (by simp) w
  have e : YP D ∅ (id : α → α) = XP D := by
    unfold YP; simp
  rwa [e] at h

lemma two_values (hD : D ⊆ Evb G H) {a c : α} (hac : a ≠ c) (v w : α) :
    (((XP D).filter fun π => π a = v ∧ π c = w).card : ℝ) * bet b (Fintype.card α) ^ 2
      ≤ (XP D).card := by
  have hβ := (bet_facts hb hN).2.2.2
  have h := step_value hG hH hb hN hD {a} (by simp) (fun _ => v) (a := c)
    (by simpa using hac.symm) w
  have e1 : YP D {a} (fun _ => v) = (XP D).filter fun π => π a = v := by
    unfold YP
    exact filter_congr fun π _ => by simp
  have e2 : ((XP D).filter fun π => π a = v ∧ π c = w)
      = (YP D {a} fun _ => v).filter fun π => π c = w := by
    rw [e1, filter_filter]
  rw [e2, sq, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right h hβ.le) ?_
  rw [e1]
  exact one_value hG hH hb hN hD a v

lemma three_values (hD : D ⊆ Evb G H) {a c d : α} (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (u v w : α) :
    (((XP D).filter fun π => π a = u ∧ π c = v ∧ π d = w).card : ℝ)
        * bet b (Fintype.card α) ^ 3 ≤ (XP D).card := by
  have hβ := (bet_facts hb hN).2.2.2
  set f : α → α := fun x => if x = a then u else v with hf
  have h := step_value hG hH hb hN hD {a, c} card_le_two f (a := d)
    (by simp [had.symm, hcd.symm]) w
  have e1 : YP D {a, c} f = (XP D).filter fun π => π a = u ∧ π c = v := by
    unfold YP
    refine filter_congr fun π _ => ?_
    simp [hf, hac.symm]
  have e2 : ((XP D).filter fun π => π a = u ∧ π c = v ∧ π d = w)
      = (YP D {a, c} f).filter fun π => π d = w := by
    rw [e1, filter_filter]
    exact filter_congr fun π _ => and_assoc.symm
  rw [e2, pow_succ', ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg hβ.le 2)) ?_
  rw [e1]
  exact two_values hG hH hb hN hD hac u v

/-- Upper bound for one event. -/
lemma event_upper (hD : D ⊆ Evb G H) {p q : α} (hpq : p ≠ q) (r s : α) :
    (((XP D).filter fun π => π p = r ∧ π q = s).card : ℝ)
      ≤ (1 / bet b (Fintype.card α) ^ 2) * (XP D).card := by
  have hβ := (bet_facts hb hN).2.2.2
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact two_values hG hH hb hN hD hpq r s

omit hG hH hb hN in
omit [Fintype α] [DecidableEq α] [LinearOrder α] in
lemma card_union_le_real {β : Type*} [DecidableEq β] {X Y : Finset β}
    {x y : ℝ} (hX : (X.card : ℝ) ≤ x) (hY : (Y.card : ℝ) ≤ y) : ((X ∪ Y).card : ℝ) ≤ x + y := by
  have : ((X ∪ Y).card : ℝ) ≤ X.card + Y.card := by exact_mod_cast card_union_le X Y
  linarith

omit hG hH hb hN in
omit [Fintype α] [DecidableEq α] [LinearOrder α] in
lemma card_biUnion_le_real {β γ : Type*} [DecidableEq β] (s : Finset γ) (f : γ → Finset β)
    {x : ℝ} (h : ∀ i ∈ s, ((f i).card : ℝ) ≤ x) : ((s.biUnion f).card : ℝ) ≤ s.card * x := by
  have h1 : ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

/-- Lower bound for one event, by the reverse switching. -/
lemma event_lower (hD : D ⊆ Evb G H) {p q r s : α} (ht : (p, q, r, s) ∈ Evb G H)
    (htD : (p, q, r, s) ∉ D) :
    (1 - 100 * (b : ℝ) ^ 2 / Fintype.card α) / (Fintype.card α : ℝ) ^ 2 * (XP D).card
      ≤ (((XP D).filter fun π => π p = r ∧ π q = s).card : ℝ) := by
  obtain ⟨hpq', hpqH, hrs⟩ := mem_Evb.1 ht
  have hpq : p ≠ q := hpq'.ne
  have hrsne : r ≠ s := hrs.ne
  obtain ⟨hb1, hbN, hβN, hβ⟩ := bet_facts hb hN
  set N := Fintype.card α with hNdef
  set β := bet b N with hβdef
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hbN
  set X := XP D with hX
  set E := X.filter fun π => π p = r ∧ π q = s with hE
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  -- the bad permutations
  set val : α → α → Finset (Perm α) := fun a w => X.filter fun π => π a = w with hval
  have hv : ∀ a w, ((val a w).card : ℝ) ≤ X.card / β := by
    intro a w
    rw [le_div_iff₀ hβ]
    exact one_value hG hH hb hN hD a w
  set B1 := val p r ∪ val p s ∪ val q r ∪ val q s with hB1
  set into : α → α → Finset (Perm α) := fun a c => (nb G c).biUnion fun w => val a w with hinto
  have hin : ∀ a c, ((into a c).card : ℝ) ≤ b * (X.card / β) := by
    intro a c
    refine (card_biUnion_le_real _ _ fun w _ => hv a w).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG c) (div_nonneg hX0 hβ.le)
  set B2 := into p r ∪ into q r ∪ into p s ∪ into q s ∪
    ((nb H p).biUnion fun z => into z r) ∪ ((nb H q).biUnion fun z => into z s) with hB2
  set B3 := (univ : Finset α).biUnion fun v => (nb G v).biUnion fun w =>
    X.filter fun π => π p = v ∧ π q = w with hB3
  set B4 : α → α → Finset (Perm α) := fun c t => (univ.erase c).biUnion fun x =>
    ((nb H x).erase c).biUnion fun z => (univ : Finset α).biUnion fun v => (nb G v).biUnion fun w =>
      X.filter fun π => π x = t ∧ π c = v ∧ π z = w with hB4
  have h1 : (B1.card : ℝ) ≤ 4 * (X.card / β) := by
    refine (card_union_le_real (card_union_le_real (card_union_le_real (hv p r) (hv p s))
      (hv q r)) (hv q s)).trans (le_of_eq (by ring))
  have hH2 : ∀ a t, (((nb H a).biUnion fun z => into z t).card : ℝ)
      ≤ b * (b * (X.card / β)) := by
    intro a t
    refine (card_biUnion_le_real _ _ fun z _ => hin z t).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hH a)
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hX0 hβ.le))
  have h2 : (B2.card : ℝ) ≤ 4 * (b * (X.card / β)) + 2 * (b * (b * (X.card / β))) := by
    refine (card_union_le_real (card_union_le_real (card_union_le_real (card_union_le_real
      (card_union_le_real (hin p r) (hin q r)) (hin p s)) (hin q s)) (hH2 p r))
      (hH2 q s)).trans (le_of_eq (by ring))
  have hsum2 : ∀ (f : α → α → Finset (Perm α)) (y : ℝ), 0 ≤ y →
      (∀ v, ∀ w ∈ nb G v, ((f v w).card : ℝ) ≤ y) →
      (((univ : Finset α).biUnion fun v => (nb G v).biUnion (f v)).card : ℝ)
        ≤ N * (b * y) := by
    intro f y hy h
    have := card_biUnion_le_real (univ : Finset α) (fun v => (nb G v).biUnion (f v))
      (x := b * y) fun v _ => (card_biUnion_le_real _ _ (h v)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG v) hy)
    rwa [card_univ, ← hNdef] at this
  have h3 : (B3.card : ℝ) ≤ N * (b * (X.card / β ^ 2)) := by
    refine hsum2 _ _ (div_nonneg hX0 (pow_nonneg hβ.le 2)) fun v w _ => ?_
    rw [le_div_iff₀ (pow_pos hβ 2)]
    exact two_values hG hH hb hN hD hpq v w
  have h4 : ∀ c t, ((B4 c t).card : ℝ) ≤ N * (b * (N * (b * (X.card / β ^ 3)))) := by
    intro c t
    have hy : (0 : ℝ) ≤ X.card / β ^ 3 := div_nonneg hX0 (pow_nonneg hβ.le 3)
    have hyy : (0 : ℝ) ≤ N * (b * (X.card / β ^ 3)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hy)
    refine (card_biUnion_le_real _ _ (x := b * (N * (b * (X.card / β ^ 3)))) fun x hx => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _)
        (mul_nonneg (Nat.cast_nonneg _) hyy))
    refine (card_biUnion_le_real _ _ (x := N * (b * (X.card / β ^ 3))) fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le.trans (hH x))) hyy)
    refine hsum2 _ _ hy fun v w _ => ?_
    rw [le_div_iff₀ (pow_pos hβ 3)]
    have hxz : x ≠ z := (mem_nb.1 (mem_erase.1 hz).2).ne
    exact three_values hG hH hb hN hD (mem_erase.1 hx).1 hxz (mem_erase.1 hz).1.symm t v w
  set Bad := B1 ∪ B2 ∪ B3 ∪ B4 p r ∪ B4 q s with hBad
  -- the reverse switching
  set back : Perm α → Perm α × α × α := fun π =>
    (π * swap p (π.symm r) * swap q (π.symm s), π.symm r, π.symm s) with hback
  have inj : ((X \ Bad).card : ℝ) ≤ E.card * (N : ℝ) ^ 2 := by
    have : (X \ Bad).card ≤ (E ×ˢ (univ : Finset (α × α))).card := by
      refine card_le_card_of_injOn back (fun π hπ => ?_) (fun c _ d _ h => ?_)
      swap
      · simp only [hback, Prod.mk.injEq] at h
        obtain ⟨h1', h2', h3'⟩ := h
        rw [h2', h3'] at h1'
        exact mul_right_cancel (mul_right_cancel h1')
      rw [mem_coe, mem_sdiff] at hπ
      obtain ⟨hπX, hnb⟩ := hπ
      simp only [hBad, mem_union, not_or] at hnb
      obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hnb
      have mval : ∀ a w, π a = w → π ∈ val a w := fun a w h => mem_filter.2 ⟨hπX, h⟩
      have minto : ∀ a c, G.Adj c (π a) → π ∈ into a c := fun a c h =>
        mem_biUnion.2 ⟨π a, mem_nb.2 h, mval a _ rfl⟩
      set x := π.symm r with hx
      set y := π.symm s with hy
      have πx : π x = r := π.apply_symm_apply r
      have πy : π y = s := π.apply_symm_apply s
      have xy : x ≠ y := fun h => hrsne (by rw [← πx, ← πy, h])
      have xp : x ≠ p := fun h => n1 (by
        rw [hB1]; simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (mval p r (h ▸ πx)))))
      have xq : x ≠ q := fun h => n1 (by
        rw [hB1]; simp only [mem_union]; exact Or.inl (Or.inr (mval q r (h ▸ πx))))
      have yp : y ≠ p := fun h => n1 (by
        rw [hB1]; simp only [mem_union]; exact Or.inl (Or.inl (Or.inr (mval p s (h ▸ πy)))))
      have yq : y ≠ q := fun h => n1 (by
        rw [hB1]; simp only [mem_union]; exact Or.inr (mval q s (h ▸ πy)))
      set ρ := π * swap p x * swap q y with hρ
      have ρp : ρ p = r := by
        rw [hρ, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hpq yp.symm,
          swap_apply_left, πx]
      have ρq : ρ q = s := by
        rw [hρ, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
          swap_apply_of_ne_of_ne yp xy.symm, πy]
      have ρx : ρ x = π p := by
        rw [hρ, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne xq xy, swap_apply_right]
      have ρy : ρ y = π q := by
        rw [hρ, Perm.mul_apply, Perm.mul_apply, swap_apply_right,
          swap_apply_of_ne_of_ne hpq.symm xq.symm]
      have ρo : ∀ v, v ≠ p → v ≠ q → v ≠ x → v ≠ y → ρ v = π v := fun v a1 a2 a3 a4 => by
        rw [hρ, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne a2 a4,
          swap_apply_of_ne_of_ne a1 a3]
      -- no edge at `p, q, x, y` is mapped into `G`, except `p q`
      have p1 : ¬ G.Adj r (π p) := fun h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (minto p r h))))))
      have q1 : ¬ G.Adj r (π q) := fun h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (minto q r h))))))
      have p2 : ¬ G.Adj s (π p) := fun h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (minto p s h)))))
      have q2 : ¬ G.Adj s (π q) := fun h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inl (Or.inl (Or.inr (minto q s h))))
      have p3 : ∀ z, H.Adj p z → ¬ G.Adj r (π z) := fun z hz h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inl (Or.inr (mem_biUnion.2 ⟨z, mem_nb.2 hz, minto z r h⟩)))
      have q3 : ∀ z, H.Adj q z → ¬ G.Adj s (π z) := fun z hz h => n2 (by
        rw [hB2]; simp only [mem_union]
        exact Or.inr (mem_biUnion.2 ⟨z, mem_nb.2 hz, minto z s h⟩))
      have pq3 : ¬ G.Adj (π p) (π q) := fun h => n3 (by
        rw [hB3]
        exact mem_biUnion.2 ⟨π p, mem_univ _, mem_biUnion.2
          ⟨π q, mem_nb.2 h, mem_filter.2 ⟨hπX, rfl, rfl⟩⟩⟩)
      have far : ∀ c t u z, u ≠ c → z ≠ c → H.Adj u z → π u = t → G.Adj (π c) (π z) →
          π ∈ B4 c t := by
        intro c t u z a1 a2 a3 a4 a5
        rw [hB4]
        exact mem_biUnion.2 ⟨u, mem_erase.2 ⟨a1, mem_univ _⟩, mem_biUnion.2
          ⟨z, mem_erase.2 ⟨a2, mem_nb.2 a3⟩, mem_biUnion.2 ⟨π c, mem_univ _, mem_biUnion.2
            ⟨π z, mem_nb.2 a5, mem_filter.2 ⟨hπX, a4, rfl, rfl⟩⟩⟩⟩⟩
      -- edges at `p` and `q` other than `p q`
      have atp : ∀ z, H.Adj p z → z ≠ q → ¬ G.Adj r (ρ z) := by
        intro z hz hzq h
        by_cases hzx : z = x
        · rw [hzx, ρx] at h; exact p1 h
        by_cases hzy : z = y
        · rw [hzy, ρy] at h; exact q1 h
        rw [ρo z hz.ne' hzq hzx hzy] at h
        exact p3 z hz h
      have atq : ∀ z, H.Adj q z → z ≠ p → ¬ G.Adj s (ρ z) := by
        intro z hz hzp h
        by_cases hzx : z = x
        · rw [hzx, ρx] at h; exact p2 h
        by_cases hzy : z = y
        · rw [hzy, ρy] at h; exact q2 h
        rw [ρo z hzp hz.ne' hzx hzy] at h
        exact q3 z hz h
      have atx : ∀ z, H.Adj x z → ¬ G.Adj (π p) (ρ z) := by
        intro z hz h
        by_cases hzp : z = p
        · rw [hzp, ρp] at h; exact p1 h.symm
        by_cases hzq : z = q
        · rw [hzq, ρq] at h; exact p2 h.symm
        by_cases hzy : z = y
        · rw [hzy, ρy] at h; exact pq3 h
        rw [ρo z hzp hzq hz.ne' hzy] at h
        exact n4 (far p r x z xp hzp hz πx h)
      have aty : ∀ z, H.Adj y z → ¬ G.Adj (π q) (ρ z) := by
        intro z hz h
        by_cases hzp : z = p
        · rw [hzp, ρp] at h; exact q1 h.symm
        by_cases hzq : z = q
        · rw [hzq, ρq] at h; exact q2 h.symm
        by_cases hzx : z = x
        · rw [hzx, ρx] at h; exact pq3 h.symm
        rw [ρo z hzp hzq hzx hz.ne'] at h
        exact n5 (far q s y z yq hzq hz πy h)
      have hρX : ρ ∈ X := by
        refine mem_XP_of_agree hD hπX {p, q, x, y} (fun v hv => ?_) (fun c hc z hz hadj u w hm => ?_)
        · simp only [mem_insert, mem_singleton, not_or] at hv
          exact ρo v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with hc | hc | hc | hc <;> rw [hc] at hz hadj hm ⊢
        · by_cases hzq : z = q
          · rintro ⟨e1, e2⟩
            rw [ρp] at e1
            rw [hzq, ρq] at e2
            rcases hm with hm | hm
            · rw [hzq, ← e1, ← e2] at hm
              exact htD hm
            · have := (mem_Evb.1 (hD hm)).1
              rw [hzq] at this
              exact absurd this hpq'.asymm
          · rw [ρp] at hadj
            exact absurd hadj (atp z hz hzq)
        · by_cases hzp : z = p
          · rintro ⟨e1, e2⟩
            rw [ρq] at e1
            rw [hzp, ρp] at e2
            rcases hm with hm | hm
            · have := (mem_Evb.1 (hD hm)).1
              rw [hzp] at this
              exact absurd this hpq'.asymm
            · rw [hzp, ← e1, ← e2] at hm
              exact htD hm
          · rw [ρq] at hadj
            exact absurd hadj (atq z hz hzp)
        · rw [ρx] at hadj
          exact absurd hadj (atx z hz)
        · rw [ρy] at hadj
          exact absurd hadj (aty z hz)
      rw [mem_coe, mem_product]
      exact ⟨mem_filter.2 ⟨hρX, ρp, ρq⟩, mem_univ _⟩
    rw [card_product, card_univ, Fintype.card_prod, ← hNdef, ← sq] at this
    exact_mod_cast this
  -- the count of bad permutations
  have hBadc : (Bad.card : ℝ) ≤ 100 * (b : ℝ) ^ 2 / N * X.card := by
    have t := card_union_le_real (card_union_le_real (card_union_le_real
      (card_union_le_real h1 h2) h3) (h4 p r)) (h4 q s)
    refine t.trans ?_
    set y : ℝ := (X.card : ℝ) / N with hy
    have hy0 : 0 ≤ y := div_nonneg hX0 hN0.le
    have eX : (X.card : ℝ) = y * N := by rw [hy, div_mul_cancel₀ _ hN0.ne']
    have rhs : 100 * (b : ℝ) ^ 2 / N * X.card = 100 * (b : ℝ) ^ 2 * y := by
      rw [hy]; ring
    have b1 : (X.card : ℝ) / β ≤ 2 * y := by
      rw [div_le_iff₀ hβ, eX]
      have := mul_le_mul_of_nonneg_left hβN (mul_nonneg zero_le_two hy0)
      linarith
    have b2 : (N : ℝ) * (X.card / β ^ 2) ≤ 4 * y := by
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos hβ 2), eX]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβN 2)
        (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) hy0)
      linarith [show 4 * y * ((N : ℝ) / 2) ^ 2 = N * (y * N) by ring]
    have b3 : (N : ℝ) * (N * (X.card / β ^ 3)) ≤ 8 * y := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (pow_pos hβ 3), eX]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβN 3)
        (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) hy0)
      linarith [show 8 * y * ((N : ℝ) / 2) ^ 3 = N * (N * (y * N)) by ring]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hbb : (b : ℝ) ≤ b ^ 2 := le_self_pow₀ hb1 two_ne_zero
    have h1b : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
    have c1 := mul_le_mul_of_nonneg_left b1 hb0
    have c2 := mul_le_mul_of_nonneg_left c1 hb0
    have c3 := mul_le_mul_of_nonneg_left b2 hb0
    have c4 := mul_le_mul_of_nonneg_left b3 (sq_nonneg (b : ℝ))
    have e3 : (N : ℝ) * (b * (X.card / β ^ 2)) = b * (N * (X.card / β ^ 2)) := by ring
    have e4 : (N : ℝ) * (b * (N * (b * (X.card / β ^ 3))))
        = (b : ℝ) ^ 2 * (N * (N * (X.card / β ^ 3))) := by ring
    rw [rhs, e3, e4]
    have d1 := mul_le_mul_of_nonneg_right hbb hy0
    have d2 := mul_le_mul_of_nonneg_right h1b hy0
    have e5 : (b : ℝ) * (b * (2 * y)) = 2 * ((b : ℝ) ^ 2 * y) := by ring
    have e6 : (b : ℝ) * (2 * y) = 2 * (b * y) := by ring
    have e7 : (b : ℝ) * (4 * y) = 4 * (b * y) := by ring
    have e8 : (b : ℝ) ^ 2 * (8 * y) = 8 * ((b : ℝ) ^ 2 * y) := by ring
    have e9 : 100 * (b : ℝ) ^ 2 * y = 100 * ((b : ℝ) ^ 2 * y) := by ring
    linarith
  have hsd : (X.card : ℝ) - Bad.card ≤ (X \ Bad).card := by
    have : (X.card : ℝ) ≤ (X \ Bad).card + Bad.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hN0 2), sub_mul, one_mul]
  linarith

/-- Sequential exclusion of all events. -/
lemma card_XP_bounds (D : Finset (α × α × α × α)) (hD : D ⊆ Evb G H) :
    (1 - 1 / bet b (Fintype.card α) ^ 2) ^ D.card * (Fintype.card α).factorial
        ≤ ((XP D).card : ℝ) ∧
      ((XP D).card : ℝ) ≤ (1 - (1 - 100 * (b : ℝ) ^ 2 / Fintype.card α)
          / (Fintype.card α : ℝ) ^ 2) ^ D.card * (Fintype.card α).factorial := by
  obtain ⟨hb1, hbN, hβN, hβ⟩ := bet_facts hb hN
  set N := Fintype.card α with hNdef
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hbN
  have h1b : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  have hN1 : (1000 : ℝ) ≤ N := by linarith
  have hβ1 : (1 : ℝ) ≤ bet b N := by linarith
  have hhi : 0 ≤ 1 - 1 / bet b N ^ 2 := by
    rw [sub_nonneg, div_le_one (pow_pos hβ 2)]
    exact one_le_pow₀ hβ1
  have hlo : 0 ≤ 1 - (1 - 100 * (b : ℝ) ^ 2 / N) / (N : ℝ) ^ 2 := by
    have h100 : 0 ≤ 100 * (b : ℝ) ^ 2 / N := by positivity
    have : (1 - 100 * (b : ℝ) ^ 2 / N) / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hN0 2)]
      have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    linarith
  induction D using Finset.induction with
  | empty =>
    have : XP (∅ : Finset (α × α × α × α)) = univ := by
      unfold XP; simp
    rw [this, card_univ, Fintype.card_perm, ← hNdef]
    simp
  | insert t D htD ih =>
    obtain ⟨htE, hDE⟩ := insert_subset_iff.1 hD
    obtain ⟨il, iu⟩ := ih hDE
    obtain ⟨p, q, r, s⟩ := t
    have hpq : p ≠ q := (mem_Evb.1 htE).1.ne
    have eu := event_upper hG hH hb hN hDE hpq r s
    have el := event_lower hG hH hb hN hDE htE htD
    rw [← hNdef] at eu el
    set E := (XP D).filter fun π => π p = r ∧ π q = s with hE
    have hsplit : (XP (insert (p, q, r, s) D)).card + E.card = (XP D).card := by
      have h1 : XP (insert (p, q, r, s) D) = (XP D).filter fun π => ¬ (π p = r ∧ π q = s) := by
        ext π
        unfold XP
        simp only [mem_filter, mem_univ, true_and, forall_mem_insert]
        tauto
      rw [h1, hE, add_comm]
      exact card_filter_add_card_filter_not (s := XP D) (fun π => π p = r ∧ π q = s)
    have hR : ((XP (insert (p, q, r, s) D)).card : ℝ) = (XP D).card - E.card := by
      rw [← hsplit]; push_cast; ring
    rw [card_insert_of_notMem htD, hR, pow_succ' (1 - 1 / bet b N ^ 2),
      pow_succ' (1 - (1 - 100 * (b : ℝ) ^ 2 / N) / (N : ℝ) ^ 2), mul_assoc, mul_assoc]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left il hhi) ?_
      rw [sub_mul, one_mul]; linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left iu hlo)
      rw [sub_mul, one_mul]; linarith

end

/-! ## The estimate for two regular graphs -/

section

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {G H : SimpleGraph α} {b : ℕ}

/-- The number of events. -/
lemma card_Evb (hG : ∀ v, (nb G v).card = b) (hH : ∀ v, (nb H v).card = b) :
    2 * (Evb G H).card = (Fintype.card α * b) ^ 2 := by
  have ordered : ∀ K : SimpleGraph α, (∀ v, (nb K v).card = b) →
      ((univ : Finset (α × α)).filter fun p => K.Adj p.1 p.2).card = Fintype.card α * b := by
    intro K hK
    have : ((univ : Finset (α × α)).filter fun p => K.Adj p.1 p.2).card
        = ∑ v, (nb K v).card := by
      unfold nb
      rw [card_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun v _ => (card_filter _ _).symm
    rw [this, sum_congr rfl fun v _ => hK v, sum_const, card_univ, smul_eq_mul]
  set PG := (univ : Finset (α × α)).filter fun p => G.Adj p.1 p.2 with hPG
  set PH := (univ : Finset (α × α)).filter fun p => H.Adj p.1 p.2 with hPH
  set Q := PH.filter fun p => p.1 < p.2 with hQ
  have half : 2 * Q.card = Fintype.card α * b := by
    have e : (PH.filter fun p => ¬ p.1 < p.2).card = Q.card := by
      refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p hp => ?_) (fun p hp => ?_)
        (fun p _ => rfl) (fun p _ => rfl)
      · rw [hPH, mem_filter, mem_filter] at hp
        rw [hQ, hPH, mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, hp.1.2.symm⟩,
          lt_of_le_of_ne (le_of_not_gt hp.2) hp.1.2.ne'⟩
      · rw [hQ, hPH, mem_filter, mem_filter] at hp
        rw [hPH, mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, hp.1.2.symm⟩, not_lt.2 hp.2.le⟩
    have h := card_filter_add_card_filter_not (s := PH) (fun p => p.1 < p.2)
    rw [e, ← hQ, ordered H hH] at h
    omega
  have prod : (Evb G H).card = (Q ×ˢ PG).card := by
    refine card_bij' (fun t _ => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
      (fun z _ => (z.1.1, z.1.2, z.2.1, z.2.2)) (fun t ht => ?_) (fun z hz => ?_)
      (fun t _ => rfl) (fun z _ => rfl)
    · obtain ⟨p, q, r, s⟩ := t
      obtain ⟨h1, h2, h3⟩ := mem_Evb.1 ht
      rw [mem_product, hQ, hPH, hPG, mem_filter, mem_filter, mem_filter]
      exact ⟨⟨⟨mem_univ _, h2⟩, h1⟩, mem_univ _, h3⟩
    · rw [mem_product, hQ, hPH, hPG, mem_filter, mem_filter, mem_filter] at hz
      exact mem_Evb.2 ⟨hz.1.2, hz.1.1.2, hz.2.2⟩
  rw [prod, card_product, ← mul_assoc, half, ordered G hG, sq]

/-- **Two bounded degree graphs are disjoint after a uniform relabelling** with probability
`exp (-b²/2 ± 100 b⁴/N)`. -/
theorem card_disjoint_bounds (hG : ∀ v, (nb G v).card = b) (hH : ∀ v, (nb H v).card = b)
    (hb : 1 ≤ b) (hN : 1000 * b ^ 2 ≤ Fintype.card α) :
    Real.exp (-((b : ℝ) ^ 2 / 2) - 100 * (b : ℝ) ^ 4 / Fintype.card α)
          * (Fintype.card α).factorial
        ≤ (((univ : Finset (Perm α)).filter fun π =>
            ∀ p q, H.Adj p q → ¬ G.Adj (π p) (π q)).card : ℝ) ∧
      (((univ : Finset (Perm α)).filter fun π =>
            ∀ p q, H.Adj p q → ¬ G.Adj (π p) (π q)).card : ℝ)
        ≤ Real.exp (-((b : ℝ) ^ 2 / 2) + 100 * (b : ℝ) ^ 4 / Fintype.card α)
          * (Fintype.card α).factorial := by
  have eset : ((univ : Finset (Perm α)).filter fun π => ∀ p q, H.Adj p q → ¬ G.Adj (π p) (π q))
      = XP (Evb G H) := by
    refine filter_congr fun π _ => ⟨fun h => ?_, fun h p q hpq hg => ?_⟩
    · rintro ⟨p, q, r, s⟩ ht ⟨h1, h2⟩
      obtain ⟨_, hH', hG'⟩ := mem_Evb.1 ht
      dsimp only at h1 h2
      exact h p q hH' (by rw [h1, h2]; exact hG')
    · rcases lt_or_gt_of_ne hpq.ne with hlt | hlt
      · exact h (p, q, π p, π q) (mem_Evb.2 ⟨hlt, hpq, hg⟩) ⟨rfl, rfl⟩
      · exact h (q, p, π q, π p) (mem_Evb.2 ⟨hlt, hpq.symm, hg.symm⟩) ⟨rfl, rfl⟩
  rw [eset]
  obtain ⟨il, iu⟩ := card_XP_bounds (fun v => (hG v).le) (fun v => (hH v).le) hb hN
    (Evb G H) Finset.Subset.rfl
  obtain ⟨hb1, hbN, hβN, hβ⟩ := bet_facts hb hN
  set N := Fintype.card α with hNdef
  set m := (Evb G H).card with hm
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hbN
  have h1b : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  have hN1 : (1000 : ℝ) ≤ N := by linarith
  have hmr : (m : ℝ) = (N : ℝ) ^ 2 * (b : ℝ) ^ 2 / 2 := by
    have h := card_Evb hG hH
    rw [← hNdef, ← hm, mul_pow] at h
    have : (2 : ℝ) * m = (N : ℝ) ^ 2 * (b : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hfac : (0 : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_nonneg _
  have e4 : (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 := by ring
  set c : ℝ := (b : ℝ) ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hfac) il
    set q : ℝ := 1 / bet b N ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 4 / (N : ℝ) ^ 2 := by
      rw [hq, div_le_div_iff₀ (pow_pos hβ 2) (pow_pos hN0 2)]
      have := pow_le_pow_left₀ (by positivity) hβN 2
      linarith [show ((N : ℝ) / 2) ^ 2 = N ^ 2 / 4 by ring]
    have hq2 : q ≤ 1 / 2 := by
      refine hq1.trans ?_
      rw [div_le_iff₀ (pow_pos hN0 2)]
      have := pow_le_pow_left₀ (by norm_num) hN1 2
      linarith [show (1000 : ℝ) ^ 2 = 1000000 by norm_num]
    have h1 : Real.exp (-q - 2 * q ^ 2) ≤ 1 - q := by
      have hp : 0 < 1 - q := by linarith
      have h2 : Real.exp (-(q / (1 - q))) ≤ 1 - q := by
        have := Real.add_one_le_exp (q / (1 - q))
        have e : q / (1 - q) + 1 = (1 - q)⁻¹ := by field_simp; ring
        rw [e] at this
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ hp this
      refine le_trans (Real.exp_le_exp.2 ?_) h2
      have h3 : q / (1 - q) ≤ q + 2 * q ^ 2 := by
        rw [div_le_iff₀ hp]
        nlinarith only [hq0, hq2, mul_nonneg (mul_nonneg hq0 hq0) (show 0 ≤ 1 - 2 * q by linarith)]
      linarith
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 m)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    -- `m q ≤ c/2 + 15 c²/N`
    have k1 : (m : ℝ) * q ≤ c / 2 + 20 * c ^ 2 / N := by
      have e : (m : ℝ) * q = c / 2 * ((N : ℝ) ^ 2 / bet b N ^ 2) := by
        rw [hmr, hq]; ring
      have r : (N : ℝ) ^ 2 / bet b N ^ 2 ≤ 1 + 40 * c / N := by
        rw [div_le_iff₀ (pow_pos hβ 2)]
        have e2 : (1 + 40 * c / N) * bet b N ^ 2
            = (N : ℝ) ^ 2 + (28 * c * N ^ 2 - 444 * c ^ 2 * N + 1440 * c ^ 3) / N := by
          unfold bet; rw [← hc]; field_simp; ring
        rw [e2]
        have : 0 ≤ (28 * c * (N : ℝ) ^ 2 - 444 * c ^ 2 * N + 1440 * c ^ 3) / N := by
          refine div_nonneg ?_ hN0.le
          have h5 : 444 * c ^ 2 * (N : ℝ) ≤ 28 * c * N ^ 2 := by
            have h6 : 444 * c ≤ 28 * (N : ℝ) := by linarith
            have := mul_le_mul_of_nonneg_right h6 (mul_nonneg c0 hN0.le)
            linarith [show 444 * c * (c * (N : ℝ)) = 444 * c ^ 2 * N by ring,
              show 28 * (N : ℝ) * (c * N) = 28 * c * N ^ 2 by ring]
          have : 0 ≤ 1440 * c ^ 3 := by positivity
          linarith
        linarith
      rw [e]
      refine (mul_le_mul_of_nonneg_left r (by positivity)).trans (le_of_eq ?_)
      ring
    have k2 : (m : ℝ) * (2 * q ^ 2) ≤ 80 * c ^ 2 / N := by
      have h2 : (m : ℝ) * (2 * q ^ 2) ≤ m * (2 * (4 / (N : ℝ) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (by
          have := pow_le_pow_left₀ hq0 hq1 2
          linarith) hm0
      refine h2.trans ?_
      have e : (m : ℝ) * (2 * (4 / (N : ℝ) ^ 2) ^ 2) = 16 * c / N ^ 2 := by
        rw [hmr]; field_simp; ring
      rw [e, div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have h3 : 16 * c ≤ 80 * c ^ 2 * N := by
        have h4 : (1 : ℝ) ≤ c * N := one_le_mul_of_one_le_of_one_le h1b (by linarith)
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (show (0:ℝ) ≤ 80 by norm_num) c0)
        linarith [show 80 * c * (c * (N : ℝ)) = 80 * c ^ 2 * N by ring]
      have := mul_le_mul_of_nonneg_right h3 hN0.le
      linarith [show 80 * c ^ 2 * (N : ℝ) * N = 80 * c ^ 2 * N ^ 2 by ring]
    have e : (m : ℝ) * (-q - 2 * q ^ 2) = -((m : ℝ) * q) - m * (2 * q ^ 2) := by ring
    have e5 : 100 * c ^ 2 / (N : ℝ) = 20 * c ^ 2 / N + 80 * c ^ 2 / N := by ring
    rw [e, e4, e5]
    linarith
  · refine le_trans iu (mul_le_mul_of_nonneg_right ?_ hfac)
    set q : ℝ := (1 - 100 * c / N) / (N : ℝ) ^ 2 with hq
    have h1 : 0 ≤ 1 - q := by
      have h100 : 0 ≤ 100 * c / N := by positivity
      have : q ≤ 1 := by
        rw [hq, div_le_one (pow_pos hN0 2)]
        have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by linarith)
        linarith
      linarith
    have h2 : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q); linarith
    refine le_trans (pow_le_pow_left₀ h1 h2 m) ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have e : (m : ℝ) * (-q) = -(c / 2) + 50 * c ^ 2 / N := by
      rw [hmr, hq]; field_simp; ring
    rw [e, e4]
    have : 50 * c ^ 2 / (N : ℝ) ≤ 100 * c ^ 2 / N :=
      div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg c]) hN0.le
    linarith

end

end OneFactorizations.Common
