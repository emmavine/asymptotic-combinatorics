module

public import Mathlib

@[expose] public section

/-!
# Uniform perfect matchings on a vertex set: counting, switching, avoidance

`mOn S` is the finset of perfect matchings of the complete graph on `S`, encoded as involutions
of the ambient type whose support is exactly `S`.

* `card_mOn`: `(|S|-1)!!` for even `|S|`, `0` otherwise;
* `edge_estimate`: if the forbidden relation `B` has degree `≤ l` and `8(l+1) ≤ |S|`,
  an allowed edge has probability `1/|S| ± 4(l+1)/|S|²` in a uniform matching avoiding `B`;
* `avoid_estimate`: the probability of avoiding a set `E` of edges of maximal degree
  `≤ l` is `exp (-|E|/|S| ± 5(l+1)²/|S|)`.

Everything is stated in counting form (no positivity assumption is needed).
-/

namespace OneFactorizations.Common

open Finset Equiv
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Perfect matchings on `S`: involutions moving exactly the points of `S`. -/
def mOn (S : Finset α) : Finset (Perm α) :=
  univ.filter fun σ => (∀ v, σ (σ v) = v) ∧ ∀ v, σ v ≠ v ↔ v ∈ S

lemma mem_mOn {S : Finset α} {σ : Perm α} :
    σ ∈ mOn S ↔ (∀ v, σ (σ v) = v) ∧ ∀ v, σ v ≠ v ↔ v ∈ S := by
  simp [mOn]

lemma mOn_apply_mem {S : Finset α} {σ : Perm α} (h : σ ∈ mOn S) {v : α} (hv : v ∈ S) :
    σ v ∈ S := by
  rw [mem_mOn] at h
  refine (h.2 _).1 ?_
  rw [h.1]
  exact ((h.2 v).2 hv).symm

lemma mOn_eq_iff {S : Finset α} {σ : Perm α} (h : σ ∈ mOn S) {x y : α} : σ x = y ↔ σ y = x := by
  rw [mem_mOn] at h
  constructor
  · rintro rfl; exact h.1 x
  · rintro rfl; exact h.1 y

/-! ## Counting -/

lemma swap_mul_mem {S : Finset α} {σ : Perm α} (h : σ ∈ mOn S) {x y : α} (hxy : x ≠ y)
    (hx : x ∈ S) (hσ : σ x = y) : swap x y * σ ∈ mOn (S \ {x, y}) := by
  have hy : σ y = x := (mOn_eq_iff h).1 hσ
  rw [mem_mOn] at h ⊢
  have key : ∀ v, (swap x y * σ) v = if v = x ∨ v = y then v else σ v := by
    intro v
    rw [Perm.mul_apply]
    split_ifs with hv
    · rcases hv with rfl | rfl
      · rw [hσ, swap_apply_right]
      · rw [hy, swap_apply_left]
    · rw [not_or] at hv
      refine swap_apply_of_ne_of_ne (fun e => hv.2 ?_) (fun e => hv.1 ?_)
      · rw [← h.1 v, e, hσ]
      · rw [← h.1 v, e, hy]
  have out : ∀ v, ¬(v = x ∨ v = y) → ¬(σ v = x ∨ σ v = y) := by
    intro v hv h'
    rw [not_or] at hv
    rcases h' with e | e
    · exact hv.2 (by rw [← h.1 v, e, hσ])
    · exact hv.1 (by rw [← h.1 v, e, hy])
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [key, key]
    by_cases hv : v = x ∨ v = y
    · simp [hv]
    · simp [hv, out v hv, h.1]
  · rw [key, mem_sdiff, mem_insert, mem_singleton]
    by_cases hv : v = x ∨ v = y
    · simp [hv]
    · simp [hv, h.2]

lemma swap_mul_mem' {S : Finset α} {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    {τ : Perm α} (h : τ ∈ mOn (S \ {x, y})) :
    swap x y * τ ∈ mOn S ∧ (swap x y * τ) x = y := by
  rw [mem_mOn] at h ⊢
  have fx : τ x = x := by
    by_contra hc
    have := (h.2 x).1 hc
    simp at this
  have fy : τ y = y := by
    by_contra hc
    have := (h.2 y).1 hc
    simp at this
  have out : ∀ v, v ≠ x → v ≠ y → τ v ≠ x ∧ τ v ≠ y := by
    intro v h1 h2
    constructor <;> intro e
    · exact h1 (by rw [← h.1 v, e, fx])
    · exact h2 (by rw [← h.1 v, e, fy])
  have key : ∀ v, (swap x y * τ) v = if v = x then y else if v = y then x else τ v := by
    intro v
    rw [Perm.mul_apply]
    split_ifs with h1 h2
    · rw [h1, fx, swap_apply_left]
    · rw [h2, fy, swap_apply_right]
    · exact swap_apply_of_ne_of_ne (out v h1 h2).1 (out v h1 h2).2
  refine ⟨⟨fun v => ?_, fun v => ?_⟩, by rw [key]; simp⟩
  · rw [key, key]
    by_cases h1 : v = x
    · subst h1; simp [hxy.symm]
    by_cases h2 : v = y
    · subst h2; simp [hxy.symm]
    simp [h1, h2, (out v h1 h2).1, (out v h1 h2).2, h.1]
  · rw [key]
    by_cases h1 : v = x
    · subst h1; simp [hxy.symm, hx]
    by_cases h2 : v = y
    · subst h2; simp [h1, hxy, hy]
    simp [h1, h2, h.2]

lemma card_mOn_edge {S : Finset α} {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    ((mOn S).filter fun σ => σ x = y).card = (mOn (S \ {x, y})).card := by
  refine card_bij' (fun σ _ => swap x y * σ) (fun τ _ => swap x y * τ) (fun σ hσ => ?_)
    (fun τ hτ => ?_) (fun σ _ => swap_mul_self_mul x y σ) (fun τ _ => swap_mul_self_mul x y τ)
  · rw [mem_filter] at hσ
    exact swap_mul_mem hσ.1 hxy hx hσ.2
  · exact mem_filter.2 (swap_mul_mem' hxy hx hy hτ)

lemma mOn_empty : mOn (∅ : Finset α) = {1} := by
  ext σ
  rw [mem_mOn, mem_singleton]
  constructor
  · intro h
    ext v
    by_contra hc
    exact absurd ((h.2 v).1 hc) (notMem_empty v)
  · rintro rfl; simp

theorem card_mOn (S : Finset α) :
    (mOn S).card = if Even S.card then (S.card - 1).doubleFactorial else 0 := by
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [card_empty] at hm; subst hm
      rw [mOn_empty]; rfl
    have hsum : (mOn S).card = ∑ y ∈ S.erase x, ((mOn S).filter fun σ => σ x = y).card := by
      refine card_eq_sum_card_fiberwise fun σ hσ => ?_
      rw [mem_coe] at hσ ⊢
      exact mem_erase.2 ⟨((mem_mOn.1 hσ).2 x).2 hx, mOn_apply_mem hσ hx⟩
    have h1 : 0 < m := hm ▸ card_pos.2 ⟨x, hx⟩
    have hterm : ∀ y ∈ S.erase x, ((mOn S).filter fun σ => σ x = y).card =
        if Even (m - 2) then (m - 2 - 1).doubleFactorial else 0 := by
      intro y hy
      rw [mem_erase] at hy
      have hc : (S \ {x, y}).card = m - 2 := by
        rw [card_sdiff_of_subset, hm, card_pair hy.1.symm]
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hx, hy.2]
      rw [card_mOn_edge hy.1.symm hx hy.2]
      have : 1 < m := hm ▸ one_lt_card.2 ⟨x, hx, y, hy.2, hy.1.symm⟩
      exact ih (m - 2) (by omega) _ hc
    rw [hsum, sum_congr rfl hterm, sum_const, card_erase_of_mem hx, hm, smul_eq_mul]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      subst this; simp
    have he : Even (m - 2) ↔ Even m := by
      rw [Nat.even_sub h2]; simp
    by_cases hE : Even m
    · rw [if_pos (he.2 hE), if_pos hE]
      rcases Nat.lt_or_ge m 3 with h3 | h3
      · have : m = 2 := by omega
        subst this; rfl
      have e : m - 1 = (m - 2 - 1) + 2 := by
        obtain ⟨r, hr⟩ := hE; omega
      conv_rhs => rw [e, Nat.doubleFactorial_add_two]
      rw [← e]
    · rw [if_neg (fun h => hE (he.1 h)), if_neg hE, mul_zero]

/-! ## Switching -/

/-- Conjugation by the transposition `(a b)`. -/
def sw (a b : α) (σ : Perm α) : Perm α := swap a b * σ * swap a b

lemma sw_apply (a b : α) (σ : Perm α) (v : α) : sw a b σ v = swap a b (σ (swap a b v)) := rfl

lemma sw_sw (a b : α) (σ : Perm α) : sw a b (sw a b σ) = σ := by
  ext v; simp [sw_apply]

lemma sw_mem {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) {σ : Perm α} (h : σ ∈ mOn S) :
    sw a b σ ∈ mOn S := by
  rw [mem_mOn] at h ⊢
  refine ⟨fun v => by simp [sw_apply, h.1], fun v => ?_⟩
  have : sw a b σ v ≠ v ↔ σ (swap a b v) ≠ swap a b v := by
    rw [sw_apply, not_iff_not, swap_apply_eq_iff]
  rw [this, h.2]
  rcases eq_or_ne v a with rfl | h1
  · simp [ha, hb]
  rcases eq_or_ne v b with rfl | h2
  · simp [ha, hb]
  rw [swap_apply_of_ne_of_ne h1 h2]

/-- Matchings on `S` avoiding the forbidden relation `B`. -/
def avB (S : Finset α) (B : α → α → Prop) : Finset (Perm α) :=
  (mOn S).filter fun σ => ∀ v, ¬ B v (σ v)

lemma mem_avB {S : Finset α} {B : α → α → Prop} {σ : Perm α} :
    σ ∈ avB S B ↔ σ ∈ mOn S ∧ ∀ v, ¬ B v (σ v) := by
  simp [avB]

variable {S : Finset α} {B : α → α → Prop} {x y : α} {l : ℕ}

/-- To check that a switched matching avoids `B`, it is enough to check one end of each new edge. -/
lemma avoid_sw {a b : α} {σ : Perm α} (hs : ∀ v w, B v w → B w v) {τ : Perm α}
    (hτ : τ ∈ mOn S) (hσ : ∀ v, ¬ B v (σ v)) {p q : α} (hp : ¬ B p (τ p)) (hq : ¬ B q (τ q))
    (other : ∀ v, v ≠ p → v ≠ τ p → v ≠ q → v ≠ τ q → τ v = σ v) (_ : τ = sw a b σ) :
    ∀ v, ¬ B v (τ v) := by
  intro v h
  have inv := (mem_mOn.1 hτ).1
  by_cases h1 : v = p
  · exact hp (h1 ▸ h)
  by_cases h2 : v = τ p
  · rw [h2, inv] at h
    exact hp (hs _ _ h)
  by_cases h3 : v = q
  · exact hq (h3 ▸ h)
  by_cases h4 : v = τ q
  · rw [h4, inv] at h
    exact hq (hs _ _ h)
  rw [other v h1 h2 h3 h4] at h
  exact hσ v h

lemma switch_one (hs : ∀ v w, B v w → B w v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    ((avB S B).filter fun σ => σ x = y).card * (S.card - 2 - 2 * l)
      ≤ ((avB S B).filter fun σ => σ x ≠ y).card := by
  set good : Perm α → Finset α := fun σ =>
    S \ ({x, y} ∪ S.filter (B x) ∪ (S.filter (B y)).image σ) with hg
  have hgood : ∀ σ, S.card - 2 - 2 * l ≤ (good σ).card := by
    intro σ
    refine le_trans ?_ (le_card_sdiff _ _)
    have h1 := card_union_le ({x, y} ∪ S.filter (B x)) ((S.filter (B y)).image σ)
    have h2 := card_union_le {x, y} (S.filter (B x))
    have h3 := card_image_le (s := S.filter (B y)) (f := σ)
    have h4 := hdeg x
    have h5 := hdeg y
    have h6 := card_le_two (a := x) (b := y)
    omega
  have h1 : ((avB S B).filter fun σ => σ x = y).card * (S.card - 2 - 2 * l)
      ≤ (((avB S B).filter fun σ => σ x = y).sigma good).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hgood σ
  refine h1.trans (card_le_card_of_injOn (fun z => sw y z.2 z.1) (fun z hz => ?_)
    (fun a ha b hb h => ?_))
  all_goals
    have key : ∀ z : (_ : Perm α) × α, z ∈ ((avB S B).filter fun σ => σ x = y).sigma good →
        z.1 ∈ mOn S ∧ (∀ v, ¬ B v (z.1 v)) ∧ z.1 x = y ∧ z.2 ∈ S ∧ z.2 ≠ x ∧ z.2 ≠ y ∧
          ¬ B x z.2 ∧ ¬ B y (z.1 z.2) ∧ sw y z.2 z.1 x = z.2 := by
      rintro ⟨σ, u⟩ hz
      rw [mem_sigma, mem_filter, mem_avB] at hz
      obtain ⟨⟨⟨hm, hav⟩, hσx⟩, hu⟩ := hz
      simp only [hg, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hu
      obtain ⟨huS, ⟨⟨hux, huy⟩, hBx⟩, himg⟩ := hu
      dsimp only
      refine ⟨hm, hav, hσx, huS, hux, huy, fun h => hBx (mem_filter.2 ⟨huS, h⟩), fun h => ?_, ?_⟩
      · exact himg (mem_image.2 ⟨σ u, mem_filter.2 ⟨mOn_apply_mem hm huS, h⟩, (mem_mOn.1 hm).1 u⟩)
      · rw [sw_apply, swap_apply_of_ne_of_ne hxy (Ne.symm hux), hσx, swap_apply_left]
  · obtain ⟨hm, hav, hσx, huS, hux, huy, hBx, hBy, htx⟩ := key z hz
    obtain ⟨σ, u⟩ := z
    dsimp only at hm hav hσx huS hux huy hBx hBy htx ⊢
    have hmem : sw y u σ ∈ mOn S := sw_mem hy huS hm
    have inv := (mem_mOn.1 hm).1
    have moves : σ u ≠ u := ((mem_mOn.1 hm).2 u).2 huS
    have huy' : σ u ≠ y := fun e => hux (by rw [← inv u, e, ← hσx, inv])
    have hσy : σ y = x := by rw [← hσx, inv]
    have hty : sw y u σ y = σ u := by
      rw [sw_apply, swap_apply_left, swap_apply_of_ne_of_ne huy' moves]
    rw [mem_coe, mem_filter, mem_avB]
    refine ⟨⟨hmem, ?_⟩, by rw [htx]; exact huy⟩
    refine avoid_sw (a := y) (b := u) (p := x) (q := y) hs hmem hav (by rwa [htx])
      (by rwa [hty]) (fun v h1 h2 h3 h4 => ?_) rfl
    rw [htx] at h2
    rw [hty] at h4
    have a1 : σ v ≠ y := fun e => h1 (by rw [← inv v, e, hσy])
    have a2 : σ v ≠ u := fun e => h4 (by rw [← e, inv])
    rw [sw_apply, swap_apply_of_ne_of_ne h3 h2, swap_apply_of_ne_of_ne a1 a2]
  · have k1 := (key a ha).2.2.2.2.2.2.2.2
    have k2 := (key b hb).2.2.2.2.2.2.2.2
    obtain ⟨σ, u⟩ := a
    obtain ⟨σ', u'⟩ := b
    dsimp only at h k1 k2
    have hu : u = u' := by rw [← k1, ← k2, h]
    subst hu
    have := congrArg (sw y u) h
    rw [sw_sw, sw_sw] at this
    rw [this]

lemma switch_bad (hs : ∀ v w, B v w → B w v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => B (σ x) (σ y)).card
        * (S.card - 4 - 2 * l)
      ≤ ((avB S B).filter fun σ => σ x ≠ y).card * l := by
  set F := (avB S B).filter fun σ => σ x ≠ y with hF
  set bad := F.filter fun σ => B (σ x) (σ y) with hbad
  set good : Perm α → Finset α := fun σ =>
    S \ ({x, y, σ x, σ y} ∪ S.filter (B y) ∪ (S.filter (B (σ y))).image σ) with hg
  have hgood : ∀ σ, S.card - 4 - 2 * l ≤ (good σ).card := by
    intro σ
    refine le_trans ?_ (le_card_sdiff _ _)
    have h1 := card_union_le ({x, y, σ x, σ y} ∪ S.filter (B y)) ((S.filter (B (σ y))).image σ)
    have h2 := card_union_le {x, y, σ x, σ y} (S.filter (B y))
    have h3 := card_image_le (s := S.filter (B (σ y))) (f := σ)
    have h4 := hdeg y
    have h5 := hdeg (σ y)
    have h6 := card_le_four (a := x) (b := y) (c := σ x) (d := σ y)
    omega
  have h1 : bad.card * (S.card - 4 - 2 * l) ≤ (bad.sigma good).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hgood σ
  have h2 : (F.sigma fun σ => S.filter (B (σ x))).card ≤ F.card * l := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => hdeg _
  refine h1.trans (le_trans ?_ h2)
  have key : ∀ z : (_ : Perm α) × α, z ∈ bad.sigma good →
      z.1 ∈ mOn S ∧ (∀ v, ¬ B v (z.1 v)) ∧ z.1 x ≠ y ∧ B (z.1 x) (z.1 y) ∧ z.2 ∈ S ∧
        z.2 ≠ x ∧ z.2 ≠ y ∧ z.2 ≠ z.1 x ∧ z.2 ≠ z.1 y ∧ ¬ B y z.2 ∧ ¬ B (z.1 y) (z.1 z.2) ∧
        sw (z.1 y) z.2 z.1 y = z.2 ∧ sw (z.1 y) z.2 z.1 x = z.1 x := by
    rintro ⟨σ, w⟩ hz
    rw [mem_sigma, hbad, mem_filter, hF, mem_filter, mem_avB] at hz
    obtain ⟨⟨⟨⟨hm, hav⟩, hσx⟩, hB⟩, hw⟩ := hz
    simp only [hg, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hw
    obtain ⟨hwS, ⟨⟨hwx, hwy, hwu, hwv⟩, hBy⟩, himg⟩ := hw
    have inv := (mem_mOn.1 hm).1
    have hvx : σ y ≠ x := fun e => hσx (by rw [← e, inv])
    have hvy : σ y ≠ y := ((mem_mOn.1 hm).2 y).2 hy
    have huv : σ x ≠ σ y := fun e => hxy (σ.injective e)
    dsimp only
    refine ⟨hm, hav, hσx, hB, hwS, hwx, hwy, hwu, hwv,
      fun h => hBy (mem_filter.2 ⟨hwS, h⟩), fun h => ?_, ?_, ?_⟩
    · exact himg (mem_image.2 ⟨σ w, mem_filter.2 ⟨mOn_apply_mem hm hwS, h⟩, inv w⟩)
    · rw [sw_apply, swap_apply_of_ne_of_ne hvy.symm (Ne.symm hwy), swap_apply_left]
    · rw [sw_apply, swap_apply_of_ne_of_ne hvx.symm (Ne.symm hwx),
        swap_apply_of_ne_of_ne huv (Ne.symm hwu)]
  refine card_le_card_of_injOn (fun z => ⟨sw (z.1 y) z.2 z.1, z.1 y⟩) (fun z hz => ?_)
    (fun a ha b hb h => ?_)
  · obtain ⟨hm, hav, hσx, hB, hwS, hwx, hwy, hwu, hwv, hBy, hBv, hty, htx⟩ := key z hz
    obtain ⟨σ, w⟩ := z
    dsimp only at hm hav hσx hB hwS hwx hwy hwu hwv hBy hBv hty htx ⊢
    have inv := (mem_mOn.1 hm).1
    have hvS : σ y ∈ S := mOn_apply_mem hm hy
    have hmem : sw (σ y) w σ ∈ mOn S := sw_mem hvS hwS hm
    have hvy : σ y ≠ y := ((mem_mOn.1 hm).2 y).2 hy
    have moves : σ w ≠ w := ((mem_mOn.1 hm).2 w).2 hwS
    have hzv : σ w ≠ σ y := fun e => hwy (σ.injective e)
    have htv : sw (σ y) w σ (σ y) = σ w := by
      rw [sw_apply, swap_apply_left, swap_apply_of_ne_of_ne hzv moves]
    rw [mem_coe, mem_sigma]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hF, mem_filter, mem_avB]
      refine ⟨⟨hmem, ?_⟩, by rw [htx]; exact hσx⟩
      refine avoid_sw (a := σ y) (b := w) (p := y) (q := σ y) hs hmem hav (by rwa [hty])
        (by rwa [htv]) (fun v h1 h2 h3 h4 => ?_) rfl
      rw [hty] at h2
      rw [htv] at h4
      have a1 : σ v ≠ σ y := fun e => h1 (σ.injective e)
      have a2 : σ v ≠ w := fun e => h4 (by rw [← e, inv])
      rw [sw_apply, swap_apply_of_ne_of_ne h3 h2, swap_apply_of_ne_of_ne a1 a2]
    · rw [htx]; exact mem_filter.2 ⟨hvS, hB⟩
  · have k1 := (key a ha).2.2.2.2.2.2.2.2.2.2.2.1
    have k2 := (key b hb).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨σ, w⟩ := a
    obtain ⟨σ', w'⟩ := b
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : σ y = σ' y := eq_of_heq h2
    dsimp only at h1 k1 k2
    have hw : w = w' := by rw [← k1, ← k2, h1]
    subst hw
    rw [← h2'] at h1
    have := congrArg (sw (σ y) w) h1
    rw [sw_sw, sw_sw] at this
    rw [this]

lemma switch_back (hs : ∀ v w, B v w → B w v)
    (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) (hB : ¬ B x y) :
    (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ x) (σ y)).card
      ≤ ((avB S B).filter fun σ => σ x = y).card * (S.card - 2) := by
  set good := ((avB S B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ x) (σ y) with hgood
  have h2 : (((avB S B).filter fun σ => σ x = y) ×ˢ (S \ {x, y})).card
      = ((avB S B).filter fun σ => σ x = y).card * (S.card - 2) := by
    rw [card_product, card_sdiff_of_subset, card_pair hxy]
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hx, hy]
  rw [← h2]
  have key : ∀ τ ∈ good, τ ∈ mOn S ∧ (∀ v, ¬ B v (τ v)) ∧ τ x ≠ y ∧ ¬ B (τ x) (τ y) ∧
      τ x ∈ S ∧ τ x ≠ x ∧ sw y (τ x) τ x = y := by
    intro τ hτ
    rw [hgood, mem_filter, mem_filter, mem_avB] at hτ
    obtain ⟨⟨⟨hm, hav⟩, hτx⟩, hnB⟩ := hτ
    have hux : τ x ≠ x := ((mem_mOn.1 hm).2 x).2 hx
    refine ⟨hm, hav, hτx, hnB, mOn_apply_mem hm hx, hux, ?_⟩
    rw [sw_apply, swap_apply_of_ne_of_ne hxy (Ne.symm hux), swap_apply_right]
  refine card_le_card_of_injOn (fun τ => (sw y (τ x) τ, τ x)) (fun τ hτ => ?_)
    (fun a ha b hb h => ?_)
  · obtain ⟨hm, hav, hτx, hnB, huS, hux, hsx⟩ := key τ hτ
    have inv := (mem_mOn.1 hm).1
    have hmem : sw y (τ x) τ ∈ mOn S := sw_mem hy huS hm
    have hvy : τ y ≠ y := ((mem_mOn.1 hm).2 y).2 hy
    have hvu : τ y ≠ τ x := fun e => hxy (τ.injective e).symm
    have hsu : sw y (τ x) τ (τ x) = τ y := by
      rw [sw_apply, swap_apply_right, swap_apply_of_ne_of_ne hvy hvu]
    rw [mem_coe, mem_product, mem_filter, mem_avB, mem_sdiff, mem_insert, mem_singleton, not_or]
    refine ⟨⟨⟨hmem, ?_⟩, hsx⟩, huS, hux, hτx⟩
    refine avoid_sw (a := y) (b := τ x) (p := x) (q := τ x) hs hmem hav (by rwa [hsx])
      (by rwa [hsu]) (fun v h1 h2 h3 h4 => ?_) rfl
    rw [hsx] at h2
    rw [hsu] at h4
    have a1 : τ v ≠ y := fun e => h4 (by rw [← e, inv])
    have a2 : τ v ≠ τ x := fun e => h1 (τ.injective e)
    rw [sw_apply, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne a1 a2]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    have := congrArg (sw y (b x)) h1
    rwa [sw_sw, sw_sw] at this

/-- Probability of an allowed edge in a uniform matching avoiding `B`. -/
theorem edge_estimate (hs : ∀ v w, B v w → B w v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) ≤ S.card) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    (((avB S B).filter fun σ => σ x = y).card : ℝ)
        ≤ (1 / S.card + 4 * (l + 1) / (S.card : ℝ) ^ 2) * (avB S B).card ∧
      (¬ B x y → (1 / S.card - 4 * (l + 1) / (S.card : ℝ) ^ 2) * (avB S B).card
        ≤ (((avB S B).filter fun σ => σ x = y).card : ℝ)) := by
  have c1 := switch_one hs hdeg hxy hx hy
  have c2 := switch_bad hs hdeg hxy hx hy
  have c3 := switch_back (S := S) (B := B) hs hxy hx hy
  have hT : ((avB S B).filter fun σ => σ x = y).card + ((avB S B).filter fun σ => σ x ≠ y).card
      = (avB S B).card := card_filter_add_card_filter_not (s := avB S B) (fun σ => σ x = y)
  have hF : (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => B (σ x) (σ y)).card +
      (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ x) (σ y)).card
      = ((avB S B).filter fun σ => σ x ≠ y).card :=
    card_filter_add_card_filter_not
      (s := (avB S B).filter fun σ => σ x ≠ y) (fun σ => B (σ x) (σ y))
  rw [← hT]
  set E := ((avB S B).filter fun σ => σ x = y).card
  set F := ((avB S B).filter fun σ => σ x ≠ y).card
  set Bd := (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => B (σ x) (σ y)).card
  set Gd := (((avB S B).filter fun σ => σ x ≠ y).filter fun σ => ¬ B (σ x) (σ y)).card
  set m := S.card
  have m2 : ((m - 2 - 2 * l : ℕ) : ℝ) = (m : ℝ) - 2 - 2 * l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have m4 : ((m - 4 - 2 * l : ℕ) : ℝ) = (m : ℝ) - 4 - 2 * l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have m3 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have d1 : (E : ℝ) * ((m : ℝ) - 2 - 2 * l) ≤ F := by rw [← m2]; exact_mod_cast c1
  have d2 : (Bd : ℝ) * ((m : ℝ) - 4 - 2 * l) ≤ F * l := by rw [← m4]; exact_mod_cast c2
  have dF : (Bd : ℝ) + Gd = F := by exact_mod_cast hF
  have hmr : 8 * ((l : ℝ) + 1) ≤ m := by exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) < m := by linarith
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have up : (1 / (m : ℝ) + 4 * (l + 1) / (m : ℝ) ^ 2) = ((m : ℝ) + 4 * (l + 1)) / m ^ 2 := by
    field_simp
  have lw : (1 / (m : ℝ) - 4 * (l + 1) / (m : ℝ) ^ 2) = ((m : ℝ) - 4 * (l + 1)) / m ^ 2 := by
    field_simp
  push_cast
  constructor
  · rw [up, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : (E : ℝ) * ((m : ℝ) - 1 - 2 * l) ≤ E + F := by linarith
    have h2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 4 * (l + 1)) * ((m : ℝ) - 1 - 2 * l) := by
      nlinarith [mul_le_mul_of_nonneg_left hmr (show (0 : ℝ) ≤ 2 * l + 3 by positivity)]
    calc (E : ℝ) * (m : ℝ) ^ 2 ≤ E * (((m : ℝ) + 4 * (l + 1)) * ((m : ℝ) - 1 - 2 * l)) :=
          mul_le_mul_of_nonneg_left h2 hE
      _ = ((m : ℝ) + 4 * (l + 1)) * (E * ((m : ℝ) - 1 - 2 * l)) := by ring
      _ ≤ ((m : ℝ) + 4 * (l + 1)) * (E + F) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro hB
    have d3 : (Gd : ℝ) ≤ E * ((m : ℝ) - 2) := by rw [← m3]; exact_mod_cast c3 hB
    rw [lw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hb : (0 : ℝ) < (m : ℝ) - 4 - 2 * l := by linarith
    have ha : (0 : ℝ) < (m : ℝ) - 4 - 3 * l := by linarith
    have h1 : (F : ℝ) * ((m : ℝ) - 4 - 3 * l) ≤ E * ((m : ℝ) - 2) * ((m : ℝ) - 4 - 2 * l) := by
      have h3 := mul_le_mul_of_nonneg_right d3 hb.le
      have e : (F : ℝ) * ((m : ℝ) - 4 - 3 * l) =
          Gd * ((m : ℝ) - 4 - 2 * l) + (Bd * ((m : ℝ) - 4 - 2 * l) - F * l) := by
        rw [← dF]; ring
      linarith
    have h2 : ((E : ℝ) + F) * ((m : ℝ) - 4 - 3 * l) ≤
        E * ((m : ℝ) ^ 2 - (5 + 2 * l) * m + 4 + l) := by
      have e : (E : ℝ) * ((m : ℝ) ^ 2 - (5 + 2 * l) * m + 4 + l) =
          E * ((m : ℝ) - 2) * ((m : ℝ) - 4 - 2 * l) + E * ((m : ℝ) - 4 - 3 * l) := by ring
      linarith
    have h3 : ((m : ℝ) - 4 * (l + 1)) * ((m : ℝ) ^ 2 - (5 + 2 * l) * m + 4 + l)
        ≤ ((m : ℝ) - 4 - 3 * l) * m ^ 2 := by
      have k1 := mul_le_mul_of_nonneg_left hmr
        (show (0 : ℝ) ≤ (5 + 3 * l) * m by positivity)
      nlinarith [mul_nonneg hl hm0.le, mul_nonneg (mul_nonneg hl hl) hm0.le,
        mul_nonneg hl hl]
    have h4 : (0 : ℝ) ≤ (m : ℝ) - 4 * (l + 1) := by linarith
    refine le_of_mul_le_mul_right ?_ ha
    calc ((m : ℝ) - 4 * (l + 1)) * (E + F) * ((m : ℝ) - 4 - 3 * l)
        = ((m : ℝ) - 4 * (l + 1)) * ((E + F) * ((m : ℝ) - 4 - 3 * l)) := by ring
      _ ≤ ((m : ℝ) - 4 * (l + 1)) * (E * ((m : ℝ) ^ 2 - (5 + 2 * l) * m + 4 + l)) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = E * (((m : ℝ) - 4 * (l + 1)) * ((m : ℝ) ^ 2 - (5 + 2 * l) * m + 4 + l)) := by ring
      _ ≤ E * (((m : ℝ) - 4 - 3 * l) * m ^ 2) := mul_le_mul_of_nonneg_left h3 hE
      _ = E * (m : ℝ) ^ 2 * ((m : ℝ) - 4 - 3 * l) := by ring

/-! ## Avoiding a set of edges -/

/-- Matchings on `S` using no edge of `E`. -/
def avE (S : Finset α) (E : Finset (Sym2 α)) : Finset (Perm α) := avB S fun v w => s(v, w) ∈ E

/-- Handshake: twice the number of edges is at most `|S|` times the maximal degree. -/
lemma two_mul_card_le {E : Finset (Sym2 α)} (hd : ∀ e ∈ E, ¬ e.IsDiag)
    (hS : ∀ e ∈ E, ∀ v ∈ e, v ∈ S) (hdeg : ∀ v, (S.filter fun w => s(v, w) ∈ E).card ≤ l) :
    2 * E.card ≤ S.card * l := by
  set P := (S ×ˢ S).filter fun p => s(p.1, p.2) ∈ E with hP
  have h1 : P.card = ∑ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card :=
    card_eq_sum_card_fiberwise fun p hp => (mem_filter.1 hp).2
  have h2 : ∀ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hd _ he h
      have ha := hS _ he a (Sym2.mem_mk_left _ _)
      have hb := hS _ he b (Sym2.mem_mk_right _ _)
      have : P.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        simp only [hP, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb⟩, he⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hb, ha⟩, by rwa [Sym2.eq_swap]⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [this, card_pair]
      simp [hab]
  have h3 : P.card ≤ S.card * l := by
    have : P.card = ∑ v ∈ S, (S.filter fun w => s(v, w) ∈ E).card := by
      rw [hP, card_filter, sum_product]
      exact sum_congr rfl fun v _ => (card_filter _ _).symm
    rw [this, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => hdeg v
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h1
  omega

/-- Avoiding a set of edges of maximal degree `≤ l`. -/
theorem avoid_estimate (E : Finset (Sym2 α)) (hd : ∀ e ∈ E, ¬ e.IsDiag)
    (hS : ∀ e ∈ E, ∀ v ∈ e, v ∈ S) (hdeg : ∀ v, (S.filter fun w => s(v, w) ∈ E).card ≤ l)
    (hm : 8 * (l + 1) ≤ S.card) :
    Real.exp (-((E.card : ℝ) / S.card) - 5 * (l + 1) ^ 2 / S.card) * (mOn S).card
        ≤ (avE S E).card ∧
      ((avE S E).card : ℝ) ≤
        Real.exp (-((E.card : ℝ) / S.card) + 5 * (l + 1) ^ 2 / S.card) * (mOn S).card := by
  set m : ℝ := (S.card : ℝ) with hmdef
  have hmr : 8 * ((l : ℝ) + 1) ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := 9 * (l + 1) / m ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have main : ∀ F : Finset (Sym2 α), F ⊆ E →
      Real.exp (F.card * (-(1 / m) - δ)) * (mOn S).card ≤ (avE S F).card ∧
      ((avE S F).card : ℝ) ≤ Real.exp (F.card * (-(1 / m) + δ)) * (mOn S).card := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      have : avE S (∅ : Finset (Sym2 α)) = mOn S := by
        ext σ; simp [avE, avB]
      simp [this]
    | insert e F heF ih =>
      intro hsub
      obtain ⟨heE, hFE⟩ := insert_subset_iff.1 hsub
      obtain ⟨il, iu⟩ := ih hFE
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hd _ heE h
        have ha := hS _ heE a (Sym2.mem_mk_left _ _)
        have hb := hS _ heE b (Sym2.mem_mk_right _ _)
        have hdegF : ∀ v, (S.filter fun w => s(v, w) ∈ F).card ≤ l := fun v =>
          (card_le_card (monotone_filter_right S fun w _ h => hFE h)).trans (hdeg v)
        have hsym : ∀ v w : α, s(v, w) ∈ F → s(w, v) ∈ F := fun v w h => by
          rwa [Sym2.eq_swap]
        obtain ⟨eu, el⟩ := edge_estimate (B := fun v w => s(v, w) ∈ F) hsym (fun v => by convert hdegF v) hm hab ha hb
        replace el := el heF
        change _ ≤ _ * ((avE S F).card : ℝ) at eu
        change _ * ((avE S F).card : ℝ) ≤ _ at el
        set X := (avE S F).filter fun σ => σ a = b with hX
        change (X.card : ℝ) ≤ _ at eu
        change _ ≤ (X.card : ℝ) at el
        have hsplit : (avE S (insert s(a, b) F)).card + X.card = (avE S F).card := by
          have h1 : avE S (insert s(a, b) F) = (avE S F).filter fun σ => ¬ σ a = b := by
            ext σ
            simp only [avE, avB, mem_filter, mem_insert, not_or]
            constructor
            · rintro ⟨hσ, h⟩
              exact ⟨⟨hσ, fun v => (h v).2⟩, fun e => (h a).1 (by rw [e])⟩
            · rintro ⟨⟨hσ, h⟩, hab'⟩
              refine ⟨hσ, fun v => ⟨fun e => ?_, h v⟩⟩
              rcases Sym2.eq_iff.1 e with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
              · exact hab' e2
              · exact hab' ((mOn_eq_iff hσ).1 e2)
          rw [h1, hX, add_comm]
          exact card_filter_add_card_filter_not (s := avE S F) (fun σ => σ a = b)
        have hR : ((avE S (insert s(a, b) F)).card : ℝ) = (avE S F).card - X.card := by
          rw [← hsplit]; push_cast; ring
        set q : ℝ := 4 * (l + 1) / m ^ 2 with hq
        change (X.card : ℝ) ≤ (1 / m + q) * _ at eu
        change (1 / m - q) * _ ≤ (X.card : ℝ) at el
        have hq0 : 0 ≤ q := by positivity
        have hqm : q ≤ 1 / (2 * m) := by
          rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hmr hm0.le]
        have hmi : 1 / m ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h2m : 1 / (2 * m) = 1 / m / 2 := by ring
        set p := 1 / m + q with hp
        have hp1 : p ≤ 1 / 4 := by rw [hp]; linarith
        have hp0 : 0 ≤ p := by positivity
        have lower : Real.exp (-(1 / m) - δ) ≤ 1 - p := by
          have h1 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
            have hp' : 0 < 1 - p := by linarith
            have := Real.add_one_le_exp (p / (1 - p))
            have e : p / (1 - p) + 1 = (1 - p)⁻¹ := by field_simp; ring
            rw [e] at this
            rw [Real.exp_neg]
            exact inv_le_of_inv_le₀ hp' this
          refine le_trans (Real.exp_le_exp.2 ?_) h1
          have h2 : p / (1 - p) ≤ p + 2 * p ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_nonneg (mul_nonneg hp0 hp0) (show 0 ≤ 1 - 2 * p by linarith)]
          have h3 : p ≤ 3 / 2 * (1 / m) := by rw [hp]; linarith
          have h4 : p ^ 2 ≤ (3 / 2 * (1 / m)) ^ 2 := pow_le_pow_left₀ hp0 h3 2
          have h5 : q + 2 * (3 / 2 * (1 / m)) ^ 2 ≤ δ := by
            have e : q + 2 * (3 / 2 * (1 / m)) ^ 2 = (4 * (l + 1) + 9 / 2) / m ^ 2 := by
              rw [hq]; field_simp; ring
            rw [e, hδ]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          rw [hp] at h2 h4 ⊢
          linarith
        have upper : 1 - (1 / m - q) ≤ Real.exp (-(1 / m) + δ) := by
          have h1 := Real.add_one_le_exp (-(1 / m - q))
          have h2 : -(1 / m - q) ≤ -(1 / m) + δ := by
            have : q ≤ δ := by
              rw [hq, hδ]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
          have := h1.trans (Real.exp_le_exp.2 h2)
          linarith
        have hA : (0 : ℝ) ≤ (avE S F).card := Nat.cast_nonneg _
        have hA' : (0 : ℝ) ≤ (mOn S).card := Nat.cast_nonneg _
        rw [card_insert_of_notMem heF, hR]
        push_cast
        constructor
        · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
          refine le_trans (mul_le_mul lower il (mul_nonneg (Real.exp_pos _).le hA')
            (by linarith)) ?_
          nlinarith [eu]
        · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
          refine le_trans ?_ (mul_le_mul upper iu hA (Real.exp_pos _).le)
          nlinarith [el]
  have herr : (E.card : ℝ) * δ ≤ 5 * (l + 1) ^ 2 / m := by
    have h1 : 2 * (E.card : ℝ) ≤ m * l := by
      rw [hmdef]; exact_mod_cast two_mul_card_le hd hS hdeg
    have h2 : (E.card : ℝ) * δ ≤ (m * l / 2) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
    refine h2.trans ?_
    have e : (m * l / 2) * δ = (9 / 2 * l * (l + 1)) / m := by rw [hδ]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    nlinarith [mul_nonneg hl hl]
  obtain ⟨l1, u1⟩ := main E Finset.Subset.rfl
  have hA' : (0 : ℝ) ≤ (mOn S).card := Nat.cast_nonneg _
  have e1 : (E.card : ℝ) * (-(1 / m) - δ) = -((E.card : ℝ) / m) - E.card * δ := by ring
  have e2 : (E.card : ℝ) * (-(1 / m) + δ) = -((E.card : ℝ) / m) + E.card * δ := by ring
  rw [e1] at l1
  rw [e2] at u1
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hA') l1
    linarith
  · refine u1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hA')
    linarith

end

end OneFactorizations.Common
