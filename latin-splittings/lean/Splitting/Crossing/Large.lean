module

public import Splitting.Crossing.Total
public import Mathlib.Combinatorics.Additive.VerySmallDoubling
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # A frequent label forces a subgroup structure

Labels of light letters lie in cosets of a subgroup. Every jump is then the sum of three
letter values up to a multiple of a large integer. -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity
open scoped Pointwise

variable {n : ℕ} [NeZero n] {E : Type} [Fintype E]

namespace Labels

variable (d : Labels E n) {a b c : Fin 3} {K T : ℕ}

def mult (a : Fin 3) (t : ZMod n) : ℕ := (univ.filter fun v => d.ψ a v = t).card

theorem mult_line (h : c ≠ a) (x : Fin n) (t : ZMod n) :
    (∑ e ∈ line d.p c x, if d.ψ a (d.p a e) = t then 1 else 0) = d.mult a t := by
  rw [sum_project d.p d.hp h x (fun u => if d.ψ a u = t then 1 else 0), ← sum_filter]
  simp [mult]

/-- A light letter reflects the labels of the other two types. -/
theorem reflect (h : Triple c a b) {x : Fin n} (hx : x ∉ d.heavy T c) (t : ZMod n) :
    d.mult a t ≤ d.mult b (-d.ψ c x - t) + T := by
  have hT : (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card ≤ T := by
    simpa [heavy] using hx
  apply le_trans _ (Nat.add_le_add_left hT _)
  rw [← d.mult_line h.ib x, ← d.mult_line h.ic x,
    show (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card =
      ∑ e ∈ line d.p c x, if d.j e ≠ 0 then 1 else 0 by
      rw [← card_filter]
      congr 1
      ext e
      simp [and_comm], ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  by_cases ha : d.ψ a (d.p a e) = t
  · rw [if_pos ha]
    by_cases hj : d.j e = 0
    · have hs := d.cell h e
      rw [mem_line.mp he, ha, hj, Int.cast_zero] at hs
      have hb : d.ψ b (d.p b e) = -d.ψ c x - t := by
        calc
          _ = (t + d.ψ b (d.p b e) + d.ψ c x) - d.ψ c x - t := by ring
          _ = _ := by rw [hs]; ring
      rw [if_pos hb]
      omega
    · rw [if_pos hj]
      omega
  · rw [if_neg ha]
    exact Nat.zero_le _

theorem shift (h : Triple c a b) {x y : Fin n} (hx : x ∉ d.heavy T c) (hy : y ∉ d.heavy T c)
    (t : ZMod n) : d.mult a t ≤ d.mult a (t + (d.ψ c x - d.ψ c y)) + 2 * T := by
  have h₁ := d.reflect h hx t
  have h₂ := d.reflect h.swap hy (-d.ψ c x - t)
  rw [show -d.ψ c y - (-d.ψ c x - t) = t + (d.ψ c x - d.ψ c y) by ring] at h₂
  omega

theorem mult_sum (a : Fin 3) (S : Finset (ZMod n)) : ∑ t ∈ S, d.mult a t ≤ n := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Nat.zero_le _).trans ?_
  unfold mult
  rw [sum_card_fiberwise_eq_card_filter]
  simp

/-- The subgroup spanned by the differences of light labels of one type. -/
theorem subgroup_exists (h : Triple c a b) {μ : ℕ} (t₀ : ZMod n) (hμ : d.mult a t₀ = μ)
    (hmax : ∀ t, d.mult c t ≤ μ) (hT : 128 * T ≤ μ) (hT0 : 0 < T)
    (hheavy : 32 * (d.heavy T c).card ≤ n) :
    ∃ H : Subgroup (Multiplicative (ZMod n)), Nat.card H * μ < 2 * n ∧
      ∀ x ∉ d.heavy T c, ∀ y ∉ d.heavy T c,
        Multiplicative.ofAdd (d.ψ c x - d.ψ c y) ∈ H := by
  classical
  have hn := NeZero.pos n
  let Λ := univ \ d.heavy T c
  have hΛ : 31 * n ≤ 32 * Λ.card := by
    have h₁ : Λ.card + (d.heavy T c).card = n := by
      simpa using card_sdiff_add_card_eq_card (subset_univ (d.heavy T c))
    omega
  have mem (x : Fin n) : x ∈ Λ ↔ x ∉ d.heavy T c := by simp [Λ]
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < Λ.card by omega)
  let B : Finset (Multiplicative (ZMod n)) := Λ.image fun x => Multiplicative.ofAdd (d.ψ c x)
  have fibres : Λ.card ≤ B.card * μ := by
    rw [card_eq_sum_card_image (fun x => Multiplicative.ofAdd (d.ψ c x)) Λ]
    refine (sum_le_sum fun z _ => ?_).trans_eq (by rw [sum_const, smul_eq_mul])
    refine le_trans (card_le_card ?_) (hmax (Multiplicative.toAdd z))
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.mp hx).2]
    rfl
  -- labels of almost maximal frequency
  let S := univ.filter fun t => μ ≤ d.mult a t + 4 * T
  have sizeS : S.card * (31 * μ) ≤ 32 * n := by
    have h₁ : S.card * (μ - 4 * T) ≤ n := by
      calc
        _ = ∑ _t ∈ S, (μ - 4 * T) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ S, d.mult a t := sum_le_sum fun t ht => by
          have := (mem_filter.mp ht).2
          omega
        _ ≤ n := d.mult_sum a S
    calc
      _ ≤ S.card * (32 * (μ - 4 * T)) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 * (S.card * (μ - 4 * T)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  have double : (B * B).card ≤ S.card := by
    refine card_le_card_of_injOn
      (fun z => t₀ + (Multiplicative.toAdd z - d.ψ c w - d.ψ c w)) ?_ ?_
    · intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have h₁ := d.shift h ((mem x).mp hx) ((mem w).mp hw) t₀
      have h₂ := d.shift h ((mem y).mp hy) ((mem w).mp hw) (t₀ + (d.ψ c x - d.ψ c w))
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he : t₀ + (Multiplicative.toAdd (Multiplicative.ofAdd (d.ψ c x) *
          Multiplicative.ofAdd (d.ψ c y)) - d.ψ c w - d.ψ c w) =
          t₀ + (d.ψ c x - d.ψ c w) + (d.ψ c y - d.ψ c w) := by
        rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
        ring
      simp only [he]
      omega
    · intro u _ v _ he
      have := sub_left_injective (sub_left_injective (add_left_cancel he))
      exact Multiplicative.toAdd.injective this
  have hB : 0 < B.card := card_pos.mpr ⟨_, mem_image_of_mem _ hw⟩
  have hμ0 : 0 < μ := by omega
  have small : 31 * (31 * (B * B).card) ≤ 32 * (32 * B.card) := by
    apply Nat.le_of_mul_le_mul_right _ hμ0
    have h₁ : (B * B).card * (31 * μ) ≤ 32 * n := (Nat.mul_le_mul_right _ double).trans sizeS
    calc
      _ = 31 * ((B * B).card * (31 * μ)) := by ring
      _ ≤ 31 * (32 * n) := Nat.mul_le_mul_left _ h₁
      _ = 32 * (31 * n) := by ring
      _ ≤ 32 * (32 * (B.card * μ)) := Nat.mul_le_mul_left _
        (hΛ.trans (Nat.mul_le_mul_left _ fibres))
      _ = _ := by ring
  have hdoub : ((B * B).card : ℚ) < (3 / 2 : ℚ) * B.card := by
    have h₁ : (31 * (31 * (B * B).card) : ℚ) ≤ 32 * (32 * B.card) := by exact_mod_cast small
    have h₂ : (0 : ℚ) < B.card := by exact_mod_cast hB
    linarith
  obtain ⟨H, hH, hcard, hcos⟩ := doubling_lt_three_halves hdoub
  refine ⟨H, ?_, fun x hx y hy => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    have h₁ : (2 * Fintype.card H : ℚ) < 3 * B.card := by linarith
    have h₂ : 2 * Fintype.card H < 3 * B.card := by exact_mod_cast h₁
    have h₃ : B.card ≤ (B * B).card := card_le_card_mul_right (card_pos.mp hB)
    have h₄ : B.card * (31 * μ) ≤ 32 * n :=
      (Nat.mul_le_mul_right _ (h₃.trans double)).trans sizeS
    have h₅ : 2 * Fintype.card H * μ < 3 * B.card * μ := Nat.mul_lt_mul_of_pos_right h₂ hμ0
    nlinarith
  · have hx' : Multiplicative.ofAdd (d.ψ c x) ∈ B := mem_image_of_mem _ ((mem x).mpr hx)
    have hy' : Multiplicative.ofAdd (d.ψ c y) ∈ B := mem_image_of_mem _ ((mem y).mpr hy)
    have h₁ := (hcos _ hy').1 (mem_coe.mpr hx')
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h₁
    have h₂ : Multiplicative.ofAdd (d.ψ c x - d.ψ c y) =
        (Multiplicative.ofAdd (d.ψ c y))⁻¹ * Multiplicative.ofAdd (d.ψ c x) := by
      rw [← ofAdd_neg, ← ofAdd_add]
      congr 1
      ring
    rw [h₂]
    exact h₁

/-- An integer with residue in a subgroup is divisible by its index. -/
theorem index_dvd (H : Subgroup (Multiplicative (ZMod n))) {z : ℤ}
    (hz : Multiplicative.ofAdd (z : ZMod n) ∈ H) : ((n / Nat.card H : ℕ) : ℤ) ∣ z := by
  have hfin : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have hd : Nat.card H ∣ n := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_congr (Multiplicative.toAdd (α := ZMod n)), Nat.card_zmod] at this
  have h₁ : (⟨_, hz⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
  have h₂ : Multiplicative.ofAdd (z : ZMod n) ^ Nat.card H = 1 := congrArg Subtype.val h₁
  rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul] at h₂
  have h₃ : (((Nat.card H : ℤ) * z : ℤ) : ZMod n) = 0 := by
    push_cast
    exact h₂
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h₃
  obtain ⟨m, hm⟩ := hd
  have hc : 0 < Nat.card H := Nat.card_pos
  have h₄ : n / Nat.card H = m := Nat.div_eq_of_eq_mul_right hc hm
  rw [h₄]
  have h₅ : ((Nat.card H : ℤ) * m) ∣ (Nat.card H : ℤ) * z := by
    have : (n : ℤ) = (Nat.card H : ℤ) * m := by exact_mod_cast hm
    rwa [← this]
  exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hc.ne') h₅

theorem index_mul (H : Subgroup (Multiplicative (ZMod n))) :
    0 < Nat.card H ∧ Nat.card H * (n / Nat.card H) = n := by
  have hfin : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have hd : Nat.card H ∣ n := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_congr (Multiplicative.toAdd (α := ZMod n)), Nat.card_zmod] at this
  exact ⟨Nat.card_pos, Nat.mul_div_cancel' hd⟩

theorem jumps_at (hT : ∀ i, 32 * (d.heavy T i).card ≤ n) (i : Fin 3) (v : Fin n)
    {l : Fin 3} (h : i ≠ l) :
    32 * ((line d.p i v).filter fun e => d.p l e ∈ d.heavy T l).card ≤ n := by
  refine (Nat.mul_le_mul_left 32 (card_le_card_of_injOn (d.p l)
    (fun e he => (mem_filter.mp he).2) ?_)).trans (hT l)
  intro e he f hf hh
  have h₁ := mem_line.mp (mem_filter.mp he).1
  have h₂ := mem_line.mp (mem_filter.mp hf).1
  exact d.ext_cell h (h₁.trans h₂.symm) hh

theorem line_card (i : Fin 3) (v : Fin n) : (line d.p i v).card = n := by
  obtain ⟨b, hb⟩ := exists_ne i
  simpa using sum_project d.p d.hp hb.symm v (fun _ => (1 : ℕ))

/-- Integral values of the letters, which give every jump up to a large modulus. -/
theorem letter_values (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (hK0 : 0 < K) {μ : ℕ}
    (hbig : ∃ a t, μ ≤ d.mult a t) (hμ : 4096 * K ≤ μ) :
    ∃ N : ℕ, μ < 2 * N ∧ ∃ z : Fin 3 → Fin n → ℤ, (∀ i v, |z i v| ≤ 2 * K) ∧
      (∀ i v, (∃ e ∈ line d.p i v, d.j e = 0 ∧
        ∀ l, l ≠ i → d.p l e ∉ d.heavy (32 * K) l) → z i v = 0) ∧
      ∀ e, (N : ℤ) ∣ d.j e - ∑ i, z i (d.p i e) := by
  classical
  have hn := NeZero.pos n
  set T := 32 * K with hTdef
  have hheavy (i : Fin 3) : 32 * (d.heavy T i).card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hK0
    calc
      _ = T * (d.heavy T i).card := by rw [hTdef]; ring
      _ ≤ n * K := d.heavy_card hK T i
  obtain ⟨a₀, t₁, h₁⟩ := hbig
  obtain ⟨⟨a, t₀⟩, _, hmax⟩ := exists_max_image (univ : Finset (Fin 3 × ZMod n))
    (fun z => d.mult z.1 z.2) ⟨(a₀, t₁), mem_univ _⟩
  have hM (i : Fin 3) (t : ZMod n) : d.mult i t ≤ d.mult a t₀ := hmax (i, t) (mem_univ _)
  have hlarge : μ ≤ d.mult a t₀ := h₁.trans (hM a₀ t₁)
  have hmn : d.mult a t₀ ≤ n := by simpa using d.mult_sum a {t₀}
  obtain ⟨b, c, ht⟩ := triple_from a
  obtain ⟨H, hH, hc⟩ := d.subgroup_exists ht.rotate.rotate (T := T) t₀ rfl (hM c)
    (by omega) (by omega) (hheavy c)
  let I (z : ZMod n) : Prop := Multiplicative.ofAdd z ∈ H
  have I_add {x y : ZMod n} (hx : I x) (hy : I y) : I (x + y) := H.mul_mem hx hy
  have I_neg {x : ZMod n} (hx : I x) : I (-x) := H.inv_mem hx
  have I_zero : I 0 := H.one_mem
  -- all light letters of one type are congruent
  have coset (i : Fin 3) (x y : Fin n) (hx : x ∉ d.heavy T i) (hy : y ∉ d.heavy T i) :
      I (d.ψ i x - d.ψ i y) := by
    by_cases hic : i = c
    · subst hic
      exact hc x hx y hy
    obtain ⟨b', hb'⟩ := triple_of_ne hic
    have hbi : b' ≠ i := hb'.ic.symm
    let f (x v : Fin n) : E := d.meet hbi v x
    have f₁ (x v) : d.p b' (f x v) = v := d.meet_fst hbi v x
    have f₂ (x v) : d.p i (f x v) = x := d.meet_snd hbi v x
    have inj (x) : Function.Injective (f x) := fun v v' h => by rw [← f₁ x v, h, f₁]
    have bad₁ (x) (hx : x ∉ d.heavy T i) :
        (univ.filter fun v => d.j (f x v) ≠ 0).card ≤ T := by
      refine le_trans ?_ (show (univ.filter fun e => d.j e ≠ 0 ∧ d.p i e = x).card ≤ T by
        simpa [heavy] using hx)
      exact card_le_card_of_injOn (f x) (fun v hv => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hv).2, f₂ x v⟩) (inj x).injOn
    have bad₂ (x) : 32 * (univ.filter fun v => d.p c (f x v) ∈ d.heavy T c).card ≤ n := by
      refine le_trans (Nat.mul_le_mul_left 32 (card_le_card_of_injOn (f x) (fun v hv => ?_)
        (inj x).injOn)) (d.jumps_at hheavy i x hic)
      exact mem_filter.mpr ⟨mem_line.mpr (f₂ x v), (mem_filter.mp hv).2⟩
    have hex : ∃ v, d.j (f x v) = 0 ∧ d.j (f y v) = 0 ∧ d.p c (f x v) ∉ d.heavy T c ∧
        d.p c (f y v) ∉ d.heavy T c := by
      by_contra! hbad
      have hsub : (univ : Finset (Fin n)) ⊆ (univ.filter fun v => d.j (f x v) ≠ 0) ∪
          ((univ.filter fun v => d.j (f y v) ≠ 0) ∪
          ((univ.filter fun v => d.p c (f x v) ∈ d.heavy T c) ∪
          (univ.filter fun v => d.p c (f y v) ∈ d.heavy T c))) := by
        intro v _
        simp only [mem_union, mem_filter, mem_univ, true_and]
        have := hbad v
        tauto
      have h₂ := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
        (bad₁ x hx) ((card_union_le _ _).trans (Nat.add_le_add (bad₁ y hy)
        (card_union_le _ _)))))
      have h₃ := bad₂ x
      have h₄ := bad₂ y
      rw [card_univ, Fintype.card_fin] at h₂
      omega
    obtain ⟨v, j₁, j₂, l₁, l₂⟩ := hex
    have e₁ := d.cell hb'.rotate.rotate (f x v)
    have e₂ := d.cell hb'.rotate.rotate (f y v)
    rw [j₁, Int.cast_zero, f₁, f₂] at e₁
    rw [j₂, Int.cast_zero, f₁, f₂] at e₂
    have := hc _ l₂ _ l₁
    change I _ at this
    rwa [show d.ψ c (d.p c (f y v)) - d.ψ c (d.p c (f x v)) = d.ψ i x - d.ψ i y by
      linear_combination e₂ - e₁] at this
  have lightex (i : Fin 3) : ∃ x, x ∉ d.heavy T i := by
    by_contra! hbad
    have : d.heavy T i = univ := eq_univ_of_forall hbad
    have h₂ := hheavy i
    rw [this, card_univ, Fintype.card_fin] at h₂
    omega
  choose o ho using lightex
  -- good cells of a star
  let good (i : Fin 3) (v : Fin n) : Finset E :=
    (line d.p i v).filter fun e => ∀ l, l ≠ i → d.p l e ∉ d.heavy T l
  have goodcard (i : Fin 3) (v : Fin n) : 15 * n ≤ 16 * (good i v).card := by
    obtain ⟨b, c, ht⟩ := triple_from i
    have h₂ := d.jumps_at hheavy i v ht.ib
    have h₃ := d.jumps_at hheavy i v ht.ic
    have hsub : line d.p i v ⊆ good i v ∪
        (((line d.p i v).filter fun e => d.p b e ∈ d.heavy T b) ∪
        ((line d.p i v).filter fun e => d.p c e ∈ d.heavy T c)) := by
      intro e he
      by_cases h₄ : d.p b e ∈ d.heavy T b
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he, h₄⟩))
      by_cases h₅ : d.p c e ∈ d.heavy T c
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he, h₅⟩))
      refine mem_union_left _ (mem_filter.mpr ⟨he, fun l hl => ?_⟩)
      have : l ∈ ({i, b, c} : Finset (Fin 3)) := by rw [ht.cover]; exact mem_univ _
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd rfl hl
      · exact h₄
      · exact h₅
    have h₆ := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [d.line_card] at h₆
    omega
  have total (i : Fin 3) (v : Fin n) {e : E} (he : e ∈ good i v) :
      I ((d.j e : ZMod n) - (d.ψ i v - d.ψ i (o i) + ∑ l, d.ψ l (o l))) := by
    obtain ⟨b, c, ht⟩ := triple_from i
    obtain ⟨h₂, h₃⟩ := mem_filter.mp he
    have h₄ := coset b _ _ (h₃ b ht.ib.symm) (ho b)
    have h₅ := coset c _ _ (h₃ c ht.ic.symm) (ho c)
    have h₆ := I_add h₄ h₅
    rwa [show d.ψ b (d.p b e) - d.ψ b (o b) + (d.ψ c (d.p c e) - d.ψ c (o c)) =
      (d.j e : ZMod n) - (d.ψ i v - d.ψ i (o i) + ∑ l, d.ψ l (o l)) by
        rw [← d.hmod e, ht.total, ht.total, mem_line.mp h₂]
        ring] at h₆
  -- the representatives add up to an element of the subgroup
  have hO : I (∑ l, d.ψ l (o l)) := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ d.heavy T 0 := ⟨o 0, ho 0⟩
    have hex : ∃ e ∈ good 0 v, d.j e = 0 := by
      by_contra! hbad
      have h₂ : (good 0 v).card ≤ T := by
        refine le_trans (card_le_card fun e he => ?_)
          (show (univ.filter fun e => d.j e ≠ 0 ∧ d.p 0 e = v).card ≤ T by
            simpa [heavy] using hv)
        exact mem_filter.mpr ⟨mem_univ _, hbad e he, mem_line.mp (mem_filter.mp he).1⟩
      have h₃ := goodcard 0 v
      omega
    obtain ⟨e, he, hj⟩ := hex
    have h₂ := total 0 v he
    rw [hj, Int.cast_zero] at h₂
    have h₃ := I_add (I_neg h₂) (I_neg (coset 0 v (o 0) hv (ho 0)))
    rwa [show -(0 - (d.ψ 0 v - d.ψ 0 (o 0) + ∑ l, d.ψ l (o l))) +
      -(d.ψ 0 v - d.ψ 0 (o 0)) = ∑ l, d.ψ l (o l) by ring] at h₃
  have value (i : Fin 3) (v : Fin n) : ∃ z : ℤ, |z| ≤ 2 * K ∧
      ((∃ e ∈ line d.p i v, d.j e = 0 ∧ ∀ l, l ≠ i → d.p l e ∉ d.heavy T l) → z = 0) ∧
      I ((z : ZMod n) - (d.ψ i v - d.ψ i (o i) + ∑ l, d.ψ l (o l))) := by
    by_cases hz : ∃ e ∈ line d.p i v, d.j e = 0 ∧ ∀ l, l ≠ i → d.p l e ∉ d.heavy T l
    · obtain ⟨e, he, hj, hl⟩ := hz
      refine ⟨0, by simp, fun _ => rfl, ?_⟩
      have := total i v (mem_filter.mpr ⟨he, hl⟩)
      rwa [hj] at this
    · have hex : ∃ e ∈ good i v, |d.j e| ≤ 2 * K := by
        by_contra! hbad
        have h₂ : ∑ _e ∈ good i v, (2 * K : ℤ) ≤ ∑ e, |d.j e| :=
          (sum_le_sum fun e he => (hbad e he).le).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
        rw [sum_const, nsmul_eq_mul] at h₂
        have h₃ : (good i v).card * (2 * K) ≤ n * K := by exact_mod_cast h₂.trans hK
        have h₄ := goodcard i v
        have h₅ : (good i v).card * 2 ≤ n := by
          apply Nat.le_of_mul_le_mul_right _ hK0
          calc
            _ = (good i v).card * (2 * K) := by ring
            _ ≤ _ := h₃
        omega
      obtain ⟨e, he, hj⟩ := hex
      exact ⟨d.j e, hj, fun h => absurd h hz, total i v he⟩
  choose z z₁ z₂ z₃ using value
  obtain ⟨hpos, hmul⟩ := index_mul H
  refine ⟨n / Nat.card H, ?_, z, z₁, z₂, fun e => index_dvd H ?_⟩
  · by_contra! hle
    have h₂ : Nat.card H * (2 * (n / Nat.card H)) ≤ Nat.card H * d.mult a t₀ :=
      Nat.mul_le_mul_left _ (hle.trans hlarge)
    have h₃ : Nat.card H * (2 * (n / Nat.card H)) = 2 * n := by
      rw [Nat.mul_left_comm, hmul]
    omega
  · change I _
    have h₂ := I_add (I_add (z₃ 0 (d.p 0 e)) (z₃ 1 (d.p 1 e))) (z₃ 2 (d.p 2 e))
    have h₃ := I_neg (I_add h₂ (I_add hO hO))
    have hm := d.hmod e
    rw [Fin.sum_univ_three] at hm
    have he : ((d.j e - ∑ i, z i (d.p i e) : ℤ) : ZMod n) =
        -((z 0 (d.p 0 e) : ZMod n) - (d.ψ 0 (d.p 0 e) - d.ψ 0 (o 0) + ∑ l, d.ψ l (o l)) +
          ((z 1 (d.p 1 e) : ZMod n) - (d.ψ 1 (d.p 1 e) - d.ψ 1 (o 1) + ∑ l, d.ψ l (o l))) +
          ((z 2 (d.p 2 e) : ZMod n) - (d.ψ 2 (d.p 2 e) - d.ψ 2 (o 2) + ∑ l, d.ψ l (o l))) +
          ((∑ l, d.ψ l (o l)) + ∑ l, d.ψ l (o l))) := by
      rw [Int.cast_sub, ← hm, Int.cast_sum, Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    rw [he]
    exact h₃

end Labels

end Splitting.Crossing
