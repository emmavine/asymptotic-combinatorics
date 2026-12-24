module

public import GrayFine.Completion.Path
public import GrayFine.Completion.OffB
public import GrayFine.Completion.Excess
public import GrayFine.Completion.Good
public import GrayFine.Skeleton

/-!
# Proposition 6.1

`x = x₀ + c_AB + c_F + c_R` is the correction (6.8), § 6.2; `offB` removes the edges at `B` (Lemma 6.2) and `reroute` moves
the entries that are not kept (§ 6.4).
-/

@[expose] public section

open Finset SimpleGraph Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

/-! ## Elementary facts -/

lemma dom (C : ℝ) {a b : ℝ} (h : a < b) : ∀ᶠ d : ℕ in atTop, C * (d : ℝ) ^ a ≤ (d : ℝ) ^ b := by
  have h1 := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [h1, eventually_gt_atTop 0] with d h1 h2
  have hp : (0 : ℝ) < d := by exact_mod_cast h2
  have e : (d : ℝ) ^ b = (d : ℝ) ^ (b - a) * (d : ℝ) ^ a := by
    rw [← Real.rpow_add hp, sub_add_cancel]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

lemma ind_nonneg (S : Finset (V d)) (v : V d) : 0 ≤ ind S v := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (S : Finset (V d)) (v : V d) : ind S v ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma sum_ind (S : Finset (V d)) (v : V d) : ∑ j, ind S (fl j v) = (nbrs S v).card := by
  simp only [ind, sum_boole, nbrs]

lemma avV_ind (S : Finset (V d)) (v : V d) : avV (ind S) v = (nbrs S v).card / d := by
  rw [avV, sum_ind]

lemma avV_add (f g : V d → ℝ) : avV (f + g) = avV f + avV g := by
  funext v
  simp [avV, sum_add_distrib, add_div]

lemma avV_sub (f g : V d → ℝ) : avV (f - g) = avV f - avV g := by
  funext v
  simp [avV, sum_sub_distrib, sub_div]

lemma avV_nonneg {f : V d → ℝ} (h : ∀ v, 0 ≤ f v) (v : V d) : 0 ≤ avV f v :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)

lemma avV_mono {f g : V d → ℝ} (h : ∀ v, f v ≤ g v) (v : V d) : avV f v ≤ avV g v := by
  unfold avV
  gcongr
  exact h _

lemma av_add (x y : Field d) : av (x + y) = av x + av y := by
  funext v i
  simp [av, sum_add_distrib, add_div]

lemma av_nonneg {x : Field d} (h : ∀ v i, 0 ≤ x v i) (v : V d) (i : Fin d) : 0 ≤ av x v i :=
  div_nonneg (sum_nonneg fun _ _ => h _ _) (Nat.cast_nonneg _)

lemma bd_av_fun (x : Field d) : bd (av x) = avV (bd x) := funext (bd_av x)

lemma deg_eq_card {G : SimpleGraph (V d)} (h : G ≤ Q d) (v : V d) :
    deg G v = (univ.filter fun i => G.Adj v (fl i v)).card := by
  have e : G.neighborSet v = ((univ.filter fun i => G.Adj v (fl i v)).image fun i => fl i v : Set (V d)) := by
    ext w
    simp only [mem_neighborSet, coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := RuskeySavage.adj_iff_flip.mp (h hw)
      exact ⟨i, hw, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  unfold deg
  rw [e, Set.ncard_coe_finset, card_image_of_injective]
  exact fun i j hij => RuskeySavage.flip_inj_left hij

lemma eq_of_deg_one {α : Type} [Finite α] {G : SimpleGraph α} {v a b : α} (h : deg G v ≤ 1) (ha : G.Adj v a)
    (hb : G.Adj v b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).mp h a ha b hb

lemma sq_nonneg' (x : Field d) : 0 ≤ sq x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Sum over the translations by three bits, divided by `c`. -/
def P3 (c : ℝ) (f : Field d) : Field d := fun v i => (∑ t : Fin d × Fin d × Fin d, f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i) / c

lemma sum_shift (f : V d → ℝ) (t : Fin d × Fin d × Fin d) : ∑ v, f (fl t.1 (fl t.2.1 (fl t.2.2 v))) = ∑ v, f v := by
  rw [sum_flip t.2.2 (fun v => f (fl t.1 (fl t.2.1 v))), sum_flip t.2.1 (fun v => f (fl t.1 v)), sum_flip]

lemma card_triples : (Fintype.card (Fin d × Fin d × Fin d) : ℝ) = (d : ℝ) ^ 3 := by
  simp
  ring

lemma P3_sq {c : ℝ} (hc : 0 < c) (f : Field d) : sq (P3 c f) ≤ ((d : ℝ) ^ 3 / c) ^ 2 * sq f := by
  have h1 : ∀ v i, P3 c f v i ^ 2 ≤
      (d : ℝ) ^ 3 / c ^ 2 * ∑ t : Fin d × Fin d × Fin d, f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i ^ 2 := by
    intro v i
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d × Fin d × Fin d)))
      (f := fun t => f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i)
    rw [card_univ, card_triples] at h
    rw [P3, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h (by positivity)
  refine (sum_le_sum fun v _ => sum_le_sum fun i _ => h1 v i).trans (le_of_eq ?_)
  have e : ∑ v, ∑ i, ∑ t : Fin d × Fin d × Fin d, f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i ^ 2 = (d : ℝ) ^ 3 * sq f := by
    have : ∑ v, ∑ i, ∑ t : Fin d × Fin d × Fin d, f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i ^ 2 =
        ∑ _t : Fin d × Fin d × Fin d, sq f := by
      rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      exact sum_shift (fun v => ∑ i, f v i ^ 2) t
    rw [this, sum_const, card_univ, nsmul_eq_mul, card_triples]
  simp only [← mul_sum, e]
  ring

lemma P3_inc {c a : ℝ} (hc : 0 < c) {f : Field d} (h : IncLe f a) : IncLe (P3 c f) ((d : ℝ) ^ 3 / c * a) := by
  intro v
  have h1 : ∀ i, |P3 c f v i| ≤ (∑ t : Fin d × Fin d × Fin d, |f (fl t.1 (fl t.2.1 (fl t.2.2 v))) i|) / c := by
    intro i
    rw [P3, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_div, sum_comm, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  refine (sum_le_sum fun t _ => h _).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, card_triples]

/-! ## The forbidden edges -/

section Forb

variable (B : Finset (V d)) (P π : SimpleGraph (V d))

/-- The directions `i` such that `v v^i` is forbidden because of an extra edge at `v`. -/
def Xd (v : V d) : Finset (Fin d) := univ.filter fun i => ∃ y, Extra B P π v y ∧ (Q d).Adj y (fl i v)

def Forb (u v : V d) : Prop := Forbidden B P π u v ∨ Forbidden B P π v u

variable {B P π}

lemma forb_symm (u v : V d) : Forb B P π u v ↔ Forb B P π v u := Or.comm

lemma extra_mem {x y : V d} (h : Extra B P π x y) : x ∈ other B P := by
  obtain ⟨-, hx, -, h⟩ := h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hx⟩
  rcases h with ⟨b, -, hb, -⟩ | ⟨b, -, -, hb, -⟩ <;> exact ⟨b, hb⟩

lemma forb_cases {v : V d} {i : Fin d} (h : Forb B P π v (fl i v)) :
    i ∈ Xd B P π v ∨ i ∈ Xd B P π (fl i v) := by
  have key : ∀ u w, Forbidden B P π u w → (∃ y, Extra B P π u y ∧ (Q d).Adj y w) ∨ ∃ y, Extra B P π w y ∧ (Q d).Adj y u := by
    rintro u w ⟨x, y, z, he, -, -, hyz, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨y, he, hyz⟩
    · exact Or.inr ⟨y, he, hyz⟩
  have h' : (∃ y, Extra B P π v y ∧ (Q d).Adj y (fl i v)) ∨ ∃ y, Extra B P π (fl i v) y ∧ (Q d).Adj y v := by
    rcases h with h | h
    · exact key _ _ h
    · exact (key _ _ h).symm
  rcases h' with h' | h'
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h'⟩)
  · refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rwa [flip2]

lemma forb_notB {u v : V d} (h : Forb B P π u v) : u ∉ B ∧ v ∉ B := by
  have key : ∀ u w, Forbidden B P π u w → u ∉ B ∧ w ∉ B := by
    rintro u w ⟨x, y, z, he, hz, -, -, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.2.1, hz⟩
    · exact ⟨hz, he.2.1⟩
  rcases h with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

lemma forb_A {u v : V d} (h : Forb B P π u v) : u ∈ other B P ∨ v ∈ other B P := by
  have key : ∀ u w, Forbidden B P π u w → u ∈ other B P ∨ w ∈ other B P := by
    rintro u w ⟨x, y, z, he, -, -, -, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (extra_mem he)
    · exact Or.inr (extra_mem he)
  rcases h with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

variable {H S : Finset (V d)} (hP : Saturates B H S P) (hπ : Pairing H π) (hHB : H ⊆ B)
include hP hπ hHB

/-- The extra partner is unique. -/
lemma extra_unique {x y z : V d} (h : Extra B P π x y) (h' : Extra B P π x z) : y = z := by
  obtain ⟨hxy, hx, hy, h⟩ := h
  obtain ⟨hxz, -, hz, h'⟩ := h'
  have hxb : ∀ b c, P.Adj x b → P.Adj x c → b = c := fun b c hb hc => eq_of_deg_one (hP.deg_le x hx) hb hc
  have hH : ∀ b b', π.Adj b b' → b ∈ H := fun b b' h => hπ.sub (mem_filter.mpr ⟨mem_univ _, b', h⟩)
  -- a hole has only one neighbour
  have hole : ∀ b ∈ H, ∀ a c, P.Adj b a → P.Adj b c → a = c := by
    intro b hb a c ha hc
    have := hP.degB b (hHB hb)
    rw [if_pos hb] at this
    exact eq_of_deg_one this.le ha hc
  have two : ∀ b ∈ B, P.Adj b x → P.Adj b y → P.Adj b z → y = z := by
    intro b hb h1 h2 h3
    by_contra hne
    have h4 : ({x, y, z} : Set (V d)) ⊆ P.neighborSet b := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hne] at h5
    have h6 := hP.degB b hb
    unfold deg at h6
    split_ifs at h6 <;> omega
  rcases h with ⟨b, hb, h1, h2⟩ | ⟨b, b', hbb, h1, h2⟩ <;> rcases h' with ⟨c, hc, h3, h4⟩ | ⟨c, c', hcc, h3, h4⟩ <;>
    obtain rfl := hxb _ _ h1 h3
  · exact two b hb h1.symm h2.symm h4.symm
  · exact absurd (hole b (hH _ _ hcc) x y h1.symm h2.symm) hxy
  · exact absurd (hole b (hH _ _ hbb) x z h3.symm h4.symm) hxz
  · have e : b' = c' := eq_of_deg_one (hπ.matching b) hbb hcc
    subst e
    exact hole b' (hH _ _ hbb.symm) y z h2.symm h4.symm

lemma Xd_card (v : V d) : (Xd B P π v).card ≤ 2 := by
  rcases (Xd B P π v).eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · simp [h]
  obtain ⟨y, he, hy⟩ := (mem_filter.mp hi₀).2
  have hyv : y ≠ v := fun h => he.1 h.symm
  -- `y` differs from `v` in the direction `i` and one other direction
  have key : ∀ i, (Q d).Adj y (fl i v) → ∃ j, j ≠ i ∧ y = fl j (fl i v) := by
    intro i h
    obtain ⟨j, hj⟩ := RuskeySavage.adj_iff_flip.mp h.symm
    refine ⟨j, ?_, hj⟩
    rintro rfl
    rw [flip2] at hj
    exact hyv hj
  obtain ⟨j₀, hj₀, e₀⟩ := key i₀ hy
  have hsub : Xd B P π v ⊆ {i₀, j₀} := by
    intro i hi
    obtain ⟨y', he', hy'⟩ := (mem_filter.mp hi).2
    obtain rfl := extra_unique hP hπ hHB he he'
    obtain ⟨j, hj, e⟩ := key i hy'
    have h1 : y i ≠ v i := by
      rw [e, RuskeySavage.flip_apply_ne (Ne.symm hj), RuskeySavage.flip_apply_self]
      cases v i <;> simp
    rw [mem_insert, mem_singleton]
    by_contra h
    rw [not_or] at h
    apply h1
    rw [e₀, RuskeySavage.flip_apply_ne h.2, RuskeySavage.flip_apply_ne h.1]
  exact (card_le_card hsub).trans card_le_two

lemma forb_dirs (v : V d) :
    (univ.filter fun i => Forb B P π v (fl i v)).card ≤ (nbrs (other B P) v).card + 2 := by
  have hsub : (univ.filter fun i => Forb B P π v (fl i v)) ⊆ nbrs (other B P) v ∪ Xd B P π v := by
    intro i hi
    rcases forb_cases (mem_filter.mp hi).2 with h | h
    · exact mem_union_right _ h
    · obtain ⟨y, he, -⟩ := (mem_filter.mp h).2
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, extra_mem he⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (Xd_card hP hπ hHB v) _))

/-- There are few forbidden edges. -/
lemma forb_total : ∑ v, ∑ i, (if Forb B P π v (fl i v) then (1 : ℝ) else 0) ≤ 4 * (other B P).card := by
  have h1 : ∀ v i, (if Forb B P π v (fl i v) then (1 : ℝ) else 0) ≤
      (if i ∈ Xd B P π v then 1 else 0) + (if i ∈ Xd B P π (fl i v) then 1 else 0) := by
    intro v i
    split_ifs with h h1 h2 h2 <;> try norm_num
    exact absurd (forb_cases h) (not_or.mpr ⟨h1, h2⟩)
  have h2 : ∑ v, ∑ i, (if i ∈ Xd B P π v then (1 : ℝ) else 0) ≤ 2 * (other B P).card := by
    have e : ∀ v, ∑ i, (if i ∈ Xd B P π v then (1 : ℝ) else 0) ≤ if v ∈ other B P then 2 else 0 := by
      intro v
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      split_ifs with hv
      · exact_mod_cast Xd_card hP hπ hHB v
      · have : Xd B P π v = ∅ := by
          refine filter_eq_empty_iff.mpr fun i _ h => ?_
          obtain ⟨y, he, -⟩ := h
          exact hv (extra_mem he)
        simp [this]
    refine (sum_le_sum fun v _ => e v).trans_eq ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ∑ v, ∑ i, (if i ∈ Xd B P π (fl i v) then (1 : ℝ) else 0) =
      ∑ v, ∑ i, (if i ∈ Xd B P π v then (1 : ℝ) else 0) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_flip i fun v => if i ∈ Xd B P π v then (1 : ℝ) else 0
  refine (sum_le_sum fun v _ => sum_le_sum fun i _ => h1 v i).trans ?_
  simp only [sum_add_distrib]
  rw [h3]
  linarith

end Forb

lemma six_sq (a b c e f g : ℝ) : (a + b + c + e + f + g) ^ 2 ≤
    6 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 + f ^ 2 + g ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6))) (f := ![a, b, c, e, f, g])
  simpa [Fin.sum_univ_six] using h

/-- The square norm of a field bounded by three fields, their translates, and a fourth field. -/
lemma sq_six (w sa cF o ra : Field d) {c : ℝ} (hc : 0 < c)
    (h : ∀ v i, |w v i| ≤ sa v i + cF v i + |o v i| + P3 c sa v i + P3 c cF v i + P3 c ra v i) :
    sq w ≤ 6 * (1 + ((d : ℝ) ^ 3 / c) ^ 2) * (sq sa + sq cF + sq ra) + 6 * sq o := by
  have h1 : sq w ≤ 6 * (sq sa + sq cF + sq o + sq (P3 c sa) + sq (P3 c cF) + sq (P3 c ra)) := by
    have hpt : ∀ v i, w v i ^ 2 ≤ 6 * (sa v i ^ 2 + cF v i ^ 2 + o v i ^ 2 + P3 c sa v i ^ 2 + P3 c cF v i ^ 2 +
        P3 c ra v i ^ 2) := by
      intro v i
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (h v i) 2
      rw [sq_abs] at h2
      refine h2.trans ((six_sq _ _ _ _ _ _).trans_eq ?_)
      rw [sq_abs]
    refine (sum_le_sum fun v _ => sum_le_sum fun i _ => hpt v i).trans_eq ?_
    simp only [sq, ← mul_sum, sum_add_distrib]
  have a := P3_sq hc sa
  have b := P3_sq hc cF
  have e := P3_sq hc ra
  have n1 := sq_nonneg' sa
  have n2 := sq_nonneg' cF
  have n3 := sq_nonneg' ra
  linear_combination h1 + 6 * a + 6 * b + 6 * e + 6 * n3

/-! ## The assembly -/

set_option maxHeartbeats 4000000 in
/-- **Proposition 6.1.** -/
theorem completion : Completion := by
  have hα : (0 : ℝ) < alpha := by unfold alpha; norm_num
  have hα1 : alpha ≤ 1 := by unfold alpha; norm_num
  let Co : ℝ := 1032 / alpha
  let C3 : ℝ := 6 * (1 + 4 / alpha ^ 2)
  have hev : ∀ᶠ d : ℕ in atTop,
      2 ≤ d ∧
      12 * (d : ℝ) ^ (101 / 1000 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) ∧
      36 / alpha * (d : ℝ) ^ (203 / 1000 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) ∧
      24 * (d : ℝ) ^ (-(1797 / 1000) : ℝ) ≤ (d : ℝ) ^ (-(7 / 5) : ℝ) ∧
      780 * (d : ℝ) ^ (-(212 / 125) : ℝ) ≤ (d : ℝ) ^ (-(7 / 5) : ℝ) ∧
      Co * (d : ℝ) ^ (-(1797 / 1000) : ℝ) ≤ (d : ℝ) ^ (-(7 / 5) : ℝ) ∧
      24 / alpha * (d : ℝ) ^ (-(7 / 5) : ℝ) ≤ (d : ℝ) ^ (-1 : ℝ) ∧
      (86 + Co + 172 / alpha) * (d : ℝ) ^ (-(797 / 1000) : ℝ) ≤ (d : ℝ) ^ (-(78 / 100) : ℝ) ∧
      16 / alpha * (d : ℝ) ^ (-1 : ℝ) ≤ (d : ℝ) ^ (0 : ℝ) ∧
      4 / alpha * (d : ℝ) ^ (-(78 / 100) : ℝ) ≤ (d : ℝ) ^ (0 : ℝ) ∧
      (C3 * 412 + 6 * Co ^ 2) * (d : ℝ) ^ (-(2197 / 1000) : ℝ) ≤ (d : ℝ) ^ (-(217 / 100) : ℝ) ∧
      (16 * C3) * (d : ℝ) ^ (-(797 / 500) : ℝ) ≤ (d : ℝ) ^ (-(3 / 2) : ℝ) := by
    refine (eventually_ge_atTop 2).and <| (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and <|
      (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and <|
      (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and <|
      (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and (dom _ (by norm_num))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp hev
  clear hev
  refine ⟨d₀, fun d hd B H hB hH R hRQ hR1 hroom hRB π hπ P hP hGP => ?_⟩
  obtain ⟨h2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hd₀ d hd
  clear hd₀
  have hD : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast h2
  set β : ℝ := (d : ℝ) ^ (101 / 1000 : ℝ) with hβ
  set Δ : ℝ := (d : ℝ) ^ (203 / 1000 : ℝ) with hΔ
  set μ : ℝ := (d : ℝ) ^ (-(797 / 1000) : ℝ) with hμ
  set σ0 : ℝ := (d : ℝ) ^ (-(7 / 5) : ℝ) with hσ0
  have hβ1 : 1 ≤ β := Real.one_le_rpow hD1 (by norm_num)
  have hβΔ : β ≤ Δ := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hD _
  have hσ00 : 0 < σ0 := Real.rpow_pos_of_pos hD _
  have hσμ : σ0 ≤ μ := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hΔD : Δ / d = μ := by
    rw [hΔ, hμ, ← Real.rpow_sub_one hD.ne']
    norm_num
  have hμD : μ / d = (d : ℝ) ^ (-(1797 / 1000) : ℝ) := by
    rw [hμ, ← Real.rpow_sub_one hD.ne']
    norm_num
  have hβD : β / d = (d : ℝ) ^ (-(899 / 1000) : ℝ) := by
    rw [hβ, ← Real.rpow_sub_one hD.ne']
    norm_num
  rw [Real.rpow_one] at e1 e2
  rw [Real.rpow_neg_one] at e6 e8
  rw [Real.rpow_zero] at e8 e9
  set A := other B P with hA
  set S := ends R with hS
  have hAB : ∀ v ∈ A, v ∉ B := fun v hv => (mem_sdiff.mp hv).2
  have hAS : ∀ v ∈ S, v ∉ A := by
    intro v hv hvA
    obtain ⟨w, hw⟩ := (mem_filter.mp (mem_sdiff.mp hvA).1).2
    have h0 := hP.degS v hv
    unfold deg at h0
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 w) hw
  have hSB : ∀ v ∈ S, v ∉ B := fun v hv => disjoint_left.mp hRB hv
  have hRS : ∀ u v, R.Adj u v → u ∈ S := fun u v h => mem_filter.mpr ⟨mem_univ _, v, h⟩
  have hHB : H ⊆ B := hH.sub
  set U := A ∪ B with hU
  have hRU : ∀ u v, R.Adj u v → u ∉ U := fun u v h hu =>
    (mem_union.mp hu).elim (hAS u (hRS u v h)) (hSB u (hRS u v h))
  have hm : ∀ v i j, R.Adj v (fl i v) → R.Adj v (fl j v) → i = j := fun v i j hi hj =>
    RuskeySavage.flip_inj_left (eq_of_deg_one (hR1 v) hi hj)
  have hnA : ∀ v, ((nbrs A v).card : ℝ) ≤ Δ := hGP.nbr
  have hnB : ∀ v, ((nbrs B v).card : ℝ) ≤ β := hB.nbr
  have hnU : ∀ v, ((nbrs U v).card : ℝ) ≤ 2 * Δ := by
    intro v
    have e : nbrs U v = nbrs A v ∪ nbrs B v := by
      ext i
      simp [nbrs, hU]
    have h : ((nbrs U v).card : ℝ) ≤ (nbrs A v).card + (nbrs B v).card := by
      rw [e]
      exact_mod_cast card_union_le _ _
    linarith [hnA v, hnB v]
  obtain ⟨PH, hPHs, hPHb, hPHi, hPHc⟩ := hH.field
  -- the first field, (6.7)
  set f : V d → ℝ := ind A + ind B + ind B with hf
  set h : V d → ℝ := avV f - avV (avV f) with hh
  set Qf : Field d := indE P + PH with hQf
  set x0 : Field d := fun v i => (h v + h (fl i v)) / d + av (av (av Qf)) v i with hx0
  set cAB : Field d := fun v i => -((ind B v * (ind A (fl i v) + ind B (fl i v)) +
    ind B (fl i v) * (ind A v + ind B v)) / d) with hcAB
  set cF : Field d := fun v i => if Forb B P π v (fl i v) then (2 - ind A v - ind A (fl i v)) / d else 0 with hcF
  set σ : ℝ := (d - 2) / (d * (d - 1)) with hσ
  set cR : Field d := fun v i => if R.Adj v (fl i v) then -(σ * (d - 1 - Excess.nok R U v)) else 0 with hcR
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hσ_nonneg : 0 ≤ σ := div_nonneg (by linarith) (by positivity)
  have hσ_le : σ ≤ 1 / d := by
    rw [hσ, div_le_div_iff₀ (by positivity) hD]
    nlinarith
  have hσ_id : 2 / d + σ * (d - 1) = 1 := by
    rw [hσ]
    field_simp
    ring
  have hf0 : ∀ v, 0 ≤ f v := fun v => by
    simp only [hf, Pi.add_apply]
    linarith [ind_nonneg A v, ind_nonneg B v]
  have hWf : ∀ v, avV f v = ((nbrs A v).card + 2 * (nbrs B v).card) / d := by
    intro v
    rw [hf, avV_add, avV_add, Pi.add_apply, Pi.add_apply, avV_ind, avV_ind]
    ring
  have hWf_le : ∀ v, avV f v ≤ 3 * μ := by
    intro v
    rw [hWf, ← hΔD, mul_div_assoc']
    gcongr
    linarith [hnA v, hnB v]
  have hh_le : ∀ v, |h v| ≤ 3 * μ := by
    intro v
    have h1 := avV_nonneg hf0 v
    have h2 := hWf_le v
    have h3 := avV_nonneg (avV_nonneg hf0) v
    have h4 : avV (avV f) v ≤ 3 * μ := (le_abs_self _).trans (avV_bound (by positivity)
      (fun w => by rw [abs_of_nonneg (avV_nonneg hf0 w)]; exact hWf_le w) v)
    simp only [hh, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith
  -- symmetry
  have hindE : Symm (indE P) := fun v i => by
    unfold indE
    rw [flip2, P.adj_comm]
  have hQs : Symm Qf := hindE.add hPHs
  have hx0s : Symm x0 := fun v i => by
    simp only [hx0, flip2, (hQs.av.av.av) v i, add_comm (h (fl i v))]
  have hcABs : Symm cAB := fun v i => by
    simp only [hcAB, flip2]
    ring
  have hcFs : Symm cF := fun v i => by
    simp only [hcF, flip2, forb_symm (fl i v)]
    split_ifs <;> ring
  have hcRs : Symm cR := fun v i => by
    simp only [hcR, flip2, R.adj_comm (fl i v)]
    split_ifs with h
    · rw [Excess.nok_partner hm h]
    · rfl
  -- the incident sums
  have hbdQ : bd Qf = f := by
    funext v
    have e1 : bd (indE P) v = (deg P v : ℝ) := by
      rw [deg_eq_card hP.le]
      simp only [bd, indE, sum_boole]
    have e2 : bd (indE P) v + ind H v = f v := by
      rw [e1]
      simp only [hf, Pi.add_apply]
      by_cases hv : v ∈ B
      · have hvA : v ∉ A := fun h => hAB v h hv
        rw [hP.degB v hv]
        by_cases hvH : v ∈ H <;> simp [ind, hv, hvA, hvH] <;> norm_num
      · have hvH : v ∉ H := fun h => hv (hHB h)
        have hdeg : (deg P v : ℝ) = ind A v := by
          unfold ind
          split_ifs with hvA
          · have h1 := hP.deg_le v hv
            have h2 : 0 < deg P v := by
              obtain ⟨w, hw⟩ := (mem_filter.mp (mem_sdiff.mp hvA).1).2
              exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
            have : deg P v = 1 := by omega
            exact_mod_cast this
          · have : deg P v = 0 := by
              unfold deg
              rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
              exact fun w hw => hvA (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, w, hw⟩, hv⟩)
            exact_mod_cast this
        rw [hdeg]
        simp [ind, hv, hvH]
    rw [hQf, bd_add, hPHb, e2]
  have hbdx0 : ∀ v, bd x0 v = avV f v := by
    intro v
    have e1 : ∑ i, (h v + h (fl i v)) / (d : ℝ) = h v + avV h v := by
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, avV]
      field_simp
    have e2 : bd (av (av (av Qf))) v = avV (avV (avV f)) v := by
      rw [bd_av_fun, bd_av_fun, bd_av_fun, hbdQ]
    have e3 : avV h v = avV (avV f) v - avV (avV (avV f)) v := by
      rw [hh, avV_sub, Pi.sub_apply]
    have e4 : bd x0 v = (∑ i, (h v + h (fl i v)) / (d : ℝ)) + bd (av (av (av Qf))) v := by
      simp only [bd, hx0, sum_add_distrib]
    rw [e4, e1, e2, e3, hh, Pi.sub_apply]
    ring
  have hbdAB : ∀ v ∈ B, bd cAB v = -avV f v := by
    intro v hv
    have hvA : v ∉ A := fun h => hAB v h hv
    have e : ∀ i, cAB v i = -(f (fl i v) / d) := by
      intro i
      simp only [hcAB, hf, Pi.add_apply]
      have h1 : ind B v = 1 := if_pos hv
      have h2 : ind A v = 0 := if_neg hvA
      rw [h1, h2]
      ring
    simp only [bd, e, sum_neg_distrib, ← sum_div, avV]
  have hbdAB' : ∀ v ∉ B, bd cAB v = -(ind A v * (nbrs B v).card / d) := by
    intro v hv
    have e : ∀ i, cAB v i = -(ind B (fl i v) * ind A v / d) := by
      intro i
      simp only [hcAB]
      have h1 : ind B v = 0 := if_neg hv
      rw [h1]
      ring
    simp only [bd, e, sum_neg_distrib, ← sum_div, ← sum_mul, sum_ind]
    ring
  have hcF_B : ∀ v i, OffB.onB B v i → cF v i = 0 := by
    intro v i hon
    simp only [hcF]
    refine if_neg fun h => ?_
    exact hon.elim (forb_notB h).1 (forb_notB h).2
  have hcR_B : ∀ v i, OffB.onB B v i → cR v i = 0 := by
    intro v i hon
    simp only [hcR]
    refine if_neg fun h => ?_
    exact hon.elim (hSB v (hRS _ _ h)) (hSB _ (hRS _ _ h.symm))
  have hcAB_B : ∀ v i, ¬ OffB.onB B v i → cAB v i = 0 := by
    intro v i hon
    have h1 : ind B v = 0 := if_neg fun h => hon (Or.inl h)
    have h2 : ind B (fl i v) = 0 := if_neg fun h => hon (Or.inr h)
    simp only [hcAB, h1, h2]
    ring
  have hbdcF_B : ∀ v ∈ B, bd cF v = 0 := fun v hv => sum_eq_zero fun i _ => hcF_B v i (Or.inl hv)
  have hbdcR_B : ∀ v ∈ B, bd cR v = 0 := fun v hv => sum_eq_zero fun i _ => hcR_B v i (Or.inl hv)
  have hnok_S : ∀ v, v ∉ S → Excess.nok R U v = 0 := by
    intro v hv
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ h => ?_)
    obtain ⟨m, hm', -⟩ := h
    exact hv (hRS _ _ hm')
  have hbdcR : ∀ v, bd cR v = -(ind S v * (σ * (d - 1 - Excess.nok R U v))) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
      obtain ⟨m, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hRQ hw)
      have : ind S v = 1 := if_pos hv
      rw [this, one_mul]
      simp only [bd]
      rw [sum_eq_single m (fun i _ hi => ?_) (fun h => absurd (mem_univ m) h)]
      · simp only [hcR, if_pos hw]
      · simp only [hcR]
        exact if_neg fun h => hi (hm v i m h hw)
    · have : ind S v = 0 := if_neg hv
      rw [this, zero_mul, neg_zero]
      refine sum_eq_zero fun i _ => ?_
      simp only [hcR]
      exact if_neg fun h => hv (hRS _ _ h)
  set x : Field d := x0 + cAB + cF + cR with hx
  have hxs : Symm x := ((hx0s.add hcABs).add hcFs).add hcRs
  have hbdx : ∀ v, bd x v = bd x0 v + bd cAB v + bd cF v + bd cR v := fun v => by rw [hx, bd_add, bd_add, bd_add]
  have hbdx_B : ∀ v ∈ B, bd x v = 0 := by
    intro v hv
    rw [hbdx, hbdx0, hbdAB v hv, hbdcF_B v hv, hbdcR_B v hv]
    ring
  -- sizes of the first two fields
  have hIQ0 : ∀ v i, 0 ≤ indE P v i := fun v i => by
    unfold indE
    split_ifs <;> norm_num
  have hbdIP : ∀ v, bd (indE P) v ≤ f v := by
    intro v
    have e : bd (indE P) v + ind H v = f v := by
      rw [← hPHb, ← bd_add, ← hQf, hbdQ]
    linarith [ind_nonneg H v]
  have hIP : IncLe (av (indE P)) (3 * μ) := by
    intro v
    have e : ∑ i, |av (indE P) v i| = bd (av (indE P)) v :=
      sum_congr rfl fun i _ => abs_of_nonneg (av_nonneg hIQ0 v i)
    rw [e, bd_av]
    exact (avV_mono hbdIP v).trans (hWf_le v)
  have hav3 : av (av (av Qf)) = av (av (av (indE P))) + av (av (av PH)) := by
    rw [hQf, av_add, av_add, av_add]
  have hx0_abs : ∀ v i, |x0 v i| ≤ 3 * σ0 := by
    intro v i
    have h1 : |(h v + h (fl i v)) / (d : ℝ)| ≤ σ0 := by
      rw [abs_div, abs_of_pos hD]
      have : |h v + h (fl i v)| ≤ 6 * μ := (abs_add_le _ _).trans (by linarith [hh_le v, hh_le (fl i v)])
      refine le_trans (div_le_div_of_nonneg_right this hD.le) ?_
      rw [mul_div_assoc, hμD]
      have h0 : (0 : ℝ) ≤ (d : ℝ) ^ (-(1797 / 1000) : ℝ) := Real.rpow_nonneg hD.le _
      linarith
    have h2 : |av (av (av (indE P))) v i| ≤ σ0 :=
      (hGP.cube v i).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
    have h3 : |av (av (av PH)) v i| ≤ σ0 := hPHc v i
    simp only [hx0, hav3, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (av (av (av (indE P))) v i) (av (av (av PH)) v i)
    linarith
  have hx0_inc : IncLe x0 (10 * μ) := by
    have h1 : IncLe (fun v i => (h v + h (fl i v)) / (d : ℝ)) (6 * μ) := by
      intro v
      have : ∀ i : Fin d, |(h v + h (fl i v)) / (d : ℝ)| ≤ 6 * μ / d := by
        intro i
        rw [abs_div, abs_of_pos hD]
        refine div_le_div_of_nonneg_right ?_ hD.le
        exact (abs_add_le _ _).trans (by linarith [hh_le v, hh_le (fl i v)])
      refine (sum_le_sum fun i _ => this i).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h2 : IncLe (av (av (av (indE P)))) (3 * μ) := hIP.av.av
    have h3 : IncLe (av (av (av PH))) μ :=
      hPHi.av.av.mono (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
    have h4 := h1.add (h2.add h3)
    have e : x0 = (fun v i => (h v + h (fl i v)) / (d : ℝ)) + (av (av (av (indE P))) + av (av (av PH))) := by
      rw [← hav3]
      rfl
    rw [e]
    exact h4.mono (by linarith)
  have hcAB_abs : ∀ v i, |cAB v i| ≤ 2 / d := by
    intro v i
    have hk : ∀ w, w ∈ B → ind A w = 0 := fun w hw => if_neg fun h => hAB w h hw
    have h1 : 0 ≤ ind B v * (ind A (fl i v) + ind B (fl i v)) + ind B (fl i v) * (ind A v + ind B v) := by
      have := ind_nonneg B v
      have := ind_nonneg B (fl i v)
      have := ind_nonneg A v
      have := ind_nonneg A (fl i v)
      positivity
    have hsum : ∀ w, ind A w + ind B w ≤ 1 := by
      intro w
      by_cases hw : w ∈ B
      · rw [hk w hw, zero_add]
        exact ind_le_one _ _
      · have : ind B w = 0 := if_neg hw
        rw [this, add_zero]
        exact ind_le_one _ _
    have h2 : ind B v * (ind A (fl i v) + ind B (fl i v)) + ind B (fl i v) * (ind A v + ind B v) ≤ 2 := by
      have a1 := mul_le_mul (ind_le_one B v) (hsum (fl i v))
        (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) zero_le_one
      have a2 := mul_le_mul (ind_le_one B (fl i v)) (hsum v)
        (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) zero_le_one
      linarith
    simp only [hcAB]
    rw [abs_neg, abs_of_nonneg (div_nonneg h1 hD.le)]
    exact div_le_div_of_nonneg_right h2 hD.le
  have hcAB_inc : IncLe cAB (3 * μ) := by
    intro v
    have hnp : ∀ i, cAB v i ≤ 0 := by
      intro i
      simp only [hcAB, neg_nonpos]
      have := ind_nonneg B v
      have := ind_nonneg B (fl i v)
      have := ind_nonneg A v
      have := ind_nonneg A (fl i v)
      positivity
    have e : ∑ i, |cAB v i| = -bd cAB v := by
      rw [bd, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => abs_of_nonpos (hnp i)
    rw [e]
    by_cases hv : v ∈ B
    · rw [hbdAB v hv, neg_neg]
      exact hWf_le v
    · rw [hbdAB' v hv, neg_neg]
      have h1 : ind A v * (nbrs B v).card ≤ Δ := by
        have := mul_le_mul (ind_le_one A v) ((hnB v).trans hβΔ) (Nat.cast_nonneg _) zero_le_one
        linarith
      refine le_trans (div_le_div_of_nonneg_right h1 hD.le) ?_
      rw [hΔD]
      linarith
  have hsmall : 2 + 4 * β ≤ (d : ℝ) / 2 := by linarith
  -- removal of the edges at `B`
  have hγ_eq : ∀ v i, OffB.onB B v i → x v i = x0 v i + cAB v i := fun v i hon => by
    simp only [hx, Pi.add_apply, hcF_B v i hon, hcR_B v i hon, add_zero]
  have hγ_inc : IncLe (fun v i => if OffB.onB B v i then x v i else 0) (13 * μ) := by
    refine ((hx0_inc.add hcAB_inc).mono (by linarith)).of_le fun v i => ?_
    split_ifs with hon
    · rw [hγ_eq v i hon]
      rfl
    · simp
  have h3σ : 3 * σ0 ≤ 1 / d := by
    have h24 : 24 ≤ 24 / alpha := (le_div_iff₀ hα).mpr (by linarith)
    have h1 := (mul_le_mul_of_nonneg_right h24 hσ00.le).trans e6
    rw [← one_div] at h1
    linarith
  have hγ_abs : ∀ v i, OffB.onB B v i → |x v i| ≤ 3 / d := by
    intro v i hon
    rw [hγ_eq v i hon]
    refine (abs_add_le _ _).trans ?_
    have h1 := hx0_abs v i
    have h2 := hcAB_abs v i
    have : (3 : ℝ) / d = 1 / d + 2 / d := by ring
    linarith
  obtain ⟨k, r, hks, hrs, hkr0, hbdkr, hkinc, hkabs, hrinc⟩ :=
    offB B hnB (by positivity) hsmall (by omega) hxs hbdx_B hγ_inc hγ_abs (by positivity)
  set x0off : Field d := fun v i => if OffB.onB B v i then 0 else x0 v i with hx0off
  set s : Field d := x0off + k + r with hs
  set x' : Field d := s + cF + cR with hx'
  have hk_abs : ∀ v i, |k v i| ≤ σ0 := by
    intro v i
    refine (hkabs v i).trans (le_trans ?_ e3)
    rw [← hμD]
    have h1 : β / d ≤ μ := by
      rw [← hΔD]
      exact div_le_div_of_nonneg_right hβΔ hD.le
    have e : 8 * β * (3 / d) / d = 24 * (β / d / d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hD.le) (by norm_num)
  have hr_inc : IncLe r σ0 := by
    refine hrinc.mono ?_
    have h1 : (2 + 4 * β) / d ≤ 6 * (β / d) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    have h2 : β / d * μ = (d : ℝ) ^ (-(212 / 125) : ℝ) := by
      rw [hβD, hμ, ← Real.rpow_add hD]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 13 * μ by positivity)
    have e : 10 * (6 * (β / d) * (13 * μ)) = 780 * (β / d * μ) := by ring
    rw [h2] at e
    linarith
  have hr_abs : ∀ v i, |r v i| ≤ σ0 := fun v i => hr_inc.entry v i
  have hs0 : ∀ v i, OffB.onB B v i → s v i = 0 := by
    intro v i hon
    have h1 := hkr0 v i hon
    simp only [hs, hx0off, Pi.add_apply, if_pos hon, h1.1, h1.2, add_zero]
  have hs_abs : ∀ v i, |s v i| ≤ 5 * σ0 := by
    intro v i
    have h1 : |x0off v i| ≤ 3 * σ0 := by
      simp only [hx0off]
      split_ifs
      · rw [abs_zero]; positivity
      · exact hx0_abs v i
    simp only [hs, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (x0off v i) (k v i)
    linarith [hk_abs v i, hr_abs v i]
  have hs_inc : IncLe s (76 * μ) := by
    have h1 : IncLe x0off (10 * μ) := hx0_inc.of_le fun v i => by
      simp only [hx0off]
      split_ifs <;> simp
    exact ((h1.add hkinc).add hr_inc).mono (by linarith)
  have hsS : Symm s := by
    have h1 : Symm x0off := fun v i => by simp only [hx0off, OffB.onB_symm, hx0s v i]
    exact (h1.add hks).add hrs
  have hx's : Symm x' := (hsS.add hcFs).add hcRs
  have hbdx' : ∀ v, bd x' v = bd x v := by
    intro v
    have e : (fun v i => if OffB.onB B v i then 0 else x v i) = x0off + cF + cR := by
      funext w i
      simp only [hx0off, Pi.add_apply]
      split_ifs with hon
      · rw [hcF_B w i hon, hcR_B w i hon]
        ring
      · simp only [hx, Pi.add_apply, hcAB_B w i hon, add_zero]
    have h1 := hbdkr v
    rw [e] at h1
    rw [← h1]
    simp only [hx', hs, bd_add]
    ring
  have hx'0 : ∀ v i, OffB.onB B v i → x' v i = 0 := by
    intro v i hon
    simp only [hx', Pi.add_apply, hs0 v i hon, hcF_B v i hon, hcR_B v i hon, add_zero]
  -- the forbidden edges and the edges of `R`
  have hcF0 : ∀ v i, 0 ≤ cF v i := by
    intro v i
    simp only [hcF]
    split_ifs
    · refine div_nonneg ?_ hD.le
      linarith [ind_le_one A v, ind_le_one A (fl i v)]
    · exact le_rfl
  have hcF_le : ∀ v i, cF v i ≤ 2 / d * (if Forb B P π v (fl i v) then 1 else 0) := by
    intro v i
    simp only [hcF]
    split_ifs
    · rw [mul_one]
      refine div_le_div_of_nonneg_right ?_ hD.le
      linarith [ind_nonneg A v, ind_nonneg A (fl i v)]
    · simp
  have hΔ1 : 1 ≤ Δ := hβ1.trans hβΔ
  have hFd : ∀ v, ((univ.filter fun i => Forb B P π v (fl i v)).card : ℝ) ≤ 3 * Δ := by
    intro v
    have h1 := forb_dirs hP hπ hHB v
    have h2 : ((univ.filter fun i => Forb B P π v (fl i v)).card : ℝ) ≤ (nbrs A v).card + 2 := by exact_mod_cast h1
    linarith [hnA v]
  have hcF_inc : IncLe cF (6 * μ) := by
    intro v
    have h1 : ∀ i, |cF v i| ≤ 2 / d * (if Forb B P π v (fl i v) then 1 else 0) := fun i => by
      rw [abs_of_nonneg (hcF0 v i)]
      exact hcF_le v i
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← mul_sum, sum_boole]
    refine (mul_le_mul_of_nonneg_left (hFd v) (by positivity)).trans (le_of_eq ?_)
    rw [← hΔD]
    ring
  have hτ : ∀ v w, R.Adj v w → 0 ≤ (d : ℝ) - 1 - Excess.nok R U v ∧ (d : ℝ) - 1 - Excess.nok R U v ≤ 4 * Δ := by
    intro v w hw
    obtain ⟨m, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hRQ hw)
    have h1 : (univ.filter fun i => Excess.ok R U v i) ⊆ univ.erase m := fun i hi =>
      mem_erase.mpr ⟨((Excess.ok_iff hm hw).mp (mem_filter.mp hi).2).1, mem_univ _⟩
    have h2 : (univ : Finset (Fin d)) ⊆
        (univ.filter fun i => Excess.ok R U v i) ∪ ({m} ∪ nbrs U v ∪ nbrs U (fl m v)) := by
      intro i _
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, nbrs, Excess.ok_iff hm hw]
      tauto
    have h3 := card_le_card h1
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
    have h4 := card_le_card h2
    rw [card_univ, Fintype.card_fin] at h4
    have h5 := card_union_le (univ.filter fun i => Excess.ok R U v i) ({m} ∪ nbrs U v ∪ nbrs U (fl m v))
    have h6 := card_union_le ({m} ∪ nbrs U v) (nbrs U (fl m v))
    have h7 := card_union_le {m} (nbrs U v)
    rw [card_singleton] at h7
    change Excess.nok R U v ≤ d - 1 at h3
    change d ≤ _ at h4
    have h8 : d ≤ Excess.nok R U v + (1 + (nbrs U v).card + (nbrs U (fl m v)).card) := by
      unfold Excess.nok
      omega
    have h9 : (d : ℝ) ≤ Excess.nok R U v + (1 + (nbrs U v).card + (nbrs U (fl m v)).card) := by exact_mod_cast h8
    have h10 : Excess.nok R U v + 1 ≤ d := by omega
    have h11 : (Excess.nok R U v : ℝ) + 1 ≤ d := by exact_mod_cast h10
    exact ⟨by linarith, by linarith [hnU v, hnU (fl m v)]⟩
  have hcR0 : ∀ v i, cR v i ≤ 0 := by
    intro v i
    simp only [hcR]
    split_ifs with hw
    · exact neg_nonpos.mpr (mul_nonneg hσ_nonneg (hτ v _ hw).1)
    · exact le_rfl
  have hcR_abs : ∀ v i, |cR v i| ≤ 4 * μ := by
    intro v i
    rw [abs_of_nonpos (hcR0 v i)]
    simp only [hcR]
    split_ifs with hw
    · rw [neg_neg]
      refine (mul_le_mul hσ_le (hτ v _ hw).2 (hτ v _ hw).1 (by positivity)).trans (le_of_eq ?_)
      rw [← hΔD]
      ring
    · rw [neg_zero]
      positivity
  have hcR_inc : IncLe cR (4 * μ) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
      obtain ⟨m, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hRQ hw)
      rw [sum_eq_single m (fun i _ hi => ?_) (fun h => absurd (mem_univ m) h)]
      · exact hcR_abs v m
      · simp only [hcR]
        rw [if_neg fun h => hi (hm v i m h hw), abs_zero]
    · refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) (by positivity)
      simp only [hcR]
      rw [if_neg fun h => hv (hRS _ _ h), abs_zero]
  have hx'_inc : IncLe x' (86 * μ) := ((hs_inc.add hcF_inc).add hcR_inc).mono (by linarith)
  -- what is kept and what is moved
  set G := ordinary B P π R with hG
  have hGadj : ∀ v i, G.Adj v (fl i v) ↔
      v ∉ B ∧ fl i v ∉ B ∧ ¬ R.Adj v (fl i v) ∧ ¬ Forb B P π v (fl i v) := by
    intro v i
    have hQ : (Q d).Adj v (fl i v) := RuskeySavage.adj_flip i v
    constructor
    · rintro ⟨-, h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, fun h => h.elim h4 h5⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨hQ, h1, h2, h3, fun h => h4 (Or.inl h), fun h => h4 (Or.inr h)⟩
  set kept : Field d := fun v i => if G.Adj v (fl i v) then max (x' v i) 0 else 0 with hkept
  set θ : Field d := x' - kept with hθ
  have hGs : ∀ v i, G.Adj (fl i v) (fl i (fl i v)) ↔ G.Adj v (fl i v) := fun v i => by
    rw [flip2, G.adj_comm]
  have hkepts : Symm kept := fun v i => by simp only [hkept, hGs, hx's v i]
  have hθs : Symm θ := hx's.sub hkepts
  have hkept0 : ∀ v i, 0 ≤ kept v i := by
    intro v i
    simp only [hkept]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hθ_abs : ∀ v i, |θ v i| ≤ |x' v i| := by
    intro v i
    simp only [hθ, hkept, Pi.sub_apply]
    split_ifs
    · rcases le_total (x' v i) 0 with h | h
      · rw [max_eq_right h, sub_zero]
      · rw [max_eq_left h, sub_self, abs_zero]
        exact abs_nonneg _
    · rw [sub_zero]
  have hθ_inc : IncLe θ (86 * μ) := hx'_inc.of_le hθ_abs
  set E : V d → Fin d → Prop := fun v i => G.Adj v (fl i v) ∧ ((v ∉ A ∧ v ∉ S) ∨ (fl i v ∉ A ∧ fl i v ∉ S)) with hE
  have hEs : ∀ v i, E (fl i v) i ↔ E v i := fun v i => by
    have h1 := hGs v i
    rw [flip2] at h1
    simp only [hE, flip2]
    exact and_congr h1 or_comm
  set c : ℝ := alpha * d ^ 3 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hgood : ∀ u i, θ u i ≠ 0 → c ≤ (goodT E u i).card := by
    intro u i hθu
    have hx'u : x' u i ≠ 0 := fun h => hθu (by
      have := hθ_abs u i
      rw [h, abs_zero] at this
      exact abs_nonpos_iff.mp this)
    have hon : ¬ OffB.onB B u i := fun h => hx'u (hx'0 u i h)
    have huB : u ∉ B := fun h => hon (Or.inl h)
    have hwB : fl i u ∉ B := fun h => hon (Or.inr h)
    have hUm : ∀ z, z ∉ U → z ∉ A ∧ z ∉ B := fun z h =>
      ⟨fun h' => h (mem_union_left _ h'), fun h' => h (mem_union_right _ h')⟩
    have hedge : ∀ (z : V d) (m : Fin d), z ∉ B → fl m z ∉ B →
        (z ∉ A ∧ z ∉ S) ∨ (fl m z ∉ A ∧ fl m z ∉ S) → ¬ Forb B P π z (fl m z) → E z m := by
      intro z m h1 h2 h3 h4
      have hR : ¬ R.Adj z (fl m z) := fun h =>
        h3.elim (fun h' => h'.2 (hRS _ _ h)) fun h' => h'.2 (hRS _ _ h.symm)
      exact ⟨(hGadj z m).mpr ⟨h1, h2, hR, h4⟩, h3⟩
    have h1 := good_triples (E := E) (F := Forb B P π) (A := A) (B := B) (S := S) (U := U) (Δ := Δ) hUm
      (fun _ _ h => forb_A h) hnU hFd hedge hroom u i huB hwB
    have h4 : 18 * Δ * (d : ℝ) ^ 2 ≤ c := by
      have h5 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ alpha * d ^ 2 / 2 by positivity)
      have e : 36 / alpha * Δ * (alpha * d ^ 2 / 2) = 18 * Δ * (d : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e] at h5
      refine h5.trans (le_of_eq ?_)
      rw [hc]
      ring
    have h6 : 2 * c = alpha * d ^ 3 := by rw [hc]; ring
    linarith
  obtain ⟨o, p, K, hos, hps, hop0, hbdop, hoabs, hK, hpK⟩ := reroute hEs hθs hθ_inc hc0 hgood
  -- the pieces that are moved
  have ho_le : ∀ v i, |o v i| ≤ Co * (μ / d) := by
    intro v i
    refine (hoabs v i).trans (le_of_eq ?_)
    simp only [hc, Co]
    field_simp
    ring
  have ho_σ : ∀ v i, |o v i| ≤ σ0 := fun v i => (ho_le v i).trans (by rw [hμD]; exact e5)
  have hCo : 0 ≤ Co := by positivity
  have ho_inc : IncLe o (Co * μ) := by
    intro v
    refine (sum_le_sum fun i _ => ho_le v i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set sa : Field d := fun v i => |s v i| with hsa
  set ra : Field d := fun v i => |cR v i| with hra
  set ta : Field d := fun v i => |θ v i| with hta
  have hθ_parts : ∀ v i, |θ v i| ≤ sa v i + cF v i + ra v i := by
    intro v i
    refine (hθ_abs v i).trans ?_
    simp only [hx', Pi.add_apply, hsa, hra]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_of_nonneg (hcF0 v i)]
  have hx'_up : ∀ v i, x' v i ≤ sa v i + cF v i := by
    intro v i
    simp only [hx', Pi.add_apply, hsa]
    linarith [le_abs_self (s v i), hcR0 v i]
  have hθ_up : ∀ v i, θ v i ≤ sa v i + cF v i := by
    intro v i
    have h0 : 0 ≤ sa v i + cF v i := add_nonneg (abs_nonneg _) (hcF0 v i)
    simp only [hθ, hkept, Pi.sub_apply]
    split_ifs
    · linarith [le_max_left (x' v i) 0]
    · rw [sub_zero]
      exact hx'_up v i
  have hK0 : ∀ v i j k l, 0 ≤ K v i j k l ∧ K v i j k l ≤ 1 / c := hK
  have hpP : ∀ (g : Field d) v i, (∀ w, |θ w i| ≤ g w i) → |p v i| ≤ P3 c g v i := by
    intro g v i hg
    rw [hpK v i, abs_neg]
    have e : P3 c g v i = ∑ j, ∑ k, ∑ l, 1 / c * g (fl j (fl k (fl l v))) i := by
      simp only [P3, Fintype.sum_prod_type, ← mul_sum]
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)))
    rw [abs_mul, abs_of_nonneg (hK0 _ _ _ _ _).1]
    exact mul_le_mul (hK0 _ _ _ _ _).2 (hg _) (abs_nonneg _) (by positivity)
  have hp_low : ∀ v i, -(P3 c (sa + cF) v i) ≤ p v i := by
    intro v i
    rw [hpK v i, neg_le_neg_iff]
    have e : P3 c (sa + cF) v i = ∑ j, ∑ k, ∑ l, 1 / c * (sa + cF) (fl j (fl k (fl l v))) i := by
      simp only [P3, Fintype.sum_prod_type, ← mul_sum]
      ring
    rw [e]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (hθ_up _ _) (hK0 _ _ _ _ _).1) ?_
    exact mul_le_mul_of_nonneg_right (hK0 _ _ _ _ _).2 (add_nonneg (abs_nonneg _) (hcF0 _ _))
  have hP3add : ∀ (g g' : Field d), P3 c (g + g') = P3 c g + P3 c g' := by
    intro g g'
    funext v i
    simp only [P3, Pi.add_apply, sum_add_distrib, add_div]
  have hcube : (d : ℝ) ^ 3 / c = 2 / alpha := by
    rw [hc]
    field_simp
  have hPsa : ∀ v i, P3 c sa v i ≤ 10 * σ0 / alpha := by
    intro v i
    unfold P3
    rw [div_le_iff₀ hc0]
    refine (sum_le_sum fun t _ => hs_abs _ i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, card_triples, hc]
    field_simp
    ring
  have hPcF : ∀ v i, P3 c cF v i ≤ σ0 / alpha := by
    intro v i
    have hcnt : ∀ z : V d, ((univ.filter fun t : Fin d × Fin d × Fin d => fl t.1 (fl t.2.1 (fl t.2.2 z)) ∈ A).card : ℝ)
        ≤ (d : ℝ) ^ 2 * Δ := by
      intro z
      refine cnt3 (fun j k l => fl j (fl k (fl l z)) ∈ A) fun j k => ?_
      have e : (univ.filter fun l => fl j (fl k (fl l z)) ∈ A) = nbrs A (fl j (fl k z)) := by
        refine filter_congr fun l _ => ?_
        rw [flip_comm k l, flip_comm j l]
      rw [e]
      exact hnA _
    have h1 : ∑ t : Fin d × Fin d × Fin d, cF (fl t.1 (fl t.2.1 (fl t.2.2 v))) i ≤ 2 / d * (2 * ((d : ℝ) ^ 2 * Δ)) := by
      have h2 : ∀ t : Fin d × Fin d × Fin d, cF (fl t.1 (fl t.2.1 (fl t.2.2 v))) i ≤
          2 / d * ((if fl t.1 (fl t.2.1 (fl t.2.2 v)) ∈ A then 1 else 0) +
            (if fl t.1 (fl t.2.1 (fl t.2.2 (fl i v))) ∈ A then 1 else 0)) := by
        intro t
        refine (hcF_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have e : fl i (fl t.1 (fl t.2.1 (fl t.2.2 v))) = fl t.1 (fl t.2.1 (fl t.2.2 (fl i v))) := by
          rw [flip_comm i t.1, flip_comm i t.2.1, flip_comm i t.2.2]
        split_ifs with hF a1 a2 a2 <;> try norm_num
        rcases forb_A hF with h | h
        · exact a1 h
        · rw [e] at h
          exact a2 h
      refine (sum_le_sum fun t _ => h2 t).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_boole, sum_boole, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hcnt v) (hcnt (fl i v))) (by positivity)
    unfold P3
    rw [div_le_iff₀ hc0]
    refine h1.trans ?_
    have h3 : 8 * (μ / d) ≤ σ0 := by
      have h0 : (0 : ℝ) ≤ μ / d := by positivity
      have h4 : 24 * (μ / d) ≤ σ0 := by rw [hμD]; exact e3
      linarith
    have e : σ0 / alpha * c = σ0 * (d : ℝ) ^ 3 / 2 := by
      rw [hc]
      field_simp
    have e' : 2 / d * (2 * ((d : ℝ) ^ 2 * Δ)) = 8 * (μ / d) * (d : ℝ) ^ 3 / 2 := by
      rw [← hΔD]
      field_simp
      ring
    rw [e, e']
    gcongr
  have hp_σ : ∀ v i, -(11 * σ0 / alpha) ≤ p v i := by
    intro v i
    refine le_trans (neg_le_neg ?_) (hp_low v i)
    rw [hP3add, Pi.add_apply, Pi.add_apply]
    have := hPsa v i
    have := hPcF v i
    have e : 11 * σ0 / alpha = 10 * σ0 / alpha + σ0 / alpha := by ring
    linarith
  set w : Field d := kept + o + p with hwdef
  set z : Field d := fun v i => if G.Adj v (fl i v) then
    ind S v / d + ind S (fl i v) / d + σ * Excess.D R U v i else 0 with hz
  have hGE : ∀ v i, ¬ G.Adj v (fl i v) → o v i = 0 ∧ p v i = 0 := fun v i h => hop0 v i fun hE' => h hE'.1
  -- the incident norm of `w`
  have hkept_inc : IncLe kept (86 * μ) := hx'_inc.of_le fun v i => by
    rw [abs_of_nonneg (hkept0 v i)]
    simp only [hkept]
    split_ifs
    · exact max_le (le_abs_self _) (abs_nonneg _)
    · exact abs_nonneg _
  have hta_inc : IncLe ta (86 * μ) := hθ_inc.of_le fun v i => by simp [hta]
  have hp_inc : IncLe p (172 / alpha * μ) := by
    have h1 := (P3_inc hc0 hta_inc).mono (b := 172 / alpha * μ) (le_of_eq (by rw [hcube]; ring))
    refine h1.of_le fun v i => ?_
    exact (hpP ta v i fun _ => le_rfl).trans (le_abs_self _)
  have hw_inc : IncLe w ((d : ℝ) ^ (-(78 / 100) : ℝ)) :=
    ((hkept_inc.add ho_inc).add hp_inc).mono (le_trans (le_of_eq (by ring)) e7)
  -- the weights `y⁰`
  have hgg : ∀ v, gg B P R v = ind A v + ind S v := by
    intro v
    unfold gg ind
    rw [← hA, ← hS]
    by_cases h1 : v ∈ A
    · have h2 : v ∉ S := fun h => hAS v h h1
      simp [h1, h2]
    · by_cases h2 : v ∈ S <;> simp [h1, h2]
  have hgg1 : ∀ v, gg B P R v ≤ 1 := fun v => ind_le_one _ _
  have hy0 : ∀ v i, 0 ≤ (2 - gg B P R v - gg B P R (fl i v)) / d := fun v i =>
    div_nonneg (by linarith [hgg1 v, hgg1 (fl i v)]) hD.le
  have hmain : ∀ v i, G.Adj v (fl i v) → w v i < 0 →
      1 / (d : ℝ) ≤ (2 - gg B P R v - gg B P R (fl i v)) / d ∧ -(1 / (2 * d)) ≤ w v i := by
    intro v i _ hneg
    have hk := hkept0 v i
    have hop : o v i + p v i < 0 := by
      simp only [hwdef, Pi.add_apply] at hneg
      linarith
    have hE' : E v i := by
      by_contra h
      rw [(hop0 v i h).1, (hop0 v i h).2] at hop
      simp at hop
    constructor
    · refine div_le_div_of_nonneg_right ?_ hD.le
      have key : ∀ u, u ∉ A → u ∉ S → gg B P R u = 0 := by
        intro u h1 h2
        rw [hgg, ind, ind, if_neg h1, if_neg h2, add_zero]
      rcases hE'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [key v h1 h2]
        linarith [hgg1 (fl i v)]
      · rw [key _ h1 h2]
        linarith [hgg1 v]
    · have h1 := (abs_le.mp (ho_σ v i)).1
      have h2 := hp_σ v i
      have h3 : σ0 + 11 * σ0 / alpha ≤ 12 * σ0 / alpha := by
        have h4 : σ0 ≤ σ0 / alpha := by
          rw [le_div_iff₀ hα]
          exact mul_le_of_le_one_right hσ00.le hα1
        have e : 12 * σ0 / alpha = σ0 / alpha + 11 * σ0 / alpha := by ring
        linarith
      have h5 : 12 * σ0 / alpha ≤ 1 / (2 * d) := by
        have e : 12 * σ0 / alpha = 24 / alpha * σ0 / 2 := by ring
        have e' : (1 : ℝ) / (2 * d) = (d : ℝ)⁻¹ / 2 := by
          rw [one_div, mul_inv]
          ring
        rw [e, e']
        exact div_le_div_of_nonneg_right e6 (by norm_num)
      simp only [hwdef, Pi.add_apply]
      linarith
  -- the margin (6.5)
  have hnu : ∀ v i, (nu R v i : ℝ) ≤ (1 - alpha) * d := by
    intro v i
    have h1 : nu R v i ≤ (nbrs S v).card := card_le_card fun j hj =>
      mem_filter.mpr ⟨mem_univ _, hRS _ _ (mem_filter.mp hj).2⟩
    have h2 := hroom v i
    have h3 : ((triples i).filter fun t => Disjoint (six v i t.1 t.2.1 t.2.2) S) ⊆
        univ.filter fun t : Fin d × Fin d × Fin d => fl t.1 v ∉ S := by
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mp (mem_filter.mp ht).2 ?_⟩
      simp [six]
    have h4 := cnt1 (fun j _ _ => fl j v ∉ S) (N := (d : ℝ) - (nbrs S v).card) fun _ _ => by
      have h5 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun j => fl j v ∈ S)
      rw [card_univ, Fintype.card_fin] at h5
      have h6 : ((nbrs S v).card : ℝ) + ((univ.filter fun j => fl j v ∉ S).card : ℝ) = d := by
        unfold nbrs
        exact_mod_cast h5
      linarith
    have h7 : alpha * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 * ((d : ℝ) - (nbrs S v).card) :=
      h2.trans (le_trans (by exact_mod_cast card_le_card h3) h4)
    have h8 : alpha * d ≤ (d : ℝ) - (nbrs S v).card := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (d : ℝ) ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) h7
      ring
    have h9 : (nu R v i : ℝ) ≤ (nbrs S v).card := by exact_mod_cast h1
    linarith
  have hD_le : ∀ v i, σ * Excess.D R U v i ≤ (nu R v i : ℝ) / d := by
    intro v i
    have h1 : Excess.D R U v i ≤ nu R v i := by
      have h2 : ((Excess.adds R U v i).card : ℝ) ≤ nu R v i := by exact_mod_cast Excess.adds_le_nu v i
      unfold Excess.D
      linarith [Excess.sub_nonneg' (R := R) (U := U) v i]
    refine (mul_le_mul_of_nonneg_left h1 hσ_nonneg).trans ?_
    refine (mul_le_mul_of_nonneg_right hσ_le (Nat.cast_nonneg _)).trans_eq ?_
    ring
  refine ⟨z, w, ?_⟩
  constructor
  · intro v i
    have h1 : Excess.D R U (fl i v) i = Excess.D R U v i := Excess.D_symm hm hRU v i
    have h2 := hGs v i
    rw [flip2] at h2
    simp only [hz, h1, flip2, h2]
    split_ifs <;> ring
  · exact (hkepts.add hos).add hps
  · intro v i h
    refine ⟨if_neg h, ?_⟩
    have := hGE v i h
    simp only [hwdef, Pi.add_apply, hkept, if_neg h, this.1, this.2, add_zero]
  · intro v hv
    -- the sum of `w` is that of `x`
    have hbdw : bd w v = bd x v := by
      have h1 : bd w v = bd kept v + bd o v + bd p v := by rw [hwdef, bd_add, bd_add]
      have h2 : bd θ v = bd x' v - bd kept v := by rw [hθ, bd_sub]
      rw [h1, ← hbdx' v]
      linarith [hbdop v]
    have hsum_w : ∑ i, (if G.Adj v (fl i v) then w v i else 0) = bd w v := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · have := hGE v i h
        simp only [hwdef, Pi.add_apply, hkept, if_neg h, this.1, this.2, add_zero]
    have hper : ∀ i, (if G.Adj v (fl i v) then (2 - gg B P R v - gg B P R (fl i v)) / d + z v i else 0) =
        (2 - ind A v - ind A (fl i v)) / d + σ * Excess.D R U v i - ind B (fl i v) * ((2 - ind A v) / d)
          - cF v i - (if R.Adj v (fl i v) then 2 / (d : ℝ) else 0) := by
      intro i
      have hD0 : ¬ (v ∉ U ∧ fl i v ∉ U ∧ ¬ R.Adj v (fl i v)) → Excess.D R U v i = 0 := fun h =>
        by_contra fun hc' => h (Excess.D_supp hm hRU hc')
      split_ifs with hGa hRa hRa
      · exact absurd hRa ((hGadj v i).mp hGa).2.2.1
      · have h := (hGadj v i).mp hGa
        have h1 : ind B (fl i v) = 0 := if_neg h.2.1
        have h2 : cF v i = 0 := if_neg h.2.2.2
        simp only [hz, if_pos hGa, hgg, h1, h2]
        ring
      · -- an edge of `R`
        have h1 : v ∈ S := hRS _ _ hRa
        have h2 : fl i v ∈ S := hRS _ _ hRa.symm
        have h3 : ind A v = 0 := if_neg (hAS _ h1)
        have h4 : ind A (fl i v) = 0 := if_neg (hAS _ h2)
        have h5 : ind B (fl i v) = 0 := if_neg (hSB _ h2)
        have h6 : cF v i = 0 := if_neg fun h => (forb_A h).elim (hAS _ h1) (hAS _ h2)
        rw [hD0 fun h => h.2.2 hRa, h3, h4, h5, h6]
        ring
      · by_cases hB' : fl i v ∈ B
        · have h1 : ind B (fl i v) = 1 := if_pos hB'
          have h2 : ind A (fl i v) = 0 := if_neg fun h => hAB _ h hB'
          have h3 : cF v i = 0 := hcF_B v i (Or.inr hB')
          rw [hD0 fun h => h.2.1 (mem_union_right _ hB'), h1, h2, h3]
          ring
        · have hF : Forb B P π v (fl i v) := by
            by_contra h
            exact hGa ((hGadj v i).mpr ⟨hv, hB', hRa, h⟩)
          have h1 : ind B (fl i v) = 0 := if_neg hB'
          have h2 : cF v i = (2 - ind A v - ind A (fl i v)) / d := if_pos hF
          have h3 : Excess.D R U v i = 0 := hD0 fun h => (forb_A hF).elim
            (fun h' => h.1 (mem_union_left _ h')) fun h' => h.2.1 (mem_union_left _ h')
          rw [h1, h2, h3]
          ring
    have hsplit : ∑ i, (if G.Adj v (fl i v) then
          (2 - gg B P R v - gg B P R (fl i v)) / d + z v i + w v i else 0) =
        ∑ i, (if G.Adj v (fl i v) then (2 - gg B P R v - gg B P R (fl i v)) / d + z v i else 0) +
          ∑ i, (if G.Adj v (fl i v) then w v i else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hsplit, hsum_w, hbdw]
    simp only [hper, sum_sub_distrib, sum_add_distrib]
    have t1 : ∑ i : Fin d, (2 - ind A v - ind A (fl i v)) / (d : ℝ) = (2 - ind A v) - (nbrs A v).card / d := by
      rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ind]
      field_simp
    have t2 : ∑ i, σ * Excess.D R U v i = -(σ * Excess.nok R U v) := by
      rw [← mul_sum]
      have := Excess.bd_D hm hRU v
      unfold bd at this
      rw [this]
      ring
    have t3 : ∑ i, ind B (fl i v) * ((2 - ind A v) / d) = (nbrs B v).card * ((2 - ind A v) / d) := by
      rw [← sum_mul, sum_ind]
    have t4 : ∑ i, cF v i = bd cF v := rfl
    have t5 : ∑ i, (if R.Adj v (fl i v) then 2 / (d : ℝ) else 0) = ind S v * (2 / d) := by
      by_cases h : v ∈ S
      · obtain ⟨u, hu⟩ := (mem_filter.mp h).2
        obtain ⟨m, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hRQ hu)
        have h1 : ind S v = 1 := if_pos h
        rw [sum_eq_single m (fun i _ hi => if_neg fun h' => hi (hm v i m h' hu)) (fun h => absurd (mem_univ m) h),
          if_pos hu, h1, one_mul]
      · have h1 : ind S v = 0 := if_neg h
        rw [h1, zero_mul]
        exact sum_eq_zero fun i _ => if_neg fun h' => h (hRS _ _ h')
    have hnok : (Excess.nok R U v : ℝ) = ind S v * Excess.nok R U v := by
      by_cases h : v ∈ S
      · have h1 : ind S v = 1 := if_pos h
        rw [h1, one_mul]
      · rw [hnok_S v h]
        simp
    rw [t1, t2, t3, t4, t5, hbdx, hbdx0, hbdAB' v hv, hbdcR, hWf, hgg]
    have hσ' : σ * (d - 1) = 1 - 2 / d := by linarith
    have e : ind S v * (σ * (d - 1 - Excess.nok R U v)) = ind S v * (1 - 2 / d) - σ * Excess.nok R U v := by
      have : ind S v * (σ * (d - 1 - Excess.nok R U v)) =
          ind S v * (σ * (d - 1)) - σ * (ind S v * Excess.nok R U v) := by ring
      rw [this, ← hnok, hσ']
    rw [e]
    ring
  · intro v i
    simp only [hz]
    split_ifs with hGa
    · have h1 : -(ind S v + ind S (fl i v)) ≤ Excess.D R U v i := by
        unfold Excess.D
        have := Excess.sub_le hm hRU v i
        have h2 : (0 : ℝ) ≤ (Excess.adds R U v i).card := Nat.cast_nonneg _
        rw [← hS] at this
        linarith
      have h3 : 0 ≤ ind S v + ind S (fl i v) := add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
      have h4 := mul_le_mul_of_nonneg_left h1 hσ_nonneg
      have h5 := mul_le_mul_of_nonneg_right hσ_le h3
      have e : ind S v / (d : ℝ) + ind S (fl i v) / d = 1 / d * (ind S v + ind S (fl i v)) := by ring
      linarith
    · exact le_rfl
  · intro v i
    simp only [hz]
    rw [← hS]
    have h3 : 0 ≤ ind S v := ind_nonneg _ _
    have h4 : 0 ≤ ind S (fl i v) := ind_nonneg _ _
    split_ifs with hGa
    · have h1 := hD_le v i
      have e : ((nu R v i : ℝ) + ind S v + ind S (fl i v)) / d = ind S v / d + ind S (fl i v) / d + (nu R v i : ℝ) / d := by
        ring
      linarith
    · have : (0 : ℝ) ≤ nu R v i := Nat.cast_nonneg _
      positivity
  · intro v i hGa
    rcases lt_or_ge (w v i) 0 with h | h
    · have h1 := hmain v i hGa h
      have h2 : (1 : ℝ) / (2 * d) ≤ 1 / d := one_div_le_one_div_of_le hD (by linarith)
      linarith
    · exact add_nonneg (hy0 v i) h
  · intro v i hGa
    have h1 := hD_le v i
    have h2 := hnu v i
    have h3 := (le_abs_self _).trans (hw_inc.entry v i)
    have h4 : (2 - gg B P R v - gg B P R (fl i v)) / d + z v i ≤ 2 / d + (1 - alpha) := by
      have e : (2 - gg B P R v - gg B P R (fl i v)) / d + z v i =
          (2 - ind A v - ind A (fl i v)) / d + σ * Excess.D R U v i := by
        simp only [hz, if_pos hGa, hgg]
        ring
      have h5 : (2 - ind A v - ind A (fl i v)) / (d : ℝ) ≤ 2 / d :=
        div_le_div_of_nonneg_right (by linarith [ind_nonneg A v, ind_nonneg A (fl i v)]) hD.le
      have h6 : (nu R v i : ℝ) / d ≤ 1 - alpha := (div_le_iff₀ hD).mpr h2
      rw [e]
      linarith
    have h7 : 2 / (d : ℝ) ≤ alpha / 4 := by
      rw [div_le_iff₀ hD]
      have h8 : 16 ≤ alpha * d := by
        have h9 := e8
        rw [← div_eq_mul_inv, div_le_one hD, div_le_iff₀ hα] at h9
        linarith
      linarith
    have h10 : (d : ℝ) ^ (-(78 / 100) : ℝ) ≤ alpha / 4 := by
      have h9 := e9
      rw [div_mul_eq_mul_div, div_le_one hα] at h9
      linarith
    linarith
  · intro v i hGa h
    have h1 := hmain v i hGa h
    have e : (1 : ℝ) / d = 1 / (2 * d) + 1 / (2 * d) := by
      field_simp
      ring
    linarith [h1.1, h1.2]
  · exact hw_inc
  · have hCk : ∀ v i, kept v i ≤ sa v i + cF v i := by
      intro v i
      have h0 : 0 ≤ sa v i + cF v i := add_nonneg (abs_nonneg _) (hcF0 v i)
      simp only [hkept]
      split_ifs
      · exact max_le (hx'_up v i) h0
      · exact h0
    have hPnn : ∀ (g : Field d), (∀ v i, 0 ≤ g v i) → ∀ v i, 0 ≤ P3 c g v i := fun g hg v i =>
      div_nonneg (sum_nonneg fun _ _ => hg _ _) hc0.le
    have hw_abs : ∀ v i, |w v i| ≤ sa v i + cF v i + |o v i| + P3 c sa v i + P3 c cF v i + P3 c ra v i := by
      intro v i
      have h1 : |p v i| ≤ P3 c (sa + cF + ra) v i := hpP _ v i fun u => hθ_parts u i
      rw [hP3add, hP3add] at h1
      simp only [Pi.add_apply] at h1
      have h2 := hCk v i
      have h3 := hkept0 v i
      have h4 : |w v i| ≤ kept v i + |o v i| + |p v i| := by
        simp only [hwdef, Pi.add_apply]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) le_rfl)
        rw [abs_of_nonneg h3]
      linarith
    have hsa_sq : sq sa = sq s := by simp only [sq, hsa, sq_abs]
    have hra_sq : sq ra = sq cR := by simp only [sq, hra, sq_abs]
    have hV : (0 : ℝ) ≤ 2 ^ d := by positivity
    have hσμ' : σ0 * μ = (d : ℝ) ^ (-(2197 / 1000) : ℝ) := by
      rw [hσ0, hμ, ← Real.rpow_add hD]
      norm_num
    have s_sq : sq s ≤ 380 * (2 ^ d * (σ0 * μ)) := by
      refine (sq_le_of (by positivity) hs_abs hs_inc).trans_eq ?_
      ring
    have hAcard : (A.card : ℝ) ≤ 2 * B.card := by
      have h1 : A ⊆ B.biUnion fun b => univ.filter fun u => P.Adj b u := by
        intro u hu
        obtain ⟨h2, h3⟩ := mem_sdiff.mp hu
        obtain ⟨b, hb⟩ := (mem_filter.mp h2).2
        have hbB : b ∈ B := by
          by_contra h
          exact h ((hP.one _ _ hb.symm).mpr h3 |> fun h' => by_contra fun _ => h h')
        exact mem_biUnion.mpr ⟨b, hbB, mem_filter.mpr ⟨mem_univ _, hb.symm⟩⟩
      have h4 : ∀ b ∈ B, (univ.filter fun u => P.Adj b u).card ≤ 2 := by
        intro b hb
        have h5 : (univ.filter fun u => P.Adj b u).card = deg P b := by
          unfold deg
          rw [← Set.ncard_coe_finset]
          congr 1
          ext u
          simp
        rw [h5, hP.degB b hb]
        split_ifs <;> omega
      have h6 := (card_le_card h1).trans card_biUnion_le
      have h7 := h6.trans (sum_le_sum h4)
      rw [sum_const, smul_eq_mul] at h7
      have h8 : A.card ≤ 2 * B.card := by omega
      exact_mod_cast h8
    have cF_sq : sq cF ≤ 32 * (2 ^ d * (σ0 * μ)) := by
      have h1 : sq cF ≤ (2 / (d : ℝ)) ^ 2 * ∑ v, ∑ i, (if Forb B P π v (fl i v) then (1 : ℝ) else 0) := by
        rw [sq, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have h2 := pow_le_pow_left₀ (hcF0 v i) (hcF_le v i) 2
        refine h2.trans (le_of_eq ?_)
        split_ifs <;> ring
      have h3 := forb_total hP hπ hHB
      have h4 : ∑ v, ∑ i, (if Forb B P π v (fl i v) then (1 : ℝ) else 0) ≤
          8 * (2 ^ d * (d : ℝ) ^ (-(899 / 1000) : ℝ)) := by
        rw [← hA] at h3
        linarith [hB.card]
      refine (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans ?_
      have h5 : (d : ℝ) ^ (-(899 / 1000) : ℝ) / d ^ 2 ≤ σ0 * μ := by
        rw [hσμ', ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_sub hD]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have e : (2 / (d : ℝ)) ^ 2 * (8 * (2 ^ d * (d : ℝ) ^ (-(899 / 1000) : ℝ))) =
          32 * (2 ^ d * ((d : ℝ) ^ (-(899 / 1000) : ℝ) / d ^ 2)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hV) (by norm_num)
    have o_sq : sq o ≤ Co ^ 2 * (2 ^ d * (σ0 * μ)) := by
      refine (sq_le_of (by positivity) ho_le ho_inc).trans ?_
      have h1 : μ / d ≤ σ0 := by
        rw [hμD]
        refine le_trans ?_ e3
        exact le_mul_of_one_le_left (Real.rpow_nonneg hD.le _) (by norm_num)
      have e : 2 ^ d * (Co * (μ / d) * (Co * μ)) = Co ^ 2 * (2 ^ d * (μ / d * μ)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hμ0.le) hV)
        (by positivity)
    have cR_sq : sq cR ≤ 16 * (S.card * μ ^ 2) := by
      have h1 : ∀ v, ∑ i, cR v i ^ 2 ≤ if v ∈ S then 16 * μ ^ 2 else 0 := by
        intro v
        split_ifs with hv
        · calc ∑ i, cR v i ^ 2 ≤ ∑ i, 4 * μ * |cR v i| := by
                refine sum_le_sum fun i _ => ?_
                rw [← sq_abs, pow_two]
                exact mul_le_mul_of_nonneg_right (hcR_abs v i) (abs_nonneg _)
            _ = 4 * μ * ∑ i, |cR v i| := (mul_sum _ _ _).symm
            _ ≤ 4 * μ * (4 * μ) := mul_le_mul_of_nonneg_left (hcR_inc v) (by positivity)
            _ = 16 * μ ^ 2 := by ring
        · refine le_of_eq (sum_eq_zero fun i _ => ?_)
          have : cR v i = 0 := if_neg fun h => hv (hRS _ _ h)
          rw [this]
          ring
      refine (sum_le_sum fun v _ => h1 v).trans_eq ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring
    have hμ2 : μ ^ 2 = (d : ℝ) ^ (-(797 / 500) : ℝ) := by
      rw [hμ, pow_two, ← Real.rpow_add hD]
      norm_num
    have htot : sq w ≤ (C3 * 412 + 6 * Co ^ 2) * (2 ^ d * (σ0 * μ)) + 16 * C3 * (S.card * μ ^ 2) := by
      have h4 : sq w ≤ C3 * (sq s + sq cF) + 6 * sq o + C3 * sq cR := by
        have h := sq_six w sa cF o ra hc0 hw_abs
        have e : ((d : ℝ) ^ 3 / c) ^ 2 = 4 / alpha ^ 2 := by
          rw [hcube]
          ring
        rw [e, hsa_sq, hra_sq] at h
        have hq : (0 : ℝ) ≤ 4 / alpha ^ 2 := by positivity
        have h0 := sq_nonneg' cR
        refine h.trans ?_
        have e2 : C3 * (sq s + sq cF) + 6 * sq o + C3 * sq cR =
            6 * (1 + 4 / alpha ^ 2) * (sq s + sq cF + sq cR) + 6 * sq o := by
          simp only [C3]
          ring
        rw [e2]
      have hC3 : 0 ≤ C3 := by positivity
      have h5 := mul_le_mul_of_nonneg_left (add_le_add s_sq cF_sq) hC3
      have h6 := mul_le_mul_of_nonneg_left cR_sq hC3
      have e : (C3 * 412 + 6 * Co ^ 2) * (2 ^ d * (σ0 * μ)) + 16 * C3 * (S.card * μ ^ 2) =
          C3 * (380 * (2 ^ d * (σ0 * μ)) + 32 * (2 ^ d * (σ0 * μ))) + 6 * (Co ^ 2 * (2 ^ d * (σ0 * μ)))
            + C3 * (16 * (S.card * μ ^ 2)) := by ring
      rw [e]
      linarith only [h4, h5, h6, o_sq]
    refine htot.trans (add_le_add ?_ ?_)
    · rw [hσμ']
      have e : (C3 * 412 + 6 * Co ^ 2) * (2 ^ d * (d : ℝ) ^ (-(2197 / 1000) : ℝ)) =
          2 ^ d * ((C3 * 412 + 6 * Co ^ 2) * (d : ℝ) ^ (-(2197 / 1000) : ℝ)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left e10 hV
    · rw [hμ2, ← hS]
      have e : 16 * C3 * ((S.card : ℝ) * (d : ℝ) ^ (-(797 / 500) : ℝ)) =
          (S.card : ℝ) * (16 * C3 * (d : ℝ) ^ (-(797 / 500) : ℝ)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left e11 (Nat.cast_nonneg _)

end GrayFine
