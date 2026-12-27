module

public import CircularSchedules.Kernel.Family

/-!
# An invariant 0-1 kernel is close to a constant

On the complement of the invariant functions use `orth_bound`. An invariant function is constant on the generic points; the
other points are few, and few in every row and column of the kernel.
-/

@[expose] public section

namespace CircularSchedules.Mult
open Finset Equiv

section Tools
variable {Z : Type*} [Fintype Z]

/-- Euclidean norm. -/
noncomputable def nn (f : Z → ℝ) : ℝ := Real.sqrt (ip f f)

lemma nn_nonneg (f : Z → ℝ) : 0 ≤ nn f := Real.sqrt_nonneg _
lemma nn_sq (f : Z → ℝ) : nn f ^ 2 = ip f f := Real.sq_sqrt (ip_self_nonneg f)

lemma nn_le {f : Z → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ip f f ≤ c ^ 2) : nn f ≤ c := Real.sqrt_le_iff.2 ⟨hc, h⟩

lemma cs {A : Type*} (s : Finset A) (f g : A → ℝ) {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (h1 : ∑ x ∈ s, f x ^ 2 ≤ F ^ 2)
    (h2 : ∑ x ∈ s, g x ^ 2 ≤ G ^ 2) : |∑ x ∈ s, f x * g x| ≤ F * G := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hF hG)
  calc _ ≤ (∑ x ∈ s, f x ^ 2) * ∑ x ∈ s, g x ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ F ^ 2 * G ^ 2 := mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

lemma ip_sq (f : Z → ℝ) : ip f f = ∑ z, f z ^ 2 := sum_congr rfl fun _ _ => by ring

end Tools

section Avg
variable {U Z : Type*} [Fintype U] [DecidableEq U] [Fintype Z] [MulAction (Perm U) Z]

variable (U) in
/-- Average over the group. -/
noncomputable def avg (f : Z → ℝ) : Z → ℝ := fun z => (∑ g : Perm U, f (g • z)) / Fintype.card (Perm U)

lemma avg_inv (f : Z → ℝ) (g : Perm U) (z : Z) : avg U f (g • z) = avg U f z := by
  unfold avg
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight g) fun g' => f (g' • z)]
  exact sum_congr rfl fun g' _ => by simp [mul_smul]

lemma ip_avg {φ : Z → ℝ} (hφ : ∀ (g : Perm U) z, φ (g • z) = φ z) (f : Z → ℝ) : ip φ (avg U f) = ip φ f := by
  have hc : (Fintype.card (Perm U) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ g : Perm U, ∑ z, φ z * f (g • z) = ip φ f := fun g => by
    unfold ip
    rw [← Equiv.sum_comp (MulAction.toPerm g) fun z => φ z * f z]
    exact sum_congr rfl fun z _ => by simp [hφ]
  unfold ip avg
  simp_rw [mul_div_assoc']
  rw [← sum_div, div_eq_iff hc]
  simp_rw [mul_sum]
  rw [sum_comm, sum_congr rfl fun g _ => h g, sum_const, card_univ, nsmul_eq_mul, mul_comm]; rfl

lemma orth_avg (f : Z → ℝ) : Orth U (f - avg U f) := fun φ hφ => by rw [ip_sub, ip_avg hφ, sub_self]

lemma ip_split (f : Z → ℝ) : ip f f = ip (avg U f) (avg U f) + ip (f - avg U f) (f - avg U f) := by
  have h1 := orth_avg (U := U) f (avg U f) (avg_inv f)
  have h2 : ip (f - avg U f) f = ip (f - avg U f) (avg U f) + ip (f - avg U f) (f - avg U f) := by
    rw [← ip_add]; congr 1; abel
  have h3 : ip f f = ip (avg U f) f + ip (f - avg U f) f := by
    rw [ip_comm (avg U f), ip_comm (f - _), ← ip_add]; congr 1; abel
  rw [h3, h2, ip_avg (avg_inv f) f |>.symm, ip_comm (f - _) (avg U f), h1, zero_add]

lemma nn_avg (f : Z → ℝ) : nn (avg U f) ≤ nn f :=
  Real.sqrt_le_sqrt (by rw [ip_split (U := U) f]; linarith [ip_self_nonneg (f - avg U f)])

lemma nn_sub_avg (f : Z → ℝ) : nn (f - avg U f) ≤ nn f :=
  Real.sqrt_le_sqrt (by rw [ip_split (U := U) f]; linarith [ip_self_nonneg (avg U f)])

end Avg

section Generic
variable {Z : Type*} [Fintype Z]

/-- A function constant on the generic points: a constant and a small remainder. -/
lemma split_generic (G : Z → Prop) [DecidablePred G] {f : Z → ℝ} (hc : ∀ x y, G x → G y → f x = f y) {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hδ0 : 0 ≤ δ) (hN : ((univ.filter fun z => ¬ G z).card : ℝ) ≤ δ * Fintype.card Z) (hZ : 0 < Fintype.card Z) :
    ∃ (c : ℝ) (u : Z → ℝ), (∀ z, f z = c + u z) ∧ (∀ z, G z → u z = 0) ∧
      |c| * Real.sqrt (Fintype.card Z) ≤ 2 * nn f ∧ nn u ≤ 2 * nn f := by
  have hb : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  have hg : (3 / 4 : ℝ) * Fintype.card Z ≤ (univ.filter G).card := by
    have : ((univ.filter G).card : ℝ) + (univ.filter fun z => ¬ G z).card = Fintype.card Z := by
      exact_mod_cast (card_filter_add_card_filter_not (s := univ) G)
    nlinarith
  obtain ⟨z₀, hz₀⟩ : (univ.filter G).Nonempty := card_pos.1 (by
    have : (0 : ℝ) < (univ.filter G).card := by nlinarith
    exact_mod_cast this)
  have hz₀ := (mem_filter.1 hz₀).2
  have hc2 : f z₀ ^ 2 * (3 / 4 * Fintype.card Z) ≤ ip f f := by
    calc _ ≤ f z₀ ^ 2 * (univ.filter G).card := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = ∑ z ∈ univ.filter G, f z ^ 2 := by
        rw [sum_congr rfl fun z hz => by rw [hc z z₀ (mem_filter.1 hz).2 hz₀], sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z, f z ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = ip f f := (ip_sq f).symm
  refine ⟨f z₀, fun z => if G z then 0 else f z - f z₀, fun z => ?_, fun z hz => if_pos hz, ?_, ?_⟩
  · by_cases h : G z
    · simp [h, hc z z₀ h hz₀]
    · simp [h]
  · refine abs_le_of_sq_le_sq' ?_ (mul_nonneg two_pos.le (nn_nonneg f)) |>.2
    rw [mul_pow, sq_abs, Real.sq_sqrt hb.le, mul_pow, nn_sq]
    nlinarith [ip_self_nonneg f]
  · refine nn_le (mul_nonneg two_pos.le (nn_nonneg f)) ?_
    rw [mul_pow, nn_sq, ip_sq]
    have h1 : ∀ z, (if G z then (0 : ℝ) else f z - f z₀) ^ 2 ≤ 2 * f z ^ 2 + if G z then 0 else 2 * f z₀ ^ 2 := by
      intro z; split_ifs
      · nlinarith [sq_nonneg (f z)]
      · nlinarith [sq_nonneg (f z + f z₀)]
    calc _ ≤ ∑ z, (2 * f z ^ 2 + if G z then 0 else 2 * f z₀ ^ 2) := sum_le_sum fun z _ => h1 z
      _ = 2 * ip f f + (univ.filter fun z => ¬ G z).card * (2 * f z₀ ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ip_sq]
        congr 1
        rw [← nsmul_eq_mul, ← sum_const, sum_filter]
        exact sum_congr rfl fun z _ => by split_ifs <;> simp_all
      _ ≤ 2 * ip f f + δ * Fintype.card Z * (2 * f z₀ ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [ip_self_nonneg f, sq_nonneg (f z₀), mul_nonneg (sq_nonneg (f z₀)) hb.le,
          mul_le_mul_of_nonneg_right hδ (mul_nonneg hb.le (sq_nonneg (f z₀)))]

end Generic

/-! ## The remainders, with abstract constants -/

section Rem
variable {Y Z : Type*} [Fintype Y] [Fintype Z] {k : Y → Z → ℝ} {p δ m A B F G s : ℝ}

lemma sum_small {W : Type*} [Fintype W] (GW : W → Prop) [DecidablePred GW] {w : W → ℝ} (hw : ∀ x, GW x → w x = 0)
    {s A F : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hF : 0 ≤ F) (hn : ((univ.filter fun x => ¬ GW x).card : ℝ) ≤ s ^ 2 * A ^ 2)
    (h2 : ∑ x, w x ^ 2 ≤ (2 * F) ^ 2) : ∑ x, |w x| ≤ 2 * s * A * F := by
  have e : ∑ x, |w x| = ∑ x, (if GW x then 0 else 1) * |w x| := sum_congr rfl fun x _ => by
    split_ifs with q
    · rw [hw x q]; simp
    · rw [one_mul]
  rw [e]
  refine (le_abs_self _).trans ((cs univ _ _ (F := s * A) (G := 2 * F) (by positivity) (by positivity) ?_ (by simpa using h2)).trans
    (le_of_eq (by ring)))
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) hn
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp_all

lemma lin_small {W : Type*} [Fintype W] {w r : W → ℝ} {c a S E : ℝ} (hr : ∀ x, |r x| ≤ a) (ha : 0 ≤ a) (hw : ∑ x, |w x| ≤ S)
    (hS : 0 ≤ S) (hE : |c| * a ≤ E) : |c * ∑ x, w x * r x| ≤ E * S := by
  rw [abs_mul]
  have h1 : |∑ x, w x * r x| ≤ S * a := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x, |w x| * a := sum_le_sum fun x _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr x) (abs_nonneg _)
      _ = (∑ x, |w x|) * a := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw ha
  calc |c| * _ ≤ |c| * (S * a) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (|c| * a) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hS

lemma sq_part (GZ : Z → Prop) [DecidablePred GZ] (k01 : ∀ y z, k y z = 0 ∨ k y z = 1) {u : Y → ℝ} {t P : ℝ} (hP : 0 ≤ P)
    (rowN : ∀ y, ∑ z, (if GZ z then 0 else k y z) ≤ P) (h2 : ∑ y, u y ^ 2 ≤ (2 * F) ^ 2) (ht : t ^ 2 = P) :
    ∑ y, ∑ z, (k y z * u y * (if GZ z then 0 else 1)) ^ 2 ≤ (2 * t * F) ^ 2 := by
  calc _ = ∑ y, u y ^ 2 * ∑ z, (if GZ z then 0 else k y z) := sum_congr rfl fun y _ => by
        rw [mul_sum]
        exact sum_congr rfl fun z _ => by
          split_ifs
          · ring
          · rcases k01 y z with q | q <;> rw [q] <;> ring
    _ ≤ ∑ y, u y ^ 2 * P := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (rowN y) (sq_nonneg _)
    _ = (∑ y, u y ^ 2) * P := by rw [← sum_mul]
    _ ≤ (2 * F) ^ 2 * P := mul_le_mul_of_nonneg_right h2 hP
    _ = _ := by rw [← ht]; ring

lemma uv_part (GY : Y → Prop) (GZ : Z → Prop) [DecidablePred GY] [DecidablePred GZ]
    (k01 : ∀ y z, k y z = 0 ∨ k y z = 1) (hp : 0 ≤ p) (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (m0 : 0 ≤ m) (m2 : m ≤ 2 * p)
    (rowN : ∀ y, ∑ z, (if GZ z then 0 else k y z) ≤ 2 * p * s ^ 2 * B ^ 2)
    (colN : ∀ z, ∑ y, (if GY y then 0 else k y z) ≤ 2 * p * s ^ 2 * A ^ 2)
    {u : Y → ℝ} {v : Z → ℝ} (uG : ∀ y, GY y → u y = 0) (vG : ∀ z, GZ z → v z = 0)
    (u2 : ∑ y, u y ^ 2 ≤ (2 * F) ^ 2) (v2 : ∑ z, v z ^ 2 ≤ (2 * G) ^ 2)
    (u1 : ∑ y, |u y| ≤ 2 * s * A * F) (v1 : ∑ z, |v z| ≤ 2 * s * B * G) :
    |∑ y, ∑ z, (k y z - m) * u y * v z| ≤ 16 * p * s ^ 2 * (A * F) * (B * G) := by
  have e : ∑ y, ∑ z, (k y z - m) * u y * v z = ∑ x ∈ (univ : Finset (Y × Z)), (k x.1 x.2 * u x.1 * (if GZ x.2 then 0 else 1)) *
      (k x.1 x.2 * v x.2 * (if GY x.1 then 0 else 1)) - m * ((∑ y, u y) * ∑ z, v z) := by
    rw [← univ_product_univ, sum_product, sum_mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases h1 : GY y
    · rw [uG y h1]; ring
    · by_cases h2 : GZ z
      · rw [vG z h2]; ring
      · simp only [h1, h2, if_false]
        rcases k01 y z with q | q <;> rw [q] <;> ring
  have r2 : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by positivity)
  have pU := sq_part GZ k01 (t := Real.sqrt (2 * p) * s * B) (by positivity) rowN u2 (by rw [mul_pow, mul_pow, r2])
  have pV := sq_part (k := fun z y => k y z) GY (fun z y => k01 y z) (t := Real.sqrt (2 * p) * s * A) (by positivity) colN v2
    (by rw [mul_pow, mul_pow, r2])
  rw [sum_comm] at pV
  have c1 := cs (univ : Finset (Y × Z)) (fun x => k x.1 x.2 * u x.1 * (if GZ x.2 then 0 else 1))
    (fun x => k x.1 x.2 * v x.2 * (if GY x.1 then 0 else 1)) (F := 2 * (Real.sqrt (2 * p) * s * B) * F)
    (G := 2 * (Real.sqrt (2 * p) * s * A) * G) (by positivity) (by positivity)
    (by rw [← univ_product_univ, sum_product]; exact pU) (by rw [← univ_product_univ, sum_product]; exact pV)
  have c2 : |m * ((∑ y, u y) * ∑ z, v z)| ≤ 2 * p * ((2 * s * A * F) * (2 * s * B * G)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg m0]
    exact mul_le_mul m2 (mul_le_mul ((abs_sum_le_sum_abs _ _).trans u1) ((abs_sum_le_sum_abs _ _).trans v1) (abs_nonneg _)
      (by positivity)) (by positivity) (by positivity)
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add c1 c2).trans (le_of_eq ?_))
  calc _ = 4 * Real.sqrt (2 * p) ^ 2 * s ^ 2 * (A * F) * (B * G) + 8 * p * s ^ 2 * (A * F) * (B * G) := by ring
    _ = _ := by rw [r2]; ring

lemma near {W : Type*} [Fintype W] {r : W → ℝ} {a : ℝ} (m0 : 0 ≤ m) (m2 : m ≤ 2 * p) (ha : (Fintype.card W : ℝ) = a)
    (a0 : 0 ≤ a) (hr : ∀ x, 0 ≤ r x) (h : ∑ x, r x ≤ 2 * p * a) : |∑ x, (r x - m)| ≤ 2 * p * a := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ha, abs_le]
  have h1 := sum_nonneg fun x (_ : x ∈ univ) => hr x
  have h2 := mul_le_mul_of_nonneg_left m2 a0
  have h3 := mul_nonneg a0 m0
  constructor <;> linarith

/-- Two functions which are constant up to small remainders. -/
lemma inv_part (GY : Y → Prop) (GZ : Z → Prop) [DecidablePred GY] [DecidablePred GZ]
    (k01 : ∀ y z, k y z = 0 ∨ k y z = 1) (hp : 0 ≤ p) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (m0 : 0 ≤ m) (m2 : m ≤ 2 * p) (cA : (Fintype.card Y : ℝ) = A ^ 2) (cB : (Fintype.card Z : ℝ) = B ^ 2)
    (nY : ((univ.filter fun y => ¬ GY y).card : ℝ) ≤ s ^ 2 * A ^ 2) (nZ : ((univ.filter fun z => ¬ GZ z).card : ℝ) ≤ s ^ 2 * B ^ 2)
    (row : ∀ y, ∑ z, k y z ≤ 2 * p * B ^ 2) (col : ∀ z, ∑ y, k y z ≤ 2 * p * A ^ 2)
    (rowN : ∀ y, ∑ z, (if GZ z then 0 else k y z) ≤ 2 * p * s ^ 2 * B ^ 2)
    (colN : ∀ z, ∑ y, (if GY y then 0 else k y z) ≤ 2 * p * s ^ 2 * A ^ 2)
    (hm : ∑ y, ∑ z, k y z = m * A ^ 2 * B ^ 2) {f : Y → ℝ} {g : Z → ℝ} {c d : ℝ} {u : Y → ℝ} {v : Z → ℝ}
    (hu : ∀ y, f y = c + u y) (hv : ∀ z, g z = d + v z) (uG : ∀ y, GY y → u y = 0) (vG : ∀ z, GZ z → v z = 0)
    (hc : |c| * A ≤ 2 * F) (hd : |d| * B ≤ 2 * G) (u2 : ∑ y, u y ^ 2 ≤ (2 * F) ^ 2) (v2 : ∑ z, v z ^ 2 ≤ (2 * G) ^ 2) :
    |∑ y, ∑ z, (k y z - m) * f y * g z| ≤ 48 * p * s * (A * F) * (B * G) := by
  have k0 : ∀ y z, 0 ≤ k y z := fun y z => by rcases k01 y z with q | q <;> rw [q]; exact zero_le_one
  have u1 := sum_small GY uG hs hA hF nY u2
  have v1 := sum_small GZ vG hs hB hG nZ v2
  have h0 : ∑ y, ∑ z, (k y z - m) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hm, cA, cB]; ring
  have split : ∑ y, ∑ z, (k y z - m) * f y * g z = c * ∑ z, v z * ∑ y, (k y z - m) + d * ∑ y, u y * ∑ z, (k y z - m) +
      ∑ y, ∑ z, (k y z - m) * u y * v z := by
    have h1 : ∑ z, v z * ∑ y, (k y z - m) = ∑ y, ∑ z, (k y z - m) * v z := by
      rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    have h2 : ∑ y, u y * ∑ z, (k y z - m) = ∑ y, ∑ z, (k y z - m) * u y :=
      sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    have h3 : ∑ y, ∑ z, (k y z - m) * f y * g z = ∑ y, ∑ z, (c * d * (k y z - m) + c * ((k y z - m) * v z) +
        d * ((k y z - m) * u y) + (k y z - m) * u y * v z) :=
      sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [hu, hv]; ring
    rw [h3, h1, h2]
    simp only [sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add]
  have t1 := lin_small (c := c) (fun z => near m0 m2 cA (sq_nonneg A) (fun y => k0 y z) (col z)) (by positivity) v1
    (by positivity) (E := 4 * p * A * F) (by
      calc |c| * (2 * p * A ^ 2) = (|c| * A) * (2 * p * A) := by ring
        _ ≤ (2 * F) * (2 * p * A) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring)
  have t2 := lin_small (c := d) (fun y => near m0 m2 cB (sq_nonneg B) (fun z => k0 y z) (row y)) (by positivity) u1
    (by positivity) (E := 4 * p * B * G) (by
      calc |d| * (2 * p * B ^ 2) = (|d| * B) * (2 * p * B) := by ring
        _ ≤ (2 * G) * (2 * p * B) := mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by ring)
  have t3 := uv_part GY GZ k01 hp hs hA hB hF hG m0 m2 rowN colN uG vG u2 v2 u1 v1
  rw [split]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
  clear * - hp hs hs1 hA hB hF hG
  have P : 0 ≤ s * (p * (A * F) * (B * G)) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hs1 P
  calc _ = 16 * (s * (p * (A * F) * (B * G))) + 16 * (s * (p * (A * F) * (B * G)) * s) := by ring
    _ ≤ 48 * (s * (p * (A * F) * (B * G))) := by linarith
    _ = _ := by ring

end Rem

variable {U Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype Z] [MulAction (Perm U) Y] [MulAction (Perm U) Z]

/-- The part orthogonal to the invariant functions. -/
lemma orth_part {k : Y → Z → ℝ} {h : ℕ} {p m a b : ℝ} (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z)
    (k01 : ∀ y z, k y z = 0 ∨ k y z = 1) (hh : 2 ≤ h) (hU : 2 * h ≤ Fintype.card U)
    (hfix : ∀ (z : Z) (a b : U), ∃ c d, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ swap c d • z = z)
    (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (ks : ∑ y, ∑ z, k y z ≤ 2 * p * (a * b)) (f : Y → ℝ) {g : Z → ℝ}
    (o : Orth U g) : |∑ y, ∑ z, (k y z - m) * f y * g z| ≤
      nn f * (p * Real.sqrt (2 / (p * (h - 1))) * Real.sqrt (a * b) * nn g) := by
  have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by have : (2 : ℝ) ≤ h := by exact_mod_cast hh
                                         linarith
  have hsum : ∑ z, g z = 0 := by
    have := o (fun _ => 1) fun _ _ => rfl
    rw [← this]; exact sum_congr rfl fun z _ => (one_mul _).symm
  have e : ∑ y, ∑ z, (k y z - m) * f y * g z = ∑ y, f y * ∑ z, k y z * g z := by
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    have : ∑ z, (k y z - m) * f y * g z = ∑ z, f y * (k y z * g z) - m * f y * ∑ z, g z := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
    rw [this, hsum, mul_zero, sub_zero]
  have ob := orth_bound (k := k) hk hh hU hfix o
  have k2 : ∑ y, ∑ z, k y z ^ 2 ≤ 2 * p * (a * b) := by
    refine le_trans (le_of_eq ?_) ks
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rcases k01 y z with q | q <;> rw [q] <;> norm_num
  generalize ht : Real.sqrt (2 / (p * (h - 1))) = t
  have t0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have t2 : t ^ 2 * (p * (h - 1)) = 2 := by
    rw [← ht, Real.sq_sqrt (by positivity)]; field_simp
  have r2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have r0 := Real.sqrt_nonneg (a * b)
  have g0 := nn_nonneg g
  have qb : q k g ≤ (p * t * Real.sqrt (a * b) * nn g) ^ 2 := by
    have h1 : ((h : ℝ) - 1) * q k g ≤ 2 * p * (a * b) * ip g g :=
      ob.trans (mul_le_mul_of_nonneg_right k2 (ip_self_nonneg _))
    have h2 : ((h : ℝ) - 1) * (p * t * Real.sqrt (a * b) * nn g) ^ 2 = 2 * p * (a * b) * ip g g := by
      calc _ = p * (t ^ 2 * (p * (h - 1))) * (Real.sqrt (a * b) ^ 2) * nn g ^ 2 := by ring
        _ = _ := by rw [t2, r2, nn_sq]; ring
    rw [← h2] at h1
    exact le_of_mul_le_mul_left h1 hh1
  rw [e]
  exact cs univ f _ (nn_nonneg f) (by positivity) (by rw [nn_sq, ip_sq]) qb

/-- **The kernel is close to a constant.** -/
theorem kernel_close {k : Y → Z → ℝ} {h : ℕ} {p δ m : ℝ} (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z)
    (k01 : ∀ y z, k y z = 0 ∨ k y z = 1) (hh : 2 ≤ h) (hU : 2 * h ≤ Fintype.card U)
    (hfix : ∀ (z : Z) (a b : U), ∃ c d, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ swap c d • z = z)
    (GY : Y → Prop) (GZ : Z → Prop) [DecidablePred GY] [DecidablePred GZ]
    (cY : ∀ φ : Y → ℝ, (∀ (g : Perm U) y, φ (g • y) = φ y) → ∀ x y, GY x → GY y → φ x = φ y)
    (cZ : ∀ φ : Z → ℝ, (∀ (g : Perm U) y, φ (g • y) = φ y) → ∀ x y, GZ x → GZ y → φ x = φ y)
    (hp : 0 < p) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hY : 0 < Fintype.card Y) (hZ : 0 < Fintype.card Z)
    (nY : ((univ.filter fun y => ¬ GY y).card : ℝ) ≤ δ * Fintype.card Y)
    (nZ : ((univ.filter fun z => ¬ GZ z).card : ℝ) ≤ δ * Fintype.card Z)
    (row : ∀ y, ∑ z, k y z ≤ 2 * p * Fintype.card Z) (col : ∀ z, ∑ y, k y z ≤ 2 * p * Fintype.card Y)
    (rowN : ∀ y, ∑ z, (if GZ z then 0 else k y z) ≤ 2 * p * δ * Fintype.card Z)
    (colN : ∀ z, ∑ y, (if GY y then 0 else k y z) ≤ 2 * p * δ * Fintype.card Y)
    (hm : ∑ y, ∑ z, k y z = m * Fintype.card Y * Fintype.card Z) (f : Y → ℝ) (g : Z → ℝ) :
    |∑ y, ∑ z, (k y z - m) * f y * g z| ≤
      p * (Real.sqrt (2 / (p * (h - 1))) + 48 * Real.sqrt δ) * Real.sqrt (Fintype.card Y * Fintype.card Z) * (nn f * nn g) := by
  have k0 : ∀ y z, 0 ≤ k y z := fun y z => by rcases k01 y z with q | q <;> rw [q]; exact zero_le_one
  obtain ⟨c, u, hu, uG, hc, nu⟩ := split_generic GY (cY (avg U f) (avg_inv f)) hδ hδ0 nY hY
  obtain ⟨d, v, hv, vG, hd, nv⟩ := split_generic GZ (cZ (avg U g) (avg_inv g)) hδ hδ0 nZ hZ
  have a0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  have b0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  have nf0 : nn (avg U f) ≤ nn f := nn_avg f
  have ng0 : nn (avg U g) ≤ nn g := nn_avg g
  have ng1 : nn (g - avg U g) ≤ nn g := nn_sub_avg g
  have F0 := nn_nonneg f
  have G0 := nn_nonneg g
  have hks : ∑ y, ∑ z, k y z ≤ Fintype.card Y * (2 * p * Fintype.card Z) := by
    calc _ ≤ ∑ _y : Y, 2 * p * (Fintype.card Z : ℝ) := sum_le_sum fun y _ => row y
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have m0 : 0 ≤ m := by
    have h1 : 0 ≤ ∑ y, ∑ z, k y z := sum_nonneg fun y _ => sum_nonneg fun z _ => k0 y z
    rw [hm, mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos a0 b0)
  have m2 : m ≤ 2 * p := by
    have h1 := hks
    rw [hm] at h1
    have : m * ((Fintype.card Y : ℝ) * Fintype.card Z) ≤ 2 * p * ((Fintype.card Y : ℝ) * Fintype.card Z) := by linarith
    exact le_of_mul_le_mul_right this (mul_pos a0 b0)
  have part1 := orth_part (m := m) hk k01 hh hU hfix hp a0.le b0.le (hks.trans (le_of_eq (by ring))) f (orth_avg (U := U) g)
  have inv0 : ∑ y, ∑ z, (k y z - m) * f y * avg U g z = ∑ y, ∑ z, (k y z - m) * avg U f y * avg U g z := by
    have h1 : ∀ f : Y → ℝ, ∑ y, ∑ z, (k y z - m) * f y * avg U g z = ip (fun y => ∑ z, (k y z - m) * avg U g z) f := fun f => by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
    rw [h1, h1]
    refine (ip_avg (U := U) (fun g' y => ?_) f).symm
    rw [← Equiv.sum_comp (MulAction.toPerm g')]
    exact sum_congr rfl fun z _ => by simp only [MulAction.toPerm_apply, hk, avg_inv]
  have cA : (Fintype.card Y : ℝ) = Real.sqrt (Fintype.card Y) ^ 2 := (Real.sq_sqrt a0.le).symm
  have cB : (Fintype.card Z : ℝ) = Real.sqrt (Fintype.card Z) ^ 2 := (Real.sq_sqrt b0.le).symm
  have cs2 : δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0).symm
  have part2 := inv_part (k := k) (p := p) (m := m) (s := Real.sqrt δ) (A := Real.sqrt (Fintype.card Y))
    (B := Real.sqrt (Fintype.card Z)) (F := nn f) (G := nn g) GY GZ k01 hp.le (Real.sqrt_nonneg _)
    (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) F0 G0 m0 m2 cA cB
    (by rw [← cs2, ← cA]; exact nY) (by rw [← cs2, ← cB]; exact nZ) (by rw [← cB]; exact row) (by rw [← cA]; exact col)
    (by rw [← cs2, ← cB]; exact rowN) (by rw [← cs2, ← cA]; exact colN) (by rw [← cA, ← cB]; exact hm) hu hv uG vG
    (hc.trans (by linarith)) (hd.trans (by linarith))
    (by rw [← ip_sq, ← nn_sq]; exact pow_le_pow_left₀ (nn_nonneg u) (nu.trans (by linarith)) 2)
    (by rw [← ip_sq, ← nn_sq]; exact pow_le_pow_left₀ (nn_nonneg v) (nv.trans (by linarith)) 2)
  have sum2 : ∑ y, ∑ z, (k y z - m) * f y * g z =
      ∑ y, ∑ z, (k y z - m) * f y * avg U g z + ∑ y, ∑ z, (k y z - m) * f y * (g - avg U g) z := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [Pi.sub_apply]; ring
  rw [sum2, inv0]
  have hAB : Real.sqrt (Fintype.card Y * Fintype.card Z : ℝ) = Real.sqrt (Fintype.card Y) * Real.sqrt (Fintype.card Z) :=
    Real.sqrt_mul a0.le _
  have t0 := Real.sqrt_nonneg (2 / (p * ((h : ℝ) - 1)))
  have r0 := Real.sqrt_nonneg (Fintype.card Y * Fintype.card Z : ℝ)
  have part1' := part1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ng1 (by positivity)) F0)
  refine (abs_add_le _ _).trans ((add_le_add part2 part1').trans (le_of_eq ?_))
  rw [hAB]; ring

end CircularSchedules.Mult
