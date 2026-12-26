module

public import Superposition.Conc.Hex

/-!
# The mean of the trace of the cube
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- Values prescribed at points which may coincide. -/
theorem av_match (p v : Fin 6 → Fin n) : av (fun U => if ∀ k, U (p k) = v k then (1 : ℝ) else 0) ≤
    if (univ.image p).card = (univ.image v).card then 1 / (n.descFactorial (univ.image p).card : ℝ) else 0 := by
  classical
  split_ifs with h
  · -- one value for each point
    have ex : ∀ y : Fin n, ∃ w : Fin n, ∀ k, p k = y → (∀ k', p k' = y → v k' = v k) → v k = w := by
      intro y
      by_cases e : ∃ k, p k = y
      · obtain ⟨k, hk⟩ := e
        exact ⟨v k, fun k' h1 h2 => (h2 k hk).symm⟩
      · exact ⟨y, fun k hk => absurd ⟨k, hk⟩ e⟩
    choose φ hφ using ex
    refine (av_mono (g := fun U => if ∀ y ∈ univ.image p, U y = φ y then (1 : ℝ) else 0) fun U => ?_).trans ?_
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · refine absurd (fun y hy => ?_) h2
        obtain ⟨k, -, rfl⟩ := mem_image.1 hy
        rw [h1 k]
        exact hφ (p k) k rfl fun k' hk' => by rw [← h1 k', ← h1 k, hk']
      · exact zero_le_one
      · exact le_rfl
    · rw [av_on]
      split_ifs
      · exact le_rfl
      · positivity
  · have : (fun U : Perm (Fin n) => if ∀ k, U (p k) = v k then (1 : ℝ) else 0) = fun _ => 0 := by
      funext U
      refine if_neg fun q => h ?_
      have : univ.image v = (univ.image p).image U := by
        rw [image_image]
        exact image_congr fun k _ => (q k).symm
      rw [this, card_image_of_injective _ U.injective]
    rw [this, av_const]

theorem desc_six (hn : 30 ≤ n) : (n : ℝ) ^ 6 / n.descFactorial 6 ≤ 1 + 30 / n := by
  have n30 : (30 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have c : ∀ j ≤ 5, ((n - j : ℕ) : ℝ) = (n : ℝ) - j := fun j hj => Nat.cast_sub (by omega)
  have d : (n.descFactorial 6 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, Nat.cast_one, c 0 (by norm_num),
      c 1 (by norm_num), c 2 (by norm_num), c 3 (by norm_num), c 4 (by norm_num), c 5 (by norm_num)]
    push_cast; ring
  -- each factor in turn
  have low : (n : ℝ) ^ 6 - 15 * (n : ℝ) ^ 5 ≤ n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
    have : (n : ℝ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) - ((n : ℝ) ^ 6 - 15 * (n : ℝ) ^ 5) =
        n * (85 * (n : ℝ) ^ 2 * (n - 3) + 30 * n * n + 274 * n - 120) := by ring
    have h : 0 ≤ (n : ℝ) * (85 * (n : ℝ) ^ 2 * (n - 3) + 30 * n * n + 274 * n - 120) := by
      have := mul_nonneg (show (0 : ℝ) ≤ 85 * (n : ℝ) ^ 2 by positivity) (show (0 : ℝ) ≤ n - 3 by linarith)
      have : (0 : ℝ) ≤ 30 * n * n := by positivity
      exact mul_nonneg n0.le (by linarith)
    linarith
  have pos : 0 < (n : ℝ) ^ 6 - 15 * (n : ℝ) ^ 5 := by
    have : (n : ℝ) ^ 6 - 15 * (n : ℝ) ^ 5 = (n : ℝ) ^ 5 * (n - 15) := by ring
    rw [this]; exact mul_pos (by positivity) (by linarith)
  rw [d, div_le_iff₀ (lt_of_lt_of_le pos low)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  have : (1 + 30 / (n : ℝ)) * ((n : ℝ) ^ 6 - 15 * (n : ℝ) ^ 5) = (n : ℝ) ^ 6 + 15 * (n : ℝ) ^ 4 * (n - 30) := by
    field_simp; ring
  rw [this]
  have := mul_nonneg (show (0 : ℝ) ≤ 15 * (n : ℝ) ^ 4 by positivity) (show (0 : ℝ) ≤ n - 30 by linarith)
  linarith

/-- Pairs of hexagons which correspond through `U`. -/
def hexPairs (R R' : Fin 6 → Fin n → Fin n → Fin n) (U : Perm (Fin n)) : ℕ :=
  (univ.filter fun x : (Fin 6 → Fin n) × (Fin 6 → Fin n) => ∀ k, U (rows R x.1 k) = rows R' x.2 k).card

theorem hexPairs_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 30, ∀ R R' : Fin 6 → Fin n → Fin n → Fin n, Bij R → Bij R' →
    av (fun U => (hexPairs R R' U : ℝ)) ≤ (n : ℝ) ^ 6 + C * (n : ℝ) ^ 5 := by
  classical
  refine ⟨30 + 36 ^ 2 * 2 ^ 5 + 1458 ^ 2 * 2 ^ 3 + 64 ^ 2, by positivity, fun n hn R R' hR hR' => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dpos : ∀ m ≤ n, (0 : ℝ) < n.descFactorial m := fun m hm => by exact_mod_cast Nat.descFactorial_pos.2 hm
  have mono : ∀ m m' : ℕ, m ≤ m' → m' ≤ 6 → (1 : ℝ) / n.descFactorial m' ≤ 1 / n.descFactorial m := by
    intro m m' h h'
    refine one_div_le_one_div_of_le (dpos m (by omega)) ?_
    have := Nat.descFactorial_mul_descFactorial (n := n) h
    have q : 0 < (n - m).descFactorial (m' - m) := Nat.descFactorial_pos.2 (by omega)
    exact_mod_cast (Nat.le_mul_of_pos_left _ q).trans_eq this
  set β : (Fin 6 → Fin n → Fin n → Fin n) → (Fin 6 → Fin n) → ℕ := fun R z => (univ.image (rows R z)).card with hβ
  have b1 : ∀ R z, 1 ≤ β R z ∧ β R z ≤ 6 := fun R z =>
    ⟨Finset.card_pos.2 ⟨rows R z 0, mem_image_of_mem _ (mem_univ _)⟩, card_image_le.trans_eq (by simp)⟩
  -- the indicator of few rows
  set I : (Fin 6 → Fin n → Fin n → Fin n) → ℕ → (Fin 6 → Fin n) → ℝ := fun R b z => if z ∈ few R b then 1 else 0 with hI
  have I0 : ∀ R b z, 0 ≤ I R b z := fun R b z => by simp only [hI]; split_ifs <;> norm_num
  have Ione : ∀ R b z, β R z ≤ b → I R b z = 1 := fun R b z h => by
    simp only [hI]; exact if_pos (show z ∈ few R b from mem_filter.2 ⟨mem_univ _, h⟩)
  have pt : ∀ z z', av (fun U => if ∀ k, U (rows R z k) = rows R' z' k then (1 : ℝ) else 0) ≤
      1 / n.descFactorial 6 + I R 5 z * I R' 5 z' * (1 / n.descFactorial 5) +
        I R 4 z * I R' 4 z' * (1 / n.descFactorial 3) + I R 2 z * I R' 2 z' * (1 / n.descFactorial 1) := by
    intro z z'
    have p : ∀ m, (0 : ℝ) ≤ 1 / n.descFactorial m := fun m => by positivity
    have t5 := mul_nonneg (mul_nonneg (I0 R 5 z) (I0 R' 5 z')) (p 5)
    have t4 := mul_nonneg (mul_nonneg (I0 R 4 z) (I0 R' 4 z')) (p 3)
    have t2 := mul_nonneg (mul_nonneg (I0 R 2 z) (I0 R' 2 z')) (p 1)
    refine (av_match _ _).trans ?_
    split_ifs with h
    swap
    · linarith [p 6]
    change β R z = β R' z' at h
    change (1 : ℝ) / n.descFactorial (β R z) ≤ _
    obtain ⟨l1, l6⟩ := b1 R z
    have c : β R z = 6 ∨ β R z = 5 ∨ (3 ≤ β R z ∧ β R z ≤ 4) ∨ β R z ≤ 2 := by omega
    rcases c with c | c | ⟨c, c'⟩ | c
    · rw [c]; linarith
    · rw [Ione R 5 z c.le, Ione R' 5 z' (h ▸ c.le), c]; linarith [p 6]
    · have := mono 3 _ c (by omega)
      rw [Ione R 4 z c', Ione R' 4 z' (h ▸ c')]; linarith [p 6]
    · have := mono 1 _ l1 (by omega)
      rw [Ione R 2 z c, Ione R' 2 z' (h ▸ c)]; linarith [p 6]
  have e : ∀ U : Perm (Fin n), (hexPairs R R' U : ℝ) =
      ∑ z, ∑ z', if ∀ k, U (rows R z k) = rows R' z' k then (1 : ℝ) else 0 := by
    intro U
    unfold hexPairs
    rw [← sum_boole, Fintype.sum_prod_type]
  simp only [e]
  rw [av_sum]
  simp only [av_sum]
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => pt z z').trans ?_
  have cI : ∀ R b, ∑ z, I R b z = ((few R b).card : ℝ) := fun R b => by
    simp only [hI]; rw [sum_boole, filter_univ_mem]
  have prod : ∀ b (x : ℝ), ∑ z, ∑ z', I R b z * I R' b z' * x = ((few R b).card : ℝ) * (few R' b).card * x := by
    intro b x
    simp only [← sum_mul]
    rw [← cI R b, ← cI R' b, sum_mul_sum]
  simp only [sum_add_distrib, prod, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have five : ∀ R, Bij R → ((few R 5).card : ℝ) ≤ 36 * (n : ℝ) ^ 5 := fun R h => by exact_mod_cast few_five h
  have four : ∀ R, Bij R → ((few R 4).card : ℝ) ≤ 1458 * (n : ℝ) ^ 4 := fun R h => by exact_mod_cast few_four h
  have two : ∀ R, Bij R → ((few R 2).card : ℝ) ≤ 64 * (n : ℝ) ^ 3 := fun R h => by exact_mod_cast few_two h
  have inv : ∀ m, 2 * m ≤ n → (1 : ℝ) / n.descFactorial m ≤ 1 / ((n : ℝ) / 2) ^ m := fun m hm =>
    one_div_le_one_div_of_le (by positivity) (desc_ge hm)
  have s6 : ((n ^ 6 : ℕ) : ℝ) * (((n ^ 6 : ℕ) : ℝ) * (1 / n.descFactorial 6)) ≤ (n : ℝ) ^ 6 + 30 * (n : ℝ) ^ 5 := by
    have := mul_le_mul_of_nonneg_left (desc_six hn) (show (0 : ℝ) ≤ (n : ℝ) ^ 6 by positivity)
    push_cast
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ 6 * (1 / n.descFactorial 6)) = (n : ℝ) ^ 6 * ((n : ℝ) ^ 6 / n.descFactorial 6) := by ring
      _ ≤ (n : ℝ) ^ 6 * (1 + 30 / n) := this
      _ = _ := by field_simp
  have pr : ∀ (x y A z B : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ A → y ≤ A → z ≤ B → x * y * z ≤ A * A * B := by
    intro x y A z B x0 y0 z0 h1 h2 h3
    have A0 := x0.trans h1
    exact mul_le_mul (mul_le_mul h1 h2 y0 A0) h3 z0 (mul_nonneg A0 A0)
  have s5 := pr _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (five R hR) (five R' hR') (inv 5 (by omega))
  have s4 := pr _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (four R hR) (four R' hR') (inv 3 (by omega))
  have s2 := pr _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (two R hR) (two R' hR')
    (le_of_eq (show (1 : ℝ) / n.descFactorial 1 = 1 / n by simp))
  have e5 : 36 * (n : ℝ) ^ 5 * (36 * (n : ℝ) ^ 5) * (1 / ((n : ℝ) / 2) ^ 5) = 36 ^ 2 * 2 ^ 5 * (n : ℝ) ^ 5 := by
    rw [div_pow]; field_simp
  have e4 : 1458 * (n : ℝ) ^ 4 * (1458 * (n : ℝ) ^ 4) * (1 / ((n : ℝ) / 2) ^ 3) = 1458 ^ 2 * 2 ^ 3 * (n : ℝ) ^ 5 := by
    rw [div_pow]; field_simp
  have e2 : 64 * (n : ℝ) ^ 3 * (64 * (n : ℝ) ^ 3) * (1 / (n : ℝ)) = 64 ^ 2 * (n : ℝ) ^ 5 := by
    field_simp
  rw [e5] at s5; rw [e4] at s4; rw [e2] at s2
  linarith

/-! ## The trace -/

/-- The row function of a square: the symbols have even numbers, the columns odd numbers. -/
noncomputable def cellRow (a : Fin n → Perm (Fin n)) (k : Fin 6) (s s' : Fin n) : Fin n :=
  if k.val % 2 = 0 then par a s' s else par a s s'

theorem cellRow_bij {a : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) : Bij (cellRow a) := by
  have h : ∀ c, Function.Injective fun y => par a y c := fun c y y' e => by
    by_contra ne
    exact latin_ne (par_latin ha) ne c e
  refine ⟨fun k y x x' e => ?_, fun k x y y' e => ?_⟩
  · simp only [cellRow] at e
    split_ifs at e
    · exact (par a y).injective e
    · exact h y e
  · simp only [cellRow] at e
    split_ifs at e
    · exact h x e
    · exact (par a x).injective e

/-- `tr (T³) - n⁶`, where `T` counts the agreements between targets. -/
noncomputable def tr3 (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℝ :=
  ∑ p, ∑ q, ∑ r, ((co (tg a b U p) (tg a b U q) : ℝ) - 1) * ((co (tg a b U q) (tg a b U r) : ℝ) - 1) *
    ((co (tg a b U r) (tg a b U p) : ℝ) - 1)

theorem trace_le_hex {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    (U : Perm (Fin n)) : ∑ p, ∑ q, ∑ r, co (tg a b U p) (tg a b U q) * co (tg a b U q) (tg a b U r) *
      co (tg a b U r) (tg a b U p) ≤ hexPairs (cellRow a) (cellRow b) U := by
  classical
  have corr : ∀ (c i y v : Fin n), tg a b U (c, i) y = v ↔ U (par a y c) = par b v i := by
    intro c i y v
    rw [tg_eq_iff ha hb]
    unfold mate
    rw [eq_comm (a := i), Perm.inv_eq_iff_eq]
  set G : Fin n × Fin n → Fin n × Fin n → Finset (Fin n) := fun p q =>
    univ.filter fun y => tg a b U p y = tg a b U q y with hG
  have e : ∑ p, ∑ q, ∑ r, co (tg a b U p) (tg a b U q) * co (tg a b U q) (tg a b U r) * co (tg a b U r) (tg a b U p) =
      ((univ : Finset ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n))).sigma fun x =>
        (G x.1 x.2.1 ×ˢ G x.2.1 x.2.2) ×ˢ G x.2.2 x.1).card := by
    rw [card_sigma]
    simp only [Fintype.sum_prod_type, card_product]
    rfl
  rw [e]
  unfold hexPairs
  refine card_le_card_of_injOn (fun s =>
    (![s.1.1.1, s.2.1.1, s.1.2.1.1, s.2.1.2, s.1.2.2.1, s.2.2],
      ![s.1.1.2, tg a b U s.1.1 s.2.1.1, s.1.2.1.2, tg a b U s.1.2.1 s.2.1.2, s.1.2.2.2, tg a b U s.1.2.2 s.2.2]))
    (fun s hs => ?_) fun s _ s' _ h => ?_
  · obtain ⟨⟨⟨c1, i1⟩, ⟨c2, i2⟩, ⟨c3, i3⟩⟩, ⟨⟨y1, y2⟩, y3⟩⟩ := s
    have hs := (mem_sigma.1 (mem_coe.1 hs)).2
    obtain ⟨h12, h3⟩ := mem_product.1 hs
    obtain ⟨h1, h2⟩ := mem_product.1 h12
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    have h3 := (mem_filter.1 h3).2
    simp only at h1 h2 h3
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun k => ?_⟩)
    fin_cases k
    · exact (corr c1 i1 y1 _).1 rfl
    · exact (corr c2 i2 y1 _).1 h1.symm
    · exact (corr c2 i2 y2 _).1 rfl
    · exact (corr c3 i3 y2 _).1 h2.symm
    · exact (corr c3 i3 y3 _).1 rfl
    · exact (corr c1 i1 y3 _).1 h3.symm
  · obtain ⟨⟨⟨c1, i1⟩, ⟨c2, i2⟩, ⟨c3, i3⟩⟩, ⟨⟨y1, y2⟩, y3⟩⟩ := s
    obtain ⟨⟨⟨c1', i1'⟩, ⟨c2', i2'⟩, ⟨c3', i3'⟩⟩, ⟨⟨y1', y2'⟩, y3'⟩⟩ := s'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have a0 : c1 = c1' := congrFun h1 0
    have a1 : y1 = y1' := congrFun h1 1
    have a2 : c2 = c2' := congrFun h1 2
    have a3 : y2 = y2' := congrFun h1 3
    have a4 : c3 = c3' := congrFun h1 4
    have a5 : y3 = y3' := congrFun h1 5
    have b0 : i1 = i1' := congrFun h2 0
    have b2 : i2 = i2' := congrFun h2 2
    have b4 : i3 = i3' := congrFun h2 4
    subst a0 a1 a2 a3 a4 a5 b0 b2 b4
    rfl

theorem co_comm (P Q : Perm (Fin n)) : co P Q = co Q P := by
  unfold co; congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact eq_comm

theorem tr3_eq {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U : Perm (Fin n)) :
    tr3 a b U = ((∑ p, ∑ q, ∑ r, co (tg a b U p) (tg a b U q) * co (tg a b U q) (tg a b U r) *
      co (tg a b U r) (tg a b U p) : ℕ) : ℝ) - (n : ℝ) ^ 6 := by
  set T : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q => (co (tg a b U p) (tg a b U q) : ℝ) with hT
  have row : ∀ p, ∑ q, T p q = (n : ℝ) ^ 2 := fun p => sum_co hb a U (tg a b U p)
  have sym : ∀ p q, T p q = T q p := fun p q => by simp only [hT]; rw [co_comm]
  have col : ∀ q, ∑ p, T p q = (n : ℝ) ^ 2 := fun q => by simp only [sym _ q]; exact row q
  have cardP : ((univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have x : ∀ p q r, (T p q - 1) * (T q r - 1) * (T r p - 1) = T p q * T q r * T r p -
      T p q * T q r - T p q * T r p - T q r * T r p + T p q + T q r + T r p - 1 := fun p q r => by ring
  unfold tr3
  change ∑ p, ∑ q, ∑ r, (T p q - 1) * (T q r - 1) * (T r p - 1) = _
  push_cast
  change _ = ∑ p, ∑ q, ∑ r, T p q * T q r * T r p - (n : ℝ) ^ 6
  simp only [x, sum_add_distrib, sum_sub_distrib]
  have k1 : ∑ p, ∑ q, ∑ r, T p q * T q r = (n : ℝ) ^ 6 := by
    simp only [← mul_sum, row, ← sum_mul, sum_const, nsmul_eq_mul, cardP]; ring
  have k2 : ∑ p, ∑ q, ∑ r, T p q * T r p = (n : ℝ) ^ 6 := by
    simp only [← mul_sum, col, ← sum_mul, row, sum_const, nsmul_eq_mul, cardP]; ring
  have k3 : ∑ p, ∑ q, ∑ r, T q r * T r p = (n : ℝ) ^ 6 := by
    have : ∀ p, ∑ q, ∑ r, T q r * T r p = (n : ℝ) ^ 4 := fun p => by
      rw [sum_comm]
      simp only [← sum_mul, col, ← mul_sum]; ring
    simp only [this, sum_const, nsmul_eq_mul, cardP]; ring
  have k4 : ∑ p, ∑ q, ∑ _r : Fin n × Fin n, T p q = (n : ℝ) ^ 6 := by
    simp only [sum_const, nsmul_eq_mul, cardP, ← mul_sum, row]; ring
  have k5 : ∑ _p : Fin n × Fin n, ∑ q, ∑ r, T q r = (n : ℝ) ^ 6 := by
    simp only [row, sum_const, nsmul_eq_mul, cardP]; ring
  have k6 : ∑ p, ∑ _q : Fin n × Fin n, ∑ r, T r p = (n : ℝ) ^ 6 := by
    simp only [col, sum_const, nsmul_eq_mul, cardP]; ring
  have k7 : ∑ _p : Fin n × Fin n, ∑ _q : Fin n × Fin n, ∑ _r : Fin n × Fin n, (1 : ℝ) = (n : ℝ) ^ 6 := by
    simp only [sum_const, nsmul_eq_mul, cardP]; ring
  rw [k1, k2, k3, k4, k5, k6, k7]; ring

/-- **The trace of the cube is small in mean.** -/
theorem tr3_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 30, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → av (tr3 a b) ≤ C * (n : ℝ) ^ 5 := by
  obtain ⟨C, C0, h⟩ := hexPairs_mean
  refine ⟨C, C0, fun n hn a b ha hb => ?_⟩
  have h1 := h n hn (cellRow a) (cellRow b) (cellRow_bij ha) (cellRow_bij hb)
  refine (av_mono (g := fun U => (hexPairs (cellRow a) (cellRow b) U : ℝ) - (n : ℝ) ^ 6) fun U => ?_).trans ?_
  · rw [tr3_eq hb U]
    exact sub_le_sub_right (by exact_mod_cast trace_le_hex ha hb U) _
  · rw [av_sub, av_const]; linarith

end Superposition
