module

public import Decomp.Place.Means
public import Decomp.Place.Num

@[expose] public section

/-!
# The labels satisfy the hypotheses of the restriction theorem: conditions (M2), (M3) and polynomial dependencies
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask
open Realization.Slicing hiding ind

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ A p₀ pₛ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

/-- The load of a vertex. -/
abbrev dl (B : Type) [Fintype B] (c₀ : ℝ) (n : ℕ) : ℝ := 2 * Fintype.card B * (n : ℝ) ^ (-c₀)

/-- The number of candidates at a vertex. -/
abbrev dg (R : Plan σ B) (d : ℕ) : ℕ := cdeg (Fintype.card B) (Fintype.card R.Ty) d

/-- The goodness of the system, with its parameters. -/
abbrev SG (R : Plan σ B) (ν : (B → V) → ℝ) (pt : V → σ) (a c₀ : ℝ) (n d : ℕ) : Prop :=
  (sys R ν pt).Good (Fintype.card B) (dg R d) (dl B c₀ n) ((n : ℝ) ^ (-a))

/-- The bound for the number of candidates at a vertex is polynomial. -/
lemma dg_le (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F) :
    (dg R d : ℝ) ≤ (n : ℝ) ^ candE (Fintype.card B) F c₁ := by
  have n1 : 1 ≤ n := by have := N.n4; omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast N.n4
  have r0 : (0 : ℝ) < n := by linarith
  have h1 : ((d : ℝ) + 1) ≤ (n : ℝ) ^ (F + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ F := Real.one_le_rpow (by linarith) hF
    rw [Real.rpow_add r0, Real.rpow_one]
    nlinarith [H.deg_le]
  have h2 : (Fintype.card B : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast N.bn
  unfold dg cdeg candE
  push_cast
  calc _ ≤ (n : ℝ) ^ c₁ * ((n : ℝ) ^ (1 : ℝ) * (((n : ℝ) ^ (F + 1)) ^ Fintype.card B) ^ Fintype.card B) := by
        have := P.types; gcongr
    _ = _ := by rw [rpow_pow, rpow_pow, rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 1; push_cast; ring

/-- Polynomials in the number of candidates. -/
lemma poly_le (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F) (hc₁ : 0 ≤ c₁) :
    ((dg R d + dg R d * (Fintype.card B * dg R d) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * candE (Fintype.card B) F c₁ + 3) ∧
      ((2 * (Fintype.card B + Fintype.card B * dg R d * Fintype.card B + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * candE (Fintype.card B) F c₁ + 5) ∧
        (1 + dg R d * Fintype.card B : ℝ) ≤ (n : ℝ) ^ (candE (Fintype.card B) F c₁ + 2) := by
  have n1 : 1 ≤ n := by have := N.n4; omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast N.n4
  have r0 : (0 : ℝ) < n := by linarith
  have hb : (Fintype.card B : ℝ) ≤ n := by exact_mod_cast N.bn
  have b0 : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  have hΔ := dg_le H P N hF
  set E := candE (Fintype.card B) F c₁
  have E0 : 0 ≤ E := candE_nonneg _ hF hc₁
  set x := (n : ℝ) ^ E with hx
  have x1 : 1 ≤ x := Real.one_le_rpow (by linarith) E0
  have Δ0 : (0 : ℝ) ≤ dg R d := Nat.cast_nonneg _
  have e1 : (n : ℝ) ^ (2 * E + 3) = x * x * (n * n * n) := by
    rw [show 2 * E + 3 = E + E + (1 + 1 + 1) by ring]; simp only [Real.rpow_add r0, Real.rpow_one]; rfl
  have e2 : (n : ℝ) ^ (2 * E + 5) = x * x * (n * n * n * n * n) := by
    rw [show 2 * E + 5 = E + E + (1 + 1 + 1 + 1 + 1) by ring]; simp only [Real.rpow_add r0, Real.rpow_one]; rfl
  have e3 : (n : ℝ) ^ (E + 2) = x * (n * n) := by
    rw [show E + 2 = E + (1 + 1) by ring]; simp only [Real.rpow_add r0, Real.rpow_one]; rfl
  have xx : 1 ≤ x * x := one_le_mul_of_one_le_of_one_le x1 x1
  have xx' : x ≤ x * x := le_mul_of_one_le_left (by linarith) x1
  have t1 : (dg R d : ℝ) * (Fintype.card B * dg R d) ≤ x * x * n := by
    calc _ ≤ x * (n * x) := by gcongr
      _ = _ := by ring
  have t2 : (Fintype.card B : ℝ) * dg R d * Fintype.card B ≤ x * x * (n * n) := by
    calc _ ≤ n * x * n := by gcongr
      _ = x * (n * n) := by ring
      _ ≤ _ := by gcongr
  have t3 : (dg R d : ℝ) * Fintype.card B ≤ x * n := by gcongr
  have n2 : (16 : ℝ) ≤ n * n := by nlinarith
  have n3 : (4 : ℝ) * (n * n) ≤ n * n * n := by nlinarith
  have n5 : (16 : ℝ) * (n * n * n) ≤ n * n * n * n * n := by nlinarith [mul_pos (mul_pos r0 r0) r0]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; push_cast
    have : 3 * (x * x * n) ≤ x * x * (n * n * n) := by
      have : 3 * n ≤ (n : ℝ) * n * n := by nlinarith
      calc _ = x * x * (3 * n) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  · rw [e2]; push_cast
    have : 6 * (x * x * (n * n)) ≤ x * x * (n * n * n * n * n) := by
      have : 6 * (n * n) ≤ (n : ℝ) * n * n * n * n := by nlinarith
      calc _ = x * x * (6 * (n * n)) := by ring
        _ ≤ _ := by gcongr
    have u1 : (Fintype.card B : ℝ) ≤ x * x * (n * n) := by
      calc (Fintype.card B : ℝ) ≤ 1 * (n * n) := by nlinarith
        _ ≤ _ := by gcongr
    have u2 : (1 : ℝ) ≤ x * x * (n * n) := by nlinarith
    linarith
  · rw [e3]
    have : 2 * (x * n) ≤ x * (n * n) := by
      calc _ = x * (2 * n) := by ring
        _ ≤ _ := by gcongr; linarith
    nlinarith

/-- The variables read by a place. -/
def readsP (h : SG R ν pt a c₀ n d) (z : I ⊕ J) : Finset ((sys R ν pt).space h).ι := Sys.rd h (vx z)

lemma vx_two (S : Finset (I ⊕ J)) (v : V) : #(S.filter fun z => vx z = v) ≤ 2 := by
  refine (card_le_card_of_injOn (t := (univ : Finset Bool)) Sum.isLeft (fun _ _ => mem_univ _) fun z hz z' hz' e => ?_).trans (by simp)
  have h1 := (mem_filter.1 hz).2
  have h2 := (mem_filter.1 hz').2
  rcases z with x | y <;> rcases z' with x' | y'
  · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · exact congrArg Sum.inr (Subtype.ext (h1.trans h2.symm))

lemma polyReads_places (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F)
    (hc₁ : 0 ≤ c₁) (h : SG R ν pt a c₀ n d) : PolyReads (readE (Fintype.card B) F c₁) n (readsP (I := I) (J := J) h) := by
  classical
  have n1 : 1 ≤ n := by have := N.n4; omega
  obtain ⟨q1, q2, -⟩ := poly_le H P N hF hc₁
  refine ⟨fun z => ?_, fun i => ?_⟩
  · refine (Nat.cast_le.2 (Sys.rd_card h (vx z))).trans (q1.trans (rpow_mono n1 ?_))
    unfold readE; linarith
  · have sub : (univ.filter fun z : I ⊕ J => i ∈ readsP h z) ⊆ (univ.filter fun v => i ∈ Sys.rd h v).biUnion fun v => univ.filter fun z => vx z = v :=
      fun z hz => mem_biUnion.2 ⟨vx z, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have h1 := (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 fun v _ => vx_two univ v).trans (Nat.mul_le_mul_right 2 (Sys.rd_deg h i)))
    have h2 : (#(univ.filter fun z : I ⊕ J => i ∈ readsP h z) : ℝ) ≤ ((2 * (Fintype.card B + Fintype.card B * dg R d * Fintype.card B + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (h1.trans (le_of_eq (Nat.mul_comm _ _)))
    refine h2.trans (q2.trans (rpow_mono n1 ?_))
    unfold readE; linarith

/-- Two different places which are adjacent or have a common neighbour are different vertices. -/
lemma vx_ne (H : Frame a β D F nn n G d M pt i₀ j₀ I J) {z z' : I ⊕ J} (hz : z ≠ z')
    (h : placeWalk (blk G d I J) z z' ≠ 0 ∨ ∃ w, placeWalk (blk G d I J) w z ≠ 0 ∧ placeWalk (blk G d I J) w z' ≠ 0) : vx z ≠ vx z' := by
  have adj : ∀ (x : I) (y : J), blk G d I J x y ≠ 0 → (x : V) ≠ y := by
    intro x y h e
    refine h ?_
    unfold blk walkMatrix
    rw [e, if_neg (G.irrefl)]
  have same : ∀ {x x' : I}, (Sum.inl x : I ⊕ J) ≠ .inl x' → (x : V) ≠ x' := fun h e => h (congrArg Sum.inl (Subtype.ext e))
  have same' : ∀ {x x' : J}, (Sum.inr x : I ⊕ J) ≠ .inr x' → (x : V) ≠ x' := fun h e => h (congrArg Sum.inr (Subtype.ext e))
  rcases z with x | y <;> rcases z' with x' | y'
  · exact same hz
  · rcases h with h | ⟨w, h1, h2⟩
    · exact adj x y' h
    · rcases w with w | w
      · exact absurd rfl h1
      · exact absurd rfl h2
  · rcases h with h | ⟨w, h1, h2⟩
    · exact (adj x' y h).symm
    · rcases w with w | w
      · exact absurd rfl h2
      · exact absurd rfl h1
  · exact same' hz

variable {U U' : Finset R.Cell}

lemma mark01 {h : SG R ν pt a c₀ n d} (W : Finset R.Cell) (v : V) (ω : ((sys R ν pt).space h).Outcome) : 0 ≤ Sys.mark W v ω ∧ Sys.mark W v ω ≤ 1 := by
  unfold Sys.mark; split_ifs <;> norm_num

/-- The mean of a mark is near the density. -/
lemma mark_near (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : SG R ν pt a c₀ n d) (hn : 1 ≤ n) (hs : ∀ s, 0 < R.freeSum s) (h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) (hA : a ≤ A)
    (Dm : Demand R a A n M i₀ j₀ U U' p₀ pₛ) (z : I ⊕ J) :
    |((sys R ν pt).space h).expect (Sys.mark (uz U U' z) (vx z)) - p₀| ≤ 2 * (n : ℝ) ^ (-a) := by
  obtain ⟨F₀, r₀, f1, f2, f3⟩ := mask_mean H L P h hn hs h1 Dm
  have e : ((sys R ν pt).space h).expect (Sys.mark (uz U U' z) (vx z)) = ((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z) :=
    FinProd.expect_congr _ fun ω => (ind_active ω U U' z).symm
  have e' : |((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z) - p₀| = |dv F₀ z + r₀ z| := by rw [← f1, abs_mul, abs_sg, one_mul]
  have b1 := abs_dv_le (rpow_pos hn (-a)).le f2 (fun x => (H.sector.bisto.row x).le) (fun y => (H.sector.bisto.col y).le) z
  have b2 := (f3 z).trans (rpow_mono hn (neg_le_neg hA))
  rw [e, e']
  exact (abs_add_le _ _).trans (by linarith)

/-- **(M2).** -/
theorem mask_pair (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : SG R ν pt a c₀ n d) (N : Num (Fintype.card B) a F c₀ c₁ n) (hs : ∀ s, 0 < R.freeSum s) (h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) (hA : a ≤ A)
    (Dm : Demand R a A n M i₀ j₀ U U' p₀ pₛ) {z z' : I ⊕ J} (hz : vx z ≠ vx z') :
    |((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z * ind (active I J (Sys.lab ω) U U') z') - p₀ ^ 2| ≤ (n : ℝ) ^ (-a / 2) := by
  have n1 : 1 ≤ n := by have := N.n4; omega
  have p1 := Dm.le_one
  have p0 : 0 ≤ p₀ := (rpow_pos n1 _).le.trans (Dm.low.trans Dm.le)
  have e : ((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z * ind (active I J (Sys.lab ω) U U') z') =
      ((sys R ν pt).space h).expect (fun ω => Sys.mark (uz U U' z) (vx z) ω * Sys.mark (uz U U' z') (vx z') ω) :=
    FinProd.expect_congr _ fun ω => by rw [ind_active, ind_active]
  have c1 := Sys.cov_mark h (uz U U' z) (uz U U' z') hz
  have c2 := mark_near H L P h n1 hs h1 hA Dm z
  have c3 := mark_near H L P h n1 hs h1 hA Dm z'
  rw [e]
  set m := ((sys R ν pt).space h).expect (Sys.mark (uz U U' z) (vx z))
  set m' := ((sys R ν pt).space h).expect (Sys.mark (uz U U' z') (vx z')) with hm'
  have m0 : 0 ≤ m' := Prob.expect_nonneg _ fun ω => (mark01 _ _ ω).1
  have m1 : m' ≤ 1 := (Toolbox.Proofs.expect_mono _ fun ω => (mark01 _ _ ω).2).trans_eq (FinProd.expect_const _ 1)
  have c4 : |m * m' - p₀ ^ 2| ≤ 4 * (n : ℝ) ^ (-a) := by
    have : m * m' - p₀ ^ 2 = (m - p₀) * m' + p₀ * (m' - p₀) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_nonneg p0]
    have := mul_le_of_le_one_right (abs_nonneg (m - p₀)) m1
    have := mul_le_of_le_one_left (abs_nonneg (m' - p₀)) p1
    linarith
  refine (abs_sub_le _ (m * m') _).trans ((add_le_add c1 c4).trans ?_)
  linarith [N.six]

/-- **(M3).** -/
theorem mask_degree (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : SG R ν pt a c₀ n d) (N : Num (Fintype.card B) a F c₀ c₁ n) (hs : ∀ s, 0 < R.freeSum s) (h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) (hA : a ≤ A)
    (ha : 0 < a) (hF : 0 ≤ F) (hc₁ : 0 ≤ c₁) (hnn : nn 0 ≤ n) (Dm : Demand R a A n M i₀ j₀ U U' p₀ pₛ) (z : I ⊕ J) :
    ((sys R ν pt).space h).prob (fun ω => (n : ℝ) ^ (-a / 4) < |∑ y, placeWalk (blk G d I J) z y * ind (active I J (Sys.lab ω) U U') y - p₀|) ≤
      Real.exp (-(n : ℝ) ^ (a / 200)) := by
  classical
  have n1 : 1 ≤ n := by have := N.n4; omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast N.n4
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  set Y := blk G d I J with hY
  have bY := H.sector.bisto
  set S : Finset (I ⊕ J) := univ.filter fun y => placeWalk Y z y ≠ 0 with hS
  have full : ∀ f : I ⊕ J → ℝ, ∑ y, placeWalk Y z y * f y = ∑ y ∈ S, placeWalk Y z y * f y := fun f => by
    rw [hS, sum_filter]
    exact sum_congr rfl fun y _ => by split_ifs with c; exacts [rfl, by rw [not_not.1 c, zero_mul]]
  have hSc : (#S : ℝ) ≤ (n : ℝ) ^ (F + 1) := by
    refine le_trans (Nat.cast_le.2 ((card_le_card fun y hy => adj_mem_ball bY (mem_filter.1 hy).2).trans (H.sector.ball_le n1 1 z))) ?_
    rw [pow_one]; exact degN_le hF (by have := N.n4; omega)
  set E := readE (Fintype.card B) F c₁ with hE
  obtain ⟨q1, -, q3⟩ := poly_le H P N hF hc₁
  have cE := candE_nonneg (Fintype.card B) hF hc₁
  -- the order of the moment
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, (2 : ℝ) ^ k ≤ (n : ℝ) ^ (a / 100) ∧ (n : ℝ) ^ (a / 100) < 2 ^ (k + 1) :=
    exists_nat_pow_near (Real.one_le_rpow (by linarith) (by positivity)) one_lt_two
  have wsq : ∑ y ∈ S, placeWalk Y z y ^ 2 ≤ (n : ℝ) ^ (-a) := by
    calc _ ≤ ∑ y ∈ S, (n : ℝ) ^ (-a) * placeWalk Y z y := sum_le_sum fun y _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (H.sector.pw_le n1 hnn z y) (pw_nonneg bY z y)
      _ ≤ ∑ y, (n : ℝ) ^ (-a) * placeWalk Y z y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (pp _).le (pw_nonneg bY z y)
      _ = _ := by rw [← mul_sum, pw_sum bY, mul_one]
  set f : ((sys R ν pt).space h).Outcome → ℝ := fun ω => ∑ y ∈ S, placeWalk Y z y * Sys.mark (uz U U' y) (vx y) ω with hf
  have tail := Sys.mark_tail h S (fun y => placeWalk Y z y) vx (uz U U') (vx_two S) (g := (n : ℝ) ^ (a / 32)) (σ := (n : ℝ) ^ (-a))
    (t := (n : ℝ) ^ (-a / 4) / 2) k (pp _).le (pp _) (by have := pp (-a / 4); positivity) wsq (by
      have big : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow (by linarith) (readE_nonneg _ hF hc₁)
      have u1 : (#S : ℝ) * (1 + dg R d * Fintype.card B) ≤ (n : ℝ) ^ E := by
        refine (mul_le_mul hSc q3 (by positivity) (pp _).le).trans ?_
        rw [rpow_mul_rpow n1]; refine rpow_mono n1 ?_; rw [hE]; unfold readE; linarith
      have u2 : (#S : ℝ) * ((dg R d + dg R d * (Fintype.card B * dg R d) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ E := by
        refine (mul_le_mul hSc q1 (Nat.cast_nonneg _) (pp _).le).trans ?_
        rw [rpow_mul_rpow n1]; refine rpow_mono n1 ?_; rw [hE]; unfold readE; linarith
      refine le_trans ?_ (N.good k k1)
      have := (Real.exp_pos (1 - (n : ℝ) ^ (a / 32))).le
      have u3 := max_le big u2
      have u4 : (0 : ℝ) ≤ max 1 ((#S : ℝ) * ((dg R d + dg R d * (Fintype.card B * dg R d) + 1 : ℕ) : ℝ)) := le_trans zero_le_one (le_max_left _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right u1 this) (pow_le_pow_left₀ u4 u3 _) (pow_nonneg u4 _) (mul_nonneg (pp _).le this))
  -- the expectation
  have mean : |((sys R ν pt).space h).expect f - p₀| ≤ 2 * (n : ℝ) ^ (-a) := by
    have e1 : ((sys R ν pt).space h).expect f = ∑ y, placeWalk Y z y * ((sys R ν pt).space h).expect (Sys.mark (uz U U' y) (vx y)) := by
      rw [hf, Prob.expect_sum, full]
      exact sum_congr rfl fun y _ => ExpectTools.expect_const_mul'' _ _ _
    have e2 : p₀ = ∑ y, placeWalk Y z y * p₀ := by rw [← sum_mul, pw_sum bY, one_mul]
    rw [e1]; nth_rewrite 1 [e2]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun y => placeWalk Y z y * (2 * (n : ℝ) ^ (-a))) fun y _ => ?_).trans (le_of_eq (by rw [← sum_mul, pw_sum bY, one_mul])))
    rw [← mul_sub, abs_mul, abs_of_nonneg (pw_nonneg bY z y)]
    exact mul_le_mul_of_nonneg_left (mark_near H L P h n1 hs h1 hA Dm y) (pw_nonneg bY z y)
  refine (((sys R ν pt).space h).prob_mono (B := fun ω => (n : ℝ) ^ (-a / 4) / 2 < |f ω - ((sys R ν pt).space h).expect f|) fun ω c => ?_).trans (tail.trans ?_)
  · have e1 : ∑ y, placeWalk Y z y * ind (active I J (Sys.lab ω) U U') y = f ω := by
      rw [full]; exact sum_congr rfl fun y _ => by rw [ind_active]
    rw [e1] at c
    have := abs_sub_le (f ω) (((sys R ν pt).space h).expect f) p₀
    have := N.four
    linarith
  · have t0 : 0 ≤ (1 + (n : ℝ) ^ (a / 32)) * (1 + Fintype.card B * (n : ℝ) ^ (a / 32)) + 1 := by have := pp (a / 32); positivity
    refine (pow_le_pow_left₀ (by have := pp (-a); positivity) (N.tail k k1) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    rw [pow_succ] at k2
    have := N.half
    linarith

/-- **The labels satisfy the hypotheses of the restriction theorem.** -/
theorem maskData (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : SG R ν pt a c₀ n d) (N : Num (Fintype.card B) a F c₀ c₁ n) (hA : a ≤ A) (ha : 0 < a) (hF : 0 ≤ F) (hc₁ : 0 ≤ c₁) (hnn : nn 0 ≤ n)
    (Dm : Demand R a A n M i₀ j₀ U U' p₀ pₛ) :
    MaskData a A (readE (Fintype.card B) F c₁) (a / 200) n (blk G d I J) ((sys R ν pt).space h) (fun ω => active I J (Sys.lab ω) U U') (readsP h) p₀ := by
  have n1 : 1 ≤ n := by have := N.n4; omega
  have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1 := by
    have := N.load; have := rpow_pos n1 (-c₀); nlinarith
  have hs : ∀ s, 0 < R.freeSum s := fun s => (by have := H.M0; positivity : (0 : ℝ) < M / 2).trans_le (freeSum_pos P H.M0 h1 s)
  refine ⟨fun z ω η e => ?_, polyReads_places H P N hF hc₁ h, mask_mean H L P h n1 hs h1 Dm, fun z z' hz hw => mask_pair H L P h N hs h1 hA Dm (vx_ne H hz hw),
    fun z => mask_degree H L P h N hs h1 hA ha hF hc₁ hnn Dm z⟩
  have e1 : Sys.lab ω (vx z) = Sys.lab η (vx z) := Sys.lab_dep (vx z) ω η e
  simp only [mem_active, eq_iff_iff]
  rcases z with x | y
  · have e1 : Sys.lab ω (x : V) = Sys.lab η (x : V) := e1
    simp only [Sum.elim_inl, e1]
  · have e1 : Sys.lab ω (y : V) = Sys.lab η (y : V) := e1
    simp only [Sum.elim_inr, e1]

end

end Decomp.Place
