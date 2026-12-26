module

public import Intercalates.Squares.Basic
public import Intercalates.Cov.Config

@[expose] public section

/-!
# Lemma 10: `Var (V* | F_t) ≤ C n² R` under `Reg(t)` (`StepCollision`)

`two_pairs` bounds the fourth centred moment of two pairs of disjoint edges by `C R / n⁶` times a product `ρ ρ'` where
each vertex shared with the first pair costs a factor `n`; this product is summed exactly.
-/

namespace Intercalates.Squares

open Finset Equiv

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

/-- `MomentBound` for one host. -/
def MomOf (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ) (C : ℝ) : Prop :=
  ∀ H ⊆ edges G, H.card ≤ 8 → ∀ I, Isolated H I → ∀ k : Fin n × Fin n → ℕ, (∀ e ∈ H, 1 ≤ k e) →
    (∀ e ∈ I, k e = 1) →
    |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ H.card ∧
    (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ (H.card + 1)) ∧
    (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
      |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C * R / (n : ℝ) ^ (H.card + 2))

/-! ## The weight of the shared vertices -/

/-- A factor `n` for each vertex of `y` which belongs to the pair `p, q`. -/
noncomputable def rho (p q y : Fin n × Fin n) : ℝ :=
  (if y.1 = p.1 ∨ y.1 = q.1 then (n : ℝ) else 1) * (if y.2 = p.2 ∨ y.2 = q.2 then (n : ℝ) else 1)

theorem rho_nonneg (p q y : Fin n × Fin n) : 0 ≤ rho p q y := by
  unfold rho; split_ifs <;> positivity

theorem rho_cases (n1 : (1 : ℝ) ≤ n) (p q y : Fin n × Fin n) :
    (rho p q y = 1 ∧ Apart y p ∧ Apart y q) ∨ (n : ℝ) ≤ rho p q y := by
  unfold rho Apart
  by_cases a : y.1 = p.1 ∨ y.1 = q.1 <;> by_cases b : y.2 = p.2 ∨ y.2 = q.2
  · right; rw [if_pos a, if_pos b]; exact le_mul_of_one_le_left (by linarith) n1
  · right; rw [if_pos a, if_neg b, mul_one]
  · right; rw [if_neg a, if_pos b, one_mul]
  · left
    rw [if_neg a, if_neg b, one_mul]
    rw [not_or] at a b
    exact ⟨rfl, ⟨a.1, b.1⟩, a.2, b.2⟩

theorem rho_mem {p q y : Fin n × Fin n} (h : y = p ∨ y = q) : rho p q y = (n : ℝ) ^ 2 := by
  unfold rho
  rcases h with rfl | rfl
  · rw [if_pos (Or.inl rfl), if_pos (Or.inl rfl), sq]
  · rw [if_pos (Or.inr rfl), if_pos (Or.inr rfl), sq]

theorem sum_rho_le (p q : Fin n × Fin n) : ∑ y, rho p q y ≤ 9 * (n : ℝ) ^ 2 := by
  have one : ∀ a b : Fin n, ∑ c, (if c = a ∨ c = b then (n : ℝ) else 1) ≤ 3 * n := by
    intro a b
    have e : ∀ c : Fin n, (if c = a ∨ c = b then (n : ℝ) else 1) ≤
        1 + (if c = a then (n : ℝ) else 0) + (if c = b then (n : ℝ) else 0) := by
      intro c
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ if c = a then (n : ℝ) else 0 := by split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ if c = b then (n : ℝ) else 0 := by split_ifs <;> linarith
      by_cases x : c = a ∨ c = b
      · rw [if_pos x]
        rcases x with x | x
        · rw [if_pos x]; linarith
        · rw [if_pos x]; linarith
      · rw [if_neg x]; linarith
    refine (sum_le_sum fun c _ => e c).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have s0 : ∀ a b : Fin n, 0 ≤ ∑ c, (if c = a ∨ c = b then (n : ℝ) else 1) := fun a b =>
    sum_nonneg fun c _ => by split_ifs <;> positivity
  have e : ∑ y, rho p q y = (∑ c, if c = p.1 ∨ c = q.1 then (n : ℝ) else 1) *
      ∑ s, if s = p.2 ∨ s = q.2 then (n : ℝ) else 1 := by
    rw [sum_mul_sum, Fintype.sum_prod_type]; rfl
  rw [e]
  refine (mul_le_mul (one _ _) (one _ _) (s0 _ _) (by positivity)).trans (le_of_eq (by ring))

/-! ## Two pairs of edges -/

theorem two_pairs {C R : ℝ} (n1 : (1 : ℝ) ≤ n) (C0 : 0 ≤ C) (mom : MomOf G t C) (R1 : 1 ≤ R) (RN : R ≤ n)
    (hR : Reg G n t R) {p q p' q' : Fin n × Fin n} (hp : p ∈ edges G) (hq : q ∈ edges G) (hp' : p' ∈ edges G)
    (hq' : q' ∈ edges G) (pq : Apart p q) (pq' : Apart p' q') :
    |ex G (fun σ => me ((n : ℝ) - t) p σ * me ((n : ℝ) - t) q σ *
      (me ((n : ℝ) - t) p' σ * me ((n : ℝ) - t) q' σ))| ≤ C * R / (n : ℝ) ^ 6 * (rho p q p' * rho p q q') := by
  wlog le : rho p q q' ≤ rho p q p' generalizing p' q'
  · have := this hq' hp' ⟨pq'.1.symm, pq'.2.symm⟩ (le_of_not_ge le)
    rw [mul_comm (rho p q q')] at this
    refine le_of_eq_of_le ?_ this
    congr 1
    exact ex_congr fun σ _ => by ring
  have n0 : (0 : ℝ) < n := by linarith
  set j := (n : ℝ) - t with hj
  set L := [p, q, p', q'] with hL
  have mem : ∀ e ∈ L, e ∈ edges G := by
    intro e he
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have prod : (fun σ => me j p σ * me j q σ * (me j p' σ * me j q' σ)) = fun σ => (L.map fun e => me j e σ).prod := by
    funext σ; simp [hL, mul_assoc]
  rw [prod]
  have main := fun (I : Finset (Fin n × Fin n)) (hI : Isolated L.toFinset I) (one : ∀ e ∈ I, L.count e = 1) =>
    Cov.abs_ex_list (C := C) (t := t) mom L mem (by simp [hL]) I hI one
  set X := |ex G (fun σ => (L.map fun e => me j e σ).prod)| with hX
  -- comparison of the powers
  have pow : ∀ (c m : ℕ), m ≤ c → C / (n : ℝ) ^ c ≤ C / (n : ℝ) ^ m := fun c m mc =>
    div_le_div_of_nonneg_left C0 (pow_pos n0 _) (pow_le_pow_right₀ n1 mc)
  have fin : ∀ (m k : ℕ) (x : ℝ), m + k = 6 → (n : ℝ) ^ k ≤ x → C / (n : ℝ) ^ m ≤ C * R / (n : ℝ) ^ 6 * x := by
    intro m k x mk hx
    have e : C / (n : ℝ) ^ m = C * 1 / (n : ℝ) ^ 6 * (n : ℝ) ^ k := by
      rw [← mk, pow_add]; field_simp
    rw [e]
    have a : C * 1 / (n : ℝ) ^ 6 ≤ C * R / (n : ℝ) ^ 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R1 C0) (by positivity)
    exact mul_le_mul a hx (by positivity) (by positivity)
  have zero := (main ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
  have npq : p ≠ q := fun e => pq.1 (by rw [e])
  have npq' : p' ≠ q' := fun e => pq'.1 (by rw [e])
  have mL : ∀ e, e ∈ L.toFinset ↔ e = p ∨ e = q ∨ e = p' ∨ e = q' := fun e => by simp [hL]
  have r1 := rho_nonneg p q p'
  by_cases A : q' = p ∨ q' = q
  · have rq := rho_mem A
    have c2 : 2 ≤ L.toFinset.card := by
      rw [← card_pair npq]
      refine card_le_card fun e he => ?_
      rw [mem_insert, mem_singleton] at he
      rw [mL]; tauto
    refine (zero.trans (pow _ 2 c2)).trans (fin 2 4 _ rfl ?_)
    rw [rq] at le ⊢
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right le (by positivity))
  rw [not_or] at A
  -- `q'` alone
  have alone : Apart q' p → Apart q' q → X ≤ C / (n : ℝ) ^ (L.toFinset.card + 1) := by
    intro a1 a2
    refine (main {q'} ⟨singleton_subset_iff.2 ((mL _).2 (by tauto)), fun i hi e he ne => ?_⟩ fun e he => ?_).2.1
      (singleton_nonempty _)
    · rw [mem_singleton] at hi
      subst hi
      rcases (mL e).1 he with r | r | r | r
      · rw [r]; exact a1
      · rw [r]; exact a2
      · rw [r]; exact ⟨pq'.1.symm, pq'.2.symm⟩
      · exact absurd r ne
    · rw [mem_singleton] at he
      rw [he, hL]
      simp [Ne.symm A.1, Ne.symm A.2, npq']
  by_cases B : p' = p ∨ p' = q
  · have rp := rho_mem B
    have c3 : 3 ≤ L.toFinset.card := by
      have : ({p, q, q'} : Finset (Fin n × Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair (Ne.symm A.2)]
        rw [mem_insert, mem_singleton, not_or]
        exact ⟨npq, Ne.symm A.1⟩
      rw [← this]
      refine card_le_card fun e he => ?_
      rw [mem_insert, mem_insert, mem_singleton] at he
      rw [mL]; tauto
    rw [rp]
    rcases rho_cases n1 p q q' with ⟨r, a1, a2⟩ | r
    · refine ((alone a1 a2).trans (pow _ 4 (by omega))).trans (fin 4 2 _ rfl ?_)
      rw [r, mul_one]
    · refine (zero.trans (pow _ 3 c3)).trans (fin 3 3 _ rfl ?_)
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left r (by positivity))
  rw [not_or] at B
  have nd : L.Nodup := by simp [hL, npq, npq', Ne.symm A.1, Ne.symm A.2, Ne.symm B.1, Ne.symm B.2]
  have c4 : L.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup nd]; rfl
  rw [c4] at zero alone
  rcases rho_cases n1 p q q' with ⟨r, a1, a2⟩ | r
  · rcases rho_cases n1 p q p' with ⟨r', b1, b2⟩ | r'
    · have full := (main L.toFinset ⟨Subset.rfl, fun i hi e he ne => ?_⟩ fun e he =>
        List.count_eq_one_of_mem nd (List.mem_toFinset.1 he)).2.2 (by omega) R R1 RN hR
      · rw [c4] at full
        rw [r, r', mul_one, mul_one]
        exact full
      · have sym : ∀ u w : Fin n × Fin n, Apart u w → Apart w u := fun u w x => ⟨x.1.symm, x.2.symm⟩
        rcases (mL i).1 hi with rfl | rfl | rfl | rfl <;> rcases (mL e).1 he with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl ne
          | assumption
          | exact sym _ _ (by assumption)
    · refine (alone a1 a2).trans (fin 5 1 _ rfl ?_)
      rw [r, mul_one, pow_one]; exact r'
  · refine zero.trans (fin 4 2 _ rfl ?_)
    rw [sq]
    exact mul_le_mul (r.trans le) r n0.le r1

/-! ## The quadratic part -/

/-- The quadratic part of `2 V*`. -/
noncomputable def Qq (G : Fin n → Fin n → Prop) [DecidableRel G] (j : ℝ) (σ : Perm (Fin n)) : ℝ :=
  ∑ x ∈ quads G, me j x.1 σ * me j x.2 σ

theorem ex_Qq_sq_le {C R : ℝ} (n1 : (1 : ℝ) ≤ n) (C0 : 0 ≤ C) (mom : MomOf G t C) (R1 : 1 ≤ R) (RN : R ≤ n)
    (hR : Reg G n t R) : ex G (fun σ => Qq G ((n : ℝ) - t) σ ^ 2) ≤ 81 * C * ((n : ℝ) ^ 2 * R) := by
  have n0 : (0 : ℝ) < n := by linarith
  set j := (n : ℝ) - t with hj
  have expand : ex G (fun σ => Qq G j σ ^ 2) = ∑ x ∈ quads G, ∑ x' ∈ quads G,
      ex G (fun σ => me j x.1 σ * me j x.2 σ * (me j x'.1 σ * me j x'.2 σ)) := by
    unfold Qq
    rw [ex_congr (g := fun σ => ∑ x ∈ quads G, ∑ x' ∈ quads G, me j x.1 σ * me j x.2 σ * (me j x'.1 σ * me j x'.2 σ))
      (fun σ _ => by rw [sq, sum_mul_sum]), ex_sum]
    exact sum_congr rfl fun x _ => ex_sum _ _
  have W0 : 0 ≤ C * R / (n : ℝ) ^ 6 := by positivity
  have row : ∀ x ∈ quads G, ∑ x' ∈ quads G,
      ex G (fun σ => me j x.1 σ * me j x.2 σ * (me j x'.1 σ * me j x'.2 σ)) ≤ C * R / (n : ℝ) ^ 6 * (81 * (n : ℝ) ^ 4) := by
    intro x hx
    obtain ⟨a1, a2, -⟩ := mem_quads.1 hx
    have each : ∀ x' ∈ quads G, ex G (fun σ => me j x.1 σ * me j x.2 σ * (me j x'.1 σ * me j x'.2 σ)) ≤
        C * R / (n : ℝ) ^ 6 * (rho x.1 x.2 x'.1 * rho x.1 x.2 x'.2) := by
      intro x' hx'
      obtain ⟨b1, b2, -⟩ := mem_quads.1 hx'
      exact (le_abs_self _).trans (two_pairs n1 C0 mom R1 RN hR (mem_edges.2 a1) (mem_edges.2 a2) (mem_edges.2 b1)
        (mem_edges.2 b2) (quads_apart hx) (quads_apart hx'))
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ W0
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x' _ _ =>
      mul_nonneg (rho_nonneg _ _ _) (rho_nonneg _ _ _)).trans ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← sum_mul_sum]
    have s := sum_rho_le x.1 x.2
    have s0 : 0 ≤ ∑ y, rho x.1 x.2 y := sum_nonneg fun y _ => rho_nonneg _ _ _
    exact (mul_le_mul s s s0 (by positivity)).trans (le_of_eq (by ring))
  rw [expand]
  refine (sum_le_card_nsmul _ _ _ row).trans ?_
  rw [nsmul_eq_mul]
  have card : ((quads G).card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (quads G).card ≤ n * n * (n * n) := (card_le_univ _).trans (by simp)
    rw [show (n : ℝ) ^ 4 = n * n * (n * n) by ring]; exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Variance of the number of paths closed by the new row. -/
theorem var_Pst {Cv R : ℝ} (n1 : (1 : ℝ) ≤ n) (h : IsHost G n t) (hR : Reg G n t R) (R0 : 0 ≤ R)
    (Cv0 : 0 ≤ Cv) (var : ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex G (fun σ => ((∑ x, w (x, σ x)) - ex G (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤ Cv / n * ∑ e ∈ edges G, (w e - c) ^ 2) :
    ex G (fun σ => (Pst G σ - ex G (Pst G)) ^ 2) ≤ Cv * (n * ((t : ℝ) * R) ^ 2) := by
  have n0 : (0 : ℝ) < n := by linarith
  refine (var (fun e => p3 G e.1 e.2) ((t : ℝ) ^ 3 / n)).trans ?_
  have each : ∀ e ∈ edges G, (p3 G e.1 e.2 - (t : ℝ) ^ 3 / n) ^ 2 ≤ ((t : ℝ) * R) ^ 2 := by
    intro e he
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_p3_sub_le h hR (mem_edges.1 he)) 2
    rwa [sq_abs] at this
  have card : ((edges G).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (edges G).card ≤ n * n := (card_le_univ _).trans (by simp)
    rw [sq]; exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ each) (by positivity)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card (sq_nonneg _)) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Proof of `StepCollision`. -/
theorem stepCollision : StepCollision := by
  rintro ⟨C, n₀, mom⟩ ⟨Cv, n₁, var⟩
  set K := max C 0 with hK
  set Kv := max Cv 0 with hKv
  have K0 : 0 ≤ K := le_max_right _ _
  have Kv0 : 0 ≤ Kv := le_max_right _ _
  refine ⟨81 * K + 2 * Kv, max (max n₀ n₁) 1000, fun n hn G _ t host ht R R1 RN hR => ?_⟩
  have h0 : n ≥ n₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have h1 : n ≥ n₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have large : 1000 ≤ n := (le_max_right _ _).trans hn
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast large
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have R0 : 0 ≤ R := by linarith
  have ne : (matchings G).Nonempty := matchings_nonempty host (by omega)
  have momK : MomOf G t K := by
    intro H hH h8 I hI k hk hkI
    obtain ⟨m1, m2, m3⟩ := mom n h0 G t host ht H hH h8 I hI k hk hkI
    have le : ∀ c : ℕ, C / (n : ℝ) ^ c ≤ K / (n : ℝ) ^ c := fun c =>
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨m1.trans (le _), fun x => (m2 x).trans (le _), fun x R' r1 r2 r3 => (m3 x R' r1 r2 r3).trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity)
  have varK : ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex G (fun σ => ((∑ x, w (x, σ x)) - ex G (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤ Kv / n * ∑ e ∈ edges G, (w e - c) ^ 2 :=
    fun w c => (var n h1 G t host ht w c).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) n0.le) (sum_nonneg fun _ _ => sq_nonneg _))
  have VQ := ex_Qq_sq_le n1 K0 momK R1 RN hR
  have VP := var_Pst n1 host hR R0 Kv0 varK
  set j := (n : ℝ) - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  set S := ((quads G).card : ℝ) with hS
  have decomp : ∀ σ ∈ matchings G, 2 * (coll G σ : ℝ) = Qq G j σ + 2 / j * (n * (t : ℝ) ^ 2 - Pst G σ) - S / j ^ 2 := by
    intro σ hσ
    have l1 := lin_quads host hσ
    have l2 := lin_quads' host hσ
    have e : ∀ x ∈ quads G, (if σ x.1.1 = x.1.2 then (1 : ℝ) else 0) * (if σ x.2.1 = x.2.2 then 1 else 0) =
        me j x.1 σ * me j x.2 σ + 1 / j * (if σ x.1.1 = x.1.2 then (1 : ℝ) else 0) +
          1 / j * (if σ x.2.1 = x.2.2 then (1 : ℝ) else 0) - 1 / j ^ 2 := by
      intro x _
      unfold me; ring
    rw [two_coll_quads hσ, sum_congr rfl e, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, l1,
      l2, sum_const, nsmul_eq_mul]
    unfold Qq; ring
  set a := 1 / j * (n * (t : ℝ) ^ 2 - ex G (Pst G)) - S / (2 * j ^ 2) with ha
  refine (ex_var_le ne (fun σ => (coll G σ : ℝ)) a).trans ?_
  have split : ∀ σ ∈ matchings G, ((coll G σ : ℝ) - a) ^ 2 ≤
      Qq G j σ ^ 2 + 2 / j ^ 2 * (Pst G σ - ex G (Pst G)) ^ 2 := by
    intro σ hσ
    have e : (coll G σ : ℝ) - a = Qq G j σ / 2 - 1 / j * (Pst G σ - ex G (Pst G)) := by
      have d : (coll G σ : ℝ) = (Qq G j σ + 2 / j * (n * (t : ℝ) ^ 2 - Pst G σ) - S / j ^ 2) / 2 := by
        rw [← decomp σ hσ]; ring
      rw [d, ha]; ring
    have e2 : 2 / j ^ 2 * (Pst G σ - ex G (Pst G)) ^ 2 = 2 * (1 / j * (Pst G σ - ex G (Pst G))) ^ 2 := by ring
    rw [e, e2]
    nlinarith [sq_nonneg (Qq G j σ / 2 + 1 / j * (Pst G σ - ex G (Pst G))), sq_nonneg (Qq G j σ)]
  refine (ex_mono split).trans ?_
  rw [ex_add, ex_const_mul]
  have lin : 2 / j ^ 2 * ex G (fun σ => (Pst G σ - ex G (Pst G)) ^ 2) ≤ 2 * Kv * ((n : ℝ) ^ 2 * R) := by
    refine (mul_le_mul_of_nonneg_left VP (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos j0 2)]
    have tj : (t : ℝ) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ t0 (by rw [hj]; linarith) 2
    have r2 : R ^ 2 ≤ n * R := by rw [sq]; exact mul_le_mul_of_nonneg_right RN R0
    have m := mul_le_mul tj r2 (sq_nonneg _) (sq_nonneg _)
    have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * Kv * n by positivity)
    refine le_trans (le_of_eq (by ring)) (m'.trans (le_of_eq (by ring)))
  linarith

end Intercalates.Squares
