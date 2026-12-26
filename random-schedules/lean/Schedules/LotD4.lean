module

public import Schedules.LotD3
public import Schedules.LotC

/-!
# Theorem 4, second part
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Sequential
open scoped Topology

variable {T K : ℕ}

/-- Colour triples with classes `J`. -/
def triples (K D : ℕ) (J : Finset ℕ) : Finset (Fin 3 → Fin D) :=
  univ.filter fun d => Function.Injective d ∧ univ.image (fun m => (d m).val % K) = J

theorem card_CK {D : ℕ} (hT : T ≤ D) (ρ : Perm (Fin D)) (J : Finset ℕ)
    (beg : ∀ c ∈ blockSet K D J, ∃ i : Fin T, ρ ⟨i, i.2.trans_le hT⟩ = c) :
    (univ.filter (CK (resOf K hT ρ) J)).card = (triples K D J).card := by
  classical
  refine card_bij (fun κ _ => fun m => ρ ⟨κ m, (κ m).2.trans_le hT⟩) (fun κ hκ => ?_) (fun a _ b _ q => ?_)
    (fun d hd => ?_)
  · obtain ⟨-, i, j⟩ := mem_filter.1 hκ
    exact mem_filter.2 ⟨mem_univ _, fun a b q => i (Fin.ext (Fin.mk.inj (ρ.injective q))), j⟩
  · funext m
    exact Fin.ext (Fin.mk.inj (ρ.injective (congrFun q m)))
  · obtain ⟨-, inj, im⟩ := mem_filter.1 hd
    have ex : ∀ m, ∃ i : Fin T, ρ ⟨i, i.2.trans_le hT⟩ = d m := by
      intro m
      refine beg _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← im]; exact mem_image_of_mem (fun m => (d m).val % K) (mem_univ m)
    choose κ hκ using ex
    have e : (fun m => ρ ⟨κ m, (κ m).2.trans_le hT⟩) = d := funext hκ
    refine ⟨κ, mem_filter.2 ⟨mem_univ _, fun a b q => inj ?_, ?_⟩, e⟩
    · rw [← hκ a, ← hκ b]; simp only [q]
    · rw [← im]
      refine image_congr fun m _ => ?_
      change (ρ ⟨κ m, (κ m).2.trans_le hT⟩).val % K = (d m).val % K
      rw [hκ m]

theorem sum_triples (K D : ℕ) (hK : 0 < K) :
    ∑ J ∈ (range K).powerset, (triples K D J).card = D.descFactorial 3 := by
  classical
  set S := univ.filter fun d : Fin 3 → Fin D => Function.Injective d with hS
  have maps : ∀ d ∈ S, univ.image (fun m => (d m).val % K) ∈ (range K).powerset := by
    intro d _
    refine mem_powerset.2 fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ hK)
  have e : S.card = D.descFactorial 3 := by
    have : S.card = Fintype.card {v : Fin 3 → Fin D // Function.Injective v} := (Fintype.card_subtype _).symm
    rw [this, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  rw [← e, card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun J _ => ?_
  unfold triples
  rw [hS, filter_filter]

theorem main_term {N : ℕ} (hN : 100 ≤ N) :
    |((N - 1).descFactorial 3 : ℝ) * (N.descFactorial 4 : ℝ) / (N : ℝ) ^ 6 - N| ≤ 12 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have c1 : (((N - 1).descFactorial 3 : ℕ) : ℝ) = ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
    have e : (N - 1).descFactorial 3 = (N - 3) * ((N - 2) * (N - 1)) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
        show N - 1 - 2 = N - 3 by omega, show N - 1 - 1 = N - 2 by omega]
    rw [e]; push_cast [show 3 ≤ N by omega, show 2 ≤ N by omega, show 1 ≤ N by omega, Nat.cast_sub]; ring
  have c2 : ((N.descFactorial 4 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
    have e : N.descFactorial 4 = (N - 3) * ((N - 2) * ((N - 1) * N)) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    rw [e]; push_cast [show 3 ≤ N by omega, show 2 ≤ N by omega, show 1 ≤ N by omega, Nat.cast_sub]; ring
  rw [c1, c2]
  set x : ℝ := 1 / N with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 / 100 := by
    rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have xN : x * N = 1 := by rw [hx]; field_simp
  set q : ℝ := (1 - x) * (1 - 2 * x) * (1 - 3 * x) with hq
  have e : ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) / (N : ℝ) ^ 6 = N * q ^ 2 := by
    rw [hq, hx]; field_simp
  rw [e]
  have q1 : q ≤ 1 := by
    have a : (1 - x) * (1 - 2 * x) ≤ 1 := by nlinarith
    have b : 0 ≤ (1 - x) * (1 - 2 * x) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul a (show 1 - 3 * x ≤ 1 by linarith) (by linarith) zero_le_one
    linarith
  have q2 : 1 - 6 * x ≤ q := by
    have : q = 1 - 6 * x + x ^ 2 * (11 - 6 * x) := by rw [hq]; ring
    have := mul_nonneg (sq_nonneg x) (show 0 ≤ 11 - 6 * x by linarith)
    linarith
  have q0 : 0 ≤ q := le_trans (by linarith) q2
  have up : q ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have lo : 1 - 12 * x ≤ q ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ 1 - 6 * x by linarith) q2 2
    have s := sq_nonneg x
    nlinarith
  have m1 := mul_le_mul_of_nonneg_left up N0.le
  have m2 := mul_le_mul_of_nonneg_left lo N0.le
  have e2 : (N : ℝ) * (1 - 12 * x) = N - 12 := by rw [hx]; field_simp
  rw [abs_le]
  constructor <;> linarith

theorem theoremOrderFour : TheoremOrderFour := by
  classical
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 10000 := ⟨_, rfl⟩
  have hK0 : 0 < K := by omega
  rw [Metric.tendsto_atTop]
  intro η hη
  set M : ℝ := ((range K).powerset.card : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨n₀, hn₀⟩ := transfer (ε := η / (4 * (M + 1))) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (16 * (M + 1) ^ 3 / (ε ^ 2 * η) + 100 / ε)
  refine ⟨max (max n₀ n₁) 5000000000, fun n hn => ?_⟩
  have hnl : 5000000000 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (show n₁ ≤ n by omega)
  obtain ⟨hne, htr⟩ := hn₀ n (by omega)
  obtain ⟨T, hTdef⟩ : ∃ T, T = 2 * n / 1000 := ⟨_, rfl⟩
  have hT1 : 1000 * T ≤ 2 * n := by omega
  have hT2 : 2 * n < 1000 * (T + 1) := by omega
  have hTn0 : T ≤ 2 * n - 1 := by omega
  have hsz0 : 5 * (2 * n + K) ≤ T * K := by
    have h10 : 5 * (2 * n + 10000) ≤ T * 10000 := by linarith
    rwa [← hK] at h10
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n := ⟨_, rfl⟩
  have bsl : ∀ J : Finset ℕ, (blockSet K (N - 1) J).card * K ≤ J.card * (N + K) := by
    rw [hN]; exact fun J => card_blockSet_le hK0 J
  rw [← hN] at htr hne hT1 hT2 hTn0 hsz0
  simp only [← hN]
  have hTn : T ≤ N - 1 := hTn0
  have hsz : 5 * (N + K) ≤ T * K := hsz0
  have hρ : ∀ J : Finset ℕ, ∃ ρ : Perm (Fin (N - 1)), J.card ≤ 5 → ∀ c ∈ blockSet K (N - 1) J,
      ∃ i : Fin T, ρ ⟨i, i.2.trans_le hTn⟩ = c := by
    intro J
    by_cases hJ : J.card ≤ 5
    · have h1 := bsl J
      have h2 : (blockSet K (N - 1) J).card ≤ T := by
        refine Nat.le_of_mul_le_mul_right (h1.trans (le_trans ?_ hsz)) hK0
        exact Nat.mul_le_mul_right _ hJ
      obtain ⟨ρ, hρ⟩ := exists_perm_begin hTn _ h2
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨1, fun h => absurd h hJ⟩
  choose ρ hρ using hρ
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Nbig : 100 ≤ N := by omega
  have s : Sizes N T := ⟨by omega, hT1⟩
  have ev : Even N := hN ▸ even_two_mul n
  set a : ℝ := ε * N / (2 * (M + 1)) with ha
  have a0 : 0 < a := div_pos (mul_pos hε NR) (by positivity)
  set mo : Finset ℕ → List (Perm (Fin N)) → ℝ := fun J h =>
    (motif (patI N T 4 3 (CK (resOf K hTn (ρ J)) J)) (patH (N := N) (t := T) EK χK) h : ℝ) with hmo
  set mu : Finset ℕ → ℝ := fun J => (patI N T 4 3 (CK (resOf K hTn (ρ J)) J)).card / (N : ℝ) ^ 6 with hmu
  set f : Finset ℕ → List (Perm (Fin N)) → ℝ := fun J h => if a < |mo J h - mu J| then 1 else 0 with hf
  have f0 : ∀ J h, 0 ≤ f J h := fun J h => by simp only [hf]; split_ifs <;> norm_num
  have f1 : ∀ J h, ‖f J h‖ ≤ 1 := fun J h => by
    rw [Real.norm_of_nonneg (f0 J h)]; simp only [hf]; split_ifs <;> norm_num
  -- the expectations add up to `N`
  have big : ∀ J : Finset ℕ, ¬J.card ≤ 5 → (triples K (N - 1) J).card = 0 ∧
      (univ.filter (CK (resOf K hTn (ρ J)) J)).card = 0 := by
    intro J hJ
    constructor
    · rw [card_eq_zero, triples, filter_eq_empty_iff]
      rintro d - ⟨-, im⟩
      have c : (univ.image fun m => (d m).val % K).card ≤ 3 := card_image_le.trans (by simp)
      rw [im] at c; omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro κ - ⟨-, im⟩
      have c : (univ.image (resOf K hTn (ρ J) ∘ κ)).card ≤ 3 := card_image_le.trans (by simp)
      rw [im] at c; omega
  have summu : ∑ J ∈ (range K).powerset, mu J =
      ((N - 1).descFactorial 3 : ℝ) * (N.descFactorial 4 : ℝ) / (N : ℝ) ^ 6 := by
    have each : ∀ J ∈ (range K).powerset, mu J =
        ((triples K (N - 1) J).card : ℝ) * (N.descFactorial 4 : ℝ) / (N : ℝ) ^ 6 := by
      intro J _
      have c : (univ.filter (CK (resOf K hTn (ρ J)) J)).card = (triples K (N - 1) J).card := by
        by_cases hJ : J.card ≤ 5
        · exact card_CK hTn (ρ J) J (hρ J hJ)
        · rw [(big J hJ).1, (big J hJ).2]
      simp only [hmu]
      rw [card_patI, c, Nat.cast_mul]
    rw [sum_congr rfl each, ← sum_div, ← sum_mul]
    congr 2
    rw [← Nat.cast_sum, sum_triples K (N - 1) hK0]
  have main : |∑ J ∈ (range K).powerset, mu J - N| ≤ 12 := by rw [summu]; exact main_term Nbig
  have N12 : 100 / ε < N := by
    have z : (0 : ℝ) ≤ 16 * (M + 1) ^ 3 / (ε ^ 2 * η) := by positivity
    have : (n : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    linarith
  have N12' : 24 ≤ ε * N := by
    rw [div_lt_iff₀ hε] at N12; linarith
  -- deterministic reduction
  have det : ∀ F ∈ factorizations N, (if ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1| then (1 : ℝ) else 0) ≤
      ∑ J ∈ (range K).powerset, f J (rounds T (F ∘ ρ J)) := by
    intro F hF
    have hF' := mem_factorizations.1 hF
    split_ifs with bad
    swap
    · exact sum_nonneg fun J _ => f0 _ _
    have some : ∃ J ∈ (range K).powerset, a < |mo J (rounds T (F ∘ ρ J)) - mu J| := by
      by_contra no
      push Not at no
      have mz : ∀ J ∈ (range K).powerset, mo J (rounds T (F ∘ ρ J)) = 24 * ((Zset K F J).card : ℝ) := by
        intro J _
        by_cases hJ : J.card ≤ 5
        · subst hN
          have := motif_eq_Z hTn (ρ J) J (hρ J hJ) hF'
          simp only [hmo]
          exact_mod_cast this
        · have z1 : (Zset K F J).card = 0 := by
            rw [card_eq_zero, Zset, filter_eq_empty_iff]
            rintro W hW ⟨C, sub, cJ⟩
            have W4 : W.card = 4 := (mem_powersetCard.1 hW).2
            have c : (classes K C).card ≤ 3 := by
              have := sub.1
              exact card_image_le.trans (by omega)
            rw [cJ] at c; omega
          have z2 : (patI N T 4 3 (CK (resOf K hTn (ρ J)) J)).card = 0 := by
            rw [card_patI, (big J hJ).2, zero_mul]
          simp only [hmo]
          rw [z1]
          unfold motif
          rw [card_eq_zero.1 z2]; simp
      have tot : 24 * (subOfOrderFour F : ℝ) = ∑ J ∈ (range K).powerset, mo J (rounds T (F ∘ ρ J)) := by
        rw [sum_congr rfl mz, ← mul_sum, sum_Z K hK0 hF', Nat.cast_sum]
      have d : |24 * (subOfOrderFour F : ℝ) - ∑ J ∈ (range K).powerset, mu J| ≤ M * a := by
        rw [tot, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ a no).trans (le_of_eq ?_))
        rw [nsmul_eq_mul]
      have Ma : M * a ≤ ε * N / 2 := by
        rw [ha, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have z : 0 ≤ ε * (N : ℝ) := (mul_pos hε NR).le
        nlinarith
      have all : |24 * (subOfOrderFour F : ℝ) - N| ≤ ε * N := by
        have t := abs_sub_le (24 * (subOfOrderFour F : ℝ)) (∑ J ∈ (range K).powerset, mu J) (N : ℝ)
        linarith
      have e : 24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1 = (24 * (subOfOrderFour F : ℝ) - N) / N := by
        field_simp
      rw [e, abs_div, abs_of_pos NR, lt_div_iff₀ NR] at bad
      linarith
    obtain ⟨J, hJ, q⟩ := some
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun J => f J (rounds T (F ∘ ρ J))) (fun J _ => f0 _ _) hJ)
    simp only [hf]
    rw [if_pos q]
  have hc0 : (0 : ℝ) ≤ ((factorizations N).card : ℝ)⁻¹ := by positivity
  have h1 : prob N (fun F => ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1|) ≤
      ∑ J ∈ (range K).powerset, EU N fun F => f J (rounds T (F ∘ ρ J)) := by
    have e : prob N (fun F => ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1|) =
        ((factorizations N).card : ℝ)⁻¹ * ∑ F ∈ factorizations N,
          if ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1| then (1 : ℝ) else 0 := by
      unfold prob
      rw [sum_boole, div_eq_inv_mul]
    rw [e]
    simp only [EU, smul_eq_mul]
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum det) hc0
  have h2 : ∀ J, EU N (fun F => f J (rounds T (F ∘ ρ J))) = EU N fun F => f J (rounds T F) := fun J =>
    EU_comp_perm (ρ J) fun F => f J (rounds T F)
  simp only [h2] at h1
  -- each term, through the sequential process
  have each : ∀ J ∈ (range K).powerset, EU N (fun F => f J (rounds T F)) ≤ η / (2 * (M + 1)) := by
    intro J _
    have t := htr T (by omega) (f J) (f1 J)
    have q : (qKern N).E T (f J) [] ≤ η / (4 * (M + 1)) := by
      have cheb : ∀ h : List (Perm (Fin N)), f J h ≤ 1 / a ^ 2 * (mo J h - mu J) ^ 2 := by
        intro h
        simp only [hf]
        split_ifs with c
        · rw [one_div, inv_mul_eq_div, one_le_div (pow_pos a0 2)]
          have := pow_le_pow_left₀ a0.le c.le 2
          rwa [sq_abs] at this
        · positivity
      have m : (qKern N).E T (f J) [] ≤ (qKern N).E T (fun h => 1 / a ^ 2 * (mo J h - mu J) ^ 2) [] :=
        (qKern N).E_mono fun h _ => cheb h
      rw [(qKern N).E_mul] at m
      have v : (qKern N).E T (fun h => (mo J h - mu J) ^ 2) [] ≤ 2 * N := by
        have := var_K s ev (resOf K hTn (ρ J)) J
        exact this
      refine m.trans ((mul_le_mul_of_nonneg_left v (by positivity)).trans ?_)
      have e : 1 / a ^ 2 * (2 * (N : ℝ)) = 8 * (M + 1) ^ 2 / (ε ^ 2 * N) := by
        rw [ha]; field_simp; ring
      rw [e, div_le_div_iff₀ (mul_pos (pow_pos hε 2) NR) (by positivity)]
      have Nl : 16 * (M + 1) ^ 3 / (ε ^ 2 * η) < n := by
        have z : (0 : ℝ) ≤ 100 / ε := by positivity
        linarith
      rw [div_lt_iff₀ (mul_pos (pow_pos hε 2) hη)] at Nl
      have e2 : (N : ℝ) = 2 * n := by rw [hN]; push_cast; ring
      rw [e2]
      linarith
    rw [Real.norm_eq_abs] at t
    have t' := (abs_le.1 t).2
    have e : η / (2 * (M + 1)) = η / (4 * (M + 1)) + η / (4 * (M + 1)) := by
      have : M + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    linarith
  have h3 := h1.trans (sum_le_card_nsmul _ _ _ each)
  rw [nsmul_eq_mul, ← hM] at h3
  have last : M * (η / (2 * (M + 1))) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have p0 : 0 ≤ prob N (fun F => ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1|) := by
    unfold prob; positivity
  have fin : dist (prob N (fun F => ε < |24 * (subOfOrderFour F : ℝ) / (N : ℝ) - 1|)) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg p0]
    exact lt_of_le_of_lt h3 last
  subst hN
  exact fin

end Schedules
