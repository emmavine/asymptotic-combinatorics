module

public import Schedules.Unions2
public import Schedules.T2F

/-!
# Unions of rounds: the three theorems
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Sequential
open scoped Topology

variable {N : ℕ}

theorem prob_add_not (ne : (factorizations N).Nonempty) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) :
    prob N P + prob N (fun F => ¬P F) = 1 := by
  classical
  unfold prob
  rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, div_self]
  exact_mod_cast (card_pos.2 ne).ne'

theorem prob_mono {P Q : (Fin (N - 1) → Perm (Fin N)) → Prop}
    (H : ∀ F, IsOneFactorization F → P F → Q F) : prob N P ≤ prob N Q := by
  classical
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun F hF => ?_)) (Nat.cast_nonneg _)
  rw [mem_filter] at hF ⊢
  exact ⟨hF.1, H F (mem_factorizations.1 hF.1) hF.2⟩

theorem exists_of_prob_pos {P : (Fin (N - 1) → Perm (Fin N)) → Prop} (p : 0 < prob N P) :
    ∃ F, IsOneFactorization F ∧ P F := by
  classical
  by_contra c
  refine p.ne' ?_
  unfold prob
  rw [filter_false_of_mem fun F hF q => c ⟨F, mem_factorizations.1 hF, q⟩, card_empty, Nat.cast_zero, zero_div]

theorem prob_nonneg (P : (Fin (N - 1) → Perm (Fin N)) → Prop) : 0 ≤ prob N P := by unfold prob; positivity

theorem prob_le_one (P : (Fin (N - 1) → Perm (Fin N)) → Prop) : prob N P ≤ 1 := by
  classical
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem prob_eq_EU_ite (P : (Fin (N - 1) → Perm (Fin N)) → Prop) [DecidablePred P] :
    prob N P = EU N (fun F => if P F then (1 : ℝ) else 0) := by
  classical
  unfold prob EU
  rw [sum_boole, smul_eq_mul, div_eq_inv_mul]
  congr 3
  exact filter_congr_decidable _ _ _

/-! ## The boundary of a set -/

variable {F : Fin (N - 1) → Perm (Fin N)} {D : Finset (Fin (N - 1))} {S : Finset (Fin N)}

open scoped Classical in
/-- The colours being disjoint, the edges which leave `S` are counted colour by colour. -/
theorem sum_outDeg_le (Fo : IsOneFactorization F) :
    ∑ c ∈ D, outDeg S (F c) ≤ ((unionGraph F D).interedges S Sᶜ).card := by
  unfold outDeg
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => (p.2, F p.1 p.2)) (fun p hp => ?_) (fun p hp q hq e => ?_)
  · obtain ⟨cD, m⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨xS, out⟩ := mem_filter.1 m
    rw [mem_coe, SimpleGraph.mem_interedges_iff]
    refine ⟨xS, mem_compl.2 out, ?_⟩
    unfold unionGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨((Fo.1 p.1).1 p.2).symm, Or.inl ⟨p.1, cD, rfl⟩⟩
  · obtain ⟨c, x⟩ := p
    obtain ⟨c', y⟩ := q
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e1
    obtain ⟨d, -, un⟩ := Fo.2 x (F c x) ((Fo.1 c).1 x).symm
    have a1 := un c rfl
    have a2 := un c' e2.symm
    rw [a1.trans a2.symm]

/-- A small set has many neighbours outside itself. -/
theorem le_sum_outDeg (Fo : IsOneFactorization F) (sr : S.card ≤ D.card) : S.card ≤ ∑ c ∈ D, outDeg S (F c) := by
  classical
  have each : ∀ x ∈ S, 1 ≤ (D.filter fun c => F c x ∉ S).card := by
    intro x xS
    refine card_pos.2 ?_
    by_contra c
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at c
    have sub : D.image (fun c => F c x) ⊆ S.erase x := by
      intro w hw
      obtain ⟨d, dD, rfl⟩ := mem_image.1 hw
      have := c dD
      rw [not_not] at this
      exact mem_erase.2 ⟨(Fo.1 d).1 x, this⟩
    have inj : Set.InjOn (fun c => F c x) D := by
      intro a _ b _ e
      obtain ⟨d, -, un⟩ := Fo.2 x (F a x) ((Fo.1 a).1 x).symm
      exact (un a rfl).trans (un b e.symm).symm
    have := card_le_card sub
    rw [card_image_of_injOn inj, card_erase_of_mem xS] at this
    have := card_pos.2 ⟨x, xS⟩
    omega
  have sw : ∑ c ∈ D, outDeg S (F c) = ∑ x ∈ S, (D.filter fun c => F c x ∉ S).card := by
    unfold outDeg
    simp only [card_filter]
    exact sum_comm
  rw [sw, card_eq_sum_ones]
  exact sum_le_sum each

/-! ## Bounded number of blocks -/

/-- Some `r` colours leave a set of more than `r` vertices almost closed. -/
def FBad (r n : ℕ) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop :=
  ∃ D : Finset (Fin (2 * n - 1)), D.card = r ∧ ∃ S : Finset (Fin (2 * n)), r < S.card ∧ S.card ≤ n ∧
    ∀ c ∈ D, outDeg S (F c) ≤ S.card / 1000

theorem fbad_ubad {r n K T : ℕ} (hK : 0 < K) (hT : T ≤ 2 * n - 1) (hsz : r * (2 * n + K) ≤ T * K)
    (ρ : Finset ℕ → Perm (Fin (2 * n - 1)))
    (hρ : ∀ J : Finset ℕ, J.card ≤ r → ∀ c ∈ blockSet K (2 * n - 1) J, ∃ i : Fin T, ρ J ⟨i, i.2.trans_le hT⟩ = c)
    {F : Fin (2 * n - 1) → Perm (Fin (2 * n))} (h : FBad r n F) :
    ∃ J ∈ (range K).powerset, J.card ≤ r ∧ UBad r n (rounds T (F ∘ ρ J)) := by
  classical
  obtain ⟨D, Dr, S, rS, Sn, H⟩ := h
  set J : Finset ℕ := D.image fun c : Fin (2 * n - 1) => (c : ℕ) % K with hJ
  have Jr : J.card ≤ r := card_image_le.trans Dr.le
  have JK : J ∈ (range K).powerset := by
    refine mem_powerset.2 fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ hK)
  have inB : ∀ c ∈ D, c ∈ blockSet K (2 * n - 1) J := fun c hc =>
    mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hc⟩
  have ex : ∀ c ∈ D, ∃ i : Fin T, ρ J ⟨i, i.2.trans_le hT⟩ = c := fun c hc => hρ J Jr c (inB c hc)
  set I : Finset ℕ := (range T).filter fun i => ∃ hi : i < T, ρ J ⟨i, hi.trans_le hT⟩ ∈ D with hI
  have Ir : I.card = r := by
    rw [← Dr]
    refine card_bij (fun i hi => ρ J ⟨i, (mem_range.1 (mem_filter.1 hi).1).trans_le hT⟩) (fun i hi => ?_)
      (fun i hi k hk e => ?_) (fun c hc => ?_)
    · exact (mem_filter.1 hi).2.2
    · exact congrArg Fin.val ((ρ J).injective e)
    · obtain ⟨i, e⟩ := ex c hc
      refine ⟨i, mem_filter.2 ⟨mem_range.2 i.2, i.2, e ▸ hc⟩, e⟩
  refine ⟨J, JK, Jr, S.card, mem_Icc.2 ⟨rS, Sn⟩, S, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, I,
    mem_powersetCard.2 ⟨?_, Ir⟩, fun t ht => ?_⟩
  · rw [length_rounds]; exact filter_subset _ _
  · obtain ⟨tT, t', m⟩ := mem_filter.1 ht
    have e : (rounds T (F ∘ ρ J)).getD t 1 = F (ρ J ⟨t, t'.trans_le hT⟩) := by
      rw [getD_rounds t', ext_of_lt _ (t'.trans_le hT)]
      rfl
    rw [e]
    exact H _ m

open scoped Classical in
theorem tendsto_FBad {r : ℕ} (hr : 4 ≤ r) :
    Tendsto (fun n : ℕ => prob (2 * n) (FBad r n)) atTop (𝓝 0) := by
  set K := 2000 * r with hK
  set M : ℝ := (((range K).powerset.card : ℕ) : ℝ) with hM
  have M0 : 0 ≤ M := by positivity
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (prob_nonneg _), fun a ha => ?_⟩
  set ε : ℝ := a / (2 * (M + 1)) with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨n₀, tr⟩ := transfer ε0
  have small := (sum_term_tendsto hr).eventually_lt_const ε0
  filter_upwards [small, eventually_ge_atTop (max n₀ (max 5000000000 (1000 * K)))] with n sm hn
  have n1 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have n5 : 5000000000 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have nK : 1000 * K ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨ne, TR⟩ := tr n n1
  set T := 2 * n / 1000 with hTd
  have T1 : 1000 * T ≤ 2 * n := Nat.mul_div_le _ _
  have Tn : T ≤ n := by omega
  have TD : T ≤ 2 * n - 1 := by omega
  have K0 : 0 < K := by omega
  have hsz : r * (2 * n + K) ≤ T * K := by
    have a1 : 2 * n + K ≤ T * 2000 := by omega
    have := Nat.mul_le_mul_left r a1
    refine this.trans (le_of_eq ?_)
    rw [hK]; ring
  have exρ : ∀ J : Finset ℕ, ∃ ρ : Perm (Fin (2 * n - 1)), J.card ≤ r →
      ∀ c ∈ blockSet K (2 * n - 1) J, ∃ i : Fin T, ρ ⟨i, i.2.trans_le TD⟩ = c := by
    intro J
    by_cases Jr : J.card ≤ r
    · have c : (blockSet K (2 * n - 1) J).card ≤ T := by
        refine Nat.le_of_mul_le_mul_right ?_ K0
        exact (card_blockSet_le K0 J).trans ((Nat.mul_le_mul_right _ Jr).trans hsz)
      obtain ⟨ρ, h⟩ := exists_perm_begin TD _ c
      exact ⟨ρ, fun _ => h⟩
    · exact ⟨1, fun h => absurd h Jr⟩
  choose ρ hρ using exρ
  set f : List (Perm (Fin (2 * n))) → ℝ := fun h => if h.length = T ∧ UBad r n h then 1 else 0 with hf
  have f1 : ∀ h, ‖f h‖ ≤ 1 := by
    intro h
    rw [hf]; dsimp only
    split_ifs <;> simp
  have one : ∀ J : Finset ℕ, EU (2 * n) (fun F => f (rounds T (F ∘ ρ J))) ≤ 2 * ε := by
    intro J
    rw [EU_comp_perm (ρ J) (fun F => f (rounds T F))]
    have t := TR (E := ℝ) T Tn f f1
    have q := Q_UBad_le (r := r) (n := n) (T := T) n5 T1
    have q' : (qKern (2 * n)).E T f [] ≤ ∑ s ∈ Icc (r + 1) n, term r n s := by
      rw [hf]; exact q
    have := (abs_le.1 (Real.norm_eq_abs _ ▸ t)).2
    linarith
  have le : prob (2 * n) (FBad r n) ≤ M * (2 * ε) := by
    have pt : ∀ F ∈ factorizations (2 * n), (if FBad r n F then (1 : ℝ) else 0) ≤
        ∑ J ∈ (range K).powerset, f (rounds T (F ∘ ρ J)) := by
      intro F _
      have nn : ∀ J ∈ (range K).powerset, 0 ≤ f (rounds T (F ∘ ρ J)) := by
        intro J _; rw [hf]; dsimp only; split_ifs <;> norm_num
      split_ifs with b
      swap
      · exact sum_nonneg nn
      obtain ⟨J, JK, Jr, u⟩ := fbad_ubad K0 TD hsz ρ hρ b
      have v : f (rounds T (F ∘ ρ J)) = 1 := by
        rw [hf]; exact if_pos ⟨length_rounds _ _, u⟩
      exact v ▸ single_le_sum nn JK
    rw [prob_eq_EU_ite]
    refine (EU_mono pt).trans ?_
    rw [EU_sum]
    refine (sum_le_sum fun J _ => one J).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, ← hM]
  have last : M * (2 * ε) < a := by
    have e : M * (2 * ε) = a * (M / (M + 1)) := by rw [hε]; field_simp
    rw [e]
    have : M / (M + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have := mul_lt_mul_of_pos_left this ha
    linarith
  exact lt_of_le_of_lt le last

/-! ## The theorems -/

open scoped Classical in
theorem good_of_not_fbad {r n : ℕ} (hr : 4 ≤ r) {F : Fin (2 * n - 1) → Perm (Fin (2 * n))}
    (Fo : IsOneFactorization F) (h : ¬FBad r n F) :
    ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) (1 / 1000) := by
  intro D Dr S Sne Sn
  by_contra c
  rw [not_le] at c
  have SN : S.card ≤ n := by omega
  have le := sum_outDeg_le (D := D) (S := S) Fo
  have b : ((unionGraph F D).interedges S Sᶜ).card * 1000 < S.card := by
    have x : ((((unionGraph F D).interedges S Sᶜ).card : ℝ)) * 1000 < S.card := by
      have e : (1 / 1000 : ℝ) * S.card = S.card / 1000 := by ring
      rw [e, lt_div_iff₀ (by norm_num)] at c
      convert c using 4
    exact_mod_cast x
  have S0 := Sne.card_pos
  have rS : r < S.card := by
    by_contra q
    rw [not_lt, ← Dr] at q
    have := le_sum_outDeg Fo q
    omega
  refine h ⟨D, Dr, S, rS, SN, fun c' hc => ?_⟩
  have one := single_le_sum (f := fun c => outDeg S (F c)) (fun _ _ => Nat.zero_le _) hc
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have := Nat.mul_le_mul_right 1000 (one.trans le)
  omega

theorem theoremUnionsExpand : TheoremUnionsExpand := by
  classical
  intro r hr
  refine ⟨1 / 1000, by norm_num, ?_⟩
  have low : Tendsto (fun n : ℕ => 1 - prob (2 * n) (FBad r n)) atTop (𝓝 1) := by
    have := (tendsto_FBad hr).const_sub 1
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [eventually_nonempty] with n ne
  have s := prob_add_not ne (FBad r n)
  have m : prob (2 * n) (fun F => ¬FBad r n F) ≤ prob (2 * n) fun F =>
      ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) (1 / 1000) :=
    prob_mono fun F Fo nb => good_of_not_fbad hr Fo nb
  linarith

theorem theoremUnionsExist : TheoremUnionsExist := by
  intro r hr
  obtain ⟨h, h0, lim⟩ := theoremUnionsExpand r hr
  have pos := lim.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨n₀, H⟩ := eventually_atTop.1 pos
  refine ⟨h, h0, n₀, fun n hn => ?_⟩
  exact exists_of_prob_pos (H n hn)

/-- A sub-factorization of order 4 is a component of the union of its three colours. -/
theorem not_connected_of_sub {n : ℕ} (hn : 3 ≤ n) {F : Fin (2 * n - 1) → Perm (Fin (2 * n))}
    (Fo : IsOneFactorization F) (h : subOfOrderFour F ≠ 0) :
    ∃ D : Finset (Fin (2 * n - 1)), D.card = 3 ∧ ¬(unionGraph F D).Connected := by
  classical
  unfold subOfOrderFour at h
  obtain ⟨W, hW⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  obtain ⟨W4, C, sub⟩ := mem_filter.1 hW
  have Wc := (mem_powersetCard.1 W4).2
  refine ⟨C, by have := sub.1; omega, fun con => ?_⟩
  have closed : ∀ u v, (unionGraph F C).Adj u v → u ∈ W → v ∈ W := by
    intro u v a uW
    unfold unionGraph at a
    rw [SimpleGraph.fromRel_adj] at a
    obtain ⟨-, ⟨c, cC, e⟩ | ⟨c, cC, e⟩⟩ := a
    · exact e ▸ sub.2 c cC u uW
    · have : F c u = v := by rw [← e, (Fo.1 c).2]
      exact this ▸ sub.2 c cC u uW
  obtain ⟨u, uW⟩ := card_pos.1 (show 0 < W.card by omega)
  have : ∃ v, v ∉ W := by
    by_contra q
    push Not at q
    have : W = univ := eq_univ_iff_forall.2 q
    rw [this, card_univ, Fintype.card_fin] at Wc
    omega
  obtain ⟨v, vW⟩ := this
  obtain ⟨p⟩ := con.preconnected u v
  have walk : ∀ (a b : Fin (2 * n)), (unionGraph F C).Walk a b → a ∈ W → b ∈ W := by
    intro a b q
    induction q with
    | nil => exact id
    | cons adj _ ih => exact fun aW => ih (closed _ _ adj aW)
  exact vW (walk u v p uW)

theorem theoremUnionsThree : TheoremUnionsThree := by
  classical
  unfold TheoremUnionsThree
  have o4 := theoremOrderFour (1 / 2) (by norm_num)
  have low : Tendsto (fun n : ℕ => 1 - prob (2 * n) fun F =>
      (1 / 2 : ℝ) < |24 * (subOfOrderFour F : ℝ) / (2 * n : ℕ) - 1|) atTop (𝓝 1) := by
    have := o4.const_sub 1
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [eventually_nonempty, eventually_ge_atTop 3] with n ne hn
  have s := prob_add_not ne fun F => (1 / 2 : ℝ) < |24 * (subOfOrderFour F : ℝ) / (2 * n : ℕ) - 1|
  have m : prob (2 * n) (fun F => ¬(1 / 2 : ℝ) < |24 * (subOfOrderFour F : ℝ) / (2 * n : ℕ) - 1|) ≤
      prob (2 * n) fun F => ∃ D : Finset (Fin (2 * n - 1)), D.card = 3 ∧ ¬(unionGraph F D).Connected :=
    prob_mono fun F Fo nb => not_connected_of_sub hn Fo fun z => nb (by rw [z]; norm_num)
  linarith

end Schedules
