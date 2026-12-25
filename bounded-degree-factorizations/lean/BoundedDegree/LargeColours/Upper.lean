module

public import BoundedDegree.LargeColours.Lower

@[expose] public section

/-!
# Upper bound with kept sets of colours (for Theorem B)

The chain rule of `Upper.lean` without the bound on the degrees of the colours which are never revealed one by one,
then the entropy argument for two families `𝒜`, `ℬ` of kept sets.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

/-- `E log X_{j,d}(G_J) ≤ D_J/λ + C j^(-(1+ω))`. -/
lemma avg_log_Xv_leD {e : ℝ} (hM : Moments N Δ C ω e) (I : Data N Δ r d C ω) (hU : (facts N d).Nonempty)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) (hdiΔ : d i ≤ Δ) (hb : bN N ≤ sdeg d J) (hle : sdeg d J ≤ N - 1) :
    (∀ x ∈ facts N d, 0 < Xv (sdeg d J) (d i) (unionG J x)) ∧
      avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x)))
        ≤ DJ N d J * (sdeg d J : ℝ) ^ (-(1 + e)) + C * (sdeg d J : ℝ) ^ (-(1 + ω)) := by
  set j := sdeg d J with hj
  have hXpos : ∀ x ∈ facts N d, 0 < Xv j (d i) (unionG J x) := by
    intro x hx
    have hmem : x i ∈ factorsOf (unionG J x) (d i) :=
      mem_factorsOf.2 ⟨le_unionG hi, (mem_lists.1 (mem_facts_lists hx)).1 i (mem_univ _)⟩
    have hZ : (0 : ℝ) < Zf (unionG J x) (d i) := by exact_mod_cast card_pos.2 ⟨_, hmem⟩
    exact div_pos hZ (mul_pos (Bf_pos _ _ _) (Real.exp_pos _))
  refine ⟨hXpos, ?_⟩
  have hj0 : 0 < j := lt_of_lt_of_le hM.b_pos hb
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  set l := lam e j with hl
  have hlpos : 0 < l := Real.rpow_pos_of_pos hjR _
  have hT : ∀ x ∈ facts N d, unionG J x ∈ regs N j := by
    intro x hx
    exact unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J)) |> fun h => by
      rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h
  have hn : (0 : ℝ) < (regs N j : Finset (SimpleGraph (Fin N))).card := by
    obtain ⟨x, hx⟩ := hU
    exact_mod_cast card_pos.2 ⟨_, hT x hx⟩
  have h := gibbs hU (unionG J) (fun _ => ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
    (fun G => Xv j (d i) G ^ l) (regs N j) hT (fun _ _ => inv_pos.2 hn)
    (fun G _ => Real.rpow_nonneg (Xv_nonneg _ _ _) _)
    (fun x hx => Real.rpow_pos_of_pos (hXpos x hx) _)
  have e1 : avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x) ^ l))
      = l * avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x))) := by
    unfold avg
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun x hx => Real.log_rpow (hXpos x hx) _
  have e2 : ∑ G ∈ regs N j, ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * Xv j (d i) G ^ l
      = avg (regs N j) (fun G => Xv j (d i) G ^ l) := by
    unfold avg
    rw [← mul_sum, inv_mul_eq_div]
  have hpos : 0 < avg (regs N j) (fun G => Xv j (d i) G ^ l) := by
    rw [← e2]
    obtain ⟨x, hx⟩ := hU
    refine lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (Real.rpow_pos_of_pos (hXpos x hx) _))
      (single_le_sum (f := fun G => ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * Xv j (d i) G ^ l)
        (fun G _ => mul_nonneg (inv_nonneg.2 hn.le) (Real.rpow_nonneg (Xv_nonneg _ _ _) _)) (hT x hx))
  have hdi := I.pos i
  have hsdeg : Even (N * j) := even_sdegD I J
  have hest := hM.est j (d i) hb hle hdi hdiΔ hsdeg (I.even i)
  have hlog : Real.log (avg (regs N j) (fun G => Xv j (d i) G ^ l)) ≤ C * l * (j : ℝ) ^ (-(1 + ω)) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [e1, e2] at h
  have h' : l * avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x)))
      ≤ DJ N d J + C * l * (j : ℝ) ^ (-(1 + ω)) := h.trans (add_le_add le_rfl hlog)
  have hinv : (j : ℝ) ^ (-(1 + e)) = l⁻¹ := by rw [hl, lam, Real.rpow_neg hjR.le]
  rw [hinv]
  have hfin : avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x)))
      ≤ (DJ N d J + C * l * (j : ℝ) ^ (-(1 + ω))) / l := by
    rw [le_div_iff₀ hlpos, mul_comm]; exact h'
  refine hfin.trans (le_of_eq ?_)
  field_simp

/-- The chain rule along the colours of `S`, ending with the list of the colours of `E`. -/
lemma chainD {e : ℝ} (hM : Moments N Δ C ω e) (I : Data N Δ r d C ω) (hU : (facts N d).Nonempty)
    {Mm : ℝ} (hMm : 0 ≤ Mm) (E : Finset (Fin r)) (hEb : bN N ≤ sdeg d E) (S : Finset (Fin r))
    (hSE : Disjoint S E) (hD : ∀ J, E ⊆ J → J ⊆ S ∪ E → DJ N d J ≤ Mm) (hle : ∀ i ∈ S, d i ≤ Δ) :
    ∀ {α : Type} (π : (Fin r → SimpleGraph (Fin N)) → α),
      (∀ x ∈ facts N d, ∀ y ∈ facts N d, π y = π x → unionG (S ∪ E) y = unionG (S ∪ E) x) →
      cent (facts N d) π
        ≤ Lam N d (S ∪ E) - Lam N d E + (∑ i ∈ S, uu (d i)) / N
          + Mm * (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N e k)
          + C * (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N ω k)
          + avg (facts N d) (fun x => Real.log (Tn d E (unionG E x)))
          + cent (facts N d) (fun x => (π x, restr (S ∪ E) x)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro α π hπ
    rw [empty_union] at hπ ⊢
    have h := cent_chain (U := facts N d) (π := π) (π' := fun x => (π x, restr E x))
      (fun x _ y _ h => (Prod.ext_iff.1 h).1)
      (fun x => (Tn d E (unionG E x) : ℝ))
      (fun x hx y hy h => by rw [hπ x hx y hy h])
      (fun x hx => by
        refine Nat.cast_le.2 ?_
        refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨hyU, hπy⟩ := mem_filter.1 hy
          rw [mem_coe, decs, mem_filter]
          refine ⟨restr_mem_lists (mem_facts_lists hyU) (subset_univ E), ?_⟩
          rw [unionG_congr (F' := y) (fun k hk => by simp [restr, hk])]
          exact hπ x hx y hyU hπy
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
          exact Prod.ext ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm) h)
    simpa only [sum_empty, sub_self, zero_div, zero_add, Ioc_self, mul_zero, add_zero] using h
  | insert i S hiS ih =>
    intro α π hπ
    rw [disjoint_insert_left] at hSE
    set J := insert i S ∪ E with hJ
    have hiJ : i ∈ J := mem_union_left _ (mem_insert_self _ _)
    have hJe : J.erase i = S ∪ E := by
      rw [hJ, insert_union, erase_insert]
      rw [mem_union, not_or]; exact ⟨hiS, hSE.1⟩
    have hsJ : sdeg d (S ∪ E) + d i = sdeg d J := by
      rw [← hJe]; exact sum_erase_add J d hiJ
    have hdisJ : Disjoint S E := hSE.2
    have hsE : sdeg d E ≤ sdeg d (S ∪ E) := sum_le_sum_of_subset subset_union_right
    have hsJN : sdeg d J ≤ N - 1 := by rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
    have hbJ : bN N ≤ sdeg d J := by omega
    have hdi := I.pos i
    -- the union of the remaining colours
    have hrest : ∀ x ∈ facts N d, unionG (S ∪ E) x = unionG J x \ x i := by
      intro x hx
      have h1 : unionG J x = x i ⊔ unionG (S ∪ E) x := by
        rw [hJ, insert_union, unionG_insert]
      have h2 : Disjoint (unionG (S ∪ E) x) (x i) := by
        refine (disjoint_unionG.2 fun k hk => ?_).symm
        refine (mem_lists.1 (mem_facts_lists hx)).2.2 i (mem_univ _) k (mem_univ _) (fun h => ?_)
        rw [← h] at hk
        rcases mem_union.1 hk with h' | h'
        · exact hiS h'
        · exact hSE.1 h'
      rw [h1, sup_sdiff_left_self, sdiff_eq_left.2 h2]
    have hπ1 : ∀ x ∈ facts N d, ∀ y ∈ facts N d, (π y, y i) = (π x, x i) →
        unionG (S ∪ E) y = unionG (S ∪ E) x := by
      intro x hx y hy h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [hrest x hx, hrest y hy, hπ x hx y hy h1, h2]
    have hih := ih hSE.2 (fun K hK hKS => hD K hK (hKS.trans (by
      rw [hJ, insert_union]; exact subset_insert _ _))) (fun x hx => hle x (mem_insert_of_mem hx))
      (fun x => (π x, x i)) hπ1
    have hstep := cent_chain (U := facts N d) (π := π) (π' := fun x => (π x, x i))
      (fun x _ y _ h => (Prod.ext_iff.1 h).1)
      (fun x => (Zf (unionG J x) (d i) : ℝ))
      (fun x hx y hy h => by rw [hπ x hx y hy h])
      (fun x hx => by
        refine Nat.cast_le.2 ?_
        refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨hyU, hπy⟩ := mem_filter.1 hy
          refine mem_factorsOf.2 ⟨?_, (mem_lists.1 (mem_facts_lists hyU)).1 i (mem_univ _)⟩
          have := le_unionG (F := y) hiJ
          rwa [hπ x hx y hyU hπy] at this
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
          exact Prod.ext ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm) h)
    have hfinal : cent (facts N d) (fun x => ((π x, x i), restr (S ∪ E) x))
        = cent (facts N d) (fun x => (π x, restr J x)) := by
      refine cent_congr fun x _ y _ => ?_
      simp only [Prod.mk.injEq, restr_eq_iff]
      rw [hJ, insert_union]
      simp only [forall_mem_insert]
      tauto
    obtain ⟨hXpos, hXle⟩ := avg_log_Xv_leD hM I hU hiJ (hle i (mem_insert_self _ _)) hbJ hsJN
    have hZ : avg (facts N d) (fun x => Real.log (Zf (unionG J x) (d i)))
        = (Lam N d J - Lam N d (S ∪ E)) + uu (d i) / N
          + avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x))) := by
      have e1 : ∀ x ∈ facts N d, Real.log (Zf (unionG J x) (d i))
          = ((Lam N d J - Lam N d (S ∪ E)) + uu (d i) / N)
            + Real.log (Xv (sdeg d J) (d i) (unionG J x)) := by
        intro x hx
        rw [Zf_eq_mul_Xv (sdeg d J), Real.log_mul (mul_pos (Bf_pos _ _ _) (Real.exp_pos _)).ne'
          (hXpos x hx).ne', Real.log_mul (Bf_pos _ _ _).ne' (Real.exp_ne_zero _), Real.log_exp,
          log_Bf_step hiJ, hJe]
      rw [avg_congr e1, avg_add, avg_const hU]
    have hDJ : DJ N d J ≤ Mm := hD J (by rw [hJ]; exact subset_union_right) subset_rfl
    -- the sums over the degrees
    have hsum : ∀ c : ℝ, (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N c k)
        + (sdeg d J : ℝ) ^ (-(1 + c)) ≤ ∑ k ∈ Ioc (sdeg d E) (sdeg d J), hterm N c k := by
      intro c
      have h1 : (sdeg d J : ℝ) ^ (-(1 + c)) = hterm N c (sdeg d J) := by rw [hterm, if_pos hbJ]
      have hnm : sdeg d J ∉ Ioc (sdeg d E) (sdeg d (S ∪ E)) := by rw [mem_Ioc]; omega
      rw [h1, add_comm, ← sum_insert hnm]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [mem_Ioc]; omega
      · rw [mem_Ioc] at hk ⊢; omega
    have h1 := mul_le_mul_of_nonneg_left (hsum e) hMm
    have h2 := mul_le_mul_of_nonneg_left (hsum ω) hM.C_nonneg
    rw [mul_add] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right hDJ
      (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (sdeg d J)) (-(1 + e)))
    rw [hZ] at hstep
    rw [hfinal] at hih
    rw [sum_insert hiS, add_div]
    linarith

lemma sum_uu_geD (A : Finset (Fin r)) : -((A.card : ℝ) / 4) ≤ ∑ i ∈ A, uu (d i) := by
  have h : ∀ i ∈ A, -(1 / 4 : ℝ) ≤ uu (d i) := by
    intro i _
    unfold uu
    have : (0 : ℝ) ≤ 1 / (12 * (d i : ℝ)) := by positivity
    linarith
  have := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at this
  linarith

/-- The terms `u` of the colours kept inside the two revealed lists are negligible. -/
lemma sum_uu_stepsD {S A : Finset (Fin r)} (hdis : Disjoint S A)
    (hu : S ∪ A = univ) {k : ℕ} (hk : A.card ≤ k) :
    (∑ i ∈ S, uu (d i)) / N ≤ (∑ i, uu (d i)) / N + (k : ℝ) / 4 / N := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := sum_uu_geD (d := d) A
  have h2 : ∑ i, uu (d i) = ∑ i ∈ S, uu (d i) + ∑ i ∈ A, uu (d i) := by
    rw [← hu, sum_union hdis]
  have h3 : (A.card : ℝ) ≤ k := by exact_mod_cast hk
  linarith


set_option maxHeartbeats 1000000 in
/-- **Upper bound with kept sets.** The kept sets of `𝒜` satisfy `f = 1`; those of `ℬ` satisfy `f = 1` or the second
moment estimate. -/
theorem upper_kept {e : ℝ} (hM : Moments N Δ C ω e) (I : Data N Δ r d C ω) (𝒜 ℬ : Finset (Finset (Fin r))) (k : ℕ)
    (hA : ∀ E ∈ 𝒜, E.Nonempty ∧ bN N ≤ sdeg d E ∧ E.card ≤ k)
    (hB : ∀ E ∈ ℬ, E.Nonempty ∧ bN N ≤ sdeg d E ∧ E.card ≤ k)
    (hle : ∀ E1 ∈ 𝒜, ∀ E2 ∈ ℬ, ∀ i, i ∉ E1 → i ∉ E2 → d i ≤ Δ)
    (hone : ∃ E1 ∈ 𝒜, ∃ E2 ∈ ℬ, Disjoint E1 E2)
    (hU : (facts N d).Nonempty) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 400)
    (hlow : Real.log (mainTerm N d) - 34 * η ≤ Real.log (facts N d).card)
    (hreg : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ≤ (1 + η) * Bf N (N - 1) s)
    (hfA : ∀ E ∈ 𝒜, ∀ x ∈ facts N d, fJ d E (unionG E x) = 1)
    (hfB : ∀ E ∈ ℬ, (∀ x ∈ facts N d, fJ d E (unionG E x) = 1) ∨
      (avg (regs N (sdeg d E)) (fun H => fJ d E H ^ 2) ≤ 1 + η ∧ ∃ E1 ∈ 𝒜, Disjoint E1 E))
    (hte : tailSum N e ≤ η) (htω : C * tailSum N ω ≤ η) (hsmk : (2 * k : ℝ) / 4 / N ≤ η) :
    Real.log (facts N d).card ≤ Real.log (mainTerm N d) + 100 * η := by
  set U := facts N d with hUdef
  set 𝓕 : Finset (Finset (Fin r)) := univ.filter fun J => ∃ E1 ∈ 𝒜, ∃ E2 ∈ ℬ,
    (E1 ⊆ J ∧ E2 ⊆ univ \ J) ∨ (E2 ⊆ J ∧ E1 ⊆ univ \ J) with h𝓕
  have hsubc : ∀ E F : Finset (Fin r), Disjoint E F → E ⊆ univ \ F := fun E F h i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h' => disjoint_left.1 h hi h'⟩
  obtain ⟨A1, hA1, A2, hA2, hA12⟩ := hone
  have h𝓕ne : A1 ∈ 𝓕 :=
    mem_filter.2 ⟨mem_univ _, A1, hA1, A2, hA2, Or.inl ⟨subset_rfl, hsubc _ _ hA12.symm⟩⟩
  obtain ⟨Is, hIs, hmax⟩ := exists_max_image 𝓕 (DJ N d) ⟨_, h𝓕ne⟩
  set Mm := DJ N d Is with hMm
  have hsdeg : ∀ J : Finset (Fin r), J.Nonempty → 1 ≤ sdeg d J := by
    intro J ⟨i, hi⟩
    exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have hregs_ne : ∀ J : Finset (Fin r), (regs N (sdeg d J) : Finset (SimpleGraph (Fin N))).Nonempty := by
    intro J
    obtain ⟨x, hx⟩ := hU
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    exact ⟨_, h⟩
  have hunion : ∀ J, ∀ x ∈ U, unionG J x ∈ regs N (sdeg d J) := by
    intro J x hx
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h
  have hD0 : ∀ J, 0 ≤ DJ N d J := fun J =>
    kl_nonneg hU (unionG J) (regs N (sdeg d J)) (hunion J)
  have hMm0 : 0 ≤ Mm := hD0 _
  have hTpos : ∀ E : Finset (Fin r), ∀ x ∈ U, (0 : ℝ) < Tn d E (unionG E x) := by
    intro E x hx
    have : restr E x ∈ decs d E (unionG E x) := by
      rw [decs, mem_filter]
      exact ⟨restr_mem_lists (mem_facts_lists hx) (subset_univ E),
        unionG_congr fun k hk => by simp [restr, hk]⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  have hfpos : ∀ E : Finset (Fin r), ∀ x ∈ U, 0 < fJ d E (unionG E x) := fun E x hx =>
    div_pos (hTpos E x hx) (phiJ_pos _ _ _)
  have hlogT : ∀ E : Finset (Fin r), avg U (fun x => Real.log (Tn d E (unionG E x)))
      = Real.log (phiJ N d E) + avg U (fun x => Real.log (fJ d E (unionG E x))) := by
    intro E
    have h : ∀ x ∈ U, Real.log (Tn d E (unionG E x))
        = Real.log (phiJ N d E) + Real.log (fJ d E (unionG E x)) := by
      intro x hx
      rw [Tn_eq_mul_fJ, Real.log_mul (phiJ_pos _ _ _).ne' (hfpos E x hx).ne']
    rw [avg_congr h, avg_add, avg_const hU]
  have htail : ∀ (c : ℝ) (lo hi : ℕ), hi ≤ N - 1 → ∑ k ∈ Ioc lo hi, hterm N c k ≤ tailSum N c := by
    intro c lo hi h
    refine sum_hterm_le_tail fun k hk => ?_
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hsN : ∀ J : Finset (Fin r), sdeg d J ≤ N - 1 := fun J => by
    rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
  have hchainTail : ∀ (lo hi : ℕ), hi ≤ N - 1 →
      Mm * (∑ k ∈ Ioc lo hi, hterm N e k) + C * (∑ k ∈ Ioc lo hi, hterm N ω k) ≤ Mm * η + η := by
    intro lo hi h
    exact add_le_add (mul_le_mul_of_nonneg_left ((htail e lo hi h).trans hte) hMm0)
      ((mul_le_mul_of_nonneg_left (htail ω lo hi h) I.C_nonneg).trans htω)
  have hzeroA : ∀ E : Finset (Fin r), (∀ x ∈ U, fJ d E (unionG E x) = 1) →
      avg U (fun x => Real.log (fJ d E (unionG E x))) = 0 := by
    intro E h
    rw [avg_congr (g := fun _ => (0 : ℝ)) (fun x hx => by rw [h x hx, Real.log_one]), avg_const hU]
  set v := Real.log (U.card : ℝ) - Real.log (mainTerm N d) with hv
  -- the chain from the union of `Is`
  have hcore : ∀ F1 F2 : Finset (Fin r), F1.Nonempty → F2.Nonempty → bN N ≤ sdeg d F1 → bN N ≤ sdeg d F2 →
      F1.card ≤ k → F2.card ≤ k → F1 ⊆ Is → F2 ⊆ univ \ Is →
      (∀ i, i ∉ F1 → i ∉ F2 → d i ≤ Δ) →
      (∀ J, F1 ⊆ J → J ⊆ Is → J ∈ 𝓕) → (∀ J, F2 ⊆ J → J ⊆ univ \ Is → J ∈ 𝓕) →
      v + Mm ≤ avg U (fun x => Real.log (fJ d F1 (unionG F1 x)))
        + avg U (fun x => Real.log (fJ d F2 (unionG F2 x))) + 5 * η + 2 * η * Mm := by
    intro F1 F2 ne1 ne2 hb1 hb2 hk1 hk2 hF1sub hF2sub hsm hm1 hm2
    have hIsne : Is.Nonempty := ne1.mono hF1sub
    have hIcne : (univ \ Is).Nonempty := ne2.mono hF2sub
    have hu1 : (Is \ F1) ∪ F1 = Is := sdiff_union_of_subset hF1sub
    have hu2 : ((univ \ Is) \ F2) ∪ F2 = univ \ Is := sdiff_union_of_subset hF2sub
    have c1 := chainD hM I hU hMm0 F1 hb1 (Is \ F1) sdiff_disjoint (fun J h1 h2 => by
      rw [hu1] at h2
      exact hmax J (hm1 J h1 h2)) (fun i hi => by
      obtain ⟨hiI, hiF⟩ := mem_sdiff.1 hi
      exact hsm i hiF (fun h => (mem_sdiff.1 (hF2sub h)).2 hiI))
      (unionG Is) (fun x _ y _ h => by rw [hu1]; exact h)
    rw [hu1] at c1
    have c2 := chainD hM I hU hMm0 F2 hb2 ((univ \ Is) \ F2) sdiff_disjoint (fun J h1 h2 => by
      rw [hu2] at h2
      exact hmax J (hm2 J h1 h2)) (fun i hi => by
      obtain ⟨hiI, hiF⟩ := mem_sdiff.1 hi
      exact hsm i (fun h => (mem_sdiff.1 hiI).2 (hF1sub h)) hiF)
      (fun x => (unionG Is x, restr Is x)) (fun x hx y hy h => by
        have h1 : unionG Is y = unionG Is x := (Prod.ext_iff.1 h).1
        rw [hu2, unionG_compl hy, unionG_compl hx, h1])
    rw [hu2] at c2
    have hzero : cent U (fun x => ((unionG Is x, restr Is x), restr (univ \ Is) x)) = 0 := by
      refine cent_of_injOn fun x hx y hy h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 := (Prod.ext_iff.1 h1).2
      funext i
      by_cases hi : i ∈ Is
      · exact (restr_eq_iff.1 h3) i hi
      · exact (restr_eq_iff.1 h2) i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    rw [hzero, add_zero] at c2
    have hn : (0 : ℝ) < (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne Is).card_pos
    have h0 := log_card_eq hU (unionG Is) hn
    have hDIs : kl U (unionG Is)
        (fun _ => ((regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹) = Mm := rfl
    rw [hDIs] at h0
    have hsIs1 : 1 ≤ sdeg d Is := hsdeg _ hIsne
    have hsIs2 : sdeg d Is ≤ N - 2 := by
      have h : sdeg d (univ \ Is) + sdeg d Is = N - 1 := by
        rw [← I.sum]; exact sum_sdiff (subset_univ _)
      have := hsdeg _ hIcne
      omega
    have hNr : Real.log (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card
        ≤ Real.log (Bf N (N - 1) (sdeg d Is)) + η := by
      have h := Real.log_le_log hn (hreg _ hsIs1 hsIs2 (even_sdegD I _))
      rw [Real.log_mul (by linarith) (Bf_pos _ _ _).ne'] at h
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
      linarith
    have hT1 := hlogT F1
    have hT2 := hlogT F2
    have htel := telescope_compl (N := N) d Is hIsne hIcne I.sum
    have hL1 := log_phiJ (N := N) (d := d) ne1
    have hL2 := log_phiJ (N := N) (d := d) ne2
    have hL3 := log_phiJ (N := N) (d := d) hIsne
    have hL4 := log_phiJ (N := N) (d := d) hIcne
    have hu : (∑ i ∈ Is \ F1, uu (d i)) / N + (∑ i ∈ (univ \ Is) \ F2, uu (d i)) / N
        ≤ (∑ i, uu (d i)) / N + ((2 * k : ℕ) : ℝ) / 4 / N := by
      rw [← add_div, ← sum_union]
      · refine sum_uu_stepsD (d := d) (S := (Is \ F1) ∪ ((univ \ Is) \ F2)) (A := F1 ∪ F2) ?_ ?_ ?_
        · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hF2sub
            disjoint_sdiff)⟩, ⟨disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hF1sub
            sdiff_disjoint), sdiff_disjoint⟩⟩
        · rw [union_union_union_comm, hu1, hu2, union_sdiff_of_subset (subset_univ _)]
        · have := card_union_le F1 F2
          omega
      · exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset disjoint_sdiff)
    have hk4 : ((2 * k : ℕ) : ℝ) / 4 / N ≤ η := by push_cast; exact hsmk
    have ht1 := hchainTail (sdeg d F1) (sdeg d Is) (hsN _)
    have ht2 := hchainTail (sdeg d F2) (sdeg d (univ \ Is)) (hsN _)
    rw [hv, log_mainTerm]
    linarith
  -- the kept sets of `Is`
  obtain ⟨E1, hE1, E2, hE2, hcase⟩ := (mem_filter.1 hIs).2
  obtain ⟨ne1, b1, k1⟩ := hA E1 hE1
  obtain ⟨ne2, b2, k2⟩ := hB E2 hE2
  have hmain : v + Mm ≤ avg U (fun x => Real.log (fJ d E1 (unionG E1 x)))
      + avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) + 5 * η + 2 * η * Mm := by
    have mem1 : ∀ J, E1 ⊆ J → E2 ⊆ univ \ J → J ∈ 𝓕 := fun J h1 h2 =>
      mem_filter.2 ⟨mem_univ _, E1, hE1, E2, hE2, Or.inl ⟨h1, h2⟩⟩
    have mem2 : ∀ J, E2 ⊆ J → E1 ⊆ univ \ J → J ∈ 𝓕 := fun J h1 h2 =>
      mem_filter.2 ⟨mem_univ _, E1, hE1, E2, hE2, Or.inr ⟨h1, h2⟩⟩
    have hc : ∀ (F J K : Finset (Fin r)), F ⊆ univ \ K → J ⊆ K → F ⊆ univ \ J := fun F J K h1 h2 =>
      h1.trans (sdiff_subset_sdiff subset_rfl h2)
    have hcc : ∀ (F J K : Finset (Fin r)), F ⊆ K → J ⊆ univ \ K → F ⊆ univ \ J := fun F J K h1 h2 =>
      hsubc _ _ (disjoint_of_subset_left h1 (disjoint_of_subset_right h2 disjoint_sdiff))
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcore E1 E2 ne1 ne2 b1 b2 k1 k2 h1 h2 (fun i a b => hle E1 hE1 E2 hE2 i a b)
        (fun J a b => mem1 J a (hc _ _ _ h2 b)) (fun J a b => mem2 J a (hcc _ _ _ h1 b))
    · have := hcore E2 E1 ne2 ne1 b2 b1 k2 k1 h1 h2 (fun i a b => hle E1 hE1 E2 hE2 i b a)
        (fun J a b => mem2 J a (hc _ _ _ h2 b)) (fun J a b => mem1 J a (hcc _ _ _ h1 b))
      linarith
  have hf1 := hzeroA E1 (hfA E1 hE1)
  have hf2 : avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) ≤ (Mm + η) / 2 := by
    rcases hfB E2 hE2 with h | ⟨hsq, E0, hE0, hd0⟩
    · rw [hzeroA E2 h]; linarith
    have hE2𝓕 : E2 ∈ 𝓕 := mem_filter.2
      ⟨mem_univ _, E0, hE0, E2, hE2, Or.inr ⟨subset_rfl, hsubc _ _ hd0⟩⟩
    have hn : (0 : ℝ) < (regs N (sdeg d E2) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne E2).card_pos
    have h := gibbs hU (unionG E2)
      (fun _ => ((regs N (sdeg d E2) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
      (fun H => fJ d E2 H ^ 2) (regs N (sdeg d E2)) (hunion E2) (fun _ _ => inv_pos.2 hn)
      (fun _ _ => sq_nonneg _) (fun x hx => pow_pos (hfpos _ x hx) 2)
    have e1 : avg U (fun x => Real.log (fJ d E2 (unionG E2 x) ^ 2))
        = 2 * avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) := by
      unfold avg
      rw [← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by simp only [Real.log_pow, Nat.cast_ofNat]
    have e2 : ∑ H ∈ regs N (sdeg d E2),
          ((regs N (sdeg d E2) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * fJ d E2 H ^ 2
        = avg (regs N (sdeg d E2)) (fun H => fJ d E2 H ^ 2) := by
      unfold avg; rw [← mul_sum, inv_mul_eq_div]
    have hpos : 0 < avg (regs N (sdeg d E2)) (fun H => fJ d E2 H ^ 2) := by
      rw [← e2]
      obtain ⟨x, hx⟩ := hU
      exact lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (pow_pos (hfpos _ x hx) 2))
        (single_le_sum (f := fun H => ((regs N (sdeg d E2) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹
          * fJ d E2 H ^ 2) (fun _ _ => mul_nonneg (inv_nonneg.2 hn.le) (sq_nonneg _)) (hunion E2 x hx))
    have hl : Real.log (avg (regs N (sdeg d E2)) (fun H => fJ d E2 H ^ 2)) ≤ η := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    rw [e1, e2] at h
    have hD : DJ N d E2 ≤ Mm := hmax _ hE2𝓕
    have h' : 2 * avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) ≤ DJ N d E2 + η :=
      h.trans (add_le_add le_rfl hl)
    linarith
  -- conclusion
  have hvlow : -(34 * η) ≤ v := by rw [hv]; linarith
  have hηM : η * Mm ≤ Mm / 400 := by
    have := mul_le_mul_of_nonneg_right hη hMm0
    linarith
  have hMsmall : Mm ≤ 100 * η := by linarith
  have : v ≤ 100 * η := by linarith
  rw [hv] at this
  linarith

end

end BoundedDegree
