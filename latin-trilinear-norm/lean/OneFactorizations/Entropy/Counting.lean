module

public import OneFactorizations.Steps

@[expose] public section

/-!
# Counting matchings and regular graphs
-/

namespace OneFactorizations.Entropy

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N n : ℕ}

theorem mem_matchings {σ : Perm (Fin N)} : σ ∈ matchings N ↔ IsMatching σ := by
  simp [matchings]

/-! ## The number of perfect matchings of `K_{2n}` -/

theorem isMatching_iff_cycleType (hn : 0 < n) (σ : Perm (Fin (2 * n))) :
    IsMatching σ ↔ σ.cycleType = Multiset.replicate n 2 := by
  constructor
  · intro h
    have h2 : σ ^ 2 = 1 := by
      ext v; simp [pow_two, h.2 v]
    have h1 : σ ≠ 1 := by
      intro e
      exact h.1 ⟨0, by omega⟩ (by simp [e])
    have ho : orderOf σ = 2 := orderOf_eq_prime h2 h1
    obtain ⟨m, hm⟩ := Perm.cycleType_prime_order (σ := σ) (by rw [ho]; exact Nat.prime_two)
    rw [ho] at hm
    have hs : σ.support = univ := by
      ext v; simp [h.1 v]
    have := σ.sum_cycleType
    rw [hm, hs, Multiset.sum_replicate, card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [hm]; congr 1; omega
  · intro h
    have hs : σ.support = univ := by
      refine eq_univ_of_card _ ?_
      rw [← σ.sum_cycleType, h, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul, mul_comm]
    have ho : orderOf σ ∣ 2 := by
      rw [← Perm.lcm_cycleType, h]
      refine Multiset.lcm_dvd.2 fun a ha => ?_
      rw [Multiset.eq_of_mem_replicate ha]
    have h2 : σ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 ho
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have : v ∈ σ.support := by rw [hs]; exact mem_univ v
      exact Perm.mem_support.1 this
    · have := congrArg (fun τ : Perm (Fin (2 * n)) => τ v) h2
      simpa [pow_two] using this

theorem card_matchings_mul (hn : 0 < n) :
    (matchings (2 * n)).card * (2 ^ n * n.factorial) = (2 * n).factorial := by
  have e : matchings (2 * n) =
      univ.filter fun σ : Perm (Fin (2 * n)) => σ.cycleType = Multiset.replicate n 2 := by
    ext σ
    simp [matchings, isMatching_iff_cycleType hn]
  have hsum : (Multiset.replicate n 2).sum = 2 * n := by
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have h := Perm.card_of_cycleType_mul_eq (Fin (2 * n)) (Multiset.replicate n 2)
  rw [ite_eq_left, ← e] at h
  · have ht : (Multiset.replicate n 2).toFinset = {2} := by
      ext a
      simp [hn.ne']
    rw [ht] at h
    simpa [hsum, Multiset.prod_replicate] using h
  · refine ⟨by rw [hsum, Fintype.card_fin], fun a ha => ?_⟩
    rw [Multiset.eq_of_mem_replicate ha]

theorem card_matchings_pos (hn : 0 < n) : 0 < (matchings (2 * n)).card := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := card_matchings_mul hn
  rw [h, zero_mul] at this
  exact (Nat.factorial_pos _).ne this

/-! ## Regular graphs -/

/-- The degree, with a fixed (classical) decidability instance. -/
def deg (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ := (univ.filter fun w => G.Adj v w).card

theorem deg_eq (G : SimpleGraph (Fin N)) (v : Fin N) [DecidablePred (G.Adj v)] :
    (univ.filter (G.Adj v)).card = deg G v := by
  unfold deg; congr 1; ext; simp

theorem mem_regs {j : ℕ} {G : SimpleGraph (Fin N)} :
    G ∈ regs N j ↔ ∀ v, deg G v = j := by
  simp only [regs, mem_filter, mem_univ, true_and, deg_eq]

theorem regs_zero : regs N 0 = {⊥} := by
  ext G
  rw [mem_regs, mem_singleton]
  constructor
  · intro h
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    have := card_eq_zero.1 (h u)
    exact (eq_empty_iff_forall_notMem.1 this v) (mem_filter.2 ⟨mem_univ _, huv⟩)
  · rintro rfl v
    simp [deg]

theorem deg_compl (G : SimpleGraph (Fin N)) (v : Fin N) :
    deg Gᶜ v + deg G v = N - 1 := by
  have h : deg Gᶜ v = ((univ.erase v) \ univ.filter fun w => G.Adj v w).card := by
    unfold deg
    congr 1
    ext w
    simp [eq_comm]
  unfold deg at h ⊢
  have hs : (univ.filter fun w => G.Adj v w) ⊆ univ.erase v := by
    intro w hw
    rw [mem_filter] at hw
    exact mem_erase.2 ⟨hw.2.ne', mem_univ _⟩
  rw [h, card_sdiff_add_card_eq_card hs, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

theorem compl_mem_regs {j : ℕ} {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) :
    Gᶜ ∈ regs N (N - 1 - j) := by
  rw [mem_regs] at hG ⊢
  intro v
  have := deg_compl G v
  rw [hG v] at this
  omega

theorem card_regs_compl {j : ℕ} (hj : j ≤ N - 1) :
    (regs N j).card = (regs N (N - 1 - j)).card := by
  refine card_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) (fun G hG => compl_mem_regs hG)
    (fun G hG => ?_) (fun G _ => compl_compl G) (fun G _ => compl_compl G)
  have := compl_mem_regs hG
  rwa [show N - 1 - (N - 1 - j) = j by omega] at this

theorem card_regs_pos (hn : 0 < n) {j : ℕ} (hj : j ≤ 2 * n - 1) :
    0 < (regs (2 * n) j).card := by
  obtain ⟨F, hF⟩ := exists_oneFactorization hn
  rw [isOneFactorization_iff] at hF
  have hσ : IsPartial (F ∘ Fin.castLE hj) := isPartial_comp hF _ (Fin.castLE_injective hj)
  exact card_pos.2 ⟨_, colourGraph_mem_regs hσ⟩

/-! ## Double counting the incidences `(graph, matching)` -/

/-- The graph of a matching. -/
def mg (σ : Perm (Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => σ u = v

theorem mg_adj {σ : Perm (Fin N)} (h : IsMatching σ) (u v : Fin N) :
    (mg σ).Adj u v ↔ σ u = v := by
  simp only [mg, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact h1
    · rw [← h1]; exact h.2 v
  · intro e
    refine ⟨?_, Or.inl e⟩
    rintro rfl
    exact h.1 u e

/-- The incidences of `j`-regular graphs with their perfect matchings. -/
def inc (N j : ℕ) : Finset (SimpleGraph (Fin N) × Perm (Fin N)) :=
  (regs N j ×ˢ matchings N).filter fun p => ∀ v, p.1.Adj v (p.2 v)

theorem sum_Z_eq_card_inc (j : ℕ) :
    ∑ G ∈ regs N j, (Z G : ℝ) = (inc N j).card := by
  have : (inc N j).card = ∑ G ∈ regs N j, Z G := by
    unfold inc Z
    rw [card_filter, sum_product]
    exact sum_congr rfl fun G _ => (card_filter _ _).symm
  rw [this]; push_cast; rfl

/-- The switching of an incidence: complement, then put the matching back. -/
def flip (p : SimpleGraph (Fin N) × Perm (Fin N)) : SimpleGraph (Fin N) × Perm (Fin N) :=
  (p.1ᶜ ⊔ mg p.2, p.2)

theorem flip_mem {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ N - 1)
    {p : SimpleGraph (Fin N) × Perm (Fin N)} (hp : p ∈ inc N j) :
    flip p ∈ inc N (N - j) ∧ flip (flip p) = p := by
  obtain ⟨G, σ⟩ := p
  simp only [inc, mem_filter, mem_product] at hp
  obtain ⟨⟨hG, hσ⟩, hsub⟩ := hp
  have hm := mem_matchings.1 hσ
  have hadj : ∀ u v, (Gᶜ ⊔ mg σ).Adj u v ↔ (u ≠ v ∧ ¬ G.Adj u v) ∨ σ u = v := by
    intro u v
    simp [mg_adj hm]
  refine ⟨?_, ?_⟩
  · simp only [flip, inc, mem_filter, mem_product]
    refine ⟨⟨?_, hσ⟩, fun v => (hadj _ _).2 (Or.inr rfl)⟩
    rw [mem_regs]
    intro v
    have h : (univ.filter fun w => (Gᶜ ⊔ mg σ).Adj v w) =
        insert (σ v) (univ.filter fun w => ¬ G.Adj v w ∧ v ≠ w) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, hadj, SimpleGraph.compl_adj]
      rw [or_comm, eq_comm, and_comm]
    have hnm : σ v ∉ univ.filter fun w => ¬ G.Adj v w ∧ v ≠ w := by
      simp [hsub v]
    have hd : deg (Gᶜ ⊔ mg σ) v = deg Gᶜ v + 1 := by
      have h' : deg Gᶜ v = (univ.filter fun w => ¬ G.Adj v w ∧ v ≠ w).card := by
        unfold deg
        congr 1
        ext w
        simp [and_comm]
      rw [h']
      unfold deg
      rw [← card_insert_of_notMem hnm, ← h]
      congr
    rw [hd]
    have := deg_compl G v
    rw [mem_regs.1 hG v] at this
    omega
  · have e : (Gᶜ ⊔ mg σ)ᶜ ⊔ mg σ = G := by
      ext u v
      rw [SimpleGraph.sup_adj, SimpleGraph.compl_adj, hadj, mg_adj hm]
      constructor
      · rintro (⟨huv, h⟩ | h)
        · by_contra hc
          exact h (Or.inl ⟨huv, hc⟩)
        · rw [← h]; exact hsub u
      · intro h
        by_cases e : σ u = v
        · exact Or.inr e
        · exact Or.inl ⟨h.ne, fun h' => h'.elim (fun h' => h'.2 h) e⟩
    simp only [flip, e]

theorem sum_Z_symm {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ N - 1) :
    ∑ G ∈ regs N j, (Z G : ℝ) = ∑ G ∈ regs N (N - j), (Z G : ℝ) := by
  have h1 : 1 ≤ N - j := by omega
  have h2 : N - j ≤ N - 1 := by omega
  have e : N - (N - j) = j := by omega
  rw [sum_Z_eq_card_inc, sum_Z_eq_card_inc]
  congr 1
  refine card_bij' (fun p _ => flip p) (fun p _ => flip p) (fun p hp => (flip_mem hj hjd hp).1)
    (fun p hp => ?_) (fun p hp => (flip_mem hj hjd hp).2) (fun p hp => (flip_mem h1 h2 hp).2)
  have := (flip_mem h1 h2 hp).1
  rwa [e] at this

/-! ## Incidences -/

theorem zbar_step (hn : 0 < n) {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ 2 * n - 1) :
    zbar (2 * n) i * (regs (2 * n) i).card =
      zbar (2 * n) (2 * n - i) * (regs (2 * n) (i - 1)).card := by
  have hA : (0 : ℝ) < (regs (2 * n) i).card := by exact_mod_cast card_regs_pos hn hid
  have hB : (0 : ℝ) < (regs (2 * n) (2 * n - i)).card := by
    exact_mod_cast card_regs_pos hn (by omega : 2 * n - i ≤ 2 * n - 1)
  have hC : (regs (2 * n) (i - 1)).card = (regs (2 * n) (2 * n - i)).card := by
    rw [card_regs_compl (by omega : i - 1 ≤ 2 * n - 1)]
    congr 2
    omega
  rw [hC]
  unfold zbar Emu
  rw [div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne']
  exact sum_Z_symm hi hid

theorem Pz_mul_card (hn : 0 < n) : ∀ m, m ≤ 2 * n - 1 →
    Pz (2 * n) m * (regs (2 * n) m).card = ∏ i ∈ Icc 1 m, zbar (2 * n) (2 * n - i) := by
  intro m
  induction m with
  | zero => intro _; simp [Pz, regs_zero]
  | succ m ih =>
    intro hm
    have h := zbar_step hn (i := m + 1) (by omega) hm
    rw [Nat.add_sub_cancel] at h
    rw [prod_Icc_succ_top (by omega), ← ih (by omega)]
    unfold Pz
    rw [prod_Icc_succ_top (by omega), mul_assoc, h]
    ring

theorem log_Pz (hn : 0 < n) :
    Real.log (Pz (2 * n) (2 * n - 1)) =
      2 * ∑ j ∈ Icc n (2 * n - 1), Real.log (zbar (2 * n) j)
        - Real.log (zbar (2 * n) n) - Real.log (regs (2 * n) (n - 1)).card := by
  have hz : ∀ j, 1 ≤ j → j ≤ 2 * n - 1 → zbar (2 * n) j ≠ 0 := fun j h1 h2 =>
    (zbar_pos hn h1 h2).ne'
  have hM : ((regs (2 * n) (n - 1)).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_regs_pos hn (by omega : n - 1 ≤ 2 * n - 1)).ne'
  have h1 := Pz_mul_card hn (n - 1) (by omega)
  have h2 : ∏ i ∈ Icc 1 (n - 1), zbar (2 * n) (2 * n - i) =
      ∏ j ∈ Ioc n (2 * n - 1), zbar (2 * n) j := by
    refine prod_nbij' (fun i => 2 * n - i) (fun j => 2 * n - j) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) (fun a _ => rfl)
    · simp only [mem_Icc, mem_Ioc] at ha ⊢; omega
    · simp only [mem_Icc, mem_Ioc] at ha ⊢; omega
    · simp only [coe_Icc, Set.mem_Icc, mem_Icc] at ha; omega
    · simp only [coe_Ioc, Set.mem_Ioc, mem_Ioc] at ha; omega
  have h3 : Pz (2 * n) (2 * n - 1) =
      Pz (2 * n) (n - 1) * ∏ j ∈ Icc n (2 * n - 1), zbar (2 * n) j := by
    have hu : ∀ m, Icc 1 m = Ico 1 (m + 1) := fun m => by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    have hv : Icc n (2 * n - 1) = Ico n (2 * n - 1 + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    unfold Pz
    rw [hu, hu, hv, show n - 1 + 1 = n by omega]
    exact (prod_Ico_consecutive _ (by omega) (by omega)).symm
  have hz1 : ∀ j ∈ Icc n (2 * n - 1), zbar (2 * n) j ≠ 0 := fun j hj => by
    rw [mem_Icc] at hj; exact hz j (by omega) hj.2
  have hz2 : ∀ j ∈ Ioc n (2 * n - 1), zbar (2 * n) j ≠ 0 := fun j hj => by
    rw [mem_Ioc] at hj; exact hz j (by omega) hj.2
  have hP : Pz (2 * n) (n - 1) ≠ 0 := (Pz_pos hn (by omega)).ne'
  have h4 : Real.log (Pz (2 * n) (n - 1)) =
      (∑ j ∈ Ioc n (2 * n - 1), Real.log (zbar (2 * n) j))
        - Real.log (regs (2 * n) (n - 1)).card := by
    have := congrArg Real.log h1
    rw [h2, Real.log_mul hP hM, Real.log_prod hz2] at this
    linarith
  have h5 : ∑ j ∈ Icc n (2 * n - 1), Real.log (zbar (2 * n) j) =
      Real.log (zbar (2 * n) n) + ∑ j ∈ Ioc n (2 * n - 1), Real.log (zbar (2 * n) j) := by
    rw [← Finset.Ioc_insert_left (by omega : n ≤ 2 * n - 1),
      sum_insert (by simp)]
  rw [h3, Real.log_mul hP (prod_ne_zero_iff.2 hz1), Real.log_prod hz1, h4, h5]
  ring

end

end OneFactorizations.Entropy
