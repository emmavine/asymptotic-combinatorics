module

public import Spectrum.Repair.Exchange

/-!
# The repair lemma
-/

@[expose] public section

namespace Spectrum

open Finset Real Equiv
open Spectrum.Rep Spectrum.Prob
open scoped Classical

theorem repair : Repair := by
  refine ⟨10 ^ 12, 1000, fun n hn d b d9 dn H Hinj col hcol => ?_⟩
  have nR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have lg : 1 ≤ log n := by
    rw [le_log_iff_exp_le n0]
    have := exp_one_lt_d9
    linarith
  set s := Real.sqrt (n * log n) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (mul_pos n0 (by linarith))
  have s2 : s ^ 2 = n * log n := Real.sq_sqrt (mul_nonneg n0.le (by linarith))
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  set B : ℝ := b + s with hB
  have B0 : 0 < B := by simp only [hB]; linarith
  by_cases small : (n : ℝ) ≤ 10 ^ 12 * B
  · refine ⟨H, fun _ _ => rfl, Fin.castAdd b, fun c c' e => Fin.ext (by simpa [Fin.ext_iff] using e), ?_⟩
    refine le_trans ?_ (Nat.cast_nonneg _)
    have dR : (d : ℝ) ≤ n := by exact_mod_cast dn
    have h1 : (d : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right dR n0.le
    have h2 : (n : ℝ) * n ≤ 10 ^ 12 * B * n := mul_le_mul_of_nonneg_right small n0.le
    have e : (10 : ℝ) ^ 12 * n * B = 10 ^ 12 * B * n := by ring
    linarith
  rw [not_le] at small
  set p : ℝ := 100000 * B / n with hp
  have pn : p * n = 100000 * B := by
    rw [hp]; field_simp
  have p0 : 0 < p := div_pos (by linarith) n0
  have bB : (b : ℝ) ≤ B := by simp only [hB]; linarith
  have sB : s ≤ B := by simp only [hB]; linarith
  have B2 : n * log n ≤ B ^ 2 := by
    rw [← s2]
    exact pow_le_pow_left₀ s0.le sB 2
  have N : Num n d b p B := by
    refine ⟨hn, d9, dn, ?_, bB, p0, ?_, ?_, ?_, lg⟩
    · have : (100 : ℝ) * b ≤ n := by
        have h : (10 : ℝ) ^ 12 * b ≤ 10 ^ 12 * B := mul_le_mul_of_nonneg_left bB (by norm_num)
        have : (10 : ℝ) ^ 12 * b < n := lt_of_le_of_lt h small
        linarith
      exact_mod_cast this
    · have h : p * n ≤ 1 / 10000 * n := by
        rw [pn]
        linarith
      exact le_of_mul_le_mul_right h n0
    · have e : p ^ 2 * n = 10000000000 * B ^ 2 / n := by
        rw [hp]; field_simp; ring
      rw [e, le_div_iff₀ n0]
      nlinarith
    · have e : p * B = 100000 * B ^ 2 / n := by
        rw [hp]; field_simp
      rw [e, le_div_iff₀ n0]
      nlinarith
  have row : ∀ x, (univ.filter fun y => ∃ c, H c x = y).card = d := by
    intro x
    have e : (univ.filter fun y => ∃ c, H c x = y) = univ.image fun c => H c x := by
      ext y; simp
    rw [e, card_image_of_injective _ (Hinj x), card_univ, Fintype.card_fin]
  have cl : ∀ y, (univ.filter fun x => ∃ c, H c x = y).card = d := by
    intro y
    have e : (univ.filter fun x => ∃ c, H c x = y) = univ.image fun c => (H c).symm y := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h, symm_apply_apply]
      · rw [← h, apply_symm_apply]
    rw [e, card_image_of_injective, card_univ, Fintype.card_fin]
    intro c c' h
    refine Hinj ((H c).symm y) ?_
    show H c ((H c).symm y) = H c' ((H c).symm y)
    have h' : (H c).symm y = (H c').symm y := h
    rw [apply_symm_apply, h', apply_symm_apply]
  obtain ⟨S, hSG, SC⟩ : ∃ S : Sys n d b, S.G = (fun x y => ∃ c, H c x = y) ∧ S.col = col := by
    refine ⟨{
      G := fun x y => ∃ c, H c x = y
      col := col
      row := fun x => by convert row x
      cl := fun y => by convert cl y
      mr := ?_
      mc := ?_ }, rfl, rfl⟩
    · rintro x y y' ⟨c, rfl⟩ ⟨c', rfl⟩ e
      exact (hcol c c' x x e (Or.inl rfl)).2
    · rintro x x' y ⟨c, hc⟩ ⟨c', h⟩ e
      have e' : col x (H c x) = col x' (H c' x') := by rw [hc, h]; exact e
      exact (hcol c c' x x' e' (Or.inr (hc.trans h.symm))).1
  have SG : ∀ x y, S.G x y ↔ ∃ c, H c x = y := fun x y => by rw [hSG]
  obtain ⟨ω, R⟩ := exists_reserves S N
  obtain ⟨τ, su, dj⟩ := disjoint_paths S ω N R (le_of_eq pn.symm)
  set K : Finset (Fin (d + b)) := univ.filter fun i => Kept S ω i with hK
  have ki : ∀ i ∈ K, Kept S ω i := fun i hi => (mem_filter.1 hi).2
  -- the new matchings
  obtain ⟨F, Fa⟩ : ∃ F : K → Perm (Fin n), ∀ (i : K) z, F i z = Fz S ω τ i.1 z :=
    ⟨fun i => Equiv.ofBijective (Fz S ω τ i.1) (Fz_bij S ω τ su dj (ki i.1 i.2)), fun _ _ => rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Fin n → Fin n → ℕ, ∀ x y, R' x y = (univ.filter fun i : K => F i x = y).card :=
    ⟨_, fun _ _ => rfl⟩
  have R'le : ∀ x y, R' x y ≤ mult H x y := by
    intro x y
    by_cases h : ∃ c, H c x = y
    · have one : 1 ≤ mult H x y := by
        obtain ⟨c, hc⟩ := h
        exact card_pos.2 ⟨c, mem_filter.2 ⟨mem_univ _, hc⟩⟩
      rw [hR']
      refine le_trans (card_le_one.2 fun i hi i' hi' => Subtype.ext ?_) one
      refine Fz_disjoint S ω τ su dj (ki i.1 i.2) (ki i'.1 i'.2) (z := x) ?_
      rw [← Fa, ← Fa, (mem_filter.1 hi).2, (mem_filter.1 hi').2]
    · have : (univ.filter fun i : K => F i x = y) = ∅ := by
        refine filter_false_of_mem fun i _ e => h ?_
        have g := Fz_G S ω τ su dj (ki i.1 i.2) x
        rw [← Fa, e] at g
        exact (SG x y).1 g
      rw [hR', this, card_empty]
      exact Nat.zero_le _
  have m1 : ∀ x, ∑ y, mult H x y = d := by
    intro x
    unfold mult
    rw [← card_eq_sum_card_fiberwise (f := fun c => H c x) (s := univ) (t := univ) fun _ _ => mem_univ _,
      card_univ, Fintype.card_fin]
  have m2 : ∀ y, ∑ x, mult H x y = d := by
    intro y
    have e : ∀ x, mult H x y = (univ.filter fun c => (H c).symm y = x).card := by
      intro x
      unfold mult
      congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; rw [← h, symm_apply_apply]
      · intro h; rw [← h, apply_symm_apply]
    simp only [e]
    rw [← card_eq_sum_card_fiberwise (f := fun c => (H c).symm y) (s := univ) (t := univ) fun _ _ => mem_univ _,
      card_univ, Fintype.card_fin]
  have r1 : ∀ x, ∑ y, R' x y = K.card := by
    intro x
    simp only [hR']
    rw [← card_eq_sum_card_fiberwise (f := fun i : K => F i x) (s := univ) (t := univ) fun _ _ => mem_univ _,
      card_univ, Fintype.card_coe]
  have r2 : ∀ y, ∑ x, R' x y = K.card := by
    intro y
    have e : ∀ x, R' x y = (univ.filter fun i : K => (F i).symm y = x).card := by
      intro x
      simp only [hR']
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; rw [← h, symm_apply_apply]
      · intro h; rw [← h, apply_symm_apply]
    simp only [e]
    rw [← card_eq_sum_card_fiberwise (f := fun i : K => (F i).symm y) (s := univ) (t := univ) fun _ _ => mem_univ _,
      card_univ, Fintype.card_coe]
  have Kd : K.card ≤ d := by
    have x : Fin n := ⟨0, by omega⟩
    rw [← r1 x, ← m1 x]
    exact sum_le_sum fun y _ => R'le x y
  obtain ⟨G', hG'⟩ := Spectrum.decompose (d - K.card) (fun x y => mult H x y - R' x y)
    (fun x => by rw [sum_tsub_distrib _ fun y _ => R'le x y, m1, r1])
    (fun y => by rw [sum_tsub_distrib _ fun x _ => R'le x y, m2, r2])
  -- the indices
  have ek : Fin d ≃ K ⊕ Fin (d - K.card) :=
    (finCongr (by omega : d = K.card + (d - K.card))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr K.equivFin.symm (Equiv.refl _)))
  have room : Fintype.card (Fin (d - K.card)) ≤ Fintype.card (Kᶜ : Finset (Fin (d + b))) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le room
  set H' : Fin d → Perm (Fin n) := fun c => Sum.elim F G' (ek c) with hH'
  set σ : Fin d → Fin (d + b) := fun c => Sum.elim (fun i : K => i.1) (fun j => (emb j).1) (ek c) with hσ
  have σinj : Function.Injective σ := by
    have h : Function.Injective (Sum.elim (fun i : K => i.1) (fun j => (emb j).1)) := by
      rintro (i | j) (i' | j') e
      · exact congrArg _ (Subtype.ext e)
      · have h : i.1 = (emb j').1 := e
        exact absurd (h ▸ i.2 : (emb j').1 ∈ K) (mem_compl.1 (emb j').2)
      · have h : (emb j).1 = i'.1 := e
        exact absurd (h.symm ▸ i'.2 : (emb j).1 ∈ K) (mem_compl.1 (emb j).2)
      · exact congrArg _ (emb.injective (Subtype.ext e))
    exact h.comp ek.injective
  have mults : ∀ x y, mult H' x y = mult H x y := by
    intro x y
    have split : mult H' x y = R' x y + mult G' x y := by
      unfold mult
      simp only [hR', card_filter]
      rw [Equiv.sum_comp ek (fun z => if Sum.elim F G' z x = y then 1 else 0), Fintype.sum_sum_type]
      rfl
    rw [split, hG']
    have := R'le x y
    omega
  refine ⟨H', mults, σ, σinj, ?_⟩
  -- the count
  have count : ∑ i ∈ K, (univ.filter fun z => z ∈ Dm S i ∧ Fz S ω τ i z = mu S i z).card ≤
      (univ.filter fun q : Fin d × Fin n => col q.2 (H' q.1 q.2) = σ q.1).card := by
    have e : (univ.filter fun q : Fin d × Fin n => col q.2 (H' q.1 q.2) = σ q.1).card =
        ∑ z : K ⊕ Fin (d - K.card), (univ.filter fun x => col x (Sum.elim F G' z x) =
          Sum.elim (fun i : K => i.1) (fun j => (emb j).1) z).card := by
      rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter]
      exact Equiv.sum_comp ek (fun z => ∑ x, if col x (Sum.elim F G' z x) =
          Sum.elim (fun i : K => i.1) (fun j => (emb j).1) z then 1 else 0)
    rw [e, Fintype.sum_sum_type, ← sum_coe_sort K]
    refine le_trans (sum_le_sum fun i _ => card_le_card fun z hz => ?_) (Nat.le_add_right _ _)
    obtain ⟨m, v⟩ := (mem_filter.1 hz).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [Sum.elim_inl]
    rw [Fa, v]
    have h := (mu_spec S m).2
    rwa [SC] at h
  have keeps : K.card * n ≤ (∑ i ∈ K, (univ.filter fun z => z ∈ Dm S i ∧ Fz S ω τ i z = mu S i z).card) +
      4 * (n * b) := by
    have h := sum_le_sum fun i (hi : i ∈ K) => Fz_keeps S ω τ su dj (ki i hi)
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
    have h' : ∑ i ∈ K, hm S i ≤ n * b := by
      rw [← sum_hm S]
      exact sum_le_sum_of_subset (subset_univ _)
    omega
  -- the number of the other colours
  have others : ((d + b : ℕ) : ℝ) ≤ K.card + 100000 * b + 10 * p * n := by
    set bad := univ.filter fun i : Fin (d + b) => ¬Fine S i with hbad
    set res := univ.filter fun c : Fin (d + b) => ∃ j, ω (c, j) = true with hres
    have sub : Kᶜ ⊆ bad ∪ res := by
      intro i hi
      rw [mem_compl] at hi
      rw [mem_union]
      by_cases f : Fine S i
      · refine Or.inr (mem_filter.2 ⟨mem_univ _, ?_⟩)
        by_contra h
        exact hi (mem_filter.2 ⟨mem_univ _, f, fun j => by
          rw [← Bool.not_eq_true]
          exact fun c => h ⟨j, c⟩⟩)
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, f⟩)
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    have c2 := card_add_card_compl K
    rw [Fintype.card_fin] at c2
    have badle : bad.card ≤ 100000 * b := by
      have h1 : bad.card * (n + 1) ≤ ∑ i ∈ bad, 100000 * hm S i := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun i hi => ?_
        have h : ¬100000 * hm S i ≤ n := (mem_filter.1 hi).2
        omega
      have h2 : ∑ i ∈ bad, 100000 * hm S i ≤ 100000 * (n * b) := by
        rw [← mul_sum, ← sum_hm S]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      have h3 : bad.card * (n + 1) ≤ (100000 * b) * (n + 1) := by
        refine (h1.trans h2).trans ?_
        rw [mul_assoc, mul_comm b]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ n))
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos n)
    have nat : d + b ≤ K.card + 100000 * b + res.card := by omega
    have cast : ((d + b : ℕ) : ℝ) ≤ K.card + 100000 * b + res.card := by exact_mod_cast nat
    have r : (res.card : ℝ) ≤ 10 * p * n := R.few
    linarith
  have countR : (K.card : ℝ) * n ≤ ((univ.filter fun q : Fin d × Fin n => col q.2 (H' q.1 q.2) = σ q.1).card : ℝ) +
      4 * (n * b) := by
    exact_mod_cast keeps.trans (Nat.add_le_add_right count _)
  have pn' : 10 * p * n = 1000000 * B := by
    rw [mul_assoc, pn]; ring
  have low : (d : ℝ) - 1100000 * B ≤ K.card := by
    have h : (100000 : ℝ) * b ≤ 100000 * B := mul_le_mul_of_nonneg_left bB (by norm_num)
    push_cast at others
    linarith
  have mul := mul_le_mul_of_nonneg_right low n0.le
  have h4 : (n : ℝ) * b ≤ n * B := mul_le_mul_of_nonneg_left bB n0.le
  have nB : 0 ≤ (n : ℝ) * B := mul_nonneg n0.le B0.le
  have e1 : ((d : ℝ) - 1100000 * B) * n = d * n - 1100000 * (n * B) := by ring
  have e2 : (10 : ℝ) ^ 12 * n * B = 10 ^ 12 * (n * B) := by ring
  linarith

end Spectrum
