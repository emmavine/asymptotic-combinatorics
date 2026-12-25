module

public import IndepGray.Counterexample.Types

/-!
# The first moment

For a configuration of given type, the number of choices `ω` for which it is independent is
bounded by `card_omega_le`.  Summing over the balanced configurations gives `exists_omega` : for
large `n` some `ω` has fewer than `4 ^ (6 (n + 1))` balanced independent configurations.
-/

@[expose] public section

namespace IndepGray

open Finset Real

variable {n : ℕ}

/-! ### The sets which must be avoided -/

def SX (c : Conf n) : Finset (A n) := univ.filter fun i => lA (c.1 i) = true
def SY (c : Conf n) : Finset (A n) := univ.filter fun i => rA (c.1 i) = true
def SP (c : Conf n) : Finset (B n) := univ.filter fun j => lB (c.2.1 j) = true
def SQ (c : Conf n) : Finset (B n) := univ.filter fun j => rB (c.2.1 j) = true

/-- Left places used in the A groups. -/
def LP (c : Conf n) : Finset (A n × Fin 4) := univ.filter fun x => c.1 x.1 = some (.l x.2)
/-- Right places used in the A groups. -/
def RP (c : Conf n) : Finset (A n × Fin 4) := univ.filter fun x => c.1 x.1 = some (.r x.2)
/-- The same outside group 0. -/
def RP' (c : Conf n) : Finset (A n × Fin 4) := (RP c).filter fun x => x.1 ≠ 0

theorem card_LP (c : Conf n) : (LP c).card = cX c := by
  have h : (LP c).image Prod.fst = univ.filter fun i => lA (c.1 i) = true := by
    ext i
    simp only [LP, mem_image, mem_filter, mem_univ, true_and, lA_iff, Prod.exists]
    constructor
    · rintro ⟨i, k, h, rfl⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩; exact ⟨i, k, h, rfl⟩
  rw [cX, ← h, card_image_of_injOn]
  rintro ⟨i, k⟩ h ⟨i', k'⟩ h' e
  simp only [LP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' e
  subst e
  rw [h] at h'
  simpa using h'

theorem card_RP (c : Conf n) : (RP c).card = cY c := by
  have h : (RP c).image Prod.fst = univ.filter fun i => rA (c.1 i) = true := by
    ext i
    simp only [RP, mem_image, mem_filter, mem_univ, true_and, rA_iff, Prod.exists]
    constructor
    · rintro ⟨i, k, h, rfl⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩; exact ⟨i, k, h, rfl⟩
  rw [cY, ← h, card_image_of_injOn]
  rintro ⟨i, k⟩ h ⟨i', k'⟩ h' e
  simp only [RP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' e
  subst e
  rw [h] at h'
  simpa using h'

theorem card_RP' (c : Conf n) : (RP c).card ≤ (RP' c).card + 1 := by
  have h := card_filter_add_card_filter_not (s := RP c) (fun x => x.1 ≠ 0)
  have h1 : ((RP c).filter fun x => ¬ x.1 ≠ 0).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨i, k⟩ h ⟨i', k'⟩ h'
    simp only [RP, mem_filter, mem_univ, true_and, not_not] at h h'
    obtain ⟨h, rfl⟩ := h
    obtain ⟨h', rfl⟩ := h'
    rw [h] at h'
    simpa using h'
  unfold RP'; omega

/-- Sources of the seven permutations. -/
def src (c : Conf n) (k : Fin 7) : Finset (B n) :=
  if k.val < 5 then SP c else if k.val = 5 then SX c ×ˢ univ else SY c ×ˢ univ
/-- Forbidden targets of the seven permutations. -/
def tgt (c : Conf n) (k : Fin 7) : Finset (B n) := if k.val < 6 then SQ c else SP c

theorem good_avoid {ω : Om n} {c : Conf n} (hc : Good ω c) :
    (∀ k, ω.1 k ∈ avoid (src c k) (tgt c k)) ∧ ω.2 ∈ avoid (LP c) (RP' c) := by
  rw [good_iff] at hc
  simp only [avoid, mem_filter, mem_univ, true_and]
  constructor
  · intro k j hj hj'
    by_cases h5 : k.val < 5
    · simp only [src, h5, ite_true, tgt, show k.val < 6 by omega, SP, SQ, mem_filter, mem_univ,
        true_and] at hj hj'
      obtain ⟨a, ha⟩ := lB_iff.1 hj
      obtain ⟨b, hb⟩ := rB_iff.1 hj'
      exact hc _ (mem_b.2 ha) _ (mem_b.2 hb) (by simp)
        (Or.inr ⟨a, b, rfl, rfl, ⟨k.val, h5⟩, rfl⟩)
    · by_cases h6 : k.val = 5
      · have hk : k = 5 := Fin.ext h6
        subst hk
        have hj : j ∈ SX c ×ˢ (univ : Finset (Fin 5)) := hj
        have hj' : ω.1 5 j ∈ SQ c := hj'
        simp only [SX, SQ, mem_product, mem_filter, mem_univ, true_and, and_true] at hj hj'
        obtain ⟨a, ha⟩ := lA_iff.1 hj
        obtain ⟨b, hb⟩ := rB_iff.1 hj'
        exact hc _ (mem_a.2 ha) _ (mem_b.2 hb) (by simp) ⟨a, b, rfl, rfl, j.2, rfl⟩
      · have hk : k = 6 := Fin.ext (by have := k.isLt; change k.val = 6; omega)
        subst hk
        have hj : j ∈ SY c ×ˢ (univ : Finset (Fin 5)) := hj
        have hj' : ω.1 6 j ∈ SP c := hj'
        simp only [SY, SP, mem_product, mem_filter, mem_univ, true_and, and_true] at hj hj'
        obtain ⟨a, ha⟩ := rA_iff.1 hj
        obtain ⟨b, hb⟩ := lB_iff.1 hj'
        exact hc _ (mem_b.2 hb) _ (mem_a.2 ha) (by simp) ⟨b, a, rfl, rfl, j.2, rfl⟩
  · rintro ⟨i, k⟩ hx hy
    simp only [LP, RP', RP, mem_filter, mem_univ, true_and] at hx hy
    exact hc _ (mem_a.2 hx) _ (mem_a.2 hy.1) (by simp)
      (Or.inr ⟨k, _, rfl, rfl, Or.inr ⟨rfl, hy.2⟩⟩)

theorem good_chain {ω : Om n} {c : Conf n} (hc : Good ω c) :
    Chain (fun o => lA o = true) (fun o => rA o = true) c.1 := by
  rw [good_iff] at hc
  intro i hi hl hr
  obtain ⟨a, ha⟩ := lA_iff.1 hl
  obtain ⟨b, hb⟩ := rA_iff.1 hr
  refine hc _ (mem_a.2 ha) _ (mem_a.2 hb) (by simp) (Or.inr ⟨a, b, rfl, rfl, Or.inl ?_⟩)
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rfl
  apply Fin.ext
  rw [Fin.val_add, h1]
  exact (Nat.mod_eq_of_lt hi).symm

/-! ### Number of good choices for one configuration -/

/-- The error term. -/
noncomputable def E (N : ℕ) : ℝ := 5 * log (N + 1) + 2

theorem card_avoid_rho {α : Type*} [Fintype α] [DecidableEq α] {S T T' : Finset α} (hT : T' ⊆ T)
    (hT' : T.card ≤ T'.card + 1) {N s t : ℕ} (hN : Fintype.card α = N) (hs : S.card = s)
    (ht : T.card = t) (h : s + t ≤ N) :
    ((avoid S T').card : ℝ) ≤ N.factorial * exp (rho N s t + E N) := by
  refine (card_avoid_le S T T' hT hT' hN hs ht h).trans (le_of_eq ?_)
  unfold rho E; congr 2; ring

/-- The rate for a type `(a, b, p, q)`. -/
noncomputable def R (n a b p q : ℕ) : ℝ :=
  5 * rho (5 * (n + 1) : ℕ) p q + rho (5 * (n + 1) : ℕ) (5 * a : ℕ) q +
    rho (5 * (n + 1) : ℕ) (5 * b : ℕ) p + rho (4 * (n + 1) : ℕ) a b +
    7 * E (5 * (n + 1)) + E (4 * (n + 1))

theorem card_Om (n : ℕ) : (Fintype.card (Om n) : ℝ) =
    ((5 * (n + 1)).factorial : ℝ) ^ 7 * (4 * (n + 1)).factorial := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rw [mul_comm (n + 1) 5, mul_comm (n + 1) 4]; push_cast; rfl

theorem card_B (n : ℕ) : Fintype.card (B n) = 5 * (n + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- The constraints on a type. -/
theorem rooms {ω : Om n} {c : Conf n} (hc : Good ω c) :
    cP c + cQ c ≤ 5 * (n + 1) ∧ 5 * cX c + cQ c ≤ 5 * (n + 1) ∧ 5 * cY c + cP c ≤ 5 * (n + 1) := by
  have h := (good_avoid hc).1
  have h0 := room_of_mem_avoid (h 0)
  have h5 := room_of_mem_avoid (h 5)
  have h6 := room_of_mem_avoid (h 6)
  rw [card_B] at h0 h5 h6
  have e5 : (src c 5).card = 5 * cX c := by
    change (SX c ×ˢ (univ : Finset (Fin 5))).card = _
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl
  have e6 : (src c 6).card = 5 * cY c := by
    change (SY c ×ˢ (univ : Finset (Fin 5))).card = _
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl
  rw [e5] at h5; rw [e6] at h6
  exact ⟨h0, h5, h6⟩

theorem cX_cY (c : Conf n) : cX c + cY c ≤ n + 1 := by
  have hd : Disjoint (SX c) (SY c) := by
    rw [disjoint_left]; intro i h h'
    simp only [SX, SY, mem_filter, mem_univ, true_and] at h h'
    exact lA_rA _ h h'
  have := card_le_univ (SX c ∪ SY c)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at this
  exact this

open Classical in
theorem card_omega_le (c : Conf n) (hex : ∃ ω, Good ω c) :
    ((univ.filter fun ω : Om n => Good ω c).card : ℝ) ≤
      Fintype.card (Om n) * exp (R n (cX c) (cY c) (cP c) (cQ c)) := by
  obtain ⟨ω₀, h₀⟩ := hex
  obtain ⟨r1, r2, r3⟩ := rooms h₀
  have r4 := cX_cY c
  have hsub : (univ.filter fun ω : Om n => Good ω c) ⊆
      Fintype.piFinset (fun k => avoid (src c k) (tgt c k)) ×ˢ avoid (LP c) (RP' c) := by
    intro ω hω
    have := good_avoid (mem_filter.1 hω).2
    rw [mem_product, Fintype.mem_piFinset]; exact this
  have h1 : ((univ.filter fun ω : Om n => Good ω c).card : ℝ) ≤
      (∏ k, ((avoid (src c k) (tgt c k)).card : ℝ)) * (avoid (LP c) (RP' c)).card := by
    have := card_le_card hsub
    rw [card_product, Fintype.card_piFinset] at this
    exact_mod_cast this
  refine h1.trans ?_
  set N := 5 * (n + 1) with hN
  set f : ℝ := (N.factorial : ℝ) with hf
  have hP : ∀ k : Fin 7, k.val < 5 → ((avoid (src c k) (tgt c k)).card : ℝ) ≤
      f * exp (rho N (cP c) (cQ c) + E N) := by
    intro k hk
    have e1 : src c k = SP c := by simp [src, hk]
    have e2 : tgt c k = SQ c := by simp [tgt, show k.val < 6 by omega]
    rw [e1, e2]
    exact card_avoid_rho subset_rfl (by omega) (card_B n) rfl rfl r1
  have h5 : ((avoid (src c 5) (tgt c 5)).card : ℝ) ≤
      f * exp (rho N (5 * cX c : ℕ) (cQ c) + E N) := by
    refine card_avoid_rho subset_rfl (by omega) (card_B n) ?_ rfl r2
    change (SX c ×ˢ (univ : Finset (Fin 5))).card = _
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl
  have h6 : ((avoid (src c 6) (tgt c 6)).card : ℝ) ≤
      f * exp (rho N (5 * cY c : ℕ) (cP c) + E N) := by
    refine card_avoid_rho subset_rfl (by omega) (card_B n) ?_ rfl r3
    change (SY c ×ˢ (univ : Finset (Fin 5))).card = _
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl
  have h7 : ((avoid (LP c) (RP' c)).card : ℝ) ≤
      ((4 * (n + 1)).factorial : ℝ) * exp (rho (4 * (n + 1) : ℕ) (cX c) (cY c) + E (4 * (n + 1))) := by
    refine card_avoid_rho (filter_subset _ _) (card_RP' c) ?_ (card_LP c) (card_RP c) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hprod : (∏ k, ((avoid (src c k) (tgt c k)).card : ℝ)) ≤
      f ^ 7 * exp (5 * (rho N (cP c) (cQ c) + E N) + (rho N (5 * cX c : ℕ) (cQ c) + E N)
        + (rho N (5 * cY c : ℕ) (cP c) + E N)) := by
    have h0 := hP 0 (by decide)
    have h1 := hP 1 (by decide)
    have h2 := hP 2 (by decide)
    have h3 := hP 3 (by decide)
    have h4 := hP 4 (by decide)
    rw [Fin.prod_univ_seven]
    calc _ ≤ (f * exp (rho N (cP c) (cQ c) + E N)) * (f * exp (rho N (cP c) (cQ c) + E N)) *
          (f * exp (rho N (cP c) (cQ c) + E N)) * (f * exp (rho N (cP c) (cQ c) + E N)) *
          (f * exp (rho N (cP c) (cQ c) + E N)) * (f * exp (rho N (5 * cX c : ℕ) (cQ c) + E N)) *
          (f * exp (rho N (5 * cY c : ℕ) (cP c) + E N)) := by gcongr
      _ = _ := by
          rw [exp_add (5 * (rho N (cP c) (cQ c) + E N) + _), exp_add (5 * _),
            show (5 : ℝ) * (rho N (cP c) (cQ c) + E N) = (5 : ℕ) * (rho N (cP c) (cQ c) + E N) by
              norm_num, exp_nat_mul]
          ring
  calc _ ≤ (f ^ 7 * exp (5 * (rho N (cP c) (cQ c) + E N) + (rho N (5 * cX c : ℕ) (cQ c) + E N)
        + (rho N (5 * cY c : ℕ) (cP c) + E N))) *
        (((4 * (n + 1)).factorial : ℝ) *
          exp (rho (4 * (n + 1) : ℕ) (cX c) (cY c) + E (4 * (n + 1)))) :=
        mul_le_mul hprod h7 (by positivity) (by positivity)
    _ = _ := by
        rw [card_Om, ← hf, mul_mul_mul_comm, ← exp_add]
        congr 2
        unfold R; rw [← hN]; ring

/-! ### Sum over balanced configurations -/

/-- The type of a configuration. -/
def ty (c : Conf n) : ℕ × ℕ × ℕ × ℕ := (cX c, cY c, cP c, cQ c)

open Classical in
/-- Balanced configurations which are independent for some choice. -/
noncomputable def Bal (n : ℕ) : Finset (Conf n) :=
  univ.filter fun c => height (toSet c) = 0 ∧ ∃ ω, Good ω c

theorem card_type (a b p q : ℕ) :
    ((Bal n).filter fun c => ty c = (a, b, p, q)).card ≤ (FA n a b).card * ((FB n p q).card * 32) := by
  classical
  have h : ((Bal n).filter fun c => ty c = (a, b, p, q)) ⊆
      FA n a b ×ˢ (FB n p q ×ˢ (univ : Finset (Finset (Fin 5)))) := by
    intro c hc
    simp only [Bal, ty, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hc
    obtain ⟨⟨-, ω, hω⟩, h1, h2, h3, h4⟩ := hc
    simp only [mem_product, FA, FB, mem_filter, mem_univ, true_and, and_true]
    exact ⟨⟨h1, h2, good_chain hω⟩, h3, h4⟩
  refine (card_le_card h).trans (le_of_eq ?_)
  rw [card_product, card_product, card_univ, Fintype.card_finset, Fintype.card_fin]
  norm_num

/-- The total logarithmic error. -/
noncomputable def Err (n : ℕ) : ℝ :=
  log 32 + log (n + 1) + 7 * E (5 * (n + 1)) + E (4 * (n + 1))

theorem combine {NA NB W u v r : ℝ} (_h0 : 0 ≤ NA) (h1 : 0 ≤ NB) (h2 : 0 ≤ W) (hA : NA ≤ exp u)
    (hB : NB ≤ exp v) : NA * (NB * 32) * (W * exp r) ≤ W * exp (u + v + log 32 + r) := by
  rw [exp_add, exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 32)]
  calc NA * (NB * 32) * (W * exp r) ≤ exp u * (exp v * 32) * (W * exp r) := by gcongr
    _ = _ := by ring

open Classical in
theorem sum_type_le (a b p q : ℕ) :
    (∑ c ∈ (Bal n).filter (fun c => ty c = (a, b, p, q)),
      ((univ.filter fun ω : Om n => Good ω c).card : ℝ)) ≤
    Fintype.card (Om n) * (4 ^ (6 * (n + 1)) *
      exp ((n + 1) * log (9993 / 10000) + Err n)) := by
  rcases ((Bal n).filter fun c => ty c = (a, b, p, q)).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · rw [h, sum_empty]; positivity
  -- constraints on the type
  have hc' := hc
  simp only [Bal, ty, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hc'
  obtain ⟨⟨h0, ω, hω⟩, h1, h2, h3, h4⟩ := hc'
  obtain ⟨r1, r2, r3⟩ := rooms hω
  have r4 : cX c + cY c < n + 1 := by
    refine lt_of_le_of_ne (cX_cY c) fun he => ?_
    have ho : ∀ i, occ (c.1 i) = true := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have hi' : i ∉ SX c ∪ SY c := by
        simp only [SX, SY, mem_union, mem_filter, mem_univ, true_and]
        simpa [occ] using hi
      have hd : Disjoint (SX c) (SY c) := by
        rw [disjoint_left]; intro i h h'
        simp only [SX, SY, mem_filter, mem_univ, true_and] at h h'
        exact lA_rA _ h h'
      have hlt := card_lt_univ_of_notMem hi'
      rw [card_union_of_disjoint hd, Fintype.card_fin] at hlt
      exact absurd he (ne_of_lt hlt)
    rcases occ_split hω ho with h | h
    · exact absurd h0 (height_left (ω := ω) h).ne'
    · exact absurd h0 (height_right (ω := ω) h).ne
  rw [height_toSet] at h0
  rw [h1, h2] at r4; rw [h3, h4] at r1; rw [h1, h4] at r2; rw [h2, h3] at r3
  rw [h1, h2, h3, h4] at h0
  -- each term
  have hterm : ∀ c ∈ (Bal n).filter (fun c => ty c = (a, b, p, q)),
      ((univ.filter fun ω : Om n => Good ω c).card : ℝ) ≤
        Fintype.card (Om n) * exp (R n a b p q) := by
    intro c hc
    simp only [Bal, ty, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hc
    obtain ⟨⟨-, hω⟩, h1, h2, h3, h4⟩ := hc
    have := card_omega_le c hω
    rwa [h1, h2, h3, h4] at this
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hA := card_FA_le n a b r4
  have hB := card_FB_le n p q r1
  have hcard : (((Bal n).filter fun c => ty c = (a, b, p, q)).card : ℝ) ≤
      (FA n a b).card * ((FB n p q).card * 32) := by exact_mod_cast card_type a b p q
  -- the rate
  have hm : (0 : ℝ) < n + 1 := by positivity
  set m : ℝ := n + 1 with hmdef
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a / m := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = b / m := ⟨_, rfl⟩
  obtain ⟨p', hp⟩ : ∃ p' : ℝ, p' = p / (5 * m) := ⟨_, rfl⟩
  obtain ⟨q', hq⟩ : ∃ q' : ℝ, q' = q / (5 * m) := ⟨_, rfl⟩
  have h5m : 0 < 5 * m := by positivity
  have ea : (a : ℝ) = m * x := by rw [hx]; field_simp
  have eb : (b : ℝ) = m * y := by rw [hy]; field_simp
  have ep : (p : ℝ) = 5 * m * p' := by rw [hp]; field_simp
  have eq : (q : ℝ) = 5 * m * q' := by rw [hq]; field_simp
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have p0 : 0 ≤ p' := by rw [hp]; positivity
  have q0 : 0 ≤ q' := by rw [hq]; positivity
  have s1 : x + y ≤ 1 := by
    have : (a : ℝ) + b ≤ m := by rw [hmdef]; exact_mod_cast r4.le
    rw [ea, eb] at this; exact le_of_mul_le_mul_left (by linarith) hm
  have s2 : p' + q' ≤ 1 := by
    have : (p : ℝ) + q ≤ 5 * m := by rw [hmdef]; exact_mod_cast r1
    rw [ep, eq] at this; exact le_of_mul_le_mul_left (by linarith) h5m
  have s3 : x + q' ≤ 1 := by
    have : 5 * (a : ℝ) + q ≤ 5 * m := by rw [hmdef]; exact_mod_cast r2
    rw [ea, eq] at this; exact le_of_mul_le_mul_left (by linarith) h5m
  have s4 : p' + y ≤ 1 := by
    have : 5 * (b : ℝ) + p ≤ 5 * m := by rw [hmdef]; exact_mod_cast r3
    rw [eb, ep] at this; exact le_of_mul_le_mul_left (by linarith) h5m
  have s5 : x - y + 5 * (p' - q') = 0 := by
    have : (a : ℝ) + p - (b + q) = 0 := by exact_mod_cast h0
    rw [ea, eb, ep, eq] at this
    have h : m * (x - y + 5 * (p' - q')) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left hm.ne'
  have hF := F_le x0 y0 p0 q0 s1 s2 s3 s4 s5
  have hid := rate_identity hm x y p' q'
  rw [← ea, ← eb, ← ep, ← eq] at hid
  have hR : R n a b p q = (5 * rho (5 * m) p q + rho (5 * m) (5 * a) q + rho (5 * m) (5 * b) p
      + rho (4 * m) a b) + 7 * E (5 * (n + 1)) + E (4 * (n + 1)) := by
    unfold R; push_cast; rw [← hmdef]
  have e4 : (4 : ℝ) ^ (6 * (n + 1)) = exp (6 * m * log 4) := by
    rw [show 6 * m * log 4 = ((6 * (n + 1) : ℕ) : ℝ) * log 4 by rw [hmdef]; push_cast; ring,
      exp_nat_mul, exp_log (by norm_num)]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    ((combine (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA hB).trans ?_)
  rw [e4, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [hR]
  have := mul_le_mul_of_nonneg_left hF hm.le
  unfold Err
  rw [← hmdef]
  linarith

/-- All possible types. -/
def tyBox (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  range (n + 2) ×ˢ (range (n + 2) ×ˢ (range (5 * (n + 1) + 1) ×ˢ range (5 * (n + 1) + 1)))

theorem ty_mem (c : Conf n) : ty c ∈ tyBox n := by
  have h1 : cX c ≤ n + 1 := by have := cX_cY c; omega
  have h2 : cY c ≤ n + 1 := by have := cX_cY c; omega
  have h3 : cP c ≤ 5 * (n + 1) := by rw [← card_B]; exact card_le_univ _
  have h4 : cQ c ≤ 5 * (n + 1) := by rw [← card_B]; exact card_le_univ _
  simp only [ty, tyBox, mem_product, mem_range]
  omega

open Classical in
theorem sum_Bal_le (n : ℕ) :
    (∑ c ∈ Bal n, ((univ.filter fun ω : Om n => Good ω c).card : ℝ)) ≤
      (tyBox n).card * (Fintype.card (Om n) * (4 ^ (6 * (n + 1)) *
        exp ((n + 1) * log (9993 / 10000) + Err n))) := by
  rw [← sum_fiberwise_of_maps_to (g := ty) (t := tyBox n) fun c _ => ty_mem c]
  refine (sum_le_card_nsmul _ _ _ fun t _ => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
  obtain ⟨a, b, p, q⟩ := t
  exact sum_type_le a b p q

/-! ### Large `n` -/

theorem error_small : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ((tyBox n).card : ℝ) * exp ((n + 1) * log (9993 / 10000) + Err n) < 1 := by
  set δ : ℝ := - log (9993 / 10000) with hδ
  have hδ0 : 0 < δ := by rw [hδ, neg_pos]; exact log_neg (by norm_num) (by norm_num)
  have h1 := isLittleO_log_id_atTop.bound (show (0 : ℝ) < δ / 1000 by positivity)
  rw [Filter.eventually_atTop] at h1
  obtain ⟨Y, hY⟩ := h1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max Y (4 * (log 32 + 16 + δ) / δ))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have b1 := (le_max_left _ _).trans_lt hn₀
  have b2 := (le_max_right _ _).trans_lt hn₀
  set z : ℝ := 5 * (n + 1) + 1 with hz
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hz1 : 1 ≤ z := by rw [hz]; linarith
  have hl : log z ≤ δ / 1000 * z := by
    have := hY z (by rw [hz]; linarith)
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hz1), id, abs_of_nonneg (by linarith)]
      at this
    exact this
  have hl0 : 0 ≤ log z := log_nonneg hz1
  have l1 : log ((n : ℝ) + 1) ≤ log z := log_le_log (by positivity) (by rw [hz]; linarith)
  have l2 : E (5 * (n + 1)) = 5 * log z + 2 := by unfold E; push_cast; rw [hz]
  have l3 : E (4 * (n + 1)) ≤ 5 * log z + 2 := by
    unfold E; push_cast
    have : log (4 * ((n : ℝ) + 1) + 1) ≤ log z := log_le_log (by positivity) (by rw [hz]; linarith)
    linarith
  have l4 : ((tyBox n).card : ℝ) ≤ exp (4 * log z) := by
    have : ((tyBox n).card : ℝ) ≤ z ^ 4 := by
      simp only [tyBox, card_product, card_range]; push_cast
      have a1 : (n : ℝ) + 2 ≤ z := by rw [hz]; linarith
      have hz0 : 0 ≤ z := by linarith
      calc ((n : ℝ) + 2) * ((n + 2) * ((5 * (n + 1) + 1) * (5 * (n + 1) + 1)))
          ≤ z * (z * (z * z)) := by gcongr
        _ = z ^ 4 := by ring
    refine this.trans (le_of_eq ?_)
    rw [show (4 : ℝ) * log z = ((4 : ℕ) : ℝ) * log z by norm_num, exp_nat_mul,
      exp_log (by linarith)]
  have b3 : 4 * (log 32 + 16 + δ) < δ * n := by
    rw [div_lt_iff₀ hδ0] at b2; nlinarith
  calc _ ≤ exp (4 * log z) * exp ((n + 1) * log (9993 / 10000) + Err n) := by gcongr
    _ = exp (4 * log z + ((n + 1) * log (9993 / 10000) + Err n)) := (exp_add _ _).symm
    _ < 1 := by
        rw [exp_lt_one_iff, show log (9993 / 10000) = -δ by rw [hδ, neg_neg]]
        unfold Err
        rw [l2]
        have l32 : 0 ≤ log (32 : ℝ) := log_nonneg (by norm_num)
        have : δ / 1000 * z = δ * n / 200 + 6 * δ / 1000 := by rw [hz]; ring
        nlinarith

open Classical in
/-- **First moment.** -/
theorem exists_omega : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ ω : Om n,
    (univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card < 4 ^ (6 * (n + 1)) := by
  obtain ⟨n₀, h⟩ := error_small
  refine ⟨n₀, fun n hn => ?_⟩
  by_contra hcon
  push Not at hcon
  have hpos : (0 : ℝ) < Fintype.card (Om n) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (Om n) : ℝ) * 4 ^ (6 * (n + 1)) ≤
      ∑ ω : Om n, ((univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card : ℝ) := by
    have := card_nsmul_le_sum (univ : Finset (Om n)) (fun ω =>
      ((univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card : ℝ))
      (4 ^ (6 * (n + 1))) (fun ω _ => by exact_mod_cast hcon ω)
    rwa [nsmul_eq_mul, card_univ] at this
  have h2 : ∑ ω : Om n, ((univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0).card : ℝ)
      = ∑ c ∈ Bal n, ((univ.filter fun ω : Om n => Good ω c).card : ℝ) := by
    have e1 : ∀ ω : Om n, (univ.filter fun c : Conf n => Good ω c ∧ height (toSet c) = 0) =
        (Bal n).filter fun c => Good ω c := by
      intro ω; ext c
      simp only [Bal, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨⟨h.2, ω, h.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Om n)))
      (t := Bal n) (fun ω c => Good ω c)
    simp only [bipartiteAbove, bipartiteBelow] at this
    simp only [e1]
    exact_mod_cast this
  have h3 := sum_Bal_le n
  have h4 := h n hn
  rw [h2] at h1
  have h5 := h1.trans h3
  have h6 : (0 : ℝ) < Fintype.card (Om n) * 4 ^ (6 * (n + 1)) := by positivity
  have h7 := mul_lt_mul_of_pos_left h4 h6
  rw [mul_one] at h7
  refine absurd h5 (not_le.2 (lt_of_eq_of_lt ?_ h7))
  ring

end IndepGray
