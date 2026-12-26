module

public import Spectrum.Steps
public import Groups.Greedy.Main

/-!
# Few partial transversals, from the random greedy procedure
-/

@[expose] public section

namespace Spectrum

open Finset Real Filter

/-- A graph of small degree is coloured greedily. -/
theorem greedy_colour {α : Type*} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj] (sym : ∀ x y, adj x y → adj y x)
    (D : ℕ) (T : Finset α) (deg : ∀ x ∈ T, (T.filter fun y => adj x y).card ≤ D) :
    ∃ col : α → Fin (D + 1), ∀ x ∈ T, ∀ y ∈ T, x ≠ y → adj x y → col x ≠ col y := by
  induction T using Finset.induction with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty x)⟩
  | insert v T hv ih =>
    obtain ⟨col, h⟩ := ih fun x hx => le_trans (card_le_card (filter_subset_filter _ (subset_insert v T)))
      (deg x (mem_insert_of_mem hx))
    have used : ((T.filter fun y => adj v y).image col).card < (univ : Finset (Fin (D + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (le_trans
        (card_le_card (filter_subset_filter _ (subset_insert v T))) (deg v (mem_insert_self v T))))
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card used
    have free : ∀ y ∈ T, adj v y → col y ≠ c := fun y hy a e =>
      hc (mem_image.2 ⟨y, mem_filter.2 ⟨hy, a⟩, e⟩)
    refine ⟨Function.update col v c, fun x hx y hy ne a => ?_⟩
    rcases mem_insert.1 hx with e | hx' <;> rcases mem_insert.1 hy with e' | hy'
    · exact absurd (e.trans e'.symm) ne
    · rw [e] at a ne ⊢
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact (free y hy' a).symm
    · rw [e'] at a ne ⊢
      rw [Function.update_self, Function.update_of_ne ne]
      exact free x hx' (sym _ _ a)
    · have nx : x ≠ v := fun e => hv (e ▸ hx')
      have ny : y ≠ v := fun e => hv (e ▸ hy')
      rw [Function.update_of_ne nx, Function.update_of_ne ny]
      exact h x hx' y hy' ne a

/-! ## The hypergraph of a Latin square -/

variable {N : ℕ} (J : Fin N → Fin N → Fin N) (L : IsLatin J)

/-- The resources: the cells, and each row, column and symbol together with a colour. -/
abbrev Rsc (N : ℕ) := (Fin N × Fin N) ⊕ (Fin 3 × Fin N × Fin N)

def inc (f : (Fin N × Fin N) × Fin N) : Fin 4 → Rsc N :=
  ![.inl f.1, .inr (0, f.1.1, f.2), .inr (1, f.1.2, f.2), .inr (2, J f.1.1 f.1.2, f.2)]

/-- The edges of one cell and colour. -/
def hyp : Groups.Hyp (Rsc N) ((Fin N × Fin N) × Fin N) where
  inc := inc J
  inj f i j h := by
    revert h
    fin_cases i <;> fin_cases j <;> simp [inc]
  lin := by
    rintro ⟨⟨x, y⟩, k⟩ ⟨⟨x', y'⟩, k'⟩ ne i i' j j' h1 h2
    by_contra ij
    apply ne
    have pos : ∀ (f f' : (Fin N × Fin N) × Fin N) (i i' : Fin 4), inc J f i = inc J f' i' → i = i' := by
      intro f f' i i' h
      fin_cases i <;> fin_cases i' <;> simp [inc] at h ⊢
    have a := pos _ _ _ _ h1
    have c := pos _ _ _ _ h2
    subst a c
    have key : x = x' ∧ y = y' ∧ k = k' := by
      fin_cases i <;> fin_cases j <;> simp [inc, Prod.ext_iff] at h1 h2 ij ⊢
      all_goals first
        | exact ⟨h1.1, h1.2, h2.2⟩
        | exact ⟨h2.1, h2.2, h1.2⟩
        | exact ⟨h1.1, h2.1, h1.2⟩
        | exact ⟨h2.1, h1.1, h1.2⟩
        | (skip)
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨rfl, L.1 _ h2.1, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨L.2 _ h2.1, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, L.1 _ h1.1, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨L.2 _ h1.1, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := key
    rfl

/-! ## The covering -/

theorem covering_mono {n m m' : ℕ} {J : Fin n → Fin n → Fin n} (h : Covering J m) (le : m ≤ m') : Covering J m' := by
  obtain ⟨col, hc⟩ := h
  exact ⟨fun p => Fin.castLE le (col p), fun p q ne e => hc p q ne (Fin.castLE_injective le e)⟩

/-- The line of kind `t` (row, column, symbol) through the cell `p`. -/
def coord (p : Fin N × Fin N) : Fin 3 → Fin N := ![p.1, p.2, J p.1 p.2]

include L in
theorem card_line (t : Fin 3) (z : Fin N) : (univ.filter fun p => coord J p t = z).card ≤ N := by
  have inj : ∀ (g : Fin N × Fin N → Fin N), Set.InjOn g (univ.filter fun p => coord J p t = z) →
      (univ.filter fun p => coord J p t = z).card ≤ N := by
    intro g h
    have := card_le_card_of_injOn g (t := univ) (fun _ _ => mem_univ _) h
    simpa using this
  fin_cases t
  · refine inj Prod.snd fun p hp q hq e => ?_
    have a : p.1 = z := (mem_filter.1 (mem_coe.1 hp)).2
    have b : q.1 = z := (mem_filter.1 (mem_coe.1 hq)).2
    exact Prod.ext (a.trans b.symm) e
  · refine inj Prod.fst fun p hp q hq e => ?_
    have a : p.2 = z := (mem_filter.1 (mem_coe.1 hp)).2
    have b : q.2 = z := (mem_filter.1 (mem_coe.1 hq)).2
    exact Prod.ext e (a.trans b.symm)
  · refine inj Prod.fst fun p hp q hq e => ?_
    have a : J p.1 p.2 = z := (mem_filter.1 (mem_coe.1 hp)).2
    have b : J q.1 q.2 = z := (mem_filter.1 (mem_coe.1 hq)).2
    have h : J p.1 p.2 = J p.1 q.2 := by rw [a, ← b, e]
    exact Prod.ext e (L.1 _ h)

/-- A matching of the hypergraph and the cells which it leaves give a covering. -/
theorem covering_of (Q : Finset ((Fin N × Fin N) × Fin N)) (mQ : (hyp J L).Matching Q) (M : ℕ)
    (left : ∀ (t : Fin 3) (z : Fin N),
      (univ.filter fun p : Fin N × Fin N => (¬∃ k, (p, k) ∈ Q) ∧ coord J p t = z).card ≤ M) :
    Covering J (N + (3 * M + 1)) := by
  classical
  set U := univ.filter fun p : Fin N × Fin N => ¬∃ k, (p, k) ∈ Q with hU
  set adj := fun p q : Fin N × Fin N => ∃ t, coord J p t = coord J q t with hadj
  have deg : ∀ p ∈ U, (U.filter fun q => adj p q).card ≤ 3 * M := by
    intro p _
    have sub : (U.filter fun q => adj p q) ⊆ univ.biUnion fun t : Fin 3 =>
        univ.filter fun q : Fin N × Fin N => (¬∃ k, (q, k) ∈ Q) ∧ coord J q t = coord J p t := by
      intro q hq
      obtain ⟨hq, t, e⟩ := mem_filter.1 hq
      exact mem_biUnion.2 ⟨t, mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2, e.symm⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun t _ => left t _).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨c, hc⟩ := greedy_colour adj (fun p q ⟨t, e⟩ => ⟨t, e.symm⟩) (3 * M) U deg
  have get : ∀ p, p ∉ U → ∃ k, (p, k) ∈ Q := fun p h => by
    by_contra k
    exact h (mem_filter.2 ⟨mem_univ _, k⟩)
  refine ⟨fun p => if h : p ∈ U then Fin.natAdd N (c p) else Fin.castAdd (3 * M + 1) (get p h).choose,
    fun p q ne e => ?_⟩
  have apart : ¬adj p q := by
    intro a
    dsimp only at e
    by_cases hp : p ∈ U <;> by_cases hq : q ∈ U
    · rw [dif_pos hp, dif_pos hq] at e
      exact hc p hp q hq ne a (Fin.natAdd_injective _ _ e)
    · rw [dif_pos hp, dif_neg hq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at e
      have := (get q hq).choose.isLt
      omega
    · rw [dif_neg hp, dif_pos hq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at e
      have := (get p hp).choose.isLt
      omega
    · rw [dif_neg hp, dif_neg hq] at e
      have k := Fin.castAdd_injective _ _ e
      have m1 := (get p hp).choose_spec
      have m2 := (get q hq).choose_spec
      rw [← k] at m2
      set κ := (get p hp).choose
      have ne' : (p, κ) ≠ (q, κ) := fun h => ne (congrArg Prod.fst h)
      obtain ⟨t, et⟩ := a
      have share : (hyp J L).inc (p, κ) t.succ = (hyp J L).inc (q, κ) t.succ := by
        change inc J (p, κ) t.succ = inc J (q, κ) t.succ
        fin_cases t
        · exact congrArg (fun z => (Sum.inr (0, z, κ) : Rsc N)) et
        · exact congrArg (fun z => (Sum.inr (1, z, κ) : Rsc N)) et
        · exact congrArg (fun z => (Sum.inr (2, z, κ) : Rsc N)) et
      exact mQ _ m1 _ m2 ne' _ _ share
  exact ⟨fun h => apart ⟨0, h⟩, fun h => apart ⟨1, h⟩, fun h => apart ⟨2, h⟩⟩

theorem fewTransversals : FewTransversals := by
  classical
  have small : Groups.Small (1 / 10 ^ 7) := ⟨by norm_num, le_rfl⟩
  obtain ⟨C, n₀, G⟩ := Groups.Grd.greedy _ small
  set δ : ℝ := 20 * (1 / 10 ^ 7) with hδ
  have δ0 : 0 < δ := by rw [hδ]; norm_num
  have ev : ∀ᶠ n : ℕ in atTop, log n ≤ (n : ℝ) ^ δ ∧ 5 / 2 ≤ (n : ℝ) ^ (5 / 10 ^ 7 : ℝ) ∧ 2 ≤ n := by
    have h1 : ∀ᶠ x : ℝ in atTop, log x ≤ x ^ δ := by
      filter_upwards [(isLittleO_log_rpow_atTop δ0).bound one_pos, eventually_ge_atTop 1] with x h x1
      rw [one_mul, norm_of_nonneg (log_nonneg x1), norm_of_nonneg (rpow_nonneg (by linarith) _)] at h
      exact h
    have h2 : ∀ᶠ x : ℝ in atTop, 5 / 2 ≤ x ^ (5 / 10 ^ 7 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
    exact (tendsto_natCast_atTop_atTop.eventually h1).and
      ((tendsto_natCast_atTop_atTop.eventually h2).and (eventually_ge_atTop 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ev
  refine ⟨max n₀ n₁, fun n hn J L => ?_⟩
  obtain ⟨lg, big, n2⟩ := hn₁ n (le_trans (le_max_right _ _) hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have bbv : Groups.bb (1 / 10 ^ 7) n = (n : ℝ) ^ (-δ) := by
    unfold Groups.bb Groups.tt
    rw [← rpow_natCast, ← rpow_mul n0.le]
    congr 1
    rw [hδ]; norm_num
  have θ0 : 0 ≤ Groups.bb (1 / 10 ^ 7) n := by rw [bbv]; exact rpow_nonneg n0.le _
  have θlog : Groups.bb (1 / 10 ^ 7) n * log n ≤ 1 := by
    rw [bbv, rpow_neg n0.le, inv_mul_le_iff₀ (rpow_pos_of_pos n0 _), mul_one]
    exact lg
  have cardV : (Fintype.card (Rsc n) : ℝ) = 4 * (n : ℝ) ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fin]
    push_cast; ring
  -- every resource lies in `n` edges
  have margin : ∀ u : Rsc n,
      (univ.filter fun f : (Fin n × Fin n) × Fin n => ∃ i, (hyp J L).inc f i = u).card = n := by
    intro u
    have key : ∀ (g : Fin n → (Fin n × Fin n) × Fin n), Function.Injective g →
        (∀ f, (∃ i, inc J f i = u) ↔ ∃ z, g z = f) →
        (univ.filter fun f : (Fin n × Fin n) × Fin n => ∃ i, (hyp J L).inc f i = u).card = n := by
      intro g gi h
      have e : (univ.filter fun f : (Fin n × Fin n) × Fin n => ∃ i, (hyp J L).inc f i = u) = univ.image g := by
        ext f
        simp only [mem_filter, mem_univ, true_and, mem_image]
        exact h f
      rw [e, card_image_of_injective _ gi, card_univ, Fintype.card_fin]
    have only : ∀ f, (∃ i, inc J f i = u) ↔ inc J f 0 = u ∨ inc J f 1 = u ∨ inc J f 2 = u ∨ inc J f 3 = u := by
      intro f
      constructor
      · rintro ⟨i, h⟩
        fin_cases i
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
    rcases u with p | ⟨t, z, k⟩
    · refine key (fun k => (p, k)) (fun a b h => (Prod.mk.inj h).2) fun f => ?_
      rw [only]
      simp only [inc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.inl.injEq,
        reduceCtorEq, or_false]
      exact ⟨fun h => ⟨f.2, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩
    have line : ∃ g : Fin n → Fin n × Fin n, Function.Injective g ∧ ∀ p, coord J p t = z ↔ ∃ w, g w = p := by
      fin_cases t
      · refine ⟨fun w => (z, w), fun a b h => (Prod.mk.inj h).2, fun p => ?_⟩
        exact ⟨fun h => ⟨p.2, Prod.ext (Eq.symm h) rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩
      · refine ⟨fun w => (w, z), fun a b h => (Prod.mk.inj h).1, fun p => ?_⟩
        exact ⟨fun h => ⟨p.1, Prod.ext rfl (Eq.symm h)⟩, fun ⟨_, h⟩ => h ▸ rfl⟩
      · have surj : ∀ x, ∃ y, J x y = z := fun x => (Finite.injective_iff_surjective.1 (L.1 x)) z
        choose g hg using surj
        refine ⟨fun x => (x, g x), fun a b h => (Prod.mk.inj h).1, fun p => ?_⟩
        refine ⟨fun h => ⟨p.1, Prod.ext rfl (L.1 p.1 ((hg p.1).trans (Eq.symm h)))⟩, ?_⟩
        rintro ⟨w, rfl⟩
        exact hg w
    obtain ⟨g, gi, hg⟩ := line
    refine key (fun w => (g w, k)) (fun a b h => gi (Prod.mk.inj h).1) fun f => ?_
    have pos : (∃ i, inc J f i = .inr (t, z, k)) ↔ coord J f.1 t = z ∧ f.2 = k := by
      rw [only]
      fin_cases t <;> simp [inc, coord]
    rw [pos, hg]
    constructor
    · rintro ⟨⟨w, h⟩, e⟩
      exact ⟨w, Prod.ext h e.symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w, rfl⟩, rfl⟩
  have X := G n (le_trans (le_max_left _ _) hn) (Rsc n) ((Fin n × Fin n) × Fin n) (Fin 3 × Fin n) (hyp J L)
    (fun _ => 1 / n) (Groups.bb (1 / 10 ^ 7) n)
    (fun s => (univ.filter fun p => coord J p s.1 = s.2).image Sum.inl) (fun _ => n) le_rfl θlog
    (by
      rw [cardV]
      have : 0 ≤ (n : ℝ) ^ 2 * Groups.bb (1 / 10 ^ 7) n := mul_nonneg (sq_nonneg _) θ0
      linarith)
    cardV.le
    (fun f => ⟨by positivity, div_le_div_of_nonneg_right (by linarith) n0.le⟩)
    (fun u => by
      rw [sum_const, margin u, nsmul_eq_mul, mul_one_div, div_self n0.ne', sub_self, abs_zero]
      exact rpow_nonneg n0.le _)
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h : 3 * n ≤ n ^ 3 := by
        have : 3 ≤ n ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left n2 2)
        calc 3 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right _ this
          _ = n ^ 3 := by ring
      exact_mod_cast h)
    (fun s => by
      refine ⟨?_, ?_, ?_⟩
      · exact_mod_cast card_image_le.trans (card_line J L s.1 s.2)
      · refine (rpow_le_rpow_of_exponent_le n1 (by norm_num : (7 / 10 : ℝ) ≤ 1)).trans ?_
        rw [rpow_one]
      · nlinarith)
  obtain ⟨𝓜, count, hQ⟩ := X
  have ne : 𝓜.Nonempty := by
    rw [← card_pos, ← @Nat.cast_pos ℝ]
    exact lt_of_lt_of_le (exp_pos _) count
  obtain ⟨Q, hQm⟩ := ne
  obtain ⟨mQ, _, _, cover⟩ := hQ Q hQm
  set M := ⌊Groups.bb (1 / 10 ^ 7) n * n / 2⌋₊ with hM
  have left : ∀ (t : Fin 3) (z : Fin n),
      (univ.filter fun p : Fin n × Fin n => (¬∃ k, (p, k) ∈ Q) ∧ coord J p t = z).card ≤ M := by
    intro t z
    refine Nat.le_floor ?_
    have h := cover (t, z) ((univ.filter fun p : Fin n × Fin n => (¬∃ k, (p, k) ∈ Q) ∧ coord J p t = z).image Sum.inl)
      (image_subset_image fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩) (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
        rintro ⟨⟨q, k⟩, hf, i, e⟩
        refine (mem_filter.1 hp).2.1 ⟨k, ?_⟩
        change inc J (q, k) i = Sum.inl p at e
        have : q = p := by
          fin_cases i <;> simp [inc] at e
          exact e
        rwa [this] at hf)
    rwa [card_image_of_injective _ Sum.inl_injective] at h
  refine covering_mono (covering_of J L Q mQ M left) (Nat.add_le_add_left (Nat.le_floor ?_) n)
  have Mle : (M : ℝ) ≤ Groups.bb (1 / 10 ^ 7) n * n / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg θ0 n0.le) (by norm_num))
  have e1 : Groups.bb (1 / 10 ^ 7) n * n = (n : ℝ) ^ (1 - δ) := by
    rw [bbv, sub_eq_neg_add, rpow_add n0, rpow_one]
  have e2 : (n : ℝ) ^ (1 - 15 / 10 ^ 7 : ℝ) = (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (5 / 10 ^ 7 : ℝ) := by
    rw [← rpow_add n0, hδ]
    norm_num
  have one : 1 ≤ (n : ℝ) ^ (1 - δ) := one_le_rpow n1 (by rw [hδ]; norm_num)
  have h := mul_le_mul_of_nonneg_left big (le_trans zero_le_one one)
  rw [e1] at Mle
  rw [e2]
  have arith : ∀ m x : ℝ, m ≤ x / 2 → 1 ≤ x → 3 * m + 1 ≤ x * (5 / 2) := fun m x a c => by linarith
  have h1 : 3 * (M : ℝ) + 1 ≤ (n : ℝ) ^ (1 - δ) * (5 / 2) := arith _ _ Mle one
  exact_mod_cast h1.trans h

end Spectrum
