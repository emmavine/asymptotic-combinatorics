module

public import HamBip.Zero.Ends

/-!
# The number of the Hamiltonian pairs which contain given arcs

`count`: if `E` has no cycle, and `d₁, d₂ ≥ 1` columns and symbols have no arc out, then `(d₁ - v) (d₁ - 1)! (d₂ - 1)!` Hamiltonian
pairs contain `E`; `v` is the number of the paths from a symbol to a column.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Equiv
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

variable {n : ℕ} {E : Finset (Fin (n + n) × Fin (n + n))}

/-- The pair of matchings contains the arcs of `E`. -/
def Cont (E : Finset (Fin (n + n) × Fin (n + n))) (q : Pr n) : Prop :=
  (∀ c s, (lft c, rgt s) ∈ E → q.1 c = s) ∧ ∀ s c, (rgt s, lft c) ∈ E → q.2 c = s

/-- The number of the Hamiltonian pairs which contain `E`. -/
def Nh (E : Finset (Fin (n + n) × Fin (n + n))) : ℕ := ((hp n).filter fun q => Cont E q).card

theorem all_mem (hb : Bi E) {q : Pr n} (hq : q ∈ hp n) (hc : Cont E q) {R : Finset (Fin (n + n))} (hR : Closed E R) (hne : R.Nonempty) :
    ∀ v, v ∈ R := by
  have ham : IsHam q.1 q.2 := (mem_filter.1 hq).2
  have s1 : ∀ c, lft c ∈ R → rgt (q.1 c) ∈ R := by
    intro c h
    obtain ⟨w, hw, he⟩ := hR _ h
    rcases hb _ he with ⟨c', s, e⟩ | ⟨s, c', e⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e2] at hw he
      rw [hc.1 _ _ he]; exact hw
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
  have s2 : ∀ s, rgt s ∈ R → lft (q.2.symm s) ∈ R := by
    intro s h
    obtain ⟨w, hw, he⟩ := hR _ h
    rcases hb _ he with ⟨c', s', e⟩ | ⟨s', c', e⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e2] at hw he
      rw [← hc.2 _ _ he, q.2.symm_apply_apply]; exact hw
  obtain ⟨c₀, h0⟩ : ∃ c, lft c ∈ R := by
    obtain ⟨v, hv⟩ := hne
    rcases side v with ⟨c, rfl⟩ | ⟨s, rfl⟩
    exacts [⟨c, hv⟩, ⟨_, s2 s hv⟩]
  have pow : ∀ i : ℕ, lft (((q.1⁻¹ * q.2)⁻¹ ^ i) c₀) ∈ R := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      have e : (q.1⁻¹ * q.2)⁻¹ = q.2⁻¹ * q.1 := by group
      rw [e] at ih ⊢
      exact s2 _ (s1 _ ih)
  have left : ∀ c, lft c ∈ R := by
    intro c
    obtain ⟨i, hi⟩ := (Perm.sameCycle_inv.2 (ham c₀ c)).exists_nat_pow_eq
    rw [← hi]; exact pow i
  intro v
  rcases side v with ⟨c, rfl⟩ | ⟨s, rfl⟩
  · exact left c
  · have := s1 _ (left (q.1.symm s))
    rwa [q.1.apply_symm_apply] at this

/-- No Hamiltonian pair contains a cycle which is not complete. -/
theorem Nh_zero (hb : Bi E) {R : Finset (Fin (n + n))} (hR : Closed E R) (hne : R.Nonempty) (hv : ∃ v, ∀ w, (v, w) ∉ E) : Nh E = 0 := by
  unfold Nh
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q hq hc
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, _, hw⟩ := hR v (all_mem hb hq hc hR hne v)
  exact hv w hw

/-! ## One more arc -/

theorem Nh_rec1 (hb : Bi E) {c : Fin n} (hc : c ∈ o1 E) : Nh E = ∑ s ∈ i1 E, Nh (insert (lft c, rgt s) E) := by
  have hc := mem_o1.1 hc
  have maps : ∀ q ∈ (hp n).filter (fun q => Cont E q), q.1 c ∈ i1 E := by
    intro q hq
    refine mem_i1.2 fun v hv => ?_
    rcases hb _ hv with ⟨c', s, e⟩ | ⟨s, c', e⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have h1 := (mem_filter.1 hq).2.1 c' _ (by rw [← e1]; exact hv)
      rw [e1, q.1.injective h1] at hv
      exact hc _ hv
    · exact lft_ne_rgt _ _ (Prod.mk.inj e).2.symm
  unfold Nh
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun s _ => congrArg card ?_
  ext q
  rw [mem_filter, mem_filter, mem_filter, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨fun a b hab => ?_, fun a b hab => ?_⟩, fun h => ⟨⟨fun a b hab => h.1 a b (mem_insert_of_mem hab),
    fun a b hab => h.2 a b (mem_insert_of_mem hab)⟩, h.1 c s (mem_insert_self _ _)⟩⟩
  · rcases mem_insert.1 hab with e | e
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [lft_inj e1, rgt_inj e2]; exact h2
    · exact h1.1 a b e
  · rcases mem_insert.1 hab with e | e
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · exact h1.2 a b e

theorem Nh_rec2 (hb : Bi E) {s : Fin n} (hs : s ∈ o2 E) : Nh E = ∑ c ∈ i2 E, Nh (insert (rgt s, lft c) E) := by
  have hs := mem_o2.1 hs
  have maps : ∀ q ∈ (hp n).filter (fun q => Cont E q), q.2.symm s ∈ i2 E := by
    intro q hq
    refine mem_i2.2 fun v hv => ?_
    rcases hb _ hv with ⟨c', s', e⟩ | ⟨s', c', e⟩
    · exact lft_ne_rgt _ _ (Prod.mk.inj e).2
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have h1 := (mem_filter.1 hq).2.2 s' _ (by rw [← e1]; exact hv)
      rw [q.2.apply_symm_apply] at h1
      rw [e1, ← h1] at hv
      exact hs _ hv
  unfold Nh
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun c _ => congrArg card ?_
  ext q
  rw [mem_filter, mem_filter, mem_filter, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨fun a b hab => ?_, fun a b hab => ?_⟩, fun h => ⟨⟨fun a b hab => h.1 a b (mem_insert_of_mem hab),
    fun a b hab => h.2 a b (mem_insert_of_mem hab)⟩, by rw [← h.2 s c (mem_insert_self _ _), q.2.symm_apply_apply]⟩⟩
  · rcases mem_insert.1 hab with e | e
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
    · exact h1.1 a b e
  · rcases mem_insert.1 hab with e | e
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [rgt_inj e1, lft_inj e2, ← h2, q.2.apply_symm_apply]
    · exact h1.2 a b e

theorem Bi.ins1 (hb : Bi E) (c s : Fin n) : Bi (insert (lft c, rgt s) E) := fun q hq => by
  rcases mem_insert.1 hq with rfl | hq
  exacts [.inl ⟨c, s, rfl⟩, hb q hq]
theorem Bi.ins2 (hb : Bi E) (s c : Fin n) : Bi (insert (rgt s, lft c) E) := fun q hq => by
  rcases mem_insert.1 hq with rfl | hq
  exacts [.inr ⟨s, c, rfl⟩, hb q hq]

section free
variable (c s : Fin n)

theorem o1_ins1 : o1 (insert (lft c, rgt s) E) = (o1 E).erase c := by
  ext x; rw [mem_o1, mem_erase, mem_o1]
  constructor
  · intro h; exact ⟨fun e => h (rgt s) (mem_insert.2 (.inl (by rw [e]))), fun w hw => h w (mem_insert_of_mem hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases mem_insert.1 hw with e | e
    exacts [h1 (lft_inj (Prod.mk.inj e).1), h2 w e]
theorem i1_ins1 : i1 (insert (lft c, rgt s) E) = (i1 E).erase s := by
  ext x; rw [mem_i1, mem_erase, mem_i1]
  constructor
  · intro h; exact ⟨fun e => h (lft c) (mem_insert.2 (.inl (by rw [e]))), fun w hw => h w (mem_insert_of_mem hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases mem_insert.1 hw with e | e
    exacts [h1 (rgt_inj (Prod.mk.inj e).2), h2 w e]
theorem o2_ins1 : o2 (insert (lft c, rgt s) E) = o2 E := by
  ext x; rw [mem_o2, mem_o2]
  refine forall_congr' fun w => not_congr ⟨fun h => ?_, fun h => mem_insert_of_mem h⟩
  rcases mem_insert.1 h with e | e
  exacts [absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _), e]
theorem o1_ins2 : o1 (insert (rgt s, lft c) E) = o1 E := by
  ext x; rw [mem_o1, mem_o1]
  refine forall_congr' fun w => not_congr ⟨fun h => ?_, fun h => mem_insert_of_mem h⟩
  rcases mem_insert.1 h with e | e
  exacts [absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _), e]
theorem o2_ins2 : o2 (insert (rgt s, lft c) E) = (o2 E).erase s := by
  ext x; rw [mem_o2, mem_erase, mem_o2]
  constructor
  · intro h; exact ⟨fun e => h (lft c) (mem_insert.2 (.inl (by rw [e]))), fun w hw => h w (mem_insert_of_mem hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases mem_insert.1 hw with e | e
    exacts [h1 (rgt_inj (Prod.mk.inj e).1), h2 w e]

end free

/-! ## The complete cycle -/

/-- All the vertices have an arc out, and there is one cycle only. -/
theorem Nh_full (hb : Bi E) (p : PInj E) (hd : ∀ v, ∃ w, (v, w) ∈ E) (hR : ∀ R, Closed E R → R.Nonempty → ∀ v, v ∈ R) : Nh E = 1 := by
  have a1 : ∀ c, ∃ s, (lft c, rgt s) ∈ E := fun c => by
    obtain ⟨w, hw⟩ := hd (lft c)
    rcases hb _ hw with ⟨c', s, e⟩ | ⟨s, c', e⟩
    · exact ⟨s, by rw [← (Prod.mk.inj e).2]; exact hw⟩
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
  have a2 : ∀ s, ∃ c, (rgt s, lft c) ∈ E := fun s => by
    obtain ⟨w, hw⟩ := hd (rgt s)
    rcases hb _ hw with ⟨c', s', e⟩ | ⟨s', c', e⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · exact ⟨c', by rw [← (Prod.mk.inj e).2]; exact hw⟩
  choose f hf using a1
  choose g hg using a2
  have fi : Function.Injective f := fun c d h => lft_inj (Prod.mk.inj (p.2.2 (mem_coe.2 (hf c)) (mem_coe.2 (hf d)) (by rw [h]))).1
  have gi : Function.Injective g := fun c d h => rgt_inj (Prod.mk.inj (p.2.2 (mem_coe.2 (hg c)) (mem_coe.2 (hg d)) (by rw [h]))).1
  let q₁ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
  let q₂ : Perm (Fin n) := (Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)).symm
  have h1 : ∀ c, q₁ c = f c := fun c => rfl
  have h2 : ∀ s, q₂.symm s = g s := fun s => rfl
  have cont : Cont E (q₁, q₂) := by
    refine ⟨fun c s h => ?_, fun s c h => ?_⟩
    · exact rgt_inj (Prod.mk.inj (p.2.1 (mem_coe.2 (hf c)) (mem_coe.2 h) rfl)).2
    · have : g s = c := lft_inj (Prod.mk.inj (p.2.1 (mem_coe.2 (hg s)) (mem_coe.2 h) rfl)).2
      change q₂ c = s
      rw [← this, ← h2, q₂.apply_symm_apply]
  have ham : (q₁, q₂) ∈ hp n := by
    refine mem_filter.2 ⟨mem_univ _, fun c d => ?_⟩
    have key := hR (univ.filter fun v => (∃ x, v = lft x ∧ (q₁⁻¹ * q₂).SameCycle c x) ∨ ∃ x, v = rgt (q₁ x) ∧ (q₁⁻¹ * q₂).SameCycle c x) (by
      intro v hv
      rcases (mem_filter.1 hv).2 with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
      · exact ⟨rgt (f x), mem_filter.2 ⟨mem_univ _, .inr ⟨x, rfl, hx⟩⟩, hf x⟩
      · refine ⟨lft (g (q₁ x)), mem_filter.2 ⟨mem_univ _, .inl ⟨_, rfl, ?_⟩⟩, hg _⟩
        rw [← Perm.sameCycle_apply_right]
        have : (q₁⁻¹ * q₂) (g (q₁ x)) = x := by
          rw [← h2, Perm.mul_apply, q₂.apply_symm_apply]; exact q₁.symm_apply_apply x
        rw [this]; exact hx) ⟨lft c, mem_filter.2 ⟨mem_univ _, .inl ⟨c, rfl, Perm.SameCycle.refl _ _⟩⟩⟩ (lft d)
    rcases (mem_filter.1 key).2 with ⟨x, e, hx⟩ | ⟨x, e, _⟩
    · rw [lft_inj e]; exact hx
    · exact absurd e (lft_ne_rgt _ _)
  unfold Nh
  rw [card_eq_one]
  refine ⟨(q₁, q₂), eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ham, cont⟩, fun q hq => ?_⟩⟩
  have hq := (mem_filter.1 hq).2
  refine Prod.ext (Equiv.ext fun c => hq.1 _ _ (hf c)) (Equiv.ext fun c => ?_)
  have := hq.2 _ _ (hg (q₂ c))
  rwa [← h2, q₂.symm_apply_apply] at this

/-! ## The first colour is complete -/

theorem fact_pred {k : ℕ} : k * (k - 1).factorial * 1 = if k = 0 then 0 else k.factorial := by
  split_ifs with h
  · rw [h]; simp
  · rw [mul_one, Nat.mul_factorial_pred h]

theorem count0 : ∀ (k : ℕ) (E : Finset (Fin (n + n) × Fin (n + n))), E ∈ acArcs → Bi E → o1 E = ∅ → (o2 E).card = k + 1 → Nh E = k.factorial := by
  intro k
  induction k with
  | zero =>
    intro E hE hb h1 h2
    obtain ⟨p, cl⟩ := mem_acArcs.1 hE
    obtain ⟨s, hs⟩ := card_eq_one.1 h2
    have so : s ∈ o2 E := by rw [hs]; exact mem_singleton_self s
    have ci : (i2 E).card = 1 := by have := card_o2 hb p; have := card_i2 hb p; omega
    obtain ⟨c, hc⟩ := card_eq_one.1 ci
    have co : c ∈ i2 E := by rw [hc]; exact mem_singleton_self c
    rw [Nh_rec2 hb so, hc, sum_singleton]
    set F := insert (rgt s, lft c) E with hF
    have pF : PInj F := by
      refine ⟨fun q hq => ?_, ?_, ?_⟩
      · rcases mem_insert.1 hq with rfl | hq
        exacts [(lft_ne_rgt _ _).symm, p.1 q hq]
      · rw [hF, coe_insert]
        refine (Set.injOn_insert fun h => mem_o2.1 so _ (mem_coe.1 h)).2 ⟨p.2.1, ?_⟩
        rintro ⟨q, hq, e⟩
        exact mem_o2.1 so q.2 (by rw [show rgt s = q.1 from e.symm]; exact mem_coe.1 hq)
      · rw [hF, coe_insert]
        refine (Set.injOn_insert fun h => mem_o2.1 so _ (mem_coe.1 h)).2 ⟨p.2.2, ?_⟩
        rintro ⟨q, hq, e⟩
        exact mem_i2.1 co q.1 (by rw [show lft c = q.2 from e.symm]; exact mem_coe.1 hq)
    have dF : ∀ v, ∃ w, (v, w) ∈ F := by
      intro v
      by_contra q
      push Not at q
      rcases side v with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · have : d ∈ o1 E := mem_o1.2 fun w hw => q w (mem_insert_of_mem hw)
        rw [h1] at this; exact notMem_empty _ this
      · have : d ∈ o2 E := mem_o2.2 fun w hw => q w (mem_insert_of_mem hw)
        rw [hs, mem_singleton] at this
        exact q (lft c) (by rw [this]; exact mem_insert_self _ _)
    refine Nh_full (hb.ins2 s c) pF dF fun R hR hne v => ?_
    have small : ∀ R', Closed F R' → rgt s ∉ R' → R' = ∅ := by
      intro R' h' hs'
      refine cl R' fun v hv => ?_
      obtain ⟨w, hw, he⟩ := h' v hv
      rcases mem_insert.1 he with e | e
      · exact absurd (by rw [← (Prod.mk.inj e).1]; exact hv) hs'
      · exact ⟨w, hw, e⟩
    have hsR : rgt s ∈ R := by
      by_contra q
      exact hne.ne_empty (small R hR q)
    have cU : Closed F univ := fun v _ => by obtain ⟨w, hw⟩ := dF v; exact ⟨w, mem_univ _, hw⟩
    have := small _ (cU.sdiff pF hR) fun q => (mem_sdiff.1 q).2 hsR
    by_contra q
    have h3 : v ∈ univ \ R := mem_sdiff.2 ⟨mem_univ _, q⟩
    rw [this] at h3; exact notMem_empty _ h3
  | succ k ih =>
    intro E hE hb h1 h2
    have p := (mem_acArcs.1 hE).1
    have he := en_spec hE
    have ci : (i2 E).card = k + 2 := by have := card_o2 hb p; have := card_i2 hb p; omega
    have sc0 : sc E = ∅ := by
      have : (i1 E).card = 0 := by have := card_o1 hb p; have := card_i1 hb p; rw [h1, card_empty] at *; omega
      have h3 := card_le_card (filter_subset (fun s => ∃ c, en E (rgt s) = lft c) (i1 E))
      exact card_eq_zero.1 (by unfold sc; omega)
    -- the ends of the paths from the columns
    have csc : (cs E).card = k + 2 := by have := balance hE hb; rw [h1, sc0, card_empty, h2] at this; omega
    have csa : cs E = i2 E := eq_of_subset_of_card_le (filter_subset _ _) (by rw [csc, ci])
    have ends : ∀ c ∈ i2 E, ∃ s, en E (lft c) = rgt s := fun c hc => by rw [← csa] at hc; exact (mem_filter.1 hc).2
    obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < (o2 E).card)
    -- the bad start
    obtain ⟨c₀, h0, e0⟩ : ∃ c ∈ i2 E, en E (lft c) = rgt s := by
      by_contra q
      push Not at q
      have h3 : ((i2 E).image fun c => en E (lft c)) ⊆ ((o2 E).erase s).image rgt := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
        obtain ⟨s', hs'⟩ := ends c hc
        rw [hs']
        refine mem_image_of_mem _ (mem_erase.2 ⟨fun e => q c hc (by rw [hs', e]), mem_o2.2 fun w => ?_⟩)
        rw [← hs']; exact he.out _ _
      have h4 := card_le_card h3
      rw [card_image_of_injOn fun c hc d hd e => lft_inj (he.inj _ _ (mem_i2.1 hc) (mem_i2.1 hd) e), card_image_of_injective _ fun _ _ => rgt_inj,
        card_erase_of_mem hs] at h4
      omega
    rw [Nh_rec2 hb hs, ← add_sum_erase _ _ h0]
    have bad : Nh (insert (rgt s, lft c₀) E) = 0 := by
      refine Nh_zero (hb.ins2 s c₀) (closed_bad he e0) ⟨lft c₀, mem_filter.2 ⟨mem_univ _, e0⟩⟩ ?_
      obtain ⟨s', hs'⟩ := card_pos.1 (by rw [card_erase_of_mem hs, h2]; omega : 0 < ((o2 E).erase s).card)
      rw [← o2_ins2 c₀ s] at hs'
      exact ⟨rgt s', mem_o2.1 hs'⟩
    rw [bad, zero_add, sum_congr rfl fun c hc => ?_, sum_const, card_erase_of_mem h0, ci, smul_eq_mul]
    · exact (Nat.factorial_succ k).symm
    · obtain ⟨c1, c2⟩ := mem_erase.1 hc
      have good := (good_iff hE he (mem_o2.1 hs) (mem_i2.1 c2)).2 fun e =>
        c1 (lft_inj (he.inj _ _ (mem_i2.1 c2) (mem_i2.1 h0) (e.trans e0.symm)))
      exact ih _ good (hb.ins2 s c) (by rw [o1_ins2]; exact h1) (by rw [o2_ins2, card_erase_of_mem hs, h2]; rfl)

/-! ## The two colours -/

theorem count_aux : ∀ (d : ℕ) (E : Finset (Fin (n + n) × Fin (n + n))), E ∈ acArcs → Bi E → (o1 E).card = d + 1 → 1 ≤ (o2 E).card →
    Nh E = (d + 1 - (sc E).card) * d.factorial * ((o2 E).card - 1).factorial := by
  intro d
  induction d with
  | zero =>
    intro E hE hb h1 h2
    have p := (mem_acArcs.1 hE).1
    have he := en_spec hE
    obtain ⟨c, hc⟩ := card_eq_one.1 h1
    have co : c ∈ o1 E := by rw [hc]; exact mem_singleton_self c
    have ci : (i1 E).card = 1 := by have := card_o1 hb p; have := card_i1 hb p; omega
    obtain ⟨s, hs⟩ := card_eq_one.1 ci
    have si : s ∈ i1 E := by rw [hs]; exact mem_singleton_self s
    rw [Nh_rec1 hb co, hs, sum_singleton]
    by_cases q : en E (rgt s) = lft c
    · have h3 : sc E = {s} := by
        unfold sc; rw [hs, filter_singleton, if_pos ⟨c, q⟩]
      rw [h3, card_singleton, Nh_zero (hb.ins1 c s) (closed_bad he q) ⟨rgt s, mem_filter.2 ⟨mem_univ _, q⟩⟩]
      · simp
      · obtain ⟨s', hs'⟩ := card_pos.1 h2
        rw [← o2_ins1 c s] at hs'
        exact ⟨rgt s', mem_o2.1 hs'⟩
    · have h3 : sc E = ∅ := by
        unfold sc; rw [hs, filter_singleton, if_neg]
        rintro ⟨c', hc'⟩
        have : c' ∈ o1 E := mem_o1.2 fun w => by rw [← hc']; exact he.out _ _
        rw [hc, mem_singleton] at this
        exact q (by rw [hc', this])
      have good := (good_iff hE he (mem_o1.1 co) (mem_i1.1 si)).2 q
      rw [h3, card_empty, count0 ((o2 E).card - 1) _ good (hb.ins1 c s) (by rw [o1_ins1, hc]; simp) (by rw [o2_ins1]; omega)]
      simp
  | succ d ih =>
    intro E hE hb h1 h2
    have p := (mem_acArcs.1 hE).1
    have he := en_spec hE
    have ci : (i1 E).card = d + 2 := by have := card_o1 hb p; have := card_i1 hb p; omega
    -- one good arc
    have one : ∀ c ∈ o1 E, ∀ s ∈ i1 E, en E (rgt s) ≠ lft c → Nh (insert (lft c, rgt s) E) =
        (d + 1 - (sc (insert (lft c, rgt s) E)).card) * d.factorial * ((o2 E).card - 1).factorial := by
      intro c hc s hs hg
      have good := (good_iff hE he (mem_o1.1 hc) (mem_i1.1 hs)).2 hg
      rw [ih _ good (hb.ins1 c s) (by rw [o1_ins1, card_erase_of_mem hc, h1]; rfl) (by rw [o2_ins1]; exact h2), o2_ins1]
    have scI : ∀ c ∈ o1 E, ∀ s ∈ i1 E, en E (rgt s) ≠ lft c → ∀ x, x ∈ sc (insert (lft c, rgt s) E) ↔
        (x ≠ s ∧ x ∈ i1 E) ∧ ∃ y, (if en E (rgt x) = lft c then en E (rgt s) else en E (rgt x)) = lft y := by
      intro c hc s hs hg x
      unfold sc
      rw [mem_filter, i1_ins1, mem_erase, en_insert hE (mem_o1.1 hc) (mem_i1.1 hs) hg]
    rcases (sc E).eq_empty_or_nonempty with h0 | ⟨s₀, h0⟩
    · -- no path from a symbol to a column
      obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < (o1 E).card)
      have no : ∀ s ∈ i1 E, ∀ y, en E (rgt s) ≠ lft y := fun s hs y e => by
        have : s ∈ sc E := mem_filter.2 ⟨hs, y, e⟩
        rw [h0] at this; exact notMem_empty _ this
      rw [Nh_rec1 hb hc, sum_congr (g := fun _ => (d + 1) * d.factorial * ((o2 E).card - 1).factorial) rfl fun s hs => ?_,
        sum_const, ci, smul_eq_mul, h0, card_empty]
      · exact show _ = _ by rw [Nat.sub_zero, Nat.factorial_succ]; ring
      · rw [one c hc s hs (no s hs c)]
        have : sc (insert (lft c, rgt s) E) = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          obtain ⟨⟨_, x2⟩, y, hy⟩ := (scI c hc s hs (no s hs c) x).1 hx
          rw [if_neg (no x x2 c)] at hy
          exact no x x2 y hy
        rw [this, card_empty, Nat.sub_zero]
    · -- the end of such a path
      obtain ⟨i0, c, e0⟩ := mem_filter.1 h0
      have hc : c ∈ o1 E := mem_o1.2 fun w => by rw [← e0]; exact he.out _ _
      have ne : ∀ s ∈ i1 E, s ≠ s₀ → en E (rgt s) ≠ lft c := fun s hs h e =>
        h (rgt_inj (he.inj _ _ (mem_i1.1 hs) (mem_i1.1 i0) (e.trans e0.symm)))
      rw [Nh_rec1 hb hc, ← add_sum_erase _ _ i0]
      have bad : Nh (insert (lft c, rgt s₀) E) = 0 := by
        refine Nh_zero (hb.ins1 c s₀) (closed_bad he e0) ⟨rgt s₀, mem_filter.2 ⟨mem_univ _, e0⟩⟩ ?_
        obtain ⟨s', hs'⟩ := card_pos.1 h2
        rw [← o2_ins1 c s₀] at hs'
        exact ⟨rgt s', mem_o2.1 hs'⟩
      have v1 : 1 ≤ (sc E).card := card_pos.2 ⟨s₀, h0⟩
      rw [bad, zero_add, sum_congr (g := fun _ => (d + 1 - ((sc E).card - 1)) * d.factorial * ((o2 E).card - 1).factorial) rfl fun s hs => ?_,
        sum_const, card_erase_of_mem i0, ci, smul_eq_mul]
      · exact show _ = (d + 1 + 1 - (sc E).card) * (d + 1).factorial * ((o2 E).card - 1).factorial by
          rw [Nat.factorial_succ]
          have : d + 1 - ((sc E).card - 1) = d + 1 + 1 - (sc E).card := by omega
          rw [← this, show d + 2 - 1 = d + 1 from rfl]; ring
      · obtain ⟨s1, s2⟩ := mem_erase.1 hs
        rw [one c hc s s2 (ne s s2 s1)]
        have : (sc (insert (lft c, rgt s) E)).card = (sc E).card - 1 := by
          by_cases q : ∃ y, en E (rgt s) = lft y
          · have e1 : sc (insert (lft c, rgt s) E) = (sc E).erase s := by
              ext x
              rw [scI c hc s s2 (ne s s2 s1), mem_erase]
              unfold sc
              rw [mem_filter, and_assoc]
              refine and_congr_right fun _ => and_congr_right fun x2 => ?_
              by_cases hx : en E (rgt x) = lft c
              · rw [if_pos hx]; exact ⟨fun _ => ⟨c, hx⟩, fun _ => q⟩
              · rw [if_neg hx]
            have hsc : s ∈ sc E := mem_filter.2 ⟨s2, q⟩
            rw [e1, card_erase_of_mem hsc]
          · have e1 : sc (insert (lft c, rgt s) E) = (sc E).erase s₀ := by
              ext x
              rw [scI c hc s s2 (ne s s2 s1), mem_erase]
              unfold sc
              rw [mem_filter]
              constructor
              · rintro ⟨⟨x1, x2⟩, y, hy⟩
                by_cases hx : en E (rgt x) = lft c
                · rw [if_pos hx] at hy; exact absurd ⟨y, hy⟩ q
                · rw [if_neg hx] at hy
                  exact ⟨fun e => hx (by rw [e]; exact e0), x2, y, hy⟩
              · rintro ⟨x1, x2, y, hy⟩
                refine ⟨⟨fun e => q ⟨y, by rw [← e]; exact hy⟩, x2⟩, y, ?_⟩
                rw [if_neg (ne x x2 x1)]; exact hy
            rw [e1, card_erase_of_mem h0]
        rw [this]

/-- **The number of the Hamiltonian pairs which contain `E`.** -/
theorem count (hE : E ∈ acArcs) (hb : Bi E) (h1 : 1 ≤ (o1 E).card) (h2 : 1 ≤ (o2 E).card) :
    Nh E = ((o1 E).card - (sc E).card) * ((o1 E).card - 1).factorial * ((o2 E).card - 1).factorial := by
  have := count_aux ((o1 E).card - 1) E hE hb (by omega) h2
  rwa [Nat.sub_add_cancel h1] at this

end

end HamBip.Zero
