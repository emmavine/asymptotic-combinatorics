module

public import Duplex.Initial.Fill

@[expose] public section

/-!
# The initial roles in the free cases

The keys are the evaluations of the exact phases. If no letter has many rare options, few cells are rare, and almost all centres have no
active star. Otherwise one such letter is a role, and all centres have at least two active stars.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Output K hL E η Q J h F₀ I} {b : Signature.Basis O.layers.last}
  {p q : Letter n}

/-- **Few rare cells**: almost all centres have no active star. -/
theorem exists_of_rare (H : Setting K E η Q J h) {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j)
    {A : Type} [AddCommGroup A] [Fintype A] {κ : Cell n → A} (hκ : Good O b κ) (hA : (Fintype.card A : ℝ) ≤ n ^ᵣ (1 + η))
    {Z : Finset (Cell n)} (hZ : ∀ e ∈ (roles O (allowed O g.c)).R, (roles O (allowed O g.c)).Rare κ (few n + 1) e → e ∈ Z)
    (hc : (#Z : ℝ) ≤ n ^ᵣ (1 - 3 * E.u)) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  classical
  have hη := H.margin
  have hl := H.large
  have h1 := (Exchange.ofLatin hL).card_touch_set Z
  refine exists_initial H ha hball hκ hA (Bad₀ := univ.filter fun f => ∃ e ∈ Z, ¬ Disjoint (latin L f) (latin L e)) ?_ fun f _ hf ho => ?_
  · refine le_trans (le_trans (le_of_eq ?_) h1) (hl.le_const_mul (by linarith [H.Q_large])
      (hl.le_mul hc hl.self.le (Nat.cast_nonneg _) le_rfl) (by positivity) (by expo E))
    exact congrArg Nat.cast (filter_card fun _ _ => Iff.rfl)
  · have h2 : (roles O (allowed O g.c)).active κ (few n + 1) f = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨v, hv, hr⟩ := Roles.mem_active.mp ht
      obtain ⟨hv1, hv2⟩ := Roles.mem_at.mp hv
      exact hf (mem_filter.mpr ⟨mem_univ _, _, hZ _ (ho.good t v hv1 hv2) hr,
        not_disjoint_iff.mpr ⟨_, (Exchange.ofLatin hL).lab_mem f t, tok_central hv2 f⟩⟩)
    rw [h2, card_empty]
    norm_num

/-! ## The keys without direction -/

theorem good_key {O : Output K hL E η Q J 0 F₀ I} {b : Signature.Basis O.layers.last} (H : Setting K E η Q J 0) (hp : p ∈ K.act)
    (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) : Good O b (key K p q (O.sel.X 0)) := fun P P' hS _ _ _ hk => by
  have h1 := sigs_eq (b := b) H X_last hp hq hpq hS hk
  rw [h1]
  refine ⟨rfl, fun j => ?_⟩
  rw [Prod.snd_zero, Pi.zero_apply, norm_zero]
  exact mul_nonneg (H.large.pos _).le (b.t_pos j).le

theorem finite_dual (H : Setting K E η Q J h) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) :
    Finite (Dual K p q) ∧ (Nat.card (Dual K p q) : ℝ) ≤ Nat.card (exactGroup L K.act K.H p q) := by
  have := (finite_exact H hp hq hpq).1
  exact ⟨inferInstance, by exact_mod_cast Signature.card_dual (A := exactGroup L K.act K.H p q)⟩

section Same
variable {W : Finset (Letter n)} {v : Letter n} {e e' : Cell n}

theorem osum_role {M : Type} [AddCommMonoid M] (he : e ∈ (roles O W).R) (F : Letter n → M) :
    osum L (O.sel.X 0) F e = ∑ w ∈ (latin L e).erase ((roles O W).ρ e), F w := by
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  rw [mem_filter, mem_erase]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (h ▸ (roles O W).role_X e he), h1⟩, fun ⟨h1, h2⟩ =>
    ⟨h2, fun h => h1 ((roles O W).only e he w h2 h)⟩⟩

/-- At one role, equal keys are equal charges. -/
theorem same_iff (H : Setting K E η Q J h) (hW : W ⊆ K.act) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1)
    (he : e ∈ (roles O W).R) (he' : e' ∈ (roles O W).R) (hv : (roles O W).ρ e = v) (hv' : (roles O W).ρ e' = v) :
    key K p q (O.sel.X 0) e = key K p q (O.sel.X 0) e' ↔ SameCharge K v e e' := by
  constructor
  · intro hk θ hθ
    obtain ⟨χ, ⟨h1, γ, h2, h3⟩, -⟩ := exists_normal hpq H.valid.dense.inside hp hq hθ
    have h4 := DFunLike.congr_fun hk ⟨χ, h1⟩
    rw [key_apply, key_apply, osum_role he, osum_role he', hv, hv'] at h4
    have h5 {a : Cell n} (ha : a ∈ (roles O W).R) (hva : (roles O W).ρ a = v) :
        ∑ w ∈ (latin L a).erase v, θ w = ∑ w ∈ (latin L a).erase v, χ w - γ v.1 := by
      have h6 : v ∈ latin L a := hva ▸ (roles O W).role_mem a ha
      have h7 := cell_split (fun w : Letter n => γ w.1) h6
      rw [cell_gauge h2] at h7
      have h8 : ∑ w ∈ (latin L a).erase v, γ w.1 = -γ v.1 := (neg_eq_of_add_eq_zero_right h7.symm).symm
      rw [sub_eq_add_neg, ← h8, ← sum_add_distrib]
      refine sum_congr rfl fun w hw => h3 w (hW ?_)
      obtain ⟨h9, h10⟩ := mem_erase.mp hw
      exact Roles.of_letter ha h10 fun hX => h9 (((roles O W).only a ha w h10 hX).trans hva)
    rw [h5 he hv, h5 he' hv']
    exact congrArg (· - γ v.1) h4
  · intro hs
    refine AddMonoidHom.ext fun χ => ?_
    rw [key_apply, key_apply, osum_role he, osum_role he', hv, hv']
    exact hs _ χ.2.2.2.2

end Same

theorem mem_rare {v : Letter n} {e : Cell n} : e ∈ Selection.rare K v ↔ e ∈ options K v ∧
    ∀ S : Finset (Cell n), (∀ e' ∈ S, e' ∈ options K v ∧ SameCharge K v e e') → (#S : ℝ) ≤ n ^ᵣ 0.40 := by
  classical
  refine mem_filter.trans (and_congr_right fun _ => ⟨fun h S hS => le_trans ?_ h, fun h => h _ fun e' he' => mem_filter.mp he'⟩)
  exact_mod_cast card_le_card fun e' he' => mem_filter.mpr (hS e' he')

theorem mem_options {v : Letter n} {e : Cell n} : e ∈ options K v ↔ v ∈ latin L e ∧ ∀ w ∈ latin L e, w ≠ v → w ∈ K.act := by
  simp [options]

theorem role_option {O : Output K hL E η Q J h F₀ I} {c : Letter n → ℝ} {e : Cell n} (he : e ∈ (roles O (allowed O c)).R) :
    e ∈ options K ((roles O (allowed O c)).ρ e) :=
  mem_options.mpr ⟨(roles O _).role_mem e he, fun w hw hne =>
    (mem_allowed.mp (Roles.of_letter he hw fun hX => hne ((roles O _).only e he w hw hX))).1⟩

theorem allowed_act {O : Output K hL E η Q J h F₀ I} {c : Letter n → ℝ} : allowed O c ⊆ K.act := fun _ hw => (mem_allowed.mp hw).1

/-- The options which are not allowed. -/
theorem card_lost (H : Setting K E η Q J h) (g : Exchange.Grid O.sel b.G) {v : Letter n} (hv : v ∈ O.sel.X 0) {S : Finset (Cell n)}
    (hS : ∀ e ∈ S, e ∈ options K v ∧ e ∉ (roles O (allowed O g.c)).R) : (#S : ℝ) ≤ n ^ᵣ 0.51 := by
  refine (Nat.cast_le.mpr (card_meet hL v (fun e he => (mem_options.mp (hS e he).1).1) fun e he => ?_)).trans (card_marked H g)
  obtain ⟨h1, h2⟩ := hS e he
  obtain ⟨h3, h4⟩ := mem_options.mp h1
  by_contra! hc
  refine h2 (Roles.mem_of.mpr ⟨v, hv, h3, fun w hw hne => ?_⟩)
  have h5 := not_marked (O := O) (h4 w hw hne) (hc w hw hne)
  exact ⟨h5, fun hX => (mem_allowed.mp h5).2.1 (X_marks hX)⟩

/-- **The free case without letter with many rare options.** -/
theorem initial_common {O : Output K hL E η Q J 0 F₀ I} {b : Signature.Basis O.layers.last} (H : Setting K E η Q J 0)
    (hr : ∀ v, (#(Selection.rare K v) : ℝ) ≤ n ^ᵣ (1 - 1000 * E.Δ)) {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  classical
  have hη := H.margin
  have hη0 := H.eta
  have hl := H.large
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair H
  obtain ⟨hfin, hcard⟩ := finite_dual H hp hq hpq
  have := Fintype.ofFinite (Dual K p q)
  set D := roles O (allowed O g.c)
  let κ := key K p q (O.sel.X 0)
  let lost (v : Letter n) : Finset (Cell n) := {e ∈ options K v | e ∉ D.R}
  let fallen (v : Letter n) : Finset (Cell n) := (lost v).biUnion fun e' =>
    {e ∈ D.R | D.ρ e = v ∧ D.Rare κ (few n + 1) e ∧ SameCharge K v e e'}
  refine exists_of_rare H ha hball (good_key H hp hq hpq) (κ := κ) ?_ (Z := (O.sel.X 0).biUnion fun v => Selection.rare K v ∪ fallen v)
    (fun e he hr => ?_) ?_
  · rw [← Nat.card_eq_fintype_card]
    exact hcard.trans (finite_exact H hp hq hpq).2
  · refine mem_biUnion.mpr ⟨D.ρ e, D.role_X e he, mem_union.mpr ?_⟩
    by_cases h1 : e ∈ Selection.rare K (D.ρ e)
    · exact .inl h1
    · right
      have h2 : ¬ ∀ S : Finset (Cell n), (∀ e' ∈ S, e' ∈ options K (D.ρ e) ∧ SameCharge K (D.ρ e) e e') → (#S : ℝ) ≤ n ^ᵣ 0.40 :=
        fun h2 => h1 (mem_rare.mpr ⟨role_option he, h2⟩)
      push Not at h2
      obtain ⟨S, h3, h4⟩ := h2
      have h5 : ∃ e' ∈ S, e' ∉ D.R := by
        by_contra! h5
        have h6 : S ⊆ D.cls κ (D.ρ e) (κ e) := fun e' he' => by
          have h7 : D.ρ e = D.ρ e' := D.only e' (h5 e' he') _ (mem_options.mp (h3 e' he').1).1 (D.role_X e he)
          exact Roles.mem_cls.mpr ⟨h5 e' he', h7.symm,
            ((same_iff H allowed_act hp hq hpq he (h5 e' he') rfl h7.symm).mpr (h3 e' he').2).symm⟩
        have h7 : #S < few n + 1 := (card_le_card h6).trans_lt hr
        have h8 : (#S : ℝ) ≤ few n := by exact_mod_cast Nat.lt_succ_iff.mp h7
        exact absurd (h8.trans (Nat.floor_le (hl.pos _).le)) (not_le.mpr h4)
      obtain ⟨e', h6, h7⟩ := h5
      exact mem_biUnion.mpr ⟨e', mem_filter.mpr ⟨(h3 e' h6).1, h7⟩, mem_filter.mpr ⟨he, rfl, hr, (h3 e' h6).2⟩⟩
  · have h1 : ∀ v ∈ O.sel.X 0, (#(Selection.rare K v ∪ fallen v) : ℝ) ≤ n ^ᵣ (1 - 999 * E.Δ) := fun v hv => by
      have h2 : #(fallen v) ≤ #(lost v) * (few n + 1) := card_biUnion_le_card_mul _ _ _ fun e' _ => by
        rcases ({e ∈ D.R | D.ρ e = v ∧ D.Rare κ (few n + 1) e ∧ SameCharge K v e e'} : Finset (Cell n)).eq_empty_or_nonempty with h0 | ⟨e, he⟩
        · rw [h0]; exact Nat.zero_le _
        obtain ⟨a1, a2, a3, a4⟩ := mem_filter.mp he
        refine le_trans (card_le_card (t := D.cls κ (D.ρ e) (κ e)) fun e₁ he₁ => ?_) (le_of_lt a3)
        obtain ⟨b1, b2, -, b4⟩ := mem_filter.mp he₁
        refine Roles.mem_cls.mpr ⟨b1, b2.trans a2.symm, (same_iff H allowed_act hp hq hpq b1 a1 b2 a2).mpr fun θ hθ => ?_⟩
        rw [b4 θ hθ, a4 θ hθ]
      have h3 : (#(lost v) : ℝ) ≤ n ^ᵣ 0.51 := card_lost H g hv fun e he => mem_filter.mp he
      have h4 : (#(fallen v) : ℝ) ≤ n ^ᵣ 0.92 := by
        refine le_trans (by exact_mod_cast h2) (hl.le_mul (a := 0.51) h3 (few_le H) (Nat.cast_nonneg _) ?_)
        expo E
      have h5 : (#(Selection.rare K v ∪ fallen v) : ℝ) ≤ #(Selection.rare K v) + #(fallen v) := by exact_mod_cast card_union_le _ _
      exact h5.trans (hl.le_add (hr v) h4 (by expo E) (by expo E))
    have h2 : (#((O.sel.X 0).biUnion fun v => Selection.rare K v ∪ fallen v) : ℝ) ≤
        ∑ v ∈ O.sel.X 0, (#(Selection.rare K v ∪ fallen v) : ℝ) := by exact_mod_cast card_biUnion_le
    exact h2.trans (hl.le_sum O.sel.card_X₀ h1 (by expo E))

/-- **The free case with a letter which has many rare options**: this letter is a role. -/
theorem initial_rare {v : Letter n} {O : Output K hL E η Q J 0 (pairs K v) {v}} {b : Signature.Basis O.layers.last}
    (H : Setting K E η Q J 0) {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair H
  obtain ⟨hfin, hcard⟩ := finite_dual H hp hq hpq
  have := Fintype.ofFinite (Dual K p q)
  refine exists_initial H ha hball (good_key H hp hq hpq) ?_ (Bad₀ := ∅) (by simpa using (H.large.pos _).le) fun f hf _ ho => ?_
  · rw [← Nat.card_eq_fintype_card]
    exact hcard.trans (finite_exact H hp hq hpq).2
  set D := roles O (allowed O g.c)
  have hv : v ∈ O.sel.X 0 := O.imposed (mem_singleton_self v)
  have h1 : ∀ t, t ≠ v.1 → t ∈ D.active (key K p q (O.sel.X 0)) (few n + 1) f := fun t ht => by
    have h2 : (Exchange.ofLatin hL).ty v ≠ t := ht.symm
    have h3 : tok (Exchange.ofLatin hL) f t v ∈ D.R := ho.good t v hv h2
    obtain ⟨e, he, hx⟩ := (mem_pairs.mp (O.centres hf)).2.2 _ ((Exchange.ofLatin hL).lab_mem f t) ht
    obtain ⟨h4, h5⟩ := mem_rare.mp he
    have h6 : e = tok (Exchange.ofLatin hL) f t v := (Exchange.ofLatin hL).eq_join (mem_options.mp h4).1 hx (ty_lab_ne h2 f)
    have h7 : D.ρ (tok (Exchange.ofLatin hL) f t v) = v := ho.role hv h2
    refine Roles.mem_active.mpr ⟨v, Roles.mem_at.mpr ⟨hv, h2⟩, ?_⟩
    refine Nat.lt_succ_of_le (Nat.le_floor (h5 _ fun e' he' => ?_))
    obtain ⟨a1, a2, a3⟩ := Roles.mem_cls.mp he'
    have h8 : D.ρ e' = v := a2.trans h7
    refine ⟨h8 ▸ role_option a1, ?_⟩
    rw [h6]
    exact (same_iff H allowed_act hp hq hpq h3 a1 h7 h8).mp a3.symm
  have key : ∀ (i : Fin 3) (S : Finset (Fin 3)), (∀ t, t ≠ i → t ∈ S) → #S ≠ 1 := by decide
  exact key v.1 _ h1

end

end Duplex.Initial
