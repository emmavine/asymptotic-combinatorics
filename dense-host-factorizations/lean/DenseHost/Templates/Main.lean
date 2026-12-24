module

public import DenseHost.Steps
public import OneFactorizations.Cumulants.Templates

@[expose] public section

/-!
# Lemma 4.2: `Ptaylor = N * Q_N (1/j, h)` with bounded coefficients not depending on `j`
-/

namespace DenseHost.Templates

open Finset Filter MvPolynomial SimpleGraph OneFactorizations OneFactorizations.Cumulants
open OneFactorizations.Sequential (inj Ptaylor)
open scoped Classical Topology

noncomputable section

/-! ## Bounded polynomials in `1/j` and the normalised motif counts -/

abbrev Var (L : ℕ) := Option (Motif L)

abbrev Fam := ∀ n : ℕ, ℕ → SimpleGraph (Fin (2 * n)) → ℝ

def pt (L n j : ℕ) (H : SimpleGraph (Fin (2 * n))) : Var L → ℝ
  | none => 1 / (j : ℝ)
  | some F => Tm F.1.2 j H / (2 * n : ℕ)

def BP (L : ℕ) (f : Fam) : Prop :=
  ∃ (S : Finset (Var L →₀ ℕ)) (C : ℝ) (p : ℕ → MvPolynomial (Var L) ℝ), ∀ᶠ n in atTop,
    (p n).support ⊆ S ∧ (∀ s, |(p n).coeff s| ≤ C) ∧
      ∀ j, 1 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j, f n j H = eval (pt L n j H) (p n)

variable {L : ℕ}

lemma bp_const (c : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, |c n| ≤ C) : BP L fun n _ _ => c n := by
  refine ⟨{0}, max C 0, fun n => MvPolynomial.C (c n), ?_⟩
  filter_upwards [h] with n hn
  refine ⟨?_, fun s => ?_, fun j _ _ H _ => (eval_C _).symm⟩
  · intro s hs
    rw [mem_support_iff, MvPolynomial.coeff_C] at hs
    rw [mem_singleton]
    by_contra h
    exact hs (if_neg (Ne.symm h))
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hn.trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _

lemma bp_X (v : Var L) : BP L fun n j H => pt L n j H v := by
  refine ⟨{Finsupp.single v 1}, 1, fun _ => X v, Eventually.of_forall fun n => ?_⟩
  refine ⟨(support_X ..).subset, fun s => ?_, fun j _ _ H _ => (eval_X _).symm⟩
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

lemma bp_add {f g : Fam} (hf : BP L f) (hg : BP L g) : BP L fun n j H => f n j H + g n j H := by
  obtain ⟨S, C, p, hp⟩ := hf
  obtain ⟨S', C', q, hq⟩ := hg
  refine ⟨S ∪ S', C + C', fun n => p n + q n, ?_⟩
  filter_upwards [hp, hq] with n h1 h2
  refine ⟨support_add.trans (union_subset_union h1.1 h2.1), fun s => ?_, fun j a b H c => ?_⟩
  · rw [MvPolynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (h1.2.1 s) (h2.2.1 s))
  · rw [map_add, h1.2.2 j a b H c, h2.2.2 j a b H c]

lemma bp_mul {f g : Fam} (hf : BP L f) (hg : BP L g) : BP L fun n j H => f n j H * g n j H := by
  obtain ⟨S, C, p, hp⟩ := hf
  obtain ⟨S', C', q, hq⟩ := hg
  set T := (S ×ˢ S').image fun x => x.1 + x.2 with hT
  set m : ℕ := T.sup fun s => (antidiagonal s).card with hm
  refine ⟨T, m * (max C 0 * max C' 0), fun n => p n * q n, ?_⟩
  filter_upwards [hp, hq] with n h1 h2
  have supp : (p n * q n).support ⊆ T := by
    intro s hs
    have := support_mul (p n) (q n) hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
    exact mem_image.2 ⟨(a, b), mem_product.2 ⟨h1.1 ha, h2.1 hb⟩, rfl⟩
  refine ⟨supp, fun s => ?_, fun j a b H c => ?_⟩
  · by_cases hs : s ∈ T
    swap
    · rw [notMem_support_iff.1 fun h => hs (supp h), abs_zero]
      positivity
    rw [MvPolynomial.coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ x ∈ antidiagonal s, |(p n).coeff x.1 * (q n).coeff x.2| ≤ max C 0 * max C' 0 := by
      intro x _
      rw [abs_mul]
      exact mul_le_mul ((h1.2.1 _).trans (le_max_left _ _)) ((h2.2.1 _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    refine (sum_le_sum h).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    exact_mod_cast le_sup (f := fun s => (antidiagonal s).card) hs
  · rw [map_mul, h1.2.2 j a b H c, h2.2.2 j a b H c]

lemma bp_congr {f g : Fam} (hf : BP L f)
    (h : ∀ᶠ n in atTop, ∀ j, 1 ≤ j → j ≤ dg n → ∀ H ∈ regs (2 * n) j, g n j H = f n j H) : BP L g := by
  obtain ⟨S, C, p, hp⟩ := hf
  refine ⟨S, C, p, ?_⟩
  filter_upwards [hp, h] with n h1 h2
  exact ⟨h1.1, h1.2.1, fun j a b H c => (h2 j a b H c).trans (h1.2.2 j a b H c)⟩

lemma bp_sum {ι : Type*} (s : Finset ι) {f : ι → Fam} (h : ∀ i ∈ s, BP L (f i)) :
    BP L fun n j H => ∑ i ∈ s, f i n j H := by
  induction s using Finset.induction with
  | empty => simpa using bp_const (L := L) (fun _ => 0) 0 (Eventually.of_forall fun _ => by simp)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact bp_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma bp_pow {f : Fam} (hf : BP L f) (k : ℕ) : BP L fun n j H => f n j H ^ k := by
  induction k with
  | zero => simpa using bp_const (L := L) (fun _ => 1) 1 (Eventually.of_forall fun _ => by simp)
  | succ k ih => simp only [pow_succ]; exact bp_mul ih hf

/-- Multiplication by `(1/j)^a (1/N)^b`. -/
lemma bp_scale {f : Fam} (hf : BP L f) (a b : ℕ) :
    BP L fun n j H => (1 / (j : ℝ)) ^ a * (1 / ((2 * n : ℕ) : ℝ)) ^ b * f n j H := by
  refine bp_mul (bp_mul (bp_pow (bp_X none) a) (bp_const (fun n => (1 / ((2 * n : ℕ) : ℝ)) ^ b) 1 ?_)) hf
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact h)

/-! ## Counts of an arbitrary graph -/

/-- The normalised count. -/
def nc {v : ℕ} (F : SimpleGraph (Fin v)) : Fam := fun n j H =>
  inj F H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F)

/-- A term of smaller size, expressed through its normalised count. -/
lemma lower {v w : ℕ} {F : SimpleGraph (Fin v)} {K : SimpleGraph (Fin w)} (he : K.edgeFinset.card ≤ F.edgeFinset.card)
    (hc : chiG K ≤ chiG F) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (H : SimpleGraph (Fin (2 * n))) :
    inj K H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F) =
      (1 / (j : ℝ)) ^ (F.edgeFinset.card - K.edgeFinset.card) *
        (1 / ((2 * n : ℕ) : ℝ)) ^ (chiG F - chiG K) * nc K n j H := by
  have j0 : (j : ℝ) ≠ 0 := by positivity
  have N0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold nc
  have e1 : (j : ℝ) ^ F.edgeFinset.card = (j : ℝ) ^ (F.edgeFinset.card - K.edgeFinset.card) *
      (j : ℝ) ^ K.edgeFinset.card := by rw [← pow_add]; congr 1; omega
  have e2 : ((2 * n : ℕ) : ℝ) ^ chiG F = ((2 * n : ℕ) : ℝ) ^ (chiG F - chiG K) *
      ((2 * n : ℕ) : ℝ) ^ chiG K := by rw [← pow_add]; congr 1; omega
  rw [e1, e2, one_div_pow, one_div_pow]
  field_simp

/-- The count of a forest. -/
lemma homc_forest_pow : ∀ (m : ℕ) (V : Type) [Fintype V] (F : SimpleGraph V),
    Fintype.card V = m → F.IsAcyclic → ∃ a b : ℕ, a ≤ chiG F ∧ b ≤ F.edgeFinset.card ∧
      ∀ (N j : ℕ), ∀ G ∈ regs N j, homc F G = N ^ a * j ^ b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ F hm hF
    by_cases he : ∃ a b, F.Adj a b
    swap
    · refine ⟨Fintype.card V, 0, ?_, Nat.zero_le _, fun N j G _ => ?_⟩
      · unfold chiG
        rw [← Nat.card_eq_fintype_card]
        have key : ∀ x y : V, F.Reachable x y → x = y := by
          intro x y h
          rw [reachable_iff_reflTransGen] at h
          induction h with
          | refl => rfl
          | tail _ hbc _ => exact absurd ⟨_, _, hbc⟩ he
        exact Nat.card_le_card_of_injective F.connectedComponentMk fun x y h =>
          key x y (ConnectedComponent.exact h)
      · unfold homc
        rw [filter_true_of_mem fun x _ a b hab => absurd ⟨a, b, hab⟩ he, card_univ, Fintype.card_fun,
          Fintype.card_fin, pow_zero, mul_one]
    obtain ⟨w, u, hwu, huniq⟩ := exists_leaf F hF he
    set F' : SimpleGraph {a : V // a ≠ w} := F.comap Subtype.val with hF'
    have hcard : Fintype.card {a : V // a ≠ w} < m := by
      rw [← hm]
      exact Fintype.card_subtype_lt (x := w) (fun h => h rfl)
    obtain ⟨a', b', ha, hb, hh⟩ := ih _ hcard _ F' rfl
      (hF.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective)
    have huw : u ≠ w := hwu.ne'
    refine ⟨a', b' + 1, ha.trans ?_, ?_, fun N j G hG => ?_⟩
    · set g : V → {a : V // a ≠ w} := fun x => if h : x = w then ⟨u, huw⟩ else ⟨x, h⟩ with hg
      have step : ∀ x y, F.Adj x y → F'.Reachable (g x) (g y) := by
        intro x y hxy
        by_cases hx : x = w
        · have hy : y = u := huniq y (hx ▸ hxy)
          have e : g x = g y := by
            simp only [hg, dif_pos hx]
            rw [dif_neg (hy ▸ huw)]
            exact Subtype.ext hy.symm
          rw [e]
        by_cases hy : y = w
        · have hx' : x = u := huniq x (hy ▸ hxy.symm)
          have e : g x = g y := by
            simp only [hg, dif_pos hy, dif_neg hx]
            exact Subtype.ext hx'
          rw [e]
        refine Adj.reachable ?_
        simp only [hg, dif_neg hx, dif_neg hy]
        exact hxy
      have reach : ∀ x y, F.Reachable x y → F'.Reachable (g x) (g y) := by
        intro x y h
        rw [reachable_iff_reflTransGen] at h
        induction h with
        | refl => exact Reachable.refl _
        | tail _ hbc ih' => exact ih'.trans (step _ _ hbc)
      have hex : ∀ c : F'.ConnectedComponent, ∃ x, F'.connectedComponentMk x = c := by
        intro c
        induction c using ConnectedComponent.ind with
        | _ x => exact ⟨x, rfl⟩
      choose r hr using hex
      refine Nat.card_le_card_of_injective (fun c => F.connectedComponentMk (r c).1) fun c d h => ?_
      have h1 := reach _ _ (ConnectedComponent.exact h)
      have e : ∀ x : {a : V // a ≠ w}, g x.1 = x := fun x => by simp only [hg, dif_neg x.2]
      rw [e, e] at h1
      rw [← hr c, ← hr d]
      exact ConnectedComponent.sound h1
    · have h1 : F'.edgeFinset.card < F.edgeFinset.card := by
        have sub : F'.edgeFinset.image (Sym2.map Subtype.val) ⊆ F.edgeFinset.erase s(w, u) := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
          induction y using Sym2.ind with
          | _ p q =>
            rw [mem_edgeFinset, mem_edgeSet] at hy
            rw [Sym2.map_mk, mem_erase, mem_edgeFinset, mem_edgeSet]
            refine ⟨fun h => ?_, hy⟩
            rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
            exacts [p.2 h1, q.2 h2]
        have h2 := card_le_card sub
        rw [card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h2
        refine h2.trans_lt (card_erase_lt_of_mem ?_)
        rw [mem_edgeFinset, mem_edgeSet]; exact hwu
      refine Nat.succ_le_of_lt (lt_of_le_of_lt hb ?_)
      convert h1
    set P := univ.filter fun x : {a : V // a ≠ w} → Fin N =>
      ∀ a b, F'.Adj a b → G.Adj (x a) (x b) with hP
    have hfib : homc F G = (P.sigma fun x => univ.filter (G.Adj (x ⟨u, huw⟩))).card := by
      unfold homc
      refine card_bij' (fun x _ => ⟨fun a => x a.1, x w⟩)
        (fun p _ a => if h : a = w then p.2 else p.1 ⟨a, h⟩) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := (mem_filter.1 hx).2
        refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun a b hab => h1 _ _ hab⟩,
          mem_filter.2 ⟨mem_univ _, h1 _ _ hwu.symm⟩⟩
      · rintro ⟨x, y⟩ hp
        obtain ⟨h1, h2⟩ := mem_sigma.1 hp
        have h1' := (mem_filter.1 h1).2
        have h2' := (mem_filter.1 h2).2
        refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩
        by_cases ha : a = w
        · subst ha
          have hb : b = u := huniq b hab
          subst hb
          simp only [dif_pos, dif_neg huw]
          exact h2'.symm
        by_cases hb : b = w
        · subst hb
          have ha' : a = u := huniq a hab.symm
          subst ha'
          simp only [dif_pos, dif_neg huw]
          exact h2'
        simp only [dif_neg ha, dif_neg hb]
        exact h1' ⟨a, ha⟩ ⟨b, hb⟩ hab
      · intro x _
        funext a
        by_cases ha : a = w
        · subst ha; simp
        · simp [ha]
      · rintro ⟨x, y⟩ _
        have e1 : (fun a : {a : V // a ≠ w} => if h : a.1 = w then y else x ⟨a.1, h⟩) = x := by
          funext a
          rw [dif_neg a.2]
        simp only [dif_pos, e1]
    rw [hfib, card_sigma]
    have hdeg : ∀ x ∈ P, (univ.filter (G.Adj (x ⟨u, huw⟩))).card = j :=
      fun x _ => by
        have h := (mem_filter.1 hG).2 (x ⟨u, huw⟩)
        convert h
    rw [sum_congr rfl hdeg, sum_const, smul_eq_mul]
    have h' := hh N j G hG
    unfold homc at h'
    have e : P.card = N ^ a' * j ^ b' := by rw [hP]; convert h'
    rw [e, pow_succ, mul_assoc]

/-- The product of the counts of two graphs, as a sum over the identifications. -/
lemma inj_mul {v va vb N : ℕ} (F : SimpleGraph (Fin v)) (Fa : SimpleGraph (Fin va)) (Fb : SimpleGraph (Fin vb))
    (e : Fin va ⊕ Fin vb ≃ Fin v)
    (hF : ∀ x y, F.Adj x y ↔ (∃ a a', Fa.Adj a a' ∧ x = e (.inl a) ∧ y = e (.inl a')) ∨
      (∃ b b', Fb.Adj b b' ∧ x = e (.inr b) ∧ y = e (.inr b')))
    (G : SimpleGraph (Fin N)) :
    inj Fa G * inj Fb G = ∑ R : Setoid (Fin v),
      if (Function.Injective fun a => qm R (e (.inl a))) ∧ (Function.Injective fun b => qm R (e (.inr b)))
      then inj (quot F R) G else 0 := by
  set good : (Fin v → Fin N) → Prop := fun x => (Function.Injective fun a => x (e (.inl a))) ∧
    (Function.Injective fun b => x (e (.inr b))) ∧ ∀ p q, F.Adj p q → G.Adj (x p) (x q) with hgood
  have lhs : inj Fa G * inj Fb G = ∑ x : Fin v → Fin N, if good x then (1 : ℝ) else 0 := by
    rw [sum_boole]
    unfold inj
    rw [← Nat.cast_mul, ← card_product]
    congr 1
    have ha : ∀ φ : Fin va ↪ Fin N, Fa.map φ ≤ G → ∀ a a', Fa.Adj a a' → G.Adj (φ a) (φ a') :=
      fun φ h a a' haa => h (by rw [map_adj]; exact ⟨a, a', haa, rfl, rfl⟩)
    have hb : ∀ φ : Fin vb ↪ Fin N, Fb.map φ ≤ G → ∀ b b', Fb.Adj b b' → G.Adj (φ b) (φ b') :=
      fun φ h b b' hbb => h (by rw [map_adj]; exact ⟨b, b', hbb, rfl, rfl⟩)
    refine card_bij (fun φ _ x => Sum.elim φ.1 φ.2 (e.symm x)) (fun φ hφ => ?_) (fun φ _ ψ _ h => ?_)
      (fun x hx => ?_)
    · rw [mem_product, mem_filter, mem_filter] at hφ
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [hgood, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      refine ⟨φ.1.injective, φ.2.injective, fun p q hpq => ?_⟩
      rcases (hF p q).1 hpq with ⟨a, a', haa, rfl, rfl⟩ | ⟨b, b', hbb, rfl, rfl⟩
      · simp only [e.symm_apply_apply, Sum.elim_inl]; exact ha _ hφ.1.2 _ _ haa
      · simp only [e.symm_apply_apply, Sum.elim_inr]; exact hb _ hφ.2.2 _ _ hbb
    · have h1 : ∀ z, Sum.elim φ.1 φ.2 z = Sum.elim ψ.1 ψ.2 z := fun z => by
        simpa using congrFun h (e z)
      exact Prod.ext (Function.Embedding.ext fun a => h1 (.inl a)) (Function.Embedding.ext fun b => h1 (.inr b))
    · have hx' := (mem_filter.1 hx).2
      simp only [hgood] at hx'
      refine ⟨(⟨fun a => x (e (.inl a)), hx'.1⟩, ⟨fun b => x (e (.inr b)), hx'.2.1⟩), ?_, ?_⟩
      · refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        · intro p q hpq
          rw [map_adj] at hpq
          obtain ⟨a, a', haa, rfl, rfl⟩ := hpq
          exact hx'.2.2 _ _ ((hF _ _).2 (Or.inl ⟨a, a', haa, rfl, rfl⟩))
        · intro p q hpq
          rw [map_adj] at hpq
          obtain ⟨b, b', hbb, rfl, rfl⟩ := hpq
          exact hx'.2.2 _ _ ((hF _ _).2 (Or.inr ⟨b, b', hbb, rfl, rfl⟩))
      · funext z
        dsimp only
        conv_rhs => rw [← e.apply_symm_apply z]
        rcases e.symm z with a | b <;> rfl
  rw [lhs, sum_maps_eq]
  refine sum_congr rfl fun R _ => ?_
  split_ifs with h
  · have loop : ∀ p q, F.Adj p q → qm R p ≠ qm R q := by
      intro p q hpq hq
      rcases (hF p q).1 hpq with ⟨a, a', haa, rfl, rfl⟩ | ⟨b, b', hbb, rfl, rfl⟩
      · exact haa.ne (h.1 hq)
      · exact hbb.ne (h.2 hq)
    unfold inj
    rw [← sum_boole]
    refine sum_congr rfl fun φ _ => if_congr ?_ rfl rfl
    have i1 : (Function.Injective fun a => (φ ∘ qm R) (e (.inl a))) := φ.injective.comp h.1
    have i2 : (Function.Injective fun b => (φ ∘ qm R) (e (.inr b))) := φ.injective.comp h.2
    simp only [hgood, i1, i2, true_and]
    constructor
    · intro hh x y hxy
      rw [map_adj] at hxy
      obtain ⟨c, d, hcd, rfl, rfl⟩ := hxy
      rcases hcd.2 with ⟨p, q, hpq, rfl, rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩
      · exact hh p q hpq
      · exact (hh p q hpq).symm
    · intro hh p q hpq
      refine hh ?_
      rw [map_adj]
      exact ⟨qm R p, qm R q, ⟨loop p q hpq, Or.inl ⟨p, q, hpq, rfl, rfl⟩⟩, rfl, rfl⟩
  · refine sum_eq_zero fun φ _ => if_neg fun hg => h ?_
    simp only [hgood] at hg
    exact ⟨fun a a' hq => hg.1 (by simp only [Function.comp_apply, hq]),
      fun b b' hq => hg.2.1 (by simp only [Function.comp_apply, hq])⟩

lemma prod_scale (x y J N : ℝ) (a b c d e f : ℕ) (hJ : J ≠ 0) (hN : N ≠ 0) (h1 : a + b ≤ c) (h2 : d + e ≤ f) :
    (1 / J) ^ (c - (a + b)) * (1 / N) ^ (f - (d + e)) * (x / (J ^ a * N ^ d) * (y / (J ^ b * N ^ e))) =
      x * y / (J ^ c * N ^ f) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, one_div_pow, one_div_pow, pow_add, pow_add, pow_add,
    pow_add]
  field_simp

/-- **Every graph with at most `L` edges has a bounded polynomial as normalised count.** -/
lemma bp_nc : ∀ v (F : SimpleGraph (Fin v)), F.edgeFinset.card ≤ L → BP L (nc F) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro F hFL
    -- quotients, when no edge is contracted
    have quo : ∀ R : Setoid (Fin v), R ≠ ⊥ → Loopfree F R → BP L fun n j H =>
        inj (quot F R) H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F) := by
      intro R hR hL
      have he := quot_edges_le F R
      have hc := quot_chi_le F R hL
      refine bp_congr (bp_scale (ih _ (cl_lt hR) (quot F R) (he.trans hFL)) (F.edgeFinset.card -
        (quot F R).edgeFinset.card) (chiG F - chiG (quot F R))) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn j hj _ H _
      exact lower he hc hn hj H
    by_cases hF : F.IsAcyclic
    · obtain ⟨a, b, ha, hb, hh⟩ := homc_forest_pow _ (Fin v) F rfl hF
      have t1 : BP L fun n j _ => (1 / (j : ℝ)) ^ (F.edgeFinset.card - b) *
          (1 / ((2 * n : ℕ) : ℝ)) ^ (chiG F - a) * 1 :=
        bp_scale (bp_const (fun _ => 1) 1 (Eventually.of_forall fun _ => by simp)) _ _
      have t2 : BP L fun n j H => ∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥,
          (if Loopfree F R then -(inj (quot F R) H / ((j : ℝ) ^ F.edgeFinset.card *
            ((2 * n : ℕ) : ℝ) ^ chiG F)) else 0) := by
        refine bp_sum _ fun R hR => ?_
        by_cases hL : Loopfree F R
        swap
        · simp only [if_neg hL]
          exact bp_const (fun _ => 0) 0 (Eventually.of_forall fun _ => by simp)
        simp only [if_pos hL]
        refine bp_congr (bp_mul (bp_const (fun _ => -1) 1 (Eventually.of_forall fun _ => by simp))
          (quo R (ne_of_mem_erase hR) hL)) (Eventually.of_forall fun n j _ _ H _ => by ring)
      refine bp_congr (bp_add t1 t2) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn j hj _ H hH
      have h1 := homc_eq_sum F H
      rw [hh _ j H hH, ← add_sum_erase _ _ (mem_univ (⊥ : Setoid (Fin v))), inj_bot] at h1
      have h2 : ∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥, (if Loopfree F R then
          -(inj (quot F R) H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F)) else 0) =
          -((∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥, if Loopfree F R then inj (quot F R) H else 0) /
            ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F)) := by
        rw [sum_div, ← sum_neg_distrib]
        exact sum_congr rfl fun R _ => by split_ifs <;> simp
      have h3 : (1 / (j : ℝ)) ^ (F.edgeFinset.card - b) * (1 / ((2 * n : ℕ) : ℝ)) ^ (chiG F - a) * 1 =
          (((2 * n) ^ a * j ^ b : ℕ) : ℝ) / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F) := by
        have j0 : (j : ℝ) ≠ 0 := by positivity
        have N0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have e1 : (j : ℝ) ^ F.edgeFinset.card = (j : ℝ) ^ (F.edgeFinset.card - b) * (j : ℝ) ^ b := by
          rw [← pow_add]; congr 1; omega
        have e2 : ((2 * n : ℕ) : ℝ) ^ chiG F = ((2 * n : ℕ) : ℝ) ^ (chiG F - a) * ((2 * n : ℕ) : ℝ) ^ a := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.cast_mul ((2 * n) ^ a), Nat.cast_pow (2 * n), Nat.cast_pow j, e1, e2, one_div_pow, one_div_pow]
        field_simp
      unfold nc
      rw [h2, h3, ← sub_eq_add_neg, ← sub_div]
      congr 1
      linarith
    · by_cases hconn : F.Connected
      · have chi1 : chiG F = 1 := by
          have := hconn.preconnected.subsingleton_connectedComponent
          have := hconn.nonempty
          have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary _)⟩
          exact Nat.card_unique
        have hv : v ≤ F.edgeFinset.card := by
          have := card_edges_add_chiG F hF
          omega
        set m : Motif L := ⟨⟨⟨v, by omega⟩, F⟩, hconn, hF, hFL⟩ with hm
        refine bp_congr (bp_X (some m)) (Eventually.of_forall fun n j _ _ H _ => ?_)
        unfold nc
        rw [chi1, pow_one, ← div_div]
        rfl
      -- two parts without edges between them
      have hv : Nonempty (Fin v) := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hF fun x => (h.false x).elim
      obtain ⟨x0, y0, hxy⟩ : ∃ x y : Fin v, ¬ F.Reachable x y := by
        by_contra h
        push Not at h
        exact hconn ⟨h⟩
      set P : Fin v → Prop := fun x => F.Reachable x0 x with hP
      set va := Fintype.card {x // P x} with hva
      set vb := Fintype.card {x // ¬P x} with hvb
      set e : Fin va ⊕ Fin vb ≃ Fin v := (Equiv.sumCongr (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm).trans (Equiv.sumCompl P) with he
      have ea : ∀ a, P (e (.inl a)) := fun a => ((Fintype.equivFin {x // P x}).symm a).2
      have eb : ∀ b, ¬P (e (.inr b)) := fun b => ((Fintype.equivFin {x // ¬P x}).symm b).2
      have cross : ∀ a b, ¬F.Adj (e (.inl a)) (e (.inr b)) := fun a b h =>
        eb b ((ea a).trans h.reachable)
      set Fa : SimpleGraph (Fin va) := F.comap (fun a => e (.inl a)) with hFa
      set Fb : SimpleGraph (Fin vb) := F.comap (fun b => e (.inr b)) with hFb
      have hadj : ∀ x y, F.Adj x y ↔ (∃ a a', Fa.Adj a a' ∧ x = e (.inl a) ∧ y = e (.inl a')) ∨
          (∃ b b', Fb.Adj b b' ∧ x = e (.inr b) ∧ y = e (.inr b')) := by
        intro x y
        constructor
        · intro h
          obtain ⟨s, rfl⟩ := e.surjective x
          obtain ⟨t, rfl⟩ := e.surjective y
          rcases s with a | b <;> rcases t with a' | b'
          · exact Or.inl ⟨a, a', h, rfl, rfl⟩
          · exact absurd h (cross a b')
          · exact absurd h.symm (cross a' b)
          · exact Or.inr ⟨b, b', h, rfl, rfl⟩
        · rintro (⟨a, a', h, rfl, rfl⟩ | ⟨b, b', h, rfl, rfl⟩)
          exacts [h, h]
      have hsum : va + vb = v := by
        have := Fintype.card_congr e
        rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
      have va0 : 0 < va := Fintype.card_pos_iff.2 ⟨⟨x0, Reachable.refl _⟩⟩
      have vb0 : 0 < vb := Fintype.card_pos_iff.2 ⟨⟨y0, hxy⟩⟩
      have ia : Function.Injective fun a : Fin va => e (.inl a) := e.injective.comp Sum.inl_injective
      have ib : Function.Injective fun b : Fin vb => e (.inr b) := e.injective.comp Sum.inr_injective
      have edges : Fa.edgeFinset.card + Fb.edgeFinset.card ≤ F.edgeFinset.card := by
        set A := Fa.edgeFinset.image (Sym2.map fun a => e (.inl a)) with hA
        set B := Fb.edgeFinset.image (Sym2.map fun b => e (.inr b)) with hB
        have cA : A.card = Fa.edgeFinset.card := card_image_of_injective _ (Sym2.map.injective ia)
        have cB : B.card = Fb.edgeFinset.card := card_image_of_injective _ (Sym2.map.injective ib)
        have dis : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          obtain ⟨p, _, rfl⟩ := mem_image.1 h1
          obtain ⟨q, _, h⟩ := mem_image.1 h2
          induction p using Sym2.ind with
          | _ a a' =>
            induction q using Sym2.ind with
            | _ b b' =>
              rw [Sym2.map_mk, Sym2.map_mk] at h
              rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Sum.inr_ne_inl (e.injective h1)
              · exact Sum.inr_ne_inl (e.injective h1)
        have sub : A ∪ B ⊆ F.edgeFinset := by
          intro z hz
          rcases mem_union.1 hz with h | h
          all_goals
            obtain ⟨p, hp, rfl⟩ := mem_image.1 h
            induction p using Sym2.ind with
            | _ a a' =>
              rw [mem_edgeFinset, mem_edgeSet] at hp
              rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
              exact hp
        have := card_le_card sub
        rwa [card_union_of_disjoint dis, cA, cB] at this
      have chis : chiG Fa + chiG Fb ≤ chiG F := by
        set fa : Fa →g F := ⟨fun a => e (.inl a), fun h => h⟩ with hfa
        set fb : Fb →g F := ⟨fun b => e (.inr b), fun h => h⟩ with hfb
        have closed : ∀ x y, F.Reachable x y → (P x ↔ P y) := fun x y h =>
          ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
        have back : ∀ {w : ℕ} (K : SimpleGraph (Fin w)) (ι : Fin w → Fin v), Function.Injective ι →
            (∀ a a', F.Adj (ι a) (ι a') → K.Adj a a') → (∀ a y, F.Adj (ι a) y → ∃ a', ι a' = y) →
            ∀ a a', F.Reachable (ι a) (ι a') → K.Reachable a a' := by
          intro w K ι inj' hK hcl a a' h
          have key : ∀ y, F.Reachable (ι a) y → ∃ c, ι c = y ∧ K.Reachable a c := by
            intro y h
            rw [reachable_iff_reflTransGen] at h
            induction h with
            | refl => exact ⟨a, rfl, Reachable.refl _⟩
            | tail _ hbc ih' =>
              obtain ⟨c, rfl, hc⟩ := ih'
              obtain ⟨d, rfl⟩ := hcl _ _ hbc
              exact ⟨d, rfl, hc.trans (hK _ _ hbc).reachable⟩
          obtain ⟨c, hc, h'⟩ := key _ h
          rwa [inj' hc] at h'
        have ka := back Fa (fun a => e (.inl a)) ia (fun a a' h => h) (fun a y h => by
          obtain ⟨t, rfl⟩ := e.surjective y
          rcases t with a' | b
          exacts [⟨a', rfl⟩, absurd h (cross a b)])
        have kb := back Fb (fun b => e (.inr b)) ib (fun a a' h => h) (fun b y h => by
          obtain ⟨t, rfl⟩ := e.surjective y
          rcases t with a | b'
          exacts [absurd h.symm (cross a b), ⟨b', rfl⟩])
        have inj2 : Function.Injective (Sum.elim (ConnectedComponent.map fa) (ConnectedComponent.map fb)) := by
          refine Function.Injective.sumElim ?_ ?_ ?_
          · intro c d
            induction c using ConnectedComponent.ind with
            | _ a =>
              induction d using ConnectedComponent.ind with
              | _ a' => exact fun h => ConnectedComponent.sound (ka _ _ (ConnectedComponent.exact h))
          · intro c d
            induction c using ConnectedComponent.ind with
            | _ a =>
              induction d using ConnectedComponent.ind with
              | _ a' => exact fun h => ConnectedComponent.sound (kb _ _ (ConnectedComponent.exact h))
          · intro c d
            induction c using ConnectedComponent.ind with
            | _ a =>
              induction d using ConnectedComponent.ind with
              | _ b =>
                intro h
                exact eb b ((closed _ _ (ConnectedComponent.exact h)).1 (ea a))
        have := Nat.card_le_card_of_injective _ inj2
        rwa [Nat.card_sum] at this
      have le2 := le_trans edges hFL
      have Ba := ih va (by omega) Fa (by
        refine le_trans (le_of_eq ?_) (le_trans (Nat.le_add_right _ _) le2)
        congr!)
      have Bb := ih vb (by omega) Fb (by
        refine le_trans (le_of_eq ?_) (le_trans (Nat.le_add_left _ _) le2)
        congr!)
      set Good : Setoid (Fin v) → Prop := fun R =>
        (Function.Injective fun a => qm R (e (.inl a))) ∧ (Function.Injective fun b => qm R (e (.inr b))) with hG
      have t1 : BP L fun n j H => (1 / (j : ℝ)) ^ (F.edgeFinset.card - (Fa.edgeFinset.card + Fb.edgeFinset.card)) *
          (1 / ((2 * n : ℕ) : ℝ)) ^ (chiG F - (chiG Fa + chiG Fb)) * (nc Fa n j H * nc Fb n j H) :=
        bp_scale (bp_mul Ba Bb) _ _
      have t2 : BP L fun n j H => ∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥,
          (if Good R then -(inj (quot F R) H / ((j : ℝ) ^ F.edgeFinset.card *
            ((2 * n : ℕ) : ℝ) ^ chiG F)) else 0) := by
        refine bp_sum _ fun R hR => ?_
        by_cases hL : Good R
        swap
        · simp only [if_neg hL]
          exact bp_const (fun _ => 0) 0 (Eventually.of_forall fun _ => by simp)
        simp only [if_pos hL]
        have loop : Loopfree F R := by
          intro p q hpq hq
          rcases (hadj p q).1 hpq with ⟨a, a', haa, rfl, rfl⟩ | ⟨b, b', hbb, rfl, rfl⟩
          · exact haa.ne (hL.1 hq)
          · exact hbb.ne (hL.2 hq)
        refine bp_congr (bp_mul (bp_const (fun _ => -1) 1 (Eventually.of_forall fun _ => by simp))
          (quo R (ne_of_mem_erase hR) loop)) (Eventually.of_forall fun n j _ _ H _ => by ring)
      refine bp_congr (bp_add t1 t2) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn j hj _ H _
      have h1 := inj_mul F Fa Fb e hadj H
      have bot : Good ⊥ := by
        constructor
        · intro a a' h; exact ia (qm_eq.1 h)
        · intro b b' h; exact ib (qm_eq.1 h)
      have hinjbot : inj (quot F ⊥) H = inj F H := by
        have h := inj_bot F H
        rwa [if_pos] at h
        intro p q hpq hq
        exact hpq.ne (qm_eq.1 hq)
      rw [← add_sum_erase _ _ (mem_univ (⊥ : Setoid (Fin v)))] at h1
      rw [if_pos bot, hinjbot] at h1
      have h2 : ∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥, (if Good R then
          -(inj (quot F R) H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F)) else 0) =
          -((∑ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥, if Good R then inj (quot F R) H else 0) /
            ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F)) := by
        rw [sum_div, ← sum_neg_distrib]
        exact sum_congr rfl fun R _ => by split_ifs <;> simp
      have h3 : (1 / (j : ℝ)) ^ (F.edgeFinset.card - (Fa.edgeFinset.card + Fb.edgeFinset.card)) *
          (1 / ((2 * n : ℕ) : ℝ)) ^ (chiG F - (chiG Fa + chiG Fb)) * (nc Fa n j H * nc Fb n j H) =
          inj Fa H * inj Fb H / ((j : ℝ) ^ F.edgeFinset.card * ((2 * n : ℕ) : ℝ) ^ chiG F) := by
        have j0 : (j : ℝ) ≠ 0 := by positivity
        have N0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        unfold nc
        refine prod_scale _ _ _ _ _ _ _ _ _ _ j0 N0 ?_ chis
        refine le_trans (le_of_eq ?_) edges
        congr!
      rw [h2, h3, ← sub_eq_add_neg, ← sub_div]
      unfold nc
      congr 1
      linarith

end

end DenseHost.Templates
