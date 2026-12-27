module

public import OneFactorizations.Cumulants.Graphs
public import OneFactorizations.Sequential.Final

@[expose] public section

/-!
# The Taylor coefficients as combinations of subgraph counts

Proof of `Sequential.Templates`, and hence of the comparison step.
-/

namespace OneFactorizations.Cumulants

open Finset Filter Asymptotics SF OneFactorizations
open OneFactorizations.Sequential (inj Templates Cyc Ptaylor)
open scoped Classical Topology

noncomputable section

/-! ## Representable families -/

/-- The graphs with a cycle on at most `M` vertices. -/
abbrev Idx (M : ℕ) := {p : Σ v : Fin (M + 1), SimpleGraph (Fin v.val) // ¬p.2.IsAcyclic}

instance (M : ℕ) : Fintype (Idx M) := Fintype.ofFinite _

/-- Families of functions of graphs, indexed by `n` and `j`. -/
abbrev Fam := ∀ n : ℕ, ℕ → SimpleGraph (Fin (2 * n)) → ℝ

/-- The size condition on the coefficient of the graph `F`. -/
def Small (C : ℝ) (n j : ℕ) {v : ℕ} (F : SimpleGraph (Fin v)) (c : ℝ) : Prop :=
  |c| * ((2 * n : ℕ) : ℝ) ^ chiG F * (j : ℝ) ^ F.edgeFinset.card ≤ C * (2 * n : ℕ)

/-- A constant plus a combination of counts of graphs with a cycle and small coefficients. -/
def Rep (M : ℕ) (f : Fam) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n → ∃ (κ : ℝ) (c : Idx M → ℝ),
    (∀ p, Small C n j p.1.2 (c p)) ∧
    ∀ G ∈ regs (2 * n) j, f n j G = κ + ∑ p, c p * inj p.1.2 G

lemma Small.mono {C C' n j v} {F : SimpleGraph (Fin v)} {c : ℝ} (h : Small C n j F c) (hC : C ≤ C') :
    Small C' n j F c :=
  h.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))

lemma rep_const (M : ℕ) (k : ℕ → ℕ → ℝ) : Rep M fun n j _ => k n j := by
  refine ⟨0, Eventually.of_forall fun n j _ _ => ⟨k n j, 0, fun p => ?_, fun G _ => ?_⟩⟩
  · simp [Small]
  · simp

lemma Rep.add {M f g} (hf : Rep M f) (hg : Rep M g) : Rep M fun n j G => f n j G + g n j G := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨C', hg⟩ := hg
  refine ⟨C + C', ?_⟩
  filter_upwards [hf, hg] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, e⟩ := h1 j hb hd
  obtain ⟨κ', c', hc', e'⟩ := h2 j hb hd
  refine ⟨κ + κ', c + c', fun p => ?_, fun G hG => ?_⟩
  · have a := hc p
    have b := hc' p
    unfold Small at a b ⊢
    refine le_trans ?_ ((add_le_add a b).trans_eq (by ring))
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (by positivity)) (by positivity)
  · rw [e G hG, e' G hG]
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring

lemma Rep.sum {M : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Fam} (h : ∀ i ∈ s, Rep M (f i)) :
    Rep M fun n j G => ∑ i ∈ s, f i n j G := by
  induction s using Finset.induction with
  | empty => simpa using rep_const M fun _ _ => 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Rep.congr {M f g} (hf : Rep M f)
    (h : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n → ∀ G ∈ regs (2 * n) j, g n j G = f n j G) :
    Rep M g := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hf, h] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, e⟩ := h1 j hb hd
  exact ⟨κ, c, hc, fun G hG => (h2 j hb hd G hG).trans (e G hG)⟩

lemma ev_bsize : ∀ᶠ n : ℕ in atTop, 1 ≤ bsize n ∧ 1 ≤ n :=
  (tendsto_bsize.eventually_ge_atTop 1).and (eventually_ge_atTop 1)

/-! ## The counts of an arbitrary graph -/

/-- The quotient graph. -/
def quot {v : ℕ} (F : SimpleGraph (Fin v)) (R : Setoid (Fin v)) : SimpleGraph (Fin (cl R)) :=
  SimpleGraph.fromRel fun u w => ∃ a b, F.Adj a b ∧ qm R a = u ∧ qm R b = w

/-- No edge of `F` is contracted by `R`. -/
def Loopfree {v : ℕ} (F : SimpleGraph (Fin v)) (R : Setoid (Fin v)) : Prop :=
  ∀ a b, F.Adj a b → qm R a ≠ qm R b

lemma quot_edges_le {v : ℕ} (F : SimpleGraph (Fin v)) (R : Setoid (Fin v)) :
    (quot F R).edgeFinset.card ≤ F.edgeFinset.card := by
  refine (card_le_card (t := F.edgeFinset.image (Sym2.map (qm R))) fun z hz => ?_).trans
    card_image_le
  induction z using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
    rcases hz.2 with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · exact mem_image.2 ⟨s(a, b), by simpa using hab, rfl⟩
    · exact mem_image.2 ⟨s(b, a), by simpa using hab.symm, rfl⟩

lemma quot_chi_le {v : ℕ} (F : SimpleGraph (Fin v)) (R : Setoid (Fin v)) (h : Loopfree F R) :
    chiG (quot F R) ≤ chiG F := by
  have key : ∀ x y, F.Reachable x y → (quot F R).Reachable (qm R x) (qm R y) := by
    intro x y hxy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z _ hyz ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨h _ _ hyz, Or.inl ⟨y, z, hyz, rfl, rfl⟩⟩
  have hex : ∀ c : F.ConnectedComponent, ∃ x, F.connectedComponentMk x = c := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => exact ⟨x, rfl⟩
  choose r hr using hex
  have : Function.Surjective fun c => (quot F R).connectedComponentMk (qm R (r c)) := by
    intro d
    induction d using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      obtain ⟨x, rfl⟩ := qm_surj R u
      refine ⟨F.connectedComponentMk x, SimpleGraph.ConnectedComponent.sound (key _ _ ?_)⟩
      exact SimpleGraph.ConnectedComponent.exact (hr _)
  exact Nat.card_le_card_of_surjective _ this

lemma homc_eq_sum {v N : ℕ} (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) :
    (homc F G : ℝ) = ∑ R : Setoid (Fin v), if Loopfree F R then inj (quot F R) G else 0 := by
  have h1 : (homc F G : ℝ) = ∑ x : Fin v → Fin N,
      if ∀ a b, F.Adj a b → G.Adj (x a) (x b) then (1 : ℝ) else 0 := by
    unfold homc
    rw [sum_boole]
    congr!
  rw [h1, sum_maps_eq]
  refine sum_congr rfl fun R _ => ?_
  split_ifs with hR
  · unfold inj
    rw [← sum_boole]
    refine sum_congr rfl fun φ _ => if_congr ?_ rfl rfl
    constructor
    · intro h x y hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨u, w, huw, rfl, rfl⟩ := hxy
      rcases huw.2 with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact h a b hab
      · exact (h a b hab).symm
    · intro h a b hab
      refine h ?_
      rw [SimpleGraph.map_adj]
      exact ⟨_, _, ⟨hR a b hab, Or.inl ⟨a, b, hab, rfl, rfl⟩⟩, rfl, rfl⟩
  · refine sum_eq_zero fun φ _ => if_neg fun h => hR fun a b hab e => ?_
    have := h a b hab
    rw [Function.comp_apply, Function.comp_apply, e] at this
    exact G.irrefl this

lemma inj_bot {v N : ℕ} (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) :
    (if Loopfree F ⊥ then inj (quot F ⊥) G else 0) = inj F G := by
  have hinj : Function.Injective (qm (⊥ : Setoid (Fin v))) := fun a b h => qm_eq.1 h
  have hL : Loopfree F ⊥ := fun a b hab h => hab.ne (hinj h)
  set e : Fin v ≃ Fin (cl (⊥ : Setoid (Fin v))) :=
    Equiv.ofBijective _ ⟨hinj, qm_surj _⟩ with he
  have hmap : ∀ a, e a = qm ⊥ a := fun a => rfl
  have key : ∀ φ : Fin (cl (⊥ : Setoid (Fin v))) ↪ Fin N,
      (quot F ⊥).map φ ≤ G ↔ F.map (e.toEmbedding.trans φ) ≤ G := by
    intro φ
    constructor
    · intro h x y hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
      refine h ?_
      rw [SimpleGraph.map_adj]
      exact ⟨e a, e b, ⟨hL a b hab, Or.inl ⟨a, b, hab, rfl, rfl⟩⟩, rfl, rfl⟩
    · intro h x y hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨u, w, huw, rfl, rfl⟩ := hxy
      have h' : ∀ a b, F.Adj a b → G.Adj (φ (e a)) (φ (e b)) := by
        intro a b hab
        refine h ?_
        rw [SimpleGraph.map_adj]
        exact ⟨a, b, hab, rfl, rfl⟩
      rcases huw.2 with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact h' a b hab
      · exact (h' a b hab).symm
  rw [if_pos hL]
  unfold inj
  congr 1
  refine card_bij' (fun φ _ => e.toEmbedding.trans φ) (fun ψ _ => e.symm.toEmbedding.trans ψ)
    (fun φ hφ => ?_) (fun ψ hψ => ?_) (fun φ _ => ?_) (fun ψ _ => ?_)
  · exact mem_filter.2 ⟨mem_univ _, (key φ).1 (mem_filter.1 hφ).2⟩
  · refine mem_filter.2 ⟨mem_univ _, (key _).2 ?_⟩
    have : e.toEmbedding.trans (e.symm.toEmbedding.trans ψ) = ψ :=
      Function.Embedding.ext fun a => by simp
    rw [this]; exact (mem_filter.1 hψ).2
  · exact Function.Embedding.ext fun a => by simp
  · exact Function.Embedding.ext fun a => by simp

lemma cl_lt {v : ℕ} {R : Setoid (Fin v)} (hR : R ≠ ⊥) : cl R < v := by
  have h := Fintype.card_le_of_surjective _ (qm_surj R)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  refine lt_of_le_of_ne h fun e => hR ?_
  have hinj : Function.Injective (qm R) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨qm_surj R, by simp [e]⟩).1
  refine Setoid.ext fun a b => ⟨fun h => hinj (qm_eq.2 h), fun h => ?_⟩
  have : a = b := h
  rw [this]

/-- **Generator.** Any graph with a small coefficient gives a representable family: forests are
traded for proper quotients. -/
lemma rep_inj {M : ℕ} : ∀ v ≤ M, ∀ (F : SimpleGraph (Fin v)) (b : ℕ → ℕ → ℝ),
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n → Small C n j F (b n j)) →
    Rep M fun n j G => b n j * inj F G := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvM F b hb
    obtain ⟨C, hC⟩ := hb
    by_cases hF : F.IsAcyclic
    swap
    · set p0 : Idx M := ⟨⟨⟨v, by omega⟩, F⟩, hF⟩ with hp0
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC] with n hn j h1 h2
      refine ⟨0, Pi.single p0 (b n j), fun p => ?_, fun G _ => ?_⟩
      · by_cases h : p = p0
        · subst h
          rw [Pi.single_eq_same]
          exact (hn j h1 h2).mono (le_max_left _ _)
        · rw [Pi.single_eq_of_ne h]
          unfold Small
          rw [abs_zero, zero_mul, zero_mul]
          exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
      · rw [zero_add, sum_eq_single p0]
        · rw [Pi.single_eq_same]
        · intro p _ h; rw [Pi.single_eq_of_ne h, zero_mul]
        · simp
    have hforest : ∀ n j, ∃ h : ℕ, ∀ G ∈ regs (2 * n) j, homc F G = h := fun n j =>
      homc_forest (2 * n) j _ (Fin v) F rfl hF
    choose hom hhom using hforest
    have hterm : ∀ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥,
        Rep M fun n j G => if Loopfree F R then -b n j * inj (quot F R) G else 0 := by
      intro R hR
      have hlt := cl_lt (ne_of_mem_erase hR)
      by_cases hL : Loopfree F R
      swap
      · simp only [if_neg hL]
        exact rep_const M fun _ _ => 0
      simp only [if_pos hL]
      refine ih _ hlt (by omega) (quot F R) (fun n j => -b n j) ⟨C, ?_⟩
      filter_upwards [hC, ev_bsize] with n hn hb1 j h1 h2
      refine le_trans ?_ (hn j h1 h2)
      rw [abs_neg]
      have hN : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast (by have := hb1.2; omega : 1 ≤ 2 * n)
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast hb1.1.trans h1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (quot_chi_le F R hL))
        (abs_nonneg _)) (pow_le_pow_right₀ hj (quot_edges_le F R)) (by positivity) (by positivity)
    have hsum := (rep_const M fun n j => b n j * (hom n j : ℝ)).add (Rep.sum _ hterm)
    refine hsum.congr (Eventually.of_forall fun n j _ _ G hG => ?_)
    have h1 := homc_eq_sum F G
    rw [hhom n j G hG, ← add_sum_erase _ _ (mem_univ (⊥ : Setoid (Fin v))), inj_bot] at h1
    have h2 : ∑ R ∈ univ.erase ⊥, (if Loopfree F R then -b n j * inj (quot F R) G else 0)
        = -b n j * ∑ R ∈ univ.erase ⊥, (if Loopfree F R then inj (quot F R) G else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun R _ => by split_ifs <;> simp
    rw [h2, h1]
    ring

/-! ## The Taylor coefficients -/

section Coefficient

variable {i : ℕ}

/-- The graph of the edges in `S` for the kernel `R`. -/
def HG (R : Setoid (Fin i × Fin 2)) (S : Finset (Fin i)) : SimpleGraph (Fin (cl R)) :=
  SimpleGraph.fromEdgeSet ((S.image fun e => s(qm R (e, 0), qm R (e, 1)) : Finset _) : Set _)

lemma HG_edges_le (R : Setoid (Fin i × Fin 2)) (S : Finset (Fin i)) :
    (HG R S).edgeFinset.card ≤ S.card := by
  refine (card_le_card (t := S.image fun e => s(qm R (e, 0), qm R (e, 1))) fun z hz => ?_).trans
    card_image_le
  rw [SimpleGraph.mem_edgeFinset] at hz
  unfold HG at hz
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hz
  exact hz.1

lemma HG_chi_le (R : Setoid (Fin i × Fin 2)) (S : Finset (Fin i)) :
    chiG (HG R S) ≤ chiG (HG R univ) + (i - S.card) := by
  set f : Fin i → Sym2 (Fin (cl R)) := fun e => s(qm R (e, 0), qm R (e, 1)) with hf
  have h := chiG_le_add ((S.image f : Finset _) : Set (Sym2 (Fin (cl R)))) ((univ \ S).image f)
  have e : ((S.image f : Finset _) : Set (Sym2 (Fin (cl R)))) ∪ ((univ \ S).image f : Finset _)
      = ((univ.image f : Finset _) : Set (Sym2 (Fin (cl R)))) := by
    ext z
    simp only [Set.mem_union, mem_coe, mem_image, Finset.mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      by_cases ha : a ∈ S
      exacts [Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨a, ha, rfl⟩]
  rw [e] at h
  refine h.trans (Nat.add_le_add_left (card_image_le.trans_eq ?_) _)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- The label of an edge: its component. -/
def lab (R : Setoid (Fin i × Fin 2)) (e : Fin i) : (HG R univ).ConnectedComponent :=
  (HG R univ).connectedComponentMk (qm R (e, 0))

variable {R : Setoid (Fin i × Fin 2)}

lemma lab_eq (hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)) (a : Fin i × Fin 2) :
    (HG R univ).connectedComponentMk (qm R a) = lab R a.1 := by
  obtain ⟨e, k⟩ := a
  fin_cases k
  · rfl
  refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
  unfold HG
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨mem_image.2 ⟨e, mem_univ _, Sym2.eq_swap⟩, (hR e).symm⟩

lemma chi_lab (hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)) :
    chi (lab R) univ = chiG (HG R univ) := by
  have h : univ.image (lab R) = univ := by
    refine eq_univ_of_forall fun c => ?_
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      obtain ⟨a, rfl⟩ := qm_surj R u
      exact mem_image.2 ⟨a.1, mem_univ _, (lab_eq hR a).symm⟩
  unfold chi chiG
  rw [h, card_univ, Nat.card_eq_fintype_card]

/-- The cumulant attached to a kernel is `O(N^(1-i-χ))`. -/
lemma kappa_bound (hi : 1 ≤ i) (hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |cum (Mx (2 * n) (qm R)) univ| * ((2 * n : ℕ) : ℝ) ^ (i + chiG (HG R univ))
        ≤ C * (2 * n : ℕ) := by
  have h0 : rho (qm R) ∅ = 1 := if_pos fun a _ ha => absurd ha (notMem_empty _)
  have h1 : ∀ S, |rho (qm R) S| ≤ 1 := by
    intro S
    unfold rho
    split_ifs <;> simp
  have hmul : ∀ A B : Finset (Fin i), Disjoint (A.image (lab R)) (B.image (lab R)) →
      rho (qm R) (A ∪ B) = rho (qm R) A * rho (qm R) B := by
    intro A B hAB
    have hsep : ∀ a b : Fin i × Fin 2, a.1 ∈ A → b.1 ∈ B → qm R a ≠ qm R b := by
      intro a b ha hb h
      refine disjoint_left.1 hAB (mem_image_of_mem _ ha) (mem_image.2 ⟨b.1, hb, ?_⟩)
      rw [← lab_eq hR a, ← lab_eq hR b, h]
    have : InjS (qm R) (A ∪ B) ↔ InjS (qm R) A ∧ InjS (qm R) B := by
      constructor
      · intro h
        exact ⟨fun a b ha hb => h a b (mem_union_left _ ha) (mem_union_left _ hb),
          fun a b ha hb => h a b (mem_union_right _ ha) (mem_union_right _ hb)⟩
      · rintro ⟨hA, hB⟩ a b ha hb hab
        rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
        · exact hA a b ha hb hab
        · exact absurd hab (hsep a b ha hb)
        · exact absurd hab.symm (hsep b a hb ha)
        · exact hB a b ha hb hab
    unfold rho
    by_cases hA : InjS (qm R) A <;> by_cases hB : InjS (qm R) B <;> simp [this, hA, hB]
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have hO := ord_cum (lab := lab R) h0 h1 hmul univ huniv 0
  rw [chi_lab hR] at hO
  set χ := chiG (HG R univ) with hχ
  have hχ1 : 1 ≤ χ := by
    have : Nonempty (HG R univ).ConnectedComponent := ⟨lab R ⟨0, hi⟩⟩
    exact Nat.card_pos
  obtain ⟨C, hC0, hC⟩ := hO.exists_nonneg
  refine ⟨C, hC0, ?_⟩
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  filter_upwards [h2.eventually hC.bound, h2.eventually (ev_mf_empty (α := Fin i) h0 0),
    eventually_ge_atTop 1] with n hn hm hn1
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have hMx : Mx (2 * n) (qm R) = scale ((2 * N)⁻¹) (mf (rho (qm R)) (2 * n) 0) := by
    refine SF.ext fun S => ?_
    show beta (2 * n) S.card * rho (qm R) S
      = ((2 * N)⁻¹) ^ S.card * (gN (2 * n) (0 + S.card) / gN (2 * n) 0 * rho (qm R) S)
    have e0 : gN (2 * n) 0 = 1 := by simp [gN]
    rw [zero_add, e0, div_one, ← mul_assoc]
    congr 1
    unfold beta gN
    rw [prod_div_distrib, prod_const, card_range, ← hN, inv_pow, mul_pow]
    have : N ^ S.card ≠ 0 := pow_ne_zero _ hN0.ne'
    rw [_root_.mul_inv, _root_.mul_inv]
    field_simp
  rw [hMx, cum_scale hm _ huniv, card_univ, Fintype.card_fin, abs_mul]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  set X := |cum (mf (rho (qm R)) (2 * n) 0) univ| with hX
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * N)⁻¹) ^ i)]
  have h3 : ((2 * N)⁻¹) ^ i * N ^ i ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h4 : X * N ^ χ ≤ C * N := by
    have h5 := mul_le_mul_of_nonneg_right hn (pow_nonneg hN0.le χ)
    refine h5.trans_eq ?_
    have e : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
    rw [e, inv_pow]
    have : N ^ (χ - 1) ≠ 0 := pow_ne_zero _ hN0.ne'
    field_simp
  calc ((2 * N)⁻¹) ^ i * X * N ^ (i + χ)
      = (((2 * N)⁻¹) ^ i * N ^ i) * (X * N ^ χ) := by rw [pow_add]; ring
    _ ≤ 1 * (C * N) := mul_le_mul h3 h4 (by positivity) zero_le_one
    _ = C * N := one_mul _

end Coefficient

/-- The Taylor coefficient of order `i` of `log W_G` is representable. -/
lemma rep_coeff {L i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) :
    Rep (2 * L) fun n j G => iteratedDeriv i
      (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial := by
  set V := Fin i × Fin 2 with hV
  -- one term for every kernel and every set of edges kept
  have hterm : ∀ R : Setoid V, ∀ S : Finset (Fin i), (∀ e, qm R (e, 0) ≠ qm R (e, 1)) →
      Rep (2 * L) fun n j G => (cum (Mx (2 * n) (qm R)) univ * (pdens n j)⁻¹ ^ S.card *
        (-1) ^ (univ \ S).card / i.factorial) * inj (HG R S) G := by
    intro R S hR
    have hcl : cl R ≤ 2 * L := by
      have h := Fintype.card_le_of_surjective _ (qm_surj R)
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      omega
    refine rep_inj _ hcl (HG R S) _ ?_
    obtain ⟨C, hC0, hC⟩ := kappa_bound hi hR
    refine ⟨C, ?_⟩
    filter_upwards [hC, ev_bsize] with n hn hb1 j h1 h2
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by have := hb1.2; omega : 1 ≤ 2 * n)
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
    have hj : (1 : ℝ) ≤ j := by exact_mod_cast hb1.1.trans h1
    have hj0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos hj
    set χ := chiG (HG R univ) with hχ
    set k := cum (Mx (2 * n) (qm R)) univ with hk
    have hp : |(pdens n j)⁻¹| ≤ N / j := by
      have hd : ((dg n : ℕ) : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast (by unfold dg; omega : dg n ≤ 2 * n)
      unfold pdens
      rw [inv_div, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right hd hj0.le
    have hSi : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hb : |k * (pdens n j)⁻¹ ^ S.card * (-1) ^ (univ \ S).card / i.factorial|
        ≤ |k| * (N / j) ^ S.card := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        Nat.abs_cast]
      refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp _) (abs_nonneg _)
    unfold Small
    rw [← hN]
    have h3 : N ^ chiG (HG R S) ≤ N ^ (χ + (i - S.card)) :=
      pow_le_pow_right₀ hN1 (HG_chi_le R S)
    have h4 : (j : ℝ) ^ (HG R S).edgeFinset.card ≤ (j : ℝ) ^ S.card :=
      pow_le_pow_right₀ hj (HG_edges_le R S)
    refine (mul_le_mul (mul_le_mul hb h3 (by positivity) (by positivity)) h4 (by positivity)
      (by positivity)).trans ?_
    have e : |k| * (N / j) ^ S.card * N ^ (χ + (i - S.card)) * (j : ℝ) ^ S.card
        = |k| * N ^ (i + χ) := by
      have e1 : (N / j) ^ S.card * (j : ℝ) ^ S.card = N ^ S.card := by
        rw [← mul_pow, div_mul_cancel₀ _ hj0.ne']
      have e2 : N ^ S.card * N ^ (χ + (i - S.card)) = N ^ (i + χ) := by
        rw [← pow_add]; congr 1; omega
      rw [← e2, ← e1]; ring
    rw [e]
    exact hn
  have hrep : Rep (2 * L) fun n j G => ∑ R : Setoid V,
      if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
        ∑ S ∈ (univ : Finset (Fin i)).powerset,
          (cum (Mx (2 * n) (qm R)) univ * (pdens n j)⁻¹ ^ S.card *
            (-1) ^ (univ \ S).card / i.factorial) * inj (HG R S) G
      else 0 := by
    refine Rep.sum _ fun R _ => ?_
    by_cases hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    · simp only [if_pos hR]
      exact Rep.sum _ fun S _ => hterm R S hR
    · simp only [if_neg hR]
      exact rep_const _ fun _ _ => 0
  refine hrep.congr ?_
  filter_upwards [eventually_ge_atTop (max i 1)] with n hn j _ _ G _
  have hin : i ≤ n := (le_max_left _ _).trans hn
  have z : Fin (2 * n) := ⟨0, by have := (le_max_right i 1).trans hn; omega⟩
  rw [taylor_eq G (pdens n j) z hi hin, sum_maps_eq, sum_div]
  refine sum_congr rfl fun R _ => ?_
  have hM : ∀ φ : Fin (cl R) ↪ Fin (2 * n), Mx (2 * n) (φ ∘ qm R) = Mx (2 * n) (qm R) := by
    intro φ
    refine SF.ext fun S => ?_
    have : InjS (φ ∘ qm R) S ↔ InjS (qm R) S := by
      unfold InjS
      simp only [Function.comp_apply, φ.injective.eq_iff]
    simp only [Mx, rho, this]
  simp only [hM]
  split_ifs with hR
  swap
  · rw [div_eq_zero_iff]
    left
    refine sum_eq_zero fun φ _ => ?_
    push Not at hR
    obtain ⟨e, he⟩ := hR
    rw [prod_eq_zero (mem_univ e), zero_mul]
    simp [Ymat, he]
  set p := pdens n j with hp
  have hprod : ∀ φ : Fin (cl R) ↪ Fin (2 * n),
      ∏ e, Ymat G p ((φ ∘ qm R) (e, 0)) ((φ ∘ qm R) (e, 1))
        = ∑ S ∈ (univ : Finset (Fin i)).powerset, p⁻¹ ^ S.card * (-1) ^ (univ \ S).card *
          (if (HG R S).map φ ≤ G then 1 else 0) := by
    intro φ
    have h1 : ∀ e : Fin i, Ymat G p ((φ ∘ qm R) (e, 0)) ((φ ∘ qm R) (e, 1))
        = p⁻¹ * (if G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1))) then 1 else 0) + (-1) := by
      intro e
      unfold Ymat
      rw [Function.comp_apply, Function.comp_apply, if_neg (fun h => hR e (φ.injective h))]
      split_ifs <;> ring
    rw [prod_congr rfl fun e _ => h1 e, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_boole]
    have h2 : (∀ e ∈ S, G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1)))) ↔ (HG R S).map φ ≤ G := by
      constructor
      · intro h x y hxy
        rw [SimpleGraph.map_adj] at hxy
        obtain ⟨u, w, huw, rfl, rfl⟩ := hxy
        unfold HG at huw
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image] at huw
        obtain ⟨⟨e, he, heq⟩, -⟩ := huw
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h e he
        · exact (h e he).symm
      · intro h e he
        refine h ?_
        rw [SimpleGraph.map_adj]
        refine ⟨_, _, ?_, rfl, rfl⟩
        unfold HG
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
        exact ⟨⟨e, he, rfl⟩, hR e⟩
    simp only [h2]
    ring
  simp only [hprod, sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  unfold inj
  rw [← sum_boole, mul_sum, sum_div]
  refine sum_congr rfl fun φ _ => ?_
  ring

/-! ## The theorems -/

theorem templates : Templates := by
  intro L
  have h : Rep (2 * L) fun n j G => Ptaylor L n j G := by
    unfold Ptaylor
    refine Rep.sum _ fun i hi => ?_
    rw [mem_Icc] at hi
    exact rep_coeff hi.1 hi.2
  obtain ⟨C, hC⟩ := h
  set E := Fintype.equivFin (Idx (2 * L)) with hE
  refine ⟨Fintype.card (Idx (2 * L)), fun k => (E.symm k).1.1.val, fun k => (E.symm k).1.2,
    fun k => cyc_of_not_isAcyclic (E.symm k).2, fun k => ?_, C, ?_⟩
  · exact card_edges_add_chiG _ (E.symm k).2
  filter_upwards [hC] with n hn j h1 h2
  obtain ⟨κ, c, hc, e⟩ := hn j h1 h2
  refine ⟨κ, fun k => c (E.symm k), fun k => hc (E.symm k), fun G hG => ?_⟩
  rw [e G hG, ← E.symm.sum_comp]

theorem stepComparison : StepComparison := Sequential.stepComparison_of_templates templates

end

end OneFactorizations.Cumulants
