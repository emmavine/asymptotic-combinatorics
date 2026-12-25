module

public import HyperTours.Join.Product
public import HyperTours.Join.Switching
public import HyperTours.Basic

/-!
# Auxiliary facts for `Contacts`: asymptotics, neighbours, matchings in cycles
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours
namespace Join

/-! ## Asymptotics -/

lemma tendsto_pow_exp {k c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-c * x ^ e)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / e) c hc).comp
    (tendsto_rpow_atTop he)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hx, mul_div_cancel₀ _ he.ne']

lemma ev_exp {k c e C : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, C * x ^ k * Real.exp (-c * x ^ e) ≤ 1 := by
  have := (tendsto_pow_exp (k := k) hc he).const_mul C
  rw [mul_zero] at this
  filter_upwards [this.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with x hx
  rwa [mul_assoc]

lemma ev_neg {e C : ℝ} (he : e < 0) : ∀ᶠ x : ℝ in atTop, C * x ^ e ≤ 1 := by
  have := (tendsto_rpow_neg_atTop (show 0 < -e by linarith)).const_mul C
  rw [mul_zero] at this
  filter_upwards [this.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with x hx
  rwa [neg_neg] at hx

lemma ev_pos {e C : ℝ} (he : 0 < e) : ∀ᶠ x : ℝ in atTop, C ≤ x ^ e :=
  (tendsto_rpow_atTop he).eventually_ge_atTop C

/-! ## Neighbours in the cube -/

variable {d b : ℕ}

lemma level_update (y : Cube b) (i : Fin b) (hi : y i = true) :
    level (Function.update y i false) + 1 = level y := by
  unfold level
  have : ({j | Function.update y i false j = true} : Finset (Fin b))
      = ({j | y j = true} : Finset (Fin b)).erase i := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, card_erase_add_one (by simpa using hi)]

/-- A word of level `h` has at least `h` neighbours one level down. -/
lemma level_le_card_down (y : Cube b) :
    level y ≤ #{z : Cube b | (Q b).Adj y z ∧ level z + 1 = level y} := by
  have h : ({i | y i = true} : Finset (Fin b)).image (fun i => Function.update y i false)
      ⊆ ({z : Cube b | (Q b).Adj y z ∧ level z + 1 = level y} : Finset (Cube b)) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have hi' : y i = true := (mem_filter.1 hi).2
    refine mem_filter.2 ⟨mem_univ _, ?_, level_update y i hi'⟩
    exact (adj_iff_update _ _).2 ⟨i, by rw [hi']; rfl⟩
  refine le_trans (le_of_eq ?_) (card_le_card h)
  rw [card_image_of_injOn]
  · rfl
  intro i hi j _ hij
  by_contra hne
  have := congrFun hij i
  dsimp only at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  rw [(mem_filter.1 hi).2] at this
  exact Bool.false_ne_true this

lemma card_adj (y : Cube b) : #{z : Cube b | (Q b).Adj y z} = b := by
  have := regular_cube b y
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at this
  exact this

lemma card_adj' (z : Cube b) : #{y : Cube b | (Q b).Adj y z} = b := by
  refine (congrArg card (filter_congr fun y _ => ?_)).trans (card_adj z)
  exact (Q b).adj_comm y z

/-- An edge is a parallel neighbour of at most `d` edges. -/
lemma card_filter_parNb (e : Sym2 (Cube d)) :
    #{f ∈ (univ : Finset (Sym2 (Cube d))) | e ∈ parNb f} ≤ d := by
  have h : ({f ∈ (univ : Finset (Sym2 (Cube d))) | e ∈ parNb f} : Finset _)
      ⊆ univ.image fun i : Fin d => Sym2.map (flipAt i) e := by
    intro f hf
    obtain ⟨-, hm⟩ := mem_filter.1 hf
    obtain ⟨-, hi⟩ := mem_erase.1 hm
    obtain ⟨i, -, rfl⟩ := mem_image.1 hi
    refine mem_image.2 ⟨i, mem_univ _, ?_⟩
    have inv : Function.Involutive (flipAt (d := d) i) := fun x => by
      unfold flipAt
      rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]
    rw [Sym2.map_map, inv.comp_self, Sym2.map_id, id]
  refine (card_le_card h).trans (card_image_le.trans ?_)
  simp

/-- An edge meets the neighbourhoods of at most `2 d` vertices. -/
lemma card_filter_meetsNb (e : Sym2 (Cube d)) :
    #{v : Cube d | ∃ u ∈ e, u ∈ (Q d).neighborFinset v} ≤ 2 * d := by
  induction e using Sym2.ind with
  | _ a c =>
    have h : ({v : Cube d | ∃ u ∈ s(a, c), u ∈ (Q d).neighborFinset v} : Finset (Cube d))
        ⊆ (Q d).neighborFinset a ∪ (Q d).neighborFinset c := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := (mem_filter.1 hv).2
      rw [SimpleGraph.mem_neighborFinset] at huv
      rw [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact Or.inl huv.symm
      · exact Or.inr huv.symm
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      regular_cube d a, regular_cube d c, two_mul]

/-! ## A large matching among given edges of a `2`-factor -/

lemma exists_disjoint_edges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsTwoFactor G M) (E : Finset (Sym2 V)) (hE : E ⊆ M) :
    ∃ C ⊆ E, (∀ e ∈ C, ∀ e' ∈ C, ∀ u, u ∈ e → u ∈ e' → e = e') ∧ #E ≤ 3 * #C := by
  induction E using Finset.strongInduction with
  | H E ih =>
    rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    set near := E.filter fun f => ∃ u, u ∈ e ∧ u ∈ f with hnear
    have hen : e ∈ near := mem_filter.2 ⟨he, e.out.1, e.out_fst_mem, e.out_fst_mem⟩
    have hcard : #near ≤ 3 := by
      induction e using Sym2.ind with
      | _ a c =>
        have h1 : near ⊆ ({f ∈ M | a ∈ f}.erase s(a, c)) ∪ ({f ∈ M | c ∈ f}.erase s(a, c))
            ∪ {s(a, c)} := by
          intro f hf
          obtain ⟨hfE, u, hu, huf⟩ := mem_filter.1 hf
          by_cases hfe : f = s(a, c)
          · exact mem_union_right _ (mem_singleton.2 hfe)
          refine mem_union_left _ ?_
          rcases Sym2.mem_iff.1 hu with rfl | rfl
          · exact mem_union_left _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hE hfE, huf⟩⟩)
          · exact mem_union_right _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hE hfE, huf⟩⟩)
        have h2 : ∀ x, x ∈ s(a, c) → #({f ∈ M | x ∈ f}.erase s(a, c)) = 1 := by
          intro x hx
          rw [card_erase_of_mem (mem_filter.2 ⟨hE he, hx⟩), hM.2 x]
        refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
        have h3 := card_union_le ({f ∈ M | a ∈ f}.erase s(a, c)) ({f ∈ M | c ∈ f}.erase s(a, c))
        rw [h2 a (Sym2.mem_mk_left _ _), h2 c (Sym2.mem_mk_right _ _)] at h3
        rw [card_singleton]; omega
    obtain ⟨C, hC, hd, hc⟩ := ih (E \ near) (by
      refine ssubset_iff_of_subset sdiff_subset |>.2 ⟨e, he, ?_⟩
      exact fun h => (mem_sdiff.1 h).2 hen) (sdiff_subset.trans hE)
    have far : ∀ f ∈ C, ∀ u, u ∈ e → u ∉ f := by
      intro f hf u hu huf
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (hC hf)
      exact h2 (mem_filter.2 ⟨h1, u, hu, huf⟩)
    have heC : e ∉ C := fun h => (mem_sdiff.1 (hC h)).2 hen
    refine ⟨insert e C, insert_subset he (hC.trans sdiff_subset), ?_, ?_⟩
    · intro f hf f' hf' u hu hu'
      rcases mem_insert.1 hf with rfl | hf <;> rcases mem_insert.1 hf' with h | hf'
      · exact h.symm
      · exact absurd hu' (far _ hf' u hu)
      · exact absurd hu (far _ hf u (h ▸ hu'))
      · exact hd f hf f' hf' u hu hu'
    · rw [card_insert_of_notMem heC]
      have := card_sdiff_add_card_inter E near
      have h4 : #(E ∩ near) ≤ #near := card_le_card inter_subset_right
      omega

end Join
end HyperTours
