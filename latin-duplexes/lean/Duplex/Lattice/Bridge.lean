module

public import Duplex.Lattice.Powers
public import Duplex.Plan.Setup

@[expose] public section

/-!
# The frame of a set of centres, smaller domains, and longer lists

The frame `ofCentres` has the probabilities proportional to the mean number of letters in a uniform centre. The file also compares the
sections of two domains, the lists of different lengths, and gives the dimension of the plane on the dense domain.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense Scales

noncomputable section

variable {n : ℕ}

namespace Frame

/-! ## Centres -/

/-- The frame with dense domain `D`, other cells `S`, supplementary letters `sup`, and the probabilities given by the centres `F₀`. -/
def ofCentres (L : Square n) (act sup : Finset (Letter n)) (D S F₀ : Finset (Cell n)) : Frame n where
  L := L
  act := act
  sup := sup
  D := D
  C := D ∪ S
  μ v e := Plan.prob L F₀ e / Plan.mass L F₀ S sup v

section Centres

variable {L : Square n} {act sup : Finset (Letter n)} {D S F₀ : Finset (Cell n)} {ρ : Cell n → ℝ} {g κ : ℝ}

theorem own_eq_single (hD : Duplex.Dense L act D ρ g) (disj : Disjoint act sup) (letters : ∀ e ∈ S, latin L e ⊆ act ∪ sup)
    {v : Letter n} (hv : v ∈ sup) : (ofCentres L act sup D S F₀).own v = Plan.single L S sup v := by
  have hva : v ∉ act := fun h => disjoint_left.mp disj h hv
  ext e
  rw [mem_own, Plan.mem_single]
  constructor
  · rintro ⟨h1, h2, h3⟩
    change e ∈ D ∪ S at h1
    change v ∈ latin L e at h2
    refine ⟨(mem_union.mp h1).resolve_left fun h => hva (hD.inside e h h2), ?_⟩
    ext w
    rw [mem_inter, mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ ⟨h2, hv⟩⟩
    by_contra hne
    exact disjoint_left.mp disj (h3 w h.1 hne) h.2
  · rintro ⟨h1, h2⟩
    have h3 : v ∈ latin L e ∩ sup := h2 ▸ mem_singleton_self v
    refine ⟨mem_union_right _ h1, (mem_inter.mp h3).1, fun w hw hne => ?_⟩
    refine (mem_union.mp (letters e h1 hw)).resolve_right fun h => hne ?_
    exact mem_singleton.mp (h2 ▸ mem_inter.mpr ⟨hw, h⟩)

/-- **The hypotheses on the frame of a set of centres**: each supplementary letter has mass at least one. -/
theorem valid_ofCentres (hD : Duplex.Dense L act D ρ g) (disj : Disjoint act sup) (letters : ∀ e ∈ S, latin L e ⊆ act ∪ sup)
    (hm : ∀ v ∈ sup, 1 ≤ Plan.mass L F₀ S sup v) (hp : ∀ e ∈ S, Plan.prob L F₀ e ≤ κ / n) :
    (ofCentres L act sup D S F₀).Valid ρ g κ where
  dense := hD
  disj := disj
  sub := subset_union_left
  letters e he := by
    rcases mem_union.mp he with h | h
    · exact (hD.inside e h).trans subset_union_left
    · exact letters e h
  nonneg v hv e _ := div_nonneg (Plan.prob_nonneg e) (zero_le_one.trans (hm v hv))
  mass v hv := by
    rw [own_eq_single hD disj letters hv]
    change ∑ e ∈ _, Plan.prob L F₀ e / Plan.mass L F₀ S sup v = 1
    rw [← sum_div, ← Plan.mass, div_self (by linarith [hm v hv])]
  atom v hv e he := by
    rw [own_eq_single hD disj letters hv] at he
    exact (div_le_self (Plan.prob_nonneg e) (hm v hv)).trans (hp e (Plan.mem_single.mp he).1)

/-- The means, in the form used for the choice of the weights. -/
theorem plane_mean_centres (hD : Duplex.Dense L act D ρ g) (disj : Disjoint act sup)
    (letters : ∀ e ∈ S, latin L e ⊆ act ∪ sup) (hm : ∀ v ∈ sup, 1 ≤ Plan.mass L F₀ S sup v)
    (hp : ∀ e ∈ S, Plan.prob L F₀ e ≤ κ / n) {δ : ℕ → Cell n → ℝ} {p : ℕ} {B : ℝ} {z : Cell n → ℝ}
    (hz : z ∈ (ofCentres L act sup D S F₀).plane δ p B) {v : Letter n} (hv : v ∈ sup) :
    ∑ e ∈ Plan.single L S sup v, Plan.prob L F₀ e * z e = 0 := by
  have h1 := (valid_ofCentres hD disj letters hm hp).plane_mean hz hv
  rw [own_eq_single hD disj letters hv] at h1
  have h2 : ∑ e ∈ Plan.single L S sup v, Plan.prob L F₀ e / Plan.mass L F₀ S sup v * z e = 0 := h1
  have h3 : Plan.mass L F₀ S sup v ≠ 0 := by linarith [hm v hv]
  calc _ = Plan.mass L F₀ S sup v * ∑ e ∈ Plan.single L S sup v, Plan.prob L F₀ e / Plan.mass L F₀ S sup v * z e := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by field_simp
    _ = 0 := by rw [h2, mul_zero]

end Centres

/-! ## Smaller domains and longer lists -/

variable {F F' : Frame n} {ρ ρ' : Cell n → ℝ} {g g' κ κ' : ℝ}

/-- The section of a smaller domain forgets the section of the larger one. -/
theorem Valid.sect_sect_of_sub (h : F.Valid ρ g κ) (hC : F.C ⊆ F'.C) (hL : F.L = F'.L) (z : Cell n → ℝ) :
    F.sect (F'.sect z) = F.sect z :=
  (h.sect_eq_of_add (b := F'.spot z) fun e he => by rw [hL]; exact eq_sect_add (hC he) z).symm

/-- An integer combination of a list is one of every longer list. -/
theorem icomb_extend {p p' : ℕ} (hp : p ≤ p') {δ δ' : ℕ → Cell n → ℝ} (hδ : ∀ j < p, δ' j = δ j) (a : Fin p → ℤ) :
    ∃ a' : Fin p' → ℤ, icomb δ' p' a' = icomb δ p a := by
  let b (j : ℕ) : ℤ := if h : j < p then a ⟨j, h⟩ else 0
  refine ⟨fun j => b j, ?_⟩
  have h1 : icomb δ p a = ∑ j ∈ range p, (b j : ℝ) • δ j := by
    rw [icomb_apply, ← Fin.sum_univ_eq_sum_range fun j => (b j : ℝ) • δ j]
    exact sum_congr rfl fun j _ => by simp [b]
  have h2 : icomb δ' p' (fun j => b j) = ∑ j ∈ range p', (b j : ℝ) • δ' j := by
    rw [icomb_apply, ← Fin.sum_univ_eq_sum_range fun j => (b j : ℝ) • δ' j]
  rw [h1, h2, ← sum_subset (range_subset_range.mpr hp) fun j _ hj => by
    have : b j = 0 := dif_neg fun h => hj (mem_range.mpr h)
    rw [this, Int.cast_zero, zero_smul]]
  exact sum_congr rfl fun j hj => by rw [hδ j (mem_range.mp hj)]

/-- **A small member of the lattice of an earlier domain** is small for the last one, and belongs to its plane. -/
theorem Valid.restrict_mem (h : F.Valid ρ g κ) (hC : F.C ⊆ F'.C) (hL : F.L = F'.L) {p p' : ℕ} (hp : p ≤ p')
    {δ δ' : ℕ → Cell n → ℝ} (hδ : ∀ j < p, δ' j = δ j) {a : Fin p → ℤ} {B : ℝ} (ha : qnorm F'.L F'.C (icomb δ p a) ≤ B) :
    ∃ a' : Fin p' → ℤ, icomb δ' p' a' = icomb δ p a ∧ qnorm F.L F.C (icomb δ' p' a') ≤ B ∧
      F.sect (F'.sect (icomb δ p a)) = F.sect (icomb δ' p' a') ∧ F.sect (icomb δ' p' a') ∈ F.plane δ' p' B := by
  obtain ⟨a', h1⟩ := icomb_extend hp hδ a
  have h2 : qnorm F.L F.C (icomb δ' p' a') ≤ B := by rw [h1, hL]; exact (qnorm_mono hC _).trans ha
  exact ⟨a', h1, h2, by rw [h.sect_sect_of_sub hC hL, h1], sect_mem_plane h2⟩

/-- If the values of the plane on the dense domain are on a line, they are multiples of its generator. -/
theorem exists_multiple {δ : ℕ → Cell n → ℝ} {p : ℕ} {B : ℝ} {k : Cell n → ℝ}
    (hP : (F.plane δ p B).map F.onD ≤ Submodule.span ℝ {k}) {z : Cell n → ℝ} (hz : z ∈ F.plane δ p B) :
    ∃ c : ℝ, ∀ e ∈ F.D, z e = c * k e := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP ⟨z, hz, rfl⟩)
  refine ⟨c, fun e he => ?_⟩
  have h1 := congrFun hc e
  change c * k e = (if e ∈ F.D then z e else 0) at h1
  rw [h1, if_pos he]

end Frame

namespace Stage

variable {F : Frame n} {E : Exps} {η Q c v g s : ℝ} {J : ℕ} {hot : Finset (Letter n)} {ρ : Cell n → ℝ} {φ : ℕ → Phase n}
  {δ : ℕ → Cell n → ℝ} {p : ℕ}

/-- **The plane on the dense domain**, from the classification of the small lifts of norm at most `T`. -/
theorem plane_onD (h : Stage F E η Q c v J hot ρ g φ δ p) {C₀ : Finset (Cell n)} (hC : Chain F.L C₀ (height E n) φ δ p)
    (T : Test F.L C₀ δ p (Scales.tiny n)) (hs : E.s₀ ≤ s) (hk : F.C ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds F.C)
    (P : Submodule ℝ (Cell n → ℝ)) {t : ℝ} (ht : n ^ᵣ (1 + E.γ + η) ≤ t)
    (hP : ∀ (θ : Phase n) (z : Cell n → ℝ), Lift F.L F.D (1 / 100) θ z → norm₁ F.D z ≤ t → proj F.L F.act F.D z ∈ P) :
    (F.plane δ p (n ^ᵣ (1 + E.γ))).map F.onD ≤ P := by
  have hη := h.margin
  refine h.valid.plane_onD h.isLift P hP ((h.large.absorb ?_ le_rfl).trans ht) fun a ha e he =>
    (h.small_sup hC T hk hT a ha e).trans ?_
  · linarith [h.const₃, h.valid.dense.boundP_pos]
  · rw [one_div (100 : ℝ)]
    exact h.large.le_inv_const (by linarith [h.Q_large]) (by norm_num) (by expo E)

end Stage

end

end Duplex.Lattice
