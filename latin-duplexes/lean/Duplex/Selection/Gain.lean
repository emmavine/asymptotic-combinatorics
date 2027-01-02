module

public import Duplex.Selection.Multiples

@[expose] public section

/-!
# The drop of the norm after a reduction of the centres

The second alternative of the selection gives a function of the plane which is almost constant on the cells of each supplementary
letter, for many centres. On the domain of these centres its distance to the additive functions is smaller by a power of `n`.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P P' : Pop n}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ}

/-- The constants `m` at the supplementary letters, and zero elsewhere. -/
def level (Z : Finset (Letter n)) (m : Letter n → ℝ) (v : Letter n) : ℝ := if v ∈ Z then m v else 0

/-- The cost of a cell outside the core. -/
def toll (L : Square n) (S : Finset (Cell n)) (Z : Finset (Letter n)) (m : Letter n → ℝ) (z : Cell n → ℝ) (e : Cell n) : ℝ :=
  if e ∈ Plan.free L S Z then |z e| else |z e - add L (level Z m) e|

theorem toll_nonneg (S : Finset (Cell n)) (Z : Finset (Letter n)) (m : Letter n → ℝ) (z : Cell n → ℝ) (e : Cell n) :
    0 ≤ toll L S Z m z e := by
  unfold toll
  split_ifs <;> exact abs_nonneg _

theorem level_single {S : Finset (Cell n)} {Z : Finset (Letter n)} (m : Letter n → ℝ) {v : Letter n} {e : Cell n}
    (he : e ∈ Plan.single L S Z v) : add L (level Z m) e = m v := by
  have h1 := (Plan.mem_single.mp he).2
  have h2 : v ∈ latin L e ∩ Z := h1 ▸ mem_singleton_self v
  have h3 : ∀ w ∈ latin L e, w ≠ v → level Z m w = 0 := fun w hw hne => if_neg fun hZ =>
    hne (mem_singleton.mp (h1 ▸ mem_inter.mpr ⟨hw, hZ⟩))
  rw [add_apply, cellSum, sum_eq_single v h3 fun hn => (hn (mem_inter.mp h2).1).elim]
  exact if_pos (mem_inter.mp h2).2

/-- The costs, summed with the weights of one centre. -/
theorem toll_centre (S : Finset (Cell n)) (Z : Finset (Letter n)) (m : Letter n → ℝ) (z : Cell n → ℝ) (f : Cell n) :
    ∑ e ∈ S, Plan.common L f e * toll L S Z m z e = ∑ e ∈ Plan.free L S Z, Plan.common L f e * |z e| +
      ∑ v ∈ Z, ∑ e ∈ Plan.single L S Z v, Plan.common L f e * |z e - m v| := by
  rw [Plan.split_sum (L := L) (Z := Z)]
  congr 1
  · exact sum_congr rfl fun e he => by rw [toll, if_pos he]
  · exact sum_congr rfl fun v _ => sum_congr rfl fun e he => by rw [toll, if_neg (Plan.not_free he), level_single m he]

/-- **The drop.** -/
theorem drop_small (hP : Sizes K E P) (H : Setting K E η Q J h) {z : Cell n → ℝ} {m : Letter n → ℝ}
    (h1 : ∑ e ∈ main K P, |z e| ≤ 7 * n / (n ^ᵣ E.l) ^ 3) (h2 : ∑ v ∈ extra K P, |m v| ≤ 5 * (n ^ᵣ E.l) ^ 2)
    {C : Finset (Cell n)} (hC : C ⊆ dom K P) {F' : Finset (Cell n)}
    (h3 : ∀ f ∈ F', ∑ e ∈ Plan.free L (side K P) (extra K P), Plan.common L f e * |z e| +
      ∑ v ∈ extra K P, ∑ e ∈ Plan.single L (side K P) (extra K P) v, Plan.common L f e * |z e - m v| ≤ 87 / (n ^ᵣ E.l) ^ 4)
    (h4 : ∀ e ∈ C, e ∉ main K P → n ^ᵣ (1 - E.u) ≤ ∑ f ∈ F', Plan.common L f e) :
    qnorm L C z ≤ n ^ᵣ (1 - 3 * E.l + 2 * η) := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hQ := H.Q_large
  have hn := hL.n_pos
  set S := side K P
  set Z := extra K P
  let y := toll L S Z m z
  have hy : ∀ e, 0 ≤ y e := toll_nonneg S Z m z
  -- the costs on the other cells
  have h5 : ∑ e ∈ C \ main K P, y e ≤ n ^ᵣ (1 - 3 * E.l + η) := by
    have h6 : n ^ᵣ (1 - E.u) * ∑ e ∈ C \ main K P, y e ≤ ∑ f ∈ F', ∑ e ∈ S, Plan.common L f e * y e := by
      rw [sum_comm, mul_sum]
      refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ =>
        sum_nonneg fun f _ => mul_nonneg (Plan.common_nonneg _ _) (hy e))
      · obtain ⟨h7, h8⟩ := mem_sdiff.mp he
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h4 e h7 h8) (hy e)
      · obtain ⟨h7, h8⟩ := mem_sdiff.mp he
        exact (mem_union.mp (hC h7)).resolve_left h8
    have h7 : ∑ f ∈ F', ∑ e ∈ S, Plan.common L f e * y e ≤ n ^ᵣ 2 * (87 * n ^ᵣ (-4 * E.l)) := by
      have h8 : (87 : ℝ) / (n ^ᵣ E.l) ^ 4 = 87 * n ^ᵣ (-4 * E.l) := by
        rw [hL.pow, div_eq_mul_inv, hL.inv]
        congr 2
        push_cast
        ring
      refine (sum_le_sum fun f hf => (toll_centre S Z m z f).le.trans ((h3 f hf).trans h8.le)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by have := hL.pos (-4 * E.l); positivity)
      have h9 := card_le_univ F'
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h9
      have h10 := hL.npow 2
      push_cast at h10
      rw [← h10]
      exact_mod_cast h9
    have h8 := h6.trans h7
    rw [← le_div_iff₀' (hL.pos _)] at h8
    refine h8.trans (hL.le_div (a := 2 - 4 * E.l + η) ?_ le_rfl (by expo E))
    refine hL.le_mul le_rfl (hL.absorb (b := -4 * E.l + η) (by linarith) le_rfl) ?_ (by linarith)
    have := hL.pos (-4 * E.l)
    positivity
  -- the constants on the free cells
  have h6 : ∑ e ∈ Plan.free L S Z, add L (fun v => |level Z m v|) e ≤ n ^ᵣ (1 - 3 * E.l) := by
    have h7 : ∑ e ∈ Plan.free L S Z, add L (fun v => |level Z m v|) e = ∑ v ∈ Z, |m v| * deg L (Plan.free L S Z) v := by
      have h8 := swap (L := L) (Plan.free L S Z) fun _ v => |level Z m v|
      change ∑ e ∈ Plan.free L S Z, ∑ v ∈ latin L e, |level Z m v| = _
      rw [h8, ← sum_subset (subset_univ Z) fun v _ hv => by simp [level, hv]]
      refine sum_congr rfl fun v hv => ?_
      rw [sum_const, nsmul_eq_mul, level, if_pos hv, mul_comm]
      rfl
    rw [h7]
    refine (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (Sizes.free_degree H S hv) (abs_nonneg _)).trans ?_
    rw [← sum_mul]
    refine hL.le_mul (a := 2 * E.l + η) (h2.trans ?_) le_rfl (hL.pos _).le (by expo E)
    rw [hL.pow]
    push_cast
    exact hL.absorb (by linarith) le_rfl
  have h7 : ∑ e ∈ main K P, |z e| ≤ n ^ᵣ (1 - 3 * E.l + η) := by
    refine h1.trans ?_
    rw [hL.pow]
    refine hL.le_div (a := 1 + η) ?_ le_rfl (by push_cast; linarith)
    have := hL.absorb (C := 7) (a := 1) (b := 1 + η) (by linarith) le_rfl
    rwa [← hL.self] at this
  -- conclusion
  have habs (e : Cell n) : 0 ≤ add L (fun v => |level Z m v|) e := by
    rw [add_apply]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have h8 : ∀ e ∈ C, |(z - add L (level Z m)) e| ≤ (if e ∈ main K P then |z e| else 0) +
      (if e ∈ C \ main K P then y e else 0) + if e ∈ Plan.free L S Z then add L (fun v => |level Z m v|) e else 0 := fun e he => by
    have h9 : |add L (level Z m) e| ≤ add L (fun v => |level Z m v|) e := by
      rw [add_apply, add_apply]
      exact abs_sum_le_sum_abs _ _
    have h10 := habs e
    rw [Pi.sub_apply]
    by_cases h11 : e ∈ main K P
    · have h12 : add L (level Z m) e = 0 := sum_eq_zero fun v hv => if_neg fun hZ =>
        (mem_compl.mp (mem_sdiff.mp hZ).1) (H.valid.dense.inside e (mem_main.mp h11).1 hv)
      rw [if_pos h11, if_neg fun h => (mem_sdiff.mp h).2 h11, h12, sub_zero]
      split_ifs <;> linarith
    · rw [if_neg h11, if_pos (mem_sdiff.mpr ⟨he, h11⟩)]
      by_cases h12 : e ∈ Plan.free L S Z
      · simp only [y, toll]
        rw [if_pos h12, if_pos h12]
        linarith [abs_sub (z e) (add L (level Z m) e)]
      · simp only [y, toll]
        rw [if_neg h12, if_neg h12]
        linarith
  have hsum (T : Finset (Cell n)) {w : Cell n → ℝ} (hw : ∀ e ∈ T, 0 ≤ w e) : ∑ e ∈ C, (if e ∈ T then w e else 0) ≤ ∑ e ∈ T, w e := by
    rw [sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun e he _ => hw e he
  refine (qnorm_le z (level Z m)).trans ((sum_le_sum h8).trans ?_)
  rw [sum_add_distrib, sum_add_distrib]
  have h9 := hsum (main K P) (w := fun e => |z e|) fun _ _ => abs_nonneg _
  have h10 := hsum (C \ main K P) (w := y) fun e _ => hy e
  have h11 := hsum (Plan.free L S Z) (w := add L (fun v => |level Z m v|)) fun e _ => habs e
  have h12 : 3 * n ^ᵣ (1 - 3 * E.l + η) ≤ n ^ᵣ (1 - 3 * E.l + 2 * η) := hL.absorb (by linarith) (by linarith)
  have h13 := hL.mono (a := 1 - 3 * E.l) (b := 1 - 3 * E.l + η) (by linarith)
  linarith

/-- The norm of a member of the plane, from below. -/
theorem plane_large (hP : Sizes K E P) (H : Setting K E η Q J h) (hc : Chain L (dom K P) (height E n) φ δ p)
    {z : Cell n → ℝ} (hz : z ∈ small K E P δ p) (h1 : (n : ℝ) ≤ ∑ e ∈ main K P ∪ side K P, |z e|) :
    n ^ᵣ (1 - E.u / 2 - 2 * η) ≤ qnorm L (dom K P) z := by
  have st := hP.stage H hc
  have h2 := st.sect_one z
  rw [st.valid.sect_plane hz] at h2
  have h3 : (n : ℝ) ≤ n ^ᵣ (atom E η + η) * qnorm L (dom K P) z := h1.trans h2
  rw [← div_le_iff₀' (H.large.pos _)] at h3
  refine le_trans ?_ h3
  nth_rw 2 [H.large.self]
  rw [H.large.div]
  exact H.large.mono (by unfold atom; linarith)

/-- **The drop, relative to the old norm.** -/
theorem drop_ratio (H : Setting K E η Q J h) {C : Finset (Cell n)} {z : Cell n → ℝ} {x : ℝ} (h1 : qnorm L C z ≤ n ^ᵣ (1 - 3 * E.l + 2 * η))
    (h2 : n ^ᵣ (1 - E.u / 2 - 2 * η) ≤ x) : qnorm L C z ≤ n ^ᵣ (-E.l) * x := by
  have hη := H.margin
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (H.large.pos _).le))
  rw [H.large.mul]
  exact H.large.mono (by expo E)

end

end Duplex.Selection
