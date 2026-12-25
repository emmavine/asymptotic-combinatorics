module

public import HyperTours.Prob.Blocks
public import HyperTours.Prob.Flow

/-!
# Deterministic facts for Lemma 6.2
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours

open Tours Cyc

variable {d : ℕ}

/-- Sum over the edges of the values at the two ends. -/
lemma sum_ends (w : Sym2 (Cube d) → ℝ) (z : Cube d → ℝ) :
    ∑ a : Ed d, w a.ed * (z a.src + z a.tgt) = ∑ v, z v * ∑ i, w s(v, flipAt i v) := by
  have h1 : ∑ v, z v * ∑ i, w s(v, flipAt i v)
      = ∑ v ∈ univ.filter (isEvenV (d := d)), ∑ i, z v * w s(v, flipAt i v)
        + ∑ v ∈ univ.filter (fun v => ¬ isEvenV (d := d) v), ∑ i, z v * w s(v, flipAt i v) := by
    rw [sum_filter_add_sum_filter_not]
    exact sum_congr rfl fun v _ => mul_sum _ _ _
  have h2 : ∑ v ∈ univ.filter (fun v => ¬ isEvenV (d := d) v), ∑ i, z v * w s(v, flipAt i v)
      = ∑ v ∈ univ.filter (isEvenV (d := d)), ∑ i, z (flipAt i v) * w s(v, flipAt i v) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, sum_filter]
    rw [← sum_flip i fun v => if ¬ isEvenV v then z v * w s(v, flipAt i v) else 0]
    refine sum_congr rfl fun v _ => ?_
    simp only [isEvenV_flipAt, not_not, flipAt_flipAt]
    rw [Sym2.eq_swap]
  have h3 : ∀ F : Cube d → Fin d → ℝ,
      ∑ a : Ed d, F a.src a.2 = ∑ v ∈ univ.filter (isEvenV (d := d)), ∑ i, F v i := by
    intro F
    rw [Fintype.sum_prod_type]
    exact (sum_subtype (univ.filter (isEvenV (d := d))) (fun x => by simp)
      (fun x => ∑ i, F x i)).symm
  rw [h1, h2, ← h3 (fun v i => z v * w s(v, flipAt i v)),
    ← h3 (fun v i => z (flipAt i v) * w s(v, flipAt i v)), ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by
    change w a.ed * (z a.src + z a.tgt) = z a.src * w a.ed + z a.tgt * w a.ed
    ring

noncomputable def sg (v : Cube d) : ℝ := if isEvenV v then 1 else -1

lemma sum_diff (w : Sym2 (Cube d) → ℝ) (z : Cube d → ℝ) :
    ∑ a : Ed d, w a.ed * (z a.src - z a.tgt)
      = ∑ v, sg v * z v * ∑ i, w s(v, flipAt i v) := by
  rw [← sum_ends w fun v => sg v * z v]
  refine sum_congr rfl fun a _ => ?_
  have h1 : isEvenV a.src := a.1.2
  have h2 : ¬ isEvenV a.tgt := by
    unfold Ed.tgt; rw [isEvenV_flipAt, not_not]; exact h1
  unfold sg
  rw [if_pos h1, if_neg h2]; ring

/-- The number of edges of `S` at a vertex, direction by direction. -/
lemma card_incident {S : Finset (Sym2 (Cube d))} (hS : ∀ e ∈ S, e ∈ (Q d).edgeSet) (v : Cube d) :
    (#{e ∈ S | v ∈ e} : ℝ) = ∑ i, if s(v, flipAt i v) ∈ S then (1:ℝ) else 0 := by
  rw [sum_boole]
  congr 1
  have h : S.filter (fun e => v ∈ e)
      = (univ.filter fun i => s(v, flipAt i v) ∈ S).image fun i => s(v, flipAt i v) := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv
      obtain ⟨i, hi⟩ := (adj_iff_update v y).1 (hS _ he)
      have hy : y = flipAt i v := hi
      exact ⟨i, hy ▸ he, by rw [hy]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, Sym2.mem_mk_left _ _⟩
  rw [h, card_image_of_injective]
  intro i j hij
  exact flipAt_inj (Sym2.congr_right.1 hij)

/-- A sum over the edges of the cube of the indicator of a set of edges. -/
lemma sum_ed_mem {S : Finset (Sym2 (Cube d))} (hS : ∀ e ∈ S, e ∈ (Q d).edgeSet) (F : Sym2 (Cube d) → ℝ) :
    ∑ a : Ed d, (if a.ed ∈ S then F a.ed else 0) = ∑ e ∈ S, F e := by
  have himg : S ⊆ univ.image (Ed.ed (d := d)) := by
    intro e he
    have h := hS e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, hi⟩ := (adj_iff_update u v).1 h
      have hv : v = flipAt i u := hi
      refine mem_image.2 ?_
      by_cases hu : isEvenV u
      · exact ⟨(⟨u, hu⟩, i), mem_univ _, by rw [hv]; rfl⟩
      · have hv' : isEvenV v := by rw [hv, isEvenV_flipAt]; exact hu
        refine ⟨(⟨v, hv'⟩, i), mem_univ _, ?_⟩
        change s(v, flipAt i v) = s(u, v)
        rw [hv, flipAt_flipAt, Sym2.eq_swap]
  rw [← sum_image (s := univ) (g := Ed.ed) (f := fun e => if e ∈ S then F e else 0)
    fun a _ b _ h => ed_injective h]
  rw [sum_ite_mem, inter_eq_right.2 himg]

/-- The number of vertices of an admissible reservation. -/
lemma card_verts_adm {P : Params} {R : Finset (Sym2 (Cube d))} (hR : Admissible P d R) :
    (d:ℝ) * #(vertsOf R) ≤ 2 ^ d * (d:ℝ) ^ P.ν := by
  have h1 : ∀ v : Cube d, (∑ i, if flipAt i v ∈ vertsOf R then (1:ℝ) else 0) ≤ (d:ℝ) ^ P.ν := by
    intro v
    rw [sum_boole]
    refine le_trans (Nat.cast_le.2 ?_) (hR.near v)
    refine card_le_card_of_injOn (fun j => flipAt j v) (fun j hj => ?_) fun j _ j' _ h => ?_
    · rw [mem_coe, mem_filter] at hj
      rw [mem_coe, mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨(adj_iff_update _ _).2 ⟨j, rfl⟩, hj.2⟩
    · exact flipAt_inj h
  have h2 : ∑ v : Cube d, ∑ i, (if flipAt i v ∈ vertsOf R then (1:ℝ) else 0)
      = d * #(vertsOf R) := by
    rw [sum_comm]
    have : ∀ i : Fin d, ∑ v : Cube d, (if flipAt i v ∈ vertsOf R then (1:ℝ) else 0)
        = #(vertsOf R) := by
      intro i
      rw [sum_flip i fun v => if v ∈ vertsOf R then (1:ℝ) else 0, sum_boole, filter_univ_mem]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← h2]
  refine (sum_le_sum fun v _ => h1 v).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_fun]; norm_num

/-- In an admissible reservation every vertex of `V(R)` has one edge. -/
lemma deg_adm {P : Params} {R : Finset (Sym2 (Cube d))} (hR : Admissible P d R) (v : Cube d) :
    #{e ∈ R | v ∈ e} = if v ∈ vertsOf R then 1 else 0 := by
  split_ifs with h
  · obtain ⟨-, e, he, hv⟩ := mem_filter.1 h
    exact le_antisymm (hR.matching v) (card_pos.2 ⟨e, mem_filter.2 ⟨he, hv⟩⟩)
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun e he hv => h (mem_filter.2 ⟨mem_univ _, e, he, hv⟩)

lemma card_verts_eq {P : Params} {R : Finset (Sym2 (Cube d))} (hR : Admissible P d R) :
    #(vertsOf R) = 2 * #R := by
  have h1 : ∑ v : Cube d, #{e ∈ R | v ∈ e} = #(vertsOf R) := by
    rw [sum_congr rfl fun v _ => deg_adm hR v, sum_boole, filter_univ_mem, Nat.cast_id]
  have h2 : ∑ v : Cube d, #{e ∈ R | v ∈ e} = ∑ e ∈ R, #{v : Cube d | v ∈ e} := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∀ e ∈ R, #{v : Cube d | v ∈ e} = 2 := by
    intro e he
    have h := hR.edges e he
    induction e using Sym2.ind with
    | _ a b =>
      have : ({v | v ∈ s(a, b)} : Finset (Cube d)) = {a, b} := by
        ext v; simp
      rw [this, card_pair ((SimpleGraph.mem_edgeSet _).1 h).ne]
  rw [← h1, h2, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

/-- `∑_{i < n} H 2^i 1_{H 2^i < a} ≤ 2 a`. -/
lemma sum_dyadic_lt {H a : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) (n : ℕ) :
    ∑ i ∈ range n, (if H * 2 ^ i < a then H * 2 ^ i else 0) ≤ 2 * a := by
  have h : ∀ n, (∑ i ∈ range n, (if H * 2 ^ i < a then H * 2 ^ i else 0) ≤ 2 * a) ∧
      ∑ i ∈ range n, (if H * 2 ^ i < a then H * 2 ^ i else 0) ≤ H * 2 ^ n - H := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have h0 : 0 ≤ H * 2 ^ n := by positivity
      split_ifs with c
      · constructor <;> linarith [ih.2]
      · rw [add_zero]; exact ⟨ih.1, by linarith [ih.2]⟩
  exact (h n).1

end HyperTours
