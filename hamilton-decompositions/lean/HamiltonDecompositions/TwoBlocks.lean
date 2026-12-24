module

public import HamiltonDecompositions.SmallDegrees
public import HamiltonDecompositions.Consistency

/-!
# Two small blocks: `E_Q f_b(H₁) f_b(H₂) → 1`

Port of `SmallBlocks/TwoBlocks.lean` of the project `oneFactorizations`. The statements about the relabelling of the
vertices (`regs_comap`, `sum_disjoint_comap`) and the disjointness of two regular graphs after a random relabelling
(`card_disjoint_bounds`) are used as they are, at the degree `2b`. The pointwise number of Hamilton cycles of an almost
complete graph is `SmallDeg.reg_avoid`.
-/

@[expose] public section

namespace HamiltonDecompositions.TwoBlk

open Finset Equiv Filter
open OneFactorizations (regs Emu)
open OneFactorizations.SmallBlocks (regs_comap comap_comap_symm sum_disjoint_comap)
open OneFactorizations.Common (nb card_disjoint_bounds)
open HamiltonDecompositions.SmallDeg (reg_avoid zbar_bounds facts_bounds mean_bounds er)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {n b N k : ℕ}

lemma col_eq_fiber (k : ℕ) (G : SimpleGraph (Fin N)) :
    Col k G = ((facts N k).filter fun F => union F = G).card := by
  unfold Col facts; rw [filter_filter]

/-! ## The sequential law through `l` colours -/

lemma sum_range_two_mul (l : ℕ) : ∑ i ∈ range l, (2 * (i : ℝ)) = (l : ℝ) * (l - 1) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih]; push_cast; ring

lemma qW_bounds {l : ℕ} (hl : 100 * (2 * l + 1) ≤ N) (hA : (0 : ℝ) < (hams N).card)
    {σ : Fin l → SimpleGraph (Fin N)} (hσ : IsPartial σ) :
    Real.exp ((l : ℝ) * (l - 1) - l * er N l) / ((hams N).card : ℝ) ^ l ≤ qW σ ∧
      qW σ ≤ Real.exp ((l : ℝ) * (l - 1) + l * er N l) / ((hams N).card : ℝ) ^ l := by
  set A : ℝ := ((hams N).card : ℝ) with hAdef
  have hZ : ∀ i : Fin l, Real.exp (2 * ((i : ℕ) : ℝ) - er N l) / A ≤ (Z (rem (pre σ i)) : ℝ)⁻¹ ∧
      (Z (rem (pre σ i)) : ℝ)⁻¹ ≤ Real.exp (2 * ((i : ℕ) : ℝ) + er N l) / A := by
    intro i
    have h := reg_avoid (K := l) (i := (i : ℕ)) i.isLt.le hl (union_mem_regs (isPartial_pre hσ i).two)
    change _ ≤ (Z (rem (pre σ i)) : ℝ) ∧ (Z (rem (pre σ i)) : ℝ) ≤ _ at h
    rw [← hAdef] at h
    have h0 : (0 : ℝ) < Z (rem (pre σ i)) := by exact_mod_cast Z_pre_pos hσ i
    have e : ∀ x : ℝ, Real.exp x / A = (Real.exp (-x) * A)⁻¹ := by
      intro x; rw [Real.exp_neg]; field_simp
    rw [e, e]
    constructor
    · refine inv_anti₀ h0 (h.2.trans_eq ?_)
      congr 2; ring
    · refine inv_anti₀ (mul_pos (Real.exp_pos _) hA) (le_trans (le_of_eq ?_) h.1)
      congr 2; ring
  have hprod : ∀ ε : ℝ, ∏ i : Fin l, Real.exp (2 * ((i : ℕ) : ℝ) + ε) / A
      = Real.exp ((l : ℝ) * (l - 1) + l * ε) / A ^ l := by
    intro ε
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
      sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => 2 * (i : ℝ)), sum_range_two_mul, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [qW_eq hσ]
  constructor
  · have h := hprod (-er N l)
    simp only [← sub_eq_add_neg, mul_neg] at h
    rw [← h]
    exact prod_le_prod₀ (fun i _ => div_nonneg (Real.exp_pos _).le hA.le) fun i _ => (hZ i).1
  · rw [← hprod]
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hZ i).2

/-! ## Relabelling the vertices -/

lemma comap_le_comap (π : Perm (Fin N)) {G H : SimpleGraph (Fin N)} (h : Disjoint G H) :
    Disjoint (G.comap π) (H.comap π) :=
  SimpleGraph.disjoint_left.2 fun u v h1 h2 => SimpleGraph.disjoint_left.1 h (π u) (π v) h1 h2

lemma hams_comap (π : Perm (Fin N)) {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) : F.comap π ∈ hams N :=
  mem_hams.2 ⟨regs_comap π (hams_sub hF), ((SimpleGraph.Iso.comap π F).connected_iff).2 (mem_hams.1 hF).2⟩

lemma col_comap_le {k : ℕ} (G : SimpleGraph (Fin N)) (π : Perm (Fin N)) :
    Col k G ≤ Col k (G.comap π) := by
  rw [col_eq_fiber, col_eq_fiber]
  refine card_le_card_of_injOn (fun F i => (F i).comap π) (fun F hF => ?_) (fun F _ F' _ h => ?_)
  · rw [mem_coe, mem_filter, mem_facts] at hF ⊢
    obtain ⟨hF, hG⟩ := hF
    refine ⟨⟨fun i => hams_comap π (hF.1 i), fun i j hij => comap_le_comap π (hF.2 hij)⟩, ?_⟩
    ext u v
    rw [union_adj, SimpleGraph.comap_adj, ← hG, union_adj]
    rfl
  · funext i
    have h1 := congrArg (fun G => SimpleGraph.comap π.symm G) (congrFun h i)
    dsimp only at h1
    rwa [(comap_comap_symm (F i) π).1, (comap_comap_symm (F' i) π).1] at h1

lemma col_comap {k : ℕ} (G : SimpleGraph (Fin N)) (π : Perm (Fin N)) :
    Col k (G.comap π) = Col k G := by
  refine le_antisymm ?_ (col_comap_le G π)
  have := col_comap_le (k := k) (G.comap π) π.symm
  rwa [(comap_comap_symm G π).1] at this

/-! ## The two blocks -/

lemma disjoint_union_iff {F F' : Fin b → SimpleGraph (Fin N)} :
    Disjoint (union F) (union F') ↔ ∀ i j, Disjoint (F i) (F' j) := by
  constructor
  · intro h i j
    exact h.mono (le_unionOn F (mem_univ i)) (le_unionOn F' (mem_univ j))
  · intro h
    refine SimpleGraph.disjoint_left.2 fun u v h1 h2 => ?_
    obtain ⟨i, hi⟩ := (union_adj F u v).1 h1
    obtain ⟨j, hj⟩ := (union_adj F' u v).1 h2
    exact SimpleGraph.disjoint_left.1 (h i j) u v hi hj

/-- Pairs of blocks, grouped by their unions. -/
lemma sum_blocks (g : SimpleGraph (Fin N) → ℝ) :
    ∑ σ ∈ facts N (b + b), g (union (σ ∘ Fin.castAdd b)) * g (union (σ ∘ Fin.natAdd b))
      = ∑ G₁ ∈ regs N (2 * b), ∑ G₂ ∈ regs N (2 * b),
          (if Disjoint G₁ G₂ then ((Col b G₁ : ℝ) * g G₁) * ((Col b G₂ : ℝ) * g G₂) else 0) := by
  have h1 : ∑ σ ∈ facts N (b + b), g (union (σ ∘ Fin.castAdd b)) * g (union (σ ∘ Fin.natAdd b))
      = ∑ F₁ ∈ facts N b, ∑ F₂ ∈ facts N b,
        (if Disjoint (union F₁) (union F₂) then g (union F₁) * g (union F₂) else 0) := by
    unfold facts
    rw [sum_filter, ← (Fin.appendEquiv b b).sum_comp (fun σ => if IsPartial σ then
      g (union (σ ∘ Fin.castAdd b)) * g (union (σ ∘ Fin.natAdd b)) else 0),
      Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun F₁ _ => ?_
    have e1 : ∀ F₂ : Fin b → SimpleGraph (Fin N), Fin.append F₁ F₂ ∘ Fin.castAdd b = F₁ :=
      fun F₂ => funext fun i => Fin.append_left F₁ F₂ i
    have e2 : ∀ F₂ : Fin b → SimpleGraph (Fin N), Fin.append F₁ F₂ ∘ Fin.natAdd b = F₂ :=
      fun F₂ => funext fun i => Fin.append_right F₁ F₂ i
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, e1, e2]
    split_ifs with h₁
    · rw [sum_filter]
      refine sum_congr rfl fun F₂ _ => ?_
      by_cases h₂ : IsPartial F₂
      · rw [if_pos h₂]
        refine if_congr ?_ rfl rfl
        rw [isPartial_append, disjoint_union_iff]
        simp [h₁, h₂]
      · rw [if_neg h₂, if_neg fun h => h₂ (isPartial_append.1 h).2.1]
    · exact sum_eq_zero fun F₂ _ => if_neg fun h => h₁ (isPartial_append.1 h).1
  have maps : ∀ F ∈ facts N b, union F ∈ regs N (2 * b) := fun F hF =>
    union_mem_regs (mem_facts.1 hF).two
  rw [h1, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun G₁ _ => ?_
  have inner : ∀ F₁ ∈ (facts N b).filter (fun F => union F = G₁),
      (∑ F₂ ∈ facts N b, if Disjoint (union F₁) (union F₂) then g (union F₁) * g (union F₂) else 0)
      = ∑ G₂ ∈ regs N (2 * b), (Col b G₂ : ℝ) * (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0) := by
    intro F₁ hF₁
    rw [(mem_filter.1 hF₁).2, ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun G₂ _ => ?_
    rw [col_eq_fiber, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun F₂ hF₂ => by rw [(mem_filter.1 hF₂).2]
  rw [sum_congr rfl inner, sum_const, ← col_eq_fiber, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun G₂ _ => ?_
  split_ifs <;> ring

/-! ## The second moment -/

/-- The second moment of `f_{2k}`. -/
def m2 (n k : ℕ) : ℝ := Emu (2 * n + 1) (2 * k) fun G => ff (2 * n + 1) k G ^ 2

/-- The variance term of `SmallBlock`. -/
def vb (n k : ℕ) : ℝ := Emu (2 * n + 1) (2 * k) fun G => (ff (2 * n + 1) k G - 1) ^ 2

lemma vb_nonneg (n k : ℕ) : 0 ≤ vb n k :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma tendsto_vb (small : SmallBlock) : Tendsto (fun n => vb n (bsize n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k0, h⟩ := small (ε / 2) (by positivity)
  filter_upwards [h, tendsto_bsize.eventually_ge_atTop k0] with n hn hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vb_nonneg _ _)]
  exact lt_of_le_of_lt (hn (bsize n) hk (by omega)) (by linarith)

lemma tendsto_m2 (small : SmallBlock) : Tendsto (fun n => m2 n (bsize n)) atTop (𝓝 1) := by
  set v : ℕ → ℝ := fun n => vb n (bsize n) with hv
  have v0 : ∀ n, 0 ≤ v n := fun n => vb_nonneg _ _
  have tv : Tendsto v atTop (𝓝 0) := tendsto_vb small
  have ts : Tendsto (fun n => Real.sqrt (v n)) atTop (𝓝 0) := by simpa using tv.sqrt
  have bound : ∀ᶠ n in atTop, |m2 n (bsize n) - 1| ≤ v n + 2 * Real.sqrt (v n) := by
    filter_upwards [mul_bsize_le 1] with n hn
    have hM : (0 : ℝ) < (regs (2 * n + 1) (2 * bsize n)).card := card_regs_pos (by omega)
    set s := regs (2 * n + 1) (2 * bsize n) with hs
    set g : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => ff (2 * n + 1) (bsize n) G - 1 with hg
    have key := OneFactorizations.abs_avg_le s g
    have evn : v n = (∑ G ∈ s, g G ^ 2) / s.card := rfl
    rw [← evn] at key
    have h1 : m2 n (bsize n) - 1 = v n + 2 * ((∑ G ∈ s, g G) / s.card) := by
      have e : ∑ G ∈ s, ff (2 * n + 1) (bsize n) G ^ 2
          = (∑ G ∈ s, g G ^ 2) + 2 * (∑ G ∈ s, g G) + s.card := by
        rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun G _ => ?_
        rw [hg, Nat.cast_one]; ring
      unfold m2 Emu
      rw [evn, ← hs, e]
      field_simp
      ring
    have h2 : |(∑ G ∈ s, g G) / s.card| ≤ Real.sqrt (v n) := by
      refine le_trans ?_ key
      rw [abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hM.le
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (v0 n), abs_mul, abs_two]
    linarith
  have h0 : Tendsto (fun n => v n + 2 * Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa using tv.add (ts.const_mul 2)
  have := squeeze_zero_norm' (f := fun n => m2 n (bsize n) - 1) bound h0
  simpa using this.add_const 1

/-! ## The sum over two blocks -/

/-- The sum over the pairs of disjoint `2b`-regular graphs. -/
lemma disjoint_sum_bounds (hb : 1 ≤ b) (hN : 1000 * (2 * b) ^ 2 ≤ N) (h : SimpleGraph (Fin N) → ℝ)
    (h0 : ∀ G, 0 ≤ h G) (hinv : ∀ (G : SimpleGraph (Fin N)) (π : Perm (Fin N)), h (G.comap π) = h G) :
    Real.exp (-(2 * (b : ℝ) ^ 2) - 1600 * (b : ℝ) ^ 4 / N) * (∑ G ∈ regs N (2 * b), h G) ^ 2 ≤
        ∑ G₁ ∈ regs N (2 * b), ∑ G₂ ∈ regs N (2 * b), (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) ∧
      ∑ G₁ ∈ regs N (2 * b), ∑ G₂ ∈ regs N (2 * b), (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) ≤
        Real.exp (-(2 * (b : ℝ) ^ 2) + 1600 * (b : ℝ) ^ 4 / N) * (∑ G ∈ regs N (2 * b), h G) ^ 2 := by
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrel := sum_disjoint_comap (N := N) (k := 2 * b) h hinv
  set D := ∑ G₁ ∈ regs N (2 * b), ∑ G₂ ∈ regs N (2 * b), (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) with hD
  have hb2 : ∀ G ∈ regs N (2 * b), ∀ v, (nb G v).card = 2 * b := by
    intro G hG v
    rw [← mem_regs.1 hG v]
    unfold nb
    congr
  have est : ∀ G₁ ∈ regs N (2 * b), ∀ G₂ ∈ regs N (2 * b),
      Real.exp (-(2 * (b : ℝ) ^ 2) - 1600 * (b : ℝ) ^ 4 / N) * (N.factorial : ℝ) ≤
          (((univ : Finset (Perm (Fin N))).filter fun π =>
            ∀ p q, G₂.Adj p q → ¬ G₁.Adj (π p) (π q)).card : ℝ) ∧
        (((univ : Finset (Perm (Fin N))).filter fun π =>
            ∀ p q, G₂.Adj p q → ¬ G₁.Adj (π p) (π q)).card : ℝ) ≤
          Real.exp (-(2 * (b : ℝ) ^ 2) + 1600 * (b : ℝ) ^ 4 / N) * (N.factorial : ℝ) := by
    intro G₁ h1 G₂ h2
    have h := card_disjoint_bounds (G := G₁) (H := G₂) (b := 2 * b) (hb2 G₁ h1) (hb2 G₂ h2) (by omega)
      (by rw [Fintype.card_fin]; exact hN)
    simp only [Fintype.card_fin] at h
    have e1 : ((2 * b : ℕ) : ℝ) ^ 2 / 2 = 2 * (b : ℝ) ^ 2 := by push_cast; ring
    have e2 : 100 * ((2 * b : ℕ) : ℝ) ^ 4 / N = 1600 * (b : ℝ) ^ 4 / N := by push_cast; ring
    rw [e1, e2] at h
    constructor
    · refine h.1.trans (le_of_eq ?_)
      congr
    · refine le_trans (le_of_eq ?_) h.2
      congr
  have sq : (∑ G ∈ regs N (2 * b), h G) ^ 2 = ∑ G₁ ∈ regs N (2 * b), ∑ G₂ ∈ regs N (2 * b), h G₁ * h G₂ := by
    rw [pow_two, sum_mul_sum]
  have h00 : ∀ G₁ G₂, 0 ≤ h G₁ * h G₂ := fun G₁ G₂ => mul_nonneg (h0 _) (h0 _)
  constructor
  · refine le_of_mul_le_mul_left ?_ hfac
    rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
    refine sum_le_sum fun G₁ h1 => ?_
    rw [mul_sum]
    refine sum_le_sum fun G₂ h2 => ?_
    have this := mul_le_mul_of_nonneg_left (est G₁ h1 G₂ h2).1 (h00 G₁ G₂)
    refine le_trans (le_of_eq (by ring)) this
  · refine le_of_mul_le_mul_left ?_ hfac
    rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
    refine sum_le_sum fun G₁ h1 => ?_
    rw [mul_sum]
    refine sum_le_sum fun G₂ h2 => ?_
    have this := mul_le_mul_of_nonneg_left (est G₁ h1 G₂ h2).2 (h00 G₁ G₂)
    exact this.trans_eq (by ring)

/-- The error of (8.1). -/
def e8 (n b : ℕ) : ℝ :=
  4 * (b : ℝ) * er (2 * n + 1) (b + b) + 1600 * (b : ℝ) ^ 4 / (2 * n + 1 : ℕ)

/-- The sum over two blocks, up to `exp (± e8)`, is `(E f_{2b}²)²`. -/
lemma two_blocks_bounds {b : ℕ} (hb : 1 ≤ b) (hK : 100 * (2 * (b + b) + 1) ≤ 2 * n + 1)
    (hN : 1000 * (2 * b) ^ 2 ≤ 2 * n + 1) :
    let S := ∑ σ : Fin (b + b) → SimpleGraph (Fin (2 * n + 1)),
      qW σ * ff (2 * n + 1) b (union (σ ∘ Fin.castAdd b)) * ff (2 * n + 1) b (union (σ ∘ Fin.natAdd b))
    Real.exp (-e8 n b) * m2 n b ^ 2 ≤ S ∧ S ≤ Real.exp (e8 n b) * m2 n b ^ 2 := by
  intro S
  have hbn : b ≤ n := by omega
  have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos (by omega)
  set A : ℝ := ((hams (2 * n + 1)).card : ℝ) with hAdef
  set ρ := er (2 * n + 1) (b + b) with hρ
  have hM : (0 : ℝ) < (regs (2 * n + 1) (2 * b)).card := card_regs_pos hbn
  set M : ℝ := ((regs (2 * n + 1) (2 * b)).card : ℝ) with hMdef
  set P := Pz (2 * n + 1) b with hPdef
  have hP : 0 < P := Pz_pos hbn
  set f := ff (2 * n + 1) b with hf
  have hf0 : ∀ G, 0 ≤ f G := fun G => div_nonneg (Nat.cast_nonneg _) hP.le
  have hcol : ∀ G, (Col b G : ℝ) = P * f G := fun G => by
    rw [hf]; unfold ff; rw [← hPdef, mul_div_cancel₀ _ hP.ne']
  set h : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => f G ^ 2 with hh
  have hinv : ∀ (G : SimpleGraph (Fin (2 * n + 1))) (π : Perm (Fin (2 * n + 1))), h (G.comap π) = h G := by
    intro G π
    rw [hh, hf]
    unfold ff
    simp only [col_comap]
  set T := ∑ σ ∈ facts (2 * n + 1) (b + b), f (union (σ ∘ Fin.castAdd b)) * f (union (σ ∘ Fin.natAdd b)) with hT
  set D := ∑ G₁ ∈ regs (2 * n + 1) (2 * b), ∑ G₂ ∈ regs (2 * n + 1) (2 * b),
    (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) with hD
  have hTD : T = P ^ 2 * D := by
    rw [hT, sum_blocks, hD, mul_sum]
    refine sum_congr rfl fun G₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun G₂ _ => ?_
    rw [hcol, hcol]
    split_ifs
    · simp only [hh]; ring
    · ring
  have hsum : ∑ G ∈ regs (2 * n + 1) (2 * b), h G = m2 n b * M := by
    unfold m2 Emu
    rw [← hf, ← hMdef, div_mul_cancel₀ _ hM.ne']
  set δ := 1600 * (b : ℝ) ^ 4 / (2 * n + 1 : ℕ) with hδ
  have hD2 := disjoint_sum_bounds (N := 2 * n + 1) hb hN h (fun G => sq_nonneg _) hinv
  rw [← hD, hsum, ← hδ] at hD2
  -- the sequential law
  have hsupp : S = ∑ σ ∈ facts (2 * n + 1) (b + b), qW σ *
      (f (union (σ ∘ Fin.castAdd b)) * f (union (σ ∘ Fin.natAdd b))) := by
    unfold facts
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rw [mul_assoc]
    · rw [qW_eq_zero hσ, zero_mul, zero_mul]
  set c : ℝ := ((b + b : ℕ) : ℝ) * (((b + b : ℕ) : ℝ) - 1) with hc
  have hS : Real.exp (c - ((b + b : ℕ) : ℝ) * ρ) / A ^ (b + b) * T ≤ S ∧
      S ≤ Real.exp (c + ((b + b : ℕ) : ℝ) * ρ) / A ^ (b + b) * T := by
    have hff : ∀ σ : Fin (b + b) → SimpleGraph (Fin (2 * n + 1)),
        0 ≤ f (union (σ ∘ Fin.castAdd b)) * f (union (σ ∘ Fin.natAdd b)) :=
      fun σ => mul_nonneg (hf0 _) (hf0 _)
    rw [hsupp, hT, mul_sum, mul_sum]
    exact ⟨sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right (qW_bounds hK hA (mem_facts.1 hσ)).1 (hff σ),
      sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right (qW_bounds hK hA (mem_facts.1 hσ)).2 (hff σ)⟩
  -- `M_b P_b`
  set L : ℝ := (b : ℝ) * (b - 1) with hL
  have hX := mean_bounds (n := n) (K := b + b) (k := b) hK (by omega)
  rw [← hAdef, ← hMdef, ← hPdef, ← hρ, ← hL, mul_comm M P] at hX
  -- assembly
  have sqX : ∀ x : ℝ, (A ^ b * Real.exp x) ^ 2 = A ^ (b + b) * Real.exp (2 * x) := by
    intro x
    rw [mul_pow, ← pow_mul, mul_two, ← Real.exp_nat_mul]
    norm_num
  have hTlow : A ^ (b + b) * Real.exp (2 * (-L - b * ρ)) * m2 n b ^ 2
      * Real.exp (-(2 * (b : ℝ) ^ 2) - δ) ≤ T := by
    rw [← sqX, hTD]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD2.1 (sq_nonneg P))
    have h1 := pow_le_pow_left₀ (by positivity) hX.1 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg (m2 n b)) (Real.exp_pos (-(2 * (b : ℝ) ^ 2) - δ)).le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  have hTup : T ≤ A ^ (b + b) * Real.exp (2 * (-L + b * ρ)) * m2 n b ^ 2
      * Real.exp (-(2 * (b : ℝ) ^ 2) + δ) := by
    rw [← sqX, hTD]
    refine le_trans (mul_le_mul_of_nonneg_left hD2.2 (sq_nonneg P)) ?_
    have h1 := pow_le_pow_left₀ (mul_nonneg hP.le hM.le) hX.2 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg (m2 n b)) (Real.exp_pos (-(2 * (b : ℝ) ^ 2) + δ)).le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  have hAp : A ^ (b + b) ≠ 0 := (pow_pos hA _).ne'
  have combine : ∀ x y z : ℝ, Real.exp x / A ^ (b + b) *
      (A ^ (b + b) * Real.exp y * m2 n b ^ 2 * Real.exp z)
        = Real.exp (x + y + z) * m2 n b ^ 2 := by
    intro x y z
    rw [Real.exp_add, Real.exp_add]
    field_simp
  have e2 : e8 n b = 4 * ((b : ℝ) * ρ) + δ := by unfold e8; rw [← hρ, ← hδ]; ring
  constructor
  · have h1 := le_trans (mul_le_mul_of_nonneg_left hTlow
      (div_nonneg (Real.exp_pos (c - ((b + b : ℕ) : ℝ) * ρ)).le (pow_nonneg hA.le (b + b)))) hS.1
    rw [combine] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 2
    rw [e2]; simp only [hc, hL]; push_cast; ring
  · have h1 := hS.2.trans (mul_le_mul_of_nonneg_left hTup
      (div_nonneg (Real.exp_pos (c + ((b + b : ℕ) : ℝ) * ρ)).le (pow_nonneg hA.le (b + b))))
    rw [combine] at h1
    refine h1.trans (le_of_eq ?_)
    congr 2
    rw [e2]; simp only [hc, hL]; push_cast; ring

/-! ## Powers of `b` against `N` -/

lemma bsize_pow_le (n : ℕ) : (bsize n : ℝ) ^ 200 ≤ ((2 * n + 1 : ℕ) : ℝ) := by
  have h : (bsize n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 200).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- `b^p / N → 0` for `p < 200`. -/
lemma tendsto_pow_bsize_div {p : ℕ} (hp : p < 200) :
    Tendsto (fun n => (bsize n : ℝ) ^ p / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ((bsize n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h0
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1] with n hb
  have hb1 : (1 : ℝ) ≤ bsize n := by exact_mod_cast hb
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith), ← pow_succ]
  exact (pow_le_pow_right₀ hb1 (by omega)).trans (bsize_pow_le n)

lemma tendsto_e8 : Tendsto (fun n => e8 n (bsize n)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_bsize_div (p := 4) (by norm_num)).const_mul (4 * 61 * 25 + 1600))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold e8 er; positivity) ?_ h
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1] with n hb
  have hb1 : (1 : ℝ) ≤ bsize n := by exact_mod_cast hb
  set x : ℝ := (bsize n : ℝ) with hx
  have h1 : x * (2 * (x + x) + 1) ^ 2 ≤ 25 * x ^ 4 := by
    have a : (2 * (x + x) + 1) ^ 2 ≤ (5 * x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have c := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ x)
    have d : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
    nlinarith
  unfold e8 er
  push_cast
  rw [← hx, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- `100000 b² ≤ N` for large `n`. -/
lemma eventually_sizes : ∀ᶠ n in atTop, 1 ≤ bsize n ∧ 100 * (2 * (bsize n + bsize n) + 1) ≤ 2 * n + 1 ∧
    1000 * (2 * bsize n) ^ 2 ≤ 2 * n + 1 := by
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1, mul_bsize_le 500,
    (tendsto_pow_bsize_div (p := 2) (by norm_num)).eventually_le_const (show (0 : ℝ) < 1 / 4000 by norm_num)]
    with n hb h1 h2
  refine ⟨hb, by omega, ?_⟩
  rw [div_le_iff₀ (by positivity)] at h2
  have : (4000 : ℝ) * (bsize n : ℝ) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ) := by linarith
  have h3 : 4000 * bsize n ^ 2 ≤ 2 * n + 1 := by exact_mod_cast this
  calc 1000 * (2 * bsize n) ^ 2 = 4000 * bsize n ^ 2 := by ring
    _ ≤ _ := h3

/-- (8.1), from `SmallBlock` alone. -/
theorem twoBlocks_of_smallBlock (small : SmallBlock) : TwoBlocks := by
  have te := tendsto_e8
  have tm := (tendsto_m2 small).pow 2
  rw [one_pow] at tm
  have lower : Tendsto (fun n => Real.exp (-e8 n (bsize n)) * m2 n (bsize n) ^ 2) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp te.neg
    simpa using this.mul tm
  have upper : Tendsto (fun n => Real.exp (e8 n (bsize n)) * m2 n (bsize n) ^ 2) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp te
    simpa using this.mul tm
  unfold TwoBlocks
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [eventually_sizes] with n h
    exact (two_blocks_bounds h.1 h.2.1 h.2.2).1
  · filter_upwards [eventually_sizes] with n h
    exact (two_blocks_bounds h.1 h.2.1 h.2.2).2

end

end HamiltonDecompositions.TwoBlk

namespace HamiltonDecompositions

theorem stepTwoBlocks : StepTwoBlocks := fun _ small => TwoBlk.twoBlocks_of_smallBlock small

end HamiltonDecompositions
