module

public import MixedDegree.Hypotheses
public import BoundedDegree.LargeColours.Main

@[expose] public section

/-!
# First moment of an arbitrary list of small total degree, `E |f - 1|`, and relabellings
-/

namespace MixedDegree

open Finset Filter Topology BoundedDegree
open scoped Classical

noncomputable section

variable {N m r : ℕ}

lemma card_regs_eq (N s : ℕ) : (regs N s).card = (lists N (cst 1 s) univ).card :=
  card_regs_eq_lists N s

lemma sum_Tn (a : Fin m → ℕ) :
    ∑ H ∈ regs N (∑ i, a i), Tn a univ H = (lists N a univ).card :=
  (card_eq_sum_card_fiberwise (f := unionG univ) fun _ hF => unionG_mem_regs hF).symm

/-- Totals `≤ N^(1/100)` are small for the counts of lists. -/
lemma eventually_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ ∀ s : ℕ, (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
      168 * s ^ 2 ≤ N ∧ 100 * (s : ℝ) ^ 4 / N ≤ δ := by
  have h1 : Tendsto (fun N : ℕ => 100 * (N : ℝ) ^ (-(24 / 25 : ℝ))) atTop (𝓝 (100 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul _
  have h2 : Tendsto (fun N : ℕ => 168 * (N : ℝ) ^ (-(49 / 50 : ℝ))) atTop (𝓝 (168 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h1 h2
  filter_upwards [h1.eventually (ge_mem_nhds hδ), h2.eventually (ge_mem_nhds one_pos),
    eventually_ge_atTop 4] with N a b h4
  refine ⟨h4, fun s hs => ?_⟩
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have pw : ∀ n : ℕ, (s : ℝ) ^ n / N ≤ (N : ℝ) ^ ((n : ℝ) / 100 - 1) := by
    intro n
    rw [Real.rpow_sub NR, Real.rpow_one]
    refine div_le_div_of_nonneg_right ?_ NR.le
    have e : (N : ℝ) ^ ((n : ℝ) / 100) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ n := by
      rw [← Real.rpow_mul_natCast NR.le]; congr 1; ring
    rw [e]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs n
  constructor
  · have h := pw 2
    rw [show ((2 : ℕ) : ℝ) / 100 - 1 = -(49 / 50) by norm_num] at h
    have h' : 168 * (s : ℝ) ^ 2 / N ≤ 1 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans b
    rw [div_le_one NR] at h'
    exact_mod_cast h'
  · have h := pw 4
    rw [show ((4 : ℕ) : ℝ) / 100 - 1 = -(24 / 25) by norm_num] at h
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans a

/-- The first moment of an arbitrary list of total degree `≤ N^(1/100)` tends to `1`. -/
theorem first_moment (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ), 1 ≤ m → (∀ i, 0 < a i) → (∀ i, Even (N * a i)) →
      ((∑ i, a i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
        0 < (regs N (∑ i, a i)).card ∧ |avg (regs N (∑ i, a i)) (fJ a univ) - 1| ≤ δ := by
  filter_upwards [eventually_small (δ / 4) (by positivity)] with N ⟨h4, hsm⟩
  intro m a hm ha heven hsize
  set s := ∑ i, a i with hs
  obtain ⟨hbig, herr⟩ := hsm s hsize
  have hs1 : 1 ≤ s := by
    have h := single_le_sum (f := a) (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hm⟩ : Fin m))
    exact le_trans (ha _) h
  have hsum1 : (∑ _i : Fin 1, s : ℕ) = s := by simp
  obtain ⟨hLpos, hL⟩ := Small.lists_estimate (N := N) (a := a) ha hm heven (hs ▸ hbig) h4
  obtain ⟨hRpos, hR⟩ := Small.lists_estimate (N := N) (a := cst 1 s) (fun _ => hs1) le_rfl
    (fun _ => by
      change Even (N * s)
      rw [hs, mul_sum]
      exact Finset.even_sum _ fun i _ => heven i)
    (by change 168 * (∑ _i : Fin 1, s) ^ 2 ≤ N; rw [hsum1]; exact hbig) h4
  have e2 : (∑ i : Fin 1, cst 1 s i) = s := hsum1
  rw [← hs] at hL
  rw [e2] at hR
  have hphi : phiJ N (cst 1 s) univ = 1 := by
    have h1 : sdeg (cst 1 s) univ = s := by unfold sdeg; simp
    unfold phiJ
    rw [h1]
    simp [(W_pos N s).ne']
  rw [hphi, mul_one, ← card_regs_eq] at hR
  rw [← card_regs_eq] at hRpos
  refine ⟨hRpos, ?_⟩
  have hPpos := phiJ_pos N a univ
  have hBpos := Bf_pos N (N - 1) s
  have hLR : (0 : ℝ) < (lists N a univ).card := by exact_mod_cast hLpos
  have hRR : (0 : ℝ) < (regs N s).card := by exact_mod_cast hRpos
  have havg : avg (regs N s) (fJ a univ) = (lists N a univ).card / phiJ N a univ / (regs N s).card := by
    unfold avg fJ
    rw [← sum_div, ← Nat.cast_sum, hs, sum_Tn]
  have hlog : |Real.log (avg (regs N s) (fJ a univ))| ≤ δ / 2 := by
    rw [havg, Real.log_div (div_pos hLR hPpos).ne' hRR.ne', Real.log_div hLR.ne' hPpos.ne']
    rw [Real.log_mul hBpos.ne' hPpos.ne'] at hL
    have A := abs_le.1 (hL.trans herr)
    have B := abs_le.1 (hR.trans herr)
    rw [abs_le]
    constructor <;> linarith [A.1, A.2, B.1, B.2]
  have hpos : 0 < avg (regs N s) (fJ a univ) := by
    rw [havg]; exact div_pos (div_pos hLR hPpos) hRR
  have h := Real.abs_exp_sub_one_le (hlog.trans (by linarith))
  rw [Real.exp_log hpos] at h
  linarith

/-- Cauchy-Schwarz: first and second moments close to `1` give `E |f - 1|` small. -/
lemma l1_of_moments {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) {δ ε : ℝ} (hε : 0 ≤ ε)
    (h1 : |avg S f - 1| ≤ δ) (h2 : avg S (fun x => f x ^ 2) ≤ 1 + δ) (hδ : 3 * δ ≤ ε ^ 2) :
    avg S (fun x => |f x - 1|) ≤ ε := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hvar : avg S (fun H => (f H - 1) ^ 2) = avg S (fun H => f H ^ 2) - 2 * avg S f + 1 := by
    unfold avg
    have e : ∑ H ∈ S, (f H - 1) ^ 2 = ∑ H ∈ S, f H ^ 2 - 2 * ∑ H ∈ S, f H + S.card := by
      rw [mul_sum, ← sum_sub_distrib, card_eq_sum_ones S, Nat.cast_sum, ← sum_add_distrib]
      exact sum_congr rfl fun H _ => by push_cast; ring
    rw [e]
    field_simp
  have hcs : avg S (fun H => |f H - 1|) ^ 2 ≤ avg S (fun H => (f H - 1) ^ 2) := by
    unfold avg
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun H => |f H - 1|)
    simp only [sq_abs] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]
    have := mul_le_mul_of_nonneg_right h hn.le
    refine this.trans_eq ?_
    ring
  have hle : avg S (fun H => (f H - 1) ^ 2) ≤ ε ^ 2 := by
    rw [hvar]
    have := (abs_le.1 h1).1
    linarith
  have h0 : 0 ≤ avg S (fun H => |f H - 1|) := avg_nonneg fun _ _ => abs_nonneg _
  exact le_of_sq_le_sq (hcs.trans hle) hε

/-! ## Relabelling -/

lemma fJ_map (d : Fin r → ℕ) (e : Fin m ↪ Fin r) (H : SimpleGraph (Fin N)) :
    fJ d (univ.map e) H = fJ (d ∘ e) univ H := by
  unfold fJ
  rw [Tn_map, phiJ_map]

lemma sdeg_map (d : Fin r → ℕ) (e : Fin m ↪ Fin r) : sdeg d (univ.map e) = ∑ i, d (e i) :=
  sum_map _ _ _

/-- Two disjoint sets of colours as the two halves of `Fin (m₁ + m₂)`. -/
lemma exists_emb_pair (F1 F2 : Finset (Fin r)) (hd : Disjoint F1 F2) :
    ∃ (m₁ m₂ : ℕ) (e1 : Fin m₁ ↪ Fin r) (e2 : Fin m₂ ↪ Fin r) (e : Fin (m₁ + m₂) ↪ Fin r),
      univ.map e1 = F1 ∧ univ.map e2 = F2 ∧ m₁ = F1.card ∧ m₂ = F2.card ∧
      (univ.map (Fin.castAddEmb m₂)).map e = F1 ∧ (univ.map (Fin.natAddEmb m₁)).map e = F2 ∧
      univ.map e = F1 ∪ F2 ∧ (∀ i, e (Fin.castAdd m₂ i) = e1 i) ∧ (∀ i, e (Fin.natAdd m₁ i) = e2 i) := by
  obtain ⟨e1, he1⟩ := exists_emb F1 rfl
  obtain ⟨e2, he2⟩ := exists_emb F2 rfl
  have q1 : ∀ a, e1 a ∈ F1 := fun a => by
    have h := Finset.mem_map_of_mem e1 (mem_univ a)
    rwa [he1] at h
  have q2 : ∀ a, e2 a ∈ F2 := fun a => by
    have h := Finset.mem_map_of_mem e2 (mem_univ a)
    rwa [he2] at h
  have hinj : Function.Injective (Sum.elim e1 e2) :=
    Function.Injective.sumElim e1.injective e2.injective
      (fun a b h => disjoint_left.1 hd (q1 a) (h ▸ q2 b))
  set e : Fin (F1.card + F2.card) ↪ Fin r :=
    finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim e1 e2, hinj⟩ with he
  have a1 : ∀ i, e (Fin.castAdd F2.card i) = e1 i := fun i => by simp [he]
  have a2 : ∀ i, e (Fin.natAdd F1.card i) = e2 i := fun i => by
    change Sum.elim e1 e2 (finSumFinEquiv.symm (Fin.natAdd F1.card i)) = e2 i
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have c1 : (Fin.castAddEmb F2.card).trans e = e1 := DFunLike.ext _ _ a1
  have c2 : (Fin.natAddEmb F1.card).trans e = e2 := DFunLike.ext _ _ a2
  have u1 : (univ.map (Fin.castAddEmb F2.card)).map e = F1 := by rw [Finset.map_map, c1, he1]
  have u2 : (univ.map (Fin.natAddEmb F1.card)).map e = F2 := by rw [Finset.map_map, c2, he2]
  refine ⟨_, _, e1, e2, e, he1, he2, rfl, rfl, u1, u2, ?_, a1, a2⟩
  have hu : (univ : Finset (Fin (F1.card + F2.card)))
      = univ.map (Fin.castAddEmb F2.card) ∪ univ.map (Fin.natAddEmb F1.card) := by
    ext x
    simp only [mem_univ, mem_union, Finset.mem_map, true_and, true_iff]
    induction x using Fin.addCases with
    | left a => exact Or.inl ⟨a, rfl⟩
    | right a => exact Or.inr ⟨a, rfl⟩
  rw [hu, map_union, u1, u2]

end

end MixedDegree
