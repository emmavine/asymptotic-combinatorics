module

public import BoundedDegree.Local.Core.Price.Coef.Formulas

@[expose] public section

/-!
# Counting the placements of a connected family of links through a given vertex
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex BoundedDegree BoundedDegree.Cum BoundedDegree.Local BoundedDegree.Local.Core
open scoped Real Classical

noncomputable section

variable {N n : ℕ} (G : SimpleGraph (Fin N)) (j : ℕ)

/-- The links `g` are connected. -/
def ConnG (g : Fin n × Fin 2 → Fin N) : Prop :=
  ∀ P : Fin N → Prop, (∀ i, P (g (i, 0)) ↔ P (g (i, 1))) → (∃ q, P (g q)) → ∀ q, P (g q)

/-- The weight of the links. -/
def lw (τ : Fin n → Bool) (g : Fin n × Fin 2 → Fin N) : ℝ :=
  ∏ i, if τ i = true then (if G.Adj (g (i, 0)) (g (i, 1)) then 1 else 0) / (j : ℝ) else 1 / (N : ℝ)

lemma lw_nonneg (τ : Fin n → Bool) (g : Fin n × Fin 2 → Fin N) : 0 ≤ lw G j τ g :=
  prod_nonneg fun i _ => by split_ifs <;> positivity

lemma lw_comp {v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (f : Fin v ↪ Fin N) :
    lw G j τ (f ∘ s) = Aw G τ s f / den N j τ := by
  unfold lw Aw den
  rw [← prod_filter_mul_prod_filter_not univ (fun i => τ i = true)]
  have e1 : ∀ i ∈ univ.filter (fun i => τ i = true),
      (if τ i = true then (if G.Adj ((f ∘ s) (i, 0)) ((f ∘ s) (i, 1)) then 1 else 0) / (j : ℝ)
        else 1 / (N : ℝ)) = (if G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0) / (j : ℝ) :=
    fun i hi => by rw [if_pos (mem_filter.1 hi).2]; rfl
  have e2 : ∀ i ∈ univ.filter (fun i => ¬τ i = true),
      (if τ i = true then (if G.Adj ((f ∘ s) (i, 0)) ((f ∘ s) (i, 1)) then 1 else 0) / (j : ℝ)
        else 1 / (N : ℝ)) = 1 / (N : ℝ) := fun i hi => by rw [if_neg (mem_filter.1 hi).2]
  have hc : (univ.filter fun i => ¬τ i = true).card = ncst τ := by
    unfold ncst
    simp only [Bool.not_eq_true]
  rw [prod_congr rfl e1, prod_congr rfl e2, prod_div_distrib, prod_const, prod_const, hc,
    one_div_pow, div_mul_div_comm, mul_one]

/-- The number of shapes. -/
def Pn (n : ℕ) : ℝ := (2 * n + 1 : ℝ) ^ (2 * n + 2)

lemma count_links (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N) (τ : Fin n → Bool) (w : Fin N)
    (V : ℕ) (hV : V ≤ n + 1) :
    (∑ g : Fin n × Fin 2 → Fin N,
      if ConnG g ∧ (univ.image g).card ≤ V ∧ w ∈ univ.image g then lw G j τ g else 0)
      ≤ Pn n / (j : ℝ) ^ (n + 1 - V) := by
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set F : (Fin n × Fin 2 → Fin N) → ℝ := fun g =>
    if ConnG g ∧ (univ.image g).card ≤ V ∧ w ∈ univ.image g then lw G j τ g else 0 with hF
  have hker : ∑ g, F g = ∑ v ∈ range (2 * n + 1), (v.factorial : ℝ)⁻¹
      * ∑ s ∈ univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s),
          ∑ f : Fin v ↪ Fin N, F (f ∘ s) := by
    have h := sum_kernel (I := Fin n × Fin 2) (V := Fin N) (fun g => (F g : ℂ))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n 2] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, h, Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [hker]
  have hterm : ∀ v ∈ range (2 * n + 1), (v.factorial : ℝ)⁻¹
      * ∑ s ∈ univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s),
          ∑ f : Fin v ↪ Fin N, F (f ∘ s)
        ≤ (2 * n + 1 : ℝ) ^ (2 * n + 1) / (j : ℝ) ^ (n + 1 - V) := by
    intro v hv
    rw [mem_range] at hv
    have hv' : (v : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (show v ≤ 2 * n + 1 by omega)
    have inner : ∀ s ∈ univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s),
        ∑ f : Fin v ↪ Fin N, F (f ∘ s) ≤ v * (1 / (j : ℝ) ^ (n + 1 - V)) := by
      intro s hs
      have hs' := (mem_filter.1 hs).2
      by_cases hex : ∃ f : Fin v ↪ Fin N, F (f ∘ s) ≠ 0
      swap
      · push Not at hex
        rw [sum_eq_zero fun f _ => hex f]
        positivity
      obtain ⟨f0, hf0⟩ := hex
      have himg : ∀ f : Fin v ↪ Fin N, (univ.image (f ∘ s)).card = v := by
        intro f
        rw [← image_image, image_univ_of_surjective hs', card_image_of_injective _ f.injective,
          card_univ, Fintype.card_fin]
      have hc0 : ConnG (f0 ∘ s) ∧ (univ.image (f0 ∘ s)).card ≤ V ∧ w ∈ univ.image (f0 ∘ s) := by
        by_contra h
        exact hf0 (by simp only [hF, if_neg h])
      obtain ⟨hconn, hvV, hw⟩ := hc0
      rw [himg] at hvV
      have hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)) := by
        intro P hP ⟨u1, hu1⟩ u
        have hP' : ∀ u, (∃ a, f0 a = f0 u ∧ P a) ↔ P u := fun u =>
          ⟨fun ⟨a, ha, h⟩ => f0.injective ha ▸ h, fun h => ⟨u, rfl, h⟩⟩
        have := hconn (fun y => ∃ a, f0 a = y ∧ P a) (fun i => by
          simp only [Function.comp, hP']
          exact hP i) (by
          obtain ⟨q, hq⟩ := hs' u1
          exact ⟨q, by simp only [Function.comp, hP', hq]; exact hu1⟩)
        obtain ⟨q, hq⟩ := hs' u
        have h := this q
        simp only [Function.comp, hP', hq] at h
        exact h
      have hv0 : 0 < v := by
        obtain ⟨q, -, -⟩ := mem_image.1 hw
        exact Fin.pos_iff_nonempty.2 ⟨s q⟩
      have hvn : v ≤ n + 1 := conn_le hc hv0
      have h1 : ∑ f : Fin v ↪ Fin N, F (f ∘ s)
          ≤ |NTS G {w} j τ s - cnt G j τ s| := by
        have h2 : cnt G j τ s - NTS G {w} j τ s
            = ∑ f : Fin v ↪ Fin N, (if ∀ u, f u ∉ ({w} : Finset (Fin N)) then 0
                else Aw G τ s f / den N j τ) := by
          unfold cnt NTS
          rw [← sub_div, ← sum_sub_distrib, sum_div]
          refine sum_congr rfl fun f _ => ?_
          split_ifs <;> ring
        rw [abs_sub_comm, h2]
        refine le_trans (sum_le_sum fun f _ => ?_) (le_abs_self _)
        have h0 : 0 ≤ Aw G τ s f / den N j τ := by
          rw [← lw_comp]; exact lw_nonneg G j τ _
        simp only [hF]
        split_ifs with h3 h4 h4
        · obtain ⟨q, -, hq⟩ := mem_image.1 h3.2.2
          exact absurd (mem_singleton.2 hq) (h4 (s q))
        · rw [lw_comp]
        · exact le_rfl
        · exact h0
      refine h1.trans ((diff_le G {w} hG hj hjN τ s hc hvn).trans ?_)
      rw [card_singleton, Nat.cast_one]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ j1 (by omega))
    have h1 := sum_le_sum inner
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s)).card : ℝ)
        ≤ (v : ℝ) ^ (2 * n) := by
      have : (univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s)).card
          ≤ v ^ (2 * n) := by
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin, mul_comm]
      exact_mod_cast this
    have h3 : (v.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    have h4 : 0 ≤ ∑ s ∈ univ.filter (fun s : Fin n × Fin 2 → Fin v => Function.Surjective s),
        ∑ f : Fin v ↪ Fin N, F (f ∘ s) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        simp only [hF]; split_ifs <;> [exact lw_nonneg G j τ _; exact le_rfl]
    refine (mul_le_of_le_one_left h4 h3).trans (h1.trans ?_)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    have h5 : (v : ℝ) ^ (2 * n) * v ≤ (2 * n + 1 : ℝ) ^ (2 * n + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hv' _
    calc (v : ℝ) ^ (2 * n) * (v * (1 / (j : ℝ) ^ (n + 1 - V)))
        = ((v : ℝ) ^ (2 * n) * v) * (1 / (j : ℝ) ^ (n + 1 - V)) := by ring
      _ ≤ (2 * n + 1 : ℝ) ^ (2 * n + 1) * (1 / (j : ℝ) ^ (n + 1 - V)) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Pn, pow_succ (2 * (n : ℝ) + 1) (2 * n + 1)]
  push_cast
  ring

end

end BoundedDegree.Local.Core.Coef
