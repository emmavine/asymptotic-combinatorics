module

public import Spectrum.Repair.Prob

/-!
# The repair lemma, first part: the coloured graph and the random reserves
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

/-- A `d`-regular bipartite graph whose edges are divided into matchings `i < d + b`. -/
structure Sys (n d b : ℕ) where
  G : Fin n → Fin n → Prop
  col : Fin n → Fin n → Fin (d + b)
  row : ∀ x, (univ.filter fun y => G x y).card = d
  cl : ∀ y, (univ.filter fun x => G x y).card = d
  mr : ∀ x y y', G x y → G x y' → col x y = col x y' → y = y'
  mc : ∀ x x' y, G x y → G x' y → col x y = col x' y → x = x'

variable {n d b : ℕ} (S : Sys n d b)

/-- The rows of the matching `i`. -/
noncomputable def Dm (i : Fin (d + b)) : Finset (Fin n) := univ.filter fun x => ∃ y, S.G x y ∧ S.col x y = i

/-- The rows and the columns which the matching `i` misses. -/
noncomputable def Xm (i : Fin (d + b)) : Finset (Fin n) := (Dm S i)ᶜ
noncomputable def Ym (i : Fin (d + b)) : Finset (Fin n) := univ.filter fun y => ¬∃ x, S.G x y ∧ S.col x y = i

/-- The partner of a row in the matching `i`. -/
noncomputable def mu (i : Fin (d + b)) (x : Fin n) : Fin n :=
  if h : ∃ y, S.G x y ∧ S.col x y = i then h.choose else x

theorem mu_spec {i : Fin (d + b)} {x : Fin n} (h : x ∈ Dm S i) : S.G x (mu S i x) ∧ S.col x (mu S i x) = i := by
  have e := (mem_filter.1 h).2
  unfold mu
  rw [dif_pos e]
  exact e.choose_spec

theorem mu_inj (i : Fin (d + b)) : Set.InjOn (mu S i) (Dm S i) := by
  intro x hx y hy e
  have a := mu_spec S (mem_coe.1 hx)
  have c := mu_spec S (mem_coe.1 hy)
  rw [← e] at c
  exact S.mc x y _ a.1 c.1 (a.2.trans c.2.symm)

theorem mu_eq {i : Fin (d + b)} {x y : Fin n} (h : S.G x y) (c : S.col x y = i) : x ∈ Dm S i ∧ mu S i x = y := by
  have m : x ∈ Dm S i := mem_filter.2 ⟨mem_univ _, y, h, c⟩
  have s := mu_spec S m
  exact ⟨m, S.mr x _ _ s.1 h (s.2.trans c.symm)⟩

theorem image_mu (i : Fin (d + b)) : (Dm S i).image (mu S i) = (Ym S i)ᶜ := by
  ext y
  simp only [mem_image, Ym, mem_compl, mem_filter, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mu_spec S hx⟩
  · rintro ⟨x, h, c⟩
    exact ⟨x, mu_eq S h c⟩

theorem card_Ym (i : Fin (d + b)) : (Ym S i).card = (Xm S i).card := by
  have a := card_image_of_injOn (mu_inj S i)
  rw [image_mu] at a
  have c := card_add_card_compl (Ym S i)
  have e := card_add_card_compl (Dm S i)
  unfold Xm
  omega

/-- The number of rows which `i` misses. -/
noncomputable def hm (i : Fin (d + b)) : ℕ := (Xm S i).card

/-- Every row is missed by `b` matchings. -/
theorem missed_row (x : Fin n) : (univ.filter fun i => x ∈ Xm S i).card = b := by
  have used : (univ.filter fun i => x ∈ Dm S i) = (univ.filter fun y => S.G x y).image (S.col x) := by
    ext i
    simp only [Dm, mem_filter, mem_univ, true_and, mem_image]
  have c : (univ.filter fun i => x ∈ Dm S i).card = d := by
    rw [used, card_image_of_injOn, S.row]
    intro y hy y' hy' e
    exact S.mr x y y' (mem_filter.1 (mem_coe.1 hy)).2 (mem_filter.1 (mem_coe.1 hy')).2 e
  have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin (d + b)))) (fun i => x ∈ Dm S i)
  have e : (univ.filter fun i => x ∈ Xm S i) = univ.filter fun i => x ∉ Dm S i :=
    filter_congr fun i _ => by rw [Xm, mem_compl]
  rw [c, card_univ, Fintype.card_fin] at s
  rw [e]; omega

theorem missed_col (y : Fin n) : (univ.filter fun i => y ∈ Ym S i).card = b := by
  have used : (univ.filter fun i => y ∉ Ym S i) = (univ.filter fun x => S.G x y).image fun x => S.col x y := by
    ext i
    simp only [Ym, mem_filter, mem_univ, true_and, not_not, mem_image]
  have c : (univ.filter fun i => y ∉ Ym S i).card = d := by
    rw [used, card_image_of_injOn, S.cl]
    intro x hx x' hx' e
    exact S.mc x x' y (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hx')).2 e
  have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin (d + b)))) (fun i => y ∈ Ym S i)
  rw [c, card_univ, Fintype.card_fin] at s
  omega

theorem sum_hm : ∑ i, hm S i = n * b := by
  have e : ∑ i, hm S i = ∑ x : Fin n, (univ.filter fun i => x ∈ Xm S i).card := by
    unfold hm
    have a : ∀ i, (Xm S i).card = ∑ x : Fin n, if x ∈ Xm S i then 1 else 0 := fun i => by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]; rfl
    simp only [a, card_filter]
    rw [sum_comm]
  rw [e, sum_congr rfl fun x _ => missed_row S x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The bijection between the missed rows and the missed columns. -/
noncomputable def phi (i : Fin (d + b)) (x : Fin n) : Fin n :=
  if h : x ∈ Xm S i then ((Xm S i).equivOfCardEq (card_Ym S i).symm ⟨x, h⟩).1 else x

theorem phi_mem {i : Fin (d + b)} {x : Fin n} (h : x ∈ Xm S i) : phi S i x ∈ Ym S i := by
  unfold phi; rw [dif_pos h]; exact ((Xm S i).equivOfCardEq (card_Ym S i).symm ⟨x, h⟩).2

theorem phi_inj (i : Fin (d + b)) : Set.InjOn (phi S i) (Xm S i) := by
  intro x hx y hy e
  have hx' := mem_coe.1 hx
  have hy' := mem_coe.1 hy
  unfold phi at e
  rw [dif_pos hx', dif_pos hy'] at e
  have := (Xm S i).equivOfCardEq (card_Ym S i).symm |>.injective (Subtype.ext e)
  exact congrArg Subtype.val this

theorem phi_surj {i : Fin (d + b)} {y : Fin n} (h : y ∈ Ym S i) : ∃ x ∈ Xm S i, phi S i x = y := by
  set z := ((Xm S i).equivOfCardEq (card_Ym S i).symm).symm ⟨y, h⟩ with hz
  refine ⟨z.1, z.2, ?_⟩
  unfold phi
  rw [dif_pos z.2]
  simp [hz]

/-! ## Reserves -/

/-- The law of the reserves: each colour is in each of four sets with probability `p`. -/
def bern (p : ℝ) : Fin (d + b) × Fin 4 → Bool → ℝ := fun _ a => if a then p else 1 - p

theorem law_bern {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : Law (bern (d := d) (b := b) p) := by
  refine ⟨fun i a => ?_, fun i => ?_⟩
  · unfold bern; split_ifs <;> linarith
  · simp [bern]

/-- The indicator of one variable. -/
noncomputable def ind (w : Fin (d + b) × Fin 4) (ω : Fin (d + b) × Fin 4 → Bool) : ℝ := if ω w then 1 else 0

theorem local_ind (w : Fin (d + b) × Fin 4) : Local {w} (ind (d := d) (b := b) w) := fun ω ω' h => by
  simp [ind, h w (mem_singleton_self _)]

theorem E_ind {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (w : Fin (d + b) × Fin 4) : E (bern p) (ind w) = p := by
  have L := law_bern (d := d) (b := b) p0 p1
  unfold E wt
  have pr : ∀ ω : Fin (d + b) × Fin 4 → Bool, (∏ i, bern (d := d) (b := b) p i (ω i)) * ind w ω =
      ∏ i, bern (d := d) (b := b) p i (ω i) * (if i = w then (if ω i then 1 else 0) else 1) := by
    intro ω
    rw [prod_mul_distrib, prod_ite_eq' univ w, if_pos (mem_univ _)]
    rfl
  simp only [pr]
  rw [← Fintype.prod_sum (fun i a => bern (d := d) (b := b) p i a * if i = w then (if a then 1 else 0) else 1)]
  rw [prod_eq_single w]
  · simp [bern]
  · intro i _ ne
    simp only [if_neg ne, mul_one]
    exact L.total i
  · exact fun h => absurd (mem_univ w) h

end Spectrum.Rep
