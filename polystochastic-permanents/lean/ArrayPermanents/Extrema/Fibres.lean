module

public import ArrayPermanents.Law.Basic
public import PerfectCovers.Groups.Orders
public import PerfectCovers.Binary.Obstruction

@[expose] public section

/-! Regular label maps and the associated polystochastic arrays. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

abbrev Labels (d n : ℕ) (G : Type) := Fin d → Fin n → G

variable {G : Type} {m : ℕ} {a : Labels d n G}

def fibre (a : Labels d n G) (i : Fin d) (y : G) : ℕ :=
  (univ.filter fun t => a i t = y).card

def Regular (a : Labels d n G) (m : ℕ) : Prop := ∀ i y, fibre a i y = m

theorem Regular.onto (ha : Regular a m) (hm : 0 < m) (i : Fin d) :
    Function.Surjective (a i) := by
  intro y
  have hp : 0 < fibre a i y := by rw [ha i y]; exact hm
  obtain ⟨t,ht⟩ := card_pos.mp hp
  exact ⟨t,(mem_filter.mp ht).2⟩

theorem Regular.finite (ha : Regular a m) (hd : 0 < d) (hm : 0 < m) : Finite G :=
  Finite.of_surjective _ (ha.onto hm ⟨0,hd⟩)

theorem fibre_sum [Fintype G] {T : Type*} [AddCommMonoid T] (a : Labels d n G)
    (i : Fin d) (f : G → T) :
    ∑ t, f (a i t) = ∑ y, fibre a i y • f y := by
  simp only [fibre,← sum_const,sum_filter]
  rw [sum_comm]
  simp

theorem Regular.sum [Fintype G] (ha : Regular a m) {T : Type*} [AddCommMonoid T]
    (i : Fin d) (f : G → T) : ∑ t, f (a i t) = m • ∑ y, f y := by
  simp only [fibre_sum a i f,ha i,smul_sum]

theorem Regular.order [Fintype G] (ha : Regular a m) (hd : 0 < d) :
    n = m * Fintype.card G := by
  simpa using ha.sum ⟨0,hd⟩ (fun _ => (1 : ℕ))

theorem bijective_regular (e : Fin d → (Fin n ≃ G)) :
    Regular (fun i t => e i t) 1 := by
  intro i y
  refine card_eq_one.mpr ⟨(e i).symm y,?_⟩
  ext t
  simp [Equiv.apply_eq_iff_eq_symm_apply]

theorem Regular.bijective (ha : Regular a 1) (i : Fin d) : Function.Bijective (a i) := by
  refine ⟨?_,ha.onto (by decide) i⟩
  intro t u he
  obtain ⟨z,hz⟩ := card_eq_one.mp (ha i (a i u))
  have hs (x : Fin n) (hx : a i x = a i u) : x = z := by
    have hh : x ∈ univ.filter (fun y => a i y = a i u) := mem_filter.mpr ⟨mem_univ _,hx⟩
    rwa [hz,mem_singleton] at hh
  exact (hs t he).trans (hs u rfl).symm

theorem double_exists (d : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ (G : Type) (_ : AddCommGroup G) (a : Labels d n G), DoubleFibres a := by
  obtain ⟨q,rfl⟩ := he
  have hq : 0 < q := by omega
  let _ : NeZero q := ⟨hq.ne'⟩
  have hc : Fintype.card (ZMod q × Fin 2) = q+q := by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin]; omega
  let b := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨ZMod q,inferInstance,fun _ x => (b x).1,fun i y => ?_⟩
  have ht : univ.filter (fun t => (b t).1 = y) =
      univ.image (fun z : Fin 2 => b.symm (y,z)) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      exact ⟨(b t).2,by rw [← h,Prod.mk.eta,b.symm_apply_apply]⟩
    · rintro ⟨z,rfl⟩
      simp
  suffices hh : (univ.filter (fun t => (b t).1 = y)).card = 2 by
    convert! hh using 2
    ext t
    simp
  rw [ht,card_image_of_injective _ (by
    intro z z' h
    exact (Prod.mk.inj (b.symm.injective h)).2),card_univ,Fintype.card_fin]

variable [AddCommGroup G]

def defect (a : Labels d n G) (x : Cell d n) := ∑ i, a i (x i)

def balance (a : Labels d n G) := ∑ i, ∑ t, a i t

def model (a : Labels d n G) (m : ℕ) : Weights d n :=
  fun x => if defect a x = 0 then 1 / m else 0

theorem model_half (a : Labels d n G) : model a 2 = half a := by
  funext x
  simp [model,half,defect]

theorem defect_update (a : Labels d n G) (x : Cell d n) (i : Fin d) (t : Fin n) :
    defect a (Function.update x i t) = a i t + ∑ j ∈ univ.erase i, a j (x j) := by
  rw [defect,← add_sum_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem model_valid (ha : Regular a m) (hm : 0 < m) : Polystochastic (model a m) := by
  refine ⟨fun x => by unfold model; split <;> positivity, fun i x => ?_⟩
  let y := -(∑ j ∈ univ.erase i, a j (x j))
  have he (t : Fin n) : defect a (Function.update x i t) = 0 ↔ a i t = y := by
    rw [defect_update,eq_neg_iff_add_eq_zero]
  simp only [model,he,← sum_filter,sum_const,nsmul_eq_mul]
  change (fibre a i y : ℝ) * (1 / (m:ℝ)) = 1
  rw [ha i y]
  field_simp

theorem model_density (hd : 0 < d) (hn : 0 < n) (ha : Regular a m) (hm : 0 < m) :
    density (model a m) = 1 / m := by
  have hs (x : Cell d n) : model a m x ^ 2 = (1/(m:ℝ)) * model a m x := by
    unfold model
    split <;> ring
  simp only [density,hs,← mul_sum,(model_valid ha hm).mass hd hn]
  field_simp

theorem balance_of_regular [Fintype G] (ha : Regular a m) :
    balance a = d • (m • ∑ y : G, y) := by
  have hs (i : Fin d) : ∑ t, a i t = m • ∑ y : G, y := ha.sum i id
  simp [balance,hs]

theorem balance_double [Fintype G] (ha : Regular a 2) : balance a = 0 := by
  rw [balance_of_regular ha,PerfectCovers.Groups.total_twice,smul_zero]

end

end ArrayPermanents.Extrema
