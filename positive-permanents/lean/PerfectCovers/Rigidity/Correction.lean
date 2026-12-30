module

public import PerfectCovers.Rigidity.Intersection

@[expose] public section

/-! Majority correction removes label collisions in all three parts. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

theorem representatives (d : Data L a E C δ) (u : Majorities L a E δ μ) (k : Fin 3) :
    ∃ S : Finset (Fin n), (univ \ S).card ≤ 2*C ∧ Set.InjOn (part (a-μ) k) S := by
  let T := univ.image (part a k)
  have he : Set.SurjOn (part a k) Set.univ (T : Set G) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact ⟨i,Set.mem_univ _,hi⟩
  obtain ⟨R,_,hi,hr⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ he
  have hc : n ≤ R.card + C := by
    have h := d.images k
    change n ≤ T.card + C at h
    rwa [← hr,card_image_of_injOn hi] at h
  let S := R \ E.image Prod.snd
  refine ⟨S,?_,?_⟩
  · have hs : R.card ≤ S.card + (E.image Prod.snd).card := card_le_card_sdiff_add_card
    have ht : (E.image Prod.snd).card ≤ C := card_image_le.trans d.bound
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have h (x : Fin n) (hx : x ∈ S) : part (a-μ) k x = part a k x := by
    have hm : (k,x) ∉ E :=
      fun hm => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(k,x),hm,rfl⟩)
    simp [part,u.outside _ hm]
  intro x hx y hy heq
  rw [h x hx,h y hy] at heq
  exact hi (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 heq

def excluded (L : Square n) (b : Coord n → G) (i : Fin 3) (x : Fin n)
    (S : Finset (Fin n)) : Finset (Cell n) :=
  badStar L b (i,x) ∪ ((cells L (i,x)).filter fun p => index L (i+2) p ∉ S)

theorem excluded_small (d : Data L a E C δ) (u : Majorities L a E δ μ)
    (i : Fin 3) (x : Fin n) (S : Finset (Fin n)) (hS : (univ \ S).card ≤ 2*C) :
    2*(excluded L (a - μ) i x S).card < n := by
  let T := (cells L (i,x)).filter fun p => index L (i+2) p ∉ S
  have hi : Set.InjOn (index L (i+2)) T := (star_inj d.latin (last_ne i) x).mono
    (fun p hp => (mem_filter.mp hp).1)
  have ht : T.card ≤ 2*C := by
    rw [← card_image_of_injOn hi]
    refine le_trans (card_le_card ?_) hS
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  have hu : (excluded L (a-μ) i x S).card ≤ (badStar L (a-μ) (i,x)).card + 2*C :=
    (card_union_le _ T).trans (Nat.add_le_add_left ht _)
  have hm : 2*((badStar L (a-μ) (i,x)).card + 2*C) < n := by
    have h := star_margin d u (i,x)
    exact_mod_cast (show (2:ℝ)*(((badStar L (a-μ) (i,x)).card:ℝ) + 2*C) < n by linarith)
  omega

theorem clean_pair (d : Data L a E C δ) (u : Majorities L a E δ μ)
    (i : Fin 3) (x y : Fin n) (S : Finset (Fin n)) (hS : (univ \ S).card ≤ 2*C) :
    ∃ p q, index L i p = x ∧ index L i q = y ∧
      index L (i+1) p = index L (i+1) q ∧
      defect L (a-μ) p = 0 ∧ defect L (a-μ) q = 0 ∧
      index L (i+2) p ∈ S ∧ index L (i+2) q ∈ S := by
  let T := fun z => (excluded L (a-μ) i z S).image (index L (i+1))
  have ht (z) : 2*(T z).card < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_image_le) (excluded_small d u i z S hS)
  have hc : (T x ∪ T y).card < n := by
    have := card_union_le (T x) (T y)
    have h1 := ht x
    have h2 := ht y
    omega
  have hh : (univ \ (T x ∪ T y)).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨t,ht'⟩ := hh
  have ok (z) (hz : t ∉ T z) :
      ∃ p, index L i p = z ∧ index L (i+1) p = t ∧
        defect L (a-μ) p = 0 ∧ index L (i+2) p ∈ S := by
    obtain ⟨p,hp,hpt⟩ := pair_exists d.latin (next_ne i) z t
    have hm := (mem_part _).mpr hp
    have he : p ∉ excluded L (a-μ) i z S := fun h => hz (mem_image.mpr ⟨p,h,hpt⟩)
    refine ⟨p,hp,hpt,?_,?_⟩
    · by_contra h
      exact he (mem_union_left _ (mem_filter.mpr ⟨hm,h⟩))
    by_contra h
    exact he (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))
  obtain ⟨p,hp,hpt,hpd,hps⟩ := ok x (fun h => (mem_sdiff.mp ht').2 (mem_union_left _ h))
  obtain ⟨q,hq,hqt,hqd,hqs⟩ := ok y (fun h => (mem_sdiff.mp ht').2 (mem_union_right _ h))
  exact ⟨p,q,hp,hq,hpt.trans hqt.symm,hpd,hqd,hps,hqs⟩

theorem correction : Correction := by
  intro n G _ _ L a μ E C δ d u
  constructor
  · intro i x y h
    obtain ⟨S,hS,hi⟩ := representatives d u (i+2)
    obtain ⟨p,q,hp,hq,hj,hpd,hqd,hps,hqs⟩ := clean_pair d u i x y S hS
    have h1 : (a-μ) (vertex L p i) = (a-μ) (vertex L q i) := by
      change part (a-μ) i (index L i p) = part (a-μ) i (index L i q)
      rwa [hp,hq]
    have h2 : (a-μ) (vertex L p (i+1)) = (a-μ) (vertex L q (i+1)) :=
      congrArg (part (a-μ) (i+1)) hj
    have he := hpd.trans hqd.symm
    rw [defect_decompose _ _ p i,defect_decompose _ _ q i,h1,h2] at he
    have hpq := pair_unique d.latin (next_last_ne i) hj (hi hps hqs (add_left_cancel he))
    exact hp.symm.trans ((congrArg (index L i) hpq).trans hq)
  intro v
  linarith [star_margin d u v,Nat.cast_nonneg (α := ℝ) C]

end

end PerfectCovers.Rigidity
