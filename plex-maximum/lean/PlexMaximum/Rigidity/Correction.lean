module

public import PlexMaximum.Rigidity.Skeleton
public import PerfectCovers.Rigidity.Correction

@[expose] public section

/-! Remove label collisions without using an unscaled balance condition.
Adapted from PerfectCovers.Rigidity.Intersection and PerfectCovers.Rigidity.Correction. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers.Rigidity
open PerfectCovers.Half
open scoped Classical ComplexConjugate

noncomputable section

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

theorem ordinary_after (u : Profile L a E δ μ) {p : Cell n} (hp : p ∈ ordinary L E) :
    defect L (a - μ) p = defect L a p := by
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,u.outside _ (mem_ordinary.mp hp i),sub_zero]

theorem single_after (u : Profile L a E δ μ) {v : Coord n} {p : Cell n}
    (hp : p ∈ cells L v) (hc : p ∉ conflicts L E v) :
    defect L (a - μ) p = defect L a p - μ v := by
  have he : ∑ i, μ (vertex L p i) = μ v := by
    rw [sum_eq_single_of_mem v.1 (mem_univ _),mem_cells.mp hp]
    intro i _ hi
    apply u.outside
    intro hv
    have hn : vertex L p i ≠ v := fun h => hi (congrArg Prod.fst h)
    exact hc (mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hn,hv⟩,mem_inter.mpr ⟨hp,incident _ _ _⟩⟩)
  simp only [defect,Pi.sub_apply,sum_sub_distrib,he]

theorem corrected_difference (d : Bounds L a E C δ) (u : Profile L a E δ μ) (v : Coord n) :
    (badStar L (a - μ) v).card ≤ (centered L a μ v).card + C := by
  have hs : badStar L (a - μ) v ⊆ centered L a μ v ∪ conflicts L E v := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    by_cases h : p ∈ conflicts L E v
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hm,by rwa [← single_after u hm h]⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((conflicts_card d.latin v).trans d.bound) _))

theorem corrected_margin (d : Bounds L a E C δ) (u : Profile L a E δ μ) (v : Coord n) :
    ((badStar L (a - μ) v).card : ℝ) + 2*C < (1/2)*n := by
  have he : ((badStar L (a - μ) v).card : ℝ) ≤ ((centered L a μ v).card:ℝ) + C := by
    exact_mod_cast corrected_difference d u v
  by_cases hv : v ∈ E
  · linarith [u.small _ hv,d.gap]
  have h : centered L a μ v = badStar L a v := by
    simp [centered,badStar,u.outside v hv]
  rw [h] at he
  have hC : (100:ℝ)*C ≤ n := by exact_mod_cast (show 100*C ≤ n by have := d.sparse; omega)
  have hn : (100:ℝ) ≤ n := by exact_mod_cast d.large
  linarith [d.localRate _ hv]

theorem representative_set (d : Bounds L a E C δ) (u : Profile L a E δ μ) (k : Fin 3) :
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

theorem few_excluded (d : Bounds L a E C δ) (u : Profile L a E δ μ)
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
    have h := corrected_margin d u (i,x)
    exact_mod_cast (show (2:ℝ)*(((badStar L (a-μ) (i,x)).card:ℝ) + 2*C) < n by linarith)
  omega

theorem common_clean_pair (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (i : Fin 3) (x y : Fin n) (S : Finset (Fin n)) (hS : (univ \ S).card ≤ 2*C) :
    ∃ p q, index L i p = x ∧ index L i q = y ∧
      index L (i+1) p = index L (i+1) q ∧
      defect L (a-μ) p = 0 ∧ defect L (a-μ) q = 0 ∧
      index L (i+2) p ∈ S ∧ index L (i+2) q ∈ S := by
  let T := fun z => (excluded L (a-μ) i z S).image (index L (i+1))
  have ht (z) : 2*(T z).card < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_image_le) (few_excluded d u i z S hS)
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

theorem correct_labels : CorrectLabels := by
  intro n G _ _ L a μ E C δ d u
  constructor
  · intro i x y h
    obtain ⟨S,hS,hi⟩ := representative_set d u (i+2)
    obtain ⟨p,q,hp,hq,hj,hpd,hqd,hps,hqs⟩ := common_clean_pair d u i x y S hS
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
  linarith [corrected_margin d u v,Nat.cast_nonneg (α := ℝ) C]

end

end PlexMaximum.Rigidity
