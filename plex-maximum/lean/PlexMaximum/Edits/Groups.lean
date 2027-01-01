module

public import PlexMaximum.Edits.Incidences

@[expose] public section

/-! Sums of label defects and transitivity of translations on an abelian isotope. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open PerfectCovers (Isotope editSet mem_editSet)
open PerfectCovers.Groups (defect defect_zero same_sum action translation translation_to)
open scoped Classical

noncomputable section

variable {n r : ℕ} {L A : Square n} {T : Finset (Cell n)} {G : Type} [AddCommGroup G]

theorem sum_labels (ht : T ∈ plexes L r (r*n)) (i : Fin 3) (a : Fin n ≃ G) :
    ∑ p ∈ T, a (label L i p) = r • ∑ x, a x := by
  rw [← sum_fiberwise' T (label L i) a,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const]
  change degree L T i x • a x = _
  rw [Upper.tight.mp ht]

theorem sum_defect (a b c : Fin n ≃ G) (ht : T ∈ plexes L r (r*n)) :
    ∑ p ∈ T, defect a b c L p = r • ∑ i, a i := by
  unfold defect
  rw [sum_sub_distrib,sum_add_distrib]
  change (∑ p ∈ T, a (label L 0 p)) + (∑ p ∈ T, b (label L 1 p)) -
    (∑ p ∈ T, c (label L 2 p)) = _
  rw [sum_labels ht 0 a,sum_labels ht 1 b,sum_labels ht 2 c,same_sum c b,add_sub_cancel_right]

theorem admissible_of_isotope_full (h : Isotope A) (hf : 0 < full A r) :
    Admissible r A := by
  obtain ⟨T,ht⟩ := card_pos.mp hf
  obtain ⟨H,hH,a,b,c,hc⟩ := h
  let _ : AddCommGroup H := hH
  refine ⟨H,hH,a,b,c,hc,?_⟩
  rw [← sum_defect a b c ht]
  exact sum_eq_zero fun p _ => (defect_zero a b c hc A p).mpr (by simp [mem_editSet])

theorem no_single_hit (hA : Admissible r A) (ht : T ∈ plexes L r (r*n)) :
    (editSet L A ∩ T).card ≠ 1 := by
  intro he
  obtain ⟨p,hp⟩ := card_eq_one.mp he
  obtain ⟨hD,hT⟩ := mem_inter.mp (show p ∈ editSet L A ∩ T by rw [hp]; simp)
  obtain ⟨H,hH,a,b,c,hc,hs⟩ := hA
  let _ : AddCommGroup H := hH
  have hh := (sum_defect a b c ht).trans hs
  rw [sum_eq_single_of_mem p hT] at hh
  · exact (defect_zero a b c hc L p).mp hh hD
  · intro q hq hne
    refine (defect_zero a b c hc L q).mpr ?_
    intro hq'
    exact hne (mem_singleton.mp (hp ▸ (mem_inter.mpr ⟨hq',hq⟩ : q ∈ editSet L A ∩ T)))

theorem perm_degree (ht : T ∈ plexes L r (r*n)) (e : Equiv.Perm (Cell n))
    (i : Fin 3) (p : Equiv.Perm (Fin n)) (hp : ∀ u, label A i (e u) = p (label L i u))
    (x : Fin n) : degree A (T.image e) i x = r := by
  unfold degree
  rw [filter_image,card_image_of_injective _ e.injective]
  have he : (T.filter fun u => label A i (e u) = x) =
      (T.filter fun u => label L i u = p.symm x) := by
    ext u
    simp only [mem_filter,hp,p.apply_eq_iff_eq_symm_apply]
  rw [he]
  exact Upper.tight.mp ht i (p.symm x)

theorem move_plex (p q z : Equiv.Perm (Fin n))
    (hp : ∀ i j, A (p i) (q j) = z (L i j)) (ht : T ∈ plexes L r (r*n)) :
    T.image (Equiv.prodCongr p q) ∈ plexes A r (r*n) := by
  let e := Equiv.prodCongr p q
  refine Upper.tight.mpr fun i x => ?_
  fin_cases i
  · exact perm_degree ht e 0 p (fun _ => rfl) x
  · exact perm_degree ht e 1 q (fun _ => rfl) x
  · exact perm_degree ht e 2 z (fun _ => hp _ _) x

theorem full_relabel_le (p q z : Equiv.Perm (Fin n))
    (hp : ∀ i j, A (p i) (q j) = z (L i j)) : full L r ≤ full A r := by
  let e := Equiv.prodCongr p q
  unfold full count
  refine card_le_card_of_injOn (Finset.image e) ?_ (image_injective e.injective).injOn
  exact fun _ ht => move_plex p q z hp ht

/-- Independent permutations of the three alphabets preserve the full count. -/
theorem full_relabel (p q z : Equiv.Perm (Fin n))
    (hp : ∀ i j, A (p i) (q j) = z (L i j)) : full L r = full A r := by
  refine le_antisymm (full_relabel_le p q z hp) (full_relabel_le p.symm q.symm z.symm ?_)
  intro i j
  apply z.injective
  rw [← hp,p.apply_symm_apply,q.apply_symm_apply,z.apply_symm_apply]

theorem through_le (ha : Isotope A) (r : ℕ) (u v : Cell n) :
    throughOne A r u ≤ throughOne A r v := by
  obtain ⟨H,hH,a,b,c,hc⟩ := ha
  let _ : AddCommGroup H := hH
  let s := a v.1 - a u.1
  let t := b v.2 - b u.2
  let e := Equiv.prodCongr (translation a s) (translation b t)
  have he : e u = v := Prod.ext (translation_to a _ _) (translation_to b _ _)
  unfold throughOne
  refine card_le_card_of_injOn (Finset.image e) ?_ (image_injective e.injective).injOn
  intro S hs
  obtain ⟨ht',hu⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨move_plex _ _ _ (action a b c hc s t) ht',mem_image.mpr ⟨u,hu,he⟩⟩

theorem through_uniform (ha : Isotope A) (r : ℕ) (u v : Cell n) :
    throughOne A r u = throughOne A r v :=
  le_antisymm (through_le ha _ _ _) (through_le ha _ _ _)

theorem through_exact (hn : 0 < n) (ha : Isotope A) (r : ℕ) (u : Cell n) :
    (throughOne A r u : ℝ) = r * (full A r:ℝ) / n := by
  have he : (n:ℝ) * n * throughOne A r u = (r:ℝ) * n * full A r := by
    calc
      _ = visits A r univ := by
        have h (c : Cell n) := through_uniform ha r c u
        simp only [visits,h,sum_const,nsmul_eq_mul,card_univ,Cell,Fintype.card_prod,
          Fintype.card_fin,Nat.cast_mul]
      _ = _ := by
        rw [visit_sum]
        have h (S) (hs : S ∈ plexes A r (r*n)) : ((univ ∩ S).card : ℝ) = (r:ℝ) * n := by
          rw [univ_inter,(Upper.mem.mp hs).1,Nat.cast_mul]
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul,full,count,mul_comm]
  rw [eq_div_iff (show (n:ℝ) ≠ 0 by positivity)]
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  linarith only [he]

theorem uniform_visits (hn : 0 < n) (ha : Isotope A) (r : ℕ) (D : Finset (Cell n)) :
    visits A r D = (full A r:ℝ) * ((r:ℝ) * D.card / n) := by
  simp only [visits,through_exact hn ha r,sum_const,nsmul_eq_mul]
  ring

end

end PlexMaximum.Edits

