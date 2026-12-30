module

public import PerfectCovers.Groups.Algebra
public import PerfectCovers.Groups.Incidences

@[expose] public section

/-! Every cell of an abelian isotope lies on the same number of perfect transversals. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Square n} {T : Finset (Cell n)}

theorem perm_projection (e : Equiv.Perm (Cell n)) (f : Cell n → Fin n)
    (p : Equiv.Perm (Fin n)) (hp : ∀ c, f (e c) = p (f c))
    (hf : (T.image f).card = T.card) :
    ((T.image e).image f).card = (T.image e).card := by
  have he : (T.image e).image f = (T.image f).image p := by
    rw [image_image,image_image]
    exact image_congr (fun c _ => hp c)
  rw [he,card_image_of_injective _ p.injective,card_image_of_injective _ e.injective,hf]

theorem move_transversal (p q r : Equiv.Perm (Fin n))
    (hp : ∀ i j, A (p i) (q j) = r (A i j)) (ht : T ∈ transversals A n) :
    T.image (Equiv.prodCongr p q) ∈ transversals A n := by
  obtain ⟨hc,hx,hy,hz⟩ := mem_transversals.mp ht
  let e := Equiv.prodCongr p q
  exact mem_transversals.mpr
    ⟨(card_image_of_injective _ e.injective).trans hc,
      perm_projection e Prod.fst p (fun _ => rfl) hx,
      perm_projection e Prod.snd q (fun _ => rfl) hy,
      perm_projection e (fun x => A x.1 x.2) r (fun _ => hp _ _) hz⟩

theorem through_le (ha : Isotope A) (u v : Cell n) :
    throughOne A u ≤ throughOne A v := by
  obtain ⟨H,hH,a,b,c,hc⟩ := ha
  let _ : AddCommGroup H := hH
  let s := a v.1 - a u.1
  let t := b v.2 - b u.2
  let e := Equiv.prodCongr (translation a s) (translation b t)
  have he : e u = v := Prod.ext (translation_to a _ _) (translation_to b _ _)
  unfold throughOne
  refine card_le_card_of_injOn (Finset.image e) ?_ (image_injective e.injective).injOn
  intro T ht
  obtain ⟨ht',hu⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨move_transversal _ _ _ (action a b c hc s t) ht',
    mem_image.mpr ⟨u,hu,he⟩⟩

theorem through_uniform (ha : Isotope A) (u v : Cell n) : throughOne A u = throughOne A v :=
  le_antisymm (through_le ha _ _) (through_le ha _ _)

theorem through_exact (hn : 0 < n) (ha : Isotope A) (u : Cell n) :
    (throughOne A u : ℝ) = (count A n:ℝ) / n := by
  have he : (n:ℝ) * n * throughOne A u = n * (count A n:ℝ) := by
    calc
      _ = visits A univ := by
        have h (c : Cell n) := through_uniform ha c u
        simp only [visits,h,sum_const,nsmul_eq_mul,card_univ,Cell,Fintype.card_prod,
          Fintype.card_fin,Nat.cast_mul]
      _ = _ := by
        rw [visit_sum]
        have h (T) (ht : T ∈ transversals A n) : ((univ ∩ T).card : ℝ) = n := by
          rw [univ_inter,(mem_transversals.mp ht).1]
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul,count,mul_comm]
  rw [eq_div_iff (show (n:ℝ) ≠ 0 by positivity)]
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  rw [← he]
  ring

theorem uniform_visits (hn : 0 < n) (ha : Isotope A) (D : Finset (Cell n)) :
    visits A D = (count A n:ℝ) * ((D.card:ℝ) / n) := by
  simp only [visits,through_exact hn ha,sum_const,nsmul_eq_mul]
  ring

end

end PerfectCovers.Groups
