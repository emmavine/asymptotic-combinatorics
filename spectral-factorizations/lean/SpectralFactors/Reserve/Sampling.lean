module

public import SpectralFactors.Reserve.Skeleton

@[expose] public section

/-! The two lifted edges share exactly one sampling decision. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect

variable {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U : Finset V}
    {d : ℕ} {p a Q δ w : ℝ} {R : Sample P (Finset V)}

theorem coins : CoinStep := by
  intro V _ p hp hle
  let B : Rates (Finset V) := ⟨fun _ => p,fun _ => hp.le,fun _ => hle⟩
  let R : Sample B.law (Finset V) :=
    ⟨id,fun e ω => ω e = true,fun e => B.hit_dep e⟩
  refine ⟨B.law,R,?_,B.prob_hit⟩
  intro G i
  have hh : R.bag G i ⊆ {i} := fun _ h => mem_singleton.mpr (R.mem_bag.mp h).2
  exact (card_le_card hh).trans_eq (card_singleton _)

def lifted (R : Sample P (Finset V)) : Sample P (Finset (V × Bool)) where
  key E := R.key (project E)
  hit E := R.hit (project E)
  dep E := R.dep (project E)

lemma lift_sel (hs : Simple G) (R : Sample P (Finset V)) (ω : P.Outcome) :
    (lifted R).sel (copies G) ω = copies (R.sel G ω) := by
  unfold Sample.sel
  rw [copies_filter hs]
  rfl

lemma lift_bag (hs : Simple G) (h : ∀ i, (R.bag G i).card ≤ 1) (i : P.ι) :
    ((lifted R).bag (copies G) i).card ≤ 2 := by
  by_cases hn : ((lifted R).bag (copies G) i).Nonempty
  · have key (E) (hE : E ∈ (lifted R).bag (copies G) i) : project E ∈ R.bag G i := by
      obtain ⟨he,hk⟩ := (lifted R).mem_bag.mp hE
      exact R.mem_bag.mpr ⟨project_mem hs he,hk⟩
    obtain ⟨E,hE⟩ := hn
    have hc := ((lifted R).mem_bag.mp hE).1
    have hsub : (lifted R).bag (copies G) i ⊆ sheet (project E) := by
      intro F hF
      have he := card_le_one.mp (h i) _ (key F hF) _ (key E hE)
      rw [← he]
      exact sheet_project hs ((lifted R).mem_bag.mp hF).1
    exact (card_le_card hsub).trans_eq (sheet_card (hs _ (project_mem hs hc)))
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma lift_expansion (b : Draw d p a Q δ) (hs : Simple G) (hu : Carried G U)
    (hd : ∀ x, deg G x ≤ d) (he : Expands (copies G) (tube U) a)
    (hb : ∀ i, (R.bag G i).card ≤ 1) (hp : ∀ e ∈ G, R.density e = p) :
    Guard P d 1 (fun ω => Expands (copies (R.sel G ω)) (tube U) (p*a/2)) := by
  have hm (x) : deg (copies G) x ≤ d := by rw [degree hs]; exact hd _
  have hlo (E) (hE : E ∈ copies G) : p ≤ (lifted R).density E :=
    (hp _ (project_mem hs hE)).ge
  have hh := Bonds.expansion b.size (simple hs) (carried hs hu) hm
    (lift_bag hs hb) b.pos hlo he b.clock
  exact hh.imp (fun ω hω => by rwa [lift_sel hs] at hω)

lemma mass_star (hp : ∀ e ∈ G, R.density e = p) (x : V) :
    R.mass (starAt G x) = p * deg G x := by
  rw [Sample.mass,sum_congr rfl (fun e he => hp e (star_sub _ _ he)),
    sum_const,nsmul_eq_mul,deg,mul_comm]

lemma lift_degrees (b : Draw d p a Q δ) (hs : Simple G)
    (hd : ∀ x, deg G x ≤ d) (hb : ∀ i, (R.bag G i).card ≤ 1)
    (hp : ∀ e ∈ G, R.density e = p) (hw : w ≤ Q)
    (hm : ∀ x ∈ U, |p*deg G x - Q| ≤ w) :
    Guard P d 1 (fun ω => Close (R.sel G ω) U Q (w+δ)) := by
  let η := δ/(2*Q)
  have hQ := b.target
  have hδ := b.error
  have hη : 0 < η := by unfold η; positivity
  have hle : η ≤ 1 := (div_le_one (by positivity)).mpr b.cap
  have hηQ : η*(2*Q) = δ := div_mul_cancel₀ _ (by positivity)
  have hηm (x) (hx : x ∈ U) : η * R.mass (starAt G x) ≤ δ := by
    rw [mass_star hp,← hηQ]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw,(abs_le.mp (hm x hx)).2]) hη.le
  have ht : 24*Budget.time d ≤ η*δ := by
    unfold η
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [b.variance]
  apply (Bonds.degrees b.size hs hd (fun i => (hb i).trans (by decide)) hη hle hηm ht).imp
  intro ω hω x hx
  have h := hω x hx
  rw [mass_star hp] at h
  exact (abs_sub_le _ _ _).trans ((add_le_add h (hm x hx)).trans_eq (add_comm _ _))

theorem sampling : SamplingStep := by
  intro V _ P G U d p a Q δ w R b hs hu hd he hb hp hw hm
  have h := (lift_expansion b hs hu hd he hb hp).both
    (lift_degrees b hs hd hb hp hw hm)
  rwa [show (1:ℝ)+1=2 by norm_num] at h
end

end SpectralFactors.Reserve
