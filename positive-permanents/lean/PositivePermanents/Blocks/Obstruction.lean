module

public import PositivePermanents.Blocks.Conclusion

@[expose] public section

/-! A finite obstruction theorem with dimension-free thresholds and a quotient witness. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n Q L : ℕ} {D α τ : ℝ} {w : Weights d n}
  {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {a : Labels d n G} {E F : Finset (Coord d n)} {S : Finset G}

/-- Pointwise closeness of the initial label frequencies suffices. -/
def Marginals (a : Labels d n G) : Prop :=
  ∀ i y, |(fibre a i y:ℝ)/n - 1/Fintype.card G| ≤ 1/(2*Fintype.card G:ℝ)

theorem Marginals.coefficient (ha : Marginals a) (hn : 0 < n)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) (i : Fin d) : ‖coeff a χ i‖ ≤ (n:ℝ)/2 := by
  let q := Fintype.card G
  have hq : (0:ℝ) < q := by unfold q; positivity
  have hp : (0:ℝ) < n := by positivity
  have he (y : G) : |(fibre a i y:ℝ) - (n:ℝ)/q| ≤ (n:ℝ)/(2*q) := by
    have hu := mul_le_mul_of_nonneg_left (ha i y) hp.le
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
      ← mul_div_assoc,mul_one,← mul_div_assoc,mul_one] at hu
    exact hu
  have hs : coeff a χ i = ∑ y, ((fibre a i y:ℂ)-((n:ℝ)/q:ℝ)) * χ y := by
    simp only [coeff,fibre_sum a i χ,nsmul_eq_mul,sub_mul,sum_sub_distrib,
      ← mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr hχ,mul_zero,sub_zero]
  rw [hs]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun _ => (n:ℝ)/(2*q)) ?_) ?_)
  · intro y _
    rw [norm_mul,χ.norm_apply,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact he y
  rw [sum_const,nsmul_eq_mul,card_univ]
  change (q:ℝ) * ((n:ℝ)/(2*q)) ≤ (n:ℝ)/2
  exact le_of_eq (by field_simp)

theorem project_risk (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (π : G →+ H) (a : Labels d n G) (j : Trial d n) :
    risk (trial w (project π a) j) ≤ risk (trial w a j) := by
  have he (x : Cell d n) : toss w x * outside (project π a) x ≤ toss w x * outside a x := by
    apply mul_le_mul_of_nonneg_left _ (toss_nonneg hw x)
    by_cases h : defect a x = 0
    · simp [outside,project_defect,h]
    rw [outside,outside,if_neg h]
    split <;> norm_num
  cases j with
  | inl v =>
    rw [risk_letter hd hn hw,risk_letter hd hn hw]
    exact sum_le_sum fun x _ => he x
  | inr x =>
    rw [risk_cell hd hn hw,risk_cell hd hn hw]
    exact he x

theorem select_with_total (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hg : Fintype.card G ≤ Q) (hc : Cut Q L α τ)
    (hQ : Q ≤ L) (hm : 2*(∑ i ∈ indices E, risk (trial w a i)) + Q ≤ (L:ℝ))
    (ht : 1/(n:ℝ) ≤ τ) (hs : Gap L α τ (totalLaw w a E) S) :
    ∃ F, Selection w a F S Q L τ := by
  have h : Experiment (trial w a) (indices E) S Q L α τ :=
    ⟨trial_sample hd hn hw _,hg,hc,hs⟩
  let K := prominent (trial w a) (indices E) Q τ
  have hk : K.card ≤ L := h.bounded hm
  have hs' : K ⊆ indices E := prominent_subset
  have hcap := h.capacity hs' hk
  have hr := h.residual hQ
  have hz := h.realize hs' hk (hr.le.trans hc.sparse)
  obtain ⟨F,he⟩ := prominent_letters hd hn hw a E (ht.trans hc.tiny)
  refine ⟨F,?_,?_,?_,?_⟩
  · simpa only [K,he,card_disjSum,card_empty,add_zero] using hk
  · have heq : (fun a b : Trial d n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Trial d n)) := Subsingleton.elim _ _
    rw [he,heq] at hr
    exact (residual_cover hd hn hw a E F).trans hr.le
  · simpa only [K,he,sum_disjSum,sum_empty,add_zero,trial] using hcap
  intro z h'
  let u : Trial d n → G := Sum.elim z (fun _ => 0)
  have hu : ∀ j ∈ K, u j ∈ choices (trial w a j) τ := by
    unfold K
    rw [he]
    rintro (v|x) hj
    · exact h' v (inl_mem_disjSum.mp hj)
    exact False.elim (notMem_empty _ (inr_mem_disjSum.mp hj))
  simpa only [K,he,sum_disjSum,sum_empty,add_zero,u,Sum.elim_inl] using hz u hu

theorem Selection.forced (hs : Selection w a F S Q L τ)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hq : Fintype.card G ≤ Q) (ht : Cut Q L α τ) (ha : Accurate w a F Q L τ)
    (hb : balance a ∉ S) :
    ∃ m : ℕ, n = Fintype.card G * m ∧ d • (m • ∑ y : G, y) ≠ 0 := by
  obtain ⟨g,hg,hu,he⟩ := truncate_all hd hn hw hq ht hs.size a
  have h : Fractional (allowed w a F τ) g := by
    refine ⟨hg,hu,?_⟩
    intro i y
    have h' := ha i y
    rw [add_comm] at h'
    exact (abs_sub_le _ _ _).trans_lt ((add_le_add (he i y) le_rfl).trans_lt h')
  have hv : τ ≤ 1 := by linarith [ht.half]
  obtain ⟨m,hm⟩ := h.divisible hd (hs.flexibility ht.positive hv)
  refine ⟨m,hm,?_⟩
  intro hz
  choose e he using h.hall hm
  let b : Labels d n G := fun i t => (e i t).1
  apply hb
  refine hs.balance_mem ht.positive hv (b:=b) he ?_
  have hsum (i : Fin d) : ∑ t, b i t = m • ∑ y : G, y := by
    refine (Equiv.sum_comp (e i) Prod.fst).trans ?_
    rw [Fintype.sum_prod_type,sum_comm]
    change (∑ _y : Fin m, ∑ x : G, x) = _
    rw [sum_const,card_univ,Fintype.card_fin]
  simpa only [balance,hsum,sum_const,card_univ,Fintype.card_fin] using hz

/-- The witness is given by a surjective homomorphism, so its target is a quotient. -/
def Obstructed (G : Type) [AddCommGroup G] [Fintype G] (d n : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (π : G →+ H),
    Function.Surjective π ∧ 2 ≤ Fintype.card H ∧ Fintype.card H ≤ Fintype.card G ∧
    ∃ m : ℕ, n = Fintype.card H*m ∧ d • (m • ∑ y : H, y) ≠ 0

theorem Obstructed.arithmetic (hb : Obstructed G d n) :
    ∃ q m : ℕ, 2 ≤ q ∧ q ≤ Fintype.card G ∧ n = q*m ∧ Odd d ∧ Even q ∧ Odd m ∧
      ∀ t : ℕ, 2^t ∣ n → 2^t ∣ q := by
  obtain ⟨H,_,_,_,_,h₁,h₂,m,hm,hz⟩ := hb
  have hd : Odd d := Nat.not_even_iff_odd.mp (by
    intro he
    apply hz
    rw [smul_comm,PerfectCovers.Groups.even_multiple he,smul_zero])
  have hq : Even (Fintype.card H) := Nat.not_odd_iff_even.mp (by
    intro ho
    apply hz
    rw [PerfectCovers.Groups.odd_total ho,smul_zero,smul_zero])
  have ho : Odd m := Nat.not_even_iff_odd.mp (by
    intro he
    apply hz
    rw [PerfectCovers.Groups.even_multiple he,smul_zero])
  refine ⟨_,m,h₁,h₂,hm,hd,hq,ho,?_⟩
  intro t ht
  rw [hm] at ht
  exact (ho.coprime_two_left.pow_left t).dvd_of_dvd_mul_right ht

theorem obstruction_of_gap (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hg : Fintype.card G ≤ Q) (ht : Cut Q L α τ) (hQ : Q ≤ L)
    (hm : 2*(∑ i ∈ indices E, risk (trial w a i)) + Q ≤ (L:ℝ))
    (hτ : 1/(n:ℝ) ≤ τ) (hD : 0 ≤ D) (hDn : D ≤ n)
    (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ j, ‖coeff a χ j‖ ≤ D)
    (he : errorNumerator L D / n < 1 / (2*Q:ℝ))
    (hl : ∀ x ∉ choices (totalLaw w a E) α, totalLaw w a E x < τ^(L+1)/(Q:ℝ))
    (hb : totalLaw w a E (balance a) < α) : Obstructed G d n := by
  let S := choices (totalLaw w a E) α
  let K := periods S
  let π := QuotientAddGroup.mk' K
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hπ : ∀ x y, π x = π y ↔ -x+y ∈ periods S := fun _ _ => QuotientAddGroup.eq
  have hq := Fintype.card_le_of_surjective π hs
  have hh := image_gap (total_sample hd hn hw a E) hg ht hl hs hπ
  rw [← project_total] at hh
  have hm' : 2*(∑ i ∈ indices E, risk (trial w (project π a) i)) + Q ≤ (L:ℝ) := by
    refine le_trans ?_ hm
    gcongr with j
    exact project_risk hd hn hw π a j
  obtain ⟨F,hF⟩ := select_with_total hd hn hw (hq.trans hg) ht hQ hm' hτ hh
  have hu := hF.accurate hd hn hw (hq.trans hg) ht hD hDn (project_coeff π hs hc) he
  obtain ⟨m,hm,hz'⟩ := hF.forced hd hn hw (hq.trans hg) ht hu (by
    rw [project_balance]
    exact fun h => hb.not_ge (mem_choices.mp ((saturated hπ _).mp h)))
  have hn' : 2 ≤ Fintype.card (G ⧸ K) := by
    by_contra! h
    have hp := Fintype.card_pos (α:=G ⧸ K)
    have ho : Odd (Fintype.card (G ⧸ K)) := ⟨0,by omega⟩
    exact hz' (by rw [PerfectCovers.Groups.odd_total ho,smul_zero,smul_zero])
  exact ⟨G ⧸ K,inferInstance,inferInstance,π,hs,hn',hq,m,hm,hz'⟩

/-- With the total risk controlled separately, the thresholds can precede even d. -/
theorem finite_obstruction (Q : ℕ) (hQ : 1 ≤ Q) (M : ℝ) (hM : 1 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ d ≥ 3, ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G) (E : Finset (Coord d n)),
        Fintype.card G ≤ Q → cost w a ≤ M →
        (∑ i ∈ indices E, risk (trial w a i)) ≤ M → Marginals a →
        law w a E < η → Obstructed G d n := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*M+Q)
  have hL' : Q ≤ L := by exact_mod_cast (show (Q:ℝ) ≤ L by linarith)
  obtain ⟨η,hη,h⟩ := thresholds hQ L
  obtain ⟨N,hN,hlarge⟩ := large_orders Q L (4*M) hQ hη
  refine ⟨η,hη,N,hN,?_⟩
  intro d hd n hn w hw G _ _ a E hg ha hr hu hb
  obtain ⟨hn',hD,ht,he⟩ := hlarge n hn
  obtain ⟨α,τ,hα,hτ,hcut,hl⟩ := h G (totalLaw w a E) hg
  have hc (χ : AddChar G ℂ) (hχ : χ ≠ 0) (j : Fin d) : ‖coeff a χ j‖ ≤ 4*M :=
    (coeff_bound hd (by omega) hw (hu.coefficient (by omega) χ hχ) j).trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))
  rw [total_eq hd hn' hw] at hb
  exact obstruction_of_gap hd hn' hw hg hcut hL' (by linarith only [hL,hr]) (ht.trans hτ)
    (by linarith) hD hc he hl (hb.trans_le hα)

/-- Projecting modulo any involution doubles each fiber sum and thus kills the total. -/
theorem sum_in_pair {u : H} (hu : u ≠ 0) (hh : u+u = 0) :
    (∑ y : H, y) = 0 ∨ (∑ y : H, y) = u := by
  let K : AddSubgroup H :=
    { carrier := {x | x = 0 ∨ x = u}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hh]
      neg_mem' := by
        intro x hx
        rcases hx with rfl | rfl
        · exact Or.inl neg_zero
        exact Or.inr (neg_eq_iff_add_eq_zero.mpr hh) }
  let π := QuotientAddGroup.mk' K
  let _ : Fintype (H ⧸ K) := Fintype.ofFinite _
  have he (y : H ⧸ K) : (univ.filter (fun x => π x = y)).card = 2 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K y
    have hu' : x ≠ x+u := by simpa using hu
    have hs : univ.filter (fun z => π z = π x) = {x,x+u} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      rw [eq_comm (a:=π z)]
      rw [show π x = π z ↔ -x+z ∈ K from QuotientAddGroup.eq]
      change (-x+z = 0 ∨ -x+z = u) ↔ _
      rw [neg_add_eq_zero,neg_add_eq_iff_eq_add,eq_comm (a:=x)]
    rw [hs,card_pair hu']
  have hz : π (∑ y : H, y) = 0 := by
    rw [map_sum,← sum_fiberwise univ π π]
    have ht (y : H ⧸ K) : ∑ x ∈ univ.filter (fun x => π x = y), π x = (2:ℕ) • y := by
      rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2),sum_const,he]
    simp only [ht,two_nsmul,sum_add_distrib]
    exact (two_nsmul _).symm.trans (PerfectCovers.Groups.total_twice _)
  have hk : -(0:H) + ∑ y : H, y ∈ K :=
    QuotientAddGroup.eq.mp ((map_zero π).trans hz.symm)
  rw [neg_zero,zero_add] at hk
  exact hk

theorem nonzero_sum_iff_unique :
    (∑ y : H, y) ≠ 0 ↔ ∃! u : H, u ≠ 0 ∧ u+u = 0 := by
  constructor
  · intro hs
    have hh := PerfectCovers.Groups.total_twice H
    rw [two_nsmul] at hh
    exact ⟨_,⟨hs,hh⟩,fun v hv => ((sum_in_pair hv.1 hv.2).resolve_left hs).symm⟩
  rintro ⟨u,⟨hu,hh⟩,h⟩
  have he : ∑ y ∈ univ.erase u, y = 0 := by
    refine sum_involution (fun y _ => -y) ?_ ?_ ?_ (fun y _ => neg_neg y)
    · exact fun y _ => add_neg_cancel y
    · intro y hy hy' he
      exact (mem_erase.mp hy).1 (h y ⟨hy',neg_eq_iff_add_eq_zero.mp he⟩)
    · intro y hy
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      exact (mem_erase.mp hy).1 ((show y = -u by rw [← he,neg_neg]).trans (neg_eq_iff_add_eq_zero.mpr hh))
  rw [← add_sum_erase univ (fun y => y) (mem_univ u)]
  simpa only [id_eq,he,add_zero] using hu

end

end PositivePermanents.Blocks
