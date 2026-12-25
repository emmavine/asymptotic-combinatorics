module

public import BoundedDegree.Blocks.Data
public import BoundedDegree.Hypotheses

@[expose] public section

/-!
# Simple configurations of the block model and pairs of lists of factors (Proposition XI.2)

A simple datum `(π, τ)` is the same thing as a pair `(T₁, T₂)` of simple configurations of the colour model whose
graphs have the same union in each block: `T₁ = τ` and `T₂` is `τ` relabelled by `π`.
-/

namespace BoundedDegree.Blocks

open Finset Equiv BoundedDegree.Small
open scoped Classical Nat

noncomputable section

variable {N t k σ m : ℕ}

/-- The simple configurations of a family of permutations. -/
def simpleB (π : Fam N t k σ) : Finset (Perm (Half N t k σ)) :=
  avoid (cm π) (loops Prod.fst (cm π) ∪ doubles (Prod.fst : Half N t k σ → Fin N) (cm π))

lemma mem_avoid_all {H V Γ : Type*} [Fintype H] [DecidableEq H] {X : H → V} {γ : H → Γ} {τ : Perm H} :
    τ ∈ avoid γ (loops X γ ∪ doubles X γ) ↔ τ ∈ conf γ ∧ (∀ h, X h ≠ X (τ h)) ∧
      ∀ h h', X h = X h' → X (τ h) = X (τ h') → h = h' := by
  rw [mem_avoid]
  refine and_congr_right fun hc => ?_
  obtain ⟨s1, s2, s3⟩ := mem_conf.1 hc
  have noloop : (∀ B ∈ loops X γ, ¬ Sat τ B) ↔ ∀ h, X h ≠ X (τ h) := by
    constructor
    · intro H h e
      have hne : h ≠ τ h := (s2 h).symm
      exact H _ (mem_loops.2 ⟨h, τ h, hne, e, (s3 h).symm, rfl⟩) ((sat_loop hc hne).2 rfl)
    · intro H B hB hs
      obtain ⟨x, y, hxy, hX, -, rfl⟩ := mem_loops.1 hB
      have := (sat_loop hc hxy).1 hs
      exact H x (by rw [this]; exact hX)
  constructor
  · intro H
    have h1 := noloop.1 fun B hB => H B (mem_union_left _ hB)
    refine ⟨h1, fun h h' e1 e2 => ?_⟩
    by_contra hne
    have hb : τ h ≠ τ h' := fun e => hne (τ.injective e)
    have n1 : h ≠ τ h := (s2 h).symm
    have n2 : h' ≠ τ h' := (s2 h').symm
    refine H _ (mem_union_right _ (mem_doubles.2 ⟨h, τ h, h', τ h', hne, hb, e1, e2, h1 h, (s3 h).symm,
      (s3 h').symm, rfl⟩)) ((sat_double hc n1 n2).2 ⟨rfl, rfl⟩)
  · rintro ⟨h1, h2⟩ B hB
    rcases mem_union.1 hB with hB | hB
    · exact noloop.2 h1 B hB
    · obtain ⟨x, y, z, w, hac, -, hXac, hXbd, hXab, -, -, rfl⟩ := mem_doubles.1 hB
      intro hs
      have n1 : x ≠ y := fun e => hXab (by rw [e])
      have n2 : z ≠ w := fun e => hXab (by rw [hXac, hXbd, e])
      obtain ⟨e1, e2⟩ := (sat_double hc n1 n2).1 hs
      exact hac (h2 x z hXac (by rw [e1, e2]; exact hXbd))

variable (e : Fin t × Fin k ≃ Fin m)

/-- Half-edges of the block model as half-edges of the colour model. -/
def emb : Half N t k σ ≃ HE N (cst m σ) :=
  Equiv.prodCongr (Equiv.refl _)
    (((Equiv.prodAssoc (Fin t) (Fin k) (Fin σ)).symm.trans (Equiv.prodCongr e (Equiv.refl _))).trans
      (Equiv.sigmaEquivProd (Fin m) (Fin σ)).symm)

lemma vx_emb (h : Half N t k σ) : vx (emb e h) = h.1 := rfl

lemma cl_emb (h : Half N t k σ) : cl (emb e h) = e (h.2.1, h.2.2.1) := rfl

/-- The relabelling of the places by the permutations. -/
def relab (π : Fam N t k σ) : Perm (Half N t k σ) :=
  Equiv.prodShear (Equiv.refl (Fin N)) fun v => Equiv.prodShear (Equiv.refl (Fin t)) fun ι => π v ι

lemma relab_apply (π : Fam N t k σ) (v : Fin N) (ι : Fin t) (p : Fin k × Fin σ) :
    relab π (v, (ι, p)) = (v, (ι, π v ι p)) := rfl

/-- The colours of the block `ι`. -/
def Jb (ι : Fin t) : Finset (Fin m) := univ.image fun i => e (ι, i)

/-- The two configurations of the colour model. -/
def T1 (q : (_ : Fam N t k σ) × Perm (Half N t k σ)) : Perm (HE N (cst m σ)) := (emb e).permCongr q.2

def T2 (q : (_ : Fam N t k σ) × Perm (Half N t k σ)) : Perm (HE N (cst m σ)) :=
  ((relab q.1).trans (emb e)).permCongr q.2

lemma T1_apply (q : (_ : Fam N t k σ) × Perm (Half N t k σ)) (h : Half N t k σ) :
    T1 e q (emb e h) = emb e (q.2 h) := by
  unfold T1
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

lemma T2_apply (q : (_ : Fam N t k σ) × Perm (Half N t k σ)) (h : Half N t k σ) :
    T2 e q (emb e (relab q.1 h)) = emb e (relab q.1 (q.2 h)) := by
  unfold T2
  have : emb e (relab q.1 h) = ((relab q.1).trans (emb e)) h := rfl
  rw [this, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Simplicity only depends on vertices, hence is preserved by the relabellings. -/
lemma simple_transport {f : Half N t k σ ≃ HE N (cst m σ)} (hf : ∀ h, vx (f h) = h.1) {τ : Perm (Half N t k σ)}
    {T : Perm (HE N (cst m σ))} (hT : ∀ h, T (f h) = f (τ h)) :
    T ∈ simple N (cst m σ) ↔ (∀ h, τ (τ h) = h) ∧ (∀ h, τ h ≠ h) ∧ (∀ h, cl (f (τ h)) = cl (f h)) ∧
      (∀ h, h.1 ≠ (τ h).1) ∧ ∀ h h', h.1 = h'.1 → (τ h).1 = (τ h').1 → h = h' := by
  have c : ∀ P : HE N (cst m σ) → Prop, (∀ x, P x) ↔ ∀ h, P (f h) := fun P => f.surjective.forall
  rw [mem_simple, mem_conf]
  simp only [and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [c]; simp only [hT, f.injective.eq_iff]
  · rw [c]; simp only [hT, ne_eq, f.injective.eq_iff]
  · rw [c]; simp only [hT]
  · rw [c]; simp only [hT, hf]
  · rw [c]
    refine forall_congr' fun h => ?_
    rw [c]
    simp only [hT, hf, f.injective.eq_iff]

lemma mem_simpleB_iff (q : (_ : Fam N t k σ) × Perm (Half N t k σ)) :
    q.2 ∈ simpleB q.1 ↔ T1 e q ∈ simple N (cst m σ) ∧ T2 e q ∈ simple N (cst m σ) := by
  rw [simple_transport (f := emb e) (fun _ => rfl) (T1_apply e q),
    simple_transport (f := (relab q.1).trans (emb e)) (τ := q.2) (fun _ => rfl) (T2_apply e q),
    simpleB, mem_avoid_all, mem_conf]
  have key : (∀ h, cm q.1 (q.2 h) = cm q.1 h)
      ↔ (∀ h, cl (emb e (q.2 h)) = cl (emb e h)) ∧
        ∀ h, cl (((relab q.1).trans (emb e)) (q.2 h)) = cl (((relab q.1).trans (emb e)) h) := by
    rw [← forall_and]
    refine forall_congr' fun h => ?_
    have a : ∀ h, cl (((relab q.1).trans (emb e)) h) = e (h.2.1, (q.1 h.1 h.2.1 h.2.2).1) := fun _ => rfl
    rw [a, a, cl_emb, cl_emb, e.injective.eq_iff, e.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
    unfold cm
    rw [Prod.mk.injEq, Prod.mk.injEq]
    tauto
  rw [key]
  tauto

/-- The pairs of simple configurations with the same union in each block. -/
def Qset (N σ : ℕ) : Finset (Perm (HE N (cst m σ)) × Perm (HE N (cst m σ))) :=
  (simple N (cst m σ) ×ˢ simple N (cst m σ)).filter fun p =>
    ∀ ι : Fin t, unionG (Jb e ι) (graphOf p.1) = unionG (Jb e ι) (graphOf p.2)

lemma unionG_adj (e : Fin t × Fin k ≃ Fin m) (ι : Fin t) {T : Perm (HE N (cst m σ))}
    (hT : T ∈ simple N (cst m σ)) (v w : Fin N) :
    (unionG (Jb e ι) (graphOf T)).Adj v w ↔
      ∃ p q : Fin k × Fin σ, T (emb e (v, (ι, p))) = emb e (w, (ι, q)) := by
  have hc := (mem_simple.1 hT).1
  unfold unionG Jb
  have sa : ∀ (S : Finset (Fin k)) (G : Fin k → SimpleGraph (Fin N)), (S.sup G).Adj v w ↔ ∃ i ∈ S, (G i).Adj v w := by
    intro S G
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih => simp [sup_insert, ih]
  rw [sup_image, sa]
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨x, y, hxy⟩ := (graphOf_adj hT).1 h
    exact ⟨(i, x), (i, y), hxy⟩
  · rintro ⟨⟨i, x⟩, ⟨j, y⟩, h⟩
    have := (mem_conf.1 hc).2.2 (emb e (v, (ι, (i, x))))
    rw [h, cl_emb, cl_emb, e.injective.eq_iff, Prod.mk.injEq] at this
    obtain rfl : j = i := this.2
    exact ⟨j, mem_univ _, (graphOf_adj hT).2 ⟨x, y, h⟩⟩

/-- The simple data are the pairs of simple colour configurations. -/
lemma card_data : ∑ π : Fam N t k σ, (simpleB π).card = (Qset e N σ).card := by
  rw [← card_sigma]
  refine card_bij (fun q _ => (T1 e q, T2 e q)) (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun p hp => ?_)
  · have hs := (mem_sigma.1 hq).2
    obtain ⟨h1, h2⟩ := (mem_simpleB_iff e q).1 hs
    refine mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, fun ι => ?_⟩
    ext v w
    rw [unionG_adj e ι h1, unionG_adj e ι h2]
    have hcm := (mem_conf.1 (mem_avoid.1 hs).1).2.2
    constructor
    · rintro ⟨p, r, h⟩
      rw [T1_apply, (emb e).injective.eq_iff] at h
      refine ⟨q.1 v ι p, q.1 w ι r, ?_⟩
      have := T2_apply e q (v, (ι, p))
      rwa [h, relab_apply, relab_apply] at this
    · rintro ⟨p, r, h⟩
      have := T2_apply e q (v, (ι, (q.1 v ι).symm p))
      rw [relab_apply, Equiv.apply_symm_apply, h, (emb e).injective.eq_iff] at this
      have hb := hcm (v, (ι, (q.1 v ι).symm p))
      set z := q.2 (v, (ι, (q.1 v ι).symm p)) with hz
      have z1 : z.1 = w := (congrArg Prod.fst this).symm
      have z2 : z.2.1 = ι := congrArg Prod.fst hb
      refine ⟨(q.1 v ι).symm p, z.2.2, ?_⟩
      rw [T1_apply, ← hz]
      exact congrArg (emb e) (Prod.ext z1 (Prod.ext z2 rfl))
  · have hs := (mem_sigma.1 hq).2
    have hs' := (mem_sigma.1 hq').2
    obtain ⟨-, h2⟩ := (mem_simpleB_iff e q).1 hs
    obtain ⟨π, τ⟩ := q
    obtain ⟨π', τ'⟩ := q'
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain rfl : τ = τ' := (emb e).permCongr.injective e1
    have : π = π' := by
      funext v ι
      refine Equiv.ext fun p => ?_
      set z := τ (v, (ι, p)) with hz
      have a := T2_apply e ⟨π, τ⟩ (v, (ι, p))
      have b := T2_apply e ⟨π', τ⟩ (v, (ι, p))
      rw [← e2] at b
      simp only at a b
      rw [← hz] at a b
      have i2 := (mem_simple.1 h2).2.2
      have zz : z = (z.1, (z.2.1, z.2.2)) := rfl
      have := i2 (emb e (relab π (v, (ι, p)))) (emb e (relab π' (v, (ι, p)))) rfl (by rw [a, b]; rfl)
      have := (emb e).injective this
      rw [relab_apply, relab_apply] at this
      exact congrArg (fun x => x.2.2) this
    subst this
    rfl
  · obtain ⟨hm, hu⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    obtain ⟨S1, S2⟩ := p
    simp only at h1 h2 hu
    set τ : Perm (Half N t k σ) := (emb e).symm.permCongr S1 with hτ
    have S1τ : ∀ h, S1 (emb e h) = emb e (τ h) := by
      intro h
      rw [hτ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have bl : ∀ (T : Perm (HE N (cst m σ))), T ∈ simple N (cst m σ) → ∀ (v : Fin N) (ι : Fin t)
        (p : Fin k × Fin σ), ∃ (w : Fin N) (r : Fin k × Fin σ),
          T (emb e (v, (ι, p))) = emb e (w, (ι, r)) ∧ r.1 = p.1 := by
      intro T hT v ι p
      have hc := (mem_conf.1 (mem_simple.1 hT).1).2.2 (emb e (v, (ι, p)))
      set z := (emb e).symm (T (emb e (v, (ι, p)))) with hz
      have ez : T (emb e (v, (ι, p))) = emb e z := by rw [hz, Equiv.apply_symm_apply]
      rw [ez, cl_emb, cl_emb, e.injective.eq_iff, Prod.mk.injEq] at hc
      refine ⟨z.1, z.2.2, ?_, hc.2⟩
      rw [ez]
      exact congrArg (emb e) (Prod.ext rfl (Prod.ext hc.1 rfl))
    have ex : ∀ (v : Fin N) (ι : Fin t) (p : Fin k × Fin σ),
        ∃ p' : Fin k × Fin σ, vx (S2 (emb e (v, (ι, p')))) = vx (S1 (emb e (v, (ι, p)))) := by
      intro v ι p
      obtain ⟨w, r, h, -⟩ := bl S1 h1 v ι p
      have : (unionG (Jb e ι) (graphOf S1)).Adj v w := (unionG_adj e ι h1 v w).2 ⟨p, r, h⟩
      rw [hu ι] at this
      obtain ⟨p', r', h'⟩ := (unionG_adj e ι h2 v w).1 this
      exact ⟨p', by rw [h', h]; rfl⟩
    choose f hf using ex
    have finj : ∀ v ι, Function.Injective (f v ι) := by
      intro v ι p p' h
      have a := hf v ι p
      have b := hf v ι p'
      rw [h] at a
      have := (mem_simple.1 h1).2.2 (emb e (v, (ι, p))) (emb e (v, (ι, p'))) rfl (a.symm.trans b)
      exact congrArg (fun x => x.2.2) ((emb e).injective this)
    set π : Fam N t k σ := fun v ι => Equiv.ofBijective (f v ι) (Finite.injective_iff_bijective.1 (finj v ι))
      with hπ
    have T1e : T1 e ⟨π, τ⟩ = S1 := by
      unfold T1
      refine Equiv.ext fun x => ?_
      obtain ⟨h, rfl⟩ := (emb e).surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, S1τ]
    have T2e : T2 e ⟨π, τ⟩ = S2 := by
      refine Equiv.ext fun x => ?_
      obtain ⟨⟨v, ι, p'⟩, rfl⟩ := (emb e).surjective x
      obtain ⟨p, rfl⟩ := (π v ι).surjective p'
      rw [← relab_apply]
      refine (T2_apply e ⟨π, τ⟩ (v, (ι, p))).trans ?_
      simp only
      obtain ⟨w, r, h, -⟩ := bl S1 h1 v ι p
      have τh : τ (v, (ι, p)) = (w, (ι, r)) := (emb e).injective ((S1τ _).symm.trans h)
      rw [τh, relab_apply, relab_apply]
      obtain ⟨w', r', h', -⟩ := bl S2 h2 v ι (f v ι p)
      have ww : w' = w := by
        have := hf v ι p
        rwa [h, h'] at this
      subst ww
      change emb e (w', (ι, f w' ι r)) = S2 (emb e (v, (ι, f v ι p)))
      rw [h']
      have back : S2 (emb e (w', (ι, r'))) = emb e (v, (ι, f v ι p)) := by
        rw [← h']; exact (mem_conf.1 (mem_simple.1 h2).1).1 _
      have back1 : S1 (emb e (w', (ι, r))) = emb e (v, (ι, p)) := by
        rw [← h]; exact (mem_conf.1 (mem_simple.1 h1).1).1 _
      have := (mem_simple.1 h2).2.2 (emb e (w', (ι, f w' ι r))) (emb e (w', (ι, r'))) rfl (by
        rw [hf w' ι r, back1, back]; rfl)
      exact this.trans rfl |>.symm ▸ rfl
    have hs : τ ∈ simpleB π := by
      refine (mem_simpleB_iff e ⟨π, τ⟩).2 ⟨?_, ?_⟩
      · rw [T1e]; exact h1
      · rw [T2e]; exact h2
    exact ⟨⟨π, τ⟩, mem_sigma.2 ⟨mem_univ _, hs⟩, Prod.ext T1e T2e⟩

/-- The pairs of lists with the same union in each block. -/
def Pset (N σ : ℕ) : Finset ((Fin m → SimpleGraph (Fin N)) × (Fin m → SimpleGraph (Fin N))) :=
  (lists N (cst m σ) univ ×ˢ lists N (cst m σ) univ).filter fun p =>
    ∀ ι : Fin t, unionG (Jb e ι) p.1 = unionG (Jb e ι) p.2

lemma card_Qset : (Qset e N σ).card = (Pset e N σ).card * ((σ ! ^ N) ^ m * (σ ! ^ N) ^ m) := by
  have fib : ∀ F ∈ lists N (cst m σ) univ,
      ((simple N (cst m σ)).filter fun T => graphOf T = F).card = (σ ! ^ N) ^ m := by
    intro F hF
    rw [card_fibre hF]
    simp [cst]
  have maps : ∀ p ∈ Qset e N σ, (graphOf p.1, graphOf p.2) ∈ Pset e N σ := by
    intro p hp
    obtain ⟨h, hu⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 h
    exact mem_filter.2 ⟨mem_product.2 ⟨graphOf_mem h1, graphOf_mem h2⟩, hu⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => (graphOf p.1, graphOf p.2)) (t := Pset e N σ)
    (fun p hp => maps p hp)]
  have : ∀ F ∈ Pset e N σ, ((Qset e N σ).filter fun p => (graphOf p.1, graphOf p.2) = F).card
      = (σ ! ^ N) ^ m * (σ ! ^ N) ^ m := by
    intro F hF
    obtain ⟨h, hu⟩ := mem_filter.1 hF
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have es : (Qset e N σ).filter (fun p => (graphOf p.1, graphOf p.2) = F)
        = ((simple N (cst m σ)).filter fun T => graphOf T = F.1)
          ×ˢ ((simple N (cst m σ)).filter fun T => graphOf T = F.2) := by
      ext ⟨a, b⟩
      simp only [Qset, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, -⟩, he⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
        exact ⟨⟨ha, e1⟩, hb, e2⟩
      · rintro ⟨⟨ha, e1⟩, hb, e2⟩
        refine ⟨⟨⟨ha, hb⟩, fun ι => by rw [e1, e2]; exact hu ι⟩, ?_⟩
        rw [e1, e2]
    rw [es, card_product, fib _ h1, fib _ h2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul]

/-- **The number of simple configurations of all the families is a number of pairs of lists.** -/
theorem sum_simpleB : ∑ π : Fam N t k σ, (simpleB π).card = (Pset e N σ).card * σ ! ^ (2 * (m * N)) := by
  rw [card_data e, card_Qset]
  congr 1
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

end

end BoundedDegree.Blocks
