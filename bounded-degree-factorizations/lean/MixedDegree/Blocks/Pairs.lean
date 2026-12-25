module

public import MixedDegree.Blocks.Family
public import BoundedDegree.Blocks.Pairs

@[expose] public section

/-!
# Simple configurations of the block model and pairs of lists of factors (XI.2), mixed degrees
-/

namespace MixedDegree.Blocks

open Finset Equiv BoundedDegree BoundedDegree.Small
open scoped Classical Nat

noncomputable section

variable {N t M : ℕ} {m : Fin t → ℕ} {a : (ι : Fin t) → Fin (m ι) → ℕ}

/-- The simple configurations of a family of permutations. -/
def simpleB (π : Fam N a) : Finset (Perm (Half N a)) :=
  avoid (cm π) (loops Prod.fst (cm π) ∪ doubles (Prod.fst : Half N a → Fin N) (cm π))

variable (e : (Σ ι, Fin (m ι)) ≃ Fin M) {d : Fin M → ℕ} (hd : ∀ x, d (e x) = a x.1 x.2)

/-- The places of the block model as places of the colour model. -/
def embS : (Σ ι, Pl (a ι)) ≃ Σ c : Fin M, Fin (d c) :=
  (Equiv.sigmaAssoc fun ι (i : Fin (m ι)) => Fin (a ι i)).symm.trans
    (Equiv.sigmaCongr e fun x => finCongr (hd x).symm)

/-- Half-edges of the block model as half-edges of the colour model. -/
def emb : Half N a ≃ HE N d := Equiv.prodCongr (Equiv.refl _) (embS e hd)

lemma vx_emb (h : Half N a) : vx (emb e hd h) = h.1 := rfl

lemma cl_emb (h : Half N a) : Small.cl (emb e hd h) = e ⟨h.2.1, h.2.2.1⟩ := rfl

lemma emb_he (v : Fin N) (ι : Fin t) (i : Fin (m ι)) (x : Fin (a ι i)) :
    emb e hd (v, ⟨ι, ⟨i, x⟩⟩) = (v, ⟨e ⟨ι, i⟩, finCongr (hd ⟨ι, i⟩).symm x⟩) := rfl

/-- The relabelling of the places by the permutations. -/
def relab (π : Fam N a) : Perm (Half N a) :=
  Equiv.prodShear (Equiv.refl (Fin N)) fun v => Equiv.sigmaCongrRight fun ι => π v ι

lemma relab_apply (π : Fam N a) (v : Fin N) (ι : Fin t) (p : Pl (a ι)) :
    relab π (v, ⟨ι, p⟩) = (v, ⟨ι, π v ι p⟩) := rfl

/-- The colours of the block `ι`. -/
def Jb (ι : Fin t) : Finset (Fin M) := univ.image fun i => e ⟨ι, i⟩

/-- The two configurations of the colour model. -/
def T1 (q : (_ : Fam N a) × Perm (Half N a)) : Perm (HE N d) := (emb e hd).permCongr q.2

def T2 (q : (_ : Fam N a) × Perm (Half N a)) : Perm (HE N d) :=
  ((relab q.1).trans (emb e hd)).permCongr q.2

lemma T1_apply (q : (_ : Fam N a) × Perm (Half N a)) (h : Half N a) :
    T1 e hd q (emb e hd h) = emb e hd (q.2 h) := by
  unfold T1
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

lemma T2_apply (q : (_ : Fam N a) × Perm (Half N a)) (h : Half N a) :
    T2 e hd q (emb e hd (relab q.1 h)) = emb e hd (relab q.1 (q.2 h)) := by
  unfold T2
  have : emb e hd (relab q.1 h) = ((relab q.1).trans (emb e hd)) h := rfl
  rw [this, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Simplicity only depends on vertices, hence is preserved by the relabellings. -/
lemma simple_transport {f : Half N a ≃ HE N d} (hf : ∀ h, vx (f h) = h.1) {τ : Perm (Half N a)}
    {T : Perm (HE N d)} (hT : ∀ h, T (f h) = f (τ h)) :
    T ∈ simple N d ↔ (∀ h, τ (τ h) = h) ∧ (∀ h, τ h ≠ h) ∧ (∀ h, Small.cl (f (τ h)) = Small.cl (f h)) ∧
      (∀ h, h.1 ≠ (τ h).1) ∧ ∀ h h', h.1 = h'.1 → (τ h).1 = (τ h').1 → h = h' := by
  have c : ∀ P : HE N d → Prop, (∀ x, P x) ↔ ∀ h, P (f h) := fun P => f.surjective.forall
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

lemma cl_iff (h h' : Half N a) :
    Small.cl (emb e hd h) = Small.cl (emb e hd h') ↔ (⟨h.2.1, h.2.2.1⟩ : Σ ι, Fin (m ι)) = ⟨h'.2.1, h'.2.2.1⟩ := by
  rw [cl_emb, cl_emb, e.injective.eq_iff]

lemma mem_simpleB_iff (q : (_ : Fam N a) × Perm (Half N a)) :
    q.2 ∈ simpleB q.1 ↔ T1 e hd q ∈ simple N d ∧ T2 e hd q ∈ simple N d := by
  rw [simple_transport (f := emb e hd) (fun _ => rfl) (T1_apply e hd q),
    simple_transport (f := (relab q.1).trans (emb e hd)) (τ := q.2) (fun _ => rfl) (T2_apply e hd q),
    simpleB, BoundedDegree.Blocks.mem_avoid_all, mem_conf]
  have key : (∀ h, cm q.1 (q.2 h) = cm q.1 h)
      ↔ (∀ h, Small.cl (emb e hd (q.2 h)) = Small.cl (emb e hd h)) ∧
        ∀ h, Small.cl (((relab q.1).trans (emb e hd)) (q.2 h)) = Small.cl (((relab q.1).trans (emb e hd)) h) := by
    rw [← forall_and]
    refine forall_congr' fun h => ?_
    have r : ∀ h, ((relab q.1).trans (emb e hd)) h = emb e hd (relab q.1 h) := fun _ => rfl
    rw [r, r, cl_iff, cl_iff]
    generalize q.2 h = h'
    obtain ⟨v, ι, p⟩ := h
    obtain ⟨w, κ, p'⟩ := h'
    change (⟨κ, (p'.1, (q.1 w κ p').1)⟩ : Lb m) = ⟨ι, (p.1, (q.1 v ι p).1)⟩ ↔
      (⟨κ, p'.1⟩ : Σ ι, Fin (m ι)) = ⟨ι, p.1⟩ ∧
        (⟨κ, (q.1 w κ p').1⟩ : Σ ι, Fin (m ι)) = ⟨ι, (q.1 v ι p).1⟩
    simp only [Sigma.mk.inj_iff]
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      obtain ⟨u, v⟩ := Prod.mk.inj (eq_of_heq h2)
      exact ⟨⟨rfl, heq_of_eq u⟩, rfl, heq_of_eq v⟩
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      subst h1
      exact ⟨rfl, heq_of_eq (Prod.ext (eq_of_heq h2) (eq_of_heq h3))⟩
  rw [key]
  tauto

/-- The pairs of simple configurations with the same union in each block. -/
def Qset (N : ℕ) (d : Fin M → ℕ) : Finset (Perm (HE N d) × Perm (HE N d)) :=
  (simple N d ×ˢ simple N d).filter fun p =>
    ∀ ι : Fin t, unionG (Jb e ι) (graphOf p.1) = unionG (Jb e ι) (graphOf p.2)

include hd in
lemma unionG_adj (ι : Fin t) {T : Perm (HE N d)} (hT : T ∈ simple N d) (v w : Fin N) :
    (unionG (Jb e ι) (graphOf T)).Adj v w ↔
      ∃ p q : Pl (a ι), T (emb e hd (v, ⟨ι, p⟩)) = emb e hd (w, ⟨ι, q⟩) := by
  have hc := (mem_simple.1 hT).1
  unfold unionG Jb
  have sa : ∀ {κ : Type} (S : Finset κ) (G : κ → SimpleGraph (Fin N)), (S.sup G).Adj v w ↔ ∃ i ∈ S, (G i).Adj v w := by
    intro κ S G
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih => simp [sup_insert, ih]
  rw [sup_image, sa]
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨x, y, hxy⟩ := (graphOf_adj hT).1 h
    refine ⟨⟨i, finCongr (hd ⟨ι, i⟩) x⟩, ⟨i, finCongr (hd ⟨ι, i⟩) y⟩, ?_⟩
    have E : ∀ (u : Fin N) (z : Fin (d (e ⟨ι, i⟩))),
        emb e hd (u, ⟨ι, ⟨i, finCongr (hd ⟨ι, i⟩) z⟩⟩) = (u, ⟨e ⟨ι, i⟩, z⟩) := fun u z => rfl
    rw [E, E]
    exact hxy
  · rintro ⟨⟨i, x⟩, ⟨j, y⟩, h⟩
    have := (mem_conf.1 hc).2.2 (emb e hd (v, ⟨ι, ⟨i, x⟩⟩))
    rw [h, cl_iff] at this
    obtain rfl : j = i := eq_of_heq (Sigma.mk.inj_iff.1 this).2
    refine ⟨j, mem_univ _, (graphOf_adj hT).2 ⟨_, _, h⟩⟩

include hd in
/-- The simple data are the pairs of simple colour configurations. -/
lemma card_data : ∑ π : Fam N a, (simpleB π).card = (Qset e N d).card := by
  rw [← card_sigma]
  refine card_bij (fun q _ => (T1 e hd q, T2 e hd q)) (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun p hp => ?_)
  · have hs := (mem_sigma.1 hq).2
    obtain ⟨h1, h2⟩ := (mem_simpleB_iff e hd q).1 hs
    refine mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, fun ι => ?_⟩
    ext v w
    rw [unionG_adj e hd ι h1, unionG_adj e hd ι h2]
    have hcm := (mem_conf.1 (mem_avoid.1 hs).1).2.2
    constructor
    · rintro ⟨p, r, h⟩
      rw [T1_apply, (emb e hd).injective.eq_iff] at h
      refine ⟨q.1 v ι p, q.1 w ι r, ?_⟩
      have := T2_apply e hd q (v, ⟨ι, p⟩)
      rwa [h, relab_apply, relab_apply] at this
    · rintro ⟨p, r, h⟩
      have := T2_apply e hd q (v, ⟨ι, (q.1 v ι).symm p⟩)
      rw [relab_apply, Equiv.apply_symm_apply, h, (emb e hd).injective.eq_iff] at this
      have hb := hcm (v, ⟨ι, (q.1 v ι).symm p⟩)
      set z := q.2 (v, ⟨ι, (q.1 v ι).symm p⟩) with hz
      obtain ⟨zv, κ, zp⟩ := z
      have z1 : w = zv := congrArg Prod.fst this
      have z2 : κ = ι := congrArg Sigma.fst hb
      subst z2
      subst z1
      refine ⟨(q.1 v κ).symm p, zp, ?_⟩
      rw [T1_apply, ← hz]
  · have hs := (mem_sigma.1 hq).2
    have hs' := (mem_sigma.1 hq').2
    obtain ⟨-, h2⟩ := (mem_simpleB_iff e hd q).1 hs
    obtain ⟨π, τ⟩ := q
    obtain ⟨π', τ'⟩ := q'
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain rfl : τ = τ' := (emb e hd).permCongr.injective e1
    have : π = π' := by
      funext v ι
      refine Equiv.ext fun p => ?_
      have A := T2_apply e hd ⟨π, τ⟩ (v, ⟨ι, p⟩)
      have B := T2_apply e hd ⟨π', τ⟩ (v, ⟨ι, p⟩)
      rw [← e2] at B
      simp only at A B
      have i2 := (mem_simple.1 h2).2.2
      have := i2 (emb e hd (relab π (v, ⟨ι, p⟩))) (emb e hd (relab π' (v, ⟨ι, p⟩))) rfl (by rw [A, B]; rfl)
      have := (emb e hd).injective this
      rw [relab_apply, relab_apply] at this
      exact eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj this).2).2
    subst this
    rfl
  · obtain ⟨hm, hu⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    obtain ⟨S1, S2⟩ := p
    simp only at h1 h2 hu
    set τ : Perm (Half N a) := (emb e hd).symm.permCongr S1 with hτ
    have S1τ : ∀ h, S1 (emb e hd h) = emb e hd (τ h) := by
      intro h
      rw [hτ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have bl : ∀ (T : Perm (HE N d)), T ∈ simple N d → ∀ (v : Fin N) (ι : Fin t)
        (p : Pl (a ι)), ∃ (w : Fin N) (r : Pl (a ι)),
          T (emb e hd (v, ⟨ι, p⟩)) = emb e hd (w, ⟨ι, r⟩) ∧ r.1 = p.1 := by
      intro T hT v ι p
      have hc := (mem_conf.1 (mem_simple.1 hT).1).2.2 (emb e hd (v, ⟨ι, p⟩))
      obtain ⟨z, ez⟩ : ∃ z, T (emb e hd (v, ⟨ι, p⟩)) = emb e hd z :=
        ⟨(emb e hd).symm _, ((emb e hd).apply_symm_apply _).symm⟩
      rw [ez, cl_iff] at hc
      obtain ⟨w, κ, r⟩ := z
      obtain ⟨c1, c2⟩ := Sigma.mk.inj_iff.1 hc
      simp only at c1
      subst c1
      exact ⟨w, r, ez, eq_of_heq c2⟩
    have ex : ∀ (v : Fin N) (ι : Fin t) (p : Pl (a ι)),
        ∃ p' : Pl (a ι), vx (S2 (emb e hd (v, ⟨ι, p'⟩))) = vx (S1 (emb e hd (v, ⟨ι, p⟩))) := by
      intro v ι p
      obtain ⟨w, r, h, -⟩ := bl S1 h1 v ι p
      have : (unionG (Jb e ι) (graphOf S1)).Adj v w := (unionG_adj e hd ι h1 v w).2 ⟨p, r, h⟩
      rw [hu ι] at this
      obtain ⟨p', r', h'⟩ := (unionG_adj e hd ι h2 v w).1 this
      exact ⟨p', by rw [h', h]; rfl⟩
    choose f hf using ex
    have finj : ∀ v ι, Function.Injective (f v ι) := by
      intro v ι p p' h
      have A := hf v ι p
      have B := hf v ι p'
      rw [h] at A
      have := (mem_simple.1 h1).2.2 (emb e hd (v, ⟨ι, p⟩)) (emb e hd (v, ⟨ι, p'⟩)) rfl (A.symm.trans B)
      exact eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj ((emb e hd).injective this)).2).2
    set π : Fam N a := fun v ι => Equiv.ofBijective (f v ι) (Finite.injective_iff_bijective.1 (finj v ι))
      with hπ
    have T1e : T1 e hd ⟨π, τ⟩ = S1 := by
      unfold T1
      refine Equiv.ext fun x => ?_
      obtain ⟨h, rfl⟩ := (emb e hd).surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, S1τ]
    have T2e : T2 e hd ⟨π, τ⟩ = S2 := by
      refine Equiv.ext fun x => ?_
      obtain ⟨⟨v, ι, p'⟩, rfl⟩ := (emb e hd).surjective x
      obtain ⟨p, rfl⟩ := (π v ι).surjective p'
      rw [← relab_apply]
      refine (T2_apply e hd ⟨π, τ⟩ (v, ⟨ι, p⟩)).trans ?_
      simp only
      obtain ⟨w, r, h, -⟩ := bl S1 h1 v ι p
      have τh : τ (v, ⟨ι, p⟩) = (w, ⟨ι, r⟩) := (emb e hd).injective ((S1τ _).symm.trans h)
      rw [τh, relab_apply, relab_apply]
      obtain ⟨w', r', h', -⟩ := bl S2 h2 v ι (f v ι p)
      have ww : w' = w := by
        have := hf v ι p
        rwa [h, h'] at this
      subst ww
      change emb e hd (w', ⟨ι, f w' ι r⟩) = S2 (emb e hd (v, ⟨ι, f v ι p⟩))
      rw [h']
      have back : S2 (emb e hd (w', ⟨ι, r'⟩)) = emb e hd (v, ⟨ι, f v ι p⟩) := by
        rw [← h']; exact (mem_conf.1 (mem_simple.1 h2).1).1 _
      have back1 : S1 (emb e hd (w', ⟨ι, r⟩)) = emb e hd (v, ⟨ι, p⟩) := by
        rw [← h]; exact (mem_conf.1 (mem_simple.1 h1).1).1 _
      have := (mem_simple.1 h2).2.2 (emb e hd (w', ⟨ι, f w' ι r⟩)) (emb e hd (w', ⟨ι, r'⟩)) rfl (by
        rw [hf w' ι r, back1, back]; rfl)
      exact this
    have hs : τ ∈ simpleB π := by
      refine (mem_simpleB_iff e hd ⟨π, τ⟩).2 ⟨?_, ?_⟩
      · rw [T1e]; exact h1
      · rw [T2e]; exact h2
    exact ⟨⟨π, τ⟩, mem_sigma.2 ⟨mem_univ _, hs⟩, Prod.ext T1e T2e⟩

/-- The pairs of lists with the same union in each block. -/
def Pset (N : ℕ) (d : Fin M → ℕ) : Finset ((Fin M → SimpleGraph (Fin N)) × (Fin M → SimpleGraph (Fin N))) :=
  (lists N d univ ×ˢ lists N d univ).filter fun p =>
    ∀ ι : Fin t, unionG (Jb e ι) p.1 = unionG (Jb e ι) p.2

lemma card_Qset : (Qset e N d).card = (Pset e N d).card * ((∏ i, (d i)! ^ N) * ∏ i, (d i)! ^ N) := by
  have fib : ∀ F ∈ lists N d univ,
      ((simple N d).filter fun T => graphOf T = F).card = ∏ i, (d i)! ^ N := fun F hF => card_fibre hF
  have maps : ∀ p ∈ Qset e N d, (graphOf p.1, graphOf p.2) ∈ Pset e N d := by
    intro p hp
    obtain ⟨h, hu⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 h
    exact mem_filter.2 ⟨mem_product.2 ⟨graphOf_mem h1, graphOf_mem h2⟩, hu⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => (graphOf p.1, graphOf p.2)) (t := Pset e N d)
    (fun p hp => maps p hp)]
  have : ∀ F ∈ Pset e N d, ((Qset e N d).filter fun p => (graphOf p.1, graphOf p.2) = F).card
      = (∏ i, (d i)! ^ N) * ∏ i, (d i)! ^ N := by
    intro F hF
    obtain ⟨h, hu⟩ := mem_filter.1 hF
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have es : (Qset e N d).filter (fun p => (graphOf p.1, graphOf p.2) = F)
        = ((simple N d).filter fun T => graphOf T = F.1)
          ×ˢ ((simple N d).filter fun T => graphOf T = F.2) := by
      ext ⟨x, y⟩
      simp only [Qset, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, -⟩, he⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
        exact ⟨⟨hx, e1⟩, hy, e2⟩
      · rintro ⟨⟨hx, e1⟩, hy, e2⟩
        refine ⟨⟨⟨hx, hy⟩, fun ι => by rw [e1, e2]; exact hu ι⟩, ?_⟩
        rw [e1, e2]
    rw [es, card_product, fib _ h1, fib _ h2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul]

include hd in
/-- **The number of simple configurations of all the families is a number of pairs of lists.** -/
theorem sum_simpleB : ∑ π : Fam N a, (simpleB π).card
    = (Pset e N d).card * ((∏ i, (d i)! ^ N) * ∏ i, (d i)! ^ N) := by
  rw [card_data e hd, card_Qset]

end

end MixedDegree.Blocks
