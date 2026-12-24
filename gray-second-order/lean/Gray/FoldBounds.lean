module

public import Gray.FoldMark

/-!
# Counting bound for the joining of the last four layers
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph Splicing Finset

abbrev Alphabet (V : Type) := V ⊕ Sym2 V ⊕ Sym2 V

variable {V : Type} [Fintype V] {X R Y Y' : SimpleGraph V}

noncomputable def letters (X : SimpleGraph V) : Finset (Alphabet V) :=
  Finset.univ.disjSum ((Set.toFinite X.edgeSet).toFinset.disjSum (Set.toFinite X.edgeSet).toFinset)

lemma lettersSize (d : ℕ) (hd : ∀ x, deg X x ≤ d) (hd' : 1 ≤ d) :
    (letters X).card ≤ 2 * Fintype.card V * d := by
  classical
  have he : 2 * X.edgeFinset.card ≤ Fintype.card V * d := by
    rw [← X.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _x : V, d := sum_le_sum fun x _ => by rw [← ncard_neighborSet]; exact hd x
      _ = _ := by simp
  have hm : Fintype.card V ≤ Fintype.card V * d := Nat.le_mul_of_pos_right _ hd'
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at he
  simp only [letters,card_disjSum,card_univ,← Set.ncard_eq_toFinset_card]
  rw [mul_assoc]
  omega

namespace Cut

noncomputable def code (C : Cut X R Y) : Finset (Alphabet V) :=
  (Set.toFinite C.B.S).toFinset.disjSum
    ((Set.toFinite (boundary Y C.B.S).edgeSet).toFinset.disjSum (Set.toFinite C.F.edgeSet).toFinset)

lemma codeSub (C : Cut X R Y) (hy : Y ≤ X) : C.code ⊆ letters X := by
  apply Finset.disjSum_mono (subset_univ _)
  apply Finset.disjSum_mono
  · intro z hz
    simp only [Set.Finite.mem_toFinset] at hz ⊢
    exact edgeSet_mono (show boundary Y C.B.S ≤ X from fun _ _ h => hy h.1) hz
  · intro z hz
    simp only [Set.Finite.mem_toFinset] at hz ⊢
    exact edgeSet_mono C.sub hz

lemma codeSize (C : Cut X R Y) (hy : Augmented Y R) :
    C.code.card ≤ 19 * (Nat.card (Y ⊔ R).ConnectedComponent + R.edgeSet.ncard) := by
  have hd : ∀ x, deg Y x ≤ 2 := fun x => Nat.le.intro (hy x)
  have he := boundaryBound Y hd C.B.S
  have hs := C.small
  have hf := C.links
  simp only [code,card_disjSum,← Set.ncard_eq_toFinset_card]
  omega

lemma eqData (C : Cut X R Y) (C' : Cut X R Y') (h : C.code = C'.code) :
    C.B.S = C'.B.S ∧ boundary Y C.B.S = boundary Y' C'.B.S ∧ C.F = C'.F := by
  simp only [code,disjSum_inj] at h
  refine ⟨?_,edgeSet_injective ?_,edgeSet_injective ?_⟩
  · simpa using congrArg (fun s : Finset V => (s : Set V)) h.1
  · simpa using congrArg (fun s : Finset (Sym2 V) => (s : Set (Sym2 V))) h.2.1
  · simpa using congrArg (fun s : Finset (Sym2 V) => (s : Set (Sym2 V))) h.2.2

lemma transfer (C : Cut X R Y) (C' : Cut X R Y') (h : C.code = C'.code) :
    C.B.Fits (interior Y' C'.B.S) := by
  obtain ⟨hs,hb,hf⟩ := C.eqData C' h
  have hj : C.B.J = C'.B.J := by rw [C.J,C'.J,hb,hf]
  refine ⟨C'.fits.sub,?_,?_,?_⟩
  · rw [hs]; exact C'.fits.zero
  · rw [hs,hj]; exact C'.fits.full
  · rw [hj]; exact C'.fits.connected

lemma recover (C : Cut X R Y) (C' : Cut X R Y') (h : C.code = C'.code)
    (hi : interior Y C.B.S = interior Y' C'.B.S) : Y = Y' := by
  exact (decompose _ C.B.S).symm.trans
    ((congrArg₂ (· ⊔ ·) hi (C.eqData C' h).2.1).trans (decompose _ _))

end Cut

variable [DecidableEq V]

def required (X R : SimpleGraph V) (a : Bits 2) :=
  {H ∈ hamCycleSet (X □ Gray3.Q 2) | ∀ z ∈ R.edgeSet, Sym2.map (·,a) z ∈ H}

lemma oneClass {ι : Type*} (Z : Finset ι) (Y : ι → SimpleGraph V) (hy : Function.Injective Y)
    (C : ∀ i, Cut X R (Y i)) (h : ∀ i ∈ Z, ∀ j ∈ Z, (C i).code = (C j).code)
    (a : Bits 2) : Z.card ^ 4 ≤ (required X R a).ncard := by
  classical
  rcases Z.eq_empty_or_nonempty with hZ | ⟨i,hi⟩
  · simp [hZ]
  let g := fun j => interior (Y j) (C j).B.S
  have hg : Set.InjOn g Z := fun j hj k hk he =>
    hy ((C j).recover (C k) (h j hj k hk) he)
  rw [← card_image_of_injOn hg]
  apply Frame.count (C i).B
  intro F hF
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hF
  exact (C i).transfer (C j) (h i hi j hj)

theorem finiteFolding {P : SimpleGraph V} (hr : ∀ x, deg R x ≤ 1) (hrx : R ≤ X)
    (hp : ∀ x, deg P x ≤ 2) (hpx : P ≤ X) (hc : P.Connected)
    (t : ℕ) (Z : Finset (SimpleGraph V))
    (hz : ∀ Y ∈ Z, Y ≤ X ∧ Augmented Y R ∧ Nat.card (Y ⊔ R).ConnectedComponent ≤ t)
    (a : Bits 2) :
    ∃ I : Finset (Finset (Alphabet V)),
      (∀ s ∈ I, s ⊆ letters X ∧ s.card ≤ 19 * (t + R.edgeSet.ncard)) ∧
      Z.card ^ 4 ≤ I.card ^ 4 * (required X R a).ncard := by
  classical
  have h := fun i : Z => hz i.val i.property
  let C := fun i : Z => Classical.choice (cut hr hrx (h i).2.1 (h i).1 hp hpx hc)
  let f := fun i : Z => (C i).code
  let I := Finset.univ.image f
  refine ⟨I,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(C i).codeSub (h i).1,((C i).codeSize (h i).2.1).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h i).2.2 _))⟩
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · simp [hZ]
  have hi : I.Nonempty := by
    obtain ⟨i,hi⟩ := hZ
    exact ⟨_,mem_image_of_mem f (mem_univ (⟨i,hi⟩ : Z))⟩
  let fiber := fun s => univ.filter (fun i : Z => f i = s)
  obtain ⟨s,_,hs⟩ := exists_max_image I (fun s => (fiber s).card) hi
  have hZle : Z.card ≤ (fiber s).card * I.card := by
    simpa only [Finset.card_univ,Fintype.card_coe] using (Finset.card_le_mul_card_image (univ : Finset Z) (fiber s).card
      (f := f) (fun i hi => hs i hi))
  have hf : (fiber s).card ^ 4 ≤ (required X R a).ncard := by
    apply oneClass _ Subtype.val Subtype.val_injective C
    exact fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  calc
    _ ≤ ((fiber s).card * I.card) ^ 4 := Nat.pow_le_pow_left hZle _
    _ = I.card ^ 4 * (fiber s).card ^ 4 := by rw [mul_pow,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hf

open Real

lemma logCodes {α : Type*} (A : Finset α) (I : Finset (Finset α)) (k : ℕ)
    (n d : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d)
    (hA : A.card ≤ 2 * n * d)
    (hI : ∀ s ∈ I, s ⊆ A ∧ s.card ≤ 19 * k) (hne : I.Nonempty) :
    log I.card ≤ 19 * k * log (exp 1 * n * d / k) := by
  classical
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let q := (k : ℝ) / (n * (d : ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) * d)).mpr
    exact_mod_cast hkn.trans (Nat.le_mul_of_pos_right _ hd)
  have hm : (I.card : ℝ) * q ^ (19*k) ≤ (1 + q) ^ A.card := by
    calc
      _ = ∑ _s ∈ I, q ^ (19*k) := by simp
      _ ≤ ∑ s ∈ I, q ^ s.card := sum_le_sum fun s hs =>
        pow_le_pow_of_le_one hq.le hq1 (hI s hs).2
      _ ≤ ∑ s ∈ A.powerset, q ^ s.card := by
        exact sum_le_sum_of_subset_of_nonneg
          (fun s hs => mem_powerset.mpr (hI s hs).1) (fun _ _ _ => by positivity)
      _ = _ := by simpa using (prod_one_add (f := fun _ => q) A).symm
  have hpos : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hl := Real.log_le_log (by positivity) hm
  rw [log_mul hpos.ne' (by positivity),log_pow,log_pow] at hl
  have ha : A.card * log (1 + q) ≤ 2 * (k : ℝ) := by
    calc
      _ ≤ A.card * q := mul_le_mul_of_nonneg_left
        (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + q)]) (by positivity)
      _ ≤ (2 * (n : ℝ) * d) * q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hq.le
      _ = _ := by unfold q; field_simp
  have he : log (exp 1 * n * d / k) = 1 - log q := by
    unfold q
    rw [log_div (by positivity) hk'.ne',log_mul (by positivity) hd'.ne',
      log_mul (exp_pos _).ne' hn'.ne',log_exp,log_div hk'.ne' (by positivity),
      log_mul hn'.ne' hd'.ne']
    ring
  rw [he]
  push_cast at hl
  nlinarith

theorem lastLayers {P : SimpleGraph V} (hr : ∀ x, deg R x ≤ 1) (hrx : R ≤ X)
    (hp : ∀ x, deg P x ≤ 2) (hpx : P ≤ X) (hc : P.Connected)
    (t d : ℕ) (hd : ∀ x, deg X x ≤ d) (hd' : 1 ≤ d)
    (hk : 1 ≤ t + R.edgeSet.ncard) (hkn : t + R.edgeSet.ncard ≤ Fintype.card V)
    (Z : Finset (SimpleGraph V)) (hne : Z.Nonempty)
    (hz : ∀ Y ∈ Z, Y ≤ X ∧ Augmented Y R ∧ Nat.card (Y ⊔ R).ConnectedComponent ≤ t)
    (a : Bits 2) :
    let k := t + R.edgeSet.ncard
    4 * log Z.card - 76 * k * log (exp 1 * Fintype.card V * d / k) ≤
      log (required X R a).ncard := by
  intro k
  obtain ⟨I,hI,hZ⟩ := finiteFolding hr hrx hp hpx hc t Z hz a
  have hprod := lt_of_lt_of_le (pow_pos (Finset.card_pos.mpr hne) 4) hZ
  have hi : 0 < I.card := Nat.pos_of_ne_zero (by intro h; simp [h] at hprod)
  have hh : 0 < (required X R a).ncard :=
    Nat.pos_of_ne_zero (by intro h; simp [h] at hprod)
  have hlog := logCodes (letters X) I k _ d hk hkn hd' (lettersSize d hd hd') hI
    (Finset.card_pos.mp hi)
  have he : (Z.card : ℝ) ^ 4 ≤ (I.card : ℝ) ^ 4 * (required X R a).ncard :=
    by exact_mod_cast hZ
  have hpos := Finset.card_pos.mpr hne
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  push_cast at hl
  linarith

omit [Fintype V] [DecidableEq V] in

lemma spanningPath (t : List V) (hne : t ≠ []) (hnd : t.Nodup) (hch : t.IsChain X.Adj)
    (hcov : ∀ x, x ∈ t) : ∃ P ≤ X, P.Connected ∧ ∀ x, deg P x ≤ 2 := by
  let e : Fin t.length ≃ V := Equiv.ofBijective t.get
    ⟨fun _ _ h => hnd.get_inj_iff.mp h, fun x => List.mem_iff_get.mp (hcov x)⟩
  let P := SimpleGraph.comap e.symm (pathGraph t.length)
  have he : ∀ i j, P.Adj (e i) (e j) ↔ (pathGraph t.length).Adj i j := by
    intro i j
    change (pathGraph t.length).Adj (e.symm (e i)) (e.symm (e j)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  have hstep : ∀ i j : Fin t.length, i.val + 1 = j.val → X.Adj (e i) (e j) := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    change i + 1 = j at h
    subst j
    exact List.isChain_iff_getElem.mp hch i hj
  refine ⟨P,?_,?_,?_⟩
  · intro x y h
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [he,pathGraph_adj] at h
    exact h.elim (hstep i j) (fun h => (hstep j i h).symm)
  · let f : pathGraph t.length →g P := ⟨e,fun {i j} h => (he i j).mpr h⟩
    exact Connected.map f e.surjective (connected_pathGraph.mpr (by simpa using hne))
  · intro x
    let idx : V → ℕ := fun y => (e.symm y).val
    have hi : Function.Injective idx := fun _ _ h => e.symm.injective (Fin.ext h)
    have hs : idx '' P.neighborSet x ⊆ {idx x - 1,idx x + 1} := by
      rintro _ ⟨y,hy,rfl⟩
      change (pathGraph t.length).Adj (e.symm x) (e.symm y) at hy
      rw [pathGraph_adj] at hy
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,idx]
      omega
    unfold deg
    rw [← Set.ncard_image_of_injective _ hi]
    apply (Set.ncard_le_ncard hs).trans
    simp

omit [DecidableEq V] in

lemma positiveDegree {d : ℕ} (hd : ∀ x, deg X x ≤ d) (x : V)
    (hr : ∀ x, deg R x ≤ 1) (hy : Augmented Y R) (hyx : Y ≤ X) : 1 ≤ d := by
  have := (degMono hyx x).trans (hd x)
  have := hr x
  have := hy x
  omega

theorem vanishingLast (tX : List V) (hne : tX ≠ []) (hnd : tX.Nodup)
    (hch : tX.IsChain X.Adj) (hcov : ∀ x, x ∈ tX)
    (hr : ∀ x, deg R x ≤ 1) (hrx : R ≤ X)
    (t d : ℕ) (hd : ∀ x, deg X x ≤ d)
    (hk : 1 ≤ t + R.edgeSet.ncard) (hkn : t + R.edgeSet.ncard ≤ Fintype.card V)
    (Z : Finset (SimpleGraph V)) (hzpos : Z.Nonempty)
    (hz : ∀ Y ∈ Z, Y ≤ X ∧ Augmented Y R ∧ Nat.card (Y ⊔ R).ConnectedComponent ≤ t)
    (a : Bits 2) :
    let k := t + R.edgeSet.ncard
    4 * log Z.card - 76 * k * log (exp 1 * Fintype.card V * d / k) ≤
      log (required X R a).ncard := by
  obtain ⟨P,hpx,hc,hp⟩ := spanningPath tX hne hnd hch hcov
  obtain ⟨Y,hY⟩ := hzpos
  have hd' := positiveDegree hd (tX.head hne) hr (hz Y hY).2.1 (hz Y hY).1
  exact lastLayers hr hrx hp hpx hc t d hd hd' hk hkn Z ⟨Y,hY⟩ hz a

def coversAtMost (X : SimpleGraph V) (t : ℕ) : Set (SimpleGraph V) :=
  {Y | Y ≤ X ∧ (∀ x, deg Y x = 2) ∧ Nat.card Y.ConnectedComponent ≤ t}

theorem switchesFold (tX : List V) (hne : tX ≠ []) (hnd : tX.Nodup)
    (hch : tX.IsChain X.Adj) (hcov : ∀ x, x ∈ tX)
    (t d : ℕ) (hd : ∀ x, deg X x ≤ d) (ht : 1 ≤ t) (htn : t ≤ Fintype.card V)
    (hz : 0 < (coversAtMost X t).ncard) :
    4 * log (coversAtMost X t).ncard - 76 * t * log (exp 1 * Fintype.card V * d / t) ≤
      log (hamCycleSet (X □ Gray3.Q 2)).ncard := by
  classical
  let Z := (Set.toFinite (coversAtMost X t)).toFinset
  have hz' : Z.Nonempty := by
    rw [← Finset.card_pos]
    simpa only [Z,← Set.ncard_eq_toFinset_card] using hz
  have h0 : ∀ x : V, deg (⊥ : SimpleGraph V) x = 0 := by simp [deg]
  have hh : ∀ Y ∈ Z, Y ≤ X ∧ Augmented Y ⊥ ∧
      Nat.card (Y ⊔ ⊥).ConnectedComponent ≤ t := by
    intro Y hY
    obtain ⟨h1,h2,h3⟩ := (Set.Finite.mem_toFinset _).mp hY
    refine ⟨h1,fun x => ?_,by simpa using h3⟩
    rw [h0,h2,add_zero]
  have h := vanishingLast tX hne hnd hch hcov (R := ⊥) (by simp [h0]) bot_le
    t d hd (by simpa using ht) (by simpa using htn) Z hz' hh (fun _ => false)
  rw [show Z.card = (coversAtMost X t).ncard from (Set.ncard_eq_toFinset_card _).symm] at h
  simpa [required] using h

end GrayFold.Ports
