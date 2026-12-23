module

public import RuskeySavage.Basic.MaximalMatchings
public import RuskeySavage.NearlyFull.Gluing
public import RuskeySavage.NearlyFull.Balance
public import RuskeySavage.NearlyFull.NumericalConditions

@[expose] public section

/-!
# Few free edges in one direction: the theorem

`fewFree`: for `n` large, a maximal matching of `Q_n` that leaves fewer than `2^{freeExp · n}` free edges in
some direction is contained in a Hamiltonian cycle; here `freeExp = 1/1000`. This is case (c).
Outside this folder the proof uses
Fink's theorem, in the form `RuskeySavage.Fink.patch`, and the edge isoperimetric inequality
`RuskeySavage.edgeIso_proved`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage RuskeySavage.Pairing

variable {n : ℕ}

/-! ## The split of the directions and the parity function -/

/-- Parity of the number of coordinates equal to `true` in `I`. -/
def par (I : Finset (Fin n)) (v : V n) : Bool := decide (∑ i ∈ I, (if v i then (1 : ZMod 2) else 0) = 1)

lemma par_fl_notMem {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (v : V n) : par I (fl i v) = par I v := by
  unfold par
  congr 2
  refine sum_congr rfl fun k hk => ?_
  rw [fl_ne fun h : k = i => hi (h ▸ hk)]

lemma par_fl_mem {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (v : V n) : par I (fl i v) = !par I v := by
  unfold par
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi]
  have h1 : ∑ k ∈ I.erase i, (if fl i v k then (1 : ZMod 2) else 0) =
      ∑ k ∈ I.erase i, (if v k then (1 : ZMod 2) else 0) :=
    sum_congr rfl fun k hk => by rw [fl_ne (mem_erase.1 hk).1]
  rw [h1, fl_self]
  generalize ∑ k ∈ I.erase i, (if v k then (1 : ZMod 2) else 0) = z
  cases v i <;> revert z <;> decide

/-- The directions other than `s` are split into two halves, and each half into two parts of almost the same
size. -/
lemma exists_dirs (s : Fin n) (hn : 2 ≤ n) : ∃ (J : Bool → Finset (Fin n)) (I : Finset (Fin n)),
    Dirs s J ∧ s ∉ I ∧ (∀ j, (n - 2) / 2 ≤ (J j).card) ∧
      ∀ j, (n - 2) / 2 / 2 ≤ ((J j).filter fun i => i ∈ I).card ∧
        (n - 2) / 2 / 2 ≤ ((J j).filter fun i => i ∉ I).card := by
  classical
  have hc : ((univ : Finset (Fin n)).erase s).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)).erase s) (n := (n - 1) / 2)
    (by omega)
  set J : Bool → Finset (Fin n) := fun j => if j then A else (univ.erase s) \ A with hJ
  have hJt : J true = A := by simp [hJ]
  have hJf : J false = (univ.erase s) \ A := by simp [hJ]
  have hJc : ∀ j, (n - 2) / 2 ≤ (J j).card := by
    intro j
    have := card_sdiff_add_card_eq_card hA
    cases j
    · rw [hJf]; omega
    · rw [hJt]; omega
  have hd : Dirs s J := by
    refine ⟨fun j => ?_, fun j i hi hi' => ?_, fun i => ?_⟩
    · cases j
      · rw [hJf]; simp
      · rw [hJt]; exact fun h => (mem_erase.1 (hA h)).1 rfl
    · cases j
      · rw [hJf] at hi; rw [Bool.not_false, hJt] at hi'
        exact (mem_sdiff.1 hi).2 hi'
      · rw [hJt] at hi; rw [Bool.not_true, hJf] at hi'
        exact (mem_sdiff.1 hi').2 hi
    · by_cases his : i = s
      · exact Or.inl his
      · by_cases hiA : i ∈ A
        · exact Or.inr ⟨true, by rw [hJt]; exact hiA⟩
        · exact Or.inr ⟨false, by rw [hJf]; exact mem_sdiff.2 ⟨mem_erase.2 ⟨his, mem_univ _⟩, hiA⟩⟩
  have hex : ∀ j, ∃ B ⊆ J j, B.card = (J j).card / 2 := fun j => exists_subset_card_eq (by omega)
  choose B hB hBc using hex
  refine ⟨J, B true ∪ B false, hd, fun h => ?_, hJc, fun j => ?_⟩
  · rcases mem_union.1 h with h | h
    · exact hd.vert _ (hB _ h)
    · exact hd.vert _ (hB _ h)
  · have h1 : ∀ i ∈ J j, (i ∈ B true ∪ B false ↔ i ∈ B j) := by
      intro i hi
      have h2 := hd.disj j i hi
      rw [mem_union]
      cases j
      · exact ⟨fun h => h.resolve_left fun h => h2 (hB _ h), Or.inr⟩
      · exact ⟨fun h => h.resolve_right fun h => h2 (hB _ h), Or.inl⟩
    have h3 : (J j).filter (fun i => i ∈ B true ∪ B false) = B j := by
      rw [filter_congr h1]
      ext i; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hB j h, h⟩⟩
    have h4 := card_filter_add_card_filter_not (s := J j) (fun i => i ∈ B true ∪ B false)
    have h5 := hJc j
    have h6 := hBc j
    rw [h3] at h4 ⊢
    omega

/-! ## Closing the forest -/

/-- From the linear forest to a Hamiltonian cycle. -/
theorem close {M : Finset (Sym2 (V n))} {s : Fin n} {J : Bool → Finset (Fin n)} {D : Finset (V n)}
    (hdir : Dirs s J) (hD : ∀ v, v ∈ D ↔ s(v, fl s v) ∉ M) (hJ : ∀ j, (J j).Nonempty)
    {v₀ : V n} (hv₀ : ∀ j, v₀ ∉ Wreg J D j) {F₀ : Finset (Sym2 (V n))} (hMF : M ⊆ F₀)
    (hE : ∀ e ∈ F₀, e ∈ (Q n).edgeSet) (h1 : ∀ v, ¬ InX s J D v → deg F₀ v = 1)
    (h2 : ∀ v, InX s J D v → deg F₀ v = 2)
    (hR : ∀ v, InX s J D v → ∃ w, ¬ InX s J D w ∧ Reach F₀ v w)
    (hv : ∀ v w, s(v, w) ∈ F₀ → ¬ InX s J D v → w = fl s v) : ExtendsToHC (Q n) M := by
  classical
  set Ω : Finset (V n) := univ.filter fun v => ¬ InX s J D v with hΩ
  have hmΩ : ∀ v, v ∈ Ω ↔ ¬ InX s J D v := fun v => by simp [hΩ]
  set pc : V n → Finset (V n) := fun v => Fink.region (J (v s)) v with hpc
  have hs : ∀ v, ∀ w ∈ pc v, w s = v s := fun v w hw => Fink.mem_region.1 hw s (hdir.vert _)
  have hpX : ∀ v, ∀ w ∈ pc v, (InX s J D w ↔ InX s J D v) := by
    intro v w hw
    unfold InX
    rw [hs v w hw]
    exact Wreg_congr fun i hi => Fink.mem_region.1 hw i fun h => hdir.disj _ i h hi
  have heq : ∀ v, ∀ w ∈ pc v, pc w = pc v := by
    intro v w hw
    ext u
    simp only [hpc]
    rw [hs v w hw, Fink.mem_region, Fink.mem_region]
    exact forall₂_congr fun i hi => by rw [Fink.mem_region.1 hw i hi]
  have hself : ∀ v, v ∈ pc v := fun v => Fink.center _ _
  -- a first perfect matching inside the pieces
  choose i hi using hJ
  have hstep : ∀ v, fl (i (v s)) v ∈ pc v := fun v => Fink.mem_region.2 fun k hk =>
    fl_ne (fun h : k = i (v s) => hk (h ▸ hi _)) v
  set R₀ : Finset (Sym2 (V n)) := Ω.image fun v => s(v, fl (i (v s)) v) with hR₀
  have hmR : ∀ v w, s(v, w) ∈ R₀ ↔ v ∈ Ω ∧ w = fl (i (v s)) v := by
    intro v w
    rw [hR₀, mem_image]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, rfl⟩
      · refine ⟨(hmΩ _).2 fun h' => (hmΩ _).1 ha ((hpX _ _ (hstep _)).1 h'), ?_⟩
        rw [hs _ _ (hstep _), fl_fl]
    · rintro ⟨ha, rfl⟩
      exact ⟨v, ha, rfl⟩
  have hdeg0 : ∀ v ∈ Ω, deg R₀ v = 1 := by
    intro v hvΩ
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl (i (v s)) v), ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hve⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
      rw [((hmR _ _).1 he).2]
    · rintro rfl
      exact ⟨(hmR _ _).2 ⟨hvΩ, rfl⟩, Sym2.mem_mk_left _ _⟩
  have hin0 : Inside (Q n) Ω pc R₀ := by
    refine ⟨⟨⟨fun e he => ?_, fun v => ?_⟩, hdeg0⟩, fun a b h => ?_⟩
    · obtain ⟨v, hvΩ, rfl⟩ := mem_image.1 he
      refine ⟨edge_flip_mem _ _, fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hvΩ
      · exact (hmΩ _).2 fun h => (hmΩ _).1 hvΩ ((hpX _ _ (hstep _)).1 h)
    · by_cases h : v ∈ Ω
      · exact (hdeg0 v h).le
      · refine (deg_eq_zero_iff.2 fun e he hve => ?_).le.trans (Nat.zero_le _)
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
        exact h ((hmR _ _).1 he).1
    · rw [((hmR _ _).1 h).2]; exact hstep a
  obtain ⟨R, ⟨hRP, hRin⟩, hconn⟩ := glue (G := Q n) (F₀ := F₀) (Ω := Ω) (pc := pc)
    (fun e he => not_isDiag_of_edge (hE e he)) (fun v h => h1 v ((hmΩ v).1 h))
    (fun v h => h2 v (by by_contra h'; exact h ((hmΩ v).2 h'))) (fun v _ => hself v)
    (fun v h w hw => (hmΩ w).2 fun h' => (hmΩ v).1 h ((hpX v w hw).1 h')) (fun v _ => heq v) hin0
    (fun v _ => Fink.patch (J (v s)) (card_pos.2 ⟨_, hi _⟩) v)
  have hdisj : Disjoint F₀ R := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∈ Ω := (hRP.1.1 _ he').2 a (Sym2.mem_mk_left _ _)
      have h3 := hv a b he ((hmΩ a).1 ha)
      have h4 := hs a b (hRin a b he')
      rw [h3, fl_self] at h4
      cases h5 : a s <;> rw [h5] at h4 <;> simp at h4
  -- the vertical edges outside the regions
  have hvert : ∀ v, ¬ InX s J D v → Reach (F₀ ∪ R) v (fl s v) := fun v hvX =>
    Components.reach_of_pair_mem (mem_union_left _ (hMF (by
      by_contra h
      exact hvX (subset_Wreg _ ((hD v).2 h)))))
  -- two reference vertices
  set z : Bool → V n := fun j k => if k = s then j else v₀ k with hz
  have hzW : ∀ j j', z j ∉ Wreg J D j' := fun j j' h => hv₀ j' ((Wreg_congr fun k hk => by
    have : k ≠ s := fun h => hdir.vert _ (h ▸ hk)
    simp [hz, this]).1 h)
  have hzs : ∀ j, z j s = j := fun j => by simp [hz]
  have hz2 : ∀ j, Reach (F₀ ∪ R) (z j) (z (!j)) := by
    intro j
    have h3 : z (!j) = fl s (z j) := by
      funext k
      by_cases hk : k = s
      · subst hk; rw [fl_self]; simp [hz]
      · rw [fl_ne hk]; simp [hz, hk]
    rw [h3]
    exact hvert _ (hzW _ _)
  have hreach : ∀ v, ¬ InX s J D v → Reach (F₀ ∪ R) v (z (!(v s))) := by
    intro v hvX
    -- move in the piece of `v`, cross, move in the next piece
    set v₁ : V n := fun k => if k ∈ J (v s) then v₀ k else v k with hv₁
    have e1 : v₁ ∈ pc v := Fink.mem_region.2 fun k hk => by simp [hv₁, hk]
    have r1 := hconn v ((hmΩ v).2 hvX) v₁ e1
    have e2 : ¬ InX s J D v₁ := fun h => hvX ((hpX _ _ e1).1 h)
    have e3 : v₁ s = v s := hs _ _ e1
    have e4 : ¬ InX s J D (fl s v₁) := by
      unfold InX
      rw [fl_self, e3]
      intro h
      refine hv₀ (!(v s)) ((Wreg_congr fun k hk => ?_).1 h)
      rw [Bool.not_not] at hk
      rw [fl_ne fun h : k = s => hdir.vert _ (h ▸ hk)]
      simp [hv₁, hk]
    have r2 := hvert v₁ e2
    have e5 : z (!(v s)) ∈ pc (fl s v₁) := by
      refine Fink.mem_region.2 fun k hk => ?_
      rw [fl_self, e3] at hk
      by_cases hks : k = s
      · subst hks; rw [fl_self, e3]; simp [hz]
      · rw [fl_ne hks]
        have h3 := (hdir.other hk).resolve_left hks
        rw [Bool.not_not] at h3
        simp [hz, hv₁, h3, hks]
    exact (r1.trans' r2).trans' (hconn _ ((hmΩ _).2 e4) _ e5)
  have hall : ∀ v, Reach (F₀ ∪ R) v (z true) := by
    have h3 : ∀ v, ¬ InX s J D v → Reach (F₀ ∪ R) v (z true) := by
      intro v hvX
      have h4 := hreach v hvX
      cases h5 : v s with
      | false => rw [h5] at h4; exact h4
      | true => rw [h5] at h4; exact h4.trans' (hz2 false)
    intro v
    by_cases hvX : InX s J D v
    · obtain ⟨w, hw, hr⟩ := hR v hvX
      exact (reach_mono subset_union_left hr).trans' (h3 w hw)
    · exact h3 v hvX
  refine ⟨F₀ ∪ R, ⟨fun e he => ⟨?_, fun v _ => mem_univ v⟩, fun v _ => ?_, fun u _ v _ =>
    (hall u).trans' (hall v).symm'⟩, hMF.trans subset_union_left⟩
  · rcases mem_union.1 he with h | h
    · exact hE e h
    · exact (hRP.1.1 e h).1
  · rw [deg_union_of_disjoint hdisj]
    by_cases hvX : InX s J D v
    · rw [h2 v hvX, outside hRP.1 fun h => (hmΩ v).1 h hvX]
    · rw [h1 v hvX, hRP.2 v ((hmΩ v).2 hvX)]

/-! ## The theorem -/

lemma cov_iff {M : Finset (Sym2 (V n))} {v : V n} : ¬ Cov M v ↔ v ∈ uncovered M := by
  rw [← deg_eq_zero, uncovered, mem_filter]; simp

/-- The ends of the free edges of direction `s`. -/
lemma card_free_ends (M : Finset (Sym2 (V n))) (s : Fin n) :
    (univ.filter fun v : V n => s(v, fl s v) ∉ M).card ≤ 2 * Wcount M s := by
  classical
  unfold Wcount
  refine card_le_mul_card_image_of_maps_to (f := fun v : V n => s(v, fl s v)) (fun v hv => ?_) 2
    fun e _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, ⟨edge_flip_mem s v, (mem_filter.1 hv).2⟩, v, rfl⟩
  · induction e using Sym2.ind with
    | h a b =>
      refine (card_le_card (t := {a, b}) fun v hv => ?_).trans card_le_two
      have := (mem_filter.1 hv).2
      rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- **Case (c)**: for `n` large, a maximal matching with fewer than `2^{freeExp · n}` free edges in some
direction is contained in a Hamiltonian cycle. -/
theorem fewFree : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ M : Finset (Sym2 (V n)), IsMaximalMatchingOf (Q n) M →
    ∀ s : Fin n, (Wcount M s : ℝ) < (2 : ℝ) ^ (freeExp * n) → ExtendsToHC (Q n) M := by
  classical
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.1 numbers
  refine ⟨max n1 100, fun n hn M hM s hm => ?_⟩
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have N := hn1 n ((le_max_left _ _).trans hn) _ (by rwa [freeExp] at hm)
  set L := 2 * Wcount M s * (n + 1) with hL
  set D : Finset (V n) := univ.filter fun v => s(v, fl s v) ∉ M with hD
  have hDm : ∀ v, v ∈ D ↔ s(v, fl s v) ∉ M := fun v => by simp [hD]
  have hDL : D.card * (n + 1) ≤ L := Nat.mul_le_mul_right _ (card_free_ends M s)
  obtain ⟨J, I, hdir, hsI, hJc, hJI⟩ := exists_dirs s (by omega)
  have hJ1 : ∀ j, 1 ≤ (J j).card := fun j => by have := hJc j; omega
  have hJn : ∀ j, (J j).card ≤ n := fun j => by simpa using card_le_univ (J j)
  have hcore : (Core J D).card ≤ 2 * L ^ 2 :=
    (card_core_le hdir D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDL 2))
  obtain ⟨Vh, p, j₀, hVh, hVp, hV⟩ := exists_verticals hM.1 s (par I)
  have d : Data M s J D Vh (par I) p :=
    { hM := hM.1
      dirs := hdir
      hD := hDm
      indep := fun v hv i => by
        by_contra h
        exact not_adj_of_uncovered hM (cov_iff.1 hv) (cov_iff.1 h) (adj_flip i v)
      hole := hVh
      chi := hVp
      chi_s := fun v => par_fl_notMem hsI v }
  -- available directions
  have hav : ∀ v, (n - 2) / 2 / 2 - 1 ≤ (Av M s J (par I) p v).card := by
    intro v
    obtain ⟨h1, h2⟩ := hJI (v s)
    have h3 : (n - 2) / 2 / 2 ≤ ((J (v s)).filter fun i => par I (fl i v) ≠ p).card := by
      by_cases hvp : par I v = p
      · refine h1.trans (card_le_card fun i hi => ?_)
        obtain ⟨h4, h5⟩ := mem_filter.1 hi
        refine mem_filter.2 ⟨h4, ?_⟩
        rw [par_fl_mem h5, hvp]; cases p <;> simp
      · refine h2.trans (card_le_card fun i hi => ?_)
        obtain ⟨h4, h5⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨h4, by rw [par_fl_notMem h5]; exact hvp⟩
    have h4 : ((J (v s)).filter fun i => par I (fl i v) ≠ p) ⊆ Av M s J (par I) p v ∪
        (univ.filter fun i : Fin n => s(v, fl i v) ∈ M) := by
      intro i hi
      obtain ⟨h5, h6⟩ := mem_filter.1 hi
      by_cases h7 : s(v, fl i v) ∈ M
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h7⟩)
      · exact mem_union_left _ (mem_Av.2 ⟨h5, h6, h7⟩)
    have h5 : (univ.filter fun i : Fin n => s(v, fl i v) ∈ M).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have h6 := mate_eq hM.1 (mem_filter.1 ha).2
      rw [mate_eq hM.1 (mem_filter.1 hb).2] at h6
      exact (flip_inj_left h6).symm
    have h6 := (card_le_card h4).trans (card_union_le _ _)
    omega
  obtain ⟨ω, ρ, hρ, hlay⟩ := layer d hav N.ku (N.col _ hcore) (N.peel _ hcore) hcore
  have hperf : ∀ j, ∃ f : V n × Bool → V n × Bool, ∀ c ∈ Cset M s J D Vh ω j,
      f c ∈ Cset M s J D Vh ω j ∧ Al M J D ρ c (f c) ∧ f (f c) = c := fun j =>
    perfect (hlay j) (hJ1 j) (balanced d hV (fun j => card_pos.1 (hJ1 j)) ω j)
      (N.hall _ (hJn j) _ hDL) (N.big _ (hJn j) (hJc j))
  choose f hf using hperf
  have hF : Match M s J D Vh ω ρ fun c => f (c.1 s) c := by
    refine ⟨hρ, fun j c hc => ?_, fun j c hc => ?_, fun j c hc => ?_⟩
    · rw [cset_layer hc]; exact (hf j c hc).1
    · rw [cset_layer hc]; exact (hf j c hc).2.1
    · rw [cset_layer hc, cset_layer (hf j c hc).1]; exact (hf j c hc).2.2
  obtain ⟨F₀, h1, h2, h3, h4, h5, h6⟩ := forest d hF
  obtain ⟨v₀, hv₀⟩ := exists_outside hdir D fun j => N.lab _ (hJc j) _ hDL
  exact close hdir hDm (fun j => card_pos.1 (hJ1 j)) hv₀ h1 h2 h3 h4 h5 h6

end Combined.FewHoles
