module

public import RuskeySavage.Selection.Lists.ListInequality

@[expose] public section

/-!
# The concentration events of the list proposition

`equal_tail`, `first_tail` (`T1`) and `cert_tail` (the certificate bound across the levels, one per direction).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

/-- Weights put at distinct points. -/
lemma spread {ι β : Type*} [Fintype β] [DecidableEq β] (s : Finset ι) (f : ι → β) (inj : Set.InjOn f s)
    (c : ι → ℝ) (h : β → ℝ → ℝ) (h0 : ∀ v, h v 0 = 0) :
    ∑ v, h v (∑ e ∈ s, if v = f e then c e else 0) = ∑ e ∈ s, h (f e) (c e) := by
  classical
  have val : ∀ e ∈ s, (∑ e' ∈ s, if f e = f e' then c e' else 0) = c e := by
    intro e he
    rw [sum_eq_single e]
    · exact if_pos rfl
    · exact fun e' he' ne => if_neg fun q => ne (inj (mem_coe.2 he') (mem_coe.2 he) q.symm)
    · exact fun c' => absurd he c'
  have out : ∀ v ∈ (univ : Finset β), v ∉ s.image f → h v (∑ e ∈ s, if v = f e then c e else 0) = 0 := by
    intro v _ hv
    rw [sum_eq_zero fun e he => if_neg fun q => hv (mem_image.2 ⟨e, he, q.symm⟩), h0]
  rw [← sum_subset (subset_univ (s.image f)) out, sum_image inj]
  exact sum_congr rfl fun e he => by rw [val e he]

/-- Markov's inequality. -/
lemma markov {Ω : Type*} [Fintype Ω] {mu : Ω → ℝ} (mu0 : ∀ ω, 0 ≤ mu ω) (ev : Ω → Prop) [DecidablePred ev]
    (Z : Ω → ℝ) (a : ℝ) (h : ∀ ω, ev ω → a ≤ Z ω) :
    ∑ ω, mu ω * (if ev ω then (1 : ℝ) else 0) ≤ Real.exp (-a) * ∑ ω, mu ω * Real.exp (Z ω) := by
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have e : Real.exp (-a) * (mu ω * Real.exp (Z ω)) = mu ω * Real.exp (Z ω - a) := by
    rw [sub_eq_neg_add, Real.exp_add]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mu0 ω)
  split_ifs with c
  · exact Real.one_le_exp (by linarith [h ω c])
  · exact (Real.exp_pos _).le

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-- The selection on the cube has the tree law. -/
lemma real_sum (g : Finset (Sym2 (V n)) → ℝ) :
    ∑ ω, I.S.Pi ω * g (realG I.S ω) = ∑ S ∈ (wsupp x).powerset, treeW x I.F.pe S * g S := by
  obtain ⟨up, down, O⟩ := I.F.orders_exist
  exact (law_real I.F _ I.hs I.S I.SF O g).trans (I.law up down O g)

lemma real_sub (ω) : realG I.S ω ⊆ wsupp x := by
  intro e he
  obtain ⟨j, hj, pj⟩ := mem_image.1 (mem_realE.1 he)
  have pn := ((I.S.mem_selv ω j).1 hj).2
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 pn
  have pej : I.S.F.pe j = s(j, u) := I.S.F.pe_of hu
  have par : Aug.par I.F (specS M k x) j = some u := by rw [← I.Par]; exact hu
  have noinr : ∀ v : V n, (.inr v : V n ⊕ V n) ∉ Sym2.map Sum.inl e := by
    intro v m
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 m
    exact Sum.inl_ne_inr hy
  rcases j with a | a
  swap
  · exact absurd (by rw [← pj, pej]; exact Sym2.mem_mk_left _ _) (noinr a)
  rcases u with c | c
  swap
  · exact absurd (by rw [← pj, pej]; exact Sym2.mem_mk_right _ _) (noinr c)
  have h := (Aug.par_inl_eq _ _).1 par
  have eq : I.S.F.pe (.inl a) = Sym2.map Sum.inl (I.F.pe a) := I.pe_inl h
  have : e = I.F.pe a := (Sym2.map.injective Sum.inl_injective) (pj.symm.trans eq)
  rw [this, ← I.Fe]
  exact mem_image_of_mem _ (I.F.mem_nonroot.2 (by rw [h]; exact Option.some_ne_none _))

lemma ellv_eq (ω) (v : V n) : I.ellv ω v = ellF M Y x v (realG I.S ω) := by
  unfold ellv ellOf dOf ellF
  rw [dg_deg I.hD I.pok (I.real_sub ω)]

/-- The marginal of the word of parity `s` of the level `r`. -/
lemma block_marg (s : Bool) (r : Fin I.S.R) (f : I.S.Word → ℝ) :
    ∑ σ, I.S.Pi σ * f (I.wd s (I.S.words σ r)) = ∑ w, I.pr s r w * f w := by
  rw [I.S.sum_block r (fun σ => f (I.wd s (I.S.words σ r))) (fun z => f (I.wd s z)) fun _ => rfl]
  cases s
  · exact I.S.Pb_fst r f
  · exact I.S.Pb_snd r f

lemma prod_eq {e : Sym2 (V n)} (he : e ∈ freeE M) (ω) :
    prodEnds (ellOf M (realG I.S ω) Y) e = I.ellv ω (aa M k e) * I.ellv ω (bb M k e) := by
  have h := (I.ori_spec he).1
  conv_lhs => rw [h]
  rw [prodEnds_mk, mul_comm]
  rfl

include I in
lemma ends_inj {L : Finset (Sym2 (V n))} (hL : L ⊆ freeE M) (hm : ∀ v, deg L v ≤ 1) :
    Set.InjOn (aa M k) L ∧ Set.InjOn (bb M k) L := by
  have share : ∀ e ∈ L, ∀ e' ∈ L, ∀ v, v ∈ e → v ∈ e' → e = e' := fun e he e' he' v a b =>
    card_le_one.1 (hm v) e (mem_filter.2 ⟨he, a⟩) e' (mem_filter.2 ⟨he', b⟩)
  have ma : ∀ e ∈ L, aa M k e ∈ e := fun e he =>
    Eq.subst (motive := fun z => aa M k e ∈ z) (I.ori_spec (hL he)).1.symm
      (Sym2.mem_mk_right (bb M k e) (aa M k e))
  have mb : ∀ e ∈ L, bb M k e ∈ e := fun e he =>
    Eq.subst (motive := fun z => bb M k e ∈ z) (I.ori_spec (hL he)).1.symm
      (Sym2.mem_mk_left (bb M k e) (aa M k e))
  constructor
  · intro e he e' he' q
    exact share e he e' he' _ (ma e he) (q ▸ ma e' he')
  · intro e he e' he' q
    exact share e he e' he' _ (mb e he) (q ▸ mb e' he')

/-! ## The certificates -/

/-- The mean of the bit of `b` in the forest of its level. -/
lemma mean_bit (hq : qP n ≤ 1 / 36) (s : Bool) (r : Fin I.S.R) (b : V n) (hr : I.S.lv (.inl b) = r)
    (bQ : (I.famF s r).isP (.inl b) = false) :
    ∑ S ∈ (I.famF s r).edges.powerset, (I.famF s r).law0 S * (I.famF s r).bit (.inl b) S =
      muI x b := by
  classical
  rw [← word_edges (I.fam s r) I.S.m I.S.Δ (I.famO s r) fun S => (I.famF s r).bit (.inl b) S]
  change ∑ w, I.pr s r w * (I.famF s r).bit (.inl b) ((I.S.sl w).image (I.famF s r).pe) = _
  rw [← I.block_marg s r, ← mean_Iv I.hD I.pok, ← I.real_sum]
  refine sum_congr rfl fun σ _ => ?_
  rcases eq_or_lt_of_le (I.S.Pi_nonneg σ) with h | h
  · rw [← h, zero_mul, zero_mul]
  have p : (I.S.D (Gm M I.S)).Possible σ := fun i =>
    lt_of_lt_of_le h (self_le_marg _ I.S.Pi_nonneg _)
  rw [I.bit_level hq p s b r hr bQ]

lemma isQ {e : Sym2 (V n)} (he : e ∈ freeE M) (s : Bool) (d : dir M k e = s) (r : Fin I.S.R) :
    (I.famF s r).isP (.inl (bb M k e)) = false := by
  have or := (I.ori_spec he).2
  rw [I.famF_isP, I.isP_inl]
  have h := or.hu
  rw [d] at h
  cases s
  · simp [h.2 rfl]
  · have : ¬ IsEvenV (bb M k e) := fun c => Bool.noConfusion (h.1 c)
    simp [this]

variable (P : I.Hyp) (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
  (L : Finset (Sym2 (V n))) (hL : L ⊆ freeE M) (hm : ∀ v, deg L v ≤ 1)
include P hy hL hm

/-- Both ends in the same level. -/
lemma equal_tail (z N : ℝ) (hz : 0 < z) (hN : (L.card : ℝ) ≤ N) :
    ∑ ω, (I.S.D (Gm M I.S)).law ω *
        (if ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e * prodEnds (ellOf M (realG I.S ω) Y) e <
          ∑ e ∈ L.filter (fun e => I.la e = I.lb e), y e - z then (1 : ℝ) else 0) ≤
      Real.exp (-(qP n ^ 4 * z ^ 2 / (648 * N))) := by
  classical
  set L' := L.filter (fun e => I.la e = I.lb e) with hL'
  have sub : L' ⊆ L := filter_subset _ _
  rcases L'.eq_empty_or_nonempty with em | ne
  · refine le_of_eq_of_le (sum_eq_zero fun ω _ => ?_) (Real.exp_pos _).le
    have nz : ¬ (0 : ℝ) < 0 - z := by linarith
    rw [em]
    simp [nz, hz.le]
  have card0 : (0 : ℝ) < L'.card := by exact_mod_cast card_pos.2 ne
  have cardN : (L'.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card sub) hN
  have m' : ∀ v, deg L' v ≤ 1 := fun v => by
    refine le_trans ?_ (hm v)
    unfold deg
    exact card_le_card (filter_subset_filter _ sub)
  have key := IData.equal_rank (D := I.S.D (Gm M I.S)) P.good I.hD I.pok P.q_small P.w_small P.d_pos
    (fun ω => realG I.S ω) I.real_sub I.real_sum L' (sub.trans hL) m' ne (fun e => (I.la e).val)
    (fun e _ => mem_image.2 ⟨I.cpos true (I.la e), mem_univ _, I.blk_cpos _ _⟩)
    (fun e he ω ω' ag => by
      have eL := hL (sub he)
      have eq := (mem_filter.1 he).2
      have w : I.S.words ω (I.la e) = I.S.words ω' (I.la e) := I.S.words_agree ag
      have a : I.ellv ω (aa M k e) = I.ellv ω' (aa M k e) := I.ellv_dep _ (congrArg Prod.fst w)
      have b : I.ellv ω (bb M k e) = I.ellv ω' (bb M k e) := by
        refine I.ellv_dep _ ?_
        change (I.S.words ω (I.lb e)).1 = (I.S.words ω' (I.lb e)).1
        rw [← eq, w]
      dsimp only
      rw [I.prod_eq eL, I.prod_eq eL, a, b])
    y hy z hz
  refine key.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have q0 := qP_pos n
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- `T1`: the second end replaced by the mean of its minorant. -/
lemma first_tail (z N : ℝ) (hz : 0 < z) (hN : (L.card : ℝ) ≤ N) (N0 : 0 < N) :
    ∑ ω, (I.S.D (Gm M I.S)).law ω *
        (if ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e * I.ellv ω (aa M k e) <
          ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e), y e * I.th e - z then (1 : ℝ) else 0) ≤
      Real.exp (-(z ^ 2 / (4 * (3 / qP n) ^ 2 * N))) := by
  classical
  set L' := L.filter (fun e => I.la e ≠ I.lb e) with hL'
  have sub : L' ⊆ L := filter_subset _ _
  set Λ : ℝ := (3 / qP n) ^ 2 with hΛ
  have q0 := qP_pos n
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  set l : ℝ := z / (2 * Λ * N) with hl
  have l0 : 0 < l := by rw [hl]; positivity
  have cardN : (L'.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card sub) hN
  have yth : ∀ e, 0 ≤ y e * I.th e ∧ y e * I.th e ≤ 1 := by
    intro e
    have t := I.th_range P e
    have z' := P.z_small
    exact ⟨mul_nonneg (hy e).1 (by linarith [t.1]), mul_le_one₀ (hy e).2 (by linarith [t.1]) t.2⟩
  set Lr : ℕ → Finset (Sym2 (V n)) := fun r => L'.filter fun e => (I.la e).val = r with hLr
  set F : ℕ → (Fin I.S.N → Letter (V n ⊕ V n)) → ℝ := fun r ω =>
    Real.exp (∑ e ∈ Lr r, -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1)) with hF
  have Fdep : ∀ r, Dep (univ.filter fun p => I.S.blk p = r) (F r) := by
    intro r ω ω' a
    change Real.exp _ = Real.exp _
    refine congrArg Real.exp (sum_congr rfl fun e he => ?_)
    obtain ⟨-, er⟩ := mem_filter.1 he
    have w : I.S.words ω (I.la e) = I.S.words ω' (I.la e) := I.S.words_agree (by rw [er]; exact a)
    rw [I.ellv_dep (aa M k e) (ω := ω) (ω' := ω') (congrArg Prod.fst w)]
  have maps : ∀ e ∈ L', (I.la e).val ∈ univ.image (I.S.D (Gm M I.S)).blk := fun e _ =>
    mem_image.2 ⟨I.cpos true (I.la e), mem_univ _, I.blk_cpos _ _⟩
  have split : ∀ f : Sym2 (V n) → ℝ, ∑ r ∈ univ.image (I.S.D (Gm M I.S)).blk, ∑ e ∈ Lr r, f e =
      ∑ e ∈ L', f e := fun f => sum_fiberwise_of_maps_to maps f
  have block : ∀ r ∈ univ.image (I.S.D (Gm M I.S)).blk,
      Real.sqrt (∑ ω, (I.S.D (Gm M I.S)).Pi ω * F r ω ^ 2) ≤ Real.exp (∑ _e ∈ Lr r, l ^ 2 * Λ) := by
    intro r _
    set c : Sym2 (V n) → ℝ := fun e => 2 * l * (y e * I.th e) * tt M Y x (aa M k e) with hc
    set a : V n → ℝ := fun v => ∑ e ∈ Lr r, if v = aa M k e then c e else 0 with ha
    have inj : Set.InjOn (aa M k) (Lr r) :=
      (I.ends_inj hL hm).1.mono (coe_subset.2 ((filter_subset _ _).trans sub))
    set g : Finset (Sym2 (V n)) → ℝ := fun S =>
      Real.exp (∑ e ∈ Lr r, -(2 * (l * (y e * I.th e))) * (ellF M Y x (aa M k e) S - 1)) with hg
    have sq : ∑ ω, (I.S.D (Gm M I.S)).Pi ω * F r ω ^ 2 = ∑ ω, I.S.Pi ω * g (realG I.S ω) := by
      refine sum_congr rfl fun ω _ => congrArg _ ?_
      simp only [hF, hg]
      rw [sq, ← Real.exp_add, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun e _ => ?_)
      rw [I.ellv_eq]; ring
    have eq : ∑ S ∈ (wsupp x).powerset, treeW x I.F.pe S * g S =
        ∑ S ∈ (wsupp x).powerset, treeW x I.F.pe S *
          Real.exp (∑ v, a v * (dg (wsupp x) v S - wdeg x v)) := by
      rw [← sum_bsupp I.hD I.pok, ← sum_bsupp I.hD I.pok]
      refine sum_congr rfl fun S hS => congrArg _ ?_
      simp only [hg]
      refine congrArg _ ?_
      have sp := spread (Lr r) (aa M k) inj c (fun v t => t * (dg (wsupp x) v S - wdeg x v))
        (fun v => zero_mul _)
      refine Eq.trans (sum_congr rfl fun e _ => ?_) sp.symm
      rw [ell_sub_one I.hD I.pok P.d_pos hS]
      simp only [hc]; ring
    have sqsum : ∑ v, a v ^ 2 / 2 ≤ ∑ _e ∈ Lr r, 2 * (l ^ 2 * Λ) := by
      have sp := spread (Lr r) (aa M k) inj c (fun _ t => t ^ 2 / 2) (fun _ => by norm_num)
      refine le_of_eq_of_le sp (sum_le_sum fun e _ => ?_)
      have t := I.tt_bound P (aa M k e)
      have le : (y e * I.th e) * tt M Y x (aa M k e) ≤ 3 / qP n :=
        (mul_le_of_le_one_left t.1 (yth e).2).trans t.2
      have nn : 0 ≤ (y e * I.th e) * tt M Y x (aa M k e) := mul_nonneg (yth e).1 t.1
      have p := pow_le_pow_left₀ nn le 2
      rw [← hΛ] at p
      have := mul_le_mul_of_nonneg_left p (sq_nonneg l)
      have e1 : c e ^ 2 / 2 = 2 * (l ^ 2 * ((y e * I.th e) * tt M Y x (aa M k e)) ^ 2) := by
        simp only [hc]; ring
      rw [e1]
      linarith
    have le : ∑ ω, (I.S.D (Gm M I.S)).Pi ω * F r ω ^ 2 ≤ Real.exp (∑ _e ∈ Lr r, 2 * (l ^ 2 * Λ)) := by
      rw [sq, I.real_sum g, eq]
      exact (treeW_mgf I.hD I.pok a).trans (Real.exp_le_exp.2 sqsum)
    refine (Real.sqrt_le_sqrt le).trans (le_of_eq ?_)
    rw [← Real.exp_half, sum_div]
    exact congrArg _ (sum_congr rfl fun e _ => by ring)
  have mgf : ∑ ω, (I.S.D (Gm M I.S)).law ω *
        Real.exp (∑ e ∈ L', -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1)) ≤
      Real.exp (l ^ 2 * Λ * N) := by
    have := IData.product_le (D := I.S.D (Gm M I.S)) P.good F (fun r ω => (Real.exp_pos _).le) Fdep
    have prodF : ∀ ω, ∏ r ∈ univ.image (I.S.D (Gm M I.S)).blk, F r ω =
        Real.exp (∑ e ∈ L', -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1)) := by
      intro ω
      simp only [hF]
      rw [← Real.exp_sum, split fun e => -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1)]
    rw [sum_congr rfl fun ω _ => by rw [prodF ω]] at this
    refine this.trans ((prod_le_prod₀ (fun r _ => Real.sqrt_nonneg _) block).trans ?_)
    rw [← Real.exp_sum, split fun _ => l ^ 2 * Λ, sum_const, nsmul_eq_mul, Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left cardN (by positivity)
  refine (markov (IData.law_nonneg P.good) _
    (fun ω => ∑ e ∈ L', -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1)) (l * z) fun ω h => ?_).trans ?_
  · have e : ∑ e ∈ L', -(l * (y e * I.th e)) * (I.ellv ω (aa M k e) - 1) =
        l * (∑ e ∈ L', y e * I.th e - ∑ e ∈ L', y e * I.th e * I.ellv ω (aa M k e)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) l0.le
  refine (mul_le_mul_of_nonneg_left mgf (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  rw [hl]
  have := Λ0.ne'
  have := N0.ne'
  field_simp
  ring

/-- **The certificate bound** across the levels, for one direction. -/
lemma cert_tail (s : Bool) (z N : ℝ) (hz : 0 < z) (hN : (L.card : ℝ) ≤ N) (N0 : 0 < N) :
    ∑ ω, (I.S.D (Gm M I.S)).law ω *
        (if ∑ e ∈ L.filter (fun e => I.la e ≠ I.lb e ∧ dir M k e = s),
            y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e * (I.ell' ω e - I.th e) < -z
          then (1 : ℝ) else 0) ≤
      Real.exp (-(z ^ 2 / (4 * ((3 / qP n) ^ 2) ^ 2 * N))) := by
  classical
  set Ls := L.filter (fun e => I.la e ≠ I.lb e ∧ dir M k e = s) with hLs
  have sub : Ls ⊆ L := filter_subset _ _
  set Λ : ℝ := (3 / qP n) ^ 2 with hΛ
  have q0 := qP_pos n
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  set l : ℝ := z / (2 * Λ ^ 2 * N) with hl
  have l0 : 0 < l := by rw [hl]; positivity
  have cardN : (Ls.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card sub) hN
  set p : (Fin I.S.N → Letter (V n ⊕ V n)) → Sym2 (V n) → ℝ := fun ω e =>
    y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e * tt M Y x (bb M k e) with hp
  have prange : ∀ ω e, 0 ≤ p ω e ∧ p ω e ≤ Λ := by
    intro ω e
    have c := I.cl_range (I.ellv ω (aa M k e))
    have al := I.alv_01 ω e
    have t := I.tt_bound P (bb M k e)
    have a0 : 0 ≤ y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e :=
      mul_nonneg (mul_nonneg (hy e).1 c.1) al.1
    have a1 : y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e ≤ 3 / qP n :=
      (mul_le_of_le_one_right (mul_nonneg (hy e).1 c.1) al.2).trans
        ((mul_le_of_le_one_left c.1 (hy e).2).trans c.2)
    refine ⟨mul_nonneg a0 t.1, ?_⟩
    simp only [hp, hΛ]
    rw [sq]
    exact mul_le_mul a1 t.2 t.1 (le_trans a0 a1)
  set Lr : Fin I.S.R → Finset (Sym2 (V n)) := fun r => Ls.filter fun e => I.lb e = r with hLr
  set W : Fin I.S.R → (Fin I.S.N → Letter (V n ⊕ V n)) → ℝ := fun r ω =>
    -(l * ∑ e ∈ Lr r, p ω e * (I.Aind ω e - (1 - zetaP n) * muI x (bb M k e))) -
      l ^ 2 * Λ ^ 2 * (Lr r).card with hW
  set inc : Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) → ℝ := fun i ω =>
    ∑ r ∈ univ.filter (fun r => i = I.cpos s r), W r ω with hinc
  -- the facts about the edges read at the certificate position of `r`
  have mem : ∀ r e, e ∈ Lr r → e ∈ freeE M ∧ dir M k e = s ∧ I.lb e = r ∧
      Before s (I.la e).val r.val := by
    intro r e he
    obtain ⟨he1, lb⟩ := mem_filter.1 he
    obtain ⟨eL, ne, d⟩ := mem_filter.1 he1
    refine ⟨hL eL, d, lb, ?_⟩
    have := I.la_lb (hL eL) ne
    rwa [d, lb] at this
  -- what the weights read
  have weights : ∀ r, ∀ ω ω' : Fin I.S.N → Letter (V n ⊕ V n), (∀ q ∈ I.past s (I.cpos s r), ω q = ω' q) →
      ∀ e ∈ Lr r, p ω e = p ω' e := by
    intro r ω ω' ag e he
    obtain ⟨-, d, lb, far⟩ := mem r e he
    have a : I.ellv ω (aa M k e) = I.ellv ω' (aa M k e) :=
      I.ellv_past ag _ (by rw [I.blk_cpos]; exact far)
    have al : I.alv ω e = I.alv ω' e := by
      unfold alv
      refine if_congr (I.alive_dep e (I.cpos s r) (d.symm ▸ ag) ?_) rfl rfl
      rw [I.blk_cpos, d, lb]
      unfold Before
      cases s <;> exact lt_irrefl _
    simp only [hp, a, al]
  have dep : ∀ i, Dep (I.upto s i) (inc i) := by
    intro i ω ω' ag
    simp only [hinc]
    refine sum_congr rfl fun r hr => ?_
    have ir := (mem_filter.1 hr).2
    simp only [hW]
    refine congrArg (fun t => -(l * t) - l ^ 2 * Λ ^ 2 * ((Lr r).card : ℝ)) (sum_congr rfl fun e he => ?_)
    obtain ⟨-, d, lb, -⟩ := mem r e he
    have w := weights r ω ω' (fun q hq => ag q (I.past_sub_upto _ _ (ir ▸ hq))) e he
    have A : I.Aind ω e = I.Aind ω' e := by
      refine I.Aind_dep e (ag _ ?_)
      rw [d, lb, ← ir]
      exact I.self_upto _ _
    rw [w, A]
  have one : ∀ r ω, inc (I.cpos s r) ω = W r ω := by
    intro r ω
    have : univ.filter (fun r' => I.cpos s r = I.cpos s r') = {r} := by
      ext r'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => (I.cpos_inj h).symm, fun h => by rw [h]⟩
    simp only [hinc, this, sum_singleton]
  have zero : ∀ i, (∀ r, i ≠ I.cpos s r) → ∀ ω, inc i ω = 0 := by
    intro i h ω
    simp only [hinc]
    rw [filter_false_of_mem fun r _ => h r, sum_empty]
  -- the exponential moment of the certificates of one level
  have moment : ∀ r ω, ∑ σ, I.S.Pi σ *
      Real.exp (W r (Function.update ω (I.cpos s r) (σ (I.cpos s r)))) ≤ 1 := by
    intro r ω
    set f : I.S.Word → ℝ := fun w => Real.exp (-(l * ∑ e ∈ Lr r, p ω e *
      ((if (.inl (bb M k e) : V n ⊕ V n) ∈ certOf I.S.es I.S.m w then 1 else 0) -
        (1 - zetaP n) * muI x (bb M k e))) - l ^ 2 * Λ ^ 2 * (Lr r).card) with hf
    have val : ∀ σ : Fin I.S.N → Letter (V n ⊕ V n),
        Real.exp (W r (Function.update ω (I.cpos s r) (σ (I.cpos s r)))) = f (I.wd s (I.S.words σ r)) := by
      intro σ
      simp only [hW, hf]
      refine congrArg (fun t => Real.exp (-(l * t) - l ^ 2 * Λ ^ 2 * ((Lr r).card : ℝ)))
        (sum_congr rfl fun e he => ?_)
      obtain ⟨-, d, lb, -⟩ := mem r e he
      have w : p (Function.update ω (I.cpos s r) (σ (I.cpos s r))) e = p ω e := by
        refine weights r _ _ (fun q hq => ?_) e he
        exact Function.update_of_ne (fun (c : q = I.cpos s r) => I.self_not_past _ _ (c ▸ hq)) _ _
      have A : I.Aind (Function.update ω (I.cpos s r) (σ (I.cpos s r))) e = I.Aind σ e := by
        refine I.Aind_dep e ?_
        rw [d, lb, Function.update_self]
      rw [w, A]
      unfold Aind
      rw [d, lb]
    rw [sum_congr rfl fun σ _ => by rw [val σ], I.block_marg s r]
    set a : V n ⊕ V n → ℝ := fun v =>
      ∑ e ∈ Lr r, if v = .inl (bb M k e) then -(l * p ω e) else 0 with ha
    have inj : Set.InjOn (fun e => (.inl (bb M k e) : V n ⊕ V n)) (Lr r) := by
      intro e he e' he' q
      exact (I.ends_inj hL hm).2 (sub (mem_filter.1 he).1) (sub (mem_filter.1 he').1) (Sum.inl_injective q)
    have aP : ∀ v, (I.famF s r).isP v = true → a v = 0 := by
      intro v hv
      refine sum_eq_zero fun e he => if_neg fun c => ?_
      obtain ⟨ef, d, -, -⟩ := mem r e he
      rw [c, I.isQ ef s d r] at hv
      exact Bool.noConfusion hv
    have z0 : 0 < zetaP n := Real.rpow_pos_of_pos q0 _
    have z1 : zetaP n ≤ 1 := le_trans P.z_small (by norm_num)
    have cw := cert_word (I.fam s r) I.S.m I.S.Δ (I.famO s r) (P.joint s r) z0.le z1 a aP
    set mean : V n ⊕ V n → ℝ := fun v =>
      ∑ T ∈ (I.famF s r).edges.powerset, (I.famF s r).law0 T * (I.famF s r).bit v T with hmean
    have expo : ∀ w : I.S.Word,
        ∑ v, a v * ((if v ∈ certOf I.S.es I.S.m w then 1 else 0) - (1 - zetaP n) * mean v) =
        -(l * ∑ e ∈ Lr r, p ω e *
          ((if (.inl (bb M k e) : V n ⊕ V n) ∈ certOf I.S.es I.S.m w then 1 else 0) -
            (1 - zetaP n) * muI x (bb M k e))) := by
      intro w
      have sp := spread (Lr r) (fun e => (.inl (bb M k e) : V n ⊕ V n)) inj (fun e => -(l * p ω e))
        (fun v t => t * ((if v ∈ certOf I.S.es I.S.m w then 1 else 0) - (1 - zetaP n) * mean v))
        (fun v => zero_mul _)
      refine sp.trans ?_
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨ef, d, lb, -⟩ := mem r e he
      have m : mean (.inl (bb M k e)) = muI x (bb M k e) := I.mean_bit P.q_small s r _ lb (I.isQ ef s d r)
      rw [m]; ring
    have sqsum : ∑ v, a v ^ 2 ≤ l ^ 2 * Λ ^ 2 * (Lr r).card := by
      have sp := spread (Lr r) (fun e => (.inl (bb M k e) : V n ⊕ V n)) inj (fun e => -(l * p ω e))
        (fun _ t => t ^ 2) (fun _ => by norm_num)
      refine le_of_eq_of_le sp ?_
      refine (sum_le_card_nsmul _ _ (l ^ 2 * Λ ^ 2) fun e _ => ?_).trans (le_of_eq ?_)
      · have := pow_le_pow_left₀ (prange ω e).1 (prange ω e).2 2
        have := mul_le_mul_of_nonneg_left this (sq_nonneg l)
        calc (-(l * p ω e)) ^ 2 = l ^ 2 * p ω e ^ 2 := by ring
          _ ≤ l ^ 2 * Λ ^ 2 := this
      · rw [nsmul_eq_mul]; ring
    have fe : ∀ w : I.S.Word, I.pr s r w * f w = (I.pr s r w *
        Real.exp (∑ v, a v * ((if v ∈ certOf I.S.es I.S.m w then 1 else 0) - (1 - zetaP n) * mean v))) *
          Real.exp (-(l ^ 2 * Λ ^ 2 * (Lr r).card)) := by
      intro w
      simp only [hf]
      rw [expo, sub_eq_add_neg, Real.exp_add]
      ring
    rw [sum_congr rfl fun w _ => fe w, ← sum_mul]
    have cw' : ∑ w : I.S.Word, I.pr s r w *
        Real.exp (∑ v, a v * ((if v ∈ certOf I.S.es I.S.m w then 1 else 0) - (1 - zetaP n) * mean v)) ≤
        Real.exp (∑ v, a v ^ 2) := cw
    refine (mul_le_mul_of_nonneg_right (cw'.trans (Real.exp_le_exp.2 sqsum)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- across the levels
  have across : ∑ ω, (I.S.D (Gm M I.S)).law ω * Real.exp (∑ i, inc i ω) ≤ 1 := by
    have early : ∀ r, ∀ i, i = I.cpos s r → ∀ r' t', I.ps s r' t' = i → ¬ I.S.Early t'.val := by
      intro r i hi r' t' e et
      have := (I.ps_inj (e.trans hi)).2.2
      rw [this] at et
      exact et.1 rfl
    have mono : Monotone (I.S.D (Gm M I.S)).blk := I.S.mono
    have cases_i : ∀ i, (∀ ω, inc i ω = 0) ∨ ∃ r, i = I.cpos s r := by
      intro i
      by_cases h : ∃ r, i = I.cpos s r
      · exact Or.inr h
      · push Not at h
        exact Or.inl (zero i h)
    have mg : ∀ r ω, ∑ σ, (I.S.D (Gm M I.S)).Pi σ *
        Real.exp (inc (I.cpos s r) (Function.update ω (I.cpos s r) (σ (I.cpos s r)))) ≤ 1 := by
      intro r ω
      refine le_of_eq_of_le (sum_congr rfl fun σ _ => ?_) (moment r ω)
      rw [one]
      rfl
    cases hs : s
    · refine IData.certL (D := I.S.D (Gm M I.S)) P.good inc (fun i => ?_) fun i => ?_
      · have := dep i
        rw [hs] at this
        exact this
      rcases cases_i i with h | ⟨r, hr⟩
      · exact Or.inl h
      refine Or.inr ⟨?_, fun i' ω => ?_, fun ω => hr ▸ mg r ω⟩
      · have le := IData.bStart_le_self mono i
        have lt : (I.S.D (Gm M I.S)).bStart i < I.S.N := lt_of_le_of_lt le i.isLt
        set q : Fin I.S.N := ⟨(I.S.D (Gm M I.S)).bStart i, lt⟩ with hq
        have b1 : I.S.blk i ≤ I.S.blk q := (IData.bStart_le mono (j := i) (k := q)).1 le_rfl
        have b2 : I.S.blk q ≤ I.S.blk i := mono (show q ≤ i from Fin.le_def.2 le)
        have bi : I.S.blk i = r.val := by rw [hr, I.blk_cpos]
        have first := I.cpos_first s q r (by omega)
        rw [hs] at first
        have : (I.cpos false r).val ≤ q.val := first
        have e : i.val = (I.cpos false r).val := by rw [hr, hs]
        change i.val = q.val
        have qv : q.val ≤ i.val := le
        omega
      · refine eq_empty_of_forall_notMem fun hg c => ?_
        obtain ⟨h, g⟩ := hg
        obtain ⟨-, -, -, ⟨r', t', e, et⟩, -⟩ := Gm_mem M I.S i' i ω h g c
        refine early r i hr r' t' ?_ et
        rw [hs]; exact e
    · refine IData.certR (D := I.S.D (Gm M I.S)) P.good inc (fun i => ?_) fun i => ?_
      · have := dep i
        rw [hs] at this
        exact this
      rcases cases_i i with h | ⟨r, hr⟩
      · exact Or.inl h
      refine Or.inr ⟨?_, fun i' ω => ?_, fun ω => hr ▸ mg r ω⟩
      · have lt := IData.self_lt_bEnd mono i
        have le := (I.S.D (Gm M I.S)).bEnd_le_card i
        by_contra c
        have qlt : i.val + 1 < I.S.N := by omega
        set q : Fin I.S.N := ⟨i.val + 1, qlt⟩ with hq
        have b1 : I.S.blk q ≤ I.S.blk i := (IData.lt_bEnd mono (i := i) (k := q)).1 (by
          change i.val + 1 < _
          omega)
        have b2 : I.S.blk i ≤ I.S.blk q := mono (show i ≤ q from Fin.le_def.2 (Nat.le_succ _))
        have bi : I.S.blk i = r.val := by rw [hr, I.blk_cpos]
        have first := I.cpos_first s q r (by omega)
        rw [hs] at first
        have : q.val ≤ (I.cpos true r).val := first
        have e : i.val = (I.cpos true r).val := by rw [hr, hs]
        have qv : q.val = i.val + 1 := rfl
        omega
      · refine eq_empty_of_forall_notMem fun hg c => ?_
        obtain ⟨h, g⟩ := hg
        obtain ⟨-, -, ⟨r', t', e, et⟩, -, -⟩ := Gm_mem M I.S i i' ω h g c
        refine early r i hr r' t' ?_ et
        rw [hs]; exact e
  -- Markov
  have total : ∀ ω, ∑ i, inc i ω = ∑ r, W r ω := by
    intro ω
    simp only [hinc, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_ite_eq' univ (I.cpos s r), if_pos (mem_univ _)]
  have split : ∀ f : Sym2 (V n) → ℝ, ∑ r, ∑ e ∈ Lr r, f e = ∑ e ∈ Ls, f e := fun f =>
    sum_fiberwise_of_maps_to (fun e _ => mem_univ _) f
  have cards : ∑ r, ((Lr r).card : ℝ) = Ls.card := by
    have := split fun _ => 1
    simpa using this
  refine (markov (IData.law_nonneg P.good) _ (fun ω => ∑ i, inc i ω)
    (l * z - l ^ 2 * Λ ^ 2 * N) fun ω h => ?_).trans ?_
  · have e : ∑ r, W r ω = -(l * ∑ e ∈ Ls, y e * I.cl (I.ellv ω (aa M k e)) * I.alv ω e *
        (I.ell' ω e - I.th e)) - l ^ 2 * Λ ^ 2 * Ls.card := by
      simp only [hW]
      rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, cards,
        split fun e => p ω e * (I.Aind ω e - (1 - zetaP n) * muI x (bb M k e))]
      refine congrArg (fun t => -(l * t) - l ^ 2 * Λ ^ 2 * (Ls.card : ℝ)) (sum_congr rfl fun e _ => ?_)
      simp only [hp, ell', th]
      ring
    rw [total, e]
    have a := mul_le_mul_of_nonneg_left (show z ≤ -(∑ e ∈ Ls, y e * I.cl (I.ellv ω (aa M k e)) *
      I.alv ω e * (I.ell' ω e - I.th e)) by linarith) l0.le
    have b := mul_le_mul_of_nonneg_left cardN (show 0 ≤ l ^ 2 * Λ ^ 2 by positivity)
    rw [mul_neg] at a
    linarith
  refine (mul_le_mul_of_nonneg_left across (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_one]
  congr 1
  rw [hl]
  have := Λ0.ne'
  have := N0.ne'
  field_simp
  ring

end Inst

end Combined.Draw
