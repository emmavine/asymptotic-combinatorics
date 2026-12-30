module

public import ArcMarginals.Realization.Witness.Tests

@[expose] public section

/-!
# The local lemma for replacements, with the local cost

`witness_law_local` is `Realization.Witness.witness_law` with one more conclusion: an event which depends on the sites of `U`
has final probability at most its initial probability times `exp (2 G |U|)`. The proof of the other conclusions is copied from
the library, because the law is the same one.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Sector

open Finset Filter Topology Toolbox.Landmarks Realization Realization.Witness

noncomputable section

variable {V C A : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A]
  [DecidableEq A] {S : Sys V C A} {mu : (V → C) → ℝ} {p : A → ℝ} {kap : (V → C) → A → ℝ}
  {ind : (V → C) → V} {good : (V → C) → Prop} {s : ℕ} {G : ℝ}

/-- The heap of a run rooted at the sites of `J` determines the final values on `J`. -/
lemma heapJ_real_on (hidx : ∀ a, S.idx a ∈ S.supp a)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) (J : Finset V) (u : List A) :
    ∀ w ∈ S.Om, Legal S w u →
      ∃ z, Toolbox.Landmarks.Real S (heapJ S J u) w z ∧ ∀ v ∈ J, z v = fin S w u v := by
  induction u with
  | nil => exact fun w _ _ => ⟨w, Toolbox.Landmarks.Real.nil _, fun _ _ => rfl⟩
  | cons a u ih =>
    intro w hw h
    have hw' := hclos a w hw h.1
    obtain ⟨z, hz, hf⟩ := ih (act S a w) hw' h.2
    rcases heapJ_cases (S := S) J a u with ⟨e, _⟩ | ⟨e, dis, d⟩
    · refine ⟨z, ?_, hf⟩
      rw [e]
      refine Toolbox.Landmarks.Real.cons (newDepth S a (heapJ S J u), a)
        ⟨mem_insert_self _ _, fun y hy hm => ?_⟩ h.1 hw' ?_
      · rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact (lt_newDepth (a := a) hy hm).le
      · rw [erase_insert (new_notMem hidx _ _)]
        exact hz
    · refine ⟨undo S a z, ?_, fun v hv => ?_⟩
      · rw [e]
        exact (hz.transfer (fun y hy => not_meets_iff.1 (dis y hy)) rfl h.1 hw hclos).1
      · unfold undo
        rw [if_neg (disjoint_right.1 d hv)]
        exact hf v hv

/-- The roots of the heap meet `U`. -/
def Rooted (S : Sys V C A) (U : Finset V) (R : Heap A) : Prop := ∀ a, (0, a) ∈ R → ¬ Disjoint (S.supp a) U

open Classical in
/-- The bound over the heaps with roots meeting `U` and ending at `z`. -/
lemma at_final_on (H : Hyp S mu p kap ind good s G) (U : Finset V) :
    ∀ z ∈ S.Om, ∀ (pre : Heap A → V → C) (I : Finset (Heap A)),
      (∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z) →
      ∑ R ∈ I, (if Rooted S U R then ∏ x ∈ R, p x.2 else 0) * mu (pre R) ≤ mu z * (1 + 2 * G) ^ U.card := by
  intro z hz pre I0 hI0
  set I := I0.filter fun R => Rooted S U R with hIdef
  have hI : ∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z :=
    fun R hR => hI0 R (mem_filter.1 hR).1
  have e0 : ∑ R ∈ I0, (if Rooted S U R then ∏ x ∈ R, p x.2 else 0) * mu (pre R) = ∑ R ∈ I, (∏ x ∈ R, p x.2) * mu (pre R) := by
    rw [hIdef, sum_filter]
    exact sum_congr rfl fun R _ => by split_ifs <;> simp
  rw [e0]
  set d := I.sup fun H => H.sup Prod.fst with hd
  obtain ⟨good', bnd⟩ := peel_sum H.mupos H.hclos p p H.p0 H.p0 (d + 1)
    (above_sum H.mupos H.hclos H.hcard p H.p0 H.G0 H.hG H.four (d + 1)) z pre I fun R hR => by
      obtain ⟨f, l, hw, r⟩ := hI R hR
      refine ⟨⟨f, l, fun x hx => ?_⟩, hw, r⟩
      have h1 : x.1 ≤ R.sup Prod.fst := le_sup (f := Prod.fst) hx
      have h2 : R.sup Prod.fst ≤ d := le_sup (f := fun H : Heap A => H.sup Prod.fst) hR
      omega
  simp only [ite_self] at bnd
  refine bnd.trans ?_
  have F := sum_good H.mupos (fun _ a => 2 * p a) (fun _ a => by linarith [H.p0 a])
    (fun _ => 2 * G) (fun _ => by linarith [H.G0])
    (fun v z hz F hF => by
      have e : ∑ a ∈ F, 2 * p a * mu (undo S a z) = 2 * ∑ a ∈ F, p a * mu (undo S a z) := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      rw [e]
      linarith [H.hG v z hz F hF])
    U z hz _ good'
  rw [prod_const] at F
  refine le_trans (sum_le_sum fun K hK => ?_) F
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by linarith [H.p0 a]) fun a ha => ?_)
    (H.mupos _ ((good' K hK).mem K Subset.rfl)).le
  obtain ⟨R, hR, rfl⟩ := mem_image.1 hK
  have m := (mem_filter.1 hR).2 a (mem_layer.1 ha)
  obtain ⟨x, xa, xU⟩ := not_disjoint_iff.1 m
  rw [sum_const, nsmul_eq_mul]
  have : (1 : ℝ) ≤ (U ∩ S.supp a).card := by exact_mod_cast card_pos.2 ⟨x, mem_inter.2 ⟨xU, xa⟩⟩
  exact le_mul_of_one_le_left (by linarith [H.p0 a]) this

set_option maxHeartbeats 1000000 in
/-- **The local lemma for replacements**, with the local cost. -/
theorem witness_law_local (H : Hyp S mu p kap ind good s G) : ∃ J, WitnessLaw S mu p good s G J ∧
    ∀ (U : Finset V) (E : (V → C) → Prop) [DecidablePred E], (∀ w w', (∀ v ∈ U, w v = w' v) → (E w ↔ E w')) →
      ∑ o, (if E o.2.1 then J o else 0)
        ≤ (∑ z ∈ S.Om, if E z then mu z else 0) / (∑ z ∈ S.Om, mu z) * Real.exp (2 * G * U.card) := by
  classical
  set M := ∑ z ∈ S.Om, mu z with hM
  have M0 : 0 < M := sum_pos H.mupos H.ne
  have K := H.kernel
  set E : ℕ → (V → C) → (List A → ℝ) → ℝ := fun T x g => proc S kap good (stopped good) T x g
    with hE
  set out : (V → C) → List A → (V → C) × Finset V := fun x u => (fin S x u, Witness.touched S u)
    with hout
  set JT : ℕ → (V → C) × (V → C) × Finset V → ℝ := fun T o =>
    if o.1 ∈ S.Om then mu o.1 / M * E T o.1 (fun u => if out o.1 u = o.2 then 1 else 0) else 0
    with hJT
  have coef : ∀ x ∈ S.Om, 0 ≤ mu x / M := fun x hx => div_nonneg (H.mupos x hx).le M0.le
  have JT0 : ∀ T o, 0 ≤ JT T o := by
    intro T o
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_nonneg (coef _ h) (proc_nonneg K stopped0 _ h _ fun u => by split_ifs <;> norm_num)
  have mono : ∀ o, Monotone fun T => JT T o := by
    intro o
    refine monotone_nat_of_le_succ fun T => ?_
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (proc_le_succ H _ (fun u => by split_ifs <;> norm_num) T _ h)
      (coef _ h)
  have bdd : ∀ o, BddAbove (Set.range fun T => JT T o) := by
    intro o
    refine ⟨if o.1 ∈ S.Om then mu o.1 / M else 0, ?_⟩
    rintro _ ⟨T, rfl⟩
    simp only [hJT]
    split_ifs with h
    swap
    · exact le_rfl
    exact mul_le_of_le_one_right (coef _ h) (proc_le_one H _ stopped0 stopped1 _ _ h _
      fun u => by split_ifs <;> norm_num)
  set J := fun o => ⨆ T, JT T o with hJ
  have lim : ∀ o, Tendsto (fun T => JT T o) atTop (𝓝 (J o)) := fun o =>
    tendsto_atTop_ciSup (mono o) (bdd o)
  have le_J : ∀ T o, JT T o ≤ J o := fun T o => le_ciSup (bdd o) T
  have J0 : ∀ o, 0 ≤ J o := fun o => (JT0 0 o).trans (le_J 0 o)
  have limF : ∀ F : (V → C) × (V → C) × Finset V → ℝ,
      Tendsto (fun T => ∑ o, JT T o * F o) atTop (𝓝 (∑ o, J o * F o)) := fun F =>
    tendsto_finsetSum _ fun o _ => (lim o).mul_const _
  -- expectations
  have expect : ∀ T (F : (V → C) × (V → C) × Finset V → ℝ),
      ∑ o, JT T o * F o = ∑ x ∈ S.Om, mu x / M * E T x (fun u => F (x, out x u)) := by
    intro T F
    have e1 : ∀ x, ∑ t : (V → C) × Finset V, JT T (x, t) * F (x, t)
        = if x ∈ S.Om then mu x / M * E T x (fun u => F (x, out x u)) else 0 := by
      intro x
      simp only [hJT]
      split_ifs with h
      swap
      · simp
      have e2 : (fun u => F (x, out x u))
          = fun u => ∑ t : (V → C) × Finset V, F (x, t) * (if out x u = t then 1 else 0) := by
        funext u
        simp [mul_ite, sum_ite_eq]
      rw [e2]
      simp only [hE]
      rw [proc_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [proc_mul]; ring
    rw [Fintype.sum_prod_type]
    simp only [e1]
    rw [sum_ite_mem, univ_inter]
  have bound : ∀ (F : (V → C) × (V → C) × Finset V → ℝ) (B : ℝ),
      (∀ T, ∑ x ∈ S.Om, mu x / M * E T x (fun u => F (x, out x u)) ≤ B) → ∑ o, J o * F o ≤ B := by
    intro F B h
    exact le_of_tendsto' (limF F) fun T => by rw [expect]; exact h T
  -- total mass
  have sum_mu : ∑ x ∈ S.Om, mu x / M = 1 := by rw [← sum_div, div_self M0.ne']
  have low' : ∀ N : ℕ, 0 < N →
      1 - (1 + 2 * G) ^ Fintype.card V / N ≤ ∑ o, JT N o * 1 := by
    intro N hN
    have h1 : ∀ t ∈ range N, ∑ x ∈ S.Om, mu x * reach S kap good N x
        ≤ ∑ x ∈ S.Om, mu x * reach S kap good t x := by
      intro t ht
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (H.mupos x hx).le
      have : Antitone fun n => reach S kap good n x :=
        antitone_nat_of_succ_le fun n => reach_anti H n x hx
      exact this (mem_range.1 ht).le
    have h2 := (sum_le_sum h1).trans (sum_reach H N)
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have h3 : ∑ x ∈ S.Om, mu x / M * reach S kap good N x
        ≤ (1 + 2 * G) ^ Fintype.card V / N := by
      have e : ∑ x ∈ S.Om, mu x / M * reach S kap good N x
          = (∑ x ∈ S.Om, mu x * reach S kap good N x) / M := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by ring
      rw [e, div_le_div_iff₀ M0 (by exact_mod_cast hN)]
      linarith
    have h4 : ∑ x ∈ S.Om, mu x / M * (1 - E N x fun _ => 1)
        ≤ ∑ x ∈ S.Om, mu x / M * reach S kap good N x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (alive_le_reach H N x hx) (coef x hx)
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_mu] at h4
    rw [expect N fun _ => 1]
    linarith
  have total : ∑ o, J o = 1 := by
    have up' : ∑ o, J o * 1 ≤ 1 := by
      refine bound _ _ fun T => ?_
      refine le_trans (sum_le_sum fun x hx => ?_) sum_mu.le
      exact mul_le_of_le_one_right (coef x hx)
        (proc_le_one H _ stopped0 stopped1 _ _ hx _ fun _ => le_rfl)
    have dn : (1 : ℝ) ≤ ∑ o, J o * 1 := by
      have t : Tendsto (fun N : ℕ => 1 - (1 + 2 * G) ^ Fintype.card V / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [sub_zero] at t
      refine le_of_tendsto_of_tendsto t (limF fun _ => 1) ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact low' N hN
    simp only [mul_one] at up' dn
    exact le_antisymm up' dn
  -- initial marginal
  have init : ∀ x, ∑ o, (if o.1 = x then J o else 0) = if x ∈ S.Om then mu x / M else 0 := by
    have le' : ∀ x, ∑ o, (if o.1 = x then J o else 0) ≤ if x ∈ S.Om then mu x / M else 0 := by
      intro x
      have := bound (fun o => if o.1 = x then 1 else 0) (if x ∈ S.Om then mu x / M else 0)
        fun T => by
          have h1 : ∀ y ∈ S.Om, mu y / M * E T y (fun _ => if y = x then 1 else 0)
              ≤ if y = x then mu x / M else 0 := by
            intro y hy
            split_ifs with h
            · subst h
              exact mul_le_of_le_one_right (coef y hy)
                (proc_le_one H _ stopped0 stopped1 _ _ hy _ fun _ => le_rfl)
            · simp only [hE, proc_zero, mul_zero, le_refl]
          refine (sum_le_sum h1).trans (le_of_eq ?_)
          rw [sum_ite_eq' S.Om x fun _ => mu x / M]
      simpa only [mul_ite, mul_one, mul_zero] using this
    intro x
    refine le_antisymm (le' x) ?_
    have s1 : ∑ x, ∑ o, (if o.1 = x then J o else 0) = 1 := by
      rw [sum_comm, ← total]
      exact sum_congr rfl fun o _ => by simp [sum_ite_eq]
    have s2 : ∑ x, (if x ∈ S.Om then mu x / M else 0) = 1 := by
      rw [sum_ite_mem, univ_inter, sum_mu]
    by_contra h
    have := sum_lt_sum (s := univ) (fun x _ => le' x) ⟨x, mem_univ _, not_le.1 h⟩
    rw [s1, s2] at this
    exact lt_irrefl _ this
  refine ⟨J, ⟨J0, total, init, ?_, ?_, ?_⟩, ?_⟩
  · -- support
    intro o ho
    obtain ⟨T, hT⟩ : ∃ T, JT T o ≠ 0 := by
      by_contra h
      push Not at h
      apply ho
      simp only [hJ, h, ciSup_const]
    simp only [hJT] at hT
    split_ifs at hT with hx
    swap
    · exact absurd rfl hT
    have run : ∀ T, ∀ w ∈ S.Om, ∀ g : List A → ℝ,
        proc S kap good (stopped good) T w g ≠ 0 →
        ∃ u, Legal S w u ∧ good (fin S w u) ∧ g u ≠ 0 ∧ ∀ v ∈ Witness.touched S u,
          ∃ a, v ∈ S.supp a ∧ p a ≠ 0 := by
      intro T
      induction T with
      | zero =>
        intro w _ g h
        change stopped good w * g [] ≠ 0 at h
        refine ⟨[], trivial, ?_, right_ne_zero_of_mul h, fun v hv => absurd hv (notMem_empty _)⟩
        by_contra c
        exact left_ne_zero_of_mul h (if_neg c)
      | succ T ih =>
        intro w hw g h
        by_cases hg : good w
        · rw [proc_succ_good _ hg] at h
          exact ⟨[], trivial, hg, h, fun v hv => absurd hv (notMem_empty _)⟩
        rw [proc_succ_bad _ hg] at h
        obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
        have hk := left_ne_zero_of_mul ha
        have happ := (H.kapS w hw hg a hk).1
        obtain ⟨u, hl, hgd, hgu, ht⟩ := ih _ (H.hclos a w hw happ) _ (right_ne_zero_of_mul ha)
        refine ⟨a :: u, ⟨happ, hl⟩, hgd, hgu, fun v hv => ?_⟩
        change v ∈ S.supp a ∪ Witness.touched S u at hv
        rcases mem_union.1 hv with hv | hv
        · refine ⟨a, hv, fun c => hk ?_⟩
          exact le_antisymm (c ▸ H.kapp w hw hg a) (H.kap0 w hw hg a)
        · exact ht v hv
    obtain ⟨u, hl, hgd, hgu, ht⟩ := run T _ hx _ (right_ne_zero_of_mul hT)
    have e : out o.1 u = o.2 := by
      by_contra c
      exact hgu (if_neg c)
    have e1 : fin S o.1 u = o.2.1 := congrArg Prod.fst e
    have e2 : Witness.touched S u = o.2.2 := congrArg Prod.snd e
    refine ⟨hx, e1 ▸ fin_mem H.hclos u _ hx hl, e1 ▸ hgd, fun v hv => ?_, e2 ▸ ht⟩
    rw [← e1]
    exact fin_outside u _ v (e2 ▸ hv)
  · -- density
    intro U hU y
    have := bound (fun o => if o.2.1 = y then 1 else 0)
      (if y ∈ S.Om then mu y / M * Real.exp (2 * G * U.card) else 0) fun T => by
      have W0 : ∀ R : Heap A, 0 ≤ ∏ x ∈ R, p x.2 := fun R => prod_nonneg fun _ _ => H.p0 _
      have h1 : ∀ x ∈ S.Om, E T x (fun u => if fin S x u = y then 1 else 0)
          ≤ ∑ R ∈ Heaps S T, if Toolbox.Landmarks.Real S R x y then ∏ z ∈ R, p z.2 else 0 := by
        intro x hx
        have h2 : E T x (fun u => if fin S x u = y then 1 else 0)
            ≤ E T x (fun u => ∑ R ∈ Heaps S T,
              if heapJ S univ u = R ∧ fin S x u = y then 1 else 0) := by
          refine proc_mono K stopped0 T x hx _ _ fun u hu _ => ?_
          have nn : ∀ R ∈ Heaps S T, (0 : ℝ) ≤
              if heapJ S univ u = R ∧ fin S x u = y then 1 else 0 := by
            intro R _; split_ifs <;> norm_num
          split_ifs with hf
          swap
          · exact sum_nonneg fun R hR => by simp [hf]
          refine le_trans (le_of_eq ?_) (single_le_sum nn (heapJ_mem_Heaps (S := S) univ u hu))
          rw [if_pos ⟨rfl, hf⟩]
        simp only [hE] at h2 ⊢
        rw [proc_sum] at h2
        refine h2.trans (sum_le_sum fun R hR => ?_)
        refine run_heap H _ stopped0 stopped1 univ T x hx R (mem_Heaps hR).1 _ _ fun u hl he hf => ?_
        obtain ⟨z, r, hz⟩ := heapJ_real H.hidx H.hclos univ u x hx hl
        rw [← hf, ← he, ← hz rfl]; exact r
      split_ifs with hy
      swap
      · refine le_of_eq (sum_eq_zero fun x hx => ?_)
        have : E T x (fun u => if fin S x u = y then 1 else 0) ≤ 0 := by
          refine le_trans (proc_mono K stopped0 T x hx _ (fun _ => 0) fun u _ hl => ?_)
            (le_of_eq (proc_zero T x))
          rw [if_neg]
          exact fun c => hy (c ▸ fin_mem H.hclos u x hx hl)
        have e := le_antisymm this (proc_nonneg K stopped0 T hx _ fun u => by split_ifs <;> norm_num)
        exact mul_eq_zero_of_right _ e
      have h3 := (back H _ W0 _ T (at_final H U hU)).1 y hy
      have h4 : ∑ x ∈ S.Om, mu x / M * E T x (fun u => if fin S x u = y then 1 else 0)
          ≤ (∑ R ∈ Heaps S T, ∑ x ∈ S.Om,
              if Toolbox.Landmarks.Real S R x y then mu x * ∏ z ∈ R, p z.2 else 0) / M := by
        rw [sum_comm, sum_div]
        refine sum_le_sum fun x hx => ?_
        refine (mul_le_mul_of_nonneg_left (h1 x hx) (coef x hx)).trans (le_of_eq ?_)
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun R _ => ?_
        split_ifs <;> ring
      refine h4.trans ?_
      have h5 : (1 + 2 * G) ^ U.card ≤ Real.exp (2 * G * U.card) := by
        rw [mul_comm (2 * G), Real.exp_nat_mul]
        refine pow_le_pow_left₀ (by linarith [H.G0]) ?_ _
        linarith [Real.add_one_le_exp (2 * G)]
      rw [div_le_iff₀ M0]
      refine h3.trans ((mul_le_mul_of_nonneg_left h5 (H.mupos y hy).le).trans (le_of_eq ?_))
      field_simp
    simpa only [mul_ite, mul_one, mul_zero] using this
  · -- touched sites
    intro w hw
    refine bound (fun o => ∏ v ∈ o.2.2, (1 + w v)) _ fun T => ?_
    have w0 : ∀ v, 0 ≤ w v := fun v => (hw v).1
    set Wt : A → ℝ := fun a => ∏ v ∈ S.supp a, (1 + w v) with hWt
    have W1 : ∀ a, 1 ≤ Wt a := fun a => one_le_prod₀ fun v _ => by linarith [w0 v]
    have sum_w : ∀ a, ∑ v ∈ S.supp a, w v ≤ 1 / 2 := by
      intro a
      have s1 : (1 : ℝ) ≤ s := by
        exact_mod_cast le_trans (card_pos.2 ⟨_, H.hidx a⟩) (H.hcard a)
      refine le_trans (sum_le_sum fun v _ => (hw v).2) ?_
      rw [sum_const, nsmul_eq_mul]
      have c : ((S.supp a).card : ℝ) ≤ s := by exact_mod_cast H.hcard a
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have W_exp : ∀ a, Wt a ≤ Real.exp (∑ v ∈ S.supp a, w v) := by
      intro a
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun v _ => by linarith [w0 v])
        fun v _ => by linarith [Real.add_one_le_exp (w v)]
    have W2 : ∀ a, Wt a ≤ 2 := by
      intro a
      refine (W_exp a).trans ((Real.exp_le_exp.2 (sum_w a)).trans ?_)
      have h := Real.log_two_gt_d9
      have := Real.exp_le_exp.2 (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have Wsub : ∀ a, Wt a - 1 ≤ Wt a * ∑ v ∈ S.supp a, w v := by
      intro a
      set t := ∑ v ∈ S.supp a, w v with ht
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Wt a * Real.exp (-t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (W_exp a) (Real.exp_pos (-t)).le
        rwa [← ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h3 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (W1 a))
      linarith
    set ρ : A → ℝ := fun a => p a * (Wt a - 1) with hρ
    set q : A → ℝ := fun a => p a * Wt a with hq
    have ρ0 : ∀ a, 0 ≤ ρ a := fun a => mul_nonneg (H.p0 a) (sub_nonneg.2 (W1 a))
    have q0 : ∀ a, 0 ≤ q a := fun a => mul_nonneg (H.p0 a) (zero_le_one.trans (W1 a))
    have Gq : GammaLE S mu q (2 * G) := by
      intro v z hz F hF
      have h1 : ∑ a ∈ F, q a * mu (undo S a z) ≤ ∑ a ∈ F, 2 * (p a * mu (undo S a z)) := by
        refine sum_le_sum fun a ha => ?_
        have m0 := (H.mupos _ (hF a ha).2.2).le
        have := mul_le_mul_of_nonneg_left (W2 a) (mul_nonneg (H.p0 a) m0)
        simp only [hq]; linarith
      rw [← mul_sum] at h1
      have h2 := H.hG v z hz F hF
      linarith
    set wgt : Heap A → ℝ := fun R => ∏ x ∈ R, if x.1 = 0 then ρ x.2 else q x.2 with hwgt
    have wgt0 : ∀ R, 0 ≤ wgt R := fun R => prod_nonneg fun x _ => by
      split_ifs; exacts [ρ0 _, q0 _]
    have G0 := H.G0
    have atz : ∀ z ∈ S.Om, ∀ (pre : Heap A → V → C) (I : Finset (Heap A)),
        (∀ R ∈ I, Flat S R ∧ Layered S R ∧ pre R ∈ S.Om ∧ Toolbox.Landmarks.Real S R (pre R) z) →
        ∑ R ∈ I, wgt R * mu (pre R) ≤ mu z * ∏ v, (1 + 4 * G * w v) := by
      intro z hz pre I hI
      have small' : 4 * (s : ℝ) * (2 * G) < 1 := by
        have := H.small
        linarith
      obtain ⟨Js, good', bnd⟩ := heap_sum H.mupos H.hclos H.hcard ρ q ρ0 q0 (by linarith) Gq small'
        z hz pre I hI
      refine bnd.trans ?_
      set c : V → A → ℝ := fun u a => 2 * p a * Wt a * w u with hc
      have c0 : ∀ u a, 0 ≤ c u a := fun u a =>
        mul_nonneg (mul_nonneg (by linarith [H.p0 a]) (zero_le_one.trans (W1 a))) (w0 u)
      have F := sum_good H.mupos c c0 (fun v => 4 * G * w v)
        (fun v => mul_nonneg (by linarith) (w0 v))
        (fun v z hz F hF => by
          have e : ∑ a ∈ F, c v a * mu (undo S a z)
              = 2 * w v * ∑ a ∈ F, q a * mu (undo S a z) := by
            rw [mul_sum]
            exact sum_congr rfl fun a _ => by simp only [hc, hq]; ring
          rw [e]
          have := mul_le_mul_of_nonneg_left (Gq v z hz F hF)
            (show 0 ≤ 2 * w v by linarith [w0 v])
          linarith)
        univ z hz Js good'
      refine le_trans (sum_le_sum fun L hL => ?_) F
      refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by linarith [ρ0 a])
        fun a _ => ?_) (H.mupos _ ((good' L hL).mem L Subset.rfl)).le
      have e : ∑ u ∈ (univ : Finset V) ∩ S.supp a, c u a
          = 2 * p a * (Wt a * ∑ v ∈ S.supp a, w v) := by
        rw [univ_inter, mul_sum, mul_sum]
        exact sum_congr rfl fun u _ => by simp only [hc]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (Wsub a) (show 0 ≤ 2 * p a by linarith [H.p0 a])
      simp only [hρ]; linarith
    have hback := (back H wgt wgt0 _ T atz).2
    set Compat : Finset V → Heap A → Prop := fun Js R =>
      (Js ⊆ R.biUnion fun x => S.supp x.2) ∧ ∀ a, (0, a) ∈ R → ¬ Disjoint (S.supp a) Js
      with hCompat
    have ww : ∀ Js : Finset V, 0 ≤ ∏ v ∈ Js, w v := fun Js => prod_nonneg fun v _ => w0 v
    have h1 : ∀ x ∈ S.Om, E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
        ≤ ∑ R ∈ Heaps S T,
          if ∃ z, Toolbox.Landmarks.Real S R x z then wgt R else 0 := by
      intro x hx
      have h2 : E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
          ≤ E T x (fun u => ∑ Js ∈ (univ : Finset V).powerset, ∑ R ∈ Heaps S T,
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0) := by
        refine proc_mono K stopped0 T x hx _ _ fun u hu _ => ?_
        rw [prod_one_add]
        have nn : ∀ Js : Finset V, ∀ R ∈ Heaps S T, (0 : ℝ) ≤
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0 := by
          intro Js R _
          split_ifs
          exacts [mul_nonneg (ww _) zero_le_one, mul_nonneg (ww _) le_rfl, le_rfl]
        refine le_trans (sum_le_sum fun Js hJs => ?_)
          (sum_le_sum_of_subset_of_nonneg (powerset_mono.2 (subset_univ _))
            fun Js _ _ => sum_nonneg (nn Js))
        have sh := heapJ_shape (S := S) Js u
        have comp : Compat Js (heapJ S Js u) := by
          refine ⟨fun v hv => ?_, sh.roots⟩
          obtain ⟨y, hy, hyv⟩ := heapJ_covers H.hidx Js u v hv (mem_powerset.1 hJs hv)
          exact mem_biUnion.2 ⟨y, hy, hyv⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (nn Js) (heapJ_mem_Heaps (S := S) Js u hu))
        rw [if_pos comp, if_pos ⟨rfl, trivial⟩, mul_one]
      simp only [hE] at h2 ⊢
      rw [proc_sum] at h2
      simp only [proc_sum] at h2
      have h3 : ∀ Js : Finset V, ∀ R ∈ Heaps S T,
          proc S kap good (stopped good) T x (fun u =>
            if Compat Js R then (∏ v ∈ Js, w v) * (if heapJ S Js u = R ∧ True then 1 else 0)
              else 0)
          ≤ if Compat Js R then (∏ v ∈ Js, w v) *
              (if ∃ z, Toolbox.Landmarks.Real S R x z then ∏ y ∈ R, p y.2 else 0) else 0 := by
        intro Js R hR
        by_cases hc : Compat Js R
        swap
        · simp only [if_neg hc, proc_zero, le_refl]
        simp only [if_pos hc]
        rw [proc_mul]
        refine mul_le_mul_of_nonneg_left ?_ (ww _)
        refine run_heap H (stopped good) stopped0 stopped1 Js T x hx R (mem_Heaps hR).1
          (fun _ => True) (∃ z, Toolbox.Landmarks.Real S R x z) fun u hl he _ => ?_
        obtain ⟨z, r, _⟩ := heapJ_real H.hidx H.hclos Js u x hx hl
        exact ⟨z, he ▸ r⟩
      refine h2.trans ((sum_le_sum fun Js _ => sum_le_sum fun R hR => h3 Js R hR).trans ?_)
      rw [sum_comm]
      refine sum_le_sum fun R hR => ?_
      by_cases hr : ∃ z, Toolbox.Landmarks.Real S R x z
      swap
      · simp only [if_neg hr, mul_zero, ite_self, sum_const_zero, le_refl]
      simp only [if_pos hr]
      rw [← sum_filter, ← sum_mul]
      have flat := (mem_Heaps hR).1
      set K0 := layer R 0 with hK0
      set M' := (up R).biUnion fun y => S.supp y.2 with hM'
      have sub : (univ : Finset V).powerset.filter (fun Js => Compat Js R)
          ⊆ (K0.biUnion S.supp ∪ M').powerset.filter
            (fun Js => ∀ a ∈ K0, ¬ Disjoint (S.supp a) Js) := by
        intro Js hJs
        obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hJs
        refine mem_filter.2 ⟨mem_powerset.2 fun v hv => ?_, fun a ha => hc2 a (mem_layer.1 ha)⟩
        obtain ⟨⟨k, a⟩, hy, hyv⟩ := mem_biUnion.1 (hc1 hv)
        cases k with
        | zero => exact mem_union_left _ (mem_biUnion.2 ⟨a, mem_layer.2 hy, hyv⟩)
        | succ k => exact mem_union_right _ (mem_biUnion.2 ⟨(k, a), mem_up.2 hy, hyv⟩)
      have s1 : ∑ Js ∈ (univ : Finset V).powerset.filter (fun Js => Compat Js R), ∏ v ∈ Js, w v
          ≤ (∏ a ∈ K0, (Wt a - 1)) * ∏ y ∈ up R, Wt y.2 := by
        refine (sum_le_sum_of_subset_of_nonneg sub fun Js _ _ => ww Js).trans
          ((sum_cover S.supp w w0 M' K0 (flat.disj 0)).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun a _ => sub_nonneg.2 (W1 a))
        exact prod_biUnion_le_prod S.supp (fun v => 1 + w v) (fun v => by linarith [w0 v]) (up R)
      refine (mul_le_mul_of_nonneg_right s1 (prod_nonneg fun _ _ => H.p0 _)).trans (le_of_eq ?_)
      have split_p := prod_split p p R
      simp only [ite_self] at split_p
      simp only [hwgt]
      rw [split_p, prod_split ρ q R]
      simp only [hρ, hq, prod_mul_distrib]
      rw [hK0]; ring
    have h4 : ∑ x ∈ S.Om, mu x / M * E T x (fun u => ∏ v ∈ Witness.touched S u, (1 + w v))
        ≤ (∑ x ∈ S.Om, mu x * ∑ R ∈ Heaps S T,
            if ∃ z, Toolbox.Landmarks.Real S R x z then wgt R else 0) / M := by
      rw [sum_div]
      refine sum_le_sum fun x hx => ?_
      refine (mul_le_mul_of_nonneg_left (h1 x hx) (coef x hx)).trans (le_of_eq ?_)
      ring
    refine h4.trans ?_
    rw [div_le_iff₀ M0, mul_comm]
    exact hback
  · -- local cost
    intro U E' _ hEv
    have := bound (fun o => if E' o.2.1 then 1 else 0)
      ((∑ z ∈ S.Om, if E' z then mu z else 0) / M * Real.exp (2 * G * U.card)) fun T => by
      set W : Heap A → ℝ := fun R => if Rooted S U R then ∏ x ∈ R, p x.2 else 0 with hW
      have W0 : ∀ R : Heap A, 0 ≤ W R := fun R => by
        simp only [hW]; split_ifs
        exacts [prod_nonneg fun _ _ => H.p0 _, le_rfl]
      have h1 : ∀ x ∈ S.Om, E T x (fun u => if E' (fin S x u) then 1 else 0)
          ≤ ∑ R ∈ Heaps S T, ∑ z ∈ S.Om, if E' z then (if Toolbox.Landmarks.Real S R x z then W R else 0) else 0 := by
        intro x hx
        have h2 : E T x (fun u => if E' (fin S x u) then 1 else 0)
            ≤ E T x (fun u => ∑ R ∈ Heaps S T,
              if heapJ S U u = R ∧ E' (fin S x u) then 1 else 0) := by
          refine proc_mono K stopped0 T x hx _ _ fun u hu _ => ?_
          have nn : ∀ R ∈ Heaps S T, (0 : ℝ) ≤
              if heapJ S U u = R ∧ E' (fin S x u) then 1 else 0 := by
            intro R _; split_ifs <;> norm_num
          split_ifs with hf
          swap
          · exact sum_nonneg fun R hR => by simp [hf]
          refine le_trans (le_of_eq ?_) (single_le_sum nn (heapJ_mem_Heaps (S := S) U u hu))
          rw [if_pos ⟨rfl, hf⟩]
        simp only [hE] at h2 ⊢
        rw [proc_sum] at h2
        refine h2.trans (sum_le_sum fun R hR => ?_)
        refine (run_heap H _ stopped0 stopped1 U T x hx R (mem_Heaps hR).1 _
          (Rooted S U R ∧ ∃ z ∈ S.Om, E' z ∧ Toolbox.Landmarks.Real S R x z) fun u hl he hf => ?_).trans ?_
        · obtain ⟨z, r, hz⟩ := heapJ_real_on H.hidx H.hclos U u x hx hl
          refine ⟨he ▸ (heapJ_shape (S := S) U u).roots, z, r.mem_Om hx, (hEv _ _ hz).2 hf, he ▸ r⟩
        · have nn : ∀ z ∈ S.Om, 0 ≤ if E' z then (if Toolbox.Landmarks.Real S R x z then W R else 0) else 0 := by
            intro z _; split_ifs
            exacts [W0 R, le_rfl, le_rfl]
          split_ifs with h
          · obtain ⟨h0, z, hz, ez, r⟩ := h
            refine le_trans (le_of_eq ?_) (single_le_sum nn hz)
            rw [if_pos ez, if_pos r]
            simp only [hW, if_pos h0]
          · exact sum_nonneg nn
      have h3 := (back H W W0 _ T (at_final_on H U)).1
      have h4 : ∑ x ∈ S.Om, mu x / M * E T x (fun u => if E' (fin S x u) then 1 else 0)
          ≤ (∑ z ∈ S.Om, if E' z then (∑ R ∈ Heaps S T, ∑ x ∈ S.Om,
              if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) else 0) / M := by
        have e : ∀ x ∈ S.Om, mu x / M * ∑ R ∈ Heaps S T, ∑ z ∈ S.Om,
            (if E' z then (if Toolbox.Landmarks.Real S R x z then W R else 0) else 0)
            = (∑ z ∈ S.Om, if E' z then (∑ R ∈ Heaps S T,
              if Toolbox.Landmarks.Real S R x z then mu x * W R else 0) else 0) / M := by
          intro x _
          rw [sum_comm, div_mul_eq_mul_div, mul_sum]
          congr 1
          refine sum_congr rfl fun z _ => ?_
          split_ifs
          · rw [mul_sum]
            exact sum_congr rfl fun R _ => by split_ifs <;> ring
          · simp
        refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h1 x hx) (coef x hx)).trans (le_of_eq ?_)
        rw [sum_congr rfl e, ← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        split_ifs
        · rw [sum_comm]
        · simp
      refine h4.trans ?_
      have h5 : (1 + 2 * G) ^ U.card ≤ Real.exp (2 * G * U.card) := by
        rw [mul_comm (2 * G), Real.exp_nat_mul]
        refine pow_le_pow_left₀ (by linarith [H.G0]) ?_ _
        linarith [Real.add_one_le_exp (2 * G)]
      rw [div_mul_eq_mul_div]
      refine (div_le_div_iff_of_pos_right M0).2 ?_
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      split_ifs
      · exact (h3 z hz).trans (mul_le_mul_of_nonneg_left h5 (H.mupos z hz).le)
      · rw [zero_mul]
    simpa only [mul_ite, mul_one, mul_zero] using this

end

end Decomp.Sector
