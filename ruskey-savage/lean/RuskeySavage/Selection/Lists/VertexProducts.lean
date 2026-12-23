module

public import RuskeySavage.Selection.Covariances

@[expose] public section

/-!
# A vertex-product law on a forest is determined by its local marginals

If `mu S = gw F phi S` is a probability on the subsets of a forest `F`, then `mu = fweight F (xm mu) (Pm mu)`,
where `xm` are the edge marginals and `Pm` the local marginals. (Used to redraw after conditioning.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge marginal. -/
def xm (F : Finset (Sym2 V)) (mu : Finset (Sym2 V) → ℝ) (e : Sym2 V) : ℝ :=
  ∑ S ∈ F.powerset, if e ∈ S then mu S else 0

/-- Local marginal at `v`. -/
def Pm (F : Finset (Sym2 V)) (mu : Finset (Sym2 V) → ℝ) (v : V) (T : Finset (Sym2 V)) : ℝ :=
  ∑ S ∈ F.powerset, if S ∩ inc F v = T then mu S else 0

theorem fweight_of_gw : ∀ (F : Finset (Sym2 V)), IsLoopless F → IsAcyc F →
    ∀ (φ : V → Finset (Sym2 V) → ℝ), (∀ v T, 0 ≤ φ v T) → ∑ S ∈ F.powerset, gw F φ S = 1 →
    ∀ S ⊆ F, fweight F (xm F (gw F φ)) (Pm F (gw F φ)) S = gw F φ S := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hl ha φ φ0 tot S hS
    rcases F.eq_empty_or_nonempty with rfl | ne
    · obtain rfl : S = ∅ := subset_empty.1 hS
      rw [powerset_empty, sum_singleton] at tot
      unfold fweight
      rw [prod_empty, div_one]
      refine (prod_eq_one fun v _ => ?_).trans tot.symm
      have : inc (∅ : Finset (Sym2 V)) v = ∅ := filter_empty _
      simp [Pm, this, tot]
    obtain ⟨l, hdeg⟩ := ha F subset_rfl ne
    unfold deg at hdeg
    obtain ⟨e, he⟩ := card_eq_one.1 hdeg
    have em : e ∈ F.filter (fun e => l ∈ e) := by rw [he]; exact mem_singleton_self _
    obtain ⟨eF, le⟩ := mem_filter.1 em
    obtain ⟨p, rfl⟩ := Sym2.mem_iff_exists.1 le
    have lp : l ≠ p := fun c => hl _ eF (Sym2.mk_isDiag_iff.2 c)
    set e := s(l, p) with hee
    set F' := F.erase e with hF'
    have eF' : e ∉ F' := notMem_erase _ _
    have back : insert e F' = F := insert_erase eF
    have sub : F' ⊂ F := erase_ssubset eF
    have incl : inc F l = {e} := he
    have incl' : inc F' l = ∅ := by
      unfold inc
      rw [hF', filter_erase, show F.filter (fun e => l ∈ e) = {e} from he, erase_singleton]
    have incp : inc F p = insert e (inc F' p) := by
      ext f
      simp only [mem_insert, mem_inc, hF', mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases c : f = e
        exacts [Or.inl c, Or.inr ⟨⟨c, h1⟩, h2⟩]
      · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
        exacts [⟨eF, Sym2.mem_mk_right _ _⟩, ⟨h1, h2⟩]
    have other : ∀ v, v ≠ l → v ≠ p → inc F v = inc F' v ∧ e ∉ inc F v := by
      intro v vl vp
      have ev : v ∉ e := by
        rw [hee, Sym2.mem_iff, not_or]; exact ⟨vl, vp⟩
      constructor
      · ext f
        simp only [mem_inc, hF', mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun c => ev (c ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
      · exact fun c => ev (mem_inc.1 c).2
    have eout : ∀ v, e ∉ inc F' v := fun v c => eF' (mem_inc.1 c).1
    -- eliminating the leaf
    set A0 : Finset (Sym2 V) → ℝ := fun T => φ l ∅ * φ p T with hA0
    set A1 : Finset (Sym2 V) → ℝ := fun T => φ l {e} * φ p (insert e T) with hA1
    set φ' : V → Finset (Sym2 V) → ℝ := fun v T =>
      if v = p then A0 T + A1 T else if v = l then 1 else φ v T with hφ'
    have A00 : ∀ T, 0 ≤ A0 T := fun T => mul_nonneg (φ0 _ _) (φ0 _ _)
    have A10 : ∀ T, 0 ≤ A1 T := fun T => mul_nonneg (φ0 _ _) (φ0 _ _)
    have φ'0 : ∀ v T, 0 ≤ φ' v T := by
      intro v T
      simp only [hφ']
      split_ifs
      exacts [add_nonneg (A00 _) (A10 _), zero_le_one, φ0 _ _]
    set R : Finset (Sym2 V) → ℝ := fun S' => ∏ v ∈ (univ.erase p).erase l, φ v (S' ∩ inc F' v) with hR
    have lmem : l ∈ univ.erase p := mem_erase.2 ⟨lp, mem_univ _⟩
    have splitv : ∀ f : V → ℝ, ∏ v, f v = f p * (f l * ∏ v ∈ (univ.erase p).erase l, f v) := by
      intro f
      rw [mul_prod_erase (univ.erase p) f lmem, mul_prod_erase univ f (mem_univ p)]
    have fac : ∀ S' ⊆ F', gw F φ S' = A0 (S' ∩ inc F' p) * R S' ∧
        gw F φ (insert e S') = A1 (S' ∩ inc F' p) * R S' ∧
        gw F' φ' S' = (A0 (S' ∩ inc F' p) + A1 (S' ∩ inc F' p)) * R S' := by
      intro S' hS'
      have eS : e ∉ S' := fun c => eF' (hS' c)
      have ol : ∀ v ∈ (univ.erase p).erase l, S' ∩ inc F v = S' ∩ inc F' v ∧
          insert e S' ∩ inc F v = S' ∩ inc F' v := by
        intro v hv
        obtain ⟨vl, hv⟩ := mem_erase.1 hv
        obtain ⟨o1, o2⟩ := other v vl (mem_erase.1 hv).1
        exact ⟨by rw [o1], by rw [insert_inter_of_notMem o2, o1]⟩
      have p1 : S' ∩ inc F p = S' ∩ inc F' p := by rw [incp, inter_insert_of_notMem eS]
      have p2 : insert e S' ∩ inc F p = insert e (S' ∩ inc F' p) := by
        rw [incp, ← insert_inter_distrib]
      have l1 : S' ∩ inc F l = ∅ := by rw [incl, inter_singleton_of_notMem eS]
      have l2 : insert e S' ∩ inc F l = {e} := by
        rw [incl, inter_singleton_of_mem (mem_insert_self _ _)]
      refine ⟨?_, ?_, ?_⟩
      · unfold gw
        rw [splitv fun v => φ v (S' ∩ inc F v)]
        rw [p1, l1, prod_congr rfl fun v hv => by rw [(ol v hv).1]]
        simp only [hA0, hR]; ring
      · unfold gw
        rw [splitv fun v => φ v (insert e S' ∩ inc F v)]
        rw [p2, l2, prod_congr rfl fun v hv => by rw [(ol v hv).2]]
        simp only [hA1, hR]; ring
      · unfold gw
        rw [splitv fun v => φ' v (S' ∩ inc F' v)]
        have a : φ' p (S' ∩ inc F' p) = A0 (S' ∩ inc F' p) + A1 (S' ∩ inc F' p) := if_pos rfl
        have b : φ' l (S' ∩ inc F' l) = 1 := by
          simp only [hφ', if_neg lp, if_pos]
        have c : ∏ v ∈ (univ.erase p).erase l, φ' v (S' ∩ inc F' v) = R S' := by
          refine prod_congr rfl fun v hv => ?_
          obtain ⟨vl, hv⟩ := mem_erase.1 hv
          simp only [hφ', if_neg (mem_erase.1 hv).1, if_neg vl]
        rw [a, b, c, one_mul]
    have mu' : ∀ S' ⊆ F', gw F' φ' S' = gw F φ S' + gw F φ (insert e S') := by
      intro S' hS'
      obtain ⟨a, b, c⟩ := fac S' hS'
      rw [a, b, c, add_mul]
    have splitS : ∀ f : Finset (Sym2 V) → ℝ,
        ∑ S ∈ F.powerset, f S = ∑ S' ∈ F'.powerset, (f S' + f (insert e S')) := by
      intro f
      conv_lhs => rw [← back]
      rw [sum_powerset_insert eF', sum_add_distrib]
    have tot' : ∑ S' ∈ F'.powerset, gw F' φ' S' = 1 := by
      rw [← tot, splitS]
      exact sum_congr rfl fun S' h => mu' S' (mem_powerset.1 h)
    have hl' : IsLoopless F' := fun f hf => hl f (mem_of_mem_erase hf)
    have ha' : IsAcyc F' := fun T hT h => ha T (hT.trans (erase_subset _ _)) h
    have IH := ih F' sub hl' ha' φ' φ'0 tot'
    -- marginals
    have eS' : ∀ S' ∈ F'.powerset, e ∉ S' := fun S' h c => eF' (mem_powerset.1 h c)
    have xmF : ∀ f ∈ F', xm F (gw F φ) f = xm F' (gw F' φ') f := by
      intro f hf
      have fe : f ≠ e := (mem_erase.1 hf).1
      unfold xm
      rw [splitS]
      refine sum_congr rfl fun S' h => ?_
      rw [mu' S' (mem_powerset.1 h)]
      simp only [mem_insert, fe, false_or]
      split_ifs <;> ring
    have Po : ∀ v, v ≠ l → v ≠ p → ∀ T, Pm F (gw F φ) v T = Pm F' (gw F' φ') v T := by
      intro v vl vp T
      obtain ⟨o1, o2⟩ := other v vl vp
      unfold Pm
      rw [splitS]
      refine sum_congr rfl fun S' h => ?_
      rw [mu' S' (mem_powerset.1 h), insert_inter_of_notMem o2, o1]
      split_ifs <;> ring
    have Pl' : Pm F' (gw F' φ') l ∅ = 1 := by
      unfold Pm
      rw [← tot']
      exact sum_congr rfl fun S' _ => by rw [incl', inter_empty, if_pos rfl]
    -- the two states of the leaf edge
    have cond : ∀ S' ⊆ F', ∀ (A : Finset (Sym2 V) → ℝ),
        (∀ T, 0 ≤ A T) → (∀ T, A T ≤ A0 T + A1 T) →
        A (S' ∩ inc F' p) * R S' =
          A (S' ∩ inc F' p) / (A0 (S' ∩ inc F' p) + A1 (S' ∩ inc F' p)) * gw F' φ' S' := by
      intro S' h A n0 le
      rw [(fac S' h).2.2]
      rcases eq_or_ne (A0 (S' ∩ inc F' p) + A1 (S' ∩ inc F' p)) 0 with z | z
      · have : A (S' ∩ inc F' p) = 0 := le_antisymm (z ▸ le _) (n0 _)
        rw [this]; ring
      · field_simp
    set T' := S ∩ inc F' p with hT'
    have T'p : T' ⊆ inc F' p := inter_subset_right
    have eT' : e ∉ T' := fun c => eout p (T'p c)
    have key : ∀ (A : Finset (Sym2 V) → ℝ) (b : Finset (Sym2 V)) (f : Finset (Sym2 V) → Finset (Sym2 V)),
        (∀ T, 0 ≤ A T) → (∀ T, A T ≤ A0 T + A1 T) →
        (∀ S' ⊆ F', gw F φ (f S') = A (S' ∩ inc F' p) * R S') →
        (∑ S' ∈ F'.powerset, if S' ∩ inc F' p = T' then gw F φ (f S') else 0) =
          A T' / (A0 T' + A1 T') * Pm F' (gw F' φ') p T' := by
      intro A b f n0 le h
      unfold Pm
      rw [mul_sum]
      refine sum_congr rfl fun S' hS' => ?_
      split_ifs with c
      · rw [h S' (mem_powerset.1 hS'), cond S' (mem_powerset.1 hS') A n0 le, c]
      · rw [mul_zero]
    have Pp0 : Pm F (gw F φ) p T' = A0 T' / (A0 T' + A1 T') * Pm F' (gw F' φ') p T' := by
      rw [← key A0 ∅ (fun S' => S') A00 (fun T => le_add_of_nonneg_right (A10 T)) fun S' h => (fac S' h).1]
      unfold Pm
      rw [splitS]
      refine sum_congr rfl fun S' h => ?_
      have eS := eS' S' h
      have p1 : S' ∩ inc F p = S' ∩ inc F' p := by rw [incp, inter_insert_of_notMem eS]
      have p2 : insert e S' ∩ inc F p ≠ T' := fun c => eT' (c ▸ mem_inter.2
        ⟨mem_insert_self _ _, by rw [incp]; exact mem_insert_self _ _⟩)
      rw [p1, if_neg p2, add_zero]
    have Pp1 : Pm F (gw F φ) p (insert e T') = A1 T' / (A0 T' + A1 T') * Pm F' (gw F' φ') p T' := by
      rw [← key A1 ∅ (fun S' => insert e S') A10 (fun T => le_add_of_nonneg_left (A00 T))
        fun S' h => (fac S' h).2.1]
      unfold Pm
      rw [splitS]
      refine sum_congr rfl fun S' h => ?_
      have eS := eS' S' h
      have p1 : S' ∩ inc F p ≠ insert e T' := fun c => by
        have : e ∈ S' ∩ inc F p := c.symm ▸ mem_insert_self _ _
        exact eS (mem_inter.1 this).1
      have p2 : insert e S' ∩ inc F p = insert e (S' ∩ inc F' p) := by
        rw [incp, ← insert_inter_distrib]
      have iff : insert e (S' ∩ inc F' p) = insert e T' ↔ S' ∩ inc F' p = T' := by
        refine ⟨fun c => ?_, fun c => by rw [c]⟩
        have a : e ∉ S' ∩ inc F' p := fun d => eS (mem_inter.1 d).1
        have := congrArg (fun s => s.erase e) c
        rwa [erase_insert a, erase_insert eT'] at this
      rw [if_neg p1, zero_add, p2]
      simp only [iff]
    have leaf1 : Pm F (gw F φ) l {e} = xm F (gw F φ) e := by
      unfold Pm xm
      refine sum_congr rfl fun U _ => ?_
      rw [incl]
      by_cases c : e ∈ U
      · rw [inter_singleton_of_mem c, if_pos rfl, if_pos c]
      · rw [inter_singleton_of_notMem c, if_neg (singleton_ne_empty e).symm, if_neg c]
    have leaf0 : Pm F (gw F φ) l ∅ = 1 - xm F (gw F φ) e := by
      rw [eq_sub_iff_add_eq, ← tot]
      unfold Pm xm
      rw [← sum_add_distrib]
      refine sum_congr rfl fun U _ => ?_
      rw [incl]
      by_cases c : e ∈ U
      · rw [inter_singleton_of_mem c, if_neg (singleton_ne_empty e), if_pos c, zero_add]
      · rw [inter_singleton_of_notMem c, if_pos rfl, if_neg c, add_zero]
    have leafv : Pm F (gw F φ) l (S ∩ inc F l) = edgeP (xm F (gw F φ)) e (e ∈ S) := by
      unfold edgeP
      rw [incl]
      by_cases c : e ∈ S
      · rw [inter_singleton_of_mem c, if_pos c, leaf1]
      · rw [inter_singleton_of_notMem c, if_neg c, leaf0]
    set S' := S.erase e with hS'e
    have S'F : S' ⊆ F' := erase_subset_erase e hS
    have T'' : S' ∩ inc F' p = T' := by
      rw [hT']
      ext f
      simp only [mem_inter, hS'e, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun c => eout p (c ▸ h.2), h.1⟩, h.2⟩⟩
    have nonneg : ∀ U, 0 ≤ gw F φ U := fun U => gw_nonneg φ0 U
    have zeroS : edgeP (xm F (gw F φ)) e (e ∈ S) = 0 → gw F φ S = 0 := by
      intro z
      rw [← leafv] at z
      unfold Pm at z
      have := (sum_eq_zero_iff_of_nonneg fun U _ => by
        split_ifs
        exacts [nonneg U, le_rfl]).1 z S (mem_powerset.2 hS)
      rwa [if_pos rfl] at this
    rcases eq_or_ne (edgeP (xm F (gw F φ)) e (e ∈ S)) 0 with z | z
    · unfold fweight
      rw [prod_eq_zero (f := fun f => edgeP (xm F (gw F φ)) f (f ∈ S)) eF z, div_zero, zeroS z]
    have den : ∏ f ∈ F, edgeP (xm F (gw F φ)) f (f ∈ S) =
        edgeP (xm F (gw F φ)) e (e ∈ S) * ∏ f ∈ F', edgeP (xm F' (gw F' φ')) f (f ∈ S') := by
      rw [← mul_prod_erase F (fun f => edgeP (xm F (gw F φ)) f (f ∈ S)) eF, ← hF']
      congr 1
      refine prod_congr rfl fun f hf => ?_
      have fe : f ≠ e := (mem_erase.1 hf).1
      unfold edgeP
      rw [xmF f hf]
      exact if_congr (by rw [hS'e, mem_erase]; exact ⟨fun h => ⟨fe, h⟩, fun h => h.2⟩) rfl rfl
    have rest : ∏ v ∈ (univ.erase p).erase l, Pm F (gw F φ) v (S ∩ inc F v) =
        ∏ v ∈ (univ.erase p).erase l, Pm F' (gw F' φ') v (S' ∩ inc F' v) := by
      refine prod_congr rfl fun v hv => ?_
      obtain ⟨vl, hv⟩ := mem_erase.1 hv
      have vp := (mem_erase.1 hv).1
      obtain ⟨o1, o2⟩ := other v vl vp
      have : S ∩ inc F v = S' ∩ inc F' v := by
        rw [← o1]
        ext f
        simp only [mem_inter, hS'e, mem_erase]
        exact ⟨fun h => ⟨⟨fun c => o2 (c ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      rw [this, Po v vl vp]
    set c : ℝ := (if e ∈ S then A1 T' else A0 T') / (A0 T' + A1 T') with hc
    have pv : Pm F (gw F φ) p (S ∩ inc F p) = c * Pm F' (gw F' φ') p T' := by
      by_cases h : e ∈ S
      · have : S ∩ inc F p = insert e T' := by
          rw [incp, inter_insert_of_mem h]
        rw [this, Pp1, hc, if_pos h]
      · have : S ∩ inc F p = T' := by rw [incp, inter_insert_of_notMem h]
        rw [this, Pp0, hc, if_neg h]
    have muS : gw F φ S = c * gw F' φ' S' := by
      by_cases h : e ∈ S
      · have : insert e S' = S := insert_erase h
        have b := (fac S' S'F).2.1
        rw [this, T''] at b
        rw [b, hc, if_pos h]
        have := cond S' S'F A1 A10 (fun T => le_add_of_nonneg_left (A00 T))
        rwa [T''] at this
      · have : S' = S := erase_eq_of_notMem h
        have a := (fac S' S'F).1
        rw [T''] at a
        have := cond S' S'F A0 A00 (fun T => le_add_of_nonneg_right (A10 T))
        rw [T''] at this
        conv_lhs => rw [← ‹S' = S›]
        rw [a, this, hc, if_neg h]
    have prodP : ∏ v, Pm F (gw F φ) v (S ∩ inc F v) =
        edgeP (xm F (gw F φ)) e (e ∈ S) * (c * ∏ v, Pm F' (gw F' φ') v (S' ∩ inc F' v)) := by
      rw [splitv fun v => Pm F (gw F φ) v (S ∩ inc F v),
        splitv fun v => Pm F' (gw F' φ') v (S' ∩ inc F' v)]
      rw [pv, leafv, rest, T'', incl', inter_empty, Pl']
      ring
    unfold fweight
    rw [den, prodP, mul_div_mul_left _ _ z, mul_div_assoc]
    change c * fweight F' (xm F' (gw F' φ')) (Pm F' (gw F' φ')) S' = gw F φ S
    rw [IH S' S'F, muS]

end Combined.Draw
