module

public import RuskeySavage.Crossing.FirstRounding

@[expose] public section

/-!
# The crossing proposition: the last doubling, with the removal of the chords (sixth call)

A chord of `S` is a horizontal pair carrying weight whose two ends are active in `P + D(S)` and lie in the
same component. The chords are removed (the spectral gap comes from the marks), then the last doubling
changes the vertical weights and, together, the chords: a chord is restored with double weight when its
vertical is not taken.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage Ctx

variable {n : ℕ} {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

/-- The chords of `S`. -/
structure Chord (s : Fin n) (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (S : Finset (V n))
    (x y : V n) : Prop where
  ne : x ≠ y
  left : deg (QS s P S) x ≤ 1
  right : deg (QS s P S) y ≤ 1
  reach : Reach (QS s P S) x y
  weight : hz s Z s(x, y) ≠ 0

lemma Chord.symm {S : Finset (V n)} {x y : V n} (h : Chord s P Z S x y) : Chord s P Z S y x :=
  ⟨h.ne.symm, h.right, h.left, h.reach.symm', by rw [Sym2.eq_swap]; exact h.weight⟩

namespace Ctx

variable (c : Ctx a B M F P Z s)

include c

lemma Z_of_hz {x y : V n} (h : hz s Z s(x, y) ≠ 0) : Z s(x, y) ≠ 0 := fun h' =>
  h (by unfold hz; rw [h']; split_ifs <;> rfl)

/-- A horizontal weight joins two positions of one region, of opposite parities. -/
lemma horiz {x y : V n} (h : hz s Z s(x, y) ≠ 0) : x s = y s ∧ sgn x = -sgn y := by
  have hadj := (mem_freeE.1 (c.free_of_Z (c.Z_of_hz h))).1
  refine ⟨?_, sgn_adj hadj⟩
  obtain ⟨i, hi⟩ := adj_iff_flip.1 hadj
  have hi' : y = fl i x := hi
  have his : i ≠ s := fun e => h (by
    unfold hz
    rw [if_pos (by rw [hi', e, isDir_mk_iff])])
  rw [hi', show fl i x s = x s from by
    unfold fl RuskeySavage.flip; rw [Function.update_of_ne his.symm]]

lemma chord_unique {S : Finset (V n)} (h : Adm P Z s S) {x y y' : V n} (h1 : Chord s P Z S x y)
    (h2 : Chord s P Z S x y') : y = y' :=
  c.ends_unique (c.QS_forest h) h1.left h1.right h2.right h1.reach h2.reach h1.ne.symm h2.ne.symm

lemma chord_owner {S : Finset (V n)} (h : Adm P Z s S) {x y : V n} (h1 : Chord s P Z S x y) :
    ∃ u ∈ S, Att P s x u ∧ Att P s y u :=
  (c.reachQ h h1.reach).resolve_left (c.notReach_of_Z (c.Z_of_hz h1.weight))

/-- The attachments of the two ends of a chord agree. -/
lemma chord_att {S : Finset (V n)} (h : Adm P Z s S) {x y u : V n} (h1 : Chord s P Z S x y)
    (hu : u ∈ S) (hx : Att P s x u) : Att P s y u := by
  obtain ⟨u0, hu0, hx0, hy0⟩ := c.chord_owner h h1
  have := h.free u hu u0 hu0 x hx hx0
  rcases base_eq this.symm with rfl | rfl
  · exact hy0
  · exact (att_fl _ _ _ _).2 hy0

/-- A chord never joins two marked positions. -/
lemma chord_not_marked {S : Finset (V n)} (h : Adm P Z s S) {x y : V n} (h1 : Chord s P Z S x y)
    (hx : x ∈ marked M F) (hy : y ∈ marked M F) : False := by
  -- the end of the vertical reached by a marked position is on its side
  have key : ∀ x ∈ marked M F, ∀ u, vp Z s u ≠ 0 → Reach P x u → u s = x s := by
    intro x hx u hu hr
    rcases block_marked c.hM hx (c.hS.block _ _ hr) with h2 | h2
    · rw [h2]
    have hadj : (Q n).Adj x u := c.hE _ h2
    obtain ⟨i, hi⟩ := adj_iff_flip.1 hadj
    have hi' : u = fl i x := hi
    have his : i ≠ s := by
      intro e
      have h3 := mem_freeE.1 (c.free_of_Z hu)
      refine h3.2 ?_
      rw [hi', e, fl_fl', Sym2.eq_swap, ← e, ← hi']
      exact h2
    rw [hi']; unfold fl RuskeySavage.flip; rw [Function.update_of_ne his.symm]
  obtain ⟨u, hu, hxu, hyu⟩ := c.chord_owner h h1
  have hnr := c.notReach_of_Z (c.Z_of_hz h1.weight)
  have hs := (c.horiz h1.weight).1
  have hu' := h.cand u hu
  have hu'' : vp Z s (fl s u) ≠ 0 := by rwa [vp_fl]
  have hfl : (fl s u) s = !u s := fl_at s u
  have hb : ∀ b : Bool, b ≠ !b := by decide
  rcases hxu with hxu | hxu <;> rcases hyu with hyu | hyu
  · exact hnr (hxu.trans' hyu.symm')
  · have h2 := key x hx u hu' hxu
    have h3 := key y hy _ hu'' hyu
    rw [hfl, h2, hs] at h3
    exact hb _ h3.symm
  · have h2 := key x hx _ hu'' hxu
    have h3 := key y hy u hu' hyu
    rw [hfl, h3, ← hs] at h2
    exact hb _ h2.symm
  · exact hnr (hxu.trans' hyu.symm')

end Ctx

/-- The conclusion of the last doubling: vertical weights `vw h m`, horizontal weight `Y`. -/
structure Last (s : Fin n) (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (h : ℝ) (m : V n → ℕ)
    (Y : Sym2 (V n) → ℝ) (e θ : ℝ) : Prop where
  le : ∀ x, m x ≤ 1
  sym : ∀ x, m (fl s x) = m x
  adm : Ctx.Adm P Z s (univ.filter fun x => m x ≠ 0)
  weight : IsWeight (cubeHor (some s)) Y
  deg : ∀ x, wdeg Y x = bet P x - vw h m x
  trans : ∀ u v, Y s(u, v) ≤ (n : ℝ) ^ (-e) * wdeg Y u
  supp : ∀ d, Y d ≠ 0 → hz s Z d ≠ 0
  chord : ∀ x y, Chord s P Z (univ.filter fun x => m x ≠ 0) x y → Y s(x, y) = 0
  low : ∀ x y, hz s Z s(x, y) ≠ 0 → ¬ Chord s P Z (univ.filter fun x => m x ≠ 0) x y →
    θ * hz s Z s(x, y) ≤ Y s(x, y)

theorem chord_call (c : Ctx a B M F P Z s) {e e1 e2 Bg C₀ cm : ℝ} {n₁ : ℕ} {K : ℝ}
    {Kc : Finset (V n × Fin n)}
    (hcall : ∀ n ≥ n₁, ∀ h : ℝ, 0 < h → h ≤ 1 / (2 * K) → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp e1 Bg 3 2 h o act W Pr I z →
      ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), IsWeight (cubeHor o) W' ∧
        (∀ d, W' d = 0 ↔ W d = 0) ∧ (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧
        (∀ d, |W' d - W d| ≤ K * h * W d) ∧
        (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-e1) * wdeg W' u) ∧
        ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
          HasGap (restrictTo W' (region o j)) (c / 3))
    (hn : n₁ ≤ n) (hn40 : 40 ≤ n) (hcm : 0 < cm) (hMk : Marks cm M (some s) (marked M F) Kc)
    (hC₀ : 0 ≤ C₀) (hC₀n : (n : ℝ) ^ (-C₀) ≤ cm * (n : ℝ) ^ (-(1 / 5) : ℝ))
    (h3 : 3 ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ))
    {h : ℝ} (h0 : 0 < h) (h16 : h ≤ 1 / 16) (hK : h ≤ 1 / (2 * K)) (hKh : K * h ≤ 1 / 2)
    {m : V n → ℕ} (hm1 : ∀ x, m x ≤ 1) (hmsym : ∀ x, m (fl s x) = m x)
    (hadm : Ctx.Adm P Z s (univ.filter fun x => m x ≠ 0))
    {W : Sym2 (V n) → ℝ} {gp θ : ℝ} (hSt : Stage P Z s (vw h m) W e gp θ) (hθ : 0 ≤ θ)
    (hfl : (n : ℝ) ^ (-C₀) ≤ θ * (n : ℝ) ^ (-B)) (hev : Even (scount s m))
    (hgp : (n : ℝ) ^ (-Bg) ≤ (n : ℝ) ^ (-(2 * C₀ + 7)) / 4)
    (hsmall : 2 * (n : ℝ) ^ (-e) ≤ h) (hhalf : (n : ℝ) ^ (-e) ≤ 1 / 2)
    (he1 : 2 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-e1))
    (he2 : 3 * (n : ℝ) ^ (-e1) + 8 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-e2)) :
    ∃ (m' : V n → ℕ) (Y : Sym2 (V n) → ℝ), Last s P Z (2 * h) m' Y e2 (θ / 2) := by
  classical
  set S := univ.filter fun x => m x ≠ 0 with hS
  have hSmem : ∀ x, x ∈ S ↔ m x ≠ 0 := fun x => by simp [hS]
  set U := marked M F with hU
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hW := hSt.weight
  have hne0 : 0 ≤ (n : ℝ) ^ (-e) := Real.rpow_nonneg hn0.le _
  have hQP : ∀ x, deg (QS s P S) x ≤ 1 → deg P x ≤ 1 := fun x hx => by
    rw [c.deg_QS hadm] at hx; omega
  -- the chords are removed
  set X : Sym2 (V n) → ℝ := fun d => if ∃ x y, d = s(x, y) ∧ Chord s P Z S x y then 0 else W d
    with hX
  have hXmk : ∀ x y, X s(x, y) = if Chord s P Z S x y then 0 else W s(x, y) := by
    intro x y
    have : (∃ x' y', s(x, y) = s(x', y') ∧ Chord s P Z S x' y') ↔ Chord s P Z S x y := by
      constructor
      · rintro ⟨x', y', he, hc⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact hc.symm
      · exact fun hc => ⟨x, y, rfl, hc⟩
    simp only [hX]
    exact if_congr this rfl rfl
  have hXle : ∀ d, X d ≤ W d := fun d => by
    simp only [hX]; split_ifs <;> [exact hW.nonneg _; exact le_rfl]
  have hXnn : ∀ d, 0 ≤ X d := fun d => by
    simp only [hX]; split_ifs <;> [exact le_rfl; exact hW.nonneg _]
  have hXw : IsWeight (cubeHor (some s)) X :=
    ⟨hXnn, fun d hd => le_antisymm ((hXle d).trans (hW.off d hd).le) (hXnn d)⟩
  set cx : V n → ℝ := fun x => ∑ y, if Chord s P Z S x y then W s(x, y) else 0 with hcx
  have hXdeg : ∀ x, wdeg X x = wdeg W x - cx x := by
    intro x
    unfold wdeg
    simp only [hcx]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hXmk]; split_ifs <;> ring
  have hcxnn : ∀ x, 0 ≤ cx x := fun x => sum_nonneg fun y _ => by
    split_ifs <;> [exact hW.nonneg _; exact le_rfl]
  -- at most one chord at each position
  have hcx1 : ∀ x y, Chord s P Z S x y → cx x = W s(x, y) := by
    intro x y hxy
    simp only [hcx]
    rw [sum_eq_single y, if_pos hxy]
    · intro y' _ hy'
      exact if_neg fun h' => hy' (c.chord_unique hadm h' hxy)
    · exact fun h => absurd (mem_univ _) h
  have hcx0 : ∀ x, (¬ ∃ y, Chord s P Z S x y) → cx x = 0 := fun x hx =>
    sum_eq_zero fun y _ => if_neg fun h => hx ⟨y, h⟩
  have hcxle : ∀ x, cx x ≤ (n : ℝ) ^ (-e) * wdeg W x := fun x => by
    by_cases hx : ∃ y, Chord s P Z S x y
    · obtain ⟨y, hy⟩ := hx
      rw [hcx1 x y hy]; exact hSt.trans x y
    · rw [hcx0 x hx]; exact mul_nonneg hne0 (hW.wdeg_nonneg _)
  have hvw : ∀ x, 0 ≤ vw h m x ∧ vw h m x ≤ h := fun x => by
    have h1 : (m x : ℝ) ≤ 1 := by exact_mod_cast hm1 x
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    exact ⟨mul_nonneg h0.le (Nat.cast_nonneg _), by unfold vw; linarith⟩
  have hdeg2 : ∀ x, wdeg W x ≤ 2 := fun x => by
    rw [hSt.deg]
    have := bet_le P x
    have := (hvw x).1
    linarith
  have hcxh : ∀ x, cx x ≤ h := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (hdeg2 x) hne0
    have h2 := hcxle x
    linarith
  -- gap after the removal
  have hXgap : ∀ j, HasGap (restrictTo X (region (some s) j)) ((n : ℝ) ^ (-(2 * C₀ + 7)) / 4) := by
    intro j
    have hex : ∀ {T : Finset (Fin n)} (bad : Fin n → Prop) [DecidablePred bad],
        cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ T.card → (T.filter bad).card ≤ 2 → ∃ i ∈ T, ¬ bad i := by
      intro T bad _ h1 h2
      have h3' : (3 : ℝ) ≤ T.card := h3.trans h1
      have h4 : 3 ≤ T.card := by exact_mod_cast h3'
      by_contra hn'
      push Not at hn'
      rw [filter_true_of_mem hn'] at h2
      omega
    have hch1 : ∀ x (T : Finset (Fin n)) (f : Fin n → V n), Function.Injective f →
        (T.filter fun i => Chord s P Z S x (f i)).card ≤ 1 := by
      intro x T f hf
      refine card_le_one.2 fun i hi k hk => hf ?_
      exact c.chord_unique hadm (mem_filter.1 hi).2 (mem_filter.1 hk).2
    have hinj : ∀ x : V n, Function.Injective fun i => fl i x := fun x i k h => flip_inj_left h
    have hlowW : ∀ u y, s(u, y) ∈ freeE M → IsDir s s(u, y) = False → deg P u ≤ 1 → y ∈ U →
        (n : ℝ) ^ (-C₀) ≤ W s(u, y) := by
      intro u y he hd hu hy
      have h1 := c.floor_marked he hu hy
      have h2 := hSt.low s(u, y)
      have h4 : hz s Z s(u, y) = Z s(u, y) := by unfold hz; rw [if_neg (by rw [hd]; exact id)]
      rw [h4] at h2
      exact hfl.trans ((mul_le_mul_of_nonneg_left h1 hθ).trans h2)
    have hndir : ∀ (u : V n) (i : Fin n), i ∈ hdirs (some s) → IsDir s s(u, fl i u) = False := by
      intro u i hi
      have his : s ≠ i := fun h => (mem_filter.1 hi).2 (by rw [h])
      exact eq_false fun h => his (isDir_mk_iff.1 h)
    refine gap_of_excluded (by omega) c.hM hC₀ hXnn (act := act P) (prot := U)
      (ex := fun x y => Chord s P Z S x y)
      (fun u v h' => hSt.act_of_ne c (fun h'' => h' (le_antisymm ((hXle _).trans h''.le) (hXnn _))))
      (fun y hy => mem_act.2 (c.hS.active_marked c.hM hy).deg_le_one)
      (fun u i hu hd hy hex' => by
        rw [hXmk, if_neg hex']
        exact hlowW u _ hd.2.1 (hndir u i hd.1) (mem_act.1 hu) hy)
      (fun u hu v hv he => by
        rw [hXmk, if_neg fun hc => c.chord_not_marked hadm hc hu hv]
        obtain ⟨he1', he2'⟩ := mem_filter.1 he
        exact hlowW u v he1' (eq_false (he2' s rfl)) (c.hS.active_marked c.hM hu).deg_le_one hv)
      (fun x => by
        rw [hXdeg]
        have := hdeg2 x
        have := hcxnn x
        linarith) j
      (fun x => by
        have h1 := hch1 x ((list1 M (some s) x).filter fun i => fl i x ∈ U) _ (hinj x)
        obtain ⟨i, hi, hni⟩ := hex (fun i => Chord s P Z S x (fl i x)) (hMk.l1 x) (by omega)
        obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        exact ⟨i, hi1, hi2, hni⟩)
      (fun x i hg => by
        set T := (list2 M (some s) i x).filter fun k => fl k x ∈ U ∧ fl i (fl k x) ∈ U with hT
        have h1 := hch1 x T _ (hinj x)
        have h2 := hch1 (fl i x) T _ (hinj (fl i x))
        obtain ⟨k, hk, hnk⟩ := hex
          (fun k => Chord s P Z S x (fl k x) ∨ Chord s P Z S (fl i x) (fl k (fl i x))) (hMk.l2 i x hg)
          (by
            rw [← hT, filter_or]
            exact (card_union_le _ _).trans (by omega))
        obtain ⟨hk1, hk2, hk3⟩ := mem_filter.1 hk
        push Not at hnk
        refine ⟨k, hk1, fun z hz' => ?_, hnk.1, hnk.2⟩
        simp only [line2, mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl
        exacts [hk2, hk3])
      (fun x i i' hne hi hi' => by
        obtain ⟨k, hk, -⟩ := hex (fun _ => False) (hMk.l3 x i i' hne hi hi') (by simp)
        obtain ⟨hk1, hk2, hk3, hk4⟩ := mem_filter.1 hk
        refine ⟨k, hk1, fun z hz' => ?_⟩
        simp only [line3, mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        exacts [hk2, hk3, hk4])
      (fun j' i hi => by
        calc (n : ℝ) ^ (-C₀) * regSize (some s)
            ≤ cm * (n : ℝ) ^ (-(1 / 5) : ℝ) * regSize (some s) :=
              mul_le_mul_of_nonneg_right hC₀n (Nat.cast_nonneg _)
          _ = cm * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ) := by ring
          _ ≤ _ := hMk.l4 j' i hi
          _ ≤ _ := by
              refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
              obtain ⟨g1, g2, g3⟩ := mem_filter.1 hx
              refine mem_filter.2 ⟨g1, fun z hz' => ?_⟩
              simp only [line4, mem_insert, mem_singleton] at hz'
              rcases hz' with rfl | rfl
              exacts [g2, g3])
  -- the coins
  have hm2 : ∀ x, m x ≤ 2 := fun x => (hm1 x).trans one_le_two
  obtain ⟨g, side, Kd, hd⟩ := halving isgn (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (ones s m) (fun x _ => isgn_or x) (ones_even hm2 hev) (fun _ _ _ _ _ _ h => h.elim)
  have hKd : Kd = ∅ := hd.kfree fun _ _ _ _ h => h
  set t : (coinP n).Outcome → V n → ℕ := fun ω x => take s m (ones s m) Kd g side ω x with ht
  have hmb : ∀ x, m (base s x) = m x := fun x => sym_base hmsym x
  have htv : ∀ ω x, t ω x =
      if m x = 1 ∧ cval ω (g (base s x)) = side (base s x) then 1 else 0 := by
    intro ω x
    simp only [ht, take]
    have h2 : m x ≠ 2 := by have := hm1 x; omega
    have h1 : base s x ∈ ones s m ↔ m x = 1 := by
      rw [mem_ones, hmb]
      exact ⟨fun h => h.2, fun h => ⟨base_at s x, h⟩⟩
    rw [if_neg h2]
    exact if_congr (by rw [h1, hKd]; simp) rfl rfl
  have htsym : ∀ ω x, t ω (fl s x) = t ω x := fun ω x => by rw [htv, htv, base_fl, hmsym]
  have htm : ∀ ω x, t ω x ≠ 0 → m x ≠ 0 := by
    intro ω x h'
    rw [htv] at h'
    split_ifs at h' with h1
    · omega
    · exact absurd rfl h'
  set tt : (coinP n).Outcome → V n → ℝ := fun ω x =>
    if ∃ u ∈ S, Att P s x u ∧ t ω u ≠ 0 then 1 else -1 with htt
  have htt1 : ∀ ω x, tt ω x = 1 ∨ tt ω x = -1 := fun ω x => by
    simp only [htt]; split_ifs <;> simp
  have httabs : ∀ ω x, |tt ω x| = 1 := fun ω x => by
    rcases htt1 ω x with h | h <;> rw [h] <;> simp
  -- at a chord, `tt` is the coin of the owner
  have htteq : ∀ ω x u, u ∈ S → Att P s x u →
      (∀ u' ∈ S, Att P s x u' → base s u' = base s u) →
      tt ω x = if cval ω (g (base s u)) = side (base s u) then 1 else -1 := by
    intro ω x u hu hx huniq
    have hmu : m u = 1 := by have := (hSmem u).1 hu; have := hm1 u; omega
    have : (∃ u' ∈ S, Att P s x u' ∧ t ω u' ≠ 0) ↔ cval ω (g (base s u)) = side (base s u) := by
      constructor
      · rintro ⟨u', hu', hx', h'⟩
        have h1 : t ω u' = t ω u := by
          rcases base_eq (huniq u' hu' hx').symm with rfl | rfl
          · rfl
          · exact htsym ω u
        rw [h1, htv] at h'
        split_ifs at h' with h2
        · exact h2.2
        · exact absurd rfl h'
      · intro h'
        exact ⟨u, hu, hx, by rw [htv, if_pos ⟨hmu, h'⟩]; exact one_ne_zero⟩
    simp only [htt]
    exact if_congr this rfl rfl
  have howner : ∀ x, (∃ y, Chord s P Z S x y) → ∃ u ∈ S, Att P s x u ∧
      ∀ u' ∈ S, Att P s x u' → base s u' = base s u := by
    rintro x ⟨y, hy⟩
    obtain ⟨u, hu, hx, -⟩ := c.chord_owner hadm hy
    exact ⟨u, hu, hx, fun u' hu' hx' => hadm.free u' hu' u hu x hx' hx⟩
  set z : V n → (coinP n).Outcome → ℝ := fun x ω => vw h m x - vw (2 * h) (t ω) x + cx x * tt ω x
    with hz'
  have hz0 : ∀ x ∉ act P, ∀ ω, z x ω = 0 := by
    intro x hx ω
    have h1 : m x = 0 := by
      by_contra h'
      exact hx (cand_act c (hadm.cand x ((hSmem x).2 h')))
    have h2 : t ω x = 0 := by
      by_contra h'; exact htm ω x h' h1
    have h4 : cx x = 0 := hcx0 x fun ⟨y, hy⟩ => hx (mem_act.2 (hQP x hy.left))
    simp [hz', vw, h1, h2, h4]
  set Rd : V n → Finset (coinP n).ι := fun x =>
    (if base s x ∈ ones s m then {g (base s x)} else ∅) ∪
      if ∃ y, Chord s P Z S x y then (S.filter fun u => Att P s x u).image fun u => g (base s u)
      else ∅ with hRd
  have hcval : ∀ ω η : (coinP n).Outcome, ∀ i, ω i = η i → cval ω i = cval η i := fun _ _ _ h => h
  have htdep : ∀ x, ∀ ω η : (coinP n).Outcome,
      (m x = 1 → cval ω (g (base s x)) = cval η (g (base s x))) → t ω x = t η x := by
    intro x ω η h'
    rw [htv, htv]
    refine if_congr (and_congr_right fun h1 => ?_) rfl rfl
    rw [h' h1]
  have hzdep : ∀ x, (coinP n).DependsOn (z x) (Rd x) := by
    intro x ω η he
    have h1 : t ω x = t η x := by
      refine htdep x ω η fun hmx => hcval ω η _ (he _ (mem_union_left _ ?_))
      rw [if_pos (mem_ones.2 ⟨base_at s x, (hmb x).trans hmx⟩)]
      exact mem_singleton_self _
    have h2 : cx x * tt ω x = cx x * tt η x := by
      by_cases hx : ∃ y, Chord s P Z S x y
      · obtain ⟨u, hu, hxu, huniq⟩ := howner x hx
        rw [htteq ω x u hu hxu huniq, htteq η x u hu hxu huniq]
        have : cval ω (g (base s u)) = cval η (g (base s u)) := by
          refine hcval ω η _ (he _ (mem_union_right _ ?_))
          rw [if_pos hx]
          exact mem_image.2 ⟨u, mem_filter.2 ⟨hu, hxu⟩, rfl⟩
        rw [this]
      · rw [hcx0 x hx, zero_mul, zero_mul]
    simp only [hz', vw, h1, h2]
  have hpow : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h24 : (24 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [hpow]
    have h1 : (40 : ℝ) ≤ n := by exact_mod_cast hn40
    have h2 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hHyp : SmallHyp e1 Bg 3 2 h (some s) (act P) X (coinP n) Rd z := by
    refine
      { pos := coinP_pos, weight := hXw, active := fun u v hne => ?_, deg_low := fun v hv => ?_,
        deg_high := fun v _ => ?_, trans := fun u v => ?_, gap := fun j => ?_,
        reads := fun v _ => hzdep v, small := fun ω v _ => ?_, balance := fun ω j => ?_,
        read_card := fun v _ => ?_, read_mult := fun i => ?_, mean := ?_ }
    · have h1 : W s(u, v) ≠ 0 := fun h' => hne (le_antisymm ((hXle _).trans h'.le) (hXnn _))
      exact ⟨hSt.act_of_ne c h1, hSt.act_of_ne c (by rwa [Sym2.eq_swap])⟩
    · rw [hXdeg, hSt.deg]
      have := one_le_bet (mem_act.1 hv)
      have := (hvw v).2
      have := hcxh v
      linarith
    · rw [hXdeg]
      have := hdeg2 v
      have := hcxnn v
      linarith
    · have h1 : wdeg W u ≤ 2 * wdeg X u := by
        rw [hXdeg]
        have h2 := hcxle u
        have h3' := mul_le_mul_of_nonneg_right hhalf (hW.wdeg_nonneg u)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hne0
      have h3' := mul_le_mul_of_nonneg_right he1 (hXw.wdeg_nonneg u)
      have h4 := (hXle s(u, v)).trans (hSt.trans u v)
      linarith
    · exact (hXgap j).mono hgp (restrict_wdeg_nonneg hXnn _)
    · have h1 : |vw h m v - vw (2 * h) (t ω) v| ≤ h := by
        unfold vw
        rw [htv]
        have h2 := hm1 v
        have h3' : m v = 0 ∨ m v = 1 := by omega
        rw [abs_le]
        rcases h3' with h4 | h4
        · simp [h4, h0.le]
        · split_ifs <;> simp [h4] <;> (try constructor) <;> linarith
      have h2 : |cx v * tt ω v| ≤ h := by
        rw [abs_mul, httabs, mul_one, abs_of_nonneg (hcxnn v)]
        exact hcxh v
      simp only [hz']
      refine (abs_add_le _ _).trans ?_
      linarith
    · have h1 : ∑ v ∈ act P ∩ region (some s) j, sgn v * z v ω =
          ∑ v ∈ region (some s) j, sgn v * z v ω := by
        refine sum_subset inter_subset_right fun x hx hxn => ?_
        rw [hz0 x (fun h' => hxn (mem_inter.2 ⟨h', hx⟩)), mul_zero]
      have h2 : ∑ x ∈ region (some s) j, sgn x * (vw h m x - vw (2 * h) (t ω) x) = 0 := by
        refine sum_sgn_sym s (f := fun x => vw h m x - vw (2 * h) (t ω) x)
          (fun x => by simp only [vw, hmsym, htsym]) j ?_
        have h3' := congrArg (fun z : ℤ => (z : ℝ)) (take_balance hm2 rfl hd ω)
        push_cast at h3'
        have h4 : ∑ x ∈ region (some s) false, sgn x * vw (2 * h) (t ω) x =
            2 * h * (scount s (t ω) : ℝ) := sum_sgn_vw s (2 * h) (t ω)
        have h5 : 2 * (scount s (t ω) : ℝ) = (scount s m : ℝ) := by
          have h6 := congrArg (fun z : ℤ => (z : ℝ)) (take_balance hm2 rfl hd ω)
          push_cast at h6
          have e : (scount s (t ω) : ℝ) =
              ∑ x ∈ region (some s) false, (isgn x : ℝ) * (t ω x : ℝ) := by
            unfold scount isgn
            push_cast
            rfl
          rw [e]; exact h6
        simp only [mul_sub, sum_sub_distrib]
        rw [sum_sgn_vw, h4, ← h5]; ring
      have h3' : ∑ x ∈ region (some s) j, sgn x * (cx x * tt ω x) = 0 := by
        set f : V n → V n → ℝ := fun x y =>
          if Chord s P Z S x y then sgn x * (W s(x, y) * tt ω x) else 0 with hf
        have e1' : ∀ x ∈ region (some s) j, sgn x * (cx x * tt ω x) =
            ∑ y ∈ region (some s) j, f x y := by
          intro x hx
          have e2' : sgn x * (cx x * tt ω x) = ∑ y, f x y := by
            simp only [hcx, hf]
            rw [sum_mul, mul_sum]
            exact sum_congr rfl fun y _ => by split_ifs <;> ring
          rw [e2']
          refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
          refine if_neg fun hc => hy (mem_reg.2 ?_)
          rw [← (c.horiz hc.weight).1]
          exact mem_reg.1 hx
        have hanti : ∀ x y, f y x = -f x y := by
          intro x y
          by_cases hc : Chord s P Z S x y
          · have htxy : tt ω y = tt ω x := by
              simp only [htt]
              refine if_congr ⟨?_, ?_⟩ rfl rfl
              · rintro ⟨u, hu, ha, h'⟩
                exact ⟨u, hu, c.chord_att hadm hc.symm hu ha, h'⟩
              · rintro ⟨u, hu, ha, h'⟩
                exact ⟨u, hu, c.chord_att hadm hc hu ha, h'⟩
            simp only [hf, if_pos hc, if_pos hc.symm, htxy, (c.horiz hc.weight).2, Sym2.eq_swap (a := y)]
            ring
          · have hc' : ¬ Chord s P Z S y x := fun h' => hc h'.symm
            simp only [hf, if_neg hc, if_neg hc', neg_zero]
        rw [sum_congr rfl e1']
        have h4 : ∑ x ∈ region (some s) j, ∑ y ∈ region (some s) j, f x y =
            -∑ x ∈ region (some s) j, ∑ y ∈ region (some s) j, f x y := by
          conv_lhs => rw [sum_comm]
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun y _ => hanti x y
        linarith
      rw [h1]
      simp only [hz', mul_add, sum_add_distrib]
      rw [h2, h3', add_zero]
    · have h1 : (Rd v).card ≤ 2 := by
        simp only [hRd]
        refine (card_union_le _ _).trans ?_
        have h2 : (if base s v ∈ ones s m then ({g (base s v)} : Finset (V n)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h3' : (if ∃ y, Chord s P Z S v y then
            (S.filter fun u => Att P s v u).image fun u => g (base s u) else ∅).card ≤ 1 := by
          split_ifs with hx
          · obtain ⟨u, -, -, huniq⟩ := howner v hx
            refine card_le_one.2 fun i hi k hk => ?_
            obtain ⟨u1, h1', rfl⟩ := mem_image.1 hi
            obtain ⟨u2, h2', rfl⟩ := mem_image.1 hk
            obtain ⟨a1, a2⟩ := mem_filter.1 h1'
            obtain ⟨b1, b2⟩ := mem_filter.1 h2'
            rw [huniq u1 a1 a2, huniq u2 b1 b2]
          · simp
        omega
      have h2 : ((Rd v).card : ℝ) ≤ 2 := by exact_mod_cast h1
      linarith
    · set G := univ.filter fun x => base s x ∈ ones s m ∧ g (base s x) = i with hG
      set E : V n → Finset (V n) := fun u =>
        univ.filter fun x => deg (QS s P S) x ≤ 1 ∧ Reach (QS s P S) u x with hE
      have hGc : G.card ≤ 8 := card_group_pos hd.fib i
      have hEc : ∀ u, (E u).card ≤ 2 := by
        intro u
        have h1 := comp_rr_le (c.QS_forest hadm).1 (c.QS_forest hadm).2.1 u
        have h2 : (E u).card ≤ ∑ x ∈ E u, ForestPieces.rr (QS s P S) x := by
          rw [card_eq_sum_ones]
          refine sum_le_sum fun x hx => ?_
          have := (mem_filter.1 hx).2.1
          unfold ForestPieces.rr; omega
        refine h2.trans (le_trans (sum_le_sum_of_subset fun x hx => ?_) h1)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
      have hsub : ((act P).filter fun x => i ∈ Rd x) ⊆ G ∪ G.biUnion E := by
        intro x hx
        have h1 := (mem_filter.1 hx).2
        rcases mem_union.1 h1 with h2 | h2
        · split_ifs at h2 with h4
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, (mem_singleton.1 h2).symm⟩)
          · exact absurd h2 (notMem_empty _)
        · split_ifs at h2 with h4
          swap
          · exact absurd h2 (notMem_empty _)
          obtain ⟨u, hu, hgu⟩ := mem_image.1 h2
          obtain ⟨huS, hxu⟩ := mem_filter.1 hu
          have hmu : m u = 1 := by have := (hSmem u).1 huS; have := hm1 u; omega
          refine mem_union_right _ (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _,
            mem_ones.2 ⟨base_at s u, (hmb u).trans hmu⟩, hgu⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩)
          · obtain ⟨y, hy⟩ := h4
            exact hy.left
          · have hD : s(u, fl s u) ∈ QS s P S := mem_union_right _ (mem_DS.2 ⟨u, huS, rfl⟩)
            have hP : ∀ {p q}, Reach P p q → Reach (QS s P S) p q := fun h' =>
              Combined.Proofs.Pl.reach_mono subset_union_left h'
            rcases hxu with h5 | h5
            · exact (hP h5).symm'
            · exact (Components.reach_of_pair_mem hD).trans' (hP h5).symm'
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (G.biUnion E).card ≤ G.card * 2 :=
        card_biUnion_le.trans (by
          refine (sum_le_sum fun u _ => hEc u).trans ?_
          rw [sum_const, smul_eq_mul])
      have h4 : ((act P).filter fun x => i ∈ Rd x).card ≤ 24 := by omega
      have h5 : (((act P).filter fun x => i ∈ Rd x).card : ℝ) ≤ 24 := by exact_mod_cast h4
      exact h5.trans h24
    · have hmean : ∀ v, (coinP n).expect (z v) = 0 := by
        intro v
        have hlin : ∀ f g : (coinP n).Outcome → ℝ, ∀ p q r : ℝ,
            (coinP n).expect (fun ω => p - q * f ω + r * g ω) =
              p - q * (coinP n).expect f + r * (coinP n).expect g := by
          intro f g p q r
          unfold FinProd.expect
          have e : ∀ ω, (coinP n).weight ω * (p - q * f ω + r * g ω) =
              p * (coinP n).weight ω - q * ((coinP n).weight ω * f ω) +
                r * ((coinP n).weight ω * g ω) := fun ω => by ring
          rw [sum_congr rfl fun ω _ => e ω, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
            ← mul_sum, (coinP n).sum_weight, mul_one]
        have e1' : z v = fun ω => vw h m v - 2 * h * (t ω v : ℝ) + cx v * tt ω v := rfl
        rw [e1', hlin]
        have hE1 : vw h m v - 2 * h * (coinP n).expect (fun ω => (t ω v : ℝ)) = 0 := by
          have h2 := hm1 v
          have h3' : m v = 0 ∨ m v = 1 := by omega
          rcases h3' with h4 | h4
          · have : ∀ ω, (t ω v : ℝ) = 0 := fun ω => by rw [htv]; simp [h4]
            rw [(coinP n).expect_congr this, (coinP n).expect_const]
            simp [vw, h4]
          · have : ∀ ω, (t ω v : ℝ) =
                if cval ω (g (base s v)) = side (base s v) then 1 else 0 := fun ω => by
              rw [htv]; simp only [h4, true_and]; split_ifs <;> simp
            rw [(coinP n).expect_congr this, expect_coin]
            simp [vw, h4]
            ring
        have hE2 : cx v * (coinP n).expect (fun ω => tt ω v) = 0 := by
          by_cases hx : ∃ y, Chord s P Z S v y
          · obtain ⟨u, hu, hxu, huniq⟩ := howner v hx
            rw [(coinP n).expect_congr fun ω => htteq ω v u hu hxu huniq, expect_coin]
            simp
          · rw [hcx0 v hx, zero_mul]
        linarith
      have : Nat.card {v // v ∈ act P ∧ (coinP n).expect (z v) ≠ 0} = 0 := by
        rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun v => v.2.2 (hmean _)⟩
      rw [this, Nat.cast_zero]
      positivity
  obtain ⟨ω, W', hW', hsupp, hdeg, hclose, htr, -⟩ :=
    hcall n hn h h0 hK (some s) (act P) X (coinP n) Rd z hHyp
  set Y : Sym2 (V n) → ℝ := fun d =>
    W' d + if ∃ x y, d = s(x, y) ∧ Chord s P Z S x y ∧ tt ω x = -1 then 2 * W d else 0 with hY
  have httc : ∀ x y, Chord s P Z S x y → tt ω y = tt ω x := by
    intro x y hc
    simp only [htt]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨u, hu, ha, h'⟩
      exact ⟨u, hu, c.chord_att hadm hc.symm hu ha, h'⟩
    · rintro ⟨u, hu, ha, h'⟩
      exact ⟨u, hu, c.chord_att hadm hc hu ha, h'⟩
  have hYmk : ∀ x y, Y s(x, y) =
      W' s(x, y) + if Chord s P Z S x y ∧ tt ω x = -1 then 2 * W s(x, y) else 0 := by
    intro x y
    have : (∃ x' y', s(x, y) = s(x', y') ∧ Chord s P Z S x' y' ∧ tt ω x' = -1) ↔
        Chord s P Z S x y ∧ tt ω x = -1 := by
      constructor
      · rintro ⟨x', y', he, hc, ht'⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hc, ht'⟩
        · exact ⟨hc.symm, by rw [httc _ _ hc]; exact ht'⟩
      · exact fun h' => ⟨x, y, rfl, h'.1, h'.2⟩
    simp only [hY]
    rw [if_congr this rfl rfl]
  have hYnn : ∀ d, 0 ≤ Y d := fun d => by
    simp only [hY]
    refine add_nonneg (hW'.nonneg _) ?_
    split_ifs <;> [exact mul_nonneg two_pos.le (hW.nonneg _); exact le_rfl]
  have hYW : ∀ d, Y d ≠ 0 → W d ≠ 0 := by
    intro d hd' h'
    refine hd' ?_
    have h1 : X d = 0 := le_antisymm ((hXle d).trans h'.le) (hXnn d)
    simp only [hY, (hsupp d).2 h1, h', mul_zero, ite_self, add_zero]
  have hYdeg : ∀ x, wdeg Y x = bet P x - vw (2 * h) (t ω) x := by
    intro x
    have e1' : wdeg Y x = wdeg W' x + if tt ω x = -1 then 2 * cx x else 0 := by
      unfold wdeg
      rw [sum_congr rfl fun y _ => hYmk x y, sum_add_distrib]
      congr 1
      by_cases ht' : tt ω x = -1
      · rw [if_pos ht']
        simp only [hcx, ht', and_true]
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by split_ifs <;> ring
      · rw [if_neg ht']
        exact sum_eq_zero fun y _ => if_neg fun h' => ht' h'.2
    by_cases hx : x ∈ act P
    · rw [e1', hdeg x hx, hXdeg, hSt.deg]
      simp only [hz']
      rcases htt1 ω x with h' | h' <;> rw [h']
      · rw [if_neg (by norm_num : ¬ (1 : ℝ) = -1)]; ring
      · rw [if_pos rfl]; ring
    · have h1 : wdeg Y x = 0 := sum_eq_zero fun y _ => by
        by_contra h'
        exact hx (hSt.act_of_ne c (hYW _ h'))
      have h2 : deg P x = 2 := by
        have := c.hS.forest.2.1 x
        rw [mem_act] at hx; omega
      have h4 : t ω x = 0 := by
        by_contra h'
        exact hx (cand_act c (hadm.cand x ((hSmem x).2 (htm ω x h'))))
      rw [h1]; unfold bet vw; rw [h2, h4]; norm_num
  -- the new set of verticals
  set S' := univ.filter fun x => t ω x ≠ 0 with hS'
  have hS'mem : ∀ x, x ∈ S' ↔ t ω x ≠ 0 := fun x => by simp [hS']
  have hS'S : S' ⊆ S := fun x hx => (hSmem x).2 (htm ω x ((hS'mem x).1 hx))
  have hadm' : Ctx.Adm P Z s S' := hadm.mono hS'S fun x => by rw [hS'mem, hS'mem, htsym]
  have hchord' : ∀ x y, Chord s P Z S' x y → Chord s P Z S x y ∧ tt ω x = 1 := by
    intro x y hc
    obtain ⟨u, hu, hxu, -⟩ := c.chord_owner hadm' hc
    have hsame : ∀ w, deg (QS s P S') w ≤ 1 → Att P s w u → deg (QS s P S) w ≤ 1 := by
      intro w hw hwu
      rw [c.deg_QS hadm'] at hw
      rw [c.deg_QS hadm]
      by_cases hwS : w ∈ S
      · have h1 := hadm.free w hwS u (hS'S hu) w (Or.inl (Reachable.refl _)) hwu
        have h2 : w ∈ S' := by
          rcases base_eq h1.symm with rfl | rfl
          · exact hu
          · exact (hadm'.sym u).2 hu
        rw [if_pos h2] at hw
        rwa [if_pos hwS]
      · rw [if_neg hwS]
        split_ifs at hw <;> omega
    have hyu := c.chord_att hadm' hc hu hxu
    refine ⟨⟨hc.ne, hsame x hc.left hxu, hsame y hc.right hyu,
      Combined.Proofs.Pl.reach_mono (union_subset_union subset_rfl (image_subset_image hS'S)) hc.reach,
      hc.weight⟩, ?_⟩
    simp only [htt]
    exact if_pos ⟨u, hS'S hu, hxu, (hS'mem u).1 hu⟩
  refine ⟨t ω, Y, fun x => take_le _ _ _ _ _ _ _ _, htsym ω, hadm', ?_, hYdeg, fun u v => ?_,
    fun d hd' => fun h' => hYW d hd' ((hSt.supp d).2 h'), fun x y hc => ?_, fun x y hw hnc => ?_⟩
  · refine ⟨hYnn, fun d hd' => ?_⟩
    by_contra h'
    exact hYW d h' (hW.off d hd')
  · -- quotient
    by_cases h0' : Y s(u, v) = 0
    · rw [h0']
      exact mul_nonneg (Real.rpow_nonneg hn0.le _) (sum_nonneg fun _ _ => hYnn _)
    have huact := hSt.act_of_ne c (hYW _ h0')
    have hlow : 1 / 2 ≤ wdeg Y u := by
      rw [hYdeg]
      have h1 := one_le_bet (mem_act.1 huact)
      have h2 : (t ω u : ℝ) ≤ 1 := by exact_mod_cast take_le _ _ _ _ _ _ _ _
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * h by linarith)
      unfold vw; linarith
    have hW'Y : wdeg W' u ≤ wdeg Y u := sum_le_sum fun y _ => by
      simp only [hY]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> [exact mul_nonneg two_pos.le (hW.nonneg _); exact le_rfl]
    have h1 : W' s(u, v) ≤ 3 * (n : ℝ) ^ (-e1) * wdeg Y u :=
      (htr u v).trans (mul_le_mul_of_nonneg_left hW'Y
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hn0.le _)))
    have h2 : (if ∃ x y, s(u, v) = s(x, y) ∧ Chord s P Z S x y ∧ tt ω x = -1
        then 2 * W s(u, v) else 0) ≤ 8 * (n : ℝ) ^ (-e) * wdeg Y u := by
      have h4 : W s(u, v) ≤ (n : ℝ) ^ (-e) * 2 :=
        (hSt.trans u v).trans (mul_le_mul_of_nonneg_left (hdeg2 u) hne0)
      have h5 := mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hne0)
      split_ifs
      · linarith
      · exact mul_nonneg (mul_nonneg (by norm_num) hne0) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right he2 (show 0 ≤ wdeg Y u by linarith)
    calc Y s(u, v) ≤ 3 * (n : ℝ) ^ (-e1) * wdeg Y u + 8 * (n : ℝ) ^ (-e) * wdeg Y u := by
          simp only [hY]; exact add_le_add h1 h2
      _ = (3 * (n : ℝ) ^ (-e1) + 8 * (n : ℝ) ^ (-e)) * wdeg Y u := by ring
      _ ≤ _ := h4
  · obtain ⟨hcS, htt'⟩ := hchord' x y hc
    have h1 : X s(x, y) = 0 := by rw [hXmk, if_pos hcS]
    rw [hYmk, (hsupp _).2 h1, if_neg (fun h' => by rw [htt'] at h'; norm_num at h'), add_zero]
  · have h1 := hSt.low s(x, y)
    have hnn : 0 ≤ hz s Z s(x, y) := c.hz_weight.nonneg _
    rw [hYmk]
    by_cases hcS : Chord s P Z S x y
    · rcases htt1 ω x with h' | h'
      · -- a chord of `S` whose vertical is taken is a chord of the new set
        exfalso
        refine hnc ?_
        have h2 : ∃ u ∈ S, Att P s x u ∧ t ω u ≠ 0 := by
          by_contra h4
          simp only [htt, if_neg h4] at h'
          norm_num at h'
        obtain ⟨u, hu, hxu, htu⟩ := h2
        have hu' : u ∈ S' := (hS'mem u).2 htu
        have hyu := c.chord_att hadm hcS hu hxu
        have hsame : ∀ w, deg (QS s P S) w ≤ 1 → deg (QS s P S') w ≤ 1 := by
          intro w hw
          rw [c.deg_QS hadm] at hw
          rw [c.deg_QS hadm']
          have : (if w ∈ S' then 1 else 0) ≤ if w ∈ S then 1 else 0 := by
            split_ifs with h5 h6 <;> first | omega | exact absurd (hS'S h5) h6
          omega
        have hQ : ∀ w, Att P s w u → Reach (QS s P S') u w := by
          intro w hw
          have hD : s(u, fl s u) ∈ QS s P S' := mem_union_right _ (mem_DS.2 ⟨u, hu', rfl⟩)
          have hP : ∀ {p q}, Reach P p q → Reach (QS s P S') p q := fun h' =>
            Combined.Proofs.Pl.reach_mono subset_union_left h'
          rcases hw with h5 | h5
          · exact (hP h5).symm'
          · exact (Components.reach_of_pair_mem hD).trans' (hP h5).symm'
        exact ⟨hcS.ne, hsame x hcS.left, hsame y hcS.right, (hQ x hxu).symm'.trans' (hQ y hyu),
          hcS.weight⟩
      · rw [if_pos ⟨hcS, h'⟩]
        have h2 := hW'.nonneg s(x, y)
        have h4 := mul_nonneg hθ hnn
        linarith
    · rw [if_neg (fun h' => hcS h'.1), add_zero]
      have h2 : X s(x, y) = W s(x, y) := by rw [hXmk, if_neg hcS]
      have h4 := (abs_le.1 (hclose s(x, y))).1
      have h5 := mul_le_mul_of_nonneg_right hKh (hXnn s(x, y))
      rw [h2] at h4 h5
      linarith

end Combined.Proofs.Cr
