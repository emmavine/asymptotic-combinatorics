module

public import RuskeySavage.Selection.Positions
public import RuskeySavage.Selection.StatesAlongWords
public import RuskeySavage.Selection.WatchingGraph

@[expose] public section

/-!
# The forbidden pairs and (T4)

`Gm S M` forbids an early letter of the even word of a lower level together with an early letter of the odd word
of a higher level when

* they announce the two ends of a prescribed edge of `M` (two special ends), or
* they announce two holes through which a same cycle passes, in the graph made of `M`, the two proposed
  contacts of each, those of the holes already announced in the strict start of the two words, and the whole
  selection of the levels strictly between.

`cycles_of` is (T4) for the resulting law. The statement about watched vertices (the watching lemma) is in
`RuskeySavage/Selection/Watching.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-! ## The forbidden pairs -/

section Def

variable (S : Setup (V n ⊕ V n)) (M)

/-- The state of the even word of level `r` after the letter `h` at its position `t`. -/
noncomputable def stE (ω : Fin S.N → Letter (V n ⊕ V n)) (r : Fin S.R) (t : ℕ) (h : Letter (V n ⊕ V n)) :
    RS (V n ⊕ V n) := ru S.m t (cst (ru S.m) RS.init (S.words ω r).2 t) h

noncomputable def stO (ω : Fin S.N → Letter (V n ⊕ V n)) (r : Fin S.R) (t : ℕ) (g : Letter (V n ⊕ V n)) :
    RS (V n ⊕ V n) := ru S.m t (cst (ru S.m) RS.init (S.words ω r).1 t) g

/-- The contacts of the holes already announced in the state `σ`. -/
noncomputable def conE (σ : RS (V n ⊕ V n)) : Finset (Sym2 (V n)) :=
  univ.filter fun e => (∃ j, σ.s.pres j = some true ∧ S.F.pe j = Sym2.map Sum.inl e) ∧
    ∃ a ∈ e, a ∈ holes M ∧ Sum.inl a ∈ σ.early ∪ σ.late

/-- The selection of the levels strictly between `r` and `r'`. -/
noncomputable def midE (ω : Fin S.N → Letter (V n ⊕ V n)) (r r' : Fin S.R) : Finset (Sym2 (V n)) :=
  univ.filter fun e => ∃ ρ, r < ρ ∧ ρ < r' ∧ ∃ j ∈ S.sl (S.words ω ρ).1,
    S.lv j = ρ ∧ S.F.par j ≠ none ∧ S.F.pe j = Sym2.map Sum.inl e

/-- A cycle of `K` through `a` and `b`. -/
def CycleThrough (K : Finset (Sym2 (V n))) (a b : V n) : Prop :=
  ∃ u, ∃ p : (edgeGraph K).Walk u u, p.IsCycle ∧ a ∈ p.support ∧ b ∈ p.support

/-- The test graph. -/
noncomputable def testK (ω : Fin S.N → Letter (V n ⊕ V n)) (r : Fin S.R) (t : ℕ) (r' : Fin S.R) (t' : ℕ)
    (h g : Letter (V n ⊕ V n)) : Finset (Sym2 (V n)) :=
  M ∪ conE M S (stE S ω r t h) ∪ conE M S (stO S ω r' t' g) ∪ midE S ω r r'

def Bad (ω : Fin S.N → Letter (V n ⊕ V n)) (r : Fin S.R) (t : ℕ) (r' : Fin S.R) (t' : ℕ)
    (h g : Letter (V n ⊕ V n)) : Prop :=
  ∃ z₁ z₂, annOf h = some z₁ ∧ annOf g = some z₂ ∧
    ((∃ a b, z₁ = .inl a ∧ z₂ = .inl b ∧ s(a, b) ∈ M) ∨
      (∃ a ∈ holes M, ∃ b ∈ holes M, z₁ = .inl a ∧ z₂ = .inl b ∧
        CycleThrough (testK M S ω r t r' t' h g) a b))

open Classical in
/-- **The forbidden pairs.** -/
noncomputable def Gm (i j : Fin S.N) (ω : Fin S.N → Letter (V n ⊕ V n)) :
    Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n)) :=
  univ.filter fun p => ∃ r t r' t', S.pos (r, Sum.inr t) = i ∧ S.pos (r', Sum.inl t') = j ∧
    S.Early t.val ∧ S.Early t'.val ∧ r < r' ∧
    0 < rk (S.Ke r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω r).2 t.val) p.1 ∧
    0 < rk (S.Ko r') S.es S.m S.Δ t'.val (cst (ru S.m) RS.init (S.words ω r').1 t'.val) p.2 ∧
    Bad M S ω r t.val r' t'.val p.1 p.2

lemma mem_Gm {i j ω h g} : (h, g) ∈ Gm M S i j ω ↔ ∃ r t r' t', S.pos (r, Sum.inr t) = i ∧
    S.pos (r', Sum.inl t') = j ∧ S.Early t.val ∧ S.Early t'.val ∧ r < r' ∧
    0 < rk (S.Ke r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω r).2 t.val) h ∧
    0 < rk (S.Ko r') S.es S.m S.Δ t'.val (cst (ru S.m) RS.init (S.words ω r').1 t'.val) g ∧
      Bad M S ω r t.val r' t'.val h g := by
  classical
  simp [Gm]

/-- The relation reads the strict interior only. -/
lemma Gm_dep (i j : Fin S.N) : Dep (ivl (i.val + 1) j.val) (Gm M S i j) := by
  intro ω ω' ag
  have key : ∀ r t r' t', S.pos (r, Sum.inr t) = i → S.pos (r', Sum.inl t') = j → r < r' →
      ∀ h g, (0 < rk (S.Ke r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω r).2 t.val) h ∧
        0 < rk (S.Ko r') S.es S.m S.Δ t'.val (cst (ru S.m) RS.init (S.words ω r').1 t'.val) g ∧
        Bad M S ω r t.val r' t'.val h g) ↔
        (0 < rk (S.Ke r) S.es S.m S.Δ t.val (cst (ru S.m) RS.init (S.words ω' r).2 t.val) h ∧
        0 < rk (S.Ko r') S.es S.m S.Δ t'.val (cst (ru S.m) RS.init (S.words ω' r').1 t'.val) g ∧
        Bad M S ω' r t.val r' t'.val h g) := by
    intro r t r' t' hi hj rr h g
    have H0 := S.H_pos
    have vi : i.val = S.H + (S.H - (t.val + 1)) + (S.H + S.H) * r.val := by rw [← hi, S.pos_inr]
    have vj : j.val = t'.val + (S.H + S.H) * r'.val := by rw [← hj, S.pos_inl]
    have big : ∀ a b : Fin S.R, a < b → (S.H + S.H) * a.val + (S.H + S.H) ≤ (S.H + S.H) * b.val := by
      intro a b c
      have := Nat.mul_le_mul_left (S.H + S.H) (Nat.succ_le_of_lt (show a.val < b.val from c))
      rwa [Nat.mul_succ] at this
    have inside : ∀ p : Fin S.N, i.val < p.val → p.val < j.val → ω p = ω' p := fun p a b =>
      ag p (mem_filter.2 ⟨mem_univ _, by omega, b⟩)
    have e2 : ∀ u : Fin S.H, u.val < t.val → (S.words ω r).2 u = (S.words ω' r).2 u := by
      intro u hu
      have v := S.pos_inr r u
      have ul := u.isLt
      have tl := t.isLt
      have := big r r' rr
      exact inside _ (by omega) (by omega)
    have e1 : ∀ u : Fin S.H, u.val < t'.val → (S.words ω r').1 u = (S.words ω' r').1 u := by
      intro u hu
      have v := S.pos_inl r' u
      have := big r r' rr
      have tl := t.isLt
      exact inside _ (by omega) (by omega)
    have em : ∀ ρ, r < ρ → ρ < r' → S.words ω ρ = S.words ω' ρ := by
      intro ρ a b
      have h1 := big r ρ a
      have h2 := big ρ r' b
      have tl := t.isLt
      refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
      · have v := S.pos_inl ρ u
        have ul := u.isLt
        exact inside _ (by omega) (by omega)
      · have v := S.pos_inr ρ u
        have ul := u.isLt
        exact inside _ (by omega) (by omega)
    have sE : stE S ω r t.val h = stE S ω' r t.val h := by
      unfold stE
      rw [cst_congr (ru S.m) RS.init e2]
    have sO : stO S ω r' t'.val g = stO S ω' r' t'.val g := by
      unfold stO
      rw [cst_congr (ru S.m) RS.init e1]
    have sm : midE S ω r r' = midE S ω' r r' := by
      unfold midE
      refine filter_congr fun e _ => exists_congr fun ρ => and_congr_right fun a => and_congr_right fun b => ?_
      rw [em ρ a b]
    unfold Bad testK
    rw [sE, sO, sm, cst_congr (ru S.m) RS.init e2, cst_congr (ru S.m) RS.init e1]
  ext p
  obtain ⟨h, g⟩ := p
  rw [mem_Gm, mem_Gm]
  refine exists_congr fun r => exists_congr fun t => exists_congr fun r' => exists_congr fun t' => ?_
  exact and_congr_right fun a => and_congr_right fun b => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun rr => key r t r' t' a b rr h g

lemma Gm_mem (i j : Fin S.N) (ω) (h g) (m : (h, g) ∈ Gm M S i j ω) :
    h ≠ 0 ∧ g ≠ 0 ∧ (S.D (Gm M S)).isE i ∧ (S.D (Gm M S)).isO j ∧ S.blk i < S.blk j := by
  obtain ⟨r, t, r', t', hi, hj, et, et', rr, -, -, z1, z2, a1, a2, -⟩ := (mem_Gm M S).1 m
  refine ⟨fun c => ?_, fun c => ?_, ⟨r, t, hi, et⟩, ⟨r', t', hj, et'⟩, ?_⟩
  · rw [c] at a1; exact Option.some_ne_none _ a1.symm
  · rw [c] at a2; exact Option.some_ne_none _ a2.symm
  · rw [← hi, ← hj, S.blk_pos, S.blk_pos]; exact rr

end Def

/-! ## The configurations of a selection datum -/

/-- A datum with its forest, its leaves and its levels. -/
structure Inst (B₀ : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
    (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))) where
  hD : DrawData B₀ M o k x Y BB
  F : SForest (V n)
  Fe : F.edges = wsupp x
  Fq : ∀ v, F.q v = if 1 < wdeg x v then wdeg x v - 1 else 0
  FP : ∀ v, F.isP v = (decide (IsEvenV v) == true)
  Fw : ∀ v u, F.par v = some u → F.w v = x s(v, u)
  pok : ParentOK x F.pe
  hs : Special F (specS M k x)
  law : ∀ (up down : List (V n)), F.Orders up down → ∀ h : Finset (Sym2 (V n)) → ℝ,
    Dist.ex (F.runAll (trials up down) SForest.init) (fun r => h ((sel r.1).image F.pe)) =
      ∑ T ∈ (wsupp x).powerset, treeW x F.pe T * h T
  S : Setup (V n ⊕ V n)
  SF : S.F = aug F (specS M k x) hs
  lvlt : ∀ u v, S.lv (.inl u) < S.lv (.inl v) ↔ k u < k v

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

lemma Par (j : V n ⊕ V n) : I.S.F.par j = Aug.par I.F (specS M k x) j := by rw [I.SF]; rfl

lemma isP_inl (a : V n) : I.S.F.isP (.inl a) = (decide (IsEvenV a) == true) := by
  rw [I.SF]; exact I.FP a

lemma q_inl (a : V n) : I.S.F.q (.inl a) = if 0 < specS M k x a then specS M k x a else I.F.q a := by
  rw [I.SF]; rfl

lemma lv_edge {u v : V n} (h : s(u, v) ∈ wsupp x) : I.S.lv (.inl u) = I.S.lv (.inl v) := by
  have e : k u = k v := I.hD.x_rank u v h
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · rw [I.lvlt, e] at c; exact lt_irrefl _ c
  · rw [I.lvlt, e] at c; exact lt_irrefl _ c

lemma pe_inl {a u : V n} (h : I.F.par a = some u) : I.S.F.pe (.inl a) = Sym2.map Sum.inl (I.F.pe a) := by
  have p : I.S.F.par (.inl a) = some (.inl u) := by rw [I.Par]; exact (Aug.par_inl_eq _ _).2 h
  rw [I.S.F.pe_of p, I.F.pe_of h]
  rfl

/-- The edges of a configuration at `v` come from the level of `v`. -/
lemma mem_outG_at {ω} {e : Sym2 (V n ⊕ V n)} {v : V n ⊕ V n} (hv : v ∈ e) (he : e ∈ I.S.outG ω) :
    ∃ j, j ∈ I.S.sl (I.S.words ω (I.S.lv v)).1 ∧ I.S.F.par j ≠ none ∧ I.S.F.pe j = e := by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 he
  obtain ⟨h1, p⟩ := (I.S.mem_selv ω j).1 hj
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
  have : I.S.lv v = I.S.lv j := by
    rw [I.S.F.pe_of hu] at hv
    rcases Sym2.mem_iff.1 hv with c | c
    · rw [c]
    · rw [c]; exact (I.S.hlv j u hu).symm
  exact ⟨j, by rw [this]; exact h1, p, rfl⟩

/-! ### Possible configurations -/

variable {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
  Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))}

lemma Pi_pos {ω} (h : (I.S.D G).Possible ω) : 0 < I.S.Pi ω := by
  refine prod_pos fun r _ => ?_
  obtain ⟨a, b, c⟩ := I.S.possible_words G h r
  have w : 0 < I.S.Wr r (I.S.sl (I.S.words ω r).1) := lt_of_lt_of_le a (I.S.Po_le_Wr r _)
  unfold Setup.Pb
  rw [if_pos c, mul_one]
  exact div_pos (mul_pos a b) w

/-- The cube edges of a possible configuration form an admissible selection. -/
lemma sel_ok {ω} (h : (I.S.D G).Possible ω) :
    realG I.S ω ⊆ wsupp x ∧ (∀ v, deg (realG I.S ω) v ≤ bdem M v) ∧
      treeW x I.F.pe (realG I.S ω) ≠ 0 := by
  classical
  obtain ⟨up, down, O⟩ := I.F.orders_exist
  have key := law_real I.F _ I.hs I.S I.SF O fun T => if T = realG I.S ω then (1 : ℝ) else 0
  replace key := key.trans (I.law up down O fun T => if T = realG I.S ω then (1 : ℝ) else 0)
  have l : 0 < ∑ σ, I.S.Pi σ * (if realG I.S σ = realG I.S ω then (1 : ℝ) else 0) := by
    refine lt_of_lt_of_le (I.Pi_pos h) (le_trans (le_of_eq ?_) (single_le_sum
      (f := fun σ => I.S.Pi σ * (if realG I.S σ = realG I.S ω then (1 : ℝ) else 0))
      (fun σ _ => mul_nonneg (I.S.Pi_nonneg σ) (by split_ifs <;> norm_num)) (mem_univ ω)))
    simp
  rw [key] at l
  simp only [mul_ite, mul_one, mul_zero] at l
  rw [sum_ite_eq' (wsupp x).powerset] at l
  split_ifs at l with m
  · refine ⟨mem_powerset.1 m, fun v => ?_, l.ne'⟩
    exact treeW_deg I.hD I.pok (mem_powerset.1 m) l.ne' v
  · exact absurd l (lt_irrefl 0)

/-- A vertex with two selected edges has degree more than one. -/
lemma two_regular {ω} (h : (I.S.D G).Possible ω) {a : V n} {e₁ e₂ : Sym2 (V n)} (ne : e₁ ≠ e₂)
    (m₁ : e₁ ∈ realG I.S ω) (v₁ : a ∈ e₁) (m₂ : e₂ ∈ realG I.S ω) (v₂ : a ∈ e₂) : 1 < wdeg x a := by
  obtain ⟨sub, -, tw⟩ := I.sel_ok h
  by_contra c
  unfold treeW fweight at tw
  have f := (prod_ne_zero_iff.1 (div_ne_zero_iff.1 tw).1) a (mem_univ _)
  unfold treeLocal at f
  rw [if_neg c] at f
  exact ne (card_le_one.1 (ord_card _ _ f) e₁ (mem_inter.2 ⟨m₁, mem_inc.2 ⟨sub m₁, v₁⟩⟩) e₂
    (mem_inter.2 ⟨m₂, mem_inc.2 ⟨sub m₂, v₂⟩⟩))

/-- The edge to the leaf of a special end is always taken. -/
lemma leaf_taken {ω} (h : (I.S.D G).Possible ω) {a : V n} (sa : 0 < specS M k x a) :
    s(.inl a, .inr a) ∈ I.S.outG ω := by
  classical
  obtain ⟨up, down, O⟩ := I.F.orders_exist
  have O' : (aug I.F _ I.hs).Orders I.S.up I.S.down := I.SF ▸ I.S.O
  have key := I.S.law_outG fun A => if A = I.S.outG ω then (1 : ℝ) else 0
  rw [I.SF] at key
  replace key := key.trans
    ((aug I.F _ I.hs).ex_sel O' fun A => if A = I.S.outG ω then (1 : ℝ) else 0)
  have l : 0 < ∑ σ, I.S.Pi σ * (if I.S.outG σ = I.S.outG ω then (1 : ℝ) else 0) := by
    refine lt_of_lt_of_le (I.Pi_pos h) (le_trans (le_of_eq ?_) (single_le_sum
      (f := fun σ => I.S.Pi σ * (if I.S.outG σ = I.S.outG ω then (1 : ℝ) else 0))
      (fun σ _ => mul_nonneg (I.S.Pi_nonneg σ) (by split_ifs <;> norm_num)) (mem_univ ω)))
    simp
  rw [key] at l
  obtain ⟨T, hT, ne⟩ := exists_ne_zero_of_sum_ne_zero l.ne'
  obtain ⟨pn, ind⟩ := mul_ne_zero_iff.1 ne
  have e : T.image (aug I.F _ I.hs).pe = I.S.outG ω := by
    by_contra c
    exact ind (if_neg c)
  have phi : Phi I.F (specS M k x) ⊆ T := by
    rw [aug_prod I.F _ I.hs T (mem_powerset.1 hT)] at pn
    by_contra c
    exact pn (if_neg c)
  rw [← e, mem_image]
  by_cases p : I.F.par a = none
  · refine ⟨.inl a, phi ((mem_Phi_inl _ _ _).2 ⟨sa, p⟩), ?_⟩
    have pa : (aug I.F _ I.hs).par (.inl a) = some (.inr a) := (Aug.par_inl_inr _ _).2 ⟨rfl, sa, p⟩
    exact (aug I.F _ I.hs).pe_of pa
  · refine ⟨.inr a, phi ((mem_Phi_inr _ _ _).2 ⟨sa, p⟩), ?_⟩
    have pa : (aug I.F _ I.hs).par (.inr a) = some (.inl a) := (Aug.par_inr _ _).2 ⟨rfl, sa, p⟩
    rw [(aug I.F _ I.hs).pe_of pa]
    exact Sym2.eq_swap

/-! ### Doubles are announced -/

/-- A vertex with two selected edges, in a reading of a family. -/
lemma dbl_of_two {F' : SForest (V n ⊕ V n)} {qb : ℝ} (K : CertFam F' qb) (c) (P) (C) {v : V n ⊕ V n}
    (vP : F'.isP v = true) (hq : 0 < F'.q v) {e₁ e₂ : Sym2 (V n ⊕ V n)} (ne : e₁ ≠ e₂)
    (h₁ : ∃ j ∈ (K.G c).takenSet P C, F'.pe j = e₁ ∧ v ∈ e₁)
    (h₂ : ∃ j ∈ (K.G c).takenSet P C, F'.pe j = e₂ ∧ v ∈ e₂) : v ∈ (K.G c).dblSet P C := by
  have taken : ∀ j, j ∈ (K.G c).takenSet P C ↔ (K.G c).taken P C j = true := fun j => by simp [takenSet]
  have nonroot : ∀ j ∈ (K.G c).takenSet P C, ∃ u, F'.par j = some u := by
    intro j hj
    refine Option.ne_none_iff_exists'.1 fun c' => ?_
    have : (K.G c).par j = none := by rw [K.par_eq]; exact c'
    rw [taken, (K.G c).taken_root P C this] at hj
    exact Bool.noConfusion hj
  -- an edge at `v` is the parent edge of `v` or of a child of `v`
  have kind : ∀ e : Sym2 (V n ⊕ V n), (∃ j ∈ (K.G c).takenSet P C, F'.pe j = e ∧ v ∈ e) →
      (v ∈ (K.G c).takenSet P C ∧ e = F'.pe v) ∨
        ∃ j, F'.par j = some v ∧ j ∈ (K.G c).takenSet P C ∧ F'.pe j = e := by
    rintro e ⟨j, hj, rfl, hv⟩
    obtain ⟨u, hu⟩ := nonroot j hj
    rw [F'.pe_of hu] at hv
    rcases Sym2.mem_iff.1 hv with c' | c'
    · subst c'; exact Or.inl ⟨hj, rfl⟩
    · subst c'; exact Or.inr ⟨j, hu, hj, rfl⟩
  -- a taken child is the designated one
  have child : ∀ j, F'.par j = some v → j ∈ (K.G c).takenSet P C → P v = some j ∧
      ((K.G c).taken P C v = true → 0 < (K.G c).q v ∧ C v = true) := by
    intro j pj tj
    have pj' : (K.G c).par j = some v := by rw [K.par_eq]; exact pj
    rw [taken, (K.G c).taken_child P C pj'] at tj
    unfold outv at tj
    split_ifs at tj with q a a
    · rw [Bool.and_eq_true] at tj
      exact ⟨of_decide_eq_true tj.2, fun _ => ⟨q, tj.1⟩⟩
    · exact ⟨of_decide_eq_true tj, fun t => absurd t a⟩
    · exact ⟨of_decide_eq_true tj, fun t => absurd t a⟩
  have two : ∀ j₁ j₂, F'.par j₁ = some v → j₁ ∈ (K.G c).takenSet P C → F'.par j₂ = some v →
      j₂ ∈ (K.G c).takenSet P C → j₁ = j₂ := fun j₁ j₂ p1 t1 p2 t2 =>
    Option.some.inj ((child j₁ p1 t1).1.symm.trans (child j₂ p2 t2).1)
  have both : v ∈ (K.G c).takenSet P C ∧ ∃ j, F'.par j = some v ∧ j ∈ (K.G c).takenSet P C := by
    rcases kind _ h₁ with ⟨a1, b1⟩ | ⟨j1, p1, t1, q1⟩ <;> rcases kind _ h₂ with ⟨a2, b2⟩ | ⟨j2, p2, t2, q2⟩
    · exact absurd (b1.trans b2.symm) ne
    · exact ⟨a1, j2, p2, t2⟩
    · exact ⟨a2, j1, p1, t1⟩
    · have := two j1 j2 p1 t1 p2 t2
      rw [this] at q1
      exact absurd (q1.symm.trans q2) ne
  obtain ⟨tv, j, pj, tj⟩ := both
  obtain ⟨q, cv⟩ := (child j pj tj).2 ((taken v).1 tv)
  unfold dblSet
  rw [mem_filter]
  exact ⟨mem_univ _, K.isP_eq c ▸ vP, q, (taken v).1 tv, cv⟩

/-- A double of the augmented forest is announced, in the word of its parity and of its level. -/
lemma announced {ω} (h : (I.S.D G).Possible ω) {v : V n ⊕ V n} (hq : 0 < I.S.F.q v)
    {e₁ e₂ : Sym2 (V n ⊕ V n)} (ne : e₁ ≠ e₂) (m₁ : e₁ ∈ I.S.outG ω) (v₁ : v ∈ e₁)
    (m₂ : e₂ ∈ I.S.outG ω) (v₂ : v ∈ e₂) :
    (I.S.F.isP v = true → v ∈ fann I.S.es I.S.m (I.S.words ω (I.S.lv v)).2) ∧
    (I.S.F.isP v = false → v ∈ fann I.S.es I.S.m (I.S.words ω (I.S.lv v)).1) := by
  obtain ⟨a, b, c⟩ := I.S.possible_words G h (I.S.lv v)
  have q' : (lf I.S.F I.S.lv I.S.hlv (I.S.lv v)).q v = I.S.F.q v := if_pos rfl
  have pe' : ∀ e : Sym2 (V n ⊕ V n), e ∈ I.S.outG ω → v ∈ e →
      ∃ j ∈ I.S.sl (I.S.words ω (I.S.lv v)).1, (lf I.S.F I.S.lv I.S.hlv (I.S.lv v)).pe j = e ∧ v ∈ e := by
    intro e m ve
    obtain ⟨j, hj, p, pj⟩ := I.mem_outG_at ve m
    have l : I.S.lv j = I.S.lv v := by
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
      rw [← pj, I.S.F.pe_of hu] at ve
      rcases Sym2.mem_iff.1 ve with c' | c'
      · rw [c']
      · rw [c']; exact I.S.hlv j u hu
    refine ⟨j, hj, ?_, ve⟩
    rw [← pj]
    exact restrict_pe _ _ _ l
  have h1 := pe' e₁ m₁ v₁
  have h2 := pe' e₂ m₂ v₂
  constructor
  · intro vP
    obtain ⟨c', P, C, -, ts, hd⟩ := support (I.S.Ke (I.S.lv v)) I.S.m I.S.Δ (I.S.Oe _) I.S.Δ0 I.S.Δ1 b
    have ts' : ((I.S.Ke (I.S.lv v)).G c').takenSet P C = I.S.sl (I.S.words ω (I.S.lv v)).1 :=
      ts.trans c.symm
    have := dbl_of_two (I.S.Ke (I.S.lv v)) c' P C vP (by rw [q']; exact hq) ne (by rw [ts']; exact h1)
      (by rw [ts']; exact h2)
    exact hd ▸ this
  · intro vP
    obtain ⟨c', P, C, -, ts, hd⟩ := support (I.S.Ko (I.S.lv v)) I.S.m I.S.Δ (I.S.Oo _) I.S.Δ0 I.S.Δ1 a
    have ts' : ((I.S.Ko (I.S.lv v)).G c').takenSet P C = I.S.sl (I.S.words ω (I.S.lv v)).1 := ts
    have := dbl_of_two (I.S.Ko (I.S.lv v)) c' P C
      (show (!(lf I.S.F I.S.lv I.S.hlv (I.S.lv v)).isP v) = true by
        change (!I.S.F.isP v) = true
        rw [vP]; rfl)
      (show 0 < (lf I.S.F I.S.lv I.S.hlv (I.S.lv v)).q v by rw [q']; exact hq) ne (by rw [ts']; exact h1)
      (by rw [ts']; exact h2)
    exact hd ▸ this

end Inst

lemma rk_pos_of_rp {W : Type*} [Fintype W] [DecidableEq W] {F' : SForest W} {qb : ℝ} (K : CertFam F' qb)
    (es : List (Trial W)) (m : ℕ) (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {w : Fin (rlen es m) → Letter W}
    (hw : 0 < rp K es m Δ w) (t : Fin (rlen es m)) :
    0 < rk K es m Δ t.val (cst (ru m) RS.init w t.val) (w t) := by
  refine lt_of_le_of_ne (rk_nonneg K es m Δ h0 h1 _ _ _) fun c => hw.ne' ?_
  exact prod_eq_zero (mem_univ t) c.symm

/-! ## The announced sets along a word -/

section Sets

variable {W : Type*} [Fintype W] [DecidableEq W] (m : ℕ) {L : ℕ} (w : Fin L → Letter W)

lemma sets_step (t : ℕ) (σ : RS W) (a : Letter W) :
    (ru m t σ a).early = σ.early ∪ (if t ≠ 0 ∧ (t - 1) % (m + 1) < m then (annOf a).toFinset else ∅) ∧
    σ.late ⊆ (ru m t σ a).late := by
  unfold ru
  split_ifs with t0 c last last
  all_goals rcases a with _ | (o | c')
  all_goals simp_all [annOf, RS.put, RS.fresh]

lemma early_mono {t t' : ℕ} (h : t ≤ t') : (cst (ru m) RS.init w t).early ⊆ (cst (ru m) RS.init w t').early := by
  induction t', h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t' _ ih =>
    refine ih.trans ?_
    rw [cst]
    split_ifs with c
    · rw [(sets_step m t' _ _).1]; exact subset_union_left
    · exact Subset.rfl

/-- A vertex of the early set was announced at an early position. -/
lemma early_pos (v : W) : ∀ t, v ∈ (cst (ru m) RS.init w t).early →
    ∃ u, ∃ h : u < L, u < t ∧ (u ≠ 0 ∧ (u - 1) % (m + 1) < m) ∧ annOf (w ⟨u, h⟩) = some v := by
  intro t
  induction t with
  | zero => intro h; exact absurd h (notMem_empty _)
  | succ t ih =>
    intro h
    rw [cst] at h
    split_ifs at h with c
    · rw [(sets_step m t _ _).1, mem_union] at h
      rcases h with h | h
      · obtain ⟨u, hu, lt, e, a⟩ := ih h
        exact ⟨u, hu, by omega, e, a⟩
      · split_ifs at h with e
        · exact ⟨t, c, by omega, e, by simpa using h⟩
        · exact absurd h (notMem_empty _)
    · obtain ⟨u, hu, lt, e, a⟩ := ih h
      exact ⟨u, hu, by omega, e, a⟩

end Sets

/-! ## (T4) -/

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-- The word of level `r` in which the vertex `a` is announced. -/
def word (ω : Fin I.S.N → Letter (V n ⊕ V n)) (r : Fin I.S.R) (a : V n) : I.S.Word :=
  if IsEvenV a then (I.S.words ω r).2 else (I.S.words ω r).1

variable {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
  Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))}

/-- A double which is not late is announced early. -/
lemma early_announce {ω} (h : (I.S.D G).Possible ω) (a : V n) (hq : 0 < I.S.F.q (.inl a))
    (nl : a ∉ realT I.S ω) {e₁ e₂ : Sym2 (V n ⊕ V n)} (ne : e₁ ≠ e₂) (m₁ : e₁ ∈ I.S.outG ω)
    (v₁ : .inl a ∈ e₁) (m₂ : e₂ ∈ I.S.outG ω) (v₂ : .inl a ∈ e₂) :
    ∃ u : Fin I.S.H, I.S.Early u.val ∧ annOf (I.word ω (I.S.lv (.inl a)) a u) = some (.inl a) ∧
      .inl a ∈ (cst (ru I.S.m) RS.init (I.word ω (I.S.lv (.inl a)) a) (u.val + 1)).early := by
  have ann := I.announced h hq ne m₁ v₁ m₂ v₂
  have inW : (.inl a : V n ⊕ V n) ∈ fann I.S.es I.S.m (I.word ω (I.S.lv (.inl a)) a) := by
    unfold word
    split_ifs with ev
    · exact ann.1 (by rw [I.isP_inl]; simp [ev])
    · exact ann.2 (by rw [I.isP_inl]; simp [ev])
  have notlate : (.inl a : V n ⊕ V n) ∉ flate I.S.es I.S.m (I.word ω (I.S.lv (.inl a)) a) := by
    intro c
    refine nl (mem_filter.2 ⟨mem_univ _, (I.S.mem_outT ω _).2 ?_⟩)
    unfold word at c
    split_ifs at c
    exacts [Or.inr c, Or.inl c]
  have inE : (.inl a : V n ⊕ V n) ∈
      (cst (ru I.S.m) RS.init (I.word ω (I.S.lv (.inl a)) a) (rlen I.S.es I.S.m)).early :=
    (mem_union.1 inW).resolve_right notlate
  obtain ⟨u, hu, -, e, an⟩ := early_pos I.S.m _ _ _ inE
  refine ⟨⟨u, hu⟩, e, an, ?_⟩
  have s : (cst (ru I.S.m) RS.init (I.word ω (I.S.lv (.inl a)) a) (u + 1)) =
      ru I.S.m u (cst (ru I.S.m) RS.init (I.word ω (I.S.lv (.inl a)) a) u)
        (I.word ω (I.S.lv (.inl a)) a ⟨u, hu⟩) := cst_succ _ _ _ ⟨u, hu⟩
  rw [s, (sets_step I.S.m u _ _).1, mem_union, if_pos e, an]
  exact Or.inr (by simp)

/-- The selected edges at an announced vertex are taken from the announcement on. -/
lemma contacts {ω} (h : (I.S.D G).Possible ω) (a : V n) (u : Fin I.S.H)
    (an : annOf (I.word ω (I.S.lv (.inl a)) a u) = some (.inl a)) {e : Sym2 (V n ⊕ V n)}
    (m : e ∈ I.S.outG ω) (ve : .inl a ∈ e) (t : ℕ) (ut : u.val ≤ t) (tl : t < I.S.H) :
    ∃ j, I.S.F.pe j = e ∧
      (cst (ru I.S.m) RS.init (I.word ω (I.S.lv (.inl a)) a) (t + 1)).s.pres j = some true := by
  set r := I.S.lv (.inl a) with hr
  set w := I.word ω r a with hw
  obtain ⟨p, q, sel12⟩ := I.S.possible_words G h r
  obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at ve m
  have jl : j = .inl a ∨ (lf I.S.F I.S.lv I.S.hlv r).par j = some (.inl a) := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 pn
    rw [← pj, I.S.F.pe_of hv] at ve
    rcases Sym2.mem_iff.1 ve with c | c
    · exact Or.inl c.symm
    · refine Or.inr ?_
      have l : I.S.lv j = r := by rw [hr, c]; exact I.S.hlv j v hv
      change (if I.S.lv j = r then I.S.F.par j else none) = _
      rw [if_pos l, hv, c]
  have tr : ∀ {F' : SForest (V n ⊕ V n)} {qb : ℝ} (K : CertFam F' qb) (O : F'.Orders I.S.up I.S.down),
      0 < rp K I.S.es I.S.m I.S.Δ w → j ∈ sel (cst (ru I.S.m) RS.init w (rlen I.S.es I.S.m)).s →
      (j = .inl a ∨ F'.par j = some (.inl a)) →
      (cst (ru I.S.m) RS.init w (t + 1)).s.pres j = some true := by
    intro F' qb K O pw sj kind
    obtain ⟨c0, -, -, mono, ann⟩ := trace K I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 O pw
    have len : I.S.H = rlen (trials I.S.up I.S.down) I.S.m := rfl
    obtain ⟨-, pz, kids⟩ := ann u.val (by have := u.isLt; omega) (.inl a) an
    have decided : (cst (ru I.S.m) RS.init w (u.val + 1)).s.pres j ≠ none := by
      rcases kind with c | c
      · intro h'
        rw [c] at h'
        exact Option.some_ne_none _ (pz.symm.trans h')
      · exact kids j c
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 decided
    have fin := (mono (u.val + 1) (rlen (trials I.S.up I.S.down) I.S.m) (by have := u.isLt; omega)
      le_rfl).pres j b hb
    have ft : (cst (ru I.S.m) RS.init w (rlen (trials I.S.up I.S.down) I.S.m)).s.pres j = some true :=
      (mem_filter.1 sj).2
    have bt : (some b : Option Bool) = some true := fin.symm.trans ft
    rw [bt] at hb
    exact (mono (u.val + 1) (t + 1) (by omega) (by omega)).pres j true hb
  refine ⟨j, pj, ?_⟩
  by_cases ev : IsEvenV a
  · have we : w = (I.S.words ω r).2 := if_pos ev
    refine tr (I.S.Ke r) (I.S.Oe r) (by rw [we]; exact q) ?_ jl
    rw [we]
    have : j ∈ I.S.sl (I.S.words ω r).2 := sel12 ▸ hj
    exact this
  · have wo : w = (I.S.words ω r).1 := if_neg ev
    refine tr (I.S.Ko r) (I.S.Oo r) (by rw [wo]; exact p) ?_ jl
    rw [wo]
    exact hj

end Inst

/-! ## The cycle argument -/

lemma ncard_le_deg {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (Sym2 α)) (v : α) :
    ((edgeGraph H).neighborSet v).ncard ≤ deg H v := by
  classical
  have : (edgeGraph H).neighborSet v ⊆ ((univ.filter fun w => s(v, w) ∈ H : Finset α) : Set α) := by
    intro w hw
    have := (fromEdgeSet_adj (s := (H : Set (Sym2 α)))).1 hw
    exact mem_filter.2 ⟨mem_univ _, this.1⟩
  refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  unfold deg
  refine card_le_card_of_injOn (fun w => s(v, w)) (fun w hw => ?_) fun a _ b _ e => Sym2.congr_right.1 e
  exact mem_filter.2 ⟨(mem_filter.1 hw).2, Sym2.mem_mk_left _ _⟩

lemma edge_of_deg_pos {α : Type*} [DecidableEq α] {H : Finset (Sym2 α)} {v : α} (h : 0 < deg H v) :
    ∃ e ∈ H, v ∈ e := by
  obtain ⟨e, he⟩ := card_pos.1 h
  exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-- **(T4).** Every cycle of `M ∪ G` contains a late double. -/
theorem cycles_of (good : (I.S.D (Gm M I.S)).Good) :
    ∀ ω, 0 < (I.S.D (Gm M I.S)).law ω → CyclesHit (M ∪ realG I.S ω) (realT I.S ω) := by
  classical
  intro ω hlaw
  have poss := IData.possible_of_law good hlaw
  have forb := IData.law_forbidden good hlaw
  obtain ⟨sub, degG, -⟩ := I.sel_ok poss
  set R := realG I.S ω with hR
  set H := M ∪ R with hH
  intro u p hp
  by_contra none_late
  push Not at none_late
  have hD := I.hD
  have free : R ⊆ freeE M := fun e he => supp_free hD (sub he)
  have degH : ∀ v, deg H v ≤ deg M v + deg R v := fun v => by
    unfold deg
    rw [hH, filter_union]
    exact card_union_le _ _
  have degM : ∀ v, deg M v ≤ 1 := hD.maximal.1.2
  have deg2 : ∀ v, deg H v ≤ 2 := fun v => by
    have := degH v
    have := degG v
    have := degM v
    unfold bdem at *
    omega
  have nb2 : ∀ v, ((edgeGraph H).neighborSet v).ncard ≤ 2 := fun v => (ncard_le_deg H v).trans (deg2 v)
  have adj : ∀ a b, (edgeGraph H).Adj a b ↔ s(a, b) ∈ H ∧ a ≠ b := fun a b => by
    exact fromEdgeSet_adj _
  have closed : ∀ a b, a ∈ p.support → (edgeGraph H).Adj a b → b ∈ p.support := fun a b ha hab =>
    (cycle_closed nb2 hp ha hab).1
  -- every vertex of the cycle has degree two
  have two : ∀ v ∈ p.support, deg H v = 2 := by
    intro v hv
    have := (ncard_le_deg H v)
    have t := hp.ncard_neighborSet_toSubgraph_eq_two hv
    have le := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset v) (Set.toFinite _)
    have := deg2 v
    omega
  have edge_in : ∀ v ∈ p.support, ∀ e ∈ H, v ∈ e → ∀ w ∈ e, w ∈ p.support := by
    intro v hv e he ve w we
    by_cases c : w = v
    · rw [c]; exact hv
    have es : e = s(v, w) := (Sym2.mem_and_mem_iff (Ne.symm c)).1 ⟨ve, we⟩
    exact closed v w hv ((adj v w).2 ⟨es ▸ he, Ne.symm c⟩)
  have outG_of : ∀ e ∈ R, Sym2.map Sum.inl e ∈ I.S.outG ω := fun e he => mem_realE.1 he
  -- a vertex of the cycle with a selected edge is a double of the augmented forest
  by_cases special : ∃ a ∈ p.support, a ∈ specialEnds M k
  · obtain ⟨a, ha, sa⟩ := special
    obtain ⟨-, a0, b0, ab, ev, od, kk, ea⟩ := mem_filter.1 sa
    have adjM : (edgeGraph H).Adj a0 b0 := by
      refine (adj _ _).2 ⟨mem_union_left _ ab, fun c => ?_⟩
      rw [c] at ev; exact od ev
    have both : a0 ∈ p.support ∧ b0 ∈ p.support := by
      rcases ea with rfl | rfl
      · exact ⟨ha, closed _ _ ha adjM⟩
      · exact ⟨closed _ _ ha adjM.symm, ha⟩
    have spa : a0 ∈ specialEnds M k :=
      mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inl rfl⟩
    have spb : b0 ∈ specialEnds M k :=
      mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inr rfl⟩
    have early : ∀ z ∈ p.support, z ∈ specialEnds M k →
        ∃ u' : Fin I.S.H, I.S.Early u'.val ∧ annOf (I.word ω (I.S.lv (.inl z)) z u') = some (.inl z) := by
      intro z hz sz
      have m1 : deg M z ≤ 1 := degM z
      have pos : 0 < deg R z := by
        have := two z hz
        have := degH z
        omega
      obtain ⟨e, he, ze⟩ := edge_of_deg_pos pos
      have wz : 0 < wdeg x z := by
        have xe : 0 < x e := lt_of_le_of_ne (hD.x_weight.nonneg e) (Ne.symm (mem_wsupp.1 (sub he)))
        rw [wdeg_inc z]
        exact lt_of_lt_of_le xe (single_le_sum (fun i _ => hD.x_weight.nonneg i)
          (mem_inc.2 ⟨sub he, ze⟩))
      have sz' : 0 < specS M k x z := by unfold specS; rw [if_pos sz]; exact wz
      have q : 0 < I.S.F.q (.inl z) := by rw [I.q_inl, if_pos sz']; exact sz'
      have ne : Sym2.map Sum.inl e ≠ s((.inl z : V n ⊕ V n), .inr z) := by
        intro c
        have : (.inr z : V n ⊕ V n) ∈ Sym2.map Sum.inl e := by rw [c]; exact Sym2.mem_mk_right _ _
        obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
        exact Sum.inl_ne_inr hy
      obtain ⟨u', e', an, -⟩ := I.early_announce poss z q (fun c => none_late z c hz) ne (outG_of e he)
        (Sym2.mem_map.2 ⟨z, ze, rfl⟩) (I.leaf_taken poss sz') (Sym2.mem_mk_left _ _)
      exact ⟨u', e', an⟩
    obtain ⟨ua, ea', aa⟩ := early a0 both.1 spa
    obtain ⟨ub, eb', ab'⟩ := early b0 both.2 spb
    have od' : ¬ IsEvenV b0 := od
    have wa : I.word ω (I.S.lv (.inl a0)) a0 = (I.S.words ω (I.S.lv (.inl a0))).2 := if_pos ev
    have wb : I.word ω (I.S.lv (.inl b0)) b0 = (I.S.words ω (I.S.lv (.inl b0))).1 := if_neg od'
    rw [wa] at aa
    rw [wb] at ab'
    refine forb (I.S.pos (I.S.lv (.inl a0), Sum.inr ua)) (I.S.pos (I.S.lv (.inl b0), Sum.inl ub)) ?_
    refine (mem_Gm M I.S).2 ⟨_, ua, _, ub, rfl, rfl, ea', eb', (I.lvlt _ _).2 kk,
      rk_pos_of_rp (I.S.Ke _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).2.1 ua,
      rk_pos_of_rp (I.S.Ko _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).1 ub,
      _, _, aa, ab', ?_⟩
    exact Or.inl ⟨a0, b0, rfl, rfl, ab⟩
  · push Not at special
    have reach : ∀ v, Reach H u v → v ∈ p.support := fun v hv => by
      obtain ⟨w⟩ := hv
      exact walk_stays closed w p.start_mem_support v w.end_mem_support
    have reach' : ∀ v ∈ p.support, Reach H u v := fun v hv => by
      exact ⟨p.takeUntil v hv⟩
    have hasR : ∀ v ∈ p.support, 0 < deg R v := by
      intro v hv
      have := two v hv
      have := degH v
      have := degM v
      omega
    have inComp : ∀ e ∈ R, ∀ v ∈ e, v ∈ p.support → InComp H u e := fun e _ v ve vs => ⟨v, ve, reach' v vs⟩
    have comp_supp : ∀ e ∈ R, InComp H u e → ∀ w ∈ e, w ∈ p.support := by
      rintro e he ⟨v, ve, rv⟩ w we
      exact edge_in v (reach v rv) e (mem_union_right _ he) ve w we
    have clean : CleanComp M R k u := by
      refine ⟨fun v hv r => special v (reach v r) hv, ?_⟩
      obtain ⟨e, he, ue⟩ := edge_of_deg_pos (hasR u p.start_mem_support)
      exact ⟨e, he, inComp e he u ue p.start_mem_support⟩
    have cyc : IsCycleComp (M ∪ R) u := fun w hw => two w (reach w hw)
    have ext := hD.extremes R sub degG
    -- the levels of the cycle
    set lv : V n → Fin I.S.R := fun v => I.S.lv (.inl v) with hlv
    have same : ∀ e ∈ R, ∀ v ∈ e, ∀ w ∈ e, lv v = lv w ∧ k v = k w := by
      intro e he v ve w we
      by_cases c : v = w
      · rw [c]; exact ⟨rfl, rfl⟩
      have es : e = s(v, w) := (Sym2.mem_and_mem_iff c).1 ⟨ve, we⟩
      have m := sub he
      rw [es] at m
      exact ⟨I.lv_edge m, hD.x_rank v w m⟩
    set C : Finset (V n) := univ.filter fun v => v ∈ p.support with hC
    have Cne : C.Nonempty := ⟨u, mem_filter.2 ⟨mem_univ _, p.start_mem_support⟩⟩
    obtain ⟨vmin, vminC, minv⟩ := exists_min_image C lv Cne
    obtain ⟨vmax, vmaxC, maxv⟩ := exists_max_image C lv Cne
    have inC : ∀ v, v ∈ C ↔ v ∈ p.support := fun v => by simp [hC]
    set rmin := lv vmin with hrmin
    set rmax := lv vmax with hrmax
    have klv : ∀ a b : V n, lv a ≤ lv b → k a ≤ k b := fun a b h' =>
      not_lt.1 fun c => not_le.2 ((I.lvlt b a).2 c) h'
    have bottom : ∀ e ∈ R, ∀ v ∈ e, v ∈ p.support → lv v = rmin →
        ∃ h ∈ e, IsEvenV h ∧ DoubleHole M R h := by
      intro e he v ve vs lvv
      refine ext.cycle_bottom u cyc clean e ⟨he, inComp e he v ve vs, fun e' he' ic w we w' we' => ?_⟩
      refine klv _ _ ?_
      rw [(same e he w we v ve).1, lvv]
      exact minv w' ((inC _).2 (comp_supp e' he' ic w' we'))
    have top : ∀ e ∈ R, ∀ v ∈ e, v ∈ p.support → lv v = rmax →
        ∃ h ∈ e, ¬ IsEvenV h ∧ DoubleHole M R h := by
      intro e he v ve vs lvv
      refine ext.cycle_top u cyc clean e ⟨he, inComp e he v ve vs, fun e' he' ic w we w' we' => ?_⟩
      refine klv _ _ ?_
      rw [(same e he w we v ve).1, lvv]
      exact maxv w' ((inC _).2 (comp_supp e' he' ic w' we'))
    have rr : rmin < rmax := by
      obtain ⟨g, hg, g', hg', ig, ig', w, wg, w', wg', lt⟩ := ext.cycle_lt u cyc clean
      have a := minv w ((inC _).2 (comp_supp g hg ig w wg))
      have b := maxv w' ((inC _).2 (comp_supp g' hg' ig' w' wg'))
      exact lt_of_le_of_lt a (lt_of_lt_of_le ((I.lvlt w w').2 lt) b)
    -- the last announcement among the double holes of one level and parity
    have last : ∀ (side : V n → Prop) [DecidablePred side] (r : Fin I.S.R),
        (∃ a ∈ p.support, side a ∧ DoubleHole M R a ∧ lv a = r) →
        ∃ a ∈ p.support, side a ∧ a ∈ holes M ∧ lv a = r ∧ ∃ t : Fin I.S.H, I.S.Early t.val ∧
          annOf (I.word ω (lv a) a t) = some (.inl a) ∧
          (.inl a : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.word ω (lv a) a) (t.val + 1)).early ∧
          ∀ b ∈ p.support, side b → DoubleHole M R b → lv b = r → ∃ t' : Fin I.S.H, t'.val ≤ t.val ∧
            annOf (I.word ω (lv b) b t') = some (.inl b) ∧
            (.inl b : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.word ω (lv b) b) (t'.val + 1)).early := by
      intro side _ r ex
      set A : Finset (V n) := univ.filter fun a => a ∈ p.support ∧ side a ∧ DoubleHole M R a ∧ lv a = r
        with hA
      have An : A.Nonempty := by
        obtain ⟨a, h1⟩ := ex
        exact ⟨a, mem_filter.2 ⟨mem_univ _, h1⟩⟩
      have each : ∀ a ∈ A, ∃ t : Fin I.S.H, I.S.Early t.val ∧
          annOf (I.word ω (lv a) a t) = some (.inl a) ∧
          (.inl a : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.word ω (lv a) a) (t.val + 1)).early := by
        intro a ha
        obtain ⟨-, as, -, ⟨hole, d2⟩, -⟩ := mem_filter.1 ha
        obtain ⟨e1, e2, ne, eq⟩ := card_eq_two.1 d2
        have m1 : e1 ∈ R.filter (fun e => a ∈ e) := by rw [eq]; exact mem_insert_self _ _
        have m2 : e2 ∈ R.filter (fun e => a ∈ e) := by
          rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
        rw [mem_filter] at m1 m2
        have ns : ¬ 0 < specS M k x a := by
          intro c
          unfold specS at c
          split_ifs at c with s
          · exact special a as s
          · exact lt_irrefl _ c
        have q : 0 < I.S.F.q (.inl a) := by
          rw [I.q_inl, if_neg ns, I.Fq]
          have : 1 < wdeg x a := I.two_regular poss ne m1.1 m1.2 m2.1 m2.2
          rw [if_pos this]
          linarith
        exact I.early_announce poss a q (fun c => none_late a c as) (fun c => ne
          (Sym2.map.injective Sum.inl_injective c)) (outG_of _ m1.1) (Sym2.mem_map.2 ⟨a, m1.2, rfl⟩)
          (outG_of _ m2.1) (Sym2.mem_map.2 ⟨a, m2.2, rfl⟩)
      have H0 := I.S.H_pos
      choose f fE fa fe using each
      set val : V n → ℕ := fun a => if h : a ∈ A then (f a h).val else 0 with hval
      obtain ⟨a, aA, mx⟩ := exists_max_image A val An
      obtain ⟨-, as, sa, ⟨hole, -⟩, la⟩ := mem_filter.1 aA
      refine ⟨a, as, sa, hole, la, f a aA, fE a aA, fa a aA, fe a aA, fun b bs sb db lb => ?_⟩
      have bA : b ∈ A := mem_filter.2 ⟨mem_univ _, bs, sb, db, lb⟩
      refine ⟨f b bA, ?_, fa b bA, fe b bA⟩
      have := mx b bA
      simpa only [hval, dif_pos aA, dif_pos bA] using this
    have exMin : ∃ a ∈ p.support, IsEvenV a ∧ DoubleHole M R a ∧ lv a = rmin := by
      have vs := (inC _).1 vminC
      obtain ⟨e, he, ve⟩ := edge_of_deg_pos (hasR vmin vs)
      obtain ⟨h, he', ev, dh⟩ := bottom e he vmin ve vs rfl
      exact ⟨h, edge_in vmin vs e (mem_union_right _ he) ve h he', ev, dh, (same e he h he' vmin ve).1⟩
    have exMax : ∃ a ∈ p.support, ¬ IsEvenV a ∧ DoubleHole M R a ∧ lv a = rmax := by
      have vs := (inC _).1 vmaxC
      obtain ⟨e, he, ve⟩ := edge_of_deg_pos (hasR vmax vs)
      obtain ⟨h, he', ev, dh⟩ := top e he vmax ve vs rfl
      exact ⟨h, edge_in vmax vs e (mem_union_right _ he) ve h he', ev, dh, (same e he h he' vmax ve).1⟩
    obtain ⟨a, as, ea, ahole, la, ta, taE, ana, erla, befa⟩ := last (fun v => IsEvenV v) rmin exMin
    obtain ⟨b, bs, ob, bhole, lb, tb, tbE, anb, erlb, befb⟩ := last (fun v => ¬ IsEvenV v) rmax exMax
    have wa : ∀ v, IsEvenV v → ∀ r, I.word ω r v = (I.S.words ω r).2 := fun v hv r => if_pos hv
    have wb : ∀ v, ¬ IsEvenV v → ∀ r, I.word ω r v = (I.S.words ω r).1 := fun v hv r => if_neg hv
    rw [wa a ea, la] at ana erla
    rw [wb b ob, lb] at anb erlb
    set h : Letter (V n ⊕ V n) := (I.S.words ω rmin).2 ta with hh
    set g : Letter (V n ⊕ V n) := (I.S.words ω rmax).1 tb with hg
    have sE : stE I.S ω rmin ta.val h = cst (ru I.S.m) RS.init (I.S.words ω rmin).2 (ta.val + 1) :=
      (cst_succ (ru I.S.m) RS.init (I.S.words ω rmin).2 ta).symm
    have sO : stO I.S ω rmax tb.val g = cst (ru I.S.m) RS.init (I.S.words ω rmax).1 (tb.val + 1) :=
      (cst_succ (ru I.S.m) RS.init (I.S.words ω rmax).1 tb).symm
    set K := testK M I.S ω rmin ta.val rmax tb.val h g with hK
    have inK : ∀ e ∈ p.edges, e ∈ (edgeGraph K).edgeSet := by
      intro e he
      have me := p.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ v w =>
        rw [mem_edgeSet] at me ⊢
        obtain ⟨mH, ne⟩ := (adj v w).1 me
        refine (fromEdgeSet_adj _).2 ⟨?_, ne⟩
        change s(v, w) ∈ K
        rw [hK]
        unfold testK
        rcases mem_union.1 mH with mM | mR
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ mM))
        have vs : v ∈ p.support := p.fst_mem_support_of_mem_edges he
        set l := lv v with hl
        have l1 : rmin ≤ l := minv v ((inC _).2 vs)
        have l2 : l ≤ rmax := maxv v ((inC _).2 vs)
        have ve : v ∈ s(v, w) := Sym2.mem_mk_left _ _
        -- the edges of the minimal and maximal levels touch an announced hole
        have touch : ∀ (z : V n), z ∈ s(v, w) → ∀ (rz : Fin I.S.R) (tz : ℕ) (tzl : tz < I.S.H)
            (tu : Fin I.S.H), tu.val ≤ tz → annOf (I.word ω (lv z) z tu) = some (.inl z) →
            (.inl z : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.word ω (lv z) z) (tu.val + 1)).early →
            z ∈ holes M → s(v, w) ∈ conE M I.S (cst (ru I.S.m) RS.init (I.word ω (lv z) z) (tz + 1)) := by
          intro z ze rz tz tzl tu le an er zh
          obtain ⟨j, pj, pr⟩ := I.contacts poss z tu an (outG_of _ mR) (Sym2.mem_map.2 ⟨z, ze, rfl⟩) tz
            le tzl
          refine mem_filter.2 ⟨mem_univ _, ⟨j, pr, pj⟩, z, ze, zh, mem_union_left _ ?_⟩
          exact early_mono I.S.m _ (by omega) er
        rcases eq_or_lt_of_le l1 with c1 | c1
        · obtain ⟨z, ze, ez, dz⟩ := bottom _ mR v ve vs c1.symm
          have zs := edge_in v vs _ (mem_union_right _ mR) ve z ze
          have lz : lv z = rmin := (same _ mR z ze v ve).1.trans c1.symm
          obtain ⟨tz, le, anz, erz⟩ := befa z zs ez dz lz
          have m := touch z ze rmin ta.val ta.isLt tz le anz erz dz.1
          rw [wa z ez, lz, ← sE] at m
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ m))
        rcases eq_or_lt_of_le l2 with c2 | c2
        · obtain ⟨z, ze, ez, dz⟩ := top _ mR v ve vs c2
          have zs := edge_in v vs _ (mem_union_right _ mR) ve z ze
          have lz : lv z = rmax := (same _ mR z ze v ve).1.trans c2
          obtain ⟨tz, le, anz, erz⟩ := befb z zs ez dz lz
          have m := touch z ze rmax tb.val tb.isLt tz le anz erz dz.1
          rw [wb z ez, lz, ← sO] at m
          exact mem_union_left _ (mem_union_right _ m)
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, l, c1, c2, ?_⟩)
          obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at (v := .inl v) (Sym2.mem_map.2 ⟨v, ve, rfl⟩) (outG_of _ mR)
          refine ⟨j, hj, ?_, pn, pj⟩
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pn
          have : (.inl v : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨v, ve, rfl⟩
          rw [I.S.F.pe_of hy] at this
          rcases Sym2.mem_iff.1 this with c' | c'
          · rw [← c']
          · rw [I.S.hlv j y hy, ← c']
    refine forb (I.S.pos (rmin, Sum.inr ta)) (I.S.pos (rmax, Sum.inl tb)) ?_
    refine (mem_Gm M I.S).2 ⟨rmin, ta, rmax, tb, rfl, rfl, taE, tbE, rr,
      rk_pos_of_rp (I.S.Ke _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).2.1 ta,
      rk_pos_of_rp (I.S.Ko _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).1 tb, ?_⟩
    have ωa : ω (I.S.pos (rmin, Sum.inr ta)) = h := rfl
    have ωb : ω (I.S.pos (rmax, Sum.inl tb)) = g := rfl
    rw [ωa, ωb]
    refine ⟨_, _, ana, anb, Or.inr ⟨a, ahole, b, bhole, rfl, rfl, u, p.transfer (edgeGraph K) inK,
      hp.transfer inK, ?_, ?_⟩⟩
    · rw [p.support_transfer]; exact as
    · rw [p.support_transfer]; exact bs

end Inst

end Combined.Draw
