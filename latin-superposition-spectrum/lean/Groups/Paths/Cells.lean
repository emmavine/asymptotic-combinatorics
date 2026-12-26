module

public import Groups.Steps

/-!
# The paths in abelian groups (`PathsAbelian`)

The path of the pair `l` follows the colours `f, d, a, λ, μ, f`. The random choices are one element `η` for each block of a
decomposition into minimal zero-sum blocks, and the elements `f_l`; they are uniform, conditioned on all names being different.
-/

@[expose] public section

namespace Groups.PathsProof

open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## The cyclic order on minimal zero-sum blocks -/

structure Cyc {k : ℕ} (ζ : Fin k → G) (s : Finset (Fin k)) where
  rep : Fin k → Fin k
  off : Fin k → G
  nxt : Fin k → Fin k
  mem : ∀ l ∈ s, nxt l ∈ s
  rep_mem : ∀ l ∈ s, rep l ∈ s
  rep_nxt : ∀ l ∈ s, rep (nxt l) = rep l
  off_nxt : ∀ l ∈ s, off (nxt l) = off l + ζ l
  inj : ∀ l ∈ s, ∀ l' ∈ s, rep l = rep l' → off l = off l' → l = l'
  nxt_inj : ∀ l ∈ s, ∀ l' ∈ s, nxt l = nxt l' → l = l'

theorem cyc_block {k : ℕ} (ζ : Fin k → G) (t : Finset (Fin k)) (ne : t.Nonempty) (z : ∑ l ∈ t, ζ l = 0)
    (min : ∀ u ⊆ t, u.Nonempty → ∑ l ∈ u, ζ l = 0 → u = t) : Nonempty (Cyc ζ t) := by
  set L := t.toList with hL
  have nd : L.Nodup := t.nodup_toList
  have len : L.length = t.card := t.length_toList
  have pos : 0 < L.length := by rw [len]; exact card_pos.2 ne
  obtain ⟨r, hr⟩ := ne
  -- partial sums
  set pre : ℕ → G := fun m => ∑ i ∈ range m, if h : i < L.length then ζ L[i] else 0 with hpre
  have img : ∀ a b : ℕ, a ≤ b → b ≤ L.length → pre b - pre a = ∑ l ∈ (Ico a b).image (fun i =>
      if h : i < L.length then L[i] else r), ζ l := by
    intro a b ab bL
    have inj : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, (if h : i < L.length then L[i] else r) =
        (if h : j < L.length then L[j] else r) → i = j := by
      intro i hi j hj e
      have il : i < L.length := lt_of_lt_of_le (mem_Ico.1 hi).2 bL
      have jl : j < L.length := lt_of_lt_of_le (mem_Ico.1 hj).2 bL
      rw [dif_pos il, dif_pos jl] at e
      exact (nd.getElem_inj_iff).1 e
    rw [sum_image inj]
    simp only [hpre]
    rw [← sum_Ico_eq_sub _ ab]
    refine sum_congr rfl fun i hi => ?_
    have il : i < L.length := lt_of_lt_of_le (mem_Ico.1 hi).2 bL
    rw [dif_pos il, dif_pos il]
  have total : pre L.length = 0 := by
    have e : (Ico 0 L.length).image (fun i => if h : i < L.length then L[i] else r) = t := by
      ext x
      simp only [mem_image, mem_Ico, Nat.zero_le, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [dif_pos hi]
        exact mem_toList.1 (List.getElem_mem hi)
      · intro hx
        obtain ⟨i, hi, q⟩ := List.getElem_of_mem (mem_toList.2 hx)
        exact ⟨i, hi, by rw [dif_pos hi]; exact q⟩
    have h := img 0 L.length (Nat.zero_le _) le_rfl
    rw [e, z] at h
    have p0 : pre 0 = 0 := by simp [hpre]
    rwa [p0, sub_zero] at h
  have distinct : ∀ a b : ℕ, a < b → b < L.length → pre a ≠ pre b := by
    intro a b ab bL e
    set u := (Ico a b).image (fun i => if h : i < L.length then L[i] else r) with hu
    have sub : u ⊆ t := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have il : i < L.length := lt_trans (mem_Ico.1 hi).2 bL
      rw [dif_pos il]
      exact mem_toList.1 (List.getElem_mem il)
    have une : u.Nonempty := (nonempty_Ico.2 ab).image _
    have s : ∑ l ∈ u, ζ l = 0 := by
      rw [← img a b ab.le bL.le, e, sub_self]
    have q := congrArg card (min u sub une s)
    have c : u.card ≤ b - a := card_image_le.trans (by rw [Nat.card_Ico])
    omega
  have idx : ∀ l ∈ t, L.idxOf l < L.length := fun l hl => List.idxOf_lt_length_iff.2 (mem_toList.2 hl)
  have at_ : ∀ l (hl : l ∈ t), L[L.idxOf l]'(idx l hl) = l := fun l hl => List.getElem_idxOf (idx l hl)
  have form : ∀ l (hl : l ∈ t), L.formPerm l = L[(L.idxOf l + 1) % L.length]'(Nat.mod_lt _ pos) := by
    intro l hl
    have := List.formPerm_apply_getElem L nd (L.idxOf l) (idx l hl)
    rwa [at_ l hl] at this
  have formidx : ∀ l ∈ t, L.idxOf (L.formPerm l) = (L.idxOf l + 1) % L.length := by
    intro l hl
    rw [form l hl]
    exact nd.idxOf_getElem _ _
  refine ⟨⟨fun _ => r, fun l => pre (L.idxOf l), L.formPerm, fun l hl => ?_, fun _ _ => hr, fun _ _ => rfl,
    fun l hl => ?_, fun l hl l' hl' _ e => ?_, fun l _ l' _ e => L.formPerm.injective e⟩⟩
  · rw [form l hl]
    exact mem_toList.1 (List.getElem_mem _)
  · show pre (L.idxOf (L.formPerm l)) = pre (L.idxOf l) + ζ l
    rw [formidx l hl]
    have step : pre (L.idxOf l + 1) = pre (L.idxOf l) + ζ l := by
      simp only [hpre]
      rw [sum_range_succ, dif_pos (idx l hl), at_ l hl]
    by_cases q : L.idxOf l + 1 < L.length
    · rw [Nat.mod_eq_of_lt q, step]
    · have e : L.idxOf l + 1 = L.length := by have := idx l hl; omega
      rw [e, Nat.mod_self, ← step, e, total]
      simp [hpre]
  · have a := idx l hl
    have b := idx l' hl'
    have : L.idxOf l = L.idxOf l' := by
      rcases lt_trichotomy (L.idxOf l) (L.idxOf l') with h | h | h
      · exact absurd e (distinct _ _ h b)
      · exact h
      · exact absurd e.symm (distinct _ _ h a)
    have q := at_ l hl
    simp only [this] at q
    rw [← q, at_ l' hl']

theorem cyc_all {k : ℕ} (ζ : Fin k → G) : ∀ s : Finset (Fin k), ∑ l ∈ s, ζ l = 0 → Nonempty (Cyc ζ s) := by
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro z
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨⟨id, fun _ => 0, id, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
        fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
        fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩⟩
    set Z := s.powerset.filter (fun t => t.Nonempty ∧ ∑ l ∈ t, ζ l = 0) with hZ
    have sZ : s ∈ Z := mem_filter.2 ⟨mem_powerset_self _, ne, z⟩
    obtain ⟨t, tZ, tmin⟩ := exists_min_image Z card ⟨s, sZ⟩
    obtain ⟨tp, tne, tz⟩ := mem_filter.1 tZ
    have ts := mem_powerset.1 tp
    obtain ⟨c1⟩ := cyc_block ζ t tne tz fun u ut une uz => by
      have : u ∈ Z := mem_filter.2 ⟨mem_powerset.2 (ut.trans ts), une, uz⟩
      exact eq_of_subset_of_card_le ut (tmin u this)
    have z' : ∑ l ∈ s \ t, ζ l = 0 := by
      have := sum_sdiff (f := ζ) ts
      rwa [tz, add_zero, z] at this
    obtain ⟨c2⟩ := ih (s \ t) (sdiff_ssubset ts tne) z'
    have out : ∀ l ∈ s, l ∉ t → l ∈ s \ t := fun l hl h => mem_sdiff.2 ⟨hl, h⟩
    have back : ∀ l ∈ s \ t, l ∈ s ∧ l ∉ t := fun l hl => mem_sdiff.1 hl
    refine ⟨⟨fun l => if l ∈ t then c1.rep l else c2.rep l, fun l => if l ∈ t then c1.off l else c2.off l,
      fun l => if l ∈ t then c1.nxt l else c2.nxt l, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
      fun l hl => ?_, fun l hl l' hl' => ?_, fun l hl l' hl' => ?_⟩⟩
    · by_cases h : l ∈ t
      · simp only [if_pos h]; exact ts (c1.mem l h)
      · simp only [if_neg h]; exact (back _ (c2.mem l (out l hl h))).1
    · by_cases h : l ∈ t
      · simp only [if_pos h]; exact ts (c1.rep_mem l h)
      · simp only [if_neg h]; exact (back _ (c2.rep_mem l (out l hl h))).1
    · by_cases h : l ∈ t
      · simp only [if_pos h, if_pos (c1.mem l h)]; exact c1.rep_nxt l h
      · simp only [if_neg h, if_neg (back _ (c2.mem l (out l hl h))).2]; exact c2.rep_nxt l (out l hl h)
    · by_cases h : l ∈ t
      · simp only [if_pos h, if_pos (c1.mem l h)]; exact c1.off_nxt l h
      · simp only [if_neg h, if_neg (back _ (c2.mem l (out l hl h))).2]; exact c2.off_nxt l (out l hl h)
    · by_cases h : l ∈ t <;> by_cases h' : l' ∈ t
      · simp only [if_pos h, if_pos h']; exact c1.inj l h l' h'
      · simp only [if_pos h, if_neg h']
        intro e _
        exact absurd (c1.rep_mem l h) (e ▸ (back _ (c2.rep_mem l' (out l' hl' h'))).2)
      · simp only [if_neg h, if_pos h']
        intro e _
        exact absurd (c1.rep_mem l' h') (e ▸ (back _ (c2.rep_mem l (out l hl h))).2)
      · simp only [if_neg h, if_neg h']; exact c2.inj l (out l hl h) l' (out l' hl' h')
    · by_cases h : l ∈ t <;> by_cases h' : l' ∈ t
      · simp only [if_pos h, if_pos h']; exact c1.nxt_inj l h l' h'
      · simp only [if_pos h, if_neg h']
        intro e
        exact absurd (c1.mem l h) (e ▸ (back _ (c2.mem l' (out l' hl' h'))).2)
      · simp only [if_neg h, if_pos h']
        intro e
        exact absurd (c1.mem l' h') (e ▸ (back _ (c2.mem l (out l hl h))).2)
      · simp only [if_neg h, if_neg h']; exact c2.nxt_inj l (out l hl h) l' (out l' hl' h')

/-! ## Counting -/

theorem count_one {T : Type} [Fintype T] [DecidableEq T] (i : T) (g : (T → G) → G)
    (ind : ∀ ω z, g (Function.update ω i z) = g ω) :
    (univ.filter fun ω : T → G => ω i = g ω).card * Fintype.card G = Fintype.card (T → G) := by
  rw [← card_univ (α := G), ← card_product, ← card_univ (α := T → G)]
  refine card_bij' (fun p _ => Function.update p.1 i p.2) (fun ω _ => (Function.update ω i (g ω), ω i))
    (fun _ _ => mem_univ _) (fun ω _ => ?_) (fun p hp => ?_) (fun ω _ => ?_)
  · refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩
    show Function.update ω i (g ω) i = g (Function.update ω i (g ω))
    rw [Function.update_self, ind]
  · have h := (mem_filter.1 (mem_product.1 hp).1).2
    refine Prod.ext ?_ ?_
    · simp only [ind, Function.update_idem]
      rw [← h, Function.update_eq_self]
    · simp
  · simp

theorem count_two {T : Type} [Fintype T] [DecidableEq T] (i j : T) (ne : i ≠ j) (z z' : G) :
    (univ.filter fun ω : T → G => ω i = z ∧ ω j = z').card * Fintype.card G ^ 2 = Fintype.card (T → G) := by
  have a := count_one (T := T) j (fun _ => z') fun _ _ => rfl
  have b : (univ.filter fun ω : T → G => ω i = z ∧ ω j = z').card * Fintype.card G =
      (univ.filter fun ω : T → G => ω j = z').card := by
    rw [← card_univ (α := G), ← card_product]
    refine card_bij' (fun p _ => Function.update p.1 i p.2) (fun ω _ => (Function.update ω i z, ω i))
      (fun p hp => ?_) (fun ω hω => ?_) (fun p hp => ?_) (fun ω _ => ?_)
    · have h := (mem_filter.1 (mem_product.1 hp).1).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show Function.update p.1 i p.2 j = z'
      rw [Function.update_of_ne ne.symm]; exact h.2
    · have h := (mem_filter.1 hω).2
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, Function.update_self _ _ _, ?_⟩, mem_univ _⟩
      show Function.update ω i z j = z'
      rw [Function.update_of_ne ne.symm]; exact h
    · have h := (mem_filter.1 (mem_product.1 hp).1).2
      refine Prod.ext ?_ ?_
      · simp only [Function.update_idem]
        rw [← h.1, Function.update_eq_self]
      · simp
    · simp
  rw [sq, ← mul_assoc, b, a]

/-! ## The paths -/

section Construction

variable {k : ℕ} (e f : Fin k → (abModel G).Cell) (s : Fin k → Fin 3)

/-- The other side. -/
def oth (s : Fin 3) : Fin 3 := if s = 0 then 1 else 0

/-- The cell with the name `p` on the side `s` and the name `q` on the other side. -/
def mk (s : Fin 3) (p q : G) : G × G := if s = 0 then (p, q) else (q, p)

def nam (c : G × G) : Fin 3 → G := ![c.1, c.2, c.1 + c.2]

theorem na_eq (c : (abModel G).Cell) (κ : Fin 3) : (abModel G).na c κ = nam c κ := rfl

theorem nam_two (s : Fin 3) (p q : G) : nam (mk s p q) 2 = p + q := by
  unfold nam mk
  split_ifs
  · rfl
  · exact add_comm _ _

theorem nam_s {s : Fin 3} (hs : s ≠ 2) (p q : G) : nam (mk s p q) s = p := by
  unfold nam mk
  fin_cases s <;> simp_all

theorem nam_o {s : Fin 3} (hs : s ≠ 2) (p q : G) : nam (mk s p q) (oth s) = q := by
  unfold nam mk oth
  fin_cases s <;> simp_all

theorem mk_nam {s : Fin 3} (hs : s ≠ 2) (c : G × G) : mk s (nam c s) (nam c (oth s)) = c := by
  unfold nam mk oth
  fin_cases s <;> simp_all

theorem kinds {s κ : Fin 3} (hs : s ≠ 2) (hκ : κ ≠ 2) : κ = s ∨ κ = oth s := by
  unfold oth
  revert hs hκ; revert s κ; decide

theorem oth_ne {s : Fin 3} (hs : s ≠ 2) : oth s ≠ s ∧ oth s ≠ 2 := by
  unfold oth
  revert hs; revert s; decide

/-- The given names. -/
def xx (l : Fin k) : G := nam (e l) (s l)
def yy (l : Fin k) : G := nam (f l) (s l)
def uu (l : Fin k) : G := nam (e l) (oth (s l))
def vv (l : Fin k) : G := nam (f l) (oth (s l))
def aa (l : Fin k) : G := nam (e l) 2
def dd (l : Fin k) : G := nam (f l) 2
def zz (l : Fin k) : G := xx e s l - yy f s l

variable (Z : Cyc (zz e f s) univ)

abbrev Om (G : Type) (k : ℕ) := Fin k ⊕ Fin k → G

def lam (ω : Om G k) (l : Fin k) : G := ω (.inl (Z.rep l)) - Z.off l
def ff (ω : Om G k) (l : Fin k) : G := ω (.inr l)

/-- The given vertex names `x, y, u, v`. -/
def FF (r : Fin k × Fin 4) : Fin 3 × G :=
  ![(s r.1, xx e s r.1), (s r.1, yy f s r.1), (oth (s r.1), uu e s r.1), (oth (s r.1), vv f s r.1)] r.2

/-- The five inner vertices: sign of `f` and the rest. -/
def sg (t : Fin 5) : Bool := ![true, false, true, false, true] t

def RR (ω : Om G k) (p : Fin k × Fin 5) : G :=
  ![-uu e s p.1, dd f p.1 + uu e s p.1, aa e p.1 - dd f p.1 - uu e s p.1,
    lam e f s Z ω p.1 - aa e p.1 + dd f p.1 + uu e s p.1, -vv f s p.1] p.2

def ww (ω : Om G k) (p : Fin k × Fin 5) : G := (if sg p.2 then ff ω p.1 else -ff ω p.1) + RR e f s Z ω p

def side (p : Fin k × Fin 5) : Fin 3 := if sg p.2 then s p.1 else oth (s p.1)

def NN (ω : Om G k) (p : Fin k × Fin 5) : Fin 3 × G := (side s p, ww e f s Z ω p)

/-- The colours `a, d, λ, f`. -/
def CC (ω : Om G k) (q : Fin k × Fin 4) : G := ![aa e q.1, dd f q.1, lam e f s Z ω q.1, ff ω q.1] q.2

structure Good (ω : Om G k) : Prop where
  inner : ∀ p p', NN e f s Z ω p = NN e f s Z ω p' → p = p'
  given : ∀ p r, NN e f s Z ω p ≠ FF e f s r
  col : ∀ q q', CC e f s Z ω q = CC e f s Z ω q' → q = q'

/-- The vertex names of the cells. -/
def W (ω : Om G k) : (Fin k × Fin 4) ⊕ (Fin k × Fin 5) → Fin 3 × G := Sum.elim (FF e f s) (NN e f s Z ω)

/-- The hypotheses on the initial cells. -/
structure Hyps : Prop where
  s2 : ∀ l, s l ≠ 2
  inj : ∀ κ : Fin 3, Function.Injective (Sum.elim (fun l => nam (e l) κ) fun l => nam (f l) κ)
  sum : ∑ l, zz e f s l = 0

variable {e f s}

theorem ne_ef (H : Hyps e f s) (κ : Fin 3) (l l' : Fin k) : nam (e l) κ ≠ nam (f l') κ := fun h => by
  have := H.inj κ (a₁ := .inl l) (a₂ := .inr l') h
  cases this

theorem inj_e (H : Hyps e f s) (κ : Fin 3) {l l' : Fin k} (h : nam (e l) κ = nam (e l') κ) : l = l' :=
  Sum.inl.inj (H.inj κ (a₁ := .inl l) (a₂ := .inl l') h)

theorem inj_f (H : Hyps e f s) (κ : Fin 3) {l l' : Fin k} (h : nam (f l) κ = nam (f l') κ) : l = l' :=
  Sum.inr.inj (H.inj κ (a₁ := .inr l) (a₂ := .inr l') h)

theorem FF_inj (H : Hyps e f s) : Function.Injective (FF e f s) := by
  rintro ⟨l, i⟩ ⟨l', j⟩ h
  have o := fun l => oth_ne (H.s2 l)
  have key : ∀ (m m' : Fin k) (c c' : Fin k → (abModel G).Cell) (σ σ' : Fin 3),
      ((σ, nam (c m) σ) : Fin 3 × G) = (σ', nam (c' m') σ') → σ = σ' ∧ nam (c m) σ = nam (c' m') σ := by
    intro m m' c c' σ σ' q
    obtain ⟨a, b⟩ := Prod.mk.inj q
    exact ⟨a, by rw [b, a]⟩
  have so : ∀ l l' : Fin k, l = l' → s l ≠ oth (s l') := fun l l' q h => (o l').1 (by rw [← h, q])
  fin_cases i <;> fin_cases j <;> simp [FF, xx, yy, uu, vv] at h ⊢
  all_goals obtain ⟨h1, h2⟩ := h
  all_goals rw [← h1] at h2
  · exact inj_e H _ h2
  · exact ne_ef H _ _ _ h2
  · exact so _ _ (inj_e H _ h2) h1
  · exact ne_ef H _ _ _ h2
  · exact ne_ef H _ _ _ h2.symm
  · exact inj_f H _ h2
  · exact ne_ef H _ _ _ h2.symm
  · exact so _ _ (inj_f H _ h2) h1
  · exact so _ _ (inj_e H _ h2).symm h1.symm
  · exact ne_ef H _ _ _ h2
  · exact inj_e H _ h2
  · exact ne_ef H _ _ _ h2
  · exact ne_ef H _ _ _ h2.symm
  · exact so _ _ (inj_f H _ h2).symm h1.symm
  · exact ne_ef H _ _ _ h2.symm
  · exact inj_f H _ h2

theorem W_inj (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) : Function.Injective (W e f s Z ω) := by
  rintro (a | a) (b | b) h
  · exact congrArg _ (FF_inj H h)
  · exact absurd h.symm (g.given b a)
  · exact absurd h (g.given a b)
  · exact congrArg _ (g.inner a b h)

/-- The six cells of the path of the pair `l`. -/
def cell (ω : Om G k) (l : Fin k) (j : Fin 6) : G × G :=
  let w := fun t => ww e f s Z ω (l, t)
  ![mk (s l) (w 0) (uu e s l), mk (s l) (w 0) (w 1), mk (s l) (w 2) (w 1), mk (s l) (w 2) (w 3),
    mk (s l) (w 4) (w 3), mk (s l) (w 4) (vv f s l)] j

/-- The two matchings: the initial cells and the even, resp. odd, cells. -/
def left (ω : Om G k) (i : Fin k × Fin 4) : G × G := ![e i.1, cell Z ω i.1 1, cell Z ω i.1 3, cell Z ω i.1 5] i.2
def right (ω : Om G k) (i : Fin k × Fin 4) : G × G := ![f i.1, cell Z ω i.1 0, cell Z ω i.1 2, cell Z ω i.1 4] i.2

def slotL (s : Fin k → Fin 3) (κ : Fin 3) (i : Fin k × Fin 4) : (Fin k × Fin 4) ⊕ (Fin k × Fin 5) :=
  if κ = s i.1 then ![.inl (i.1, 0), .inr (i.1, 0), .inr (i.1, 2), .inr (i.1, 4)] i.2
  else ![.inl (i.1, 2), .inr (i.1, 1), .inr (i.1, 3), .inl (i.1, 3)] i.2

def slotR (s : Fin k → Fin 3) (κ : Fin 3) (i : Fin k × Fin 4) : (Fin k × Fin 4) ⊕ (Fin k × Fin 5) :=
  if κ = s i.1 then ![.inl (i.1, 1), .inr (i.1, 0), .inr (i.1, 2), .inr (i.1, 4)] i.2
  else ![.inl (i.1, 3), .inl (i.1, 2), .inr (i.1, 1), .inr (i.1, 3)] i.2

variable (e f s)
def colL (ω : Om G k) (i : Fin k × Fin 4) : G := ![aa e i.1, dd f i.1, lam e f s Z ω i.1, ff ω i.1] i.2
def colR (ω : Om G k) (i : Fin k × Fin 4) : G := ![dd f i.1, ff ω i.1, aa e i.1, lam e f s Z ω (Z.nxt i.1)] i.2
variable {e f s}

theorem lam_nxt (ω : Om G k) (l : Fin k) : lam e f s Z ω (Z.nxt l) = lam e f s Z ω l - zz e f s l := by
  unfold lam
  rw [Z.rep_nxt l (mem_univ _), Z.off_nxt l (mem_univ _)]
  abel

theorem cell_names (H : Hyps e f s) (ω : Om G k) (l : Fin k) :
    ww e f s Z ω (l, 0) + uu e s l = ff ω l ∧ ww e f s Z ω (l, 0) + ww e f s Z ω (l, 1) = dd f l ∧
    ww e f s Z ω (l, 2) + ww e f s Z ω (l, 1) = aa e l ∧
    ww e f s Z ω (l, 2) + ww e f s Z ω (l, 3) = lam e f s Z ω l ∧
    ww e f s Z ω (l, 4) + ww e f s Z ω (l, 3) = lam e f s Z ω (Z.nxt l) ∧ ww e f s Z ω (l, 4) + vv f s l = ff ω l := by
  have a : aa e l = xx e s l + uu e s l := by
    unfold aa xx uu
    rw [← nam_two (s l), mk_nam (H.s2 l)]
  have d : dd f l = yy f s l + vv f s l := by
    unfold dd yy vv
    rw [← nam_two (s l), mk_nam (H.s2 l)]
  have w0 : ww e f s Z ω (l, 0) = ff ω l - uu e s l := by simp [ww, sg, RR, sub_eq_add_neg]
  have w1 : ww e f s Z ω (l, 1) = -ff ω l + (dd f l + uu e s l) := by simp [ww, sg, RR]
  have w2 : ww e f s Z ω (l, 2) = ff ω l + (aa e l - dd f l - uu e s l) := by simp [ww, sg, RR]
  have w3 : ww e f s Z ω (l, 3) = -ff ω l + (lam e f s Z ω l - aa e l + dd f l + uu e s l) := by simp [ww, sg, RR]
  have w4 : ww e f s Z ω (l, 4) = ff ω l - vv f s l := by simp [ww, sg, RR, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w0]; abel
  · rw [w0, w1]; abel
  · rw [w2, w1]; abel
  · rw [w2, w3]; abel
  · rw [w4, w3, lam_nxt, zz, a, d]; abel
  · rw [w4]; abel

/-- The names of the cells of the two matchings. -/
theorem nam_left (H : Hyps e f s) (ω : Om G k) (i : Fin k × Fin 4) :
    (∀ κ : Fin 3, κ ≠ 2 → W e f s Z ω (slotL s κ i) = (κ, nam (left Z ω i) κ)) ∧
      nam (left Z ω i) 2 = colL e f s Z ω i := by
  obtain ⟨l, j⟩ := i
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cell_names Z H ω l
  have h2 := H.s2 l
  constructor
  · intro κ hκ
    rcases kinds h2 hκ with rfl | rfl
    · fin_cases j <;> simp [slotL, left, cell, W, FF, NN, side, sg, nam_s h2, xx]
    · have o := (oth_ne h2).1
      fin_cases j <;> simp [slotL, o, left, cell, W, FF, NN, side, sg, nam_o h2, uu, vv]
  · fin_cases j <;> simp [left, cell, colL, nam_two, c1, c3, c5, aa]

theorem nam_right (H : Hyps e f s) (ω : Om G k) (i : Fin k × Fin 4) :
    (∀ κ : Fin 3, κ ≠ 2 → W e f s Z ω (slotR s κ i) = (κ, nam (right Z ω i) κ)) ∧
      nam (right Z ω i) 2 = colR e f s Z ω i := by
  obtain ⟨l, j⟩ := i
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cell_names Z H ω l
  have h2 := H.s2 l
  constructor
  · intro κ hκ
    rcases kinds h2 hκ with rfl | rfl
    · fin_cases j <;> simp [slotR, right, cell, W, FF, NN, side, sg, nam_s h2, yy]
    · have o := (oth_ne h2).1
      fin_cases j <;> simp [slotR, o, right, cell, W, FF, NN, side, sg, nam_o h2, uu, vv]
  · fin_cases j <;> simp [right, cell, colR, nam_two, c0, c2, c4, dd]

theorem slotL_fst (κ : Fin 3) (i : Fin k × Fin 4) : Sum.elim Prod.fst Prod.fst (slotL s κ i) = i.1 := by
  obtain ⟨l, j⟩ := i
  unfold slotL
  split_ifs <;> fin_cases j <;> rfl

theorem slotL_inj (H : Hyps e f s) {κ : Fin 3} (hκ : κ ≠ 2) : Function.Injective (slotL s κ) := by
  rintro ⟨l, i⟩ ⟨l', j⟩ h
  have ll : l = l' := by
    have p := congrArg (Sum.elim Prod.fst Prod.fst) h
    rwa [slotL_fst, slotL_fst] at p
  unfold slotL at h
  subst ll
  by_cases a : κ = s l <;> simp only [a, if_true, if_false] at h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢

theorem slotR_fst (κ : Fin 3) (i : Fin k × Fin 4) : Sum.elim Prod.fst Prod.fst (slotR s κ i) = i.1 := by
  obtain ⟨l, j⟩ := i
  unfold slotR
  split_ifs <;> fin_cases j <;> rfl

theorem slotR_inj (H : Hyps e f s) {κ : Fin 3} (hκ : κ ≠ 2) : Function.Injective (slotR s κ) := by
  rintro ⟨l, i⟩ ⟨l', j⟩ h
  have ll : l = l' := by
    have p := congrArg (Sum.elim Prod.fst Prod.fst) h
    rwa [slotR_fst, slotR_fst] at p
  unfold slotR at h
  subst ll
  by_cases a : κ = s l <;> simp only [a, if_true, if_false] at h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢

theorem colL_inj (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) : Function.Injective (colL e f s Z ω) :=
  fun i j h => g.col i j h

theorem colR_inj (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) : Function.Injective (colR e f s Z ω) := by
  set τ : Fin k × Fin 4 → Fin k × Fin 4 := fun i =>
    ![(i.1, 1), (i.1, 3), (i.1, 0), (Z.nxt i.1, 2)] i.2 with hτ
  have c : ∀ i, colR e f s Z ω i = CC e f s Z ω (τ i) := by
    rintro ⟨l, j⟩
    fin_cases j <;> simp [colR, CC, hτ]
  have inj : Function.Injective τ := by
    rintro ⟨l, i⟩ ⟨l', j⟩ h
    fin_cases i <;> fin_cases j <;> simp [hτ] at h ⊢
    all_goals first
      | exact h
      | exact Z.nxt_inj l (mem_univ _) l' (mem_univ _) h
  intro i j h
  rw [c, c] at h
  exact inj (g.col _ _ h)

/-- The odd and the even cells. -/
def OO (ω : Om G k) : Finset (G × G) := univ.image fun p : Fin k × Fin 3 => cell (e := e) (f := f) (s := s) Z ω p.1 (![0, 2, 4] p.2)
def II (ω : Om G k) : Finset (G × G) := univ.image fun p : Fin k × Fin 3 => cell (e := e) (f := f) (s := s) Z ω p.1 (![1, 3, 5] p.2)

theorem matching_image {T : Type} [Fintype T] [DecidableEq T] (g : T → G × G)
    (inj : ∀ κ : Fin 3, Function.Injective fun i => nam (g i) κ) :
    (abModel G).Matching (univ.image g) ∧
      ∀ v : (abModel G).Nam, (abModel G).deg (univ.image g) v = (univ.filter fun i => nam (g i) v.1 = v.2).card := by
  have gi : Function.Injective g := fun a b h => inj 0 (show nam (g a) 0 = nam (g b) 0 by rw [h])
  have d : ∀ v : (abModel G).Nam, (abModel G).deg (univ.image g) v = (univ.filter fun i => nam (g i) v.1 = v.2).card := by
    intro v
    unfold Model.deg
    rw [filter_image, card_image_of_injective _ gi]
    rfl
  refine ⟨fun v => ?_, d⟩
  rw [d]
  refine card_le_one.2 fun a ha b hb => inj v.1 ?_
  exact (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm

theorem inj_left (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) (κ : Fin 3) :
    Function.Injective fun i => nam (left Z ω i) κ := by
  intro i j h
  simp only at h
  by_cases hκ : κ = 2
  · subst hκ
    rw [(nam_left Z H ω i).2, (nam_left Z H ω j).2] at h
    exact colL_inj Z H g h
  · refine slotL_inj H hκ (W_inj Z H g ?_)
    rw [(nam_left Z H ω i).1 κ hκ, (nam_left Z H ω j).1 κ hκ, h]

theorem inj_right (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) (κ : Fin 3) :
    Function.Injective fun i => nam (right Z ω i) κ := by
  intro i j h
  simp only at h
  by_cases hκ : κ = 2
  · subst hκ
    rw [(nam_right Z H ω i).2, (nam_right Z H ω j).2] at h
    exact colR_inj Z H g h
  · refine slotR_inj H hκ (W_inj Z H g ?_)
    rw [(nam_right Z H ω i).1 κ hκ, (nam_right Z H ω j).1 κ hκ, h]

theorem union_left (ω : Om G k) : univ.image e ∪ II (e := e) (f := f) (s := s) Z ω = univ.image (left Z ω) := by
  ext c
  simp only [II, mem_union, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨l, h⟩ | ⟨l, t, h⟩)
    · exact ⟨l, 0, h⟩
    · fin_cases t
      · exact ⟨l, 1, h⟩
      · exact ⟨l, 2, h⟩
      · exact ⟨l, 3, h⟩
  · rintro ⟨l, j, h⟩
    fin_cases j
    · exact Or.inl ⟨l, h⟩
    · exact Or.inr ⟨l, 0, h⟩
    · exact Or.inr ⟨l, 1, h⟩
    · exact Or.inr ⟨l, 2, h⟩

theorem union_right (ω : Om G k) : univ.image f ∪ OO (e := e) (f := f) (s := s) Z ω = univ.image (right Z ω) := by
  ext c
  simp only [OO, mem_union, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨l, h⟩ | ⟨l, t, h⟩)
    · exact ⟨l, 0, h⟩
    · fin_cases t
      · exact ⟨l, 1, h⟩
      · exact ⟨l, 2, h⟩
      · exact ⟨l, 3, h⟩
  · rintro ⟨l, j, h⟩
    fin_cases j
    · exact Or.inl ⟨l, h⟩
    · exact Or.inr ⟨l, 0, h⟩
    · exact Or.inr ⟨l, 1, h⟩
    · exact Or.inr ⟨l, 2, h⟩

theorem realises (H : Hyps e f s) {ω : Om G k} (g : Good e f s Z ω) :
    Realises (abModel G) e f s (OO (e := e) (f := f) (s := s) Z ω) (II (e := e) (f := f) (s := s) Z ω) := by
  have L := matching_image (left Z ω) (inj_left Z H g)
  have R := matching_image (right Z ω) (inj_right Z H g)
  have eI : ∀ c ∈ II (e := e) (f := f) (s := s) Z ω, ∃ i : Fin k × Fin 4, i.2 ≠ 0 ∧ left Z ω i = c := by
    intro c hc
    obtain ⟨⟨l, t⟩, -, rfl⟩ := mem_image.1 hc
    refine ⟨(l, t.succ), Fin.succ_ne_zero _, ?_⟩
    fin_cases t <;> rfl
  have eO : ∀ c ∈ OO (e := e) (f := f) (s := s) Z ω, ∃ i : Fin k × Fin 4, i.2 ≠ 0 ∧ right Z ω i = c := by
    intro c hc
    obtain ⟨⟨l, t⟩, -, rfl⟩ := mem_image.1 hc
    refine ⟨(l, t.succ), Fin.succ_ne_zero _, ?_⟩
    fin_cases t <;> rfl
  -- a cell of the first matching is not a cell of the second one
  have cross : ∀ i j : Fin k × Fin 4, left Z ω i = right Z ω j → i.2 ≠ 0 → j.2 = 0 := by
    intro i j h hi
    by_contra hj
    obtain ⟨l, i⟩ := i
    obtain ⟨l', j⟩ := j
    have eq : ∀ κ : Fin 3, κ ≠ 2 → slotL s κ (l, i) = slotR s κ (l', j) := by
      intro κ hκ
      refine W_inj Z H g ?_
      rw [(nam_left Z H ω _).1 κ hκ, (nam_right Z H ω _).1 κ hκ, h]
    have a := eq (s l) (H.s2 l)
    have b := eq (oth (s l)) (oth_ne (H.s2 l)).2
    unfold slotL slotR at a b
    rw [if_pos rfl] at a
    rw [if_neg (oth_ne (H.s2 l)).1] at b
    have ll : l = l' := by
      (try split_ifs at a) <;> fin_cases i <;> fin_cases j <;> simp at a hi hj <;> exact a
    subst ll
    rw [if_pos rfl] at a
    rw [if_neg (oth_ne (H.s2 l)).1] at b
    fin_cases i <;> fin_cases j <;> simp at a b hi hj
  have xin : ∀ l, e l ∉ OO (e := e) (f := f) (s := s) Z ω := by
    intro l hl
    obtain ⟨⟨l', j⟩, hj, h⟩ := eO _ hl
    have q : W e f s Z ω (slotR s (s l) (l', j)) = W e f s Z ω (.inl (l, 0)) := by
      rw [(nam_right Z H ω _).1 _ (H.s2 l), h]
      rfl
    have := W_inj Z H g q
    unfold slotR at this
    (try split_ifs at this) <;> fin_cases j <;> simp at this hj
  have yin : ∀ l, f l ∉ II (e := e) (f := f) (s := s) Z ω := by
    intro l hl
    obtain ⟨⟨l', j⟩, hj, h⟩ := eI _ hl
    have q : W e f s Z ω (slotL s (s l) (l', j)) = W e f s Z ω (.inl (l, 1)) := by
      rw [(nam_left Z H ω _).1 _ (H.s2 l), h]
      rfl
    have := W_inj Z H g q
    unfold slotL at this
    (try split_ifs at this) <;> fin_cases j <;> simp at this hj
  have gl : Function.Injective (left (e := e) (f := f) (s := s) Z ω) := fun a b h =>
    inj_left Z H g 0 (show nam (left Z ω a) 0 = nam (left Z ω b) 0 by rw [h])
  have gr : Function.Injective (right (e := e) (f := f) (s := s) Z ω) := fun a b h =>
    inj_right Z H g 0 (show nam (right Z ω a) 0 = nam (right Z ω b) 0 by rw [h])
  refine ⟨?_, fun l => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro c hO hI
    obtain ⟨i, hi, a⟩ := eI c hI
    obtain ⟨j, hj, b⟩ := eO c hO
    exact hj (cross i j (a.trans b.symm) hi)
  · rw [mem_union, not_or]
    refine ⟨xin l, fun h => ?_⟩
    obtain ⟨i, hi, a⟩ := eI _ h
    exact hi (congrArg Prod.snd (gl (a₁ := i) (a₂ := (l, 0)) a))
  · rw [mem_union, not_or]
    refine ⟨fun h => ?_, yin l⟩
    obtain ⟨i, hi, a⟩ := eO _ h
    exact hi (congrArg Prod.snd (gr (a₁ := i) (a₂ := (l, 0)) a))
  · rw [union_left]; exact L.1
  · rw [union_right]; exact R.1
  · intro v
    rw [union_left, union_right, L.2, R.2]
    have split : ∀ (g' : Fin k × Fin 4 → G × G),
        ((univ.filter fun i => nam (g' i) v.1 = v.2).card : ℤ) =
          ∑ l, ∑ j, if nam (g' (l, j)) v.1 = v.2 then (1 : ℤ) else 0 := by
      intro g'
      rw [← Fintype.sum_prod_type' (f := fun l j => if nam (g' (l, j)) v.1 = v.2 then (1 : ℤ) else 0), sum_boole]
    rw [split, split, ← sum_sub_distrib]
    by_cases hv : v.1 = 2
    · have z : ∀ l, (((if v = (s l, (abModel G).na (e l) (s l)) then (1 : ℤ) else 0) -
          if v = (s l, (abModel G).na (f l) (s l)) then 1 else 0)) = 0 := by
        intro l
        have q : ∀ w, v ≠ (s l, w) := fun w h => H.s2 l (by rw [← hv, h])
        rw [if_neg (q _), if_neg (q _), sub_self]
      rw [sum_congr rfl fun l _ => z l, sum_const_zero, sum_sub_distrib, sub_eq_zero]
      have a : ∑ l, ∑ j, (if nam (left Z ω (l, j)) v.1 = v.2 then (1 : ℤ) else 0) =
          ∑ l : Fin k, ((if aa e l = v.2 then (1 : ℤ) else 0) + (if dd f l = v.2 then 1 else 0) +
            (if lam e f s Z ω l = v.2 then 1 else 0) + if ff ω l = v.2 then 1 else 0) := by
        refine sum_congr rfl fun l _ => ?_
        rw [hv]
        simp only [Fin.sum_univ_four, (nam_left Z H ω _).2]
        rfl
      have b : ∑ l, ∑ j, (if nam (right Z ω (l, j)) v.1 = v.2 then (1 : ℤ) else 0) =
          ∑ l : Fin k, ((if dd f l = v.2 then (1 : ℤ) else 0) + (if ff ω l = v.2 then 1 else 0) +
            (if aa e l = v.2 then 1 else 0) + if lam e f s Z ω (Z.nxt l) = v.2 then 1 else 0) := by
        refine sum_congr rfl fun l _ => ?_
        rw [hv]
        simp only [Fin.sum_univ_four, (nam_right Z H ω _).2]
        rfl
      rw [a, b]
      simp only [sum_add_distrib]
      have bij : Function.Bijective Z.nxt := Finite.injective_iff_bijective.1 fun x y h =>
        Z.nxt_inj x (mem_univ _) y (mem_univ _) h
      rw [bij.sum_comp fun l => if lam e f s Z ω l = v.2 then (1 : ℤ) else 0]
      ring
    · refine sum_congr rfl fun l _ => ?_
      have h2 := H.s2 l
      have a : ∀ i, (if nam (left (e := e) (f := f) (s := s) Z ω i) v.1 = v.2 then (1 : ℤ) else 0) =
          if W e f s Z ω (slotL s v.1 i) = v then 1 else 0 := by
        intro i
        rw [(nam_left Z H ω i).1 _ hv]
        simp [Prod.ext_iff]
      have b : ∀ i, (if nam (right (e := e) (f := f) (s := s) Z ω i) v.1 = v.2 then (1 : ℤ) else 0) =
          if W e f s Z ω (slotR s v.1 i) = v then 1 else 0 := by
        intro i
        rw [(nam_right Z H ω i).1 _ hv]
        simp [Prod.ext_iff]
      simp only [a, b, Fin.sum_univ_four]
      have p : (abModel G).na (e l) (s l) = xx e s l := rfl
      have q : (abModel G).na (f l) (s l) = yy f s l := rfl
      rw [p, q]
      rcases kinds h2 hv with c | c
      · have x : W e f s Z ω (.inl (l, 0)) = (s l, xx e s l) := rfl
        have y : W e f s Z ω (.inl (l, 1)) = (s l, yy f s l) := rfl
        simp only [slotL, slotR, if_pos c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, x, y, eq_comm (a := v)]
        ring
      · have c' : v.1 ≠ s l := c ▸ (oth_ne h2).1
        have n : ∀ w, v ≠ (s l, w) := fun w h => c' (by rw [h])
        rw [if_neg (n _), if_neg (n _), sub_self]
        simp only [slotL, slotR, if_neg c', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        ring

end Construction

end Groups.PathsProof
