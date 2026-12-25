module

public import IndepPos.Pair.GammaGap
public import IndepPos.Pick

/-!
# The random partial matching (general case)

Same idea as `IndepPos/Pick.lean`. In both cases the changed vertex is the first term of the sequence which lies in a given
set `T`, is mobile, and is not adjacent to a previous term (`first`); the exception is a link, given by the first term.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Pack

variable {s : Pack V} {m : ℕ}

open Setup (dr)

/-- `v i` is in `T`, mobile at `S`, and not adjacent to the previous terms. -/
def ok (s : Pack V) (T : Finset V) (v : Fin (m + 1) → V) (S : Finset V) (i : Fin (m + 1)) : Prop :=
  v i ∈ T ∧ v i ∈ s.mob S ∧ ∀ j < i, ¬ s.H.Adj (v j) (v i)

/-- `x` is the first such term. -/
def first (s : Pack V) (T : Finset V) (v : Fin (m + 1) → V) (S : Finset V) (x : V) : Prop :=
  ∃ i, v i = x ∧ s.ok T v S i ∧ ∀ j < i, ¬ s.ok T v S j

/-- `p` is outside `R` and has no neighbour in `S` outside `R`. -/
def free (s : Pack V) (S : Finset V) (p : V) : Prop := p ∉ s.R ∧ ∀ a ∈ S, a ∉ s.R → ¬ s.H.Adj p a

instance (S : Finset V) : DecidablePred (s.free S) := fun p => by unfold free; infer_instance

/-- Elements of `R` which may be changed when `p` is the first term. -/
def target (s : Pack V) (S : Finset V) (p : V) : Finset V := if s.free S p then s.jj S p else s.kept S

/-- `S` is matched with `tog x S`. -/
def Pick (s : Pack V) (v : Fin (m + 1) → V) (S : Finset V) (x : V) : Prop :=
  (s.sz (S \ dr v) < 2 ^ s.θ ∧ s.first univ v S x) ∨ (2 ^ s.θ ≤ s.sz (S \ dr v) ∧
    ((s.link S (v 0) ∧ x = v 0) ∨ (¬ s.link S (v 0) ∧ s.first (s.target S (v 0)) v S x)))

lemma target_subset (hs : s.Good) (S : Finset V) (p : V) : s.target S p ⊆ s.kept S := by
  unfold target; split_ifs
  · exact hs.jj_sub S p
  · exact subset_rfl

lemma link_iff {S : Finset V} {p : V} : s.link S p ↔ s.free S p ∧ S ∩ s.R ⊆ s.target S p := by
  unfold link free target
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by rw [if_pos ⟨h1, h2⟩]; exact h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [if_pos ⟨h1, h2⟩] at h3
    exact ⟨h1, h2, h3⟩

lemma first_unique {T : Finset V} {v : Fin (m + 1) → V} {S : Finset V} {x y : V} (hx : s.first T v S x)
    (hy : s.first T v S y) : x = y := by
  obtain ⟨i, rfl, hi, hi'⟩ := hx
  obtain ⟨j, rfl, hj, hj'⟩ := hy
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd hi (hj' i hij)
  · rfl
  · exact absurd hj (hi' j hij)

lemma first_symm {T : Finset V} {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.first T v S x) :
    s.first T v (tog x S) x := by
  obtain ⟨i, rfl, ⟨h1, h2, h3⟩, hi'⟩ := hx
  refine ⟨i, rfl, ⟨h1, mob_tog_self.2 h2, h3⟩, fun j hj hc => hi' j hj ⟨hc.1, ?_, hc.2.2⟩⟩
  exact (mob_tog_of_not_adj (h3 j hj)).1 hc.2.1

lemma first_mem {T : Finset V} {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.first T v S x) :
    x ∈ T ∧ x ∈ s.mob S ∧ x ∈ dr v := by
  obtain ⟨i, rfl, ⟨h1, h2, -⟩, -⟩ := hx
  exact ⟨h1, h2, Setup.mem_dr v i⟩

lemma Pick.unique {v : Fin (m + 1) → V} {S : Finset V} {x y : V} (hx : s.Pick v S x) (hy : s.Pick v S y) :
    x = y := by
  rcases hx with ⟨h, hx⟩ | ⟨h, hx⟩ <;> rcases hy with ⟨h', hy⟩ | ⟨h', hy⟩
  · exact first_unique hx hy
  · exact absurd h (not_lt.2 h')
  · exact absurd h' (not_lt.2 h)
  · rcases hx with ⟨h1, rfl⟩ | ⟨h1, hx⟩ <;> rcases hy with ⟨h2, rfl⟩ | ⟨h2, hy⟩
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · exact first_unique hx hy

lemma Pick.mem_dr {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) : x ∈ dr v := by
  rcases hx with ⟨-, h⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, h⟩⟩
  · exact (first_mem h).2.2
  · exact Setup.mem_dr v _
  · exact (first_mem h).2.2

lemma free_congr {S S' : Finset V} (h : ∀ a ∉ s.R, a ∈ S ↔ a ∈ S') (p : V) : s.free S p ↔ s.free S' p := by
  unfold free
  refine and_congr_right fun _ => ⟨fun H a ha haR => H a ((h a haR).2 ha) haR, fun H a ha haR => H a ((h a haR).1 ha) haR⟩

lemma target_congr (hs : s.Good) {S S' : Finset V} (h : ∀ a ∉ s.R, a ∈ S ↔ a ∈ S') (p : V) :
    s.target S p = s.target S' p := by
  unfold target
  rw [hs.jj_congr _ _ p h, hs.kept_congr _ _ h]
  simp only [free_congr h]

lemma link_tog_R (hs : s.Good) {S : Finset V} {p r : V} (hr : r ∈ s.target S p) : s.link (tog r S) p ↔ s.link S p := by
  have hrR : r ∈ s.R := av_subset S (hs.kept_sub S (target_subset hs S p hr))
  rw [link_iff, link_iff, free_congr (eqv_tog hrR S), target_congr hs (eqv_tog hrR S)]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h a ha <;> by_cases har : a = r
  · rw [har]; exact hr
  · exact h (mem_inter.2 ⟨(mem_tog_of_ne har).2 (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩)
  · rw [har]; exact hr
  · exact h (mem_inter.2 ⟨(mem_tog_of_ne har).1 (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩)

lemma link_tog_self (hs : s.Good) {S : Finset V} {p : V} (h : s.link S p) : s.link (tog p S) p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun a ha haR => ?_, ?_⟩
  · by_cases hap : a = p
    · subst hap; exact s.H.irrefl
    · exact h2 a ((mem_tog_of_ne hap).1 ha) haR
  · rw [hs.jj_symm]
    intro a ha
    rw [mem_inter] at ha
    exact h3 (mem_inter.2 ⟨(mem_tog_of_ne fun h => h1 (by rw [← h]; exact ha.2)).1 ha.1, ha.2⟩)

/-- The end of a link is mobile. -/
lemma link_mob (hs : s.Good) {S : Finset V} {p : V} (h : s.link S p) : p ∈ s.mob S := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_mob]
  intro a ha hadj
  by_cases haR : a ∈ s.R
  · have h4 := h3 (mem_inter.2 ⟨ha, haR⟩)
    have h5 := (mem_av.1 (hs.kept_sub _ (hs.jj_sub S p h4))).2
    have h6 := (mem_av.1 (hs.kept_sub _ (hs.jj_sub (tog p S) p (by rw [hs.jj_symm]; exact h4)))).2
    by_cases hp : p ∈ S
    · exact h5 p hp h1 hadj.symm
    · exact h6 p (mem_tog.2 (Or.inl ⟨rfl, hp⟩)) h1 hadj.symm
  · exact h2 a ha haR hadj

/-- Matching is symmetric. -/
lemma Pick.symm (hs : s.Good) {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) :
    s.Pick v (tog x S) x := by
  have hd := Setup.tog_sdiff hx.mem_dr S
  unfold Pick
  rw [hd]
  rcases hx with ⟨h, hx⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨h1, hx⟩⟩
  · exact Or.inl ⟨h, first_symm hx⟩
  · exact Or.inr ⟨h, Or.inl ⟨link_tog_self hs h1, rfl⟩⟩
  · have hT := (first_mem hx).1
    have hR : x ∈ s.R := av_subset S (hs.kept_sub S (target_subset hs S _ hT))
    refine Or.inr ⟨h, Or.inr ⟨fun hc => h1 ((link_tog_R hs hT).1 hc), ?_⟩⟩
    rw [target_congr hs (eqv_tog hR S)]; exact first_symm hx

/-- Matching stays in the truncated family. -/
lemma Pick.mem_Γ (hs : s.Good) {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) (hS : S ∈ s.Γ) :
    tog x S ∈ s.Γ := by
  have hd := Setup.tog_sdiff hx.mem_dr S
  rcases hx with ⟨h, hx⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨h1, hx⟩⟩
  · have hI := (Pack.mem_Γ.1 hS).1.tog (first_mem hx).2.1
    refine Pack.mem_Γ.2 ⟨hI, ?_⟩
    have hw : s.sz (tog x S) < 2 ^ s.θ := by
      refine lt_of_le_of_lt (sz_anti (sdiff_subset : tog x S \ dr v ⊆ _)) ?_
      rw [hd]; exact h
    rw [hs.kept_small _ hw]
    exact inter_R_subset_av hI
  · refine Pack.mem_Γ.2 ⟨(Pack.mem_Γ.1 hS).1.tog (link_mob hs h1), fun a ha => ?_⟩
    exact hs.jj_sub _ _ ((link_tog_self hs h1).2.2 ha)
  · exact tog_mem_Γ hs hS (target_subset hs S _ (first_mem hx).1) (first_mem hx).2.1

lemma first_zero {T : Finset V} {v : Fin (m + 1) → V} {S : Finset V} (h1 : v 0 ∈ T) (h2 : v 0 ∈ s.mob S) :
    s.first T v S (v 0) :=
  ⟨0, rfl, ⟨h1, h2, fun j hj => absurd hj (Fin.not_lt_zero j)⟩, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

lemma est_pick (hs : s.Good) {v : Fin (m + 1) → V} {S : Finset V} (hx : s.Est S (v 0)) : s.Pick v S (v 0) := by
  have hmob : v 0 ∈ s.mob S := by
    rcases hx with hx | hx
    · exact hx.2
    · exact link_mob hs hx
  rcases lt_or_ge (s.sz (S \ dr v)) (2 ^ s.θ) with h | h
  · exact Or.inl ⟨h, first_zero (mem_univ _) hmob⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases hx with hx | hx
    · have hxR := av_subset S (hs.kept_sub S hx.1)
      have hnf : ¬ s.free S (v 0) := fun hc => hc.1 hxR
      refine Or.inr ⟨fun hc => hnf (link_iff.1 hc).1, first_zero ?_ hmob⟩
      unfold target; rw [if_neg hnf]; exact hx.1
    · exact Or.inl ⟨hx, rfl⟩

/-- A set of a large block which contains a designated vertex is only matched vertically. -/
lemma pick_reserved (hs : s.Good) {v : Fin (m + 1) → V} {S : Finset V} {x r : V} (hw : 2 ^ s.θ ≤ s.sz S)
    (hr : r ∈ s.dd S) (hrR : r ∈ s.R) (hrS : r ∈ S) (hx : s.Pick v S x) : x ∈ s.kept S := by
  have hw' : 2 ^ s.θ ≤ s.sz (S \ dr v) := hw.trans (sz_anti sdiff_subset)
  rcases hx with ⟨h, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, hx⟩⟩
  · exact absurd h (not_lt.2 hw')
  · exact absurd hr (disjoint_left.1 (hs.dd_disj S (v 0)) (h1.2.2 (mem_inter.2 ⟨hrS, hrR⟩)))
  · exact target_subset hs S _ (first_mem hx).1

/-! ## Counting -/

section Count

open Classical

/-- Sequences whose terms in `M` all have a neighbour in `F` or among the previous terms. -/
def bad (s : Pack V) (M F : Finset V) {k : ℕ} (v : Fin k → V) : Prop :=
  ∀ i, v i ∈ M → (∃ f ∈ F, s.H.Adj f (v i)) ∨ ∃ j < i, s.H.Adj (v j) (v i)

lemma bad_tail {M F : Finset V} {k : ℕ} {v : Fin (k + 1) → V} (hv : s.bad M F v) :
    s.bad M (insert (v 0) F) (Fin.tail v) := by
  intro i hi
  rcases hv i.succ hi with ⟨f, hf, hadj⟩ | ⟨j, hj, hadj⟩
  · exact Or.inl ⟨f, mem_insert_of_mem hf, hadj⟩
  · refine Fin.cases (motive := fun j => j < i.succ → s.H.Adj (v j) (v i.succ) → _) ?_ ?_ j hj hadj
    · exact fun _ h => Or.inl ⟨v 0, mem_insert_self _ _, h⟩
    · exact fun j hj h => Or.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, h⟩

lemma card_bad_le (M : Finset V) (c : ℕ) (k : ℕ) : ∀ F : Finset V, c + s.Δ * (F.card + k) ≤ M.card →
    (univ.filter fun v : Fin k → V => s.bad M F v).card ≤ (Fintype.card V - c) ^ k := by
  induction k with
  | zero => intro F _; simpa using card_filter_le (univ : Finset (Fin 0 → V)) _
  | succ k ih =>
    intro F hF
    set G := M \ F.biUnion s.nb with hG
    have hGc : c ≤ G.card := by
      have h1 := le_card_sdiff (F.biUnion s.nb) M
      have h2 := card_biUnion_le_card_mul F s.nb s.Δ fun v _ => card_nb v
      have h3 : s.Δ * (F.card + (k + 1)) = F.card * s.Δ + s.Δ * (k + 1) := by ring
      rw [← hG] at h1
      omega
    have h4 := Setup.card_cons_le (P := fun v : Fin (k + 1) → V => s.bad M F v) Gᶜ
      (fun a u => s.bad M (insert a F) u) (M := (Fintype.card V - c) ^ k) (fun v hv => ⟨?_, bad_tail hv⟩) fun a _ => ?_
    · refine h4.trans ?_
      rw [pow_succ', card_compl]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hGc _)
    · rw [mem_compl, hG, mem_sdiff, mem_biUnion]
      rintro ⟨h5, h6⟩
      rcases hv 0 h5 with ⟨f, hf, hadj⟩ | ⟨j, hj, -⟩
      · exact h6 ⟨f, hf, s.mem_nb.2 hadj⟩
      · exact Fin.not_lt_zero j hj
    · refine ih (insert a F) (le_trans ?_ hF)
      have := card_insert_le a F
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- In the target set, at least half of the elements are mobile. -/
lemma card_target_mob (hs : s.Good) {S : Finset V} (hS : S ∈ s.Γ) {p : V} :
    (s.kept S).card ≤ 2 * (s.target S p ∩ s.mob S).card + s.c := by
  have hT : (s.kept S).card ≤ (s.target S p).card + s.c := by
    unfold target; split_ifs with h
    · exact hs.jj_card S p h.1
    · omega
  have hcl : ∀ r ∈ s.target S p, ∀ r' ∈ s.kept S, s.H.Adj r r' → r' ∈ s.target S p := by
    unfold target; split_ifs
    · exact hs.jj_closed S p
    · exact fun _ _ r' h _ => h
  set T := s.target S p with hTd
  have hTR : T ⊆ s.R := (target_subset hs S p).trans ((hs.kept_sub S).trans (av_subset S))
  obtain ⟨hSI, hSk⟩ := Pack.mem_Γ.1 hS
  have h1 : T ⊆ (T ∩ s.mob S) ∪ (T ∩ s.mob S).biUnion fun r => s.R.filter fun x => s.H.Adj r x := by
    intro r hr
    by_cases hrm : r ∈ s.mob S
    · exact mem_union_left _ (mem_inter.2 ⟨hr, hrm⟩)
    · rw [mem_mob] at hrm
      push Not at hrm
      obtain ⟨a, ha, hadj⟩ := hrm
      have haR : a ∈ s.R := by
        by_contra haR
        exact (mem_av.1 (hs.kept_sub S (target_subset hs S p hr))).2 a ha haR hadj
      have haT := hcl r hr a (hSk (mem_inter.2 ⟨ha, haR⟩)) hadj
      exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_inter.2 ⟨haT, mob_self hSI ha⟩, mem_filter.2 ⟨hTR hr, hadj.symm⟩⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_biUnion_le_card_mul (T ∩ s.mob S) (fun r => s.R.filter fun x => s.H.Adj r x) 1
    fun r hr => s.pair r (hTR (mem_inter.1 hr).1)
  omega

/-- The number of sequences for which `S` is not matched. -/
theorem card_fail_le (hs : s.Good) {S : Finset V} (hS : S ∈ s.Γ) {c : ℕ} (h1 : c + s.Δ * (m + 1) ≤ (s.mob S).card)
    (h2 : 2 * (c + s.Δ * (m + 1)) + s.Δ * (m + 1) + s.c ≤ s.θ) :
    (univ.filter fun v : Fin (m + 1) → V => ∀ x, ¬ s.Pick v S x).card ≤
      2 * (Fintype.card V * (Fintype.card V - c) ^ m) := by
  have hmin : ∀ (T : Finset V) (v : Fin (m + 1) → V) (i : Fin (m + 1)), s.ok T v S i → ∃ x, s.first T v S x := by
    intro T v i hok
    obtain ⟨i0, hi0, hmin⟩ := exists_min_image (univ.filter fun i => s.ok T v S i) id ⟨i, by simpa using hok⟩
    simp only [mem_filter, mem_univ, true_and, id] at hi0 hmin
    exact ⟨v i0, i0, rfl, hi0, fun j hj hc => absurd (hmin j hc) (not_le.2 hj)⟩
  have h3 : (univ.filter fun v : Fin (m + 1) → V => ∀ x, ¬ s.Pick v S x) ⊆
      (univ.filter fun v : Fin (m + 1) → V => s.bad (s.mob S) ∅ v) ∪
      univ.filter fun v : Fin (m + 1) → V => c + s.Δ * (m + 1) ≤ (s.target S (v 0) ∩ s.mob S).card ∧
        s.bad (s.target S (v 0) ∩ s.mob S) ∅ v := by
    intro v hv
    have hv := (mem_filter.1 hv).2
    rw [mem_union, mem_filter, mem_filter]
    rcases lt_or_ge (s.sz (S \ dr v)) (2 ^ s.θ) with h | h
    · refine Or.inl ⟨mem_univ _, fun i hi => ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨x, hx⟩ := hmin univ v i ⟨mem_univ _, hi, hc.2⟩
      exact hv x (Or.inl ⟨h, hx⟩)
    · refine Or.inr ⟨mem_univ _, ?_, fun i hi => ?_⟩
      · have k2 : (dr v).card ≤ m + 1 := card_image_le.trans (by simp)
        have k3 := Nat.mul_le_mul_left s.Δ k2
        have k4 := card_target_mob hs hS (p := v 0)
        have k5 : s.θ ≤ (s.kept S).card + s.Δ * (m + 1) := by
          rcases lt_or_ge (s.sz S) (2 ^ s.θ) with h' | h'
          · rw [hs.kept_small S h']
            have b1 := θ_le_card h
            have b2 := w_sdiff_le (s := s) S (dr v)
            unfold w at b2; omega
          · have := θ_le_card (hs.kept_ge S h'); omega
        omega
      · by_cases hl : s.link S (v 0)
        · exact absurd (Or.inr ⟨h, Or.inl ⟨hl, rfl⟩⟩) (hv (v 0))
        by_contra hc
        push Not at hc
        obtain ⟨h5, h6⟩ := mem_inter.1 hi
        obtain ⟨x, hx⟩ := hmin (s.target S (v 0)) v i ⟨h5, h6, hc.2⟩
        exact hv x (Or.inr ⟨h, Or.inr ⟨hl, hx⟩⟩)
  have h4 := card_bad_le (s := s) (s.mob S) c (m + 1) ∅ (by simpa using h1)
  have h5 : (univ.filter fun v : Fin (m + 1) → V => c + s.Δ * (m + 1) ≤ (s.target S (v 0) ∩ s.mob S).card ∧
      s.bad (s.target S (v 0) ∩ s.mob S) ∅ v).card ≤ Fintype.card V * (Fintype.card V - c) ^ m := by
    refine (Setup.card_cons_le (k := m) (fun v => c + s.Δ * (m + 1) ≤ (s.target S (v 0) ∩ s.mob S).card ∧
        s.bad (s.target S (v 0) ∩ s.mob S) ∅ v)
      (univ.filter fun p => c + s.Δ * (m + 1) ≤ (s.target S p ∩ s.mob S).card)
      (fun p u => s.bad (s.target S p ∩ s.mob S) (insert p ∅) u)
      (M := (Fintype.card V - c) ^ m) (fun v hv => ⟨by simpa using hv.1, bad_tail hv.2⟩) fun p hp => ?_).trans ?_
    · refine card_bad_le _ c m _ ?_
      have := (mem_filter.1 hp).2
      rw [insert_empty_eq, card_singleton, add_comm 1 m]; exact this
    · exact Nat.mul_le_mul_right _ (card_le_univ _)
  refine (card_le_card h3).trans ((card_union_le _ _).trans ?_)
  have h6 : (Fintype.card V - c) ^ (m + 1) ≤ Fintype.card V * (Fintype.card V - c) ^ m := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- The number of sequences with a given first term. -/
lemma card_zero_ge (x : V) : Fintype.card V ^ m ≤ (univ.filter fun v : Fin (m + 1) → V => v 0 = x).card := by
  have h1 : (univ : Finset (Fin m → V)).card = Fintype.card V ^ m := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← h1]
  refine card_le_card_of_injOn (fun u => (Fin.cons x u : Fin (m + 1) → V)) (fun u _ => ?_) fun u _ u' _ h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; rfl
  · exact Fin.cons_right_injective _ h

end Count

end Pack

end IndepPos
