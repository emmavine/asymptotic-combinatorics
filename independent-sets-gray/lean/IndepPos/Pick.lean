module

public import IndepPos.GammaGap

/-!
# A random partial matching of the truncated family

For a sequence `v` of vertices, `Pick v S x` says that the set `S` is matched with `tog x S`.

* If fewer than `θ` elements are available after removal of all the `v i` from `S`, then `x` is the first `v i` which is
  mobile at `S` and has no neighbour among the previous `v j` (`pickA`).
* Otherwise, if the move of `v 0` is a link at `S`, then `x = v 0`; if not, `x` is the first `v i`, `i > 0`, in `target S (v 0)`
  (`pickB`).

This is a matching for every `v` (`Pick.unique`, `Pick.symm`), it stays in `Γ` (`Pick.mem_Γ`), and a vertex is unmatched for
few `v` only (`card_fail_le`).
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Setup

variable {s : Setup V} {m : ℕ}

/-- The vertices of the sequence. -/
def dr (v : Fin (m + 1) → V) : Finset V := univ.image v

/-- `v i` is mobile at `S` and not adjacent to the previous terms. -/
def okA (s : Setup V) (v : Fin (m + 1) → V) (S : Finset V) (i : Fin (m + 1)) : Prop :=
  v i ∈ s.mob S ∧ ∀ j < i, ¬ s.H.Adj (v j) (v i)

def pickA (s : Setup V) (v : Fin (m + 1) → V) (S : Finset V) (x : V) : Prop :=
  ∃ i, v i = x ∧ s.okA v S i ∧ ∀ j < i, ¬ s.okA v S j

/-- `p` is outside `R` and has no neighbour in `S` outside `R`. -/
def free (s : Setup V) (S : Finset V) (p : V) : Prop := p ∉ s.R ∧ ∀ a ∈ S, a ∉ s.R → ¬ s.H.Adj p a

instance (S : Finset V) : DecidablePred (s.free S) := fun p => by unfold free; infer_instance

/-- Elements of `R` which may be changed when `p` is the first term. -/
def target (s : Setup V) (S : Finset V) (p : V) : Finset V :=
  if s.free S p then s.core S ∩ s.core (tog p S) else s.kept S

def pickB (s : Setup V) (v : Fin (m + 1) → V) (S : Finset V) (x : V) : Prop :=
  (s.link S (v 0) ∧ x = v 0) ∨
    (¬ s.link S (v 0) ∧ ∃ i : Fin m, v i.succ = x ∧ x ∈ s.target S (v 0) ∧ ∀ j < i, v j.succ ∉ s.target S (v 0))

/-- `S` is matched with `tog x S`. -/
def Pick (s : Setup V) (v : Fin (m + 1) → V) (S : Finset V) (x : V) : Prop :=
  (s.w (S \ dr v) < s.θ ∧ s.pickA v S x) ∨ (s.θ ≤ s.w (S \ dr v) ∧ s.pickB v S x)

/-! ## The matching property -/

lemma target_subset (S : Finset V) (p : V) : s.target S p ⊆ s.kept S := by
  unfold target; split_ifs
  · exact inter_subset_left.trans (core_subset S)
  · exact subset_rfl

lemma link_iff {S : Finset V} {p : V} : s.link S p ↔ s.free S p ∧ S ∩ s.R ⊆ s.target S p := by
  unfold link free target
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by rw [if_pos ⟨h1, h2⟩]; exact h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [if_pos ⟨h1, h2⟩] at h3
    exact ⟨h1, h2, h3⟩

lemma Pick.unique {v : Fin (m + 1) → V} {S : Finset V} {x y : V} (hx : s.Pick v S x) (hy : s.Pick v S y) :
    x = y := by
  rcases hx with ⟨h, i, rfl, hi, hi'⟩ | ⟨h, hx⟩ <;> rcases hy with ⟨h', j, rfl, hj, hj'⟩ | ⟨h', hy⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd hi (hj' i hij)
    · rfl
    · exact absurd hj (hi' j hij)
  · exact absurd h (not_lt.2 h')
  · exact absurd h' (not_lt.2 h)
  · rcases hx with ⟨h1, rfl⟩ | ⟨h1, i, rfl, hi, hi'⟩ <;> rcases hy with ⟨h2, rfl⟩ | ⟨h2, j, rfl, hj, hj'⟩
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact absurd hi (hj' i hij)
      · rfl
      · exact absurd hj (hi' j hij)

lemma mem_dr (v : Fin (m + 1) → V) (i : Fin (m + 1)) : v i ∈ dr v := mem_image_of_mem v (mem_univ i)

lemma tog_sdiff {x : V} {P : Finset V} (hx : x ∈ P) (S : Finset V) : tog x S \ P = S \ P := by
  ext a
  rw [mem_sdiff, mem_sdiff]
  refine and_congr_left fun ha => mem_tog_of_ne ?_
  rintro rfl; exact ha hx

lemma Pick.mem_dr {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) : x ∈ dr v := by
  rcases hx with ⟨-, i, rfl, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, i, rfl, -⟩⟩ <;> exact Setup.mem_dr v _

lemma free_tog_R {S : Finset V} {p r : V} (hr : r ∈ s.R) : s.free (tog r S) p ↔ s.free S p := by
  unfold free
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  by_cases har : a = r
  · subst har; simp [hr]
  · rw [mem_tog_of_ne har]

lemma tog_comm (x y : V) (S : Finset V) : tog x (tog y S) = tog y (tog x S) := by
  unfold tog; exact symmDiff_right_comm _ _ _

lemma target_tog_R {S : Finset V} {p r : V} (hr : r ∈ s.R) : s.target (tog r S) p = s.target S p := by
  unfold target
  rw [kept_congr (av_tog hr S), core_congr (av_tog hr S), tog_comm, core_congr (av_tog hr (tog p S))]
  simp only [free_tog_R hr]

lemma link_tog_R {S : Finset V} {p r : V} (hr : r ∈ s.target S p) : s.link (tog r S) p ↔ s.link S p := by
  have hrR : r ∈ s.R := kept_subset_R S (target_subset S p hr)
  rw [link_iff, link_iff, free_tog_R hrR, target_tog_R hrR]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h a ha <;> by_cases har : a = r
  · rw [har]; exact hr
  · exact h (mem_inter.2 ⟨(mem_tog_of_ne har).2 (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩)
  · rw [har]; exact hr
  · exact h (mem_inter.2 ⟨(mem_tog_of_ne har).1 (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩)

lemma link_tog_self {S : Finset V} {p : V} (h : s.link S p) : s.link (tog p S) p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun a ha haR => ?_, ?_⟩
  · by_cases hap : a = p
    · subst hap; exact s.H.irrefl
    · exact h2 a ((mem_tog_of_ne hap).1 ha) haR
  · rw [tog_tog, inter_comm (s.core (tog p S))]
    intro a ha
    rw [mem_inter] at ha
    exact h3 (mem_inter.2 ⟨(mem_tog_of_ne fun h => h1 (by rw [← h]; exact ha.2)).1 ha.1, ha.2⟩)

/-- The end of a link is mobile. -/
lemma link_mob {S : Finset V} {p : V} (h : s.link S p) : p ∈ s.mob S := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_mob]
  intro a ha hadj
  by_cases haR : a ∈ s.R
  · have h4 := mem_inter.1 (h3 (mem_inter.2 ⟨ha, haR⟩))
    have h5 := (mem_av.1 (kept_subset _ (core_subset _ h4.1))).2
    have h6 := (mem_av.1 (kept_subset _ (core_subset _ h4.2))).2
    by_cases hp : p ∈ S
    · exact h5 p hp hadj.symm
    · exact h6 p (mem_tog.2 (Or.inl ⟨rfl, hp⟩)) hadj.symm
  · exact h2 a ha haR hadj

/-- Matching is symmetric. -/
lemma Pick.symm {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) : s.Pick v (tog x S) x := by
  have hd := tog_sdiff hx.mem_dr S
  unfold Pick
  rw [hd]
  rcases hx with ⟨h, i, rfl, ⟨hi1, hi2⟩, hi'⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨h1, i, rfl, hi, hi'⟩⟩
  · refine Or.inl ⟨h, i, rfl, ⟨mob_tog_self.2 hi1, hi2⟩, fun j hj hc => hi' j hj ⟨?_, hc.2⟩⟩
    exact (mob_tog_of_not_adj (hi2 j hj)).1 hc.1
  · exact Or.inr ⟨h, Or.inl ⟨link_tog_self h1, rfl⟩⟩
  · have hR : v i.succ ∈ s.R := kept_subset_R S (target_subset S _ hi)
    refine Or.inr ⟨h, Or.inr ⟨fun hc => h1 ((link_tog_R hi).1 hc), i, rfl, ?_, ?_⟩⟩
    · rw [target_tog_R hR]; exact hi
    · rw [target_tog_R hR]; exact hi'

/-- Matching stays in the truncated family. -/
lemma Pick.mem_Γ {v : Fin (m + 1) → V} {S : Finset V} {x : V} (hx : s.Pick v S x) (hS : S ∈ s.Γ) :
    tog x S ∈ s.Γ := by
  have hd := tog_sdiff hx.mem_dr S
  rcases hx with ⟨h, i, rfl, ⟨hi1, hi2⟩, hi'⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨h1, i, rfl, hi, hi'⟩⟩
  · have hI := (Setup.mem_Γ.1 hS).1.tog hi1
    refine Setup.mem_Γ.2 ⟨hI, ?_⟩
    have hw : s.w (tog (v i) S) ≤ s.θ := by
      refine (w_anti (sdiff_subset : tog (v i) S \ dr v ⊆ _)).trans ?_
      rw [hd]; exact h.le
    rw [kept_eq_av hw]
    exact inter_R_subset_av hI
  · refine Setup.mem_Γ.2 ⟨(Setup.mem_Γ.1 hS).1.tog (link_mob h1), fun a ha => ?_⟩
    have := (link_tog_self h1).2.2 ha
    exact core_subset _ (mem_inter.1 this).1
  · exact tog_mem_Γ hS (target_subset S _ hi)

/-! ## Essential moves are chosen by many sequences -/

lemma est_pick {v : Fin (m + 2) → V} {S : Finset V} {x : V} (hx : s.Est S x) (h0 : v 0 = x) (h1 : v 1 = x) :
    s.Pick v S x := by
  have hmob : x ∈ s.mob S := by
    rcases hx with hx | hx
    · exact av_subset_mob S (kept_subset S hx)
    · exact link_mob hx
  rcases lt_or_ge (s.w (S \ dr v)) s.θ with h | h
  · exact Or.inl ⟨h, 0, h0, ⟨by rw [h0]; exact hmob, fun j hj => absurd hj (Fin.not_lt_zero j)⟩,
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases hx with hx | hx
    · have hxR := kept_subset_R S hx
      have hnf : ¬ s.free S (v 0) := fun hc => hc.1 (by rw [h0]; exact hxR)
      refine Or.inr ⟨fun hc => hnf (link_iff.1 hc).1, 0, h1, ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
      unfold target; rw [if_neg hnf]; exact hx
    · exact Or.inl ⟨by rw [h0]; exact hx, h0.symm⟩

/-! ## Reserved vertices -/

/-- If many elements are available and the first one is in `S`, then `S` is only matched vertically. -/
lemma pick_reserved {v : Fin (m + 1) → V} {S : Finset V} {x r : V} (hw : s.θ ≤ s.w S) (hr : r ∈ s.av S) (hrS : r ∈ S)
    (hr0 : rk s.e (s.av S) r = 0) (hx : s.Pick v S x) : x ∈ s.kept S := by
  have hw' : s.θ ≤ s.w (S \ dr v) := hw.trans (w_anti sdiff_subset)
  rcases hx with ⟨h, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, i, rfl, hi, -⟩⟩
  · exact absurd h (not_lt.2 hw')
  · have := (mem_inter.1 (h1.2.2 (mem_inter.2 ⟨hrS, av_subset S hr⟩))).1
    unfold core cr at this
    rw [mem_filter, hr0] at this
    exact absurd this.2.1 (lt_irrefl 0)
  · exact target_subset S _ hi

/-! ## Counting sequences -/

section Count

open Classical

lemma card_cons_le {k : ℕ} (P : (Fin (k + 1) → V) → Prop) [DecidablePred P] (T : Finset V)
    (Q : V → (Fin k → V) → Prop) [∀ a, DecidablePred (Q a)] {M : ℕ}
    (h : ∀ v, P v → v 0 ∈ T ∧ Q (v 0) (Fin.tail v)) (hM : ∀ a ∈ T, (univ.filter (Q a)).card ≤ M) :
    (univ.filter P).card ≤ T.card * M := by
  have h1 : univ.filter P ⊆ T.biUnion fun a => (univ.filter (Q a)).image fun u => (Fin.cons a u : Fin (k + 1) → V) := by
    intro v hv
    obtain ⟨h2, h3⟩ := h v (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨v 0, h2, mem_image.2 ⟨Fin.tail v, mem_filter.2 ⟨mem_univ _, h3⟩, Fin.cons_self_tail v⟩⟩
  exact (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun a ha => card_image_le.trans (hM a ha))

/-- Sequences whose terms in `M` all have a neighbour in `F` or among the previous terms. -/
def bad (s : Setup V) (M F : Finset V) {k : ℕ} (v : Fin k → V) : Prop :=
  ∀ i, v i ∈ M → (∃ f ∈ F, s.H.Adj f (v i)) ∨ ∃ j < i, s.H.Adj (v j) (v i)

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
    have h4 := card_cons_le (P := fun v : Fin (k + 1) → V => s.bad M F v) Gᶜ
      (fun a u => s.bad M (insert a F) u) (M := (Fintype.card V - c) ^ k) (fun v hv => ⟨?_, ?_⟩) fun a _ => ?_
    · refine h4.trans ?_
      rw [pow_succ', card_compl]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hGc _)
    · rw [mem_compl, hG, mem_sdiff, mem_biUnion]
      rintro ⟨h5, h6⟩
      rcases hv 0 h5 with ⟨f, hf, hadj⟩ | ⟨j, hj, -⟩
      · exact h6 ⟨f, hf, s.mem_nb.2 hadj⟩
      · exact Fin.not_lt_zero j hj
    · intro i hi
      rcases hv i.succ hi with ⟨f, hf, hadj⟩ | ⟨j, hj, hadj⟩
      · exact Or.inl ⟨f, mem_insert_of_mem hf, hadj⟩
      · refine Fin.cases (motive := fun j => j < i.succ → s.H.Adj (v j) (v i.succ) → _) ?_ ?_ j hj hadj
        · exact fun _ h => Or.inl ⟨v 0, mem_insert_self _ _, h⟩
        · exact fun j hj h => Or.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, h⟩
    · refine ih (insert a F) (le_trans ?_ hF)
      have := card_insert_le a F
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma card_avoid (A : Finset V) (k : ℕ) :
    (univ.filter fun u : Fin k → V => ∀ i, u i ∉ A).card = (Fintype.card V - A.card) ^ k := by
  have : (univ.filter fun u : Fin k → V => ∀ i, u i ∉ A) = Fintype.piFinset fun _ => Aᶜ := by
    ext u; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset_const, card_compl]

lemma card_target_ge (S : Finset V) (p : V) : (s.kept S).card ≤ (s.target S p).card + s.Δ + 2 := by
  unfold target; split_ifs
  · exact (card_core S p).1
  · omega

/-- The number of sequences for which `S` is not matched. -/
theorem card_fail_le {S : Finset V} {c : ℕ} (h1 : c + s.Δ * (m + 1) ≤ (s.mob S).card)
    (h2 : c + s.Δ * (m + 1) + s.Δ + 2 ≤ s.θ) :
    (univ.filter fun v : Fin (m + 1) → V => ∀ x, ¬ s.Pick v S x).card ≤
      2 * (Fintype.card V * (Fintype.card V - c) ^ m) := by
  have h3 : (univ.filter fun v : Fin (m + 1) → V => ∀ x, ¬ s.Pick v S x) ⊆
      (univ.filter fun v : Fin (m + 1) → V => s.bad (s.mob S) ∅ v) ∪
      univ.filter fun v : Fin (m + 1) → V => c ≤ (s.target S (v 0)).card ∧ ∀ i : Fin m, v i.succ ∉ s.target S (v 0) := by
    intro v hv
    have hv := (mem_filter.1 hv).2
    rw [mem_union, mem_filter, mem_filter]
    rcases lt_or_ge (s.w (S \ dr v)) s.θ with h | h
    · refine Or.inl ⟨mem_univ _, fun i hi => ?_⟩
      by_contra hc
      push Not at hc
      have hok : s.okA v S i := ⟨hi, hc.2⟩
      obtain ⟨i0, hi0, hmin⟩ := exists_min_image (univ.filter fun i => s.okA v S i) id ⟨i, by simpa using hok⟩
      simp only [mem_filter, mem_univ, true_and, id] at hi0 hmin
      exact hv (v i0) (Or.inl ⟨h, i0, rfl, hi0, fun j hj hc => absurd (hmin j hc) (not_le.2 hj)⟩)
    · refine Or.inr ⟨mem_univ _, ?_, fun i hi => ?_⟩
      · have k1 := w_sdiff_le (s := s) S (dr v)
        have k2 : (dr v).card ≤ m + 1 := card_image_le.trans (by simp)
        have k3 := Nat.mul_le_mul_left s.Δ k2
        have k4 := card_target_ge (s := s) S (v 0)
        rw [card_kept] at k4
        have k5 : c + s.Δ + 2 ≤ min (s.w S) s.θ := le_min (by omega) (by omega)
        omega
      · by_cases hl : s.link S (v 0)
        · exact hv (v 0) (Or.inr ⟨h, Or.inl ⟨hl, rfl⟩⟩)
        obtain ⟨i0, hi0, hmin⟩ := exists_min_image (univ.filter fun i : Fin m => v i.succ ∈ s.target S (v 0)) id
          ⟨i, by simpa using hi⟩
        simp only [mem_filter, mem_univ, true_and, id] at hi0 hmin
        exact hv (v i0.succ) (Or.inr ⟨h, Or.inr ⟨hl, i0, rfl, hi0, fun j hj hc => absurd (hmin j hc) (not_le.2 hj)⟩⟩)
  have h4 := card_bad_le (s := s) (s.mob S) c (m + 1) ∅ (by simpa using h1)
  have h5 : (univ.filter fun v : Fin (m + 1) → V => c ≤ (s.target S (v 0)).card ∧
      ∀ i : Fin m, v i.succ ∉ s.target S (v 0)).card ≤ Fintype.card V * (Fintype.card V - c) ^ m := by
    refine (card_cons_le (k := m) (fun v => c ≤ (s.target S (v 0)).card ∧ ∀ i : Fin m, v i.succ ∉ s.target S (v 0))
      (univ.filter fun p => c ≤ (s.target S p).card) (fun p u => ∀ i, u i ∉ s.target S p)
      (M := (Fintype.card V - c) ^ m) (fun v hv => ⟨by simpa using hv.1, hv.2⟩) fun p hp => ?_).trans ?_
    · rw [card_avoid]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (mem_filter.1 hp).2 _) _
    · exact Nat.mul_le_mul_right _ (card_le_univ _)
  refine (card_le_card h3).trans ((card_union_le _ _).trans ?_)
  have h6 : (Fintype.card V - c) ^ (m + 1) ≤ Fintype.card V * (Fintype.card V - c) ^ m := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- The number of sequences which contain a given vertex. -/
lemma card_contains_le (x : V) :
    (univ.filter fun v : Fin (m + 1) → V => x ∈ dr v).card ≤ (m + 1) * Fintype.card V ^ m := by
  have h1 : (univ.filter fun v : Fin (m + 1) → V => x ∈ dr v) ⊆
      univ.biUnion fun i : Fin (m + 1) => (univ : Finset (Fin m → V)).image fun u =>
        (Fin.insertNth i x u : Fin (m + 1) → V) := by
    intro v hv
    obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hv).2
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨i.removeNth v, mem_univ _, ?_⟩⟩
    rw [← hi]; exact Fin.insertNth_self_removeNth i v
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (Fintype.card V ^ m) fun i _ => ?_).trans_eq ?_)
  · refine card_image_le.trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  · rw [card_univ, Fintype.card_fin]

/-- The number of sequences with two given first terms. -/
lemma card_two_le (x : V) :
    Fintype.card V ^ m ≤ (univ.filter fun v : Fin (m + 2) → V => v 0 = x ∧ v 1 = x).card := by
  have h1 : (univ : Finset (Fin m → V)).card = Fintype.card V ^ m := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← h1]
  refine card_le_card_of_injOn (fun u => (Fin.cons x (Fin.cons x u : Fin (m + 1) → V) : Fin (m + 2) → V))
    (fun u _ => ?_) fun u _ u' _ h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨rfl, rfl⟩
  · exact Fin.cons_right_injective _ (Fin.cons_right_injective _ h)

end Count

end Setup

end IndepPos
