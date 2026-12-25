module

public import IndepPos.Narrow

/-!
# The case where `R` induces a graph of maximum degree at most one: data

`Pack` collects a graph `H`, a set `R` in which every vertex has at most one neighbour, a level `θ`, and the choice of the
kept vertices `kept Z`, of the vertices `jj Z p` used by the links between `Z` and `tog p Z`, and of the designated
vertices `dd Z`. The properties used in the proof are fields; the choice is made in `Choice.lean`.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Independent subsets of `U`. -/
def sub (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun Y => ∀ a ∈ Y, ∀ b ∈ Y, ¬ H.Adj a b

section Sub

variable {H : SimpleGraph V} [DecidableRel H.Adj]

lemma mem_sub {U Y : Finset V} : Y ∈ sub H U ↔ Y ⊆ U ∧ ∀ a ∈ Y, ∀ b ∈ Y, ¬ H.Adj a b := by
  rw [sub, mem_filter, mem_powerset]

lemma empty_mem_sub (U : Finset V) : ∅ ∈ sub H U := mem_sub.2 ⟨empty_subset _, fun a ha => by simp at ha⟩

lemma sub_down {U Y Z : Finset V} (hY : Y ∈ sub H U) (h : Z ⊆ Y) : Z ∈ sub H U := by
  rw [mem_sub] at hY ⊢; exact ⟨h.trans hY.1, fun a ha b hb => hY.2 a (h ha) b (h hb)⟩

lemma sub_mono {U U' : Finset V} (h : U ⊆ U') : sub H U ⊆ sub H U' := fun Y hY => by
  rw [mem_sub] at hY ⊢; exact ⟨hY.1.trans h, hY.2⟩

lemma card_sub_pos (U : Finset V) : 0 < (sub H U).card := card_pos.2 ⟨∅, empty_mem_sub U⟩

lemma card_sub_le_pow (U : Finset V) : (sub H U).card ≤ 2 ^ U.card :=
  (card_filter_le _ _).trans_eq (card_powerset U)

/-- Removing elements divides the number of independent subsets by a bounded factor. -/
lemma card_sub_le (U U' : Finset V) : (sub H U').card ≤ 2 ^ (U' \ U).card * (sub H U).card := by
  rw [← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun Y => (Y \ U, Y ∩ U)) (fun Y hY => ?_) fun Y _ Y' _ h => ?_
  · have hY := mem_sub.1 (mem_coe.1 hY)
    refine mem_coe.2 (mem_product.2 ⟨mem_powerset.2 (sdiff_subset_sdiff hY.1 subset_rfl), mem_sub.2
      ⟨inter_subset_right, fun a ha b hb => hY.2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩⟩)
  · simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter Y U, h.1, h.2, sdiff_union_inter]

/-- Two parts without edges between them. -/
lemma card_sub_mul_le {A B U : Finset V} (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) : (sub H A).card * (sub H B).card ≤ (sub H U).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
    rw [mem_sub] at h1 h2
    refine mem_coe.2 (mem_sub.2 ⟨union_subset (h1.1.trans hA) (h2.1.trans hB), fun a ha b hb hadj => ?_⟩)
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact h1.2 a ha b hb hadj
    · exact h a (h1.1 ha) b (h2.1 hb) hadj
    · exact h b (h1.1 hb) a (h2.1 ha) hadj.symm
    · exact h2.2 a ha b hb hadj
  · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
    obtain ⟨k1, k2⟩ := mem_product.1 (mem_coe.1 hq)
    have h1 := (mem_sub.1 h1).1; have h2 := (mem_sub.1 h2).1
    have k1 := (mem_sub.1 k1).1; have k2 := (mem_sub.1 k2).1
    have key : ∀ x, x ∈ p.1 ∪ p.2 ↔ x ∈ q.1 ∪ q.2 := fun x => by rw [show p.1 ∪ p.2 = q.1 ∪ q.2 from hpq]
    have hdis : ∀ x, x ∈ A → x ∉ B := fun x hx hx' => disjoint_left.1 hd hx hx'
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_)
    · have := key x; rw [mem_union, mem_union] at this
      constructor
      · intro hx; exact (this.1 (Or.inl hx)).resolve_right fun h' => hdis x (h1 hx) (k2 h')
      · intro hx; exact (this.2 (Or.inl hx)).resolve_right fun h' => hdis x (k1 hx) (h2 h')
    · have := key x; rw [mem_union, mem_union] at this
      constructor
      · intro hx; exact (this.1 (Or.inr hx)).resolve_left fun h' => hdis x (k1 h') (h2 hx)
      · intro hx; exact (this.2 (Or.inr hx)).resolve_left fun h' => hdis x (h1 h') (k2 hx)

/-- If every vertex has at most one neighbour in `U`, there are at least `2 ^ (|U| / 2)` independent subsets. -/
lemma pow_le_card_sub {U : Finset V} (hU : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) :
    ∃ k, U.card ≤ 2 * k ∧ 2 ^ k ≤ (sub H U).card := by
  obtain ⟨T, hT, hmax⟩ := exists_max_image (sub H U) card ⟨∅, empty_mem_sub U⟩
  have hT' := mem_sub.1 hT
  refine ⟨T.card, ?_, ?_⟩
  · have h1 : U ⊆ T ∪ T.biUnion fun r => U.filter fun x => H.Adj r x := by
      intro a ha
      by_contra hc
      rw [mem_union, mem_biUnion] at hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have h3 : ∀ b ∈ T, ¬ H.Adj b a := fun b hb hadj => h2 b hb (mem_filter.2 ⟨ha, hadj⟩)
      have h4 := hmax (insert a T) (mem_sub.2 ⟨insert_subset ha hT'.1, fun x hx y hy => ?_⟩)
      · rw [card_insert_of_notMem h1] at h4; omega
      · rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
        · rw [hx', hy']; exact H.irrefl
        · rw [hx']; exact fun h => h3 y hy' h.symm
        · rw [hy']; exact h3 x hx'
        · exact hT'.2 x hx' y hy'
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_biUnion_le_card_mul T (fun r => U.filter fun x => H.Adj r x) 1 fun r hr => hU r (hT'.1 hr)
    omega
  · rw [← card_powerset]
    exact card_le_card fun Y hY => sub_down hT (mem_powerset.1 hY)

end Sub

/-- Data for the general case. -/
structure Pack (V : Type) [Fintype V] [DecidableEq V] where
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  R : Finset V
  θ : ℕ
  Δ : ℕ
  /-- loss constant -/
  c : ℕ
  deg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ
  pair : ∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1
  pos : 1 ≤ θ
  kept : Finset V → Finset V
  jj : Finset V → V → Finset V
  dd : Finset V → Finset V

namespace Pack

variable (s : Pack V)

instance : DecidableRel s.H.Adj := s.dec

/-- Neighbours of `v`. -/
def nb (v : V) : Finset V := univ.filter fun w => s.H.Adj v w

lemma mem_nb {v w : V} : w ∈ s.nb v ↔ s.H.Adj v w := by simp [nb]

/-- Independent sets. -/
def Ind (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ s.H.Adj a b

instance : DecidablePred s.Ind := fun S => by unfold Ind; infer_instance

/-- All independent sets. -/
def all : Finset (Finset V) := univ.filter s.Ind

/-- Independent sets which avoid `R`. -/
def base : Finset (Finset V) := univ.filter fun X => s.Ind X ∧ Disjoint X s.R

/-- Vertices without neighbour in `S`. -/
def mob (S : Finset V) : Finset V := univ.filter fun v => ∀ a ∈ S, ¬ s.H.Adj v a

/-- Elements of `R` without neighbour in `Z \ R`. -/
def av (Z : Finset V) : Finset V := s.R.filter fun r => ∀ a ∈ Z, a ∉ s.R → ¬ s.H.Adj r a

/-- Number of available elements. -/
def w (Z : Finset V) : ℕ := (s.av Z).card

/-- Size of the full block. -/
def sz (Z : Finset V) : ℕ := (sub s.H (s.av Z)).card

/-- The truncated family. -/
def Γ : Finset (Finset V) := univ.filter fun S => s.Ind S ∧ S ∩ s.R ⊆ s.kept S

/-- The properties of the choices. -/
structure Good : Prop where
  kept_congr : ∀ Z Z', (∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') → s.kept Z = s.kept Z'
  dd_congr : ∀ Z Z', (∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') → s.dd Z = s.dd Z'
  jj_congr : ∀ Z Z' p, (∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') → s.jj Z p = s.jj Z' p
  kept_sub : ∀ Z, s.kept Z ⊆ s.av Z
  kept_closed : ∀ Z, ∀ r ∈ s.kept Z, ∀ r' ∈ s.av Z, s.H.Adj r r' → r' ∈ s.kept Z
  kept_small : ∀ Z, s.sz Z < 2 ^ s.θ → s.kept Z = s.av Z
  kept_ge : ∀ Z, 2 ^ s.θ ≤ s.sz Z → 2 ^ s.θ ≤ (sub s.H (s.kept Z)).card
  kept_le : ∀ Z, 2 ^ s.θ ≤ s.sz Z → (sub s.H (s.kept Z)).card ≤ 2 ^ s.c * 2 ^ s.θ
  jj_symm : ∀ Z p, s.jj (tog p Z) p = s.jj Z p
  jj_sub : ∀ Z p, s.jj Z p ⊆ s.kept Z
  jj_closed : ∀ Z p, ∀ r ∈ s.jj Z p, ∀ r' ∈ s.kept Z, s.H.Adj r r' → r' ∈ s.jj Z p
  jj_card : ∀ Z p, p ∉ s.R → (s.kept Z).card ≤ (s.jj Z p).card + s.c
  dd_disj : ∀ Z p, Disjoint (s.jj Z p) (s.dd Z)

variable {s}

lemma mem_all {S : Finset V} : S ∈ s.all ↔ s.Ind S := by simp [all]
lemma mem_base {X : Finset V} : X ∈ s.base ↔ s.Ind X ∧ Disjoint X s.R := by simp [base]
lemma mem_mob {S : Finset V} {v : V} : v ∈ s.mob S ↔ ∀ a ∈ S, ¬ s.H.Adj v a := by simp [mob]
lemma mem_av {Z : Finset V} {r : V} : r ∈ s.av Z ↔ r ∈ s.R ∧ ∀ a ∈ Z, a ∉ s.R → ¬ s.H.Adj r a := by simp [av]
lemma mem_Γ {S : Finset V} : S ∈ s.Γ ↔ s.Ind S ∧ S ∩ s.R ⊆ s.kept S := by simp [Γ]
lemma Γ_subset : s.Γ ⊆ s.all := fun S hS => mem_all.2 (mem_Γ.1 hS).1

lemma Ind.mono {S T : Finset V} (h : s.Ind S) (hT : T ⊆ S) : s.Ind T := fun a ha b hb => h a (hT ha) b (hT hb)

lemma av_anti {Z Z' : Finset V} (h : Z ⊆ Z') : s.av Z' ⊆ s.av Z := fun r hr => by
  rw [mem_av] at hr ⊢; exact ⟨hr.1, fun a ha => hr.2 a (h ha)⟩

lemma w_anti {Z Z' : Finset V} (h : Z ⊆ Z') : s.w Z' ≤ s.w Z := card_le_card (av_anti h)
lemma sz_anti {Z Z' : Finset V} (h : Z ⊆ Z') : s.sz Z' ≤ s.sz Z := card_le_card (sub_mono (av_anti h))
lemma av_subset (Z : Finset V) : s.av Z ⊆ s.R := filter_subset _ _

/-- `av Z` only depends on the elements of `Z` outside `R`. -/
lemma av_congr {Z Z' : Finset V} (h : ∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') : s.av Z = s.av Z' := by
  ext r
  rw [mem_av, mem_av]
  refine and_congr_right fun _ => ?_
  constructor <;> intro H a ha haR
  · exact H a ((h a haR).2 ha) haR
  · exact H a ((h a haR).1 ha) haR

lemma sz_congr {Z Z' : Finset V} (h : ∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') : s.sz Z = s.sz Z' := by unfold sz; rw [av_congr h]

lemma eqv_tog {r : V} (hr : r ∈ s.R) (S : Finset V) : ∀ a ∉ s.R, a ∈ tog r S ↔ a ∈ S :=
  fun a ha => mem_tog_of_ne fun h => ha (h ▸ hr)

lemma eqv_sdiff (S : Finset V) : ∀ a ∉ s.R, a ∈ S \ s.R ↔ a ∈ S := fun a ha => by simp [ha]

lemma eqv_union {X Y : Finset V} (hY : Y ⊆ s.R) : ∀ a ∉ s.R, a ∈ X ∪ Y ↔ a ∈ X := fun a ha => by
  rw [mem_union]; exact ⟨fun h => h.resolve_right fun h' => ha (hY h'), Or.inl⟩

lemma sz_pos (Z : Finset V) : 0 < s.sz Z := card_sub_pos _
lemma card_nb (v : V) : (s.nb v).card ≤ s.Δ := s.deg v

lemma pair_sub {U : Finset V} (hU : U ⊆ s.R) : ∀ r ∈ U, (U.filter fun x => s.H.Adj r x).card ≤ 1 := fun r hr =>
  (card_le_card (filter_subset_filter _ hU)).trans (s.pair r (hU hr))

lemma pair_unique {r a b : V} (hr : r ∈ s.R) (ha : a ∈ s.R) (hb : b ∈ s.R) (h : s.H.Adj r a) (h' : s.H.Adj r b) :
    a = b :=
  card_le_one.1 (s.pair r hr) a (mem_filter.2 ⟨ha, h⟩) b (mem_filter.2 ⟨hb, h'⟩)

/-- A small block has few available elements. -/
lemma w_lt_of_small {Z : Finset V} (h : s.sz Z < 2 ^ s.θ) : s.w Z < 2 * s.θ := by
  obtain ⟨k, h1, h2⟩ := pow_le_card_sub (pair_sub (av_subset (s := s) Z))
  have h3 : k < s.θ := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h2.trans_lt h)
  unfold w; omega

lemma θ_le_card {U : Finset V} (h : 2 ^ s.θ ≤ (sub s.H U).card) : s.θ ≤ U.card :=
  (Nat.pow_le_pow_iff_right (by norm_num)).1 (h.trans (card_sub_le_pow U))

/-- Removing `P` makes at most `Δ |P|` more elements available. -/
lemma av_sdiff_card (Z P : Finset V) : (s.av (Z \ P) \ s.av Z).card ≤ s.Δ * P.card := by
  have h : s.av (Z \ P) \ s.av Z ⊆ P.biUnion s.nb := by
    intro r hr
    rw [mem_sdiff, mem_av, mem_av] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    push Not at h3
    obtain ⟨a, ha, haR, hadj⟩ := h3 h1
    have haP : a ∈ P := by
      by_contra hc
      exact h2 a (mem_sdiff.2 ⟨ha, hc⟩) haR hadj
    exact mem_biUnion.2 ⟨a, haP, s.mem_nb.2 hadj.symm⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ _ fun v _ => card_nb v).trans_eq (mul_comm _ _))

lemma w_sdiff_le (Z P : Finset V) : s.w (Z \ P) ≤ s.w Z + s.Δ * P.card := by
  have h1 := card_sdiff_add_card_eq_card (av_anti (s := s) (sdiff_subset : Z \ P ⊆ Z))
  have h2 := av_sdiff_card (s := s) Z P
  unfold w; omega

lemma w_erase_le (Z : Finset V) (v : V) : s.w (Z.erase v) ≤ s.w Z + s.Δ := by
  have := w_sdiff_le (s := s) Z {v}
  rwa [card_singleton, mul_one, sdiff_singleton_eq_erase] at this

/-- Many vertices are mobile. -/
lemma card_le_mob {S : Finset V} (hS : s.Ind S) : Fintype.card V ≤ (s.Δ + 1) * (s.mob S).card := by
  have h1 : (univ : Finset V) ⊆ s.mob S ∪ S.biUnion s.nb := by
    intro v _
    by_cases hv : v ∈ s.mob S
    · exact mem_union_left _ hv
    · rw [mem_mob] at hv
      push Not at hv
      obtain ⟨a, ha, hadj⟩ := hv
      exact mem_union_right _ (mem_biUnion.2 ⟨a, ha, s.mem_nb.2 hadj.symm⟩)
  have h2 : S ⊆ s.mob S := fun a ha => mem_mob.2 fun b hb => hS a ha b hb
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_biUnion_le_card_mul S s.nb s.Δ fun v _ => card_nb v
  have h5 := Nat.mul_le_mul_right s.Δ (card_le_card h2)
  rw [card_univ] at h3
  calc _ ≤ _ := h3
    _ ≤ (s.mob S).card + (s.mob S).card * s.Δ := by omega
    _ = _ := by ring

/-! ## Moves -/

lemma mob_self {S : Finset V} (hS : s.Ind S) {v : V} (hv : v ∈ S) : v ∈ s.mob S :=
  mem_mob.2 fun a ha => hS v hv a ha

lemma Ind.tog {S : Finset V} (hS : s.Ind S) {v : V} (hv : v ∈ s.mob S) : s.Ind (tog v S) := by
  rw [mem_mob] at hv
  intro a ha b hb
  rw [mem_tog] at ha hb
  rcases ha with ⟨rfl, -⟩ | ⟨-, ha⟩ <;> rcases hb with ⟨rfl, -⟩ | ⟨-, hb⟩
  · exact s.H.irrefl
  · exact hv b hb
  · exact fun h => hv a ha h.symm
  · exact hS a ha b hb

lemma mob_tog_of_not_adj {S : Finset V} {u v : V} (h : ¬ s.H.Adj u v) : u ∈ s.mob (tog v S) ↔ u ∈ s.mob S := by
  rw [mem_mob, mem_mob]
  constructor <;> intro H a ha hadj
  · by_cases hav : a = v
    · exact h (hav ▸ hadj)
    · exact H a ((mem_tog_of_ne hav).2 ha) hadj
  · by_cases hav : a = v
    · exact h (hav ▸ hadj)
    · exact H a ((mem_tog_of_ne hav).1 ha) hadj

lemma mob_tog_self {S : Finset V} {v : V} : v ∈ s.mob (tog v S) ↔ v ∈ s.mob S := mob_tog_of_not_adj s.H.irrefl

/-- Elements of `R` in an independent set are available. -/
lemma inter_R_subset_av {S : Finset V} (hS : s.Ind S) : S ∩ s.R ⊆ s.av S := fun r hr => by
  rw [mem_inter] at hr
  exact mem_av.2 ⟨hr.2, fun a ha _ => hS r hr.1 a ha⟩

lemma tog_mem_Γ (hs : s.Good) {S : Finset V} (hS : S ∈ s.Γ) {r : V} (hr : r ∈ s.kept S) (hrm : r ∈ s.mob S) :
    tog r S ∈ s.Γ := by
  rw [mem_Γ] at hS ⊢
  have hrR := av_subset S (hs.kept_sub S hr)
  refine ⟨hS.1.tog hrm, ?_⟩
  rw [hs.kept_congr _ _ (eqv_tog hrR S)]
  intro a ha
  rw [mem_inter, mem_tog] at ha
  rcases ha with ⟨⟨rfl, -⟩ | ⟨-, h⟩, haR⟩
  · exact hr
  · exact hS.2 (mem_inter.2 ⟨h, haR⟩)

end Pack

end IndepPos
