module

public import IndepPos.Statement
public import IndepGray.Parity

/-!
# Available vertices, kept vertices, and the truncated family

`Setup` collects a graph `H`, an independent set `R`, an injective labelling `e` (used to order `R`), a level `θ` and a
bound `Δ` on the degrees. For a set `Z` of vertices, `av Z` is the set of the elements of `R` without neighbour in `Z`;
`kept Z` consists of its first `θ` elements, and `core Z` is `kept Z` without its first element.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [DecidableEq V]

/-! ## Changing one vertex -/

/-- Add or remove `v`. -/
def tog (v : V) (S : Finset V) : Finset V := symmDiff S {v}

lemma mem_tog {a v : V} {S : Finset V} : a ∈ tog v S ↔ (a = v ∧ v ∉ S) ∨ (a ≠ v ∧ a ∈ S) := by
  unfold tog
  rw [mem_symmDiff, mem_singleton]
  constructor
  · rintro (⟨h, h'⟩ | ⟨rfl, h⟩)
    · exact Or.inr ⟨h', h⟩
    · exact Or.inl ⟨rfl, h⟩
  · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨h', h⟩

lemma mem_tog_of_ne {a v : V} {S : Finset V} (h : a ≠ v) : a ∈ tog v S ↔ a ∈ S := by
  rw [mem_tog]; tauto

@[simp] lemma tog_tog (v : V) (S : Finset V) : tog v (tog v S) = S := by
  unfold tog; exact symmDiff_symmDiff_cancel_right _ _

lemma tog_inj {v w : V} {S : Finset V} (h : tog v S = tog w S) : v = w := by
  unfold tog at h
  have := symmDiff_right_injective S h
  exact singleton_injective this

lemma tog_ne (v : V) (S : Finset V) : tog v S ≠ S := by
  intro h
  have h1 := mem_tog (a := v) (v := v) (S := S)
  rw [h] at h1
  tauto

lemma tog_of_mem {v : V} {S : Finset V} (h : v ∈ S) : tog v S = S.erase v := by
  ext a; rw [mem_tog, mem_erase]; tauto

lemma tog_of_notMem {v : V} {S : Finset V} (h : v ∉ S) : tog v S = insert v S := by
  ext a; rw [mem_tog, mem_insert]
  by_cases ha : a = v
  · subst ha; tauto
  · tauto

lemma tog_erase {v : V} {S : Finset V} (h : v ∈ S) : tog v (S.erase v) = S := by
  rw [← tog_of_mem h, tog_tog]

/-! ## First elements of a finite set -/

section Rank

variable (e : V → ℕ) (θ : ℕ)

/-- Number of elements of `U` before `r`. -/
def rk (U : Finset V) (r : V) : ℕ := (U.filter fun u => e u < e r).card

/-- The first `θ` elements of `U`. -/
def kp (U : Finset V) : Finset V := U.filter fun r => rk e U r < θ

/-- The first `θ` elements of `U`, without the first one. -/
def cr (U : Finset V) : Finset V := U.filter fun r => 0 < rk e U r ∧ rk e U r < θ

variable {e θ}

lemma kp_subset (U : Finset V) : kp e θ U ⊆ U := filter_subset _ _

lemma cr_subset_kp (U : Finset V) : cr e θ U ⊆ kp e θ U := fun r hr => by
  rw [cr, mem_filter] at hr
  exact mem_filter.2 ⟨hr.1, hr.2.2⟩

lemma rk_mono {U U' : Finset V} (h : U ⊆ U') (r : V) : rk e U r ≤ rk e U' r :=
  card_le_card (filter_subset_filter _ h)

lemma rk_lt_card {U : Finset V} {r : V} (hr : r ∈ U) : rk e U r < U.card :=
  card_lt_card ⟨filter_subset _ _, fun h => by simpa using h hr⟩

lemma rk_injOn (he : Function.Injective e) (U : Finset V) : Set.InjOn (rk e U) U := by
  have key : ∀ r ∈ U, ∀ r' ∈ U, e r < e r' → rk e U r < rk e U r' := by
    intro r hr r' _ hlt
    refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · rw [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hlt⟩
    · have := h (mem_filter.2 ⟨hr, hlt⟩)
      simp at this
  intro r hr r' hr' h
  rcases lt_trichotomy (e r) (e r') with hlt | heq | hlt
  · exact absurd h (key r hr r' hr' hlt).ne
  · exact he heq
  · exact absurd h (key r' hr' r hr hlt).ne'

lemma image_rk (he : Function.Injective e) (U : Finset V) : U.image (rk e U) = range U.card := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (rk_lt_card hr)
  · rw [card_range, card_image_of_injOn (rk_injOn he U)]

lemma card_kp (he : Function.Injective e) (U : Finset V) : (kp e θ U).card = min U.card θ := by
  have h1 : (kp e θ U).image (rk e U) = range (min U.card θ) := by
    ext k
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [kp, mem_filter] at hr
      exact lt_min (rk_lt_card hr.1) hr.2
    · intro hk
      have : k ∈ U.image (rk e U) := by rw [image_rk he, mem_range]; exact hk.trans_le (min_le_left _ _)
      obtain ⟨r, hr, rfl⟩ := mem_image.1 this
      exact ⟨r, mem_filter.2 ⟨hr, hk.trans_le (min_le_right _ _)⟩, rfl⟩
  rw [← card_range (min U.card θ), ← h1,
    card_image_of_injOn ((rk_injOn he U).mono (by exact_mod_cast kp_subset U))]

lemma kp_eq_self {U : Finset V} (h : U.card ≤ θ) : kp e θ U = U :=
  filter_true_of_mem fun _ hr => (rk_lt_card hr).trans_le h

/-- There is a first element. -/
lemma exists_first (he : Function.Injective e) {U : Finset V} (h : U.Nonempty) : ∃ r ∈ U, rk e U r = 0 := by
  have : 0 ∈ U.image (rk e U) := by rw [image_rk he, mem_range]; exact h.card_pos
  exact mem_image.1 this

lemma card_kp_le_cr (he : Function.Injective e) {U U' : Finset V} (h : U ⊆ U') :
    (kp e θ U').card ≤ (cr e θ U ∩ cr e θ U').card + (U' \ U).card + 2 := by
  have h1 : kp e θ U' ⊆ (cr e θ U ∩ cr e θ U') ∪ (U' \ U) ∪ (U.filter fun r => rk e U r = 0) ∪
      (U'.filter fun r => rk e U' r = 0) := by
    intro r hr
    rw [kp, mem_filter] at hr
    simp only [mem_union, mem_inter, cr, mem_filter, mem_sdiff]
    by_cases hU : r ∈ U
    · have := rk_mono (e := e) h r
      by_cases h0 : rk e U r = 0
      · exact Or.inl (Or.inr ⟨hU, h0⟩)
      by_cases h0' : rk e U' r = 0
      · exact Or.inr ⟨hr.1, h0'⟩
      exact Or.inl (Or.inl (Or.inl ⟨⟨hU, by omega, by omega⟩, ⟨hr.1, by omega, hr.2⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hr.1, hU⟩))
  have h2 : ∀ W : Finset V, (W.filter fun r => rk e W r = 0).card ≤ 1 := fun W => by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact rk_injOn he W ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h3 := card_le_card h1
  have h4 := card_union_le ((cr e θ U ∩ cr e θ U') ∪ (U' \ U) ∪ (U.filter fun r => rk e U r = 0))
    (U'.filter fun r => rk e U' r = 0)
  have h5 := card_union_le ((cr e θ U ∩ cr e θ U') ∪ (U' \ U)) (U.filter fun r => rk e U r = 0)
  have h6 := card_union_le (cr e θ U ∩ cr e θ U') (U' \ U)
  have := h2 U
  have := h2 U'
  omega

end Rank

/-! ## The setup -/

/-- A graph, an independent set `R`, a labelling, a level and a degree bound. -/
structure Setup (V : Type) [Fintype V] [DecidableEq V] where
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  R : Finset V
  e : V → ℕ
  θ : ℕ
  Δ : ℕ
  indep : ∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b
  inj : Function.Injective e
  deg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ
  pos : 1 ≤ θ

namespace Setup

variable [Fintype V] (s : Setup V)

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

/-- Available elements of `R`. -/
def av (Z : Finset V) : Finset V := s.R.filter fun r => ∀ a ∈ Z, ¬ s.H.Adj r a

/-- Number of available elements. -/
def w (Z : Finset V) : ℕ := (s.av Z).card

/-- Kept elements. -/
def kept (Z : Finset V) : Finset V := kp s.e s.θ (s.av Z)

/-- Kept elements except the first. -/
def core (Z : Finset V) : Finset V := cr s.e s.θ (s.av Z)

/-- The truncated family. -/
def Γ : Finset (Finset V) := univ.filter fun S => s.Ind S ∧ S ∩ s.R ⊆ s.kept S

variable {s}

lemma mem_all {S : Finset V} : S ∈ s.all ↔ s.Ind S := by simp [all]
lemma mem_base {X : Finset V} : X ∈ s.base ↔ s.Ind X ∧ Disjoint X s.R := by simp [base]
lemma mem_mob {S : Finset V} {v : V} : v ∈ s.mob S ↔ ∀ a ∈ S, ¬ s.H.Adj v a := by simp [mob]
lemma mem_av {Z : Finset V} {r : V} : r ∈ s.av Z ↔ r ∈ s.R ∧ ∀ a ∈ Z, ¬ s.H.Adj r a := by simp [av]
lemma mem_Γ {S : Finset V} : S ∈ s.Γ ↔ s.Ind S ∧ S ∩ s.R ⊆ s.kept S := by simp [Γ]

lemma Γ_subset : s.Γ ⊆ s.all := fun S hS => mem_all.2 (mem_Γ.1 hS).1

lemma Ind.mono {S T : Finset V} (h : s.Ind S) (hT : T ⊆ S) : s.Ind T := fun a ha b hb => h a (hT ha) b (hT hb)

lemma av_anti {Z Z' : Finset V} (h : Z ⊆ Z') : s.av Z' ⊆ s.av Z := fun r hr => by
  rw [mem_av] at hr ⊢; exact ⟨hr.1, fun a ha => hr.2 a (h ha)⟩

lemma w_anti {Z Z' : Finset V} (h : Z ⊆ Z') : s.w Z' ≤ s.w Z := card_le_card (av_anti h)

lemma w_le_R (Z : Finset V) : s.w Z ≤ s.R.card := card_le_card (filter_subset _ _)

/-- `av Z` only depends on the elements of `Z` outside `R`. -/
lemma av_congr {Z Z' : Finset V} (h : ∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') : s.av Z = s.av Z' := by
  ext r
  rw [mem_av, mem_av]
  refine and_congr_right fun hr => ?_
  constructor <;> intro H a ha hadj
  · by_cases haR : a ∈ s.R
    · exact s.indep r hr a haR hadj
    · exact H a ((h a haR).2 ha) hadj
  · by_cases haR : a ∈ s.R
    · exact s.indep r hr a haR hadj
    · exact H a ((h a haR).1 ha) hadj

lemma av_tog {r : V} (hr : r ∈ s.R) (S : Finset V) : s.av (tog r S) = s.av S :=
  av_congr fun a ha => mem_tog_of_ne fun h => ha (h ▸ hr)

lemma av_sdiff_R (S : Finset V) : s.av (S \ s.R) = s.av S := av_congr fun a ha => by simp [ha]

lemma kept_congr {Z Z' : Finset V} (h : s.av Z = s.av Z') : s.kept Z = s.kept Z' := by unfold kept; rw [h]
lemma core_congr {Z Z' : Finset V} (h : s.av Z = s.av Z') : s.core Z = s.core Z' := by unfold core; rw [h]

lemma kept_subset (Z : Finset V) : s.kept Z ⊆ s.av Z := kp_subset _
lemma core_subset (Z : Finset V) : s.core Z ⊆ s.kept Z := cr_subset_kp _
lemma av_subset (Z : Finset V) : s.av Z ⊆ s.R := filter_subset _ _
lemma kept_subset_R (Z : Finset V) : s.kept Z ⊆ s.R := (kept_subset Z).trans (av_subset Z)
lemma av_subset_mob (S : Finset V) : s.av S ⊆ s.mob S := fun r hr => mem_mob.2 (mem_av.1 hr).2

lemma card_kept (Z : Finset V) : (s.kept Z).card = min (s.w Z) s.θ := card_kp s.inj _

lemma kept_eq_av {Z : Finset V} (h : s.w Z ≤ s.θ) : s.kept Z = s.av Z := kp_eq_self h

lemma card_nb (v : V) : (s.nb v).card ≤ s.Δ := s.deg v

/-- Removing `P` makes at most `Δ |P|` more elements available. -/
lemma av_sdiff_card (Z P : Finset V) : (s.av (Z \ P) \ s.av Z).card ≤ s.Δ * P.card := by
  have h : s.av (Z \ P) \ s.av Z ⊆ P.biUnion s.nb := by
    intro r hr
    rw [mem_sdiff, mem_av, mem_av] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    push Not at h3
    obtain ⟨a, ha, hadj⟩ := h3 h1
    have haP : a ∈ P := by
      by_contra hc
      exact h2 a (mem_sdiff.2 ⟨ha, hc⟩) hadj
    exact mem_biUnion.2 ⟨a, haP, s.mem_nb.2 hadj.symm⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ _ fun v _ => card_nb v).trans_eq (mul_comm _ _))

lemma w_sdiff_le (Z P : Finset V) : s.w (Z \ P) ≤ s.w Z + s.Δ * P.card := by
  have h1 := card_sdiff_add_card_eq_card (av_anti (s := s) (sdiff_subset : Z \ P ⊆ Z))
  have h2 := av_sdiff_card (s := s) Z P
  unfold w; omega

lemma w_erase_le (Z : Finset V) (v : V) : s.w (Z.erase v) ≤ s.w Z + s.Δ := by
  have := w_sdiff_le (s := s) Z {v}
  rwa [card_singleton, mul_one, sdiff_singleton_eq_erase] at this

/-- Two sets which differ by one vertex have large common core. -/
lemma card_core (Z : Finset V) (p : V) :
    (s.kept Z).card ≤ (s.core Z ∩ s.core (tog p Z)).card + s.Δ + 2 ∧
    (s.kept (tog p Z)).card ≤ (s.core Z ∩ s.core (tog p Z)).card + s.Δ + 2 := by
  have key : ∀ Z : Finset V, p ∈ Z →
      (s.kept Z).card ≤ (s.core Z ∩ s.core (Z.erase p)).card + s.Δ + 2 ∧
      (s.kept (Z.erase p)).card ≤ (s.core Z ∩ s.core (Z.erase p)).card + s.Δ + 2 := by
    intro Z _
    have h1 := card_kp_le_cr (θ := s.θ) s.inj (av_anti (s := s) (erase_subset p Z))
    have h2 := av_sdiff_card (s := s) Z {p}
    rw [card_singleton, mul_one, sdiff_singleton_eq_erase] at h2
    have h3 : (s.kept (Z.erase p)).card ≤ (s.core Z ∩ s.core (Z.erase p)).card + s.Δ + 2 := by
      unfold kept core; omega
    refine ⟨le_trans ?_ h3, h3⟩
    rw [card_kept, card_kept]
    exact min_le_min_right _ (w_anti (erase_subset _ _))
  by_cases hp : p ∈ Z
  · rw [tog_of_mem hp]; exact key Z hp
  · have hp' : p ∈ tog p Z := by rw [mem_tog]; exact Or.inl ⟨rfl, hp⟩
    have := key _ hp'
    rw [← tog_of_mem hp', tog_tog, inter_comm] at this
    exact this.symm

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
  exact mem_av.2 ⟨hr.2, fun a ha => hS r hr.1 a ha⟩

lemma tog_mem_Γ {S : Finset V} (hS : S ∈ s.Γ) {r : V} (hr : r ∈ s.kept S) : tog r S ∈ s.Γ := by
  rw [mem_Γ] at hS ⊢
  have hrR := kept_subset_R S hr
  refine ⟨hS.1.tog (av_subset_mob S (kept_subset S hr)), ?_⟩
  rw [kept_congr (av_tog hrR S)]
  intro a ha
  rw [mem_inter, mem_tog] at ha
  rcases ha with ⟨⟨rfl, -⟩ | ⟨-, h⟩, haR⟩
  · exact hr
  · exact hS.2 (mem_inter.2 ⟨h, haR⟩)

end Setup

end IndepPos
