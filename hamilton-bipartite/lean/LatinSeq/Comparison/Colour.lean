module

public import LatinSeq.Glue
public import LatinSeq.Steps
public import OneFactorizations.Sequential.Templates

@[expose] public section

/-!
# Injective copies of a fixed pattern, a random set of rows versus a random regular graph

Transposition of `OneFactorizations/Sequential/Colour.lean`. Two vertex-disjoint edges are in the same row with probability exactly
`1 / (n - 1)`.

Origin. The comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words
in which every row is repeated, is that of Mira, preprint hexagon:2612.02237v1, Section 2.2 and Lemma 2.1.
-/

namespace LatinSeq.Compare

open Finset Filter Equiv
open OneFactorizations.Sequential (Del card_supersets Del_nonneg Del_succ Del_antitone Del_le_pow Del_expand)
open scoped Classical

noncomputable section

variable {n v w j : ℕ}

/-- A Latin square. -/
structure Fac (n : ℕ) where
  T : Fin n → Perm (Fin n)
  partl : IsPartial T

variable (Φ : Fac n)

lemma Fac.bij (x : Fin n) : Function.Bijective fun i => Φ.T i x := by
  have inj : Function.Injective fun i => Φ.T i x := by
    intro a b h
    by_contra hne
    exact Φ.partl hne x h
  exact ⟨inj, Finite.injective_iff_surjective.1 inj⟩

/-- The row where the column `x` contains `y`. -/
def Fac.col (x y : Fin n) : Fin n := (Equiv.ofBijective _ (Φ.bij x)).symm y

lemma Fac.apply_col (x y : Fin n) : Φ.T (Φ.col x y) x = y := (Equiv.ofBijective _ (Φ.bij x)).apply_symm_apply y

lemma Fac.col_iff {x y i : Fin n} : Φ.col x y = i ↔ Φ.T i x = y := by
  constructor
  · rintro rfl; exact Φ.apply_col x y
  · rintro rfl; exact (Equiv.ofBijective _ (Φ.bij x)).symm_apply_apply i

/-- Pairs of embeddings of the two sides. -/
abbrev Em (v w n : ℕ) := (Fin v ↪ Fin n) × (Fin w ↪ Fin n)

/-- The row of the image of an edge. -/
def ecol (f : Em v w n) (e : Fin v × Fin w) : Fin n := Φ.col (f.1 e.1) (f.2 e.2)

variable (H : Pat v w)

/-- The rows used by the copy `f`. -/
def used (f : Em v w n) : Finset (Fin n) := H.image (ecol Φ f)

lemma copy_iff (f : Em v w n) (S : Finset (Fin n)) : IsCopy H f.1 f.2 (colourGraphOn Φ.T S) ↔ used Φ H f ⊆ S := by
  unfold used
  rw [image_subset_iff]
  refine forall₂_congr fun e _ => ?_
  constructor
  · rintro ⟨i, hi, h⟩
    unfold ecol
    rwa [Φ.col_iff.2 h]
  · exact fun h => ⟨_, h, Φ.apply_col _ _⟩

/-- Two edges with the same row have no common vertex. -/
lemma ecol_ne (f : Em v w n) {p q : Fin v × Fin w} (hpq : p ≠ q) (h : ecol Φ f p = ecol Φ f q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have h1 := Φ.apply_col (f.1 p.1) (f.2 p.2)
  have h2 := Φ.apply_col (f.1 q.1) (f.2 q.2)
  change Φ.T (ecol Φ f p) (f.1 p.1) = f.2 p.2 at h1
  change Φ.T (ecol Φ f q) (f.1 q.1) = f.2 q.2 at h2
  rw [h] at h1
  constructor
  · intro e
    rw [e, h2] at h1
    exact hpq (Prod.ext e (f.2.injective h1.symm))
  · intro e
    rw [e, ← h2] at h1
    exact hpq (Prod.ext (f.1.injective ((Φ.T _).injective h1)) e)

/-! ## The averages -/

lemma avgSub_inj (hj : j ≤ n) : avgSub j Φ.T (inj H) = ∑ f : Em v w n, Del n j (used Φ H f).card := by
  have h1 : ∀ S : Finset (Fin n), inj H (colourGraphOn Φ.T S) =
      ∑ f : Em v w n, if used Φ H f ⊆ S then (1 : ℝ) else 0 := by
    intro S
    unfold inj
    rw [sum_boole]
    congr 2
    ext f
    simp only [mem_filter, mem_univ, true_and, copy_iff]
  unfold avgSub
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun f _ => ?_
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : used Φ H f = ∅ := eq_empty_of_forall_notMem fun i => i.elim0
    have hj0 : j = 0 := by omega
    subst hj0
    simp [this, Del]
  · have : NeZero n := ⟨h0.ne'⟩
    rw [sum_boole, card_supersets _ hj]

lemma Emu_inj (j : ℕ) : Emu n j (inj H) =
    ∑ f : Em v w n, Emu n j (fun G => if IsCopy H f.1 f.2 G then 1 else 0) := by
  unfold Emu
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  unfold inj
  rw [sum_boole]

/-! ## Pairs of edges in the same row -/

/-- Ordered pairs of edges without a common vertex. -/
def Dpairs : Finset ((Fin v × Fin w) × (Fin v × Fin w)) :=
  H.offDiag.filter fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2

lemma card_fst_pairs : (H.offDiag.filter fun q => q.1.1 = q.2.1).card =
    ∑ x, (H.filter fun e => e.1 = x).offDiag.card := by
  rw [card_eq_sum_card_fiberwise (f := fun q => q.1.1) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => congrArg card ?_
  ext q
  simp only [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨h1, h5⟩, ⟨h2, h4.symm.trans h5⟩, h3⟩
  · rintro ⟨⟨h1, h5⟩, ⟨h2, h6⟩, h3⟩
    exact ⟨⟨⟨h1, h2, h3⟩, h5.trans h6.symm⟩, h5⟩

lemma card_snd_pairs : (H.offDiag.filter fun q => q.1.2 = q.2.2).card =
    ∑ y, (H.filter fun e => e.2 = y).offDiag.card := by
  rw [card_eq_sum_card_fiberwise (f := fun q => q.1.2) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => congrArg card ?_
  ext q
  simp only [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨h1, h5⟩, ⟨h2, h4.symm.trans h5⟩, h3⟩
  · rintro ⟨⟨h1, h5⟩, ⟨h2, h6⟩, h3⟩
    exact ⟨⟨⟨h1, h2, h3⟩, h5.trans h6.symm⟩, h5⟩

lemma card_Dpairs : ((Dpairs H).card : ℝ) + 2 * (cherries H : ℝ) = H.card * ((H.card : ℝ) - 1) := by
  have od : ∀ s : Finset (Fin v × Fin w), (s.offDiag.card : ℝ) = s.card * ((s.card : ℝ) - 1) := by
    intro s
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have h2 : ∀ s : Finset (Fin v × Fin w), (s.offDiag.card : ℝ) = 2 * (s.card.choose 2 : ℝ) := by
    intro s
    rw [od, Nat.cast_choose_two]; ring
  have split : H.offDiag.card = (Dpairs H).card + ((H.offDiag.filter fun q => q.1.1 = q.2.1).card +
      (H.offDiag.filter fun q => q.1.2 = q.2.2).card) := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Dpairs, mem_union, mem_filter]
      tauto
    · refine disjoint_left.2 fun q h1 h2 => ?_
      simp only [Dpairs, mem_union, mem_filter] at h1 h2
      tauto
    · refine disjoint_left.2 fun q h1 h2 => ?_
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      obtain ⟨-, h4⟩ := mem_filter.1 h2
      exact (mem_offDiag.1 h1).2.2 (Prod.ext h3 h4)
  have h3 := congrArg (fun k : ℕ => (k : ℝ)) split
  rw [card_fst_pairs, card_snd_pairs] at h3
  simp only [Nat.cast_add, Nat.cast_sum, h2, ← mul_sum] at h3
  rw [← h2, od] at h3
  unfold cherries
  push_cast
  linarith

/-- For two edges without common vertex, a proportion `1/(n-1)` of the copies puts them in the same row. -/
lemma card_same {a b : Fin v} {c e : Fin w} (hab : a ≠ b) (hce : c ≠ e) :
    (univ.filter fun f : Em v w n => ecol Φ f (a, c) = ecol Φ f (b, e)).card * (n - 1) = Fintype.card (Em v w n) := by
  set G := univ.filter fun f : Em v w n => ecol Φ f (a, c) = ecol Φ f (b, e) with hG
  set W : Em v w n → Finset (Fin n) := fun f => univ.erase (f.2 c) with hW
  have hWcard : ∀ f, (W f).card = n - 1 := by
    intro f
    rw [hW]
    simp only
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  set y : Em v w n → Fin n := fun f => Φ.T (ecol Φ f (a, c)) (f.1 b) with hy
  have hyc : ∀ f : Em v w n, y f ≠ f.2 c := by
    intro f h
    have h1 : Φ.T (ecol Φ f (a, c)) (f.1 a) = f.2 c := Φ.apply_col _ _
    exact hab (f.1.injective ((Φ.T _).injective (h1.trans h.symm)))
  have hgood : ∀ f ∈ G, f.2 e = y f := by
    intro f hf
    have h := (mem_filter.1 hf).2
    simp only [hy]
    rw [h]
    exact (Φ.apply_col _ _).symm
  have hy' : ∀ f g : Em v w n, f.1 = g.1 → f.2 c = g.2 c → y f = y g := by
    intro f g h1 h2
    simp only [hy, ecol, h1, h2]
  have key : (G.sigma W).card = (univ : Finset (Em v w n)).card := by
    refine card_bij (fun q _ => (q.1.1, q.1.2.trans (swap (q.1.2 e) q.2).toEmbedding)) (fun _ _ => mem_univ _) ?_ ?_
    · rintro ⟨f, z⟩ h1 ⟨g, z'⟩ h2 h
      rw [mem_sigma] at h1 h2
      dsimp only at h h1 h2
      obtain ⟨hf1, hf2⟩ := Prod.mk.inj h
      have hz : z = z' := by
        have := DFunLike.congr_fun hf2 e
        simpa using this
      subst hz
      have fix : ∀ ψ : Em v w n, z ∈ W ψ → (ψ.2.trans (swap (ψ.2 e) z).toEmbedding) c = ψ.2 c := by
        intro ψ hz
        exact swap_apply_of_ne_of_ne (ψ.2.injective.ne hce) (mem_erase.1 hz).1.symm
      have e1 : f.2 c = g.2 c := by rw [← fix f h1.2, hf2, fix g h2.2]
      have e4 : f.2 e = g.2 e := by rw [hgood f h1.1, hgood g h2.1, hy' f g hf1 e1]
      have : f = g := by
        refine Prod.ext hf1 ?_
        ext x
        have := DFunLike.congr_fun hf2 x
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, e4] at this
        exact congrArg Fin.val ((swap (g.2 e) z).injective this)
      subst this; rfl
    · intro ψ _
      set f : Em v w n := (ψ.1, ψ.2.trans (swap (y ψ) (ψ.2 e)).toEmbedding) with hf
      have fc : f.2 c = ψ.2 c := swap_apply_of_ne_of_ne (hyc ψ).symm (ψ.2.injective.ne hce)
      have fe : f.2 e = y ψ := by simp [hf]
      have yf : y f = y ψ := hy' _ _ rfl fc
      have hfG : f ∈ G := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h1 : Φ.T (ecol Φ f (a, c)) (f.1 b) = f.2 e := by rw [fe]; exact yf
        exact (Φ.col_iff.2 h1).symm
      refine ⟨⟨f, ψ.2 e⟩, mem_sigma.2 ⟨hfG, mem_erase.2 ⟨?_, mem_univ _⟩⟩, ?_⟩
      · change ψ.2 e ≠ f.2 c
        rw [fc]; exact ψ.2.injective.ne hce.symm
      · refine Prod.ext rfl ?_
        ext x
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, fe]
        simp only [hf, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
        rw [swap_apply_self]
  rw [card_sigma, sum_congr rfl fun f _ => hWcard f, sum_const, smul_eq_mul, card_univ] at key
  exact key

/-- Number of ordered pairs of disjoint edges in the same row. -/
def msame (f : Em v w n) : ℕ := ((Dpairs H).filter fun q => ecol Φ f q.1 = ecol Φ f q.2).card

lemma sum_msame (hn : 2 ≤ n) : ∑ f : Em v w n, (msame Φ H f : ℝ) =
    (Dpairs H).card * (Fintype.card (Em v w n) : ℝ) / ((n : ℝ) - 1) := by
  have h3 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [eq_div_iff h3.ne']
  have e : ∑ f : Em v w n, (msame Φ H f : ℝ) = ∑ q ∈ Dpairs H,
      ((univ.filter fun f : Em v w n => ecol Φ f q.1 = ecol Φ f q.2).card : ℝ) := by
    unfold msame
    simp only [← sum_boole]
    rw [sum_comm]
  rw [e, sum_mul]
  have : ∀ q ∈ Dpairs H,
      ((univ.filter fun f : Em v w n => ecol Φ f q.1 = ecol Φ f q.2).card : ℝ) * ((n : ℝ) - 1) =
        (Fintype.card (Em v w n) : ℝ) := by
    rintro ⟨⟨a, c⟩, ⟨b, e⟩⟩ hq
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
    have h := congrArg (fun k : ℕ => (k : ℝ)) (card_same Φ h1 h2)
    simp only [Nat.cast_mul] at h
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

lemma msame_of_injOn {f : Em v w n} (h : (used Φ H f).card = H.card) : msame Φ H f = 0 := by
  rw [msame, card_eq_zero, filter_eq_empty_iff]
  intro q hq h'
  have hq := mem_offDiag.1 (mem_filter.1 hq).1
  exact hq.2.2 (card_image_iff.1 h hq.1 hq.2.1 h')

lemma msame_of_one {f : Em v w n} (h : (used Φ H f).card + 1 = H.card) : msame Φ H f = 2 := by
  set g := ecol Φ f with hg
  have hni : ¬ Set.InjOn g H := by
    intro hi
    have := card_image_of_injOn hi
    unfold used at h
    rw [← hg] at h
    omega
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ H, ∃ y ∈ H, g x = g y ∧ x ≠ y := by
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hni
    exact ⟨x, hx, y, hy, h1, h2⟩
  have hinj : Set.InjOn g (H.erase y) := by
    refine card_image_iff.1 ?_
    have : (H.erase y).image g = used Φ H f := by
      unfold used
      rw [← hg]
      refine subset_antisymm (image_subset_image (erase_subset _ _)) fun c hc => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
      by_cases hzy : z = y
      · exact mem_image.2 ⟨x, mem_erase.2 ⟨hne, hx⟩, by rw [hzy, hxy]⟩
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hzy, hz⟩)
    rw [this, card_erase_of_mem hy]
    omega
  have hd := ecol_ne Φ f hne hxy
  have key : (Dpairs H).filter (fun q => g q.1 = g q.2) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [Dpairs, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hab⟩, -⟩, hfab⟩
      by_cases h1 : a = y
      · subst h1
        have hb' : b ∈ H.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hx' : x ∈ H.erase a := mem_erase.2 ⟨hne, hx⟩
        exact Or.inr ⟨rfl, hinj hb' hx' (hfab.symm.trans hxy.symm)⟩
      · have ha' : a ∈ H.erase y := mem_erase.2 ⟨h1, ha⟩
        by_cases h2 : b = y
        · subst h2
          have hx' : x ∈ H.erase b := mem_erase.2 ⟨hne, hx⟩
          exact Or.inl ⟨hinj ha' hx' (hfab.trans hxy.symm), rfl⟩
        · have hb' : b ∈ H.erase y := mem_erase.2 ⟨h2, hb⟩
          exact absurd (hinj ha' hb' hfab) hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hx, hy, hne⟩, hd⟩, hxy⟩
      · exact ⟨⟨⟨hy, hx, hne.symm⟩, hd.1.symm, hd.2.symm⟩, hxy.symm⟩
  unfold msame
  rw [← hg, key, card_pair]
  intro h
  exact hne (Prod.mk.inj h).1

/-! ## Decomposition of the average -/

/-- The part which is not given by the two main terms. -/
def brk (j : ℕ) (f : Em v w n) : ℝ :=
  Del n j (used Φ H f).card - Del n j H.card - (msame Φ H f : ℝ) / 2 * (Del n j (H.card - 1) - Del n j H.card)

lemma avgSub_inj_decomp (hj : j ≤ n) (hn : 2 ≤ n) :
    avgSub j Φ.T (inj H) = (Fintype.card (Em v w n) : ℝ) *
        (Del n j H.card + ((Dpairs H).card : ℝ) / 2 / ((n : ℝ) - 1) * (Del n j (H.card - 1) - Del n j H.card)) +
      ∑ f : Em v w n, brk Φ H j f := by
  rw [avgSub_inj Φ H hj]
  have e : ∀ f : Em v w n, Del n j (used Φ H f).card = Del n j H.card + (msame Φ H f : ℝ) *
        ((Del n j (H.card - 1) - Del n j H.card) / 2) + brk Φ H j f := by
    intro f; unfold brk; ring
  simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  rw [sum_msame Φ H hn]
  ring

lemma abs_brk_le (hj : j ≤ n) (hn : 0 < n) (f : Em v w n) :
    |brk Φ H j f| ≤ if (used Φ H f).card + 2 ≤ H.card then
      (1 + (H.card : ℝ) ^ 2) * Del n j (used Φ H f).card else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  set E := H.card with hE
  have hν : (used Φ H f).card ≤ E := card_image_le
  split
  swap
  · rename_i h
    have : (used Φ H f).card = E ∨ (used Φ H f).card + 1 = E := by omega
    have hz : brk Φ H j f = 0 := by
      unfold brk
      rcases this with h1 | h1
      · rw [msame_of_injOn Φ H h1, ← hE, h1]; simp
      · rw [msame_of_one Φ H h1, ← hE, show E - 1 = (used Φ H f).card by omega]
        push_cast; ring
    rw [hz, abs_zero]
  rename_i h
  have h1 := Del_antitone (d := n) hj (show (used Φ H f).card ≤ E - 1 by omega)
  have h2 := Del_antitone (d := n) hj (show E - 1 ≤ E by omega)
  have h3 := Del_nonneg n j E
  have hm : (msame Φ H f : ℝ) ≤ (E : ℝ) ^ 2 := by
    have : msame Φ H f ≤ E * E := by
      refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      rw [offDiag_card, ← hE]; omega
    rw [sq]; exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ msame Φ H f := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (show Del n j (E - 1) - Del n j E ≤
    Del n j (used Φ H f).card by linarith) (show 0 ≤ (msame Φ H f : ℝ) / 2 by positivity)
  have h5 := mul_nonneg (show 0 ≤ (msame Φ H f : ℝ) / 2 by positivity)
    (show 0 ≤ Del n j (E - 1) - Del n j E by linarith)
  have h6 := mul_le_mul_of_nonneg_right (show (msame Φ H f : ℝ) / 2 ≤ (E : ℝ) ^ 2 by
    linarith [sq_nonneg (E : ℝ)]) (Del_nonneg n j (used Φ H f).card)
  unfold brk
  rw [← hE, abs_le]
  constructor <;> nlinarith

/-! ## The two main terms -/

lemma main_terms {d j e : ℕ} (he : 1 ≤ e) (hje : 2 * e + 4 ≤ j) (hjd : j ≤ d) {D ι : ℝ}
    (hD : 0 ≤ D) (hDe : D ≤ (e : ℝ) ^ 2) (hDι : D + ι = (e.choose 2 : ℝ)) :
    |Del d j e + D / ((d : ℝ) - 1) * (Del d j (e - 1) - Del d j e) -
        ((j : ℝ) / d) ^ e * (1 - ι * (1 / j - 1 / d))| ≤
      29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * ((j : ℝ) / d) ^ e := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨r, hr, hr0, hr1, hrb⟩ := Del_expand (i := e) he le_rfl hje hjd
  obtain ⟨r', hr', hr0', hr1', hrb'⟩ := Del_expand (i := e - 1) he (Nat.sub_le _ _) hje hjd
  have hj0 : 0 < j := by omega
  set δ : ℝ := 1 / j - 1 / d with hδ
  set p : ℝ := (j : ℝ) / d with hp
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hdr : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hdp : (0 : ℝ) < d := lt_of_lt_of_le hjr hdr
  have hjer : 2 * (e : ℝ) + 4 ≤ j := by exact_mod_cast hje
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hp0 : 0 < p := div_pos hjr hdp
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le hjr hdr)
  have hδj : δ ≤ 1 / j := by
    have : (0 : ℝ) ≤ 1 / d := by positivity
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hde : (0 : ℝ) < (d : ℝ) - e + 1 := by linarith
  set q : ℝ := (d : ℝ) ^ 2 / (((d : ℝ) - e + 1) * ((d : ℝ) - 1)) with hq
  have hsecond : (Del d j (e - 1) - Del d j e) / ((d : ℝ) - 1) = p ^ e * (δ * r' * q) := by
    have h1 := Del_succ d j (e - 1) (by omega) (by omega)
    rw [show e - 1 + 1 = e by omega, Nat.cast_sub he, Nat.cast_one] at h1
    have h2 : (d : ℝ) - ((e : ℝ) - 1) = (d : ℝ) - e + 1 := by ring
    have hpow : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    rw [h1, hr', h2, hpow, hq, hδ, hp]
    have h3 : (j : ℝ) ≠ 0 := hjr.ne'
    have h4 : (d : ℝ) ≠ 0 := hdp.ne'
    have h5 := hde.ne'
    have h6 := hd2.ne'
    field_simp
    ring
  have hq1 : |q - 1| ≤ 8 * ((e : ℝ) + 1) / d := by
    have hden : (d : ℝ) / 2 * ((d : ℝ) / 2) ≤ ((d : ℝ) - e + 1) * ((d : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hde.le
    have e1 : q - 1 = ((d : ℝ) * e - e + 1) / (((d : ℝ) - e + 1) * ((d : ℝ) - 1)) := by
      rw [hq, div_sub_one (mul_pos hde hd2).ne']
      congr 1
      ring
    have hnum : 0 ≤ (d : ℝ) * e - e + 1 := by nlinarith
    rw [e1, abs_of_nonneg (div_nonneg hnum (mul_pos hde hd2).le), div_le_div_iff₀ (mul_pos hde hd2) hdp]
    have h2 : (d : ℝ) * e - e + 1 ≤ 2 * d * ((e : ℝ) + 1) := by
      nlinarith [mul_nonneg hdp.le (show (0:ℝ) ≤ e by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hdp.le
    have h4 := mul_le_mul_of_nonneg_left hden (show (0:ℝ) ≤ 8 * ((e : ℝ) + 1) by positivity)
    nlinarith
  have hrq : |r' * q - 1| ≤ 23 * (e : ℝ) ^ 4 / j := by
    have h1 : |r' - 1| ≤ 7 * (e : ℝ) ^ 4 / j := by
      have hc : (((e - 1).choose 2 : ℕ) : ℝ) ≤ (e : ℝ) ^ 2 := by
        exact_mod_cast (Nat.choose_le_pow (e - 1) 2).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
      have h2 : ((e - 1).choose 2 : ℝ) * δ ≤ (e : ℝ) ^ 4 / j := by
        refine (mul_le_mul hc hδj hδ0 (by positivity)).trans ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ her (by norm_num)) hjr.le
      have h3 : 6 * (e : ℝ) ^ 4 / j ^ 2 ≤ 6 * (e : ℝ) ^ 4 / j := by
        refine div_le_div_of_nonneg_left (by positivity) hjr ?_
        nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by linarith) hjr.le]
      have h4 : 7 * (e : ℝ) ^ 4 / j = 6 * (e : ℝ) ^ 4 / j + (e : ℝ) ^ 4 / j := by ring
      have h5 : 0 ≤ ((e - 1).choose 2 : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
      have h6 : 0 ≤ (e : ℝ) ^ 4 / j := by positivity
      rw [abs_le] at hrb' ⊢
      constructor <;> linarith
    have h7 : |r' * (q - 1)| ≤ 16 * (e : ℝ) ^ 4 / j := by
      rw [abs_mul, abs_of_nonneg hr0']
      refine (mul_le_of_le_one_left (abs_nonneg _) hr1').trans (hq1.trans ?_)
      have h8 : 8 * ((e : ℝ) + 1) ≤ 16 * (e : ℝ) ^ 4 := by
        have := pow_le_pow_right₀ her (show 1 ≤ 4 by norm_num)
        rw [pow_one] at this
        linarith
      exact (div_le_div_of_nonneg_right h8 hdp.le).trans
        (div_le_div_of_nonneg_left (by positivity) hjr hdr)
    have e1 : r' * q - 1 = (r' - 1) + r' * (q - 1) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add h1 h7).trans_eq ?_)
    ring
  have hfirst : Del d j e = p ^ e * r := hr
  have e1 : Del d j e + D / ((d : ℝ) - 1) * (Del d j (e - 1) - Del d j e) -
        p ^ e * (1 - ι * δ) =
      p ^ e * ((r - (1 - (e.choose 2 : ℝ) * δ)) + D * δ * (r' * q - 1)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hsecond, hfirst, ← hDι]
    ring
  rw [e1, abs_mul, abs_of_pos (pow_pos hp0 _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hp0 _).le
  have h9 : |D * δ * (r' * q - 1)| ≤ 23 * (e : ℝ) ^ 6 / j ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hD hδ0)]
    refine (mul_le_mul (mul_le_mul hDe hδj hδ0 (by positivity)) hrq (abs_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  have h10 : 6 * (e : ℝ) ^ 4 / j ^ 2 ≤ 6 * (e : ℝ) ^ 6 / j ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := pow_le_pow_right₀ her (show 4 ≤ 6 by norm_num)
    linarith
  have h11 : 29 * (e : ℝ) ^ 6 / j ^ 2 = 6 * (e : ℝ) ^ 6 / j ^ 2 + 23 * (e : ℝ) ^ 6 / j ^ 2 := by
    ring
  refine (abs_add_le _ _).trans ?_
  linarith

end

end LatinSeq.Compare
