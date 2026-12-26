module

public import LatinSeq.Steps
public import OneFactorizations.Inclusion.Tail

@[expose] public section

/-!
# There are many regular bipartite graphs

A graph is a family `T : Fin n → Finset (Fin n)` (neighbours of each vertex of one side). Among the families with all
the degrees on the other side equal to `j`, the most frequent degree sequence is the regular one (`regular_max`).
Hence `choose_le_regs`: `C(n,j)^n ≤ (n+1)^n |regs n j|`.
-/

namespace LatinSeq.NormExp

open Finset
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- Families with degrees `j` on the second side and `d` on the first side. -/
def withDeg (j : ℕ) (d : Fin n → ℕ) : Finset (Fin n → Finset (Fin n)) :=
  univ.filter fun T => (∀ s, (univ.filter fun c => s ∈ T c).card = j) ∧ ∀ c, (T c).card = d c

lemma exists_inj (s : Finset (Fin n)) (k : ℕ) (hk : s.card + 2 ≤ 2 * k) :
    ∃ f : Finset (Fin n) → Finset (Fin n),
      Set.MapsTo f (s.powersetCard k) (s.powersetCard (k - 1)) ∧ Set.InjOn f (s.powersetCard k) := by
  have hcard : (s.powersetCard k).card ≤ (s.powersetCard (k - 1)).card := by
    rw [card_powersetCard, card_powersetCard]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [Nat.succ_eq_add_one, Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := s.powersetCard k) (s := s.powersetCard (k - 1)) (by rw [Fintype.card_coe]; exact hcard)
  refine ⟨fun A => if hA : A ∈ s.powersetCard k then f ⟨A, hA⟩ else A, fun A hA => ?_, fun A hA B hB e => ?_⟩
  · have hA' : A ∈ s.powersetCard k := hA
    simp only [dif_pos hA']
    exact hf ⟨_, rfl⟩
  · have hA' : A ∈ s.powersetCard k := hA
    have hB' : B ∈ s.powersetCard k := hB
    simp only [dif_pos hA', dif_pos hB'] at e
    exact congrArg Subtype.val (f.injective e)

/-- A choice of these injections. -/
def Fi (s : Finset (Fin n)) (k : ℕ) : Finset (Fin n) → Finset (Fin n) :=
  if hk : s.card + 2 ≤ 2 * k then Classical.choose (exists_inj s k hk) else id

lemma Fi_spec (s : Finset (Fin n)) (k : ℕ) (hk : s.card + 2 ≤ 2 * k) :
    Set.MapsTo (Fi s k) (s.powersetCard k) (s.powersetCard (k - 1)) ∧ Set.InjOn (Fi s k) (s.powersetCard k) := by
  unfold Fi
  rw [dif_pos hk]
  exact Classical.choose_spec (exists_inj s k hk)

lemma split_sum {u v : Fin n} (huv : u ≠ v) (g : Fin n → ℕ) :
    ∑ x, g x = g u + g v + ∑ x ∈ (univ.erase u).erase v, g x := by
  rw [← add_sum_erase univ g (mem_univ u), ← add_sum_erase _ g (mem_erase.2 ⟨huv.symm, mem_univ v⟩), add_assoc]

section Sets

variable {I D B : Finset (Fin n)}

lemma set1 (hB : B ⊆ D) : (I ∪ B) ∩ (I ∪ (D \ B)) = I := by
  ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto

lemma set2 (hI : Disjoint I D) (hB : B ⊆ D) : (I ∪ B) \ (I ∪ (D \ B)) = B := by
  ext x
  have h1 : x ∈ I → x ∉ D := fun h h' => disjoint_left.1 hI h h'
  have h2 : x ∈ B → x ∈ D := fun h => hB h
  simp only [mem_union, mem_sdiff]; tauto

lemma set3 (hI : Disjoint I D) (hB : B ⊆ D) : ((I ∪ B) ∪ (I ∪ (D \ B))) \ I = D := by
  ext x
  have h1 : x ∈ I → x ∉ D := fun h h' => disjoint_left.1 hI h h'
  have h2 : x ∈ B → x ∈ D := fun h => hB h
  simp only [mem_union, mem_sdiff]; tauto

end Sets

/-- Moving a neighbour from a large degree to a small one. -/
lemma move {u v : Fin n} (huv : u ≠ v) (d : Fin n → ℕ) (h : d v + 2 ≤ d u) :
    (withDeg j d).card ≤ (withDeg j fun x => if x = u then d u - 1 else if x = v then d v + 1 else d x).card := by
  let I : (Fin n → Finset (Fin n)) → Finset (Fin n) := fun T => T u ∩ T v
  let D : (Fin n → Finset (Fin n)) → Finset (Fin n) := fun T => (T u \ T v) ∪ (T v \ T u)
  let A : (Fin n → Finset (Fin n)) → Finset (Fin n) := fun T => T u \ T v
  let B : (Fin n → Finset (Fin n)) → Finset (Fin n) := fun T => Fi (D T) (A T).card (A T)
  have ID : ∀ T, Disjoint (I T) (D T) := by
    intro T
    refine disjoint_left.2 fun x h1 h2 => ?_
    simp only [I, D, mem_inter, mem_union, mem_sdiff] at h1 h2
    tauto
  have AD : ∀ T, A T ⊆ D T := fun T => subset_union_left
  have eu : ∀ T : Fin n → Finset (Fin n), T u = I T ∪ A T := by
    intro T; ext x; simp only [I, A, mem_inter, mem_union, mem_sdiff]; tauto
  have ev : ∀ T : Fin n → Finset (Fin n), T v = I T ∪ (D T \ A T) := by
    intro T; ext x; simp only [I, A, D, mem_inter, mem_union, mem_sdiff]; tauto
  have cu : ∀ (T : Fin n → Finset (Fin n)) (C : Finset (Fin n)), C ⊆ D T →
      (I T ∪ C).card = (I T).card + C.card ∧ (I T ∪ (D T \ C)).card + C.card = (I T).card + (D T).card := by
    intro T C hC
    refine ⟨card_union_of_disjoint (disjoint_of_subset_right hC (ID T)), ?_⟩
    rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset (ID T)), add_assoc, card_sdiff_add_card_eq_card hC]
  have info : ∀ T ∈ withDeg j d, d u + (D T).card = d v + 2 * (A T).card := by
    intro T hT
    have hd := (mem_filter.1 hT).2.2
    have h1 := cu T (A T) (AD T)
    rw [← eu, ← ev, hd, hd] at h1
    omega
  have hB : ∀ T ∈ withDeg j d, B T ⊆ D T ∧ (B T).card + 1 = (A T).card := by
    intro T hT
    have hi := info T hT
    have hk : (D T).card + 2 ≤ 2 * (A T).card := by omega
    have hm := mem_powersetCard.1 ((Fi_spec _ _ hk).1
      (show A T ∈ (D T).powersetCard (A T).card from mem_powersetCard.2 ⟨AD T, rfl⟩))
    exact ⟨hm.1, by have := hm.2; change (B T).card = _ at this; omega⟩
  let φ : (Fin n → Finset (Fin n)) → Fin n → Finset (Fin n) := fun T c =>
    if c = u then I T ∪ B T else if c = v then I T ∪ (D T \ B T) else T c
  have φu : ∀ T, φ T u = I T ∪ B T := fun T => if_pos rfl
  have φv : ∀ T, φ T v = I T ∪ (D T \ B T) := fun T => by simp only [φ, if_neg huv.symm, if_true]
  have φo : ∀ T c, c ≠ u → c ≠ v → φ T c = T c := fun T c h1 h2 => by simp only [φ, if_neg h1, if_neg h2]
  refine card_le_card_of_injOn φ (fun T hT => ?_) fun T hT T' hT' e => ?_
  · have hT : T ∈ withDeg j d := hT
    obtain ⟨-, hc, hd⟩ := mem_filter.1 hT
    obtain ⟨b1, b2⟩ := hB T hT
    refine mem_filter.2 ⟨mem_univ _, fun s => ?_, fun c => ?_⟩
    · rw [← hc s, card_filter, card_filter, split_sum huv, split_sum huv (fun c => if s ∈ T c then 1 else 0)]
      congr 1
      · rw [φu, φv]
        have h1 : s ∈ B T → s ∈ D T := fun h => b1 h
        have h2 : s ∈ I T → s ∉ D T := fun h h' => disjoint_left.1 (ID T) h h'
        have h3 := eu T
        have h4 := ev T
        have h5 : s ∈ A T → s ∈ D T := fun h => AD T h
        rw [h3, h4]
        simp only [mem_union, mem_sdiff]
        by_cases p1 : s ∈ I T <;> by_cases p2 : s ∈ D T <;> by_cases p3 : s ∈ B T <;> by_cases p4 : s ∈ A T <;>
          simp_all
      · refine sum_congr rfl fun c hc => ?_
        rw [mem_erase, mem_erase] at hc
        rw [φo T c hc.2.1 hc.1]
    · have c1 := cu T (A T) (AD T)
      have c2 := cu T (B T) b1
      rw [← eu, ← ev, hd, hd] at c1
      dsimp only
      split_ifs with h1 h2
      · subst h1; rw [φu]; omega
      · subst h2; rw [φv]; omega
      · rw [φo T c h1 h2, hd]
  · have hT : T ∈ withDeg j d := hT
    have hT' : T' ∈ withDeg j d := hT'
    have b1 := (hB T hT).1
    have b1' := (hB T' hT').1
    have e1 : I T ∪ B T = I T' ∪ B T' := by rw [← φu, ← φu, e]
    have e2 : I T ∪ (D T \ B T) = I T' ∪ (D T' \ B T') := by rw [← φv, ← φv, e]
    have eI : I T = I T' := by rw [← set1 (I := I T) b1, e1, e2, set1 b1']
    have eB : B T = B T' := by rw [← set2 (ID T) b1, e1, e2, set2 (ID T') b1']
    have eD : D T = D T' := by
      have h1 := set3 (ID T) b1
      have h2 := set3 (ID T') b1'
      rw [← h1, ← h2, e1, e2, eI]
    have ek : (A T).card = (A T').card := by
      have := info T hT
      have := info T' hT'
      rw [← eD] at this
      omega
    have eA : A T = A T' := by
      have hk : (D T).card + 2 ≤ 2 * (A T).card := by have := info T hT; omega
      have eF : Fi (D T) (A T).card (A T) = Fi (D T) (A T).card (A T') := by
        have : B T = B T' := eB
        simp only [B] at this
        rw [this, ← eD, ek]
      refine (Fi_spec _ _ hk).2 ?_ ?_ eF
      · exact mem_powersetCard.2 ⟨AD T, rfl⟩
      · exact mem_powersetCard.2 ⟨by rw [eD]; exact AD T', ek.symm⟩
    funext c
    by_cases h1 : c = u
    · subst h1; rw [eu T, eu T', eI, eA]
    by_cases h2 : c = v
    · subst h2; rw [ev T, ev T', eI, eA, eD]
    rw [← φo T c h1 h2, ← φo T' c h1 h2, e]

lemma regular_max (d : Fin n → ℕ) (hd : ∑ x, d x = n * j) :
    (withDeg j d).card ≤ (withDeg j fun _ : Fin n => j).card := by
  induction hm : ∑ x, d x ^ 2 using Nat.strong_induction_on generalizing d with
  | _ m ih =>
    by_cases hc : ∀ x, d x = j
    · rw [funext hc]
    have hsum : ∑ x, d x = ∑ _x : Fin n, j := by
      rw [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨x, hx⟩ := not_forall.1 hc
    have hu : ∃ u, j < d u := by
      by_contra h
      push Not at h
      have : ∑ x, d x < ∑ _x : Fin n, j :=
        sum_lt_sum (fun y _ => h y) ⟨x, mem_univ _, lt_of_le_of_ne (h x) hx⟩
      omega
    have hv : ∃ v, d v < j := by
      by_contra h
      push Not at h
      have : ∑ _x : Fin n, j < ∑ x, d x :=
        sum_lt_sum (fun y _ => h y) ⟨x, mem_univ _, lt_of_le_of_ne (h x) (Ne.symm hx)⟩
      omega
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := hv
    have huv : u ≠ v := by rintro rfl; omega
    refine (move huv d (by omega)).trans ?_
    set d' : Fin n → ℕ := fun x => if x = u then d u - 1 else if x = v then d v + 1 else d x with hd'
    have same : ∀ y ∈ (univ.erase u).erase v, d' y = d y := by
      intro y hy
      rw [mem_erase, mem_erase] at hy
      simp [hd', hy.1, hy.2.1]
    have du : d' u = d u - 1 := by simp [hd']
    have dv : d' v = d v + 1 := by simp [hd', huv.symm]
    have s1 : ∑ x, d' x = n * j := by
      refine Eq.trans ?_ hd
      rw [split_sum huv d', split_sum huv d, sum_congr rfl same, du, dv]
      congr 1
      omega
    have s2 : ∑ x, d' x ^ 2 < m := by
      rw [← hm, split_sum huv (fun x => d' x ^ 2), split_sum huv (fun x => d x ^ 2),
        sum_congr rfl fun y hy => by rw [same y hy], du, dv]
      obtain ⟨a, ha⟩ : ∃ a, d u = a + 1 := ⟨d u - 1, by omega⟩
      have : d v + 1 ≤ a := by omega
      rw [ha, Nat.add_sub_cancel]
      nlinarith
    exact ih _ s2 d' s1 rfl

/-! ## The number of regular graphs -/

lemma card_regs_withDeg : (regs n j).card = (withDeg j fun _ : Fin n => j).card := by
  refine card_bij' (fun G _ => fun c => univ.filter (G c)) (fun T _ => fun c s => s ∈ T c) (fun G hG => ?_)
    (fun T hT => ?_) (fun G _ => ?_) fun T _ => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hG
    refine mem_filter.2 ⟨mem_univ _, fun s => ?_, h1⟩
    rw [← h2 s]
    congr 1
    ext c; simp
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_univ _, fun c => ?_, fun s => ?_⟩
    · exact (congrArg card (by ext s; simp)).trans (h2 c)
    · exact (congrArg card (by ext c; simp)).trans (h1 s)
  · funext c s; simp
  · funext c; ext s; simp

/-- The families with all degrees `j` on the second side. -/
lemma card_colreg : (univ.filter fun T : Fin n → Finset (Fin n) =>
    ∀ s, (univ.filter fun c => s ∈ T c).card = j).card = n.choose j ^ n := by
  have e : (Fintype.piFinset fun _ : Fin n => (univ : Finset (Fin n)).powersetCard j).card = n.choose j ^ n := by
    rw [Fintype.card_piFinset_const, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← e]
  refine card_bij' (fun T _ => fun s => univ.filter fun c => s ∈ T c) (fun T _ => fun c => univ.filter fun s => c ∈ T s)
    (fun T hT => ?_) (fun T hT => ?_) (fun T _ => ?_) fun T _ => ?_
  · exact Fintype.mem_piFinset.2 fun s => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hT).2 s⟩
  · refine mem_filter.2 ⟨mem_univ _, fun s => ?_⟩
    rw [← (mem_powersetCard.1 (Fintype.mem_piFinset.1 hT s)).2]
    congr 1
    ext c; simp
  · funext c; ext s; simp
  · funext c; ext s; simp

/-- **There are many regular graphs.** -/
lemma choose_le_regs : n.choose j ^ n ≤ (n + 1) ^ n * (regs n j).card := by
  set DS : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => range (n + 1)).filter fun d => ∑ x, d x = n * j with hDS
  have cover : (univ.filter fun T : Fin n → Finset (Fin n) => ∀ s, (univ.filter fun c => s ∈ T c).card = j) ⊆
      DS.biUnion (withDeg j) := by
    intro T hT
    have hT := (mem_filter.1 hT).2
    have hsum : ∑ x, (T x).card = n * j := by
      have h1 : ∀ x, (T x).card = ∑ s, if s ∈ T x then 1 else 0 := fun x => by
        rw [← card_filter]; congr 1; ext s; simp
      rw [sum_congr rfl fun x _ => h1 x, sum_comm]
      simp only [← card_filter]
      rw [sum_congr rfl fun s _ => hT s, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    refine mem_biUnion.2 ⟨fun x => (T x).card, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, hsum⟩, ?_⟩
    · rw [mem_range]
      have := card_le_univ (T x)
      rw [Fintype.card_fin] at this
      omega
    · exact mem_filter.2 ⟨mem_univ _, hT, fun _ => rfl⟩
  have h1 := card_le_card cover
  rw [card_colreg] at h1
  refine h1.trans (card_biUnion_le.trans ?_)
  have h2 : ∀ d ∈ DS, (withDeg j d).card ≤ (regs n j).card := by
    intro d hd
    rw [card_regs_withDeg]
    exact regular_max d (mem_filter.1 hd).2
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq ?_)
  rw [Fintype.card_piFinset_const, card_range]

end

end LatinSeq.NormExp
