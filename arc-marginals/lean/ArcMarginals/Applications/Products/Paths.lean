module

public import ArcMarginals.Applications.Products.Walks

@[expose] public section

/-!
# Departure graph of a product of small digraphs: connectivity and canonical paths
-/

namespace Applications.Products

open Finset

variable {n : ℕ} {α : Fin n → Type}

/-- An arc of the product in coordinate `i`. -/
def ArcIn (F : ∀ i, α i → α i → Prop) (i : Fin n) (x y : ∀ j, α j) : Prop :=
  F i (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j

/-- The Cartesian product of digraphs: a step follows one arc in exactly one coordinate. -/
def Arc (F : ∀ i, α i → α i → Prop) (x y : ∀ j, α j) : Prop := ∃ i, ArcIn F i x y

/-- Departure graph restricted to the coordinates `K`: two vertices with a common out-neighbour. -/
def Dep (F : ∀ i, α i → α i → Prop) (K : Finset (Fin n)) (x x' : ∀ j, α j) : Prop :=
  ∃ y, (∃ i ∈ K, ArcIn F i x y) ∧ ∃ j ∈ K, ArcIn F j x' y

variable {F : ∀ i, α i → α i → Prop} {K : Finset (Fin n)}

lemma dep_agree {x x' : ∀ j, α j} (h : Dep F K x x') : ∀ j ∉ K, x' j = x j := by
  obtain ⟨y, ⟨i, hi, h1⟩, k, hk, h2⟩ := h
  intro j hj
  rw [← h2.2 j (fun e => hj (e ▸ hk)), h1.2 j (fun e => hj (e ▸ hi))]

lemma walk_agree {L : ℕ} {a b : ∀ j, α j} (w : Walk (Dep F K) L a b) : ∀ j ∉ K, b j = a j := by
  induction L generalizing a with
  | zero => intro j _; rw [show a = b from w]
  | succ L ih =>
    obtain ⟨c, hc, w⟩ := w
    exact fun j hj => (ih w j hj).trans (dep_agree hc j hj)

lemma walk_of_reflTransGen {β : Type*} {R : β → β → Prop} {a b : β} (h : Relation.ReflTransGen R a b) :
    ∃ k, Walk R k a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, h, hk⟩

/-! ## Connectivity on a set of at least two coordinates -/

/-- Zipping signed walks: coordinates with positive length move forward, the others backward. -/
lemma dep_of_signed_walks [∀ i, DecidableEq (α i)] (z : ∀ j, α j) (x : ∀ j, α j) (m : Fin n → ℤ)
    (hout : ∀ j ∉ K, x j = z j) (hsum : ∑ i ∈ K, m i = 0)
    (hpos : ∀ i ∈ K, 0 ≤ m i → Walk (F i) (m i).toNat (x i) (z i))
    (hneg : ∀ i ∈ K, m i ≤ 0 → Walk (F i) (-m i).toNat (z i) (x i)) :
    Relation.ReflTransGen (Dep F K) x z := by
  induction hN : ∑ i ∈ K, (m i).natAbs using Nat.strong_induction_on generalizing x m with
  | _ N ih =>
    by_cases h0 : ∀ i ∈ K, m i = 0
    · have : x = z := by
        funext j
        by_cases hj : j ∈ K
        · have := hpos j hj (h0 j hj).ge
          rw [h0 j hj] at this
          exact this
        · exact hout j hj
      rw [this]
    have hi : ∃ i ∈ K, 0 < m i := by
      by_contra hc
      push Not at hc
      refine h0 fun i hi => ?_
      have := (sum_eq_zero_iff_of_nonneg (f := fun i => -m i) fun i hi => neg_nonneg.2 (hc i hi)).1
        (by rw [sum_neg_distrib, hsum, neg_zero]) i hi
      omega
    have hj : ∃ j ∈ K, m j < 0 := by
      by_contra hc
      push Not at hc
      exact h0 fun i hi => (sum_eq_zero_iff_of_nonneg hc).1 hsum i hi
    obtain ⟨i, hiK, hi⟩ := hi
    obtain ⟨j, hjK, hj⟩ := hj
    have hij : i ≠ j := fun e => by rw [e] at hi; omega
    have h1 := hpos i hiK hi.le
    rw [show (m i).toNat = (m i - 1).toNat + 1 by omega] at h1
    obtain ⟨v, hv, h1⟩ := h1
    have h2 := hneg j hjK hj.le
    rw [show (-m j).toNat = (-(m j + 1)).toNat + 1 by omega] at h2
    obtain ⟨w, h2, hw⟩ := walk_succ_right h2
    set x' : ∀ j, α j := Function.update (Function.update x i v) j w with hx'
    set m' : Fin n → ℤ := fun k => if k = i then m i - 1 else if k = j then m j + 1 else m k with hm'
    have hx'i : x' i = v := by rw [hx', Function.update_of_ne hij, Function.update_self]
    have hx'j : x' j = w := by rw [hx', Function.update_self]
    have hx'k : ∀ k, k ≠ i → k ≠ j → x' k = x k := fun k k1 k2 => by
      rw [hx', Function.update_of_ne k2, Function.update_of_ne k1]
    have hm'i : m' i = m i - 1 := if_pos rfl
    have hm'j : m' j = m j + 1 := by simp [hm', hij.symm]
    have hm'k : ∀ k, k ≠ i → k ≠ j → m' k = m k := fun k k1 k2 => by simp [hm', k1, k2]
    have step : Dep F K x x' := by
      refine ⟨Function.update x i v, ⟨i, hiK, ?_, fun k hk => ?_⟩, j, hjK, ?_, fun k hk => ?_⟩
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hk]
      · rw [hx'j, Function.update_of_ne hij.symm]
        exact hw
      · rw [hx', Function.update_of_ne hk]
    have hsplit : ∀ f : Fin n → ℤ, ∑ k ∈ K, f k = f i + f j + ∑ k ∈ (K.erase i).erase j, f k := fun f => by
      rw [← add_sum_erase K f hiK, ← add_sum_erase (K.erase i) f (mem_erase.2 ⟨hij.symm, hjK⟩), add_assoc]
    have hrest : ∀ k ∈ (K.erase i).erase j, m' k = m k := fun k hk => by
      simp only [mem_erase] at hk
      exact hm'k k hk.2.1 hk.1
    have hsum' : ∑ k ∈ K, m' k = 0 := by
      rw [hsplit, sum_congr rfl hrest, hm'i, hm'j]
      rw [hsplit] at hsum
      linarith
    have hlt : ∑ k ∈ K, (m' k).natAbs < N := by
      rw [← hN]
      refine sum_lt_sum (fun k _ => ?_) ⟨i, hiK, by rw [hm'i]; omega⟩
      by_cases k1 : k = i
      · subst k1; rw [hm'i]; omega
      by_cases k2 : k = j
      · subst k2; rw [hm'j]; omega
      rw [hm'k k k1 k2]
    refine Relation.ReflTransGen.head step
      (ih _ hlt x' m' (fun k hk => ?_) hsum' (fun k hk h => ?_) (fun k hk h => ?_) rfl)
    · rw [hx'k k (fun e => hk (e ▸ hiK)) (fun e => hk (e ▸ hjK))]
      exact hout k hk
    · by_cases k1 : k = i
      · subst k1
        rw [hm'i, hx'i]
        exact h1
      by_cases k2 : k = j
      · subst k2
        rw [hm'j] at h ⊢
        rw [hx'j, show (m k + 1).toNat = 0 by omega]
        rw [show (-(m k + 1)).toNat = 0 by omega] at h2
        exact (show z k = w from h2).symm
      rw [hm'k k k1 k2] at h ⊢
      rw [hx'k k k1 k2]
      exact hpos k hk h
    · by_cases k1 : k = i
      · subst k1
        rw [hm'i] at h ⊢
        rw [hx'i, show (-(m k - 1)).toNat = 0 by omega]
        rw [show (m k - 1).toNat = 0 by omega] at h1
        exact (show v = z k from h1).symm
      by_cases k2 : k = j
      · subst k2
        rw [hm'j, hx'j]
        exact h2
      rw [hm'k k k1 k2] at h ⊢
      rw [hx'k k k1 k2]
      exact hneg k hk h

variable {p : Fin n → ℕ} {h : ∀ i, α i → ZMod (p i)}

theorem dep_connected [∀ i, DecidableEq (α i)] [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (hs : ∀ i, StronglyConnected (F i)) (hp : ∀ i, IsPeriod (F i) (p i)) (hh : ∀ i, IsClassMap (F i) (h i))
    (hK : 2 ≤ K.card) (x z : ∀ j, α j) (hout : ∀ j ∉ K, x j = z j)
    (hdvd : ((K.gcd p : ℕ) : ℤ) ∣ ∑ i ∈ K, ((h i (z i) - h i (x i)).val : ℤ)) :
    Relation.ReflTransGen (Dep F K) x z := by
  classical
  have hp0 : ∀ i, NeZero (p i) := fun i => ⟨(period_pos (hs i) (hp i)).ne'⟩
  set c : Fin n → ℤ := fun i => ((h i (z i) - h i (x i)).val : ℤ) with hc
  -- Bezout
  obtain ⟨f, hf⟩ := Finset.gcd_eq_sum_mul K fun i => (p i : ℤ)
  have hgcd : K.gcd (fun i => (p i : ℤ)) ∣ ∑ i ∈ K, c i := by
    refine dvd_trans ?_ hdvd
    refine Int.dvd_natCast.2 (Finset.dvd_gcd fun i hi => ?_)
    have := Finset.gcd_dvd (f := fun i => (p i : ℤ)) hi
    exact Int.natAbs_dvd_natAbs.2 this
  obtain ⟨k, hk⟩ := hgcd
  set d : Fin n → ℤ := fun i => c i - k * f i * p i with hd
  have hdsum : ∑ i ∈ K, d i = 0 := by
    rw [hd, sum_sub_distrib]
    have : ∑ i ∈ K, k * f i * (p i : ℤ) = k * K.gcd (fun i => (p i : ℤ)) := by
      rw [hf, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hk]; ring
  -- walk thresholds
  choose N hN using fun (t : Σ i, α i × α i) => exists_walk_of_large (hs t.1) (hp t.1) (hh t.1) t.2.1 t.2.2
  set Nmax := univ.sup N with hNmax
  have hNm : ∀ i a b L, Nmax ≤ L → (L : ZMod (p i)) = h i b - h i a → Walk (F i) L a b := fun i a b L hL e =>
    hN ⟨i, a, b⟩ L ((le_sup (mem_univ _)).trans hL) e
  -- large signed lengths
  obtain ⟨i0, hi0⟩ := card_pos.1 (show 0 < K.card by omega)
  set P : ℕ := ∏ i ∈ K, p i with hP
  have hP1 : 1 ≤ P := prod_pos fun i _ => (period_pos (hs i) (hp i))
  set T : ℕ := Nmax + ∑ i ∈ K, (d i).natAbs + 1 with hT
  set e : Fin n → ℤ := fun i => if i = i0 then (K.card : ℤ) - 1 else -1 with he
  set m : Fin n → ℤ := fun i => d i + e i * (T * P) with hm
  have hesum : ∑ i ∈ K, e i = 0 := by
    rw [← add_sum_erase K e hi0, he]
    simp only [if_pos]
    rw [sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), sum_const, card_erase_of_mem hi0]
    simp only [nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hmsum : ∑ i ∈ K, m i = 0 := by
    rw [hm, sum_add_distrib, hdsum, ← sum_mul, hesum]; ring
  have hmod : ∀ i ∈ K, ((m i : ℤ) : ZMod (p i)) = h i (z i) - h i (x i) := fun i hi => by
    have h1 : ((P : ℕ) : ZMod (p i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem _ hi)
    have h2 : ((p i : ℕ) : ZMod (p i)) = 0 := ZMod.natCast_self _
    simp only [hm, hd, hc]
    push_cast
    rw [h1, h2, ZMod.natCast_zmod_val]
    ring
  have hbig : ∀ i ∈ K, (i = i0 → (Nmax : ℤ) < m i) ∧ (i ≠ i0 → m i < -(Nmax : ℤ)) := fun i hi => by
    have h1 : (d i).natAbs ≤ ∑ i ∈ K, (d i).natAbs := single_le_sum (f := fun i => (d i).natAbs)
      (fun _ _ => Nat.zero_le _) hi
    have h2 : (T : ℤ) ≤ (T : ℤ) * P := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hP1)
    have h3 : (Nmax : ℤ) + (d i).natAbs < T := by exact_mod_cast (by omega : Nmax + (d i).natAbs < T)
    constructor
    · intro e0
      have h4 : (1 : ℤ) ≤ e i := by
        simp only [he, if_pos e0]; omega
      have h5 := le_mul_of_one_le_left (show (0 : ℤ) ≤ T * P by positivity) h4
      simp only [hm]
      omega
    · intro e0
      simp only [hm, he, if_neg e0, neg_one_mul]
      omega
  refine dep_of_signed_walks z x m hout hmsum (fun i hi h0 => ?_) (fun i hi h0 => ?_)
  · have hb := hbig i hi
    have h1 : (Nmax : ℤ) < m i := by
      by_cases e0 : i = i0
      · exact hb.1 e0
      · have := hb.2 e0; omega
    refine hNm i _ _ _ (by omega) ?_
    rw [← hmod i hi]
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    rw [Int.cast_natCast]
  · have hb := hbig i hi
    have h1 : m i < -(Nmax : ℤ) := by
      by_cases e0 : i = i0
      · have := hb.1 e0; omega
      · exact hb.2 e0
    refine hNm i _ _ _ (by omega) ?_
    have e1 : (((-m i).toNat : ℕ) : ℤ) = -m i := Int.toNat_of_nonneg (by omega)
    have e2 : (((-m i).toNat : ℕ) : ZMod (p i)) = ((-m i : ℤ) : ZMod (p i)) := by
      conv_rhs => rw [← e1]
      rw [Int.cast_natCast]
    rw [e2, Int.cast_neg, hmod i hi]; ring

/-! ## The class of a vertex of the product -/

/-- The class of a vertex of the product, modulo the gcd of the periods. -/
def cls (h : ∀ i, α i → ZMod (p i)) (x : ∀ j, α j) : ZMod (univ.gcd p) :=
  ∑ i, ZMod.castHom (Finset.gcd_dvd (mem_univ i)) (ZMod (univ.gcd p)) (h i (x i))

lemma cls_arc (hh : ∀ i, IsClassMap (F i) (h i)) {x y : ∀ j, α j} (a : Arc F x y) : cls h y = cls h x + 1 := by
  obtain ⟨i, hi, hr⟩ := a
  unfold cls
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, ZMod.castHom (Finset.gcd_dvd (f := p) (mem_univ j)) (ZMod (univ.gcd p)) (h j (y j))
      = ∑ j ∈ univ.erase i, ZMod.castHom (Finset.gcd_dvd (f := p) (mem_univ j)) (ZMod (univ.gcd p)) (h j (x j)) :=
    sum_congr rfl fun j hj => by rw [hr j (ne_of_mem_erase hj)]
  rw [h1, hh i _ _ hi, map_add, map_one]; ring

/-! ## Canonical paths -/

/-- Canonical paths in the departure graph between the vertices of each class. -/
structure PathSystem [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (F : ∀ i, α i → α i → Prop)
    (p : Fin n → ℕ) (h : ∀ i, α i → ZMod (p i)) (len load : ℕ) where
  way : (∀ j, α j) → (∀ j, α j) → ℕ → ∀ j, α j
  seg : (∀ j, α j) → (∀ j, α j) → ℕ → List (∀ j, α j)
  start : ∀ x y, way x y 0 = x
  stop : ∀ x y, way x y (n + 2) = y
  chain : ∀ x y, cls h x = cls h y → ∀ t < n + 2, (seg x y t).IsChain (Dep F univ) ∧ (seg x y t).Nodup ∧
    (seg x y t).head? = some (way x y t) ∧ (seg x y t).getLast? = some (way x y (t + 1)) ∧
    (seg x y t).length ≤ len
  bound : ∀ a : ∀ j, α j, ∀ t < n + 2,
    ((univ.filter fun q : (∀ j, α j) × (∀ j, α j) => cls h q.1 = cls h q.2 ∧ a ∈ seg q.1 q.2 t).card) ≤
      load * Fintype.card (∀ j, α j)

lemma card_agree_le [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {b : ℕ} (hb : ∀ i, Fintype.card (α i) ≤ b)
    (K : Finset (Fin n)) : Fintype.card (∀ j : K, α j) ≤ b ^ K.card := by
  rw [Fintype.card_pi]
  refine (prod_le_prod' fun (j : K) _ => hb j).trans_eq ?_
  simp

theorem exists_pathSystem [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (hs : ∀ i, StronglyConnected (F i)) (hp : ∀ i, IsPeriod (F i) (p i)) (hh : ∀ i, IsClassMap (F i) (h i))
    {b : ℕ} (hb : ∀ i, Fintype.card (α i) ≤ b) (hn : 2 ≤ n) :
    Nonempty (PathSystem F p h (b ^ (b + 3)) (b ^ (2 * (b + 3)))) := by
  classical
  have hp0 : ∀ i, 0 < p i := fun i => period_pos (hs i) (hp i)
  have hpb : ∀ i, p i ≤ b := fun i => (period_le_card (hs i) (hp i) (hh i)).trans (hb i)
  have hb1 : 1 ≤ b := (hp0 ⟨0, by omega⟩).trans_le (hpb _)
  -- the reserve coordinates
  set D : Finset ℕ := univ.image p with hD
  have hrep : ∀ d ∈ D, ∃ i, p i = d := fun d hd => by
    obtain ⟨i, -, hi⟩ := mem_image.1 hd
    exact ⟨i, hi⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! s hsD using hrep
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  set R : Finset (Fin n) := insert i0 (insert i1 (D.image s)) with hR
  have hDcard : D.card ≤ b := by
    have : D ⊆ Ioc 0 b := fun d hd => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hd
      exact mem_Ioc.2 ⟨hp0 i, hpb i⟩
    simpa using card_le_card this
  have hRcard : R.card ≤ b + 2 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ?_)))
    exact card_image_le.trans hDcard
  have hR2 : 2 ≤ R.card := by
    have h01 : i0 ≠ i1 := fun e => by simp [hi0, hi1, Fin.ext_iff] at e
    have : ({i0, i1} : Finset (Fin n)) ⊆ R := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [hR]
    simpa [card_pair h01] using card_le_card this
  have hi0R : i0 ∈ R := mem_insert_self _ _
  have hRgcd : ∀ K : Finset (Fin n), R ⊆ K → K.gcd p = univ.gcd p := fun K hRK => by
    refine Nat.dvd_antisymm (Finset.dvd_gcd fun i _ => ?_) (Finset.dvd_gcd fun i _ => Finset.gcd_dvd (mem_univ i))
    have hd : p i ∈ D := mem_image_of_mem _ (mem_univ _)
    have hsR : s (p i) ∈ K := hRK (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hd)))
    have := Finset.gcd_dvd (f := p) hsR
    rwa [hsD _ hd] at this
  -- representatives of the residues on the reserve
  set g := univ.gcd p with hg
  set φ : ∀ i, ZMod (p i) →+* ZMod g := fun i => ZMod.castHom (Finset.gcd_dvd (mem_univ i)) (ZMod g) with hφ
  have hsur : ∀ r : ZMod g, ∃ a : α i0, φ i0 (h i0 a) = r := fun r => by
    have : NeZero (p i0) := ⟨(hp0 i0).ne'⟩
    obtain ⟨c, hc⟩ := ZMod.castHom_surjective (Finset.gcd_dvd (f := p) (mem_univ i0)) r
    obtain ⟨a, ha⟩ := classMap_surjective (hs i0) (hh i0) c
    exact ⟨a, by rw [ha]; exact hc⟩
  choose sur hsur using hsur
  have e0 : ∀ j, α j := fun j => Classical.arbitrary (α j)
  set ρ : ZMod g → ∀ j, α j := fun r =>
    Function.update e0 i0 (sur (r - ∑ j ∈ R.erase i0, φ j (h j (e0 j)))) with hρ
  have hρsum : ∀ r, ∑ j ∈ R, φ j (h j (ρ r j)) = r := fun r => by
    rw [← add_sum_erase R _ hi0R]
    have h1 : ρ r i0 = sur (r - ∑ j ∈ R.erase i0, φ j (h j (e0 j))) := by simp [hρ]
    have h2 : ∑ j ∈ R.erase i0, φ j (h j (ρ r j)) = ∑ j ∈ R.erase i0, φ j (h j (e0 j)) :=
      sum_congr rfl fun j hj => by
        have : ρ r j = e0 j := by
          simp only [hρ]; exact Function.update_of_ne (ne_of_mem_erase hj) _ _
        rw [this]
    rw [h1, h2, hsur]; ring
  -- the waypoints
  set mix : (∀ j, α j) → (∀ j, α j) → ℕ → ∀ j, α j := fun x y t j => if j.val < t then y j else x j with hmix
  set w : (∀ j, α j) → (∀ j, α j) → ℕ → ∀ j, α j := fun x y t j =>
    if j ∈ R then ρ (cls h x - ∑ k ∈ univ \ R, φ k (h k (mix x y t k))) j else mix x y t j with hw
  have hwR : ∀ x y t j, j ∉ R → w x y t j = mix x y t j := fun x y t j hj => by
    simp only [hw, if_neg hj]
  have hcls : ∀ x y t, cls h (w x y t) = cls h x := fun x y t => by
    change ∑ j, φ j (h j (w x y t j)) = cls h x
    rw [← sum_sdiff (subset_univ R)]
    have h1 : ∑ j ∈ univ \ R, φ j (h j (w x y t j)) = ∑ j ∈ univ \ R, φ j (h j (mix x y t j)) :=
      sum_congr rfl fun j hj => by rw [hwR x y t j (mem_sdiff.1 hj).2]
    have h2 : ∑ j ∈ R, φ j (h j (w x y t j)) = cls h x - ∑ k ∈ univ \ R, φ k (h k (mix x y t k)) := by
      conv_rhs => rw [← hρsum (cls h x - ∑ k ∈ univ \ R, φ k (h k (mix x y t k)))]
      exact sum_congr rfl fun j hj => by simp only [hw, if_pos hj]
    rw [h1, h2]; ring
  set way : (∀ j, α j) → (∀ j, α j) → ℕ → ∀ j, α j := fun x y t =>
    if t = 0 then x else if t = n + 2 then y else w x y (t - 1) with hway
  set Kt : ℕ → Finset (Fin n) := fun t => R ∪ univ.filter fun j => j.val + 1 = t with hKt
  have hKcard : ∀ t, (Kt t).card ≤ b + 3 := fun t => by
    have : (univ.filter fun j : Fin n => j.val + 1 = t).card ≤ 1 := card_le_one.2 fun j hj k hk => by
      simp only [mem_filter, mem_univ, true_and] at hj hk
      exact Fin.ext (by omega)
    exact (card_union_le _ _).trans (by omega)
  have hKR : ∀ t, R ⊆ Kt t := fun t => subset_union_left
  have hKt' : ∀ t j, j ∉ Kt t → j ∉ R ∧ j.val + 1 ≠ t := fun t j hj => by
    simp only [hKt, mem_union, mem_filter, mem_univ, true_and, not_or] at hj
    exact hj
  -- value of the waypoints outside the active coordinates
  have hval : ∀ x y t, t < n + 2 → ∀ j ∉ Kt t,
      way x y t j = (if j.val + 1 < t then y j else x j) ∧ way x y (t + 1) j = way x y t j := by
    intro x y t ht j hj
    obtain ⟨hjR, hjt⟩ := hKt' t j hj
    have hjn := j.isLt
    have hv : ∀ u, u ≤ n + 2 → way x y u j = if j.val + 1 < u then y j else x j := fun u hu => by
      simp only [hway]
      split_ifs with h1 h2 h3 h4 h5
      all_goals first
        | rfl
        | (exfalso; omega)
        | (rw [hwR x y _ j hjR]; simp only [hmix]; split_ifs <;> first | rfl | (exfalso; omega))
    refine ⟨hv t (by omega), ?_⟩
    rw [hv t (by omega), hv (t + 1) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hwaycls : ∀ x y, cls h x = cls h y → ∀ t, cls h (way x y t) = cls h x := fun x y hxy t => by
    simp only [hway]
    split_ifs
    exacts [rfl, hxy.symm, hcls _ _ _]
  -- the segments
  set good : Finset (Fin n) → (∀ j, α j) → (∀ j, α j) → List (∀ j, α j) → Prop := fun K u v l =>
    l.IsChain (Dep F K) ∧ l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v with hgood
  set seg : (∀ j, α j) → (∀ j, α j) → ℕ → List (∀ j, α j) := fun x y t =>
    if H : ∃ l, good (Kt t) (way x y t) (way x y (t + 1)) l then H.choose else [] with hseg
  have hex : ∀ x y, cls h x = cls h y → ∀ t < n + 2, good (Kt t) (way x y t) (way x y (t + 1)) (seg x y t) := by
    intro x y hxy t ht
    have H : ∃ l, good (Kt t) (way x y t) (way x y (t + 1)) l := by
      have hcon : Relation.ReflTransGen (Dep F (Kt t)) (way x y t) (way x y (t + 1)) := by
        refine dep_connected hs hp hh ((hR2).trans (card_le_card (hKR t))) _ _
          (fun j hj => ((hval x y t ht j hj).2).symm) ?_
        rw [hRgcd _ (hKR t), ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
        have h1 : ∀ i, (((h i (way x y (t + 1) i) - h i (way x y t i)).val : ℤ) : ZMod g) =
            φ i (h i (way x y (t + 1) i)) - φ i (h i (way x y t i)) := fun i => by
          have : NeZero (p i) := ⟨(hp0 i).ne'⟩
          rw [Int.cast_natCast, ZMod.natCast_val, ← map_sub]
          rfl
        rw [sum_subset (subset_univ (Kt t)) fun i _ hi => by
          rw [h1, (hval x y t ht i hi).2, sub_self]]
        rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib]
        change cls h (way x y (t + 1)) - cls h (way x y t) = 0
        rw [hwaycls x y hxy, hwaycls x y hxy, sub_self]
      obtain ⟨k, hk⟩ := walk_of_reflTransGen hcon
      obtain ⟨l, hl⟩ := exists_simple_path hk
      exact ⟨l, hl⟩
    simp only [hseg, dif_pos H]
    exact H.choose_spec
  have hagree : ∀ x y, cls h x = cls h y → ∀ t < n + 2, ∀ a ∈ seg x y t, ∀ j ∉ Kt t, a j = way x y t j := by
    intro x y hxy t ht a ha j hj
    obtain ⟨h1, -, h3, -⟩ := hex x y hxy t ht
    refine h1.induction (fun a => a j = way x y t j) _ (fun u v huv hu => (dep_agree huv j hj).trans hu)
      (fun hne => ?_) a ha
    rw [List.head?_eq_some_head hne] at h3
    rw [Option.some_injective _ h3]
  refine ⟨{ way := way, seg := seg, start := fun x y => if_pos rfl,
            stop := fun x y => by simp [hway], chain := fun x y hxy t ht => ?_, bound := fun a t ht => ?_ }⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hex x y hxy t ht
    refine ⟨h1.imp fun u v ⟨z, ⟨i, _, a1⟩, j, _, a2⟩ => ⟨z, ⟨i, mem_univ _, a1⟩, j, mem_univ _, a2⟩,
      h2, h3, h4, ?_⟩
    have hinj : (seg x y t).length ≤ Fintype.card (∀ j : Kt t, α j) := by
      rw [← List.toFinset_card_of_nodup h2, ← card_univ]
      refine card_le_card_of_injOn (fun a (j : Kt t) => a j) (fun _ _ => mem_univ _) fun a ha a' ha' e => ?_
      funext j
      by_cases hj : j ∈ Kt t
      · exact congrFun e ⟨j, hj⟩
      · rw [hagree x y hxy t ht a (List.mem_toFinset.1 ha) j hj,
          hagree x y hxy t ht a' (List.mem_toFinset.1 ha') j hj]
    exact hinj.trans ((card_agree_le hb _).trans (Nat.pow_le_pow_right hb1 (hKcard t)))
  · set S := univ.filter fun q : (∀ j, α j) × (∀ j, α j) => cls h q.1 = cls h q.2 ∧ a ∈ seg q.1 q.2 t with hS
    set enc : (∀ j, α j) × (∀ j, α j) → (∀ j, α j) × (∀ j : Kt t, α j) × (∀ j : Kt t, α j) := fun q =>
      (fun j => if j.val + 1 < t then q.1 j else q.2 j, fun j => q.1 j, fun j => q.2 j) with henc
    have hinj : Set.InjOn enc S := by
      intro q hq q' hq' e
      rw [hS, coe_filter] at hq hq'
      simp only [henc, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      have key : ∀ j ∉ Kt t, (if j.val + 1 < t then q.2 j else q.1 j) =
          (if j.val + 1 < t then q'.2 j else q'.1 j) := fun j hj => by
        rw [← (hval q.1 q.2 t ht j hj).1, ← (hval q'.1 q'.2 t ht j hj).1,
          ← hagree _ _ hq.2.1 t ht a hq.2.2 j hj, ← hagree _ _ hq'.2.1 t ht a hq'.2.2 j hj]
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j ∈ Kt t
        · exact congrFun e2 ⟨j, hj⟩
        · have h1 := congrFun e1 j
          have h2 := key j hj
          by_cases c : j.val + 1 < t <;> simp only [c, if_true, if_false] at h1 h2
          exacts [h1, h2]
      · by_cases hj : j ∈ Kt t
        · exact congrFun e3 ⟨j, hj⟩
        · have h1 := congrFun e1 j
          have h2 := key j hj
          by_cases c : j.val + 1 < t <;> simp only [c, if_true, if_false] at h1 h2
          exacts [h2, h1]
    have h1 := card_le_card_of_injOn enc (t := univ) (fun _ _ => mem_univ _) hinj
    rw [card_univ, Fintype.card_prod, Fintype.card_prod] at h1
    refine h1.trans ?_
    have h2 : Fintype.card (∀ j : Kt t, α j) ≤ b ^ (b + 3) :=
      (card_agree_le hb _).trans (Nat.pow_le_pow_right hb1 (hKcard t))
    rw [mul_comm (b ^ (2 * (b + 3))), two_mul, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)

end Applications.Products
