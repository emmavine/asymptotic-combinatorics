module

public import OneFactorizations.Inclusion.Basic

@[expose] public section

/-!
# The operator norm of `A - pJ` for a uniform regular graph

The regular degree sequence is carried by the largest number of graphs, so `G(N,p)` is
`j`-regular with probability at least `N^{-N-2}`; Hoeffding's inequality and a crude net do the rest.
-/

namespace OneFactorizations.Inclusion

open Finset
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- All non-loop edges. -/
def D (N : ℕ) : Finset (Sym2 (Fin N)) := univ.filter fun e => ¬e.IsDiag

/-- Edge sets with degree sequence `d`. -/
def withDeg (d : Fin N → ℕ) : Finset (Finset (Sym2 (Fin N))) :=
  (D N).powerset.filter fun S => ∀ x, dg' S x = d x

def nbr (S : Finset (Sym2 (Fin N))) (x : Fin N) : Finset (Fin N) := univ.filter fun y => s(x, y) ∈ S

lemma mem_nbr {S : Finset (Sym2 (Fin N))} {x y : Fin N} : y ∈ nbr S x ↔ s(x, y) ∈ S := by
  simp [nbr]

lemma dg'_eq_nbr {S : Finset (Sym2 (Fin N))} (hS : S ⊆ D N) (x : Fin N) :
    dg' S x = (nbr S x).card := by
  have : Good (univ : Finset (Fin N)) S := fun e he =>
    ⟨(mem_filter.1 (hS he)).2, fun _ _ => mem_univ _⟩
  exact (card_nbrs this x).symm

lemma sum_dg' {S : Finset (Sym2 (Fin N))} (hS : S ⊆ D N) : ∑ x, dg' S x = 2 * S.card := by
  have h2 : ∀ e ∈ S, (univ.filter fun x : Fin N => x ∈ e).card = 2 := by
    intro e he
    have hd : ¬e.IsDiag := (mem_filter.1 (hS he)).2
    induction e using Sym2.inductionOn with
    | hf a b =>
      have : (univ.filter fun x : Fin N => x ∈ s(a, b)) = {a, b} := by
        ext x; simp
      rw [this, card_pair (by simpa using hd)]
  unfold dg'
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-! ## Moving a neighbour from a large degree to a small one -/

section Move

variable (u v : Fin N)

def sng (S : Finset (Sym2 (Fin N))) : Finset (Fin N) :=
  univ.filter fun x => x ≠ u ∧ x ≠ v ∧ ¬(s(u, x) ∈ S ↔ s(v, x) ∈ S)

def av (S : Finset (Sym2 (Fin N))) : Finset (Fin N) := (sng u v S).filter fun x => s(u, x) ∈ S

def tg (S : Finset (Sym2 (Fin N))) (A : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  (S \ ((sng u v S).image (fun x => s(u, x)) ∪ (sng u v S).image (fun x => s(v, x))))
    ∪ A.image (fun x => s(u, x)) ∪ (sng u v S \ A).image (fun x => s(v, x))

variable {u v}

lemma mem_sng {S : Finset (Sym2 (Fin N))} {x : Fin N} :
    x ∈ sng u v S ↔ x ≠ u ∧ x ≠ v ∧ ¬(s(u, x) ∈ S ↔ s(v, x) ∈ S) := by
  simp [sng]

lemma mem_tg_u (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)}
    (hA : A ⊆ sng u v S) (y : Fin N) :
    s(u, y) ∈ tg u v S A ↔ if y ∈ sng u v S then y ∈ A else s(u, y) ∈ S := by
  have hu : u ∉ sng u v S := fun h => (mem_sng.1 h).1 rfl
  have hv : v ∉ sng u v S := fun h => (mem_sng.1 h).2.1 rfl
  have huA : u ∉ A := fun h => hu (hA h)
  have hvA : v ∉ A := fun h => hv (hA h)
  have i1 : ∀ T : Finset (Fin N), u ∉ T → (s(u, y) ∈ T.image (fun x => s(u, x)) ↔ y ∈ T) := by
    intro T _
    rw [mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => Sym2.congr_right.1 e ▸ hx, fun h => ⟨y, h, rfl⟩⟩
  have i2 : ∀ T : Finset (Fin N), u ∉ T → v ∉ T → s(u, y) ∉ T.image (fun x => s(v, x)) := by
    intro T h1 h2 h
    obtain ⟨x, hx, e⟩ := mem_image.1 h
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact huv e1.symm
    · exact h1 (e2 ▸ hx)
  unfold tg
  rw [mem_union, mem_union, mem_sdiff, mem_union, i1 _ hu, i1 _ huA]
  have j1 := i2 _ hu hv
  have j2 := i2 (sng u v S \ A) (fun h => hu (mem_sdiff.1 h).1) (fun h => hv (mem_sdiff.1 h).1)
  simp only [j1, j2, or_false]
  split_ifs with h
  · simp [h]
  · have : y ∉ A := fun h' => h (hA h')
    simp [h, this]

lemma mem_tg_v (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)}
    (hA : A ⊆ sng u v S) (y : Fin N) :
    s(v, y) ∈ tg u v S A ↔ if y ∈ sng u v S then y ∉ A else s(v, y) ∈ S := by
  have hu : u ∉ sng u v S := fun h => (mem_sng.1 h).1 rfl
  have hv : v ∉ sng u v S := fun h => (mem_sng.1 h).2.1 rfl
  have i1 : ∀ T : Finset (Fin N), (s(v, y) ∈ T.image (fun x => s(v, x)) ↔ y ∈ T) := by
    intro T
    rw [mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => Sym2.congr_right.1 e ▸ hx, fun h => ⟨y, h, rfl⟩⟩
  have i2 : ∀ T : Finset (Fin N), u ∉ T → v ∉ T → s(v, y) ∉ T.image (fun x => s(u, x)) := by
    intro T h1 h2 h
    obtain ⟨x, hx, e⟩ := mem_image.1 h
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact huv e1
    · exact h2 (e2 ▸ hx)
  unfold tg
  rw [mem_union, mem_union, mem_sdiff, mem_union, i1, i1, mem_sdiff]
  have j1 := i2 _ hu hv
  have j2 := i2 A (fun h => hu (hA h)) (fun h => hv (hA h))
  simp only [j1, j2, or_false, false_or]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma mem_tg_other {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)} (hA : A ⊆ sng u v S)
    {a b : Fin N} (ha : a ≠ u) (ha' : a ≠ v) (hb : b ≠ u) (hb' : b ≠ v) :
    s(a, b) ∈ tg u v S A ↔ s(a, b) ∈ S := by
  have i : ∀ (w : Fin N), w = u ∨ w = v → ∀ T : Finset (Fin N),
      s(a, b) ∉ T.image (fun x => s(w, x)) := by
    intro w hw T h
    obtain ⟨x, _, e⟩ := mem_image.1 h
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
    · rcases hw with rfl | rfl
      exacts [ha e1.symm, ha' e1.symm]
    · rcases hw with rfl | rfl
      exacts [hb e1.symm, hb' e1.symm]
  unfold tg
  simp [i u (Or.inl rfl), i v (Or.inr rfl)]

lemma tg_subset {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)} (hS : S ⊆ D N)
    (hA : A ⊆ sng u v S) : tg u v S A ⊆ D N := by
  intro e he
  unfold tg at he
  rw [mem_union, mem_union] at he
  rcases he with (he | he) | he
  · exact hS (mem_sdiff.1 he).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    simpa [D] using (mem_sng.1 (hA hx)).1.symm
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    simpa [D] using (mem_sng.1 (mem_sdiff.1 hx).1).2.1.symm

lemma sng_tg (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)}
    (hA : A ⊆ sng u v S) : sng u v (tg u v S A) = sng u v S := by
  ext y
  rw [mem_sng, mem_tg_u huv hA, mem_tg_v huv hA]
  by_cases h : y ∈ sng u v S
  · rw [if_pos h, if_pos h]
    have := mem_sng.1 h
    refine ⟨fun _ => h, fun _ => ⟨this.1, this.2.1, ?_⟩⟩
    tauto
  · rw [if_neg h, if_neg h, mem_sng]

lemma av_tg (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)}
    (hA : A ⊆ sng u v S) : av u v (tg u v S A) = A := by
  ext y
  rw [av, mem_filter, sng_tg huv hA, mem_tg_u huv hA]
  constructor
  · rintro ⟨h, h'⟩
    rwa [if_pos h] at h'
  · intro h
    exact ⟨hA h, by rw [if_pos (hA h)]; exact h⟩

lemma card_split (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} {A : Finset (Fin N)}
    (hA : A ⊆ sng u v S) :
    (nbr (tg u v S A) u).card = ((nbr S u) \ sng u v S).card + A.card ∧
    (nbr (tg u v S A) v).card = ((nbr S v) \ sng u v S).card + (sng u v S \ A).card := by
  constructor
  · have : nbr (tg u v S A) u = (nbr S u \ sng u v S) ∪ A := by
      ext y
      rw [mem_nbr, mem_tg_u huv hA, mem_union, mem_sdiff, mem_nbr]
      split_ifs with h
      · simp [h]
      · have : y ∉ A := fun h' => h (hA h')
        simp [h, this]
    rw [this, card_union_of_disjoint]
    exact disjoint_left.2 fun y hy hy' => (mem_sdiff.1 hy).2 (hA hy')
  · have : nbr (tg u v S A) v = (nbr S v \ sng u v S) ∪ (sng u v S \ A) := by
      ext y
      rw [mem_nbr, mem_tg_v huv hA, mem_union, mem_sdiff, mem_nbr, mem_sdiff]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [this, card_union_of_disjoint]
    exact disjoint_left.2 fun y hy hy' => (mem_sdiff.1 hy).2 (mem_sdiff.1 hy').1

lemma tg_self (huv : u ≠ v) (S : Finset (Sym2 (Fin N))) : tg u v S (av u v S) = S := by
  have hA : av u v S ⊆ sng u v S := filter_subset _ _
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    have key : ∀ y, (s(u, y) ∈ tg u v S (av u v S) ↔ s(u, y) ∈ S) ∧
        (s(v, y) ∈ tg u v S (av u v S) ↔ s(v, y) ∈ S) := by
      intro y
      rw [mem_tg_u huv hA, mem_tg_v huv hA]
      by_cases h : y ∈ sng u v S
      · rw [if_pos h, if_pos h]
        have := (mem_sng.1 h).2.2
        have h' : y ∈ av u v S ↔ s(u, y) ∈ S := by simp [av, h]
        rw [h']
        exact ⟨Iff.rfl, by tauto⟩
      · rw [if_neg h, if_neg h]
        exact ⟨Iff.rfl, Iff.rfl⟩
    by_cases h1 : a = u
    · subst h1; exact (key b).1
    by_cases h2 : a = v
    · subst h2; exact (key b).2
    by_cases h3 : b = u
    · subst h3; rw [Sym2.eq_swap]; exact (key a).1
    by_cases h4 : b = v
    · subst h4; rw [Sym2.eq_swap]; exact (key a).2
    exact mem_tg_other hA h1 h2 h3 h4

lemma diff_sub (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} (hS : S ⊆ D N) {y : Fin N}
    (hy : y ∈ (nbr S u) \ sng u v S) :
    (if y = v then u else y) ∈ (nbr S v) \ sng u v S := by
  rw [mem_sdiff, mem_nbr, mem_sng] at hy
  rw [mem_sdiff, mem_nbr, mem_sng]
  have hyu : y ≠ u := by
    rintro rfl
    exact (mem_filter.1 (hS hy.1)).2 rfl
  split_ifs with h
  · subst h
    exact ⟨by rw [Sym2.eq_swap]; exact hy.1, fun h' => h'.1 rfl⟩
  · have := hy.2
    push Not at this
    exact ⟨(this hyu h).1 hy.1, fun h' => h'.2.2 (this hyu h)⟩

lemma sng_swap (S : Finset (Sym2 (Fin N))) : sng v u S = sng u v S := by
  ext x; rw [mem_sng, mem_sng]; tauto

lemma diff_eq (huv : u ≠ v) {S : Finset (Sym2 (Fin N))} (hS : S ⊆ D N) :
    ((nbr S u) \ sng u v S).card = ((nbr S v) \ sng u v S).card := by
  have inv : ∀ {a b : Fin N}, a ≠ b → ∀ y ∈ (nbr S a) \ sng u v S,
      (if (if y = b then a else y) = a then b else (if y = b then a else y)) = y := by
    intro a b _ y hy
    have hya : y ≠ a := by
      rintro rfl
      exact (mem_filter.1 (hS (mem_nbr.1 (mem_sdiff.1 hy).1))).2 rfl
    by_cases h : y = b
    · simp [h]
    · simp [h, hya]
  refine card_bij' (fun y _ => if y = v then u else y) (fun y _ => if y = u then v else y)
    (fun y hy => diff_sub huv hS hy) (fun y hy => ?_) (inv huv) (inv huv.symm)
  have := diff_sub huv.symm hS (y := y) (by rwa [sng_swap])
  rwa [sng_swap] at this

end Move

/-! ## The regular degree sequence has the most graphs -/

lemma move {u v : Fin N} (huv : u ≠ v) (d : Fin N → ℕ) (h : d v + 2 ≤ d u) :
    (withDeg d).card ≤
      (withDeg fun x => if x = u then d u - 1 else if x = v then d v + 1 else d x).card := by
  have inj : ∀ (n k : ℕ), ∀ s : Finset (Fin N), s.card = n → n + 2 ≤ 2 * k →
      ∃ f : Finset (Fin N) → Finset (Fin N),
        Set.MapsTo f (s.powersetCard k) (s.powersetCard (k - 1)) ∧
          Set.InjOn f (s.powersetCard k) := by
    intro n k s hs hk
    have hcard : (s.powersetCard k).card ≤ (s.powersetCard (k - 1)).card := by
      rw [card_powersetCard, card_powersetCard, hs]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
      rw [Nat.succ_eq_add_one, Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := s.powersetCard k) (s := s.powersetCard (k - 1)) (by rw [Fintype.card_coe]; exact hcard)
    refine ⟨fun A => if hA : A ∈ s.powersetCard k then f ⟨A, hA⟩ else A, fun A hA => ?_,
      fun A hA B hB e => ?_⟩
    · have hA' : A ∈ s.powersetCard k := hA
      simp only [dif_pos hA']
      exact hf ⟨_, rfl⟩
    · have hA' : A ∈ s.powersetCard k := hA
      have hB' : B ∈ s.powersetCard k := hB
      simp only [dif_pos hA', dif_pos hB'] at e
      exact congrArg Subtype.val (f.injective e)
  let F : Finset (Fin N) → ℕ → Finset (Fin N) → Finset (Fin N) := fun s k =>
    if hk : s.card + 2 ≤ 2 * k then Classical.choose (inj _ k s rfl hk) else id
  have Fspec : ∀ s k, s.card + 2 ≤ 2 * k →
      Set.MapsTo (F s k) (s.powersetCard k) (s.powersetCard (k - 1)) ∧
        Set.InjOn (F s k) (s.powersetCard k) := by
    intro s k hk
    simp only [F, dif_pos hk]
    exact Classical.choose_spec (inj _ k s rfl hk)
  have info : ∀ S ∈ withDeg d,
      S ⊆ D N ∧ d u + (sng u v S).card = d v + 2 * (av u v S).card := by
    intro S hS
    rw [withDeg, mem_filter, mem_powerset] at hS
    obtain ⟨hSD, hd⟩ := hS
    refine ⟨hSD, ?_⟩
    have hA : av u v S ⊆ sng u v S := filter_subset _ _
    have c := card_split huv hA
    rw [tg_self huv] at c
    have du : d u = (nbr S u).card := by rw [← hd u, dg'_eq_nbr hSD]
    have dv : d v = (nbr S v).card := by rw [← hd v, dg'_eq_nbr hSD]
    have e := diff_eq huv hSD
    have l := card_sdiff_add_card_eq_card hA
    omega
  set φ : Finset (Sym2 (Fin N)) → Finset (Sym2 (Fin N)) := fun S =>
    tg u v S (F (sng u v S) (av u v S).card (av u v S)) with hφ
  have image : ∀ S ∈ withDeg d,
      F (sng u v S) (av u v S).card (av u v S) ⊆ sng u v S ∧
        (F (sng u v S) (av u v S).card (av u v S)).card + 1 = (av u v S).card := by
    intro S hS
    have hi := (info S hS).2
    have hk : (sng u v S).card + 2 ≤ 2 * (av u v S).card := by omega
    have hm := (Fspec _ _ hk).1 (show av u v S ∈ (sng u v S).powersetCard (av u v S).card from
      mem_powersetCard.2 ⟨filter_subset _ _, rfl⟩)
    have hm' := mem_powersetCard.1 hm
    exact ⟨hm'.1, by omega⟩
  refine card_le_card_of_injOn φ (fun S hS => ?_) fun S hS T hT e => ?_
  · have hS' : S ∈ withDeg d := hS
    obtain ⟨hA', hc⟩ := image S hS'
    have hSD := (info S hS').1
    have hd := (mem_filter.1 hS').2
    have hTD := tg_subset (u := u) (v := v) hSD hA'
    refine mem_filter.2 ⟨mem_powerset.2 hTD, fun x => ?_⟩
    change dg' (tg u v S _) x = _
    rw [dg'_eq_nbr hTD]
    dsimp only
    have c := card_split huv hA'
    have c0 := card_split (S := S) huv (A := av u v S) (filter_subset _ _)
    rw [tg_self huv] at c0
    have du : d u = (nbr S u).card := by rw [← hd u, dg'_eq_nbr hSD]
    have dv : d v = (nbr S v).card := by rw [← hd v, dg'_eq_nbr hSD]
    have l1 := card_sdiff_add_card_eq_card (show av u v S ⊆ sng u v S from filter_subset _ _)
    have l2 := card_sdiff_add_card_eq_card hA'
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · rw [← hd x, dg'_eq_nbr hSD]
      set A' := F (sng u v S) (av u v S).card (av u v S) with hAdef
      by_cases hx : x ∈ sng u v S
      · have key : ∀ (T : Finset (Sym2 (Fin N))) (w : Fin N), (w = u ∨ w = v) →
            (∀ y, y ≠ u → y ≠ v → (s(x, y) ∈ T ↔ s(x, y) ∈ S)) →
            (s(x, u) ∈ T ↔ w = u) → (s(x, v) ∈ T ↔ w = v) →
            (nbr T x).card = ((nbr S x) \ {u, v}).card + 1 := by
          intro T w hw ho hu hv
          have : nbr T x = insert w ((nbr S x) \ {u, v}) := by
            ext y
            rw [mem_nbr, mem_insert, mem_sdiff, mem_nbr, mem_insert, mem_singleton]
            by_cases hyu : y = u
            · subst hyu; rw [hu]; simp [eq_comm]
            by_cases hyv : y = v
            · subst hyv; rw [hv]; simp [eq_comm]
            have hyw : y ≠ w := by rcases hw with rfl | rfl <;> assumption
            rw [ho y hyu hyv]; simp [hyu, hyv, hyw]
          rw [this, card_insert_of_notMem]
          intro hm
          rw [mem_sdiff, mem_insert, mem_singleton] at hm
          exact hm.2 hw
        have hxm := mem_sng.1 hx
        have e1 : ∀ B ⊆ sng u v S,
            (nbr (tg u v S B) x).card = ((nbr S x) \ {u, v}).card + 1 := by
          intro B hB
          refine key _ (if x ∈ B then u else v) (by split <;> simp) (fun y hyu hyv => ?_) ?_ ?_
          · exact mem_tg_other hB hxm.1 hxm.2.1 hyu hyv
          · rw [Sym2.eq_swap, mem_tg_u huv hB, if_pos hx]
            split_ifs with h
            · simp [h]
            · simp [h, huv.symm]
          · rw [Sym2.eq_swap, mem_tg_v huv hB, if_pos hx]
            split_ifs with h
            · simp [h, huv]
            · simp [h]
        have a := e1 A' hA'
        have b := e1 (av u v S) (filter_subset _ _)
        rw [tg_self huv] at b
        rw [a, b]
      · refine congrArg card ?_
        ext y
        rw [mem_nbr, mem_nbr]
        by_cases hyu : y = u
        · subst hyu; rw [Sym2.eq_swap, mem_tg_u huv hA', if_neg hx]
        by_cases hyv : y = v
        · subst hyv; rw [Sym2.eq_swap, mem_tg_v huv hA', if_neg hx]
        exact mem_tg_other hA' h1 h2 hyu hyv
  · have hS' : S ∈ withDeg d := hS
    have hT' : T ∈ withDeg d := hT
    obtain ⟨hA, hcS⟩ := image S hS'
    obtain ⟨hB, hcT⟩ := image T hT'
    have esng : sng u v S = sng u v T := by
      have := congrArg (sng u v) e
      rwa [hφ, sng_tg huv hA, sng_tg huv hB] at this
    have eF : F (sng u v S) (av u v S).card (av u v S) =
        F (sng u v T) (av u v T).card (av u v T) := by
      have := congrArg (av u v) e
      rwa [hφ, av_tg huv hA, av_tg huv hB] at this
    have hk : (av u v S).card = (av u v T).card := by
      have := (info S hS').2
      have := (info T hT').2
      rw [← esng] at this
      omega
    have eav : av u v S = av u v T := by
      rw [← esng, ← hk] at eF
      have hk' : (sng u v S).card + 2 ≤ 2 * (av u v S).card := by
        have := (info S hS').2
        omega
      refine (Fspec _ _ hk').2 ?_ ?_ eF
      · exact mem_powersetCard.2 ⟨filter_subset _ _, rfl⟩
      · rw [esng] at *
        exact mem_powersetCard.2 ⟨filter_subset _ _, hk.symm⟩
    have rest : S \ ((sng u v S).image (fun x => s(u, x)) ∪ (sng u v S).image (fun x => s(v, x)))
        = T \ ((sng u v T).image (fun x => s(u, x)) ∪ (sng u v T).image (fun x => s(v, x))) := by
      have strip : ∀ (R : Finset (Sym2 (Fin N))) (B : Finset (Fin N)), B ⊆ sng u v R →
          (tg u v R B) \ ((sng u v R).image (fun x => s(u, x)) ∪
            (sng u v R).image (fun x => s(v, x)))
          = R \ ((sng u v R).image (fun x => s(u, x)) ∪ (sng u v R).image (fun x => s(v, x))) := by
        intro R B hBR
        unfold tg
        rw [union_assoc, union_sdiff_distrib, _root_.sdiff_idem, union_eq_left.2]
        rw [sdiff_eq_empty_iff_subset.2]
        · exact empty_subset _
        exact union_subset_union (image_subset_image hBR) (image_subset_image sdiff_subset)
      rw [← strip S _ hA, ← strip T _ hB]
      change (φ S) \ _ = (φ T) \ _
      rw [e, esng]
    have h' : ∀ R : Finset (Sym2 (Fin N)), R =
        (R \ ((sng u v R).image (fun x => s(u, x)) ∪ (sng u v R).image (fun x => s(v, x))))
          ∪ (av u v R).image (fun x => s(u, x))
          ∪ (sng u v R \ av u v R).image (fun x => s(v, x)) := fun R => (tg_self huv R).symm
    refine (h' S).trans (Eq.trans ?_ (h' T).symm)
    rw [rest, eav, esng]

lemma regular_max (hN : 0 < N) (hj : j < N) (d : Fin N → ℕ) (hd : ∑ x, d x = N * j) :
    (withDeg d).card ≤ (withDeg fun _ : Fin N => j).card := by
  induction hm : ∑ x, d x ^ 2 using Nat.strong_induction_on generalizing d with
  | _ m ih =>
    by_cases hc : ∀ x, d x = j
    · rw [funext hc]
    have hsum : ∑ x, d x = ∑ _x : Fin N, j := by
      rw [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨x, hx⟩ := not_forall.1 hc
    have hu : ∃ u, j < d u := by
      by_contra h
      push Not at h
      have : ∑ x, d x < ∑ _x : Fin N, j :=
        sum_lt_sum (fun y _ => h y) ⟨x, mem_univ _, lt_of_le_of_ne (h x) hx⟩
      omega
    have hv : ∃ v, d v < j := by
      by_contra h
      push Not at h
      have : ∑ _x : Fin N, j < ∑ x, d x :=
        sum_lt_sum (fun y _ => h y) ⟨x, mem_univ _, lt_of_le_of_ne (h x) (Ne.symm hx)⟩
      omega
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := hv
    have huv : u ≠ v := by rintro rfl; omega
    refine (move huv d (by omega)).trans ?_
    set d' : Fin N → ℕ := fun x => if x = u then d u - 1 else if x = v then d v + 1 else d x
      with hd'
    have split : ∀ g : Fin N → ℕ, ∑ x, g x = g u + g v + ∑ x ∈ (univ.erase u).erase v, g x := by
      intro g
      rw [← add_sum_erase univ g (mem_univ u),
        ← add_sum_erase _ g (mem_erase.2 ⟨huv.symm, mem_univ v⟩), add_assoc]
    have same : ∀ y ∈ (univ.erase u).erase v, d' y = d y := by
      intro y hy
      rw [mem_erase, mem_erase] at hy
      simp [hd', hy.1, hy.2.1]
    have du : d' u = d u - 1 := by simp [hd']
    have dv : d' v = d v + 1 := by simp [hd', huv.symm]
    have s1 : ∑ x, d' x = N * j := by
      refine Eq.trans ?_ hd
      rw [split d', split d, sum_congr rfl same, du, dv]
      congr 1
      omega
    have s2 : ∑ x, d' x ^ 2 < m := by
      rw [← hm, split (fun x => d' x ^ 2), split (fun x => d x ^ 2),
        sum_congr rfl fun y hy => by rw [same y hy], du, dv]
      obtain ⟨a, ha⟩ : ∃ a, d u = a + 1 := ⟨d u - 1, by omega⟩
      have : d v + 1 ≤ a := by omega
      rw [ha, Nat.add_sub_cancel]
      nlinarith
    exact ih _ s2 d' s1 rfl

end

end OneFactorizations.Inclusion
