module

public import GrayFine.Contacts.Place
public import GrayFine.Contacts.Tail

/-!
# Local conditions on the contacts

For a uniformly random choice in the core subcubes, two kinds of events have to be avoided at every vertex: too many
neighbors in the set of contacts, and a number of holes at distance two that is far from its mean. The local lemma shows that
a sufficient proportion of the choices avoids all of them.
-/

@[expose] public section

open Finset
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Contact

variable {k e m r N : ℕ}

/-- A move in the space of core subcubes. -/
def mv (o : Option (Fin e)) (y : V e) : V e := o.elim y fun j => bitFlip j y

lemma mv_mv (o : Option (Fin e)) (y : V e) : mv o (mv o y) = y := by
  cases o with
  | none => rfl
  | some j => exact RuskeySavage.flip_flip j y

/-- The slots at distance at most two. -/
def ball (v : V (k + 1 + e)) : Finset (Slot e) :=
  (univ : Finset (Option (Fin e) × Option (Fin e))).image fun q => (mv q.1 (mv q.2 (hi v)), par v)

def ball₁ (v : V (k + 1 + e)) : Finset (Slot e) := univ.image fun j : Fin e => (bitFlip j (hi v), par v)

def ball₂ (v : V (k + 1 + e)) : Finset (Slot e) :=
  (pairs e).image fun q => (bitFlip q.1 (bitFlip q.2 (hi v)), par v)

lemma ball₁_sub (v : V (k + 1 + e)) : ball₁ v ⊆ ball v := by
  intro y hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(some j, none), mem_univ _, rfl⟩

lemma ball₂_sub (v : V (k + 1 + e)) : ball₂ v ⊆ ball v := by
  intro y hy
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(some q.1, some q.2), mem_univ _, rfl⟩

lemma ball₁_inj (v : V (k + 1 + e)) : Function.Injective fun j : Fin e => ((bitFlip j (hi v), par v) : Slot e) :=
  fun _ _ h => RuskeySavage.flip_inj_left (congrArg Prod.fst h)

lemma ball₂_inj (v : V (k + 1 + e)) :
    Set.InjOn (fun q : Fin e × Fin e => ((bitFlip q.1 (bitFlip q.2 (hi v)), par v) : Slot e)) (pairs e : Set (Fin e × Fin e)) := by
  rintro ⟨a, b⟩ h ⟨a', b'⟩ h' he
  have hab : a < b := (mem_filter.mp h).2
  have hab' : a' < b' := (mem_filter.mp h').2
  have he' : bitFlip a (bitFlip b (hi v)) = bitFlip a' (bitFlip b' (hi v)) := congrArg Prod.fst he
  have key (x : Fin e) : (x = a ∨ x = b) ↔ (x = a' ∨ x = b') := by
    have hf (c c' : Fin e) (hc : c < c') : bitFlip c (bitFlip c' (hi v)) x = if x = c ∨ x = c' then !(hi v x) else hi v x := by
      by_cases h1 : x = c
      · subst h1
        rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne hc.ne, ite_eq_left (Or.inl rfl)]
      · rw [RuskeySavage.flip_apply_ne h1]
        by_cases h2 : x = c'
        · subst h2
          rw [RuskeySavage.flip_apply_self, ite_eq_left (Or.inr rfl)]
        · rw [RuskeySavage.flip_apply_ne h2, ite_eq_right (by tauto)]
    have h1 := congrFun he' x
    rw [hf a b hab, hf a' b' hab'] at h1
    by_cases h2 : x = a ∨ x = b <;> by_cases h3 : x = a' ∨ x = b' <;> simp [h2, h3] at h1 ⊢
  have k1 := (key a).mp (Or.inl rfl)
  have k2 := (key b).mp (Or.inr rfl)
  rcases k1 with rfl | rfl
  · rcases k2 with rfl | rfl
    · exact (lt_irrefl _ hab).elim
    · rfl
  · rcases k2 with rfl | rfl
    · exact (lt_asymm hab hab').elim
    · exact (lt_irrefl _ hab).elim

/-- The indices of the events. -/
abbrev Ev (k e N : ℕ) := V (k + 1 + e) × Option (Fin N × Bool)

/-- Few events depend on a slot near a given one. -/
lemma dep_card (ev : Ev k e N) :
    (univ.filter fun f : Ev k e N => ¬ Disjoint (ball ev.1) (ball f.1)).card ≤ (e + 1) ^ 4 * 2 ^ k * (2 * N + 1) := by
  let X := ((Option (Fin e) × Option (Fin e)) × (Option (Fin e) × Option (Fin e))) × V k × Option (Fin N × Bool)
  let g (x : X) : Ev k e N :=
    (locE.symm ((mv x.1.2.2 (mv x.1.2.1 (mv x.1.1.1 (mv x.1.1.2 (hi ev.1)))), par ev.1), x.2.1), x.2.2)
  have h1 : (univ.filter fun f : Ev k e N => ¬ Disjoint (ball ev.1) (ball f.1)) ⊆ univ.image g := by
    intro f hf
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
    obtain ⟨q, _, rfl⟩ := mem_image.mp hy
    obtain ⟨q', _, hq⟩ := mem_image.mp hy'
    have h2 : mv q'.1 (mv q'.2 (hi f.1)) = mv q.1 (mv q.2 (hi ev.1)) := congrArg Prod.fst hq
    have h3 : par f.1 = par ev.1 := congrArg Prod.snd hq
    refine mem_image.mpr ⟨((q, q'), tl f.1, f.2), mem_univ _, ?_⟩
    refine Prod.ext ?_ rfl
    change locE.symm _ = f.1
    rw [Equiv.symm_apply_eq]
    change _ = loc f.1
    refine Prod.ext (Prod.ext ?_ h3.symm) rfl
    change mv q'.2 (mv q'.1 (mv q.1 (mv q.2 (hi ev.1)))) = hi f.1
    rw [← h2, mv_mv, mv_mv]
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ]
  simp only [X, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool, card_V]
  ring

/-- **The good choices.** -/
theorem good_choices [Nonempty (Conf m r (V k))] (I : Fin N → Finset (Fin m)) {lam₁ lam₂ t x : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hD : (((e + 1) ^ 4 * 2 ^ k * (2 * N + 1) : ℕ) : ℝ) * x ≤ 1 / 2)
    (p₁ : Real.exp (-lam₁ + e * (m * r / 2 ^ k)) ≤ x / 2)
    (p₂ : ∀ a, Real.exp (-(t * lam₂) + e ^ 2 * ((I a).card * r / 2 ^ k * t ^ 2)) ≤ x / 2) :
    ∃ 𝒪 : Finset (Slot e → Conf m r (V k)),
      Real.exp (-(2 * x * (2 ^ (k + 1 + e) * (2 * N + 1)))) * (Fintype.card (Conf m r (V k)) : ℝ) ^ (2 ^ (e + 1)) ≤ 𝒪.card ∧
      ∀ ω ∈ 𝒪, (∀ v : V (k + 1 + e), ((nbrs (allB (placed ω)) v).card : ℝ) ≤ k + 1 + (lam₁ + e * (m * r / 2 ^ k))) ∧
        ∀ a, ∀ v : V (k + 1 + e), |∑ q ∈ pairs e, (ind (holesOf (I a) (placed ω)) (bitFlip (Fin.natAdd (k + 1) q.1)
          (bitFlip (Fin.natAdd (k + 1) q.2) v)) - (I a).card * r / 2 ^ k)| ≤ lam₂ := by
  set P := unif (Slot e) (Conf m r (V k))
  have hcov (I : Finset (Fin m)) (z : V k) : ((covers I z : Finset (Conf m r (V k))).card : ℝ) =
      I.card * r / 2 ^ k * Fintype.card (Conf m r (V k)) := by
    have h := covers_card (r := r) I z
    rw [card_V] at h
    have h' : ((covers I z : Finset (Conf m r (V k))).card : ℝ) * 2 ^ k = I.card * r * Fintype.card (Conf m r (V k)) := by
      exact_mod_cast h
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), h']
  let A : Ev k e N → (Slot e → Conf m r (V k)) → Prop := fun ev ω =>
    match ev.2 with
    | none => lam₁ ≤ ∑ y ∈ ball₁ ev.1, ((if ω y ∈ covers univ (tl ev.1) then 1 else 0) - ((univ : Finset (Fin m)).card * r / 2 ^ k : ℝ))
    | some (a, true) => lam₂ ≤ ∑ y ∈ ball₂ ev.1, ((if ω y ∈ covers (I a) (tl ev.1) then 1 else 0) - ((I a).card * r / 2 ^ k : ℝ))
    | some (a, false) => lam₂ ≤ ∑ y ∈ ball₂ ev.1, -((if ω y ∈ covers (I a) (tl ev.1) then 1 else 0) - ((I a).card * r / 2 ^ k : ℝ))
  have hdep : ∀ ev, P.DependsOn (A ev) ((ball ev.1 : Finset (Slot e)) : Set (Slot e)) := by
    rintro ⟨v, o⟩ ω ω' h
    have h1 : ∀ y ∈ ball₁ v, ω y = ω' y := fun y hy => h y (ball₁_sub v hy)
    have h2 : ∀ y ∈ ball₂ v, ω y = ω' y := fun y hy => h y (ball₂_sub v hy)
    cases o with
    | none =>
      simp only [A]
      rw [sum_congr rfl fun y hy => by rw [h1 y hy]]
    | some q =>
      obtain ⟨a, b⟩ := q
      cases b <;> simp only [A] <;> rw [sum_congr rfl fun y hy => by rw [h2 y hy]]
  have hball₁ (v : V (k + 1 + e)) : (ball₁ v).card = e := by
    rw [ball₁, card_image_of_injective _ (ball₁_inj v), card_univ, Fintype.card_fin]
  have hball₂ (v : V (k + 1 + e)) : ((ball₂ v).card : ℝ) ≤ e ^ 2 := by
    have : (ball₂ v).card ≤ e ^ 2 := by
      refine card_image_le.trans ((card_filter_le _ _).trans (le_of_eq ?_))
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]
    exact_mod_cast this
  have hp : ∀ ev, P.prob (A ev) ≤ x / 2 := by
    rintro ⟨v, o⟩
    cases o with
    | none =>
      have h := (indicator_tail (ball₁ v) (covers univ (tl v)) (hcov univ (tl v)) (t := 1) (lam := lam₁) zero_le_one le_rfl).1
      refine h.trans (le_trans (le_of_eq ?_) p₁)
      rw [hball₁, card_univ, Fintype.card_fin]
      congr 1
      ring
    | some q =>
      obtain ⟨a, b⟩ := q
      have h := indicator_tail (ball₂ v) (covers (I a) (tl v)) (hcov (I a) (tl v)) (t := t) (lam := lam₂) ht ht'
      have h2 : Real.exp (-(t * lam₂) + (ball₂ v).card * ((I a).card * r / 2 ^ k * t ^ 2)) ≤ x / 2 := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (p₂ a)
        have := mul_le_mul_of_nonneg_right (hball₂ v) (show 0 ≤ ((I a).card * r / 2 ^ k * t ^ 2 : ℝ) by positivity)
        linarith
      cases b
      · exact h.2.trans h2
      · exact h.1.trans h2
  have hall := avoid_all P A (fun ev => ball ev.1) hdep hx _ hD hx' (fun ev => dep_card ev) hp
  obtain ⟨Gd, hGd⟩ : ∃ Gd : (Slot e → Conf m r (V k)) → Prop, ∀ ω, Gd ω ↔ ∀ ev, ¬ A ev ω := ⟨_, fun _ => Iff.rfl⟩
  have hGd' : (fun ω => ∀ ev, ¬ A ev ω) = Gd := funext fun ω => propext (hGd ω).symm
  replace hall := hall.trans_eq (congrArg P.prob hGd')
  refine ⟨univ.filter Gd, ?_, ?_⟩
  · rw [show P.prob Gd = _ from unif_prob _] at hall
    have hc : (0 : ℝ) < Fintype.card (Conf m r (V k)) := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ (by positivity)] at hall
    have h1 : Fintype.card (Slot e) = 2 ^ (e + 1) := by
      rw [Fintype.card_prod, card_V, Fintype.card_bool, pow_succ]
    have h2 : (Fintype.card (Ev k e N) : ℝ) = 2 ^ (k + 1 + e) * (2 * N + 1) := by
      rw [Fintype.card_prod, card_V, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      ring
    rw [h1, h2] at hall
    exact hall
  · intro ω hω
    replace hω := (hGd ω).mp (mem_filter.mp hω).2
    have hind (I : Finset (Fin m)) (v u : V (k + 1 + e)) (y : Slot e) (h1 : slot u = y) (h2 : tl u = tl v) :
        ind (I.biUnion (placed ω)) u = if ω y ∈ covers I (tl v) then 1 else 0 := by
      unfold ind
      congr 1
      rw [mem_union, h1, h2]
    constructor
    · intro v
      have h1 := hω (v, none)
      simp only [A, not_le] at h1
      refine (nbrs_le _ v).trans (add_le_add le_rfl ?_)
      rw [sum_sub_distrib, sum_const, hball₁, nsmul_eq_mul, ball₁, sum_image fun _ _ _ _ h => ball₁_inj v h,
        card_univ, Fintype.card_fin] at h1
      have h2 : ∑ j : Fin e, ind (allB (placed ω)) (bitFlip (Fin.natAdd (k + 1) j) v) =
          ∑ j : Fin e, if ω (bitFlip j (hi v), par v) ∈ covers univ (tl v) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        exact hind univ v _ _ (Prod.ext (hi_flip v j) (par_flip v j)) (tl_flip v j)
      rw [h2]
      linarith
    · intro a v
      have h2 : ∑ q ∈ pairs e, (ind (holesOf (I a) (placed ω)) (bitFlip (Fin.natAdd (k + 1) q.1)
          (bitFlip (Fin.natAdd (k + 1) q.2) v)) - (I a).card * r / 2 ^ k) =
          ∑ y ∈ ball₂ v, ((if ω y ∈ covers (I a) (tl v) then 1 else 0) - ((I a).card * r / 2 ^ k : ℝ)) := by
        rw [ball₂, sum_image (ball₂_inj v)]
        refine sum_congr rfl fun q _ => ?_
        congr 1
        refine hind (I a) v _ _ (Prod.ext ?_ ?_) ?_
        · change hi (bitFlip (Fin.natAdd (k + 1) q.1) (bitFlip (Fin.natAdd (k + 1) q.2) v)) = bitFlip q.1 (bitFlip q.2 (hi v))
          rw [hi_flip, hi_flip]
        · change par (bitFlip (Fin.natAdd (k + 1) q.1) (bitFlip (Fin.natAdd (k + 1) q.2) v)) = par v
          rw [par_flip, par_flip]
        · rw [tl_flip, tl_flip]
      rw [h2, abs_le]
      have h3 := hω (v, some (a, true))
      have h4 := hω (v, some (a, false))
      simp only [A, not_le] at h3 h4
      rw [sum_neg_distrib] at h4
      constructor <;> linarith

end GrayFine.Contact
