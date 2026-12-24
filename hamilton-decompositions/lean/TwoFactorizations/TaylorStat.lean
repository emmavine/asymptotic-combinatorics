module

public import TwoFactorizations.TaylorCountEdge
public import TwoFactorizations.TaylorMoment

/-!
# The counting formula in terms of the half-edges of a family of edges

For `x : Fin i × Fin 2 → γ` and a set `S` of edges, `dgr x S a` is the degree of the half-edge `a`. The numbers of
half-edges on isolated edges and at the ends of the longer paths give the parameters of the counting formula.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset
open OneFactorizations (regs)
open TwoFactorizations.TFC
open scoped Classical

noncomputable section

variable {N i : ℕ} {γ δ : Type*}

/-- The other half-edge. -/
def oth (a : Fin i × Fin 2) : Fin i × Fin 2 := (a.1, a.2 + 1)

@[simp] lemma oth_fst (a : Fin i × Fin 2) : (oth a).1 = a.1 := rfl

@[simp] lemma oth_oth (a : Fin i × Fin 2) : oth (oth a) = a := by
  have h : ∀ k : Fin 2, k + 1 + 1 = k := by decide
  exact Prod.ext rfl (h a.2)

lemma oth_cases (a b : Fin i × Fin 2) (h : a.1 = b.1) : b = a ∨ b = oth a := by
  obtain ⟨e, k⟩ := a
  obtain ⟨e', k'⟩ := b
  simp only at h
  subst h
  fin_cases k <;> fin_cases k' <;> simp [oth]

/-- The degree of a half-edge. -/
def dgr (x : Fin i × Fin 2 → γ) (S : Finset (Fin i)) (a : Fin i × Fin 2) : ℕ :=
  (univ.filter fun b : Fin i × Fin 2 => b.1 ∈ S ∧ x b = x a).card

/-- The half-edges of degree 1 whose other end has degree `m`. -/
def ends (m : ℕ) (x : Fin i × Fin 2 → γ) (S : Finset (Fin i)) : Finset (Fin i × Fin 2) :=
  univ.filter fun a => a.1 ∈ S ∧ dgr x S a = 1 ∧ dgr x S (oth a) = m

/-- Distinct edges and maximal degree 2. -/
def Ok (x : Fin i × Fin 2 → γ) (S : Finset (Fin i)) : Prop := Dis x S ∧ ∀ a : Fin i × Fin 2, a.1 ∈ S → dgr x S a ≤ 2

/-! ## Injective changes of vertices -/

lemma dgr_comp {φ : γ → δ} (hφ : Function.Injective φ) (x : Fin i × Fin 2 → γ) (S a) : dgr (φ ∘ x) S a = dgr x S a := by
  unfold dgr
  simp only [Function.comp_apply, hφ.eq_iff]

lemma ends_comp {φ : γ → δ} (hφ : Function.Injective φ) (m) (x : Fin i × Fin 2 → γ) (S) :
    ends m (φ ∘ x) S = ends m x S := by
  unfold ends
  simp only [dgr_comp hφ]

lemma dis_comp {φ : γ → δ} (hφ : Function.Injective φ) (x : Fin i × Fin 2 → γ) (S) : Dis (φ ∘ x) S ↔ Dis x S := by
  unfold Dis
  simp only [Function.comp_apply, Sym2.eq_iff, hφ.eq_iff]

lemma ok_comp {φ : γ → δ} (hφ : Function.Injective φ) (x : Fin i × Fin 2 → γ) (S) : Ok (φ ∘ x) S ↔ Ok x S := by
  unfold Ok
  simp only [dis_comp hφ, dgr_comp hφ]

/-! ## The graph -/

/-- The graph of the edges of `S`. -/
def hg (x : Fin i × Fin 2 → Fin N) (S : Finset (Fin i)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u w => ∃ a : Fin i × Fin 2, a.1 ∈ S ∧ x a = u ∧ x (oth a) = w

variable {x : Fin i × Fin 2 → Fin N} {S : Finset (Fin i)}

lemma nonloop (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (a : Fin i × Fin 2) : x a ≠ x (oth a) := by
  obtain ⟨e, k⟩ := a
  fin_cases k
  · exact hx e
  · exact (hx e).symm

lemma hg_adj (hx : ∀ e, x (e, 0) ≠ x (e, 1)) {u w : Fin N} :
    (hg x S).Adj u w ↔ ∃ a : Fin i × Fin 2, a.1 ∈ S ∧ x a = u ∧ x (oth a) = w := by
  unfold hg
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨a, h1, h2, h3⟩⟩
    · exact h
    · exact ⟨oth a, h1, h3, by rw [oth_oth]; exact h2⟩
  · rintro ⟨a, h1, rfl, rfl⟩
    exact ⟨nonloop hx a, Or.inl ⟨a, h1, rfl, rfl⟩⟩

lemma dis_eq (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) {a b : Fin i × Fin 2} (ha : a.1 ∈ S) (hb : b.1 ∈ S)
    (h1 : x a = x b) (h2 : x (oth a) = x (oth b)) : a = b := by
  have key : ∀ a : Fin i × Fin 2, s(x (a.1, 0), x (a.1, 1)) = s(x a, x (oth a)) := by
    rintro ⟨e, k⟩
    fin_cases k
    · rfl
    · exact Sym2.eq_swap
  have h := hd a.1 ha b.1 hb (by rw [key a, key b, h1, h2])
  rcases oth_cases a b h with h' | h'
  · exact h'.symm
  · subst h'
    exact absurd h1 (nonloop hx a)

lemma nb_hg (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (z : Fin N) :
    nb (hg x S) z = (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ S ∧ x a = z).card := by
  unfold nb
  symm
  refine card_bij (fun a _ => x (oth a)) (fun a ha => ?_) (fun a ha b hb h => ?_) fun y hy => ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 ha).2
    exact mem_filter.2 ⟨mem_univ _, (hg_adj hx).2 ⟨a, h1, h2, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.1 ha).2
    obtain ⟨h3, h4⟩ := (mem_filter.1 hb).2
    exact dis_eq hx hd h1 h3 (h2.trans h4.symm) h
  · obtain ⟨a, h1, h2, h3⟩ := (hg_adj hx).1 (mem_filter.1 hy).2
    exact ⟨a, mem_filter.2 ⟨mem_univ _, h1, h2⟩, h3⟩

lemma nb_hg_x (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (a : Fin i × Fin 2) :
    nb (hg x S) (x a) = dgr x S a := by
  rw [nb_hg hx hd]; unfold dgr; congr!

lemma dgr_one {γ : Type*} {x : Fin i × Fin 2 → γ} {a b : Fin i × Fin 2} (h : dgr x S a = 1) (ha : a.1 ∈ S)
    (hb : b.1 ∈ S) (hab : x b = x a) : b = a :=
  card_le_one.1 h.le _ (mem_filter.2 ⟨mem_univ _, hb, hab⟩) _ (mem_filter.2 ⟨mem_univ _, ha, rfl⟩)

lemma card_ends (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (m : ℕ) :
    (univ.filter fun z => nb (hg x S) z = 1 ∧ ∃ y, (hg x S).Adj z y ∧ nb (hg x S) y = m).card = (ends m x S).card := by
  symm
  refine card_bij (fun a _ => x a) (fun a ha => ?_) (fun a ha b hb h => ?_) fun z hz => ?_
  · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 ha).2
    exact mem_filter.2 ⟨mem_univ _, by rw [nb_hg_x hx hd, h2], x (oth a), (hg_adj hx).2 ⟨a, h1, rfl, rfl⟩,
      by rw [nb_hg_x hx hd, h3]⟩
  · obtain ⟨h1, h2, -⟩ := (mem_filter.1 ha).2
    obtain ⟨h1', h2', -⟩ := (mem_filter.1 hb).2
    exact dgr_one h2' h1' h1 h
  · obtain ⟨h1, y, h2, h3⟩ := (mem_filter.1 hz).2
    obtain ⟨a, h4, rfl, rfl⟩ := (hg_adj hx).1 h2
    rw [nb_hg_x hx hd] at h1 h3
    exact ⟨a, mem_filter.2 ⟨mem_univ _, h4, h1, h3⟩, rfl⟩

lemma dgr_pos {γ : Type*} {x : Fin i × Fin 2 → γ} {a : Fin i × Fin 2} (ha : a.1 ∈ S) : 0 < dgr x S a :=
  card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, ha, rfl⟩⟩

lemma card_half (S : Finset (Fin i)) : (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ S).card = 2 * S.card := by
  have : (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ S) = S ×ˢ univ := by ext a; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]

/-- The handshake relation. -/
lemma handshake (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hS : Ok x S) :
    (ends 1 x S).card + (ends 2 x S).card + 2 * (D2 (hg x S)).card = 2 * S.card := by
  obtain ⟨hd, h2⟩ := hS
  have e3 : 2 * (D2 (hg x S)).card = (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ S ∧ dgr x S a = 2).card := by
    rw [card_eq_sum_card_fiberwise (f := x) (t := D2 (hg x S))]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun z hz => ?_
      have hz' := mem_D2.1 hz
      refine hz'.symm.trans ?_
      rw [nb_hg hx hd, filter_filter]
      refine congrArg card (filter_congr fun a _ => ?_)
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨⟨h, by rw [← nb_hg_x hx hd, hz']⟩, rfl⟩
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · intro a ha
      obtain ⟨_, h⟩ := (mem_filter.1 (mem_coe.1 ha)).2
      exact mem_coe.2 (mem_D2.2 (by rw [nb_hg_x hx hd, h]))
  rw [e3, ← card_half S, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · refine congrArg card (ext fun a => ?_)
    simp only [ends, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro h
      have a1 := dgr_pos (x := x) h
      have a2 := h2 a h
      have b1 := dgr_pos (x := x) (a := oth a) h
      have b2 := h2 (oth a) h
      have : dgr x S a = 1 ∨ dgr x S a = 2 := by omega
      have : dgr x S (oth a) = 1 ∨ dgr x S (oth a) = 2 := by omega
      tauto
  · refine disjoint_left.2 fun a h h' => ?_
    have h1 := (mem_filter.1 h').2.2
    rcases mem_union.1 h with h | h <;> have := (mem_filter.1 h).2.2.1 <;> omega
  · refine disjoint_left.2 fun a h h' => ?_
    have h1 := (mem_filter.1 h).2.2.2
    have h2 := (mem_filter.1 h').2.2.2
    omega

lemma hg_le_iff (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (F : SimpleGraph (Fin N)) :
    hg x S ≤ F ↔ ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1)) := by
  constructor
  · intro h e he
    exact h ((hg_adj hx).2 ⟨(e, 0), he, rfl, rfl⟩)
  · intro h u w huw
    obtain ⟨⟨e, k⟩, h1, rfl, rfl⟩ := (hg_adj hx).1 huw
    fin_cases k
    · exact h e h1
    · exact (h e h1).symm

lemma regs_eq_Tg : regs N 2 = Tg (univ : Finset (Fin N)) := by
  ext F
  rw [mem_regs, mem_Tg]
  simp

/-- **The counting formula** for a good family. -/
theorem count_ok (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hS : Ok x S) :
    ∃ p q : ℕ, (ends 1 x S).card = 2 * p ∧ (ends 2 x S).card = 2 * q ∧
      (((regs N 2).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card : ℝ) = val p q (N - S.card - p - q) := by
  have hd := hS.1
  have hnb : ∀ z, nb (hg x S) z ≤ 2 := by
    intro z
    by_cases h : nb (hg x S) z = 0
    · omega
    · obtain ⟨y, hy⟩ : ∃ y, (hg x S).Adj z y := by
        by_contra hc; push Not at hc; exact h (nb_eq_zero.2 hc)
      obtain ⟨a, h1, rfl, _⟩ := (hg_adj hx).1 hy
      rw [nb_hg_x hx hd]; exact hS.2 a h1
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, h3, h4⟩ := good_all N (univ : Finset (Fin N)) (hg x S) (by rw [card_univ, Fintype.card_fin])
    hnb fun z hz => absurd (mem_univ z) hz
  have e1 : (D1 (hg x S)).card = (ends 1 x S).card := card_ends hx hd 1
  have e2 : (D1' (hg x S)).card = (ends 2 x S).card := card_ends hx hd 2
  have hh := handshake hx hS
  refine ⟨p, q, by omega, by omega, ?_⟩
  have e4 : cnt univ (hg x S) = ((regs N 2).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card := by
    unfold cnt
    rw [regs_eq_Tg]
    exact congrArg card (filter_congr fun F _ => hg_le_iff hx F)
  rw [← e4, h4, card_univ, Fintype.card_fin]
  congr 1 <;> omega

/-- No 2-factor contains a family with a vertex of degree 3. -/
theorem count_not_ok (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (hS : ¬Ok x S) :
    ((regs N 2).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro F hF h
  refine hS ⟨hd, fun a _ => ?_⟩
  rw [← nb_hg_x hx hd]
  refine (nb_mono ((hg_le_iff hx F).2 h) _).trans ?_
  rw [regs_eq_Tg] at hF
  have := mem_Tg.1 hF (x a)
  rw [if_pos (mem_univ _)] at this
  exact this.le

end

end TwoFactorizations.Taylor
