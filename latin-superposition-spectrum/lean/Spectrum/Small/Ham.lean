module

public import Spectrum.Small.Basic

/-!
# Hamiltonian pairs of symbols; lemmas `ham`, `direct`, `two`, `favourable`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- The permutation of the rows: `(F t)⁻¹ (F a)`. -/
def Pm (F : Fin n → Perm (Fin n)) (t a : Fin n) : Perm (Fin n) := (F t)⁻¹ * F a

theorem Pm_spec (F : Fin n → Perm (Fin n)) (t a x : Fin n) : F t (Pm F t a x) = F a x := by
  simp [Pm, Perm.mul_apply]

/-- The pair `{t, a}` is Hamiltonian. -/
def Ham (F : Fin n → Perm (Fin n)) (t a : Fin n) : Prop :=
  ∀ I : Finset (Fin n), I.Nonempty → (∀ x ∈ I, Pm F t a x ∈ I) → I = univ

theorem no_fix (Sq : Square J F) {t a : Fin n} (ta : t ≠ a) (x : Fin n) : Pm F t a x ≠ x := by
  intro h
  have e : F t x = F a x := by rw [← h, Pm_spec, h]
  have h1 := Sq.cell t x
  rw [e, Sq.cell a x] at h1
  exact ta h1.symm

/-- Distinct symbols have distinct cells. -/
theorem cells_ne (Sq : Square J F) {t a : Fin n} (ta : t ≠ a) (x : Fin n) : F t x ≠ F a x := by
  intro e
  have h1 := Sq.cell t x
  rw [e, Sq.cell a x] at h1
  exact ta h1.symm

theorem Ham.symm (h : Ham F t a) : Ham F a t := by
  intro I ne inv
  refine h I ne fun x hx => ?_
  have im : I.image (Pm F a t) = I := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injective _ (Pm F a t).injective).ge
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact inv z hz
  have : x ∈ I.image (Pm F a t) := im.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := mem_image.1 this
  have : Pm F t a (Pm F a t z) = z := by simp [Pm, Perm.mul_apply]
  rw [this]; exact hz

/-- In a factor with only the symbols `t` and `a`, the rows of `t` are invariant. -/
theorem two_invariant (Sq : Square J F) {t a : Fin n} (ta : t ≠ a) (N : Perm (Fin n))
    (h : ∀ x, N x = F t x ∨ N x = F a x) : ∀ x, N x = F t x → N (Pm F t a x) = F t (Pm F t a x) := by
  intro x hx
  refine (h _).resolve_right fun q => ?_
  have e : N (Pm F t a x) = N (N.symm (F a (Pm F t a x))) := by rw [N.apply_symm_apply, q]
  obtain ⟨z, hz⟩ := N.surjective (F a x)
  rcases h z with c | c
  · have zP : z = Pm F t a x := by
      refine (F t).injective ?_
      rw [← c, hz, Pm_spec]
    rw [zP, q] at hz
    exact no_fix Sq ta x ((F a).injective hz)
  · rw [hz] at c
    have : x = z := (F a).injective c
    rw [← this, hx] at hz
    exact cells_ne Sq ta x hz

theorem two_syms (Sq : Square J F) {t a : Fin n} (ta : t ≠ a) (H : Ham F t a) (N : Perm (Fin n))
    (h : ∀ x, N x = F t x ∨ N x = F a x) : N = F t ∨ N = F a := by
  set I := univ.filter fun x => N x = F t x with hI
  rcases I.eq_empty_or_nonempty with e | ne
  · right
    refine Equiv.ext fun x => (h x).resolve_left fun c => ?_
    have : x ∈ I := mem_filter.2 ⟨mem_univ _, c⟩
    rw [e] at this
    exact notMem_empty _ this
  · left
    have all := H I ne fun x hx =>
      mem_filter.2 ⟨mem_univ _, two_invariant Sq ta N h x (mem_filter.1 hx).2⟩
    exact Equiv.ext fun x => (mem_filter.1 (all.symm ▸ mem_univ x : x ∈ I)).2

/-- A factor contained in the graph of `S`. -/
theorem syms_sub (Sq : Square J F) (N : Perm (Fin n)) (S : Finset (Fin n)) :
    syms J N ⊆ S ↔ ∀ x, ∃ s ∈ S, N x = F s x := by
  constructor
  · intro h x
    exact ⟨J x (N x), h (mem_image.2 ⟨x, mem_univ _, rfl⟩), (sym_iff Sq _ _ _).1 rfl⟩
  · intro h a ha
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    obtain ⟨s, hs, e⟩ := h x
    rwa [(sym_iff Sq x (N x) s).2 e]

/-- A factor with two symbols contradicts the Hamiltonicity of the pair. -/
theorem nsym_two (Sq : Square J F) (n0 : 0 < n) {t a : Fin n} (ta : t ≠ a) (H : Ham F t a) (N : Perm (Fin n))
    (h : syms J N ⊆ {t, a}) : N = F t ∨ N = F a := by
  refine two_syms Sq ta H N fun x => ?_
  obtain ⟨s, hs, e⟩ := (syms_sub Sq N _).1 h x
  rcases mem_insert.1 hs with rfl | hs
  · exact Or.inl e
  · rw [mem_singleton] at hs; subst hs; exact Or.inr e

/-! ## Factorizations of the graph of a set of symbols -/

/-- A factorization which differs from the symbols only on the names of `S`. -/
structure Fz (F : Fin n → Perm (Fin n)) (S : Finset (Fin n)) (G : Fin n → Perm (Fin n)) : Prop where
  out : ∀ c ∉ S, G c = F c
  mult : ∀ x y, mult G x y = mult F x y

theorem Fz.distinct (Sq : Square J F) {S G} (h : Fz F S G) {c c' x : Fin n} (e : G c x = G c' x) : c = c' := by
  have m : Spectrum.mult G x (G c x) = 1 := by
    rw [h.mult]
    unfold Spectrum.mult
    rw [card_eq_one]
    refine ⟨J x (G c x), ?_⟩
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, q⟩; rw [← q, Sq.cell]
    · rintro rfl
      exact ⟨mem_univ _, ((sym_iff Sq x (G c x) _).1 rfl).symm⟩
  unfold Spectrum.mult at m
  obtain ⟨d, hd⟩ := card_eq_one.1 m
  have a : c ∈ univ.filter fun i => G i x = G c x := mem_filter.2 ⟨mem_univ _, rfl⟩
  have b : c' ∈ univ.filter fun i => G i x = G c x := mem_filter.2 ⟨mem_univ _, e.symm⟩
  rw [hd, mem_singleton] at a b
  rw [a, b]

theorem Fz.syms (Sq : Square J F) {S G} (h : Fz F S G) {c : Fin n} (hc : c ∈ S) : syms J (G c) ⊆ S := by
  intro s hs
  obtain ⟨x, hx⟩ := (mem_syms Sq _ _).1 hs
  by_contra q
  have e : G c x = G s x := by rw [h.out s q, hx]
  exact q (h.distinct Sq e ▸ hc)

/-- A symbol of which another factor takes a cell does not fill a factor. -/
theorem Fz.not_full (Sq : Square J F) {S G} (h : Fz F S G) {c c' s x : Fin n} (ne : c ≠ c') (e : G c x = F s x) :
    G c' ≠ F s := fun q => ne (h.distinct Sq (e.trans (by rw [q])))

theorem Fz.realises {S G} (h : Fz F S G) {e : ℕ} (x : exc J G = e) : Realises J F S e := ⟨G, h.out, h.mult, x⟩

theorem Fz.exc (Sq : Square J F) (n0 : 0 < n) {S G} (h : Fz F S G) : Spectrum.exc J G = ∑ c ∈ S, (nsym J (G c) - 1) :=
  exc_on Sq n0 h.out

theorem Fz.self (S : Finset (Fin n)) : Fz F S F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Fz.mono {S T : Finset (Fin n)} {G : Fin n → Perm (Fin n)} (h : Fz F S G) (ST : S ⊆ T) : Fz F T G :=
  ⟨fun c hc => h.out c fun q => hc (ST q), h.mult⟩

/-- One factor of the graph of `S` can be completed to a factorization. -/
theorem Fz.of_factor (Sq : Square J F) (S : Finset (Fin n)) {s : Fin n} (hs : s ∈ S) (N : Perm (Fin n))
    (h : Spectrum.syms J N ⊆ S) : ∃ G, Fz F S G ∧ G s = N := by
  obtain ⟨G, gT, gU, m⟩ := extend (F := F) S {s} (by simpa) (fun _ => N) (fun x y => by
    rw [filter_singleton]
    split_ifs with q
    · obtain ⟨a, ha, e⟩ := (syms_sub Sq N S).1 h x
      exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, by rw [← e]; exact q⟩⟩
    · exact Nat.zero_le _)
  exact ⟨G, ⟨gU, m⟩, gT s (mem_singleton_self _)⟩

theorem Fz.swap {S G} (h : Fz F S G) {p q : Fin n} (pq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S) (I : Finset (Fin n))
    (hI : I.image (G p) = I.image (G q)) : Fz F S (swapRows G p q I hI) :=
  ⟨fun c hc => by
    rw [swap_other G I hI (fun e => hc (by rw [e]; exact hp)) (fun e => hc (by rw [e]; exact hq))]
    exact h.out c hc, fun x y => (swap_mult G pq I hI x y).trans (h.mult x y)⟩

end Spectrum
