module

public import Decomp.Absorb.Cyclic
public import Decomp.Absorb.Recolour

@[expose] public section

/-!
# Transfers of backward arcs between the colours, so that all balance equations hold
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color

/-- **Changing the values of a function at some points.** -/
lemma count_update {I C Q : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Fintype Q] [DecidableEq Q] {f f' : I → C} {pt : Q → I}
    (hpt : Injective pt) {lose gain : Q → C} (h1 : ∀ q, f (pt q) = lose q) (h2 : ∀ q, f' (pt q) = gain q)
    (h3 : ∀ x, (∀ q, pt q ≠ x) → f' x = f x) (P : I → Prop) [DecidablePred P] (c : C) :
    (#{x | f' x = c ∧ P x} : ℤ) = #{x | f x = c ∧ P x} + #{q | gain q = c ∧ P (pt q)} - #{q | lose q = c ∧ P (pt q)} := by
  classical
  have split : ∀ g : I → C, #{x | g x = c ∧ P x} = #{q | g (pt q) = c ∧ P (pt q)} + #{x | (g x = c ∧ P x) ∧ ∀ q, pt q ≠ x} := by
    intro g
    rw [← card_filter_add_card_filter_not (s := univ.filter fun x => g x = c ∧ P x) (fun x => ∃ q, pt q = x), filter_filter, filter_filter]
    congr 1
    · rw [← card_image_of_injective _ hpt]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h, q, rfl⟩; exact ⟨q, h, rfl⟩
      · rintro ⟨q, h, rfl⟩; exact ⟨h, q, rfl⟩
    · congr 1; ext x; simp
  rw [split f', split f]
  have e : (univ.filter fun x => (f' x = c ∧ P x) ∧ ∀ q, pt q ≠ x) = univ.filter fun x => (f x = c ∧ P x) ∧ ∀ q, pt q ≠ x :=
    filter_congr fun x _ => and_congr_left fun h => by rw [h3 x h]
  rw [e]
  simp only [h1, h2]
  push_cast; ring

/-- The elements of one fibre of a sigma type. -/
lemma card_sigma_fix {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (A : ∀ i, Fin (m i) → Prop) [∀ i, DecidablePred (A i)] (i₀ : I) :
    #(univ.filter fun q : Σ i, Fin (m i) => A q.1 q.2 ∧ q.1 = i₀) = #(univ.filter fun j => A i₀ j) := by
  symm
  refine card_bij (fun j _ => ⟨i₀, j⟩) (fun j hj => by simpa using hj) (fun j _ j' _ h => by simpa using h) ?_
  rintro ⟨i, j⟩ hq
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
  simp only at h1 h2
  subst h2
  exact ⟨j, by simpa using h1, rfl⟩

section Sums

variable {k : ℕ}

lemma sum_levels {Z : Type} [Fintype Z] (f : Z → Fin (k + 1)) (A : Z → Prop) [DecidablePred A] (p : Fin (k + 1) → Prop) [DecidablePred p] :
    ∑ i ∈ univ.filter p, #{z | A z ∧ f z = i} = #{z | A z ∧ p (f z)} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter p) fun z hz => by
    have := (mem_filter.1 (mem_coe.1 hz)).2.2
    simpa using this]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun z _ => ?_
  have := (mem_filter.1 hi).2
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ this⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_levels_all {Z : Type} [Fintype Z] (f : Z → Fin (k + 1)) (A : Z → Prop) [DecidablePred A] :
    ∑ i, #{z | A z ∧ f z = i} = #{z | A z} := by
  have := sum_levels f A fun _ => True
  simpa using this

lemma sum_shift (g : Fin (k + 1) → ℤ) : ∑ i, g (i + 1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) g

lemma parity_succ (hk : Even (k + 1)) (i : Fin (k + 1)) : (i : ℕ) % 2 = 0 ↔ ((i + 1 : Fin (k + 1)) : ℕ) % 2 = 1 := by
  obtain ⟨l, hl⟩ := hk
  have h := succ_val i
  split_ifs at h <;> constructor <;> intro _ <;> omega

lemma sum_shift_even (hk : Even (k + 1)) (g : Fin (k + 1) → ℤ) :
    ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), g (i + 1) = ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 1), g i := by
  rw [sum_filter, sum_filter, ← sum_shift fun j => if (j : ℕ) % 2 = 1 then g j else 0]
  exact sum_congr rfl fun i _ => by rw [if_congr (parity_succ hk i) rfl rfl]

end Sums

section

variable {V E S κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {k : ℕ} (lv : V → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ)

/-- The number of tails of forced arcs of colour `c` in the level `i`. -/
def cT (φ : E → κ) (c : κ) (i : Fin (k + 1)) : ℕ := #{e | φ e = c ∧ lv (G.tail e) = i} + #{s | sc s = c ∧ lv (tl s) = i}

/-- The number of heads of forced arcs of colour `c` in the level `i`. -/
def cH (φ : E → κ) (c : κ) (i : Fin (k + 1)) : ℕ := #{e | φ e = c ∧ lv (G.head e) = i} + #{s | sc s = c ∧ lv (hd s) = i}

/-- The number of vertices of the level `i`. -/
def cV (i : Fin (k + 1)) : ℕ := #{x | lv x = i}

variable {lv G tl hd sc}

instance (G : OGraph V E) (e f : E) : Decidable (G.Adj e f) := by unfold OGraph.Adj; infer_instance

lemma card_inc' {a : ℕ} (h : G.DegLE a) (x : V) : #{e | G.Inc e x} ≤ 2 * a := by
  refine le_trans (le_of_eq ?_) (card_inc h x)
  congr

/-- The hypotheses on the graph and the skips which are used for the balance. -/
structure Balanced (lv : V → Fin (k + 1)) (G : OGraph V E) (a : ℕ) (tl hd : S → V) (κ : Type) [Fintype κ] : Prop where
  out : ∀ x, #{e | G.tail e = x} = a
  inn : ∀ x, #{e | G.head e = x} = a
  skip_bal : ∀ i, (#{s | lv (tl s) = i} : ℤ) - #{s | lv (hd s) = i + 1} = ((Fintype.card κ : ℤ) - a) * ((cV lv i : ℤ) - cV lv (i + 1))
  parity : Even (k + 1) → (∀ e, ¬ (lv (G.tail e) : ℕ) % 2 = (lv (G.head e) : ℕ) % 2) ∧ (∀ s, ¬ (lv (tl s) : ℕ) % 2 = (lv (hd s) : ℕ) % 2) ∧
    #{x : V | (lv x : ℕ) % 2 = 0} = #{x : V | (lv x : ℕ) % 2 = 1}

lemma Balanced.degLE {a : ℕ} (h : Balanced lv G a tl hd κ) : G.DegLE a := fun x => ⟨(h.out x).le, (h.inn x).le⟩

lemma card_of_deg {f : E → V} {a : ℕ} (h : ∀ x, #{e | f e = x} = a) (i : Fin (k + 1)) : #{e | lv (f e) = i} = a * cV lv i := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun x => lv x = i) fun e he => by simpa using he]
  rw [sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul, mul_comm, cV]
  rw [← h x, filter_filter]
  congr 1
  refine filter_congr fun e _ => ?_
  have := (mem_filter.1 hx).2
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨this, rfl⟩

lemma sum_colours {Z : Type} [Fintype Z] (g : Z → κ) (A : Z → Prop) [DecidablePred A] : ∑ c, #{z | g z = c ∧ A z} = #{z | A z} := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun c _ => ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun z _ => and_comm

/-- The defect of the balance equation. -/
def defect (lv : V → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (φ : E → κ) (c : κ) (i : Fin (k + 1)) : ℤ :=
  ((cV lv i : ℤ) - cV lv (i + 1)) - cT lv G tl sc φ c i + cH lv G hd sc φ c (i + 1)

lemma defect_colours {a : ℕ} (h : Balanced lv G a tl hd κ) (φ : E → κ) (i : Fin (k + 1)) : ∑ c, defect lv G tl hd sc φ c i = 0 := by
  have e1 : ∑ c, cT lv G tl sc φ c i = a * cV lv i + #{s | lv (tl s) = i} := by
    simp only [cT, sum_add_distrib]
    rw [sum_colours φ fun e => lv (G.tail e) = i, sum_colours sc fun s => lv (tl s) = i, card_of_deg h.out]
  have e2 : ∑ c, cH lv G hd sc φ c (i + 1) = a * cV lv (i + 1) + #{s | lv (hd s) = i + 1} := by
    simp only [cH, sum_add_distrib]
    rw [sum_colours φ fun e => lv (G.head e) = i + 1, sum_colours sc fun s => lv (hd s) = i + 1, card_of_deg h.inn]
  unfold defect
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have e1' : ∑ c, (cT lv G tl sc φ c i : ℤ) = a * cV lv i + #{s | lv (tl s) = i} := by exact_mod_cast e1
  have e2' : ∑ c, (cH lv G hd sc φ c (i + 1) : ℤ) = a * cV lv (i + 1) + #{s | lv (hd s) = i + 1} := by exact_mod_cast e2
  rw [e1', e2']
  have := h.skip_bal i
  linarith

lemma defect_levels (φ : E → κ) (c : κ) : ∑ i, defect lv G tl hd sc φ c i = 0 := by
  unfold defect
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_shift fun i => (cV lv i : ℤ), sum_shift fun i => (cH lv G hd sc φ c i : ℤ), sub_self]
  have e1 : ∑ i, cT lv G tl sc φ c i = ∑ i, cH lv G hd sc φ c i := by
    simp only [cT, cH, sum_add_distrib]
    rw [sum_levels_all (fun e => lv (G.tail e)) fun e => φ e = c, sum_levels_all (fun e => lv (G.head e)) fun e => φ e = c,
      sum_levels_all (fun s => lv (tl s)) fun s => sc s = c, sum_levels_all (fun s => lv (hd s)) fun s => sc s = c]
  have e2 : ∑ i, (cT lv G tl sc φ c i : ℤ) = ∑ i, (cH lv G hd sc φ c i : ℤ) := by exact_mod_cast e1
  linarith

lemma defect_parity {a : ℕ} (h : Balanced lv G a tl hd κ) (hk : Even (k + 1)) (φ : E → κ) (c : κ) :
    ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), defect lv G tl hd sc φ c i = 0 := by
  obtain ⟨p1, p2, p3⟩ := h.parity hk
  unfold defect
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_shift_even hk fun i => (cV lv i : ℤ), sum_shift_even hk fun i => (cH lv G hd sc φ c i : ℤ)]
  have e0 : ∀ b, ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = b), cV lv i = #{x : V | (lv x : ℕ) % 2 = b} := fun b => by
    have := sum_levels lv (fun _ => True) fun i => (i : ℕ) % 2 = b
    simpa [cV] using this
  have e1 : ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), cT lv G tl sc φ c i =
      ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 1), cH lv G hd sc φ c i := by
    simp only [cT, cH, sum_add_distrib]
    rw [sum_levels (fun e => lv (G.tail e)) (fun e => φ e = c) fun i => (i : ℕ) % 2 = 0, sum_levels (fun e => lv (G.head e)) (fun e => φ e = c) fun i => (i : ℕ) % 2 = 1,
      sum_levels (fun s => lv (tl s)) (fun s => sc s = c) fun i => (i : ℕ) % 2 = 0, sum_levels (fun s => lv (hd s)) (fun s => sc s = c) fun i => (i : ℕ) % 2 = 1]
    congr 2
    · refine filter_congr fun e _ => and_congr_right fun _ => ?_
      have := p1 e; omega
    · refine filter_congr fun s _ => and_congr_right fun _ => ?_
      have := p2 s; omega
  have e0' : ∀ b, ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = b), (cV lv i : ℤ) = #{x : V | (lv x : ℕ) % 2 = b} := fun b => by
    exact_mod_cast e0 b
  have e2 : ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 0), (cT lv G tl sc φ c i : ℤ) =
      ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) % 2 = 1), (cH lv G hd sc φ c i : ℤ) := by exact_mod_cast e1
  rw [e0', e0', e2, p3]; ring

/-- The number of transfers is at most `transfers p k R`, if the defects are at most `R`. -/
def transfers (p k R : ℕ) : ℕ := (k + 1) * (p * ((p + 1) * ((k + 1) * R)))

/-- The result of the transfers. `TE` contains the ends of the arcs which have a new colour. -/
structure Second (lv : V → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (bl : V → Finset V) (R : ℕ) (φ φ' : E → κ) (TE : Finset V) : Prop where
  fine : Fine G tl hd sc φ'
  zero : ∀ c i, defect lv G tl hd sc φ' c i = 0
  card : #TE ≤ 2 * transfers (Fintype.card κ) k R
  state : ∀ c, ∀ x ∉ TE, st G tl hd sc φ' c x = st G tl hd sc φ c x
  local_ : ∀ P : Finset V, (∀ x ∈ P, ∀ y ∈ P, y ∈ bl x) → #(TE ∩ P) ≤ 2

/-- **Transfers.** -/
theorem second_step {a Λ R τ : ℕ} (h : Balanced lv G a tl hd κ) {φ₀ : E → Option κ} {φ : E → κ} {T : Finset V} {T' : κ → Finset V}
    (hF : First G tl hd sc φ₀ τ φ T T') (bl : V → Finset V) (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (self : ∀ v, v ∈ bl v) (hΛ : ∀ v, #(bl v) ≤ Λ)
    (hR : ∀ c i, |defect lv G tl hd sc φ c i| ≤ R)
    (cand : ∀ i c c', c ≠ c' → transfers (Fintype.card κ) k R * (2 * Λ * (2 * a)) + #T * (2 * a) <
      #{e | lv (G.tail e) = i + 1 ∧ lv (G.head e) = i ∧ φ₀ e = some c ∧ ∀ f, G.Adj e f → φ₀ f ≠ some c'}) :
    ∃ φ' TE, Second lv G tl hd sc bl R φ φ' TE := by
  classical
  obtain ⟨u, u1, u2, u3⟩ := balance (defect lv G tl hd sc φ) (defect_levels φ) (fun hk c => defect_parity h hk φ c) (defect_colours h φ) (M := R) hR
  choose m lose gain p1 p2 p3 using fun i => pairing (fun c => u c i) (u2 i)
  let Q := Σ i, Fin (m i)
  have cQ : Fintype.card Q ≤ transfers (Fintype.card κ) k R := by
    have h1 : ∀ i, m i ≤ Fintype.card κ * ((Fintype.card κ + 1) * ((k + 1) * R)) := fun i => by
      have h2 : ∑ c, |u c i| ≤ ∑ _c : κ, ((Fintype.card κ : ℤ) + 1) * ((k + 1) * R) := sum_le_sum fun c _ => u3 c i
      rw [sum_const, card_univ, nsmul_eq_mul] at h2
      exact_mod_cast (p3 i).trans h2
    rw [Fintype.card_sigma, transfers]
    refine (sum_le_sum fun i _ => (Fintype.card_fin (m i)).le.trans (h1 i)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  let verts : E → Finset V := fun e => {G.tail e, G.head e}
  have mv : ∀ e x, x ∈ verts e ↔ G.Inc e x := fun e x => by
    simp only [verts, mem_insert, mem_singleton, OGraph.Inc]
    constructor <;> rintro (h | h) <;> simp [h]
  let Cd : Q → Finset E := fun q => univ.filter fun e => (lv (G.tail e) = q.1 + 1 ∧ lv (G.head e) = q.1 ∧ φ₀ e = some (lose q.1 q.2) ∧
    ∀ f, G.Adj e f → φ₀ f ≠ some (gain q.1 q.2)) ∧ ∀ x, G.Inc e x → x ∉ T
  have ne : ∀ q : Q, lose q.1 q.2 ≠ gain q.1 q.2 := fun q c => by
    have := p2 q.1 q.2; rw [c] at this; exact lt_asymm this.1 this.2
  have big : ∀ q : Q, Fintype.card Q * (2 * Λ * (2 * a)) < #(Cd q) := fun q => by
    have h1 := cand q.1 _ _ (ne q)
    set A : Finset E := {e | lv (G.tail e) = q.1 + 1 ∧ lv (G.head e) = q.1 ∧ φ₀ e = some (lose q.1 q.2) ∧ ∀ f, G.Adj e f → φ₀ f ≠ some (gain q.1 q.2)} with hA
    have h2 : A ⊆ Cd q ∪ T.biUnion fun x => {e | G.Inc e x} := fun e he => by
      by_cases k : ∀ x, G.Inc e x → x ∉ T
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2, k⟩)
      · push Not at k
        obtain ⟨x, hx, hT⟩ := k
        exact mem_union_right _ (mem_biUnion.2 ⟨x, hT, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
    have h3 : #(T.biUnion fun x => ({e | G.Inc e x} : Finset E)) ≤ #T * (2 * a) := card_biUnion_le_card_mul _ _ _ fun x _ => card_inc' h.degLE x
    have h4 := (card_le_card h2).trans (card_union_le _ _)
    have h5 := Nat.mul_le_mul_right (2 * Λ * (2 * a)) cQ
    omega
  obtain ⟨ar, r1, r2⟩ := spaced verts bl sym hΛ (fun e => card_le_two) Cd (dg := 2 * a) (fun q v => by
    refine (card_le_card fun e he => ?_).trans (card_inc' h.degLE v)
    exact mem_filter.2 ⟨mem_univ _, (mv e v).1 (mem_filter.1 he).2⟩) big
  have spec := fun q => (mem_filter.1 (r1 q)).2
  have share : ∀ q q' x, G.Inc (ar q) x → G.Inc (ar q') x → q = q' := fun q q' x h1 h2 => by
    by_contra c
    exact r2 q q' c x ((mv _ _).2 h1) x ((mv _ _).2 h2) (self x)
  have inj : Injective ar := fun q q' e => share q q' (G.tail (ar q)) (.inl rfl) (.inl (by rw [e]))
  have hφ : ∀ q, φ (ar q) = lose q.1 q.2 := fun q => by
    have h1 := hF.arc _ ((spec q).2 _ (.inl rfl)) (ar q) (.inl rfl)
    rw [(spec q).1.2.2.1] at h1
    exact (Option.some_injective _ h1).symm
  let φ' : E → κ := fun e => if h : ∃ q, ar q = e then gain h.choose.1 h.choose.2 else φ e
  have new : ∀ q, φ' (ar q) = gain q.1 q.2 := fun q => by
    have h1 : ∃ q', ar q' = ar q := ⟨q, rfl⟩
    have h2 : h1.choose = q := inj h1.choose_spec
    simp only [φ', dif_pos h1]
    rw [h2]
  have old : ∀ e, (∀ q, ar q ≠ e) → φ' e = φ e := fun e he => dif_neg (by push Not; exact he)
  have adj : ∀ q f, G.Adj (ar q) f → φ f ≠ gain q.1 q.2 := fun q f hf c => by
    obtain ⟨x, h1, h2⟩ := hf.2
    have h3 := hF.arc x ((spec q).2 x h1) f h2
    exact (spec q).1.2.2.2 f hf (h3.trans (congrArg some c))
  have fine : Fine G tl hd sc φ' := by
    refine ⟨fun e f hef => ?_, fun e s hes => ?_⟩
    · by_cases he : ∃ q, ar q = e <;> by_cases hf : ∃ q, ar q = f
      · obtain ⟨q, rfl⟩ := he; obtain ⟨q', rfl⟩ := hf
        obtain ⟨x, h1, h2⟩ := hef.2
        exact absurd (congrArg ar (share q q' x h1 h2)) hef.1
      · obtain ⟨q, rfl⟩ := he
        push Not at hf
        rw [new, old f hf]; exact (adj q f hef).symm
      · obtain ⟨q, rfl⟩ := hf
        push Not at he
        rw [new, old e he]; exact adj q e hef.symm
      · push Not at he hf
        rw [old e he, old f hf]; exact hF.fine.proper e f hef
    · by_cases he : ∃ q, ar q = e
      · obtain ⟨q, rfl⟩ := he
        exact ⟨fun k => (hF.skip _ ((spec q).2 _ k) s).1 rfl, fun k => (hF.skip _ ((spec q).2 _ k) s).2 rfl⟩
      · push Not at he
        rw [old e he] at hes; exact hF.fine.skip e s hes
  have cntT : ∀ c i, (cT lv G tl sc φ' c i : ℤ) = cT lv G tl sc φ c i + u c (i - 1) := fun c i => by
    have h1 := count_update inj hφ new old (fun e => lv (G.tail e) = i) c
    have h2 : ∀ q : Q, lv (G.tail (ar q)) = i ↔ q.1 = i - 1 := fun q => by rw [(spec q).1.1, eq_sub_iff_add_eq]
    simp only [h2] at h1
    rw [card_sigma_fix (fun i j => gain i j = c) (i - 1), card_sigma_fix (fun i j => lose i j = c) (i - 1)] at h1
    have h3 := p1 (i - 1) c
    unfold cT; push_cast; linarith
  have cntH : ∀ c i, (cH lv G hd sc φ' c i : ℤ) = cH lv G hd sc φ c i + u c i := fun c i => by
    have h1 := count_update inj hφ new old (fun e => lv (G.head e) = i) c
    have h2 : ∀ q : Q, lv (G.head (ar q)) = i ↔ q.1 = i := fun q => by rw [(spec q).1.2.1]
    simp only [h2] at h1
    rw [card_sigma_fix (fun i j => gain i j = c) i, card_sigma_fix (fun i j => lose i j = c) i] at h1
    have h3 := p1 i c
    unfold cH; push_cast; linarith
  refine ⟨φ', endsOf G (univ.image ar), fine, fun c i => ?_, ?_, fun c x hx => ?_, fun P hP => ?_⟩
  · have h1 := u1 c i
    unfold defect at h1 ⊢
    rw [cntT, cntH]; linarith
  · refine (card_endsOf _).trans (Nat.mul_le_mul_left _ (card_image_le.trans ?_))
    rw [card_univ]; exact cQ
  · refine st_congr fun e he => ?_
    rw [old e fun q hq => hx (mem_endsOf.2 ⟨e, mem_image.2 ⟨q, mem_univ _, hq⟩, he⟩)]
  · rcases (endsOf G (univ.image ar) ∩ P).eq_empty_or_nonempty with k | ⟨x, hx⟩
    · rw [k]; simp
    · obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      obtain ⟨_, he, h1⟩ := mem_endsOf.1 hx1
      obtain ⟨q, -, rfl⟩ := mem_image.1 he
      refine (card_le_card (t := verts (ar q)) fun y hy => ?_).trans card_le_two
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨_, hf, h2⟩ := mem_endsOf.1 hy1
      obtain ⟨q', -, rfl⟩ := mem_image.1 hf
      by_cases c : q = q'
      · rw [c]; exact (mv _ _).2 h2
      · exact absurd (hP x hx2 y hy2) (r2 q q' c x ((mv _ _).2 h1) y ((mv _ _).2 h2))

end

end Decomp.Absorb
