module

public import HamBip.Dec.Lines
public import HamiltonDecompositions.HamRowBest

/-!
# A pair of lines as an Eulerian circuit

The vertices of `K_{n,n}` are the arcs, the cells are the vertices: the cycle of the pair of lines arrives at a vertex `x` of the graph by
the cell `L.ln (inn x) x` and leaves it by the cell `L.ln (out x) x`. A family of bijections gives a permutation `cp g` of the vertices of the
graph; it is one cycle if and only if the pair of lines is Hamiltonian (`ham_cp`). By the BEST theorem of `HamiltonDecompositions` the
probability is a determinant divided by the product of the sizes of the cells (`prob_eq`).
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.LH (One Cl)
open HamiltonDecompositions.Row (circ card_circ deg lap lrow fac mem_circ image_of_cl)
open scoped Classical

noncomputable section

variable {n k : ℕ} {π ψ : Fin n → Perm (Fin k)}

/-- The line by which the cycle leaves, and arrives at, a vertex. -/
def out : Ve n → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1
def inn : Ve n → Fin 2 := Sum.elim (fun _ => 1) fun _ => 0

namespace Line

variable (L : Line π ψ) (g : Tup (cells π) (cells ψ))

/-- The next and the previous vertex. -/
def nx (x : Ve n) : Ve n := (edge g (L.ln (out x) x, x)).2
def pv (x : Ve n) : Ve n := (edge g (L.ln (inn x) x, x)).2

theorem step_spec (ε : Fin 2) (x : Ve n) : ((edge g (L.ln ε x, x)).2.isLeft = !x.isLeft) ∧ L.ln ε (edge g (L.ln ε x, x)).2 = L.ln ε x ∧
    edge g (L.ln ε x, (edge g (L.ln ε x, x)).2) = (L.ln ε x, x) := by
  have h := edge_ne g (p := (L.ln ε x, x)) (L.ln_in ε x)
  refine ⟨h.1, (L.ln_uniq ε _ _ (L.ln_mem ε x) h.2).symm, ?_⟩
  have e : (L.ln ε x, (edge g (L.ln ε x, x)).2) = edge g (L.ln ε x, x) := Prod.ext (edge_fst g (L.ln ε x, x)).symm rfl
  rw [e, edge_edge]

theorem inn_eq {x y : Ve n} (h : y.isLeft = !x.isLeft) : inn y = out x := by
  rcases x with u | v <;> rcases y with u' | v' <;> simp_all [inn, out]

theorem out_eq {x y : Ve n} (h : y.isLeft = !x.isLeft) : out y = inn x := by
  rcases x with u | v <;> rcases y with u' | v' <;> simp_all [inn, out]

/-- The permutation of the vertices. -/
def cp : Perm (Ve n) where
  toFun := L.nx g
  invFun := L.pv g
  left_inv x := by
    obtain ⟨a, b, c⟩ := L.step_spec g (out x) x
    unfold pv
    rw [show inn (L.nx g x) = out x from inn_eq a, show L.ln (out x) (L.nx g x) = L.ln (out x) x from b]
    exact congrArg Prod.snd c
  right_inv x := by
    obtain ⟨a, b, c⟩ := L.step_spec g (inn x) x
    unfold nx
    rw [show out (L.pv g x) = inn x from out_eq a, show L.ln (inn x) (L.pv g x) = L.ln (inn x) x from b]
    exact congrArg Prod.snd c

theorem TD_he (ε : Fin 2) (x : Ve n) : TD g L.all (L.he ε x) = L.he ε (edge g (L.ln ε x, x)).2 := by
  have h : (L.he ε x).1 ∈ L.all := L.ln_all ε x
  rw [TD_apply, if_pos h]
  exact Prod.ext ((edge_fst g _).trans (L.step_spec g ε x).2.1.symm) rfl

theorem V_snd {p : HE k n} (h : p ∈ HD π ψ L.all) : (L.V p).2 = p.2 := by
  obtain ⟨ε, e⟩ := L.exists_he h
  rw [e]
  fin_cases ε
  · exact (congrArg Prod.snd (L.V_he0 p.2)).trans rfl
  · exact (congrArg Prod.snd (L.V_he1 p.2)).trans rfl

/-- **The pair is Hamiltonian if and only if `cp g` is one cycle.** -/
theorem ham_cp : L.Ham g ↔ One univ (L.cp g) (L.cp g) := by
  constructor
  · intro h T _ hne c _
    have back : ∀ x ∈ T, L.pv g x ∈ T := by
      intro x hx
      rw [← image_of_cl c] at hx
      obtain ⟨y, hy, e⟩ := mem_image.1 hx
      rw [← e]
      have : L.pv g (L.cp g y) = y := (L.cp g).left_inv y
      rwa [this]
    obtain ⟨x₀, hx₀⟩ := hne
    have full := h ((HD π ψ L.all).filter fun p => p.2 ∈ T) (filter_subset _ _) ⟨L.he 0 x₀, mem_filter.2 ⟨L.he_mem 0 x₀, hx₀⟩⟩
      (fun p hp => by
        obtain ⟨a, b⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨OneFactorizations.Common.mOn_apply_mem L.V_mem a, by rw [L.V_snd a]; exact b⟩)
      (fun p hp => by
        obtain ⟨a, b⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨OneFactorizations.Common.mOn_apply_mem (TD_mem g L.all) a, ?_⟩
        obtain ⟨ε, e⟩ := L.exists_he a
        rw [e, L.TD_he]
        change (edge g (L.ln ε p.2, p.2)).2 ∈ T
        have cases : ε = out p.2 ∨ ε = inn p.2 := by
          rcases p.2 with u | v <;> fin_cases ε <;> simp [out, inn]
        rcases cases with q | q <;> rw [q]
        · exact c _ b
        · exact back _ b)
    refine eq_univ_of_forall fun x => ?_
    have := L.he_mem 0 x
    rw [← full] at this
    exact (mem_filter.1 this).2
  · intro h T hT hne c1 c2
    have flip0 : ∀ x, L.he 0 x ∈ T ↔ L.he 1 x ∈ T := fun x =>
      ⟨fun q => by rw [← L.V_he0]; exact c1 _ q, fun q => by rw [← L.V_he1]; exact c1 _ q⟩
    have any : ∀ (ε : Fin 2) x, L.he ε x ∈ T ↔ L.he 0 x ∈ T := by
      intro ε x
      fin_cases ε
      · exact Iff.rfl
      · exact (flip0 x).symm
    obtain ⟨p, hp⟩ := hne
    obtain ⟨ε, e⟩ := L.exists_he (hT hp)
    have cl : Cl (L.cp g) (univ.filter fun x => L.he 0 x ∈ T) := by
      intro x hx
      have q := c2 _ ((any (out x) x).2 (mem_filter.1 hx).2)
      rw [L.TD_he] at q
      exact mem_filter.2 ⟨mem_univ _, (any _ _).1 q⟩
    have full := h (univ.filter fun x => L.he 0 x ∈ T) (subset_univ _) ⟨p.2, mem_filter.2 ⟨mem_univ _, (any ε p.2).1 (e ▸ hp)⟩⟩ cl cl
    refine Subset.antisymm hT fun q hq => ?_
    obtain ⟨ε', e'⟩ := L.exists_he hq
    rw [e', any]
    have := mem_univ q.2
    rw [← full] at this
    exact (mem_filter.1 this).2

/-! ## The bijections of the cells and the permutation -/

theorem nx_l {c : Ce k} (hc : c ∈ L.D 0) {u : Fin n} (hu : u ∈ cells π c) : L.nx g (.inl u) = .inr (g c ⟨u, hu⟩).1 := by
  have e : L.ln 0 (.inl u) = c := (L.ln_uniq 0 _ c hc (in_inl.2 hu)).symm
  show (edge g (L.ln 0 (.inl u), .inl u)).2 = _
  rw [e, edge_l g hu]

theorem nx_r {c : Ce k} (hc : c ∈ L.D 1) {v : Fin n} (hv : v ∈ cells ψ c) : L.nx g (.inr v) = .inl ((g c).symm ⟨v, hv⟩).1 := by
  have e : L.ln 1 (.inr v) = c := (L.ln_uniq 1 _ c hc (in_inr.2 hv)).symm
  show (edge g (L.ln 1 (.inr v), .inr v)).2 = _
  rw [e, edge_r g hv]

theorem cp_eq_iff {g' : Tup (cells π) (cells ψ)} : L.cp g = L.cp g' ↔ ∀ c ∈ L.all, g c = g' c := by
  constructor
  · intro h c hc
    rcases L.mem_all.1 hc with h0 | h1
    · refine Equiv.ext fun u => Subtype.ext ?_
      have := congrArg (fun σ : Perm (Ve n) => σ (.inl u.1)) h
      change L.nx g (.inl u.1) = L.nx g' (.inl u.1) at this
      rw [L.nx_l g h0 u.2, L.nx_l g' h0 u.2] at this
      exact Sum.inr.inj this
    · refine Equiv.symm_bijective.injective (Equiv.ext fun v => Subtype.ext ?_)
      have := congrArg (fun σ : Perm (Ve n) => σ (.inr v.1)) h
      change L.nx g (.inr v.1) = L.nx g' (.inr v.1) at this
      rw [L.nx_r g h1 v.2, L.nx_r g' h1 v.2] at this
      exact Sum.inl.inj this
  · intro h
    refine Equiv.ext fun x => ?_
    change L.nx g x = L.nx g' x
    rcases x with u | v
    · have m := in_inl.1 (L.ln_in 0 (.inl u))
      rw [L.nx_l g (L.ln_mem 0 _) m, L.nx_l g' (L.ln_mem 0 _) m, h _ (L.ln_all 0 _)]
    · have m := in_inr.1 (L.ln_in 1 (.inr v))
      rw [L.nx_r g (L.ln_mem 1 _) m, L.nx_r g' (L.ln_mem 1 _) m, h _ (L.ln_all 1 _)]

/-- Each permutation which respects the cells comes from a family of bijections. -/
theorem exists_cp (hc : ∀ c, (cells π c).card = (cells ψ c).card) (σ : Perm (Ve n)) (hσ : ∀ x, (σ x).isLeft = !x.isLeft)
    (h : ∀ x, L.ln (out x) (σ x) = L.ln (out x) x) : ∃ g : Tup (cells π) (cells ψ), L.cp g = σ := by
  have card : ∀ c, Fintype.card {x // x ∈ cells π c} = Fintype.card {y // y ∈ cells ψ c} := fun c => by
    rw [Fintype.card_coe, Fintype.card_coe, hc]
  have each : ∀ c, ∃ γ : Forth π ψ c, (c ∈ L.D 0 → ∀ u : {x // x ∈ cells π c}, σ (.inl u.1) = .inr (γ u).1) ∧
      (c ∈ L.D 1 → ∀ v : {y // y ∈ cells ψ c}, σ (.inr v.1) = .inl (γ.symm v).1) := by
    intro c
    by_cases h0 : c ∈ L.D 0
    · have ex : ∀ u : {x // x ∈ cells π c}, ∃ v : {y // y ∈ cells ψ c}, σ (.inl u.1) = .inr v.1 := by
        intro u
        have a := hσ (.inl u.1)
        have b := h (.inl u.1)
        have e : L.ln 0 (.inl u.1) = c := (L.ln_uniq 0 _ c h0 (in_inl.2 u.2)).symm
        have i := L.ln_in 0 (σ (.inl u.1))
        change L.ln 0 (σ (.inl u.1)) = L.ln 0 (.inl u.1) at b
        rw [b, e] at i
        rcases hs : σ (.inl u.1) with u' | v
        · rw [hs] at a; simp at a
        · rw [hs] at i; exact ⟨⟨v, in_inr.1 i⟩, rfl⟩
      choose f hf using ex
      have inj : Function.Injective f := fun u u' e => by
        have : σ (.inl u.1) = σ (.inl u'.1) := by rw [hf, hf, e]
        exact Subtype.ext (Sum.inl.inj (σ.injective this))
      refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card c⟩), fun _ u => hf u, fun h1 => (L.disj' h0 h1).elim⟩
    by_cases h1 : c ∈ L.D 1
    · have ex : ∀ v : {y // y ∈ cells ψ c}, ∃ u : {x // x ∈ cells π c}, σ (.inr v.1) = .inl u.1 := by
        intro v
        have a := hσ (.inr v.1)
        have b := h (.inr v.1)
        have e : L.ln 1 (.inr v.1) = c := (L.ln_uniq 1 _ c h1 (in_inr.2 v.2)).symm
        have i := L.ln_in 1 (σ (.inr v.1))
        change L.ln 1 (σ (.inr v.1)) = L.ln 1 (.inr v.1) at b
        rw [b, e] at i
        rcases hs : σ (.inr v.1) with u | v'
        · rw [hs] at i; exact ⟨⟨u, in_inl.1 i⟩, rfl⟩
        · rw [hs] at a; simp at a
      choose f hf using ex
      have inj : Function.Injective f := fun u u' e => by
        have : σ (.inr u.1) = σ (.inr u'.1) := by rw [hf, hf, e]
        exact Subtype.ext (Sum.inr.inj (σ.injective this))
      refine ⟨(Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, (card c).symm⟩)).symm, fun q => (h0 q).elim, fun _ v => ?_⟩
      rw [Equiv.symm_symm]; exact hf v
    · exact ⟨Fintype.equivOfCardEq (card c), fun q => (h0 q).elim, fun q => (h1 q).elim⟩
  choose g hg using each
  refine ⟨g, Equiv.ext fun x => ?_⟩
  change L.nx g x = σ x
  rcases x with u | v
  · have m := in_inl.1 (L.ln_in 0 (.inl u))
    rw [L.nx_l g (L.ln_mem 0 _) m]
    exact ((hg _).1 (L.ln_mem 0 _) ⟨u, m⟩).symm
  · have m := in_inr.1 (L.ln_in 1 (.inr v))
    rw [L.nx_r g (L.ln_mem 1 _) m]
    exact ((hg _).2 (L.ln_mem 1 _) ⟨v, m⟩).symm

/-! ## Letters -/

/-- The cells of the two lines are numbered by `k` letters. -/
structure Lab (L : Line π ψ) where
  ca : Fin 2 → Fin k → Ce k
  lt : Fin 2 → Ve n → Fin k
  inj : ∀ ε, Function.Injective (ca ε)
  mem : ∀ ε j, ca ε j ∈ L.D ε
  ln_eq : ∀ ε x, L.ln ε x = ca ε (lt ε x)
  surj : ∀ ε, ∀ c ∈ L.D ε, ∃ j, ca ε j = c

variable {L} (B : Lab L)

/-- The tail and the head of an arc. -/
def Lab.tl : Ve n → Fin k ⊕ Fin k := Sum.elim (fun u => .inr (B.lt 1 (.inl u))) fun v => .inl (B.lt 0 (.inr v))
def Lab.hd : Ve n → Fin k ⊕ Fin k := Sum.elim (fun u => .inl (B.lt 0 (.inl u))) fun v => .inr (B.lt 1 (.inr v))

/-- The cell of a vertex of the digraph. -/
def Lab.cV : Fin k ⊕ Fin k → Ce k := Sum.elim (B.ca 0) (B.ca 1)

theorem Lab.cV_inj : Function.Injective B.cV := by
  rintro (i | i) (j | j) h
  · exact congrArg _ (B.inj 0 h)
  · have h' : B.ca 0 i = B.ca 1 j := h
    exact (L.disj' (B.mem 0 i) (h' ▸ B.mem 1 j)).elim
  · have h' : B.ca 1 i = B.ca 0 j := h
    exact (L.disj' (B.mem 0 j) (h' ▸ B.mem 1 i)).elim
  · exact congrArg _ (B.inj 1 h)

theorem Lab.image_cV : univ.image B.cV = L.all := by
  ext c
  rw [mem_image, L.mem_all]
  constructor
  · rintro ⟨i | i, _, rfl⟩
    exacts [.inl (B.mem 0 i), .inr (B.mem 1 i)]
  · rintro (h | h)
    · obtain ⟨j, e⟩ := B.surj 0 c h; exact ⟨.inl j, mem_univ _, e⟩
    · obtain ⟨j, e⟩ := B.surj 1 c h; exact ⟨.inr j, mem_univ _, e⟩

theorem Lab.lt_iff (ε : Fin 2) (x : Ve n) (j : Fin k) : B.lt ε x = j ↔ In π ψ (B.ca ε j) x := by
  constructor
  · rintro rfl; rw [← B.ln_eq]; exact L.ln_in ε x
  · intro h
    exact B.inj ε ((B.ln_eq ε x).symm.trans (L.ln_uniq ε x _ (B.mem ε j) h).symm)

theorem Lab.deg_tl_l (j : Fin k) : deg univ B.tl (.inl j) = (cells ψ (B.ca 0 j)).card := by
  unfold deg
  refine (card_bij (fun v _ => (Sum.inr v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inr.inj e) fun x hx => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inl ((B.lt_iff 0 (.inr v) j).2 (in_inr.2 hv))⟩
  · have hx := (mem_filter.1 hx).2
    rcases x with u | v
    · simp [Lab.tl] at hx
    · exact ⟨v, in_inr.1 ((B.lt_iff 0 (.inr v) j).1 (Sum.inl.inj hx)), rfl⟩

theorem Lab.deg_tl_r (j : Fin k) : deg univ B.tl (.inr j) = (cells π (B.ca 1 j)).card := by
  unfold deg
  refine (card_bij (fun v _ => (Sum.inl v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inl.inj e) fun x hx => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inr ((B.lt_iff 1 (.inl v) j).2 (in_inl.2 hv))⟩
  · have hx := (mem_filter.1 hx).2
    rcases x with u | v
    · exact ⟨u, in_inl.1 ((B.lt_iff 1 (.inl u) j).1 (Sum.inr.inj hx)), rfl⟩
    · simp [Lab.tl] at hx

theorem Lab.deg_hd_l (j : Fin k) : deg univ B.hd (.inl j) = (cells π (B.ca 0 j)).card := by
  unfold deg
  refine (card_bij (fun v _ => (Sum.inl v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inl.inj e) fun x hx => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inl ((B.lt_iff 0 (.inl v) j).2 (in_inl.2 hv))⟩
  · have hx := (mem_filter.1 hx).2
    rcases x with u | v
    · exact ⟨u, in_inl.1 ((B.lt_iff 0 (.inl u) j).1 (Sum.inl.inj hx)), rfl⟩
    · simp [Lab.hd] at hx

theorem Lab.deg_hd_r (j : Fin k) : deg univ B.hd (.inr j) = (cells ψ (B.ca 1 j)).card := by
  unfold deg
  refine (card_bij (fun v _ => (Sum.inr v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inr.inj e) fun x hx => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inr ((B.lt_iff 1 (.inr v) j).2 (in_inr.2 hv))⟩
  · have hx := (mem_filter.1 hx).2
    rcases x with u | v
    · simp [Lab.hd] at hx
    · exact ⟨v, in_inr.1 ((B.lt_iff 1 (.inr v) j).1 (Sum.inr.inj hx)), rfl⟩

/-- `σ` respects the cells if and only if the tail of the next arc is the head of the previous one. -/
theorem Lab.resp_iff (σ : Perm (Ve n)) : (∀ x, B.tl (σ x) = B.hd x) ↔ (∀ x, (σ x).isLeft = !x.isLeft) ∧ ∀ x, L.ln (out x) (σ x) = L.ln (out x) x := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := h x
      rcases x with u | v <;> rcases hs : σ _ with u' | v' <;> rw [hs] at this <;> simp_all [Lab.tl, Lab.hd]
    · have := h x
      rw [B.ln_eq, B.ln_eq]
      congr 1
      rcases x with u | v <;> rcases hs : σ _ with u' | v' <;> rw [hs] at this <;> simp_all [Lab.tl, Lab.hd, out]
  · rintro ⟨h1, h2⟩ x
    have a := h1 x
    have b := h2 x
    rw [B.ln_eq, B.ln_eq] at b
    have b := B.inj _ b
    rcases x with u | v <;> rcases hs : σ _ with u' | v' <;> rw [hs] at a b <;> simp_all [Lab.tl, Lab.hd, out]

/-! ## The probability -/

/-- The number of families of bijections which make the pair Hamiltonian. -/
theorem card_ham (hc : ∀ c, (cells π c).card = (cells ψ c).card) : (univ.filter fun g : Tup (cells π) (cells ψ) => L.Ham g).card =
    (circ univ B.tl B.hd).card * ∏ c, if c ∈ L.all then 1 else Fintype.card (Forth π ψ c) := by
  have maps : ∀ g ∈ univ.filter (fun g : Tup (cells π) (cells ψ) => L.Ham g), L.cp g ∈ circ univ B.tl B.hd := by
    intro g hg
    have r : ∀ x, B.tl (L.cp g x) = B.hd x := (B.resp_iff _).2
      ⟨fun x => (L.step_spec g (out x) x).1, fun x => (L.step_spec g (out x) x).2.1⟩
    exact mem_circ.2 ⟨fun a ha => absurd (mem_univ a) ha, fun a _ => ⟨mem_univ _, r a⟩, (L.ham_cp g).1 (mem_filter.1 hg).2⟩
  rw [card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨-, h1, h2⟩ := mem_circ.1 hσ
  obtain ⟨g₀, e⟩ := L.exists_cp hc σ ((B.resp_iff σ).1 fun x => (h1 x (mem_univ _)).2).1 ((B.resp_iff σ).1 fun x => (h1 x (mem_univ _)).2).2
  have s : (univ.filter fun g : Tup (cells π) (cells ψ) => L.Ham g).filter (fun g => L.cp g = σ) =
      Fintype.piFinset fun c => if c ∈ L.all then {g₀ c} else univ := by
    ext g
    rw [mem_filter, mem_filter, Fintype.mem_piFinset, ← e, L.cp_eq_iff]
    constructor
    · rintro ⟨-, h⟩ c
      split_ifs with q
      · exact mem_singleton.2 (h c q)
      · exact mem_univ _
    · intro h
      have h' : ∀ c ∈ L.all, g c = g₀ c := fun c q => by have := h c; rw [if_pos q] at this; exact mem_singleton.1 this
      refine ⟨⟨mem_univ _, (L.ham_cp g).2 ?_⟩, h'⟩
      rw [(L.cp_eq_iff g).2 h', e]; exact h2
  rw [s, Fintype.card_piFinset]
  refine prod_congr rfl fun c _ => ?_
  split_ifs
  · exact card_singleton _
  · exact card_univ

theorem card_forth (hc : ∀ c, (cells π c).card = (cells ψ c).card) (c : Ce k) : Fintype.card (Forth π ψ c) = (cells π c).card.factorial := by
  have e : {x // x ∈ cells π c} ≃ {y // y ∈ cells ψ c} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
  rw [Fintype.card_equiv e, Fintype.card_coe]

/-- **The exact probability**: a determinant divided by the product of the sizes of the cells. -/
theorem prob_eq (hc : ∀ c, (cells π c).card = (cells ψ c).card) (pos : ∀ x, 0 < (cells π (B.cV x)).card) (r : Fin k ⊕ Fin k) :
    cellP π ψ L.Ham = ((lap univ B.tl B.hd r).det : ℝ) / ∏ x, ((cells π (B.cV x)).card : ℝ) := by
  have dt : ∀ x, deg univ B.tl x = (cells π (B.cV x)).card := by
    rintro (j | j)
    · rw [B.deg_tl_l, ← hc]; rfl
    · rw [B.deg_tl_r]; rfl
  have dh : ∀ x, deg univ B.hd x = (cells π (B.cV x)).card := by
    rintro (j | j)
    · rw [B.deg_hd_l]; rfl
    · rw [B.deg_hd_r, ← hc]; rfl
  have best := card_circ r univ B.tl B.hd (fun v => by rw [dt, dh]) (by rw [dt]; exact pos r)
  have best' : ((circ univ B.tl B.hd).card : ℝ) = ((lap univ B.tl B.hd r).det : ℝ) * ∏ x, (((cells π (B.cV x)).card - 1).factorial : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) best
    simp only [Int.cast_mul, Int.cast_natCast] at this
    rw [this]
    unfold fac
    push_cast
    congr 1
    exact prod_congr rfl fun x _ => by rw [dt]
  have total : Fintype.card (Tup (cells π) (cells ψ)) = (∏ x, (cells π (B.cV x)).card.factorial) *
      ∏ c, if c ∈ L.all then 1 else Fintype.card (Forth π ψ c) := by
    rw [Fintype.card_pi]
    have e : ∀ c, Fintype.card (Forth π ψ c) = (if c ∈ L.all then (cells π c).card.factorial else 1) * if c ∈ L.all then 1 else Fintype.card (Forth π ψ c) := by
      intro c; split_ifs
      · rw [mul_one, card_forth hc]
      · rw [one_mul]
    rw [prod_congr rfl fun c _ => e c, prod_mul_distrib]
    congr 1
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, ← B.image_cV, prod_image fun x _ y _ h => B.cV_inj h]
  have q0 : ((∏ c, if c ∈ L.all then 1 else Fintype.card (Forth π ψ c) : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, prod_ne_zero_iff]
    intro c _
    split_ifs
    · exact one_ne_zero
    · rw [card_forth hc]; exact Nat.factorial_ne_zero _
  unfold cellP
  rw [total, card_ham B hc, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ q0, best']
  have f : ∀ x, ((cells π (B.cV x)).card.factorial : ℝ) = (cells π (B.cV x)).card * (((cells π (B.cV x)).card - 1).factorial : ℝ) := by
    intro x
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (pos x).ne']
  push_cast
  rw [prod_congr rfl fun x _ => f x, prod_mul_distrib]
  have p1 : ∏ x, (((cells π (B.cV x)).card - 1).factorial : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun x _ => by exact_mod_cast Nat.factorial_ne_zero _
  exact mul_div_mul_right _ _ p1

end Line

end

end HamBip.Dec
