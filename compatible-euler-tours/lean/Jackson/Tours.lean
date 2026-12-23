module

public import Jackson.Statement
public import Jackson.Game

/-! # From the game to Euler tours -/

@[expose] public section

namespace Jackson
open Function CompatibleTours CompatibleTours.Ends Finset

variable {V E : Type}

/-- The other end of an edge. -/
def flip (x : E × Bool) : E × Bool := (x.1, !x.2)

lemma flip_inv : Involutive (flip : E × Bool → E × Bool) := fun x => by simp [flip]
lemma flip_ne (x : E × Bool) : flip x ≠ x := fun h => by
  have := congrArg Prod.snd h
  simp [flip] at this

section Dihedral
variable {D : Type*} {f T : D → D}

lemma dihedral_aux (hf : Involutive f) (hT : Involutive T) (nf : ∀ x, f x ≠ x) (nT : ∀ x, T x ≠ x) (m : ℕ) :
    ∀ h, f h ≠ (f ∘ T)^[m] h := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h e
    match m with
    | 0 => exact nf h e
    | 1 => exact nT h (hf.injective e).symm
    | m + 2 =>
      refine ih m (by omega) ((f ∘ T) h) ?_
      have h1 : (f ∘ T)^[m + 2] h = (f ∘ T) ((f ∘ T)^[m] ((f ∘ T) h)) := by
        rw [iterate_succ_apply (f ∘ T) (m + 1) h, iterate_succ_apply' (f ∘ T) m]
      rw [h1] at e
      have e' := hf.injective e
      change f (f (T h)) = _
      rw [hf]
      exact (congrArg T e').trans (hT _)

lemma dihedral (hf : Involutive f) (hT : Involutive T) (nf : ∀ x, f x ≠ x) (nT : ∀ x, T x ≠ x) (i : ℕ) :
    ∀ j h, f ((f ∘ T)^[i] h) ≠ (f ∘ T)^[j] h := by
  induction i with
  | zero => exact fun j h => dihedral_aux hf hT nf nT j h
  | succ i ih =>
    intro j h e
    refine ih (j + 1) h ?_
    rw [iterate_succ_apply'] at e ⊢
    rw [← e]; simp [hf _, hT _]

end Dihedral

/-- A transition system that forms one closed walk is an Euler tour. -/
theorem exists_tour [Fintype E] (G : Ends V E) (T : E × Bool → E × Bool) (vT : ∀ z, G.at_ (T z) = G.at_ z)
    (hT : Solves flip T) (h0 : E × Bool) :
    ∃ t : G.Tour, (∀ i, T (t.edge i, t.out i) = (t.edge (i + 1), !t.out (i + 1))) ∧
      ∀ i, ∃ m, (t.edge i, t.out i) = (flip ∘ T)^[m] h0 := by
  classical
  have nT : ∀ x, T x ≠ x := fun x h => flip_ne x ((hT.supp x).1 h)
  set φ := (flip : E × Bool → E × Bool) ∘ T with hφ
  have injφ : Injective φ := flip_inv.injective.comp hT.inv.injective
  have hper : h0 ∈ periodicPts φ := injφ.mem_periodicPts h0
  set p := minimalPeriod φ h0 with hp
  have ppos : 0 < p := minimalPeriod_pos_of_mem_periodicPts hper
  have dih := dihedral (flip_inv (E := E)) hT.inv flip_ne nT
  have fT : ∀ x, flip (φ x) = T x := fun x => flip_inv _
  let g : Fin p → E := fun i => (φ^[i] h0).1
  have ginj : Injective g := fun i j hij => by
    rcases Bool.eq_or_eq_not (φ^[i] h0).2 (φ^[j] h0).2 with h | h
    · have := (iterate_injOn_Iio_minimalPeriod (f := φ) (x := h0)) i.2 j.2 (Prod.ext hij h)
      exact Fin.ext this
    · exact absurd (show flip (φ^[j] h0) = φ^[i] h0 from Prod.ext hij.symm h.symm) (dih j i h0)
  have gsurj : Surjective g := fun e => by
    have hl := hT.conn h0 (e, true) (flip_ne _) (flip_ne _) {x | ∃ i, x = φ^[i] h0 ∨ x = flip (φ^[i] h0)}
      (by
        rintro z ⟨i, h | h⟩
        · exact ⟨i, Or.inr (by rw [h])⟩
        · exact ⟨i, Or.inl (by rw [h, flip_inv])⟩)
      (by
        rintro z ⟨i, h | h⟩
        · exact ⟨i + 1, Or.inr (by rw [iterate_succ_apply', fT, h])⟩
        · have key : ∀ w, T (flip (φ w)) = w := fun w => by rw [fT, hT.inv]
          cases i with
          | succ i => exact ⟨i, Or.inl (by rw [h, iterate_succ_apply', key])⟩
          | zero =>
            refine ⟨p - 1, Or.inl ?_⟩
            have : φ^[p] h0 = h0 := iterate_minimalPeriod
            rw [h, iterate_zero, id, ← key (φ^[p - 1] h0), ← iterate_succ_apply' φ, Nat.succ_eq_add_one,
              Nat.sub_add_cancel ppos, this])
      ⟨0, Or.inl rfl⟩
    obtain ⟨i, h⟩ := hl
    refine ⟨⟨i % p, Nat.mod_lt _ ppos⟩, ?_⟩
    simp only [g, hp, iterate_mod_minimalPeriod_eq]
    rcases h with h | h
    · rw [← h]
    · have := congrArg Prod.fst h; exact this.symm
  have hcard : Fintype.card E = p := by
    rw [← Fintype.card_of_bijective ⟨ginj, gsurj⟩, Fintype.card_fin]
  have hne : NeZero (Fintype.card E) := ⟨by rw [hcard]; exact ppos.ne'⟩
  let x : ZMod (Fintype.card E) → E × Bool := fun i => φ^[i.val] h0
  have xs : ∀ i, x (i + 1) = φ (x i) := fun i => by
    have h2 : (i + 1).val = (i.val + 1) % p := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, ← hcard]
    simp only [x]
    rw [← iterate_succ_apply' φ, h2, hp, iterate_mod_minimalPeriod_eq]
  have nx : ∀ i, T (x i) = ((x (i + 1)).1, !(x (i + 1)).2) := fun i => by rw [xs, ← fT (x i)]; rfl
  refine ⟨⟨fun i => (x i).1, fun i => (x i).2, ⟨fun i j hij => ?_, fun e => ?_⟩, fun i => ?_⟩, nx, fun i => ⟨i.val, rfl⟩⟩
  · have hi : i.val < p := hcard ▸ ZMod.val_lt i
    have hj : j.val < p := hcard ▸ ZMod.val_lt j
    have := @ginj ⟨_, hi⟩ ⟨_, hj⟩ hij
    exact ZMod.val_injective _ (congrArg Fin.val this)
  · obtain ⟨i, hi⟩ := gsurj e
    refine ⟨(i : ℕ), ?_⟩
    simp only [x]
    rw [ZMod.val_natCast_of_lt (by rw [hcard]; exact i.2)]; exact hi
  · change G.at_ (x i) = G.at_ ((x (i + 1)).1, !(x (i + 1)).2)
    rw [← nx, vT]

lemma pairing (α : Type*) [Fintype α] (h : Even (Fintype.card α)) : ∃ t : α → α, Involutive t ∧ ∀ x, t x ≠ x := by
  obtain ⟨n, hn⟩ := h
  have e : α ≃ Fin n × Bool := Fintype.equivOfCardEq (by simp; omega)
  exact ⟨fun x => e.symm ((e x).1, !(e x).2), fun x => by simp, fun x h => by
    have := congrArg (fun y => (e y).2) h
    simp at this⟩

lemma pairing_bip (α : Type*) [Fintype α] [DecidableEq α] (s : α → Bool)
    (h : (univ.filter fun x => s x = true).card = (univ.filter fun x => s x = false).card) :
    ∃ t : α → α, Involutive t ∧ ∀ x, s x ≠ s (t x) := by
  have e : {x // s x = true} ≃ {x // s x = false} := Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h)
  let t : α → α := fun x => if h : s x = true then e ⟨x, h⟩ else e.symm ⟨x, by simpa using h⟩
  have t1 : ∀ x (h : s x = true), t x = e ⟨x, h⟩ := fun x h => by simp [t, h]
  have t2 : ∀ x (h : s x = false), t x = e.symm ⟨x, h⟩ := fun x h => by simp [t, h]
  refine ⟨t, fun x => ?_, fun x => ?_⟩
  · cases h : s x
    · rw [t2 x h, t1 _ (e.symm ⟨x, h⟩).2]; simp
    · rw [t1 x h, t2 _ (e ⟨x, h⟩).2]; simp
  · cases h : s x
    · rw [t2 x h, (e.symm ⟨x, h⟩).2]; simp
    · rw [t1 x h, (e ⟨x, h⟩).2]; simp

lemma fiber_inv {D U : Type*} (v : D → U) (R : D → D → Prop)
    (h : ∀ u, ∃ t : Pts v u → Pts v u, Involutive t ∧ ∀ x : Pts v u, R x (t x)) :
    ∃ T : D → D, Involutive T ∧ (∀ z, v (T z) = v z) ∧ ∀ z, R z (T z) := by
  choose t h1 h2 using h
  have vT : ∀ z, v (t (v z) ⟨z, rfl⟩) = v z := fun z => (t (v z) ⟨z, rfl⟩).2
  have key : ∀ u (x : Pts v u), (t (v x) ⟨x, rfl⟩ : D) = t u x := by rintro _ ⟨x, rfl⟩; rfl
  refine ⟨fun z => t (v z) ⟨z, rfl⟩, fun z => ?_, vT, fun z => h2 _ ⟨z, rfl⟩⟩
  change ((t (v (t (v z) ⟨z, rfl⟩ : D)) ⟨_, rfl⟩ : D)) = z
  rw [key (v z) (t (v z) ⟨z, rfl⟩), h1]

lemma conn_ends (G : Ends V E) (hG : G.Connected) (W : Set V)
    (h : ∀ z : E × Bool, G.at_ z ∈ W → G.at_ (flip z) ∈ W) (x y : E × Bool) (hx : G.at_ x ∈ W) : G.at_ y ∈ W := by
  have key : ∀ w, Relation.ReflTransGen
      (fun x y => ∃ e, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)) (G.at_ x) w → w ∈ W := by
   intro w hw
   induction hw with
   | refl => exact hx
   | tail _ e ih =>
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
    · exact h (e, false) ih
    · exact h (e, true) ih
  exact key _ (hG.2 _ _)

lemma edge_exists [Fintype E] [DecidableEq V] {G : Ends V E} (hG : G.Connected) {δ : ℕ} (h0 : 0 < δ)
    (h : ∀ v, δ ≤ G.degree v) : Nonempty (E × Bool) := by
  obtain ⟨v⟩ := hG.1
  obtain ⟨x, -⟩ := card_pos.1 (lt_of_lt_of_le h0 (h v))
  exact ⟨x⟩

section Main
variable [Fintype V] [DecidableEq V] [Fintype E]

theorem online_step (G : Ends V E) (hG : G.Connected) (hE : ∀ v, Even (G.degree v)) (hne : Nonempty (E × Bool)) (b k : ℕ) :
    ∀ (used : Set (Sym2 (E × Bool))) (H : ∀ u, SimpleGraph (Pts G.at_ u)),
      (∀ u x y, (H u).Adj x y → s((x : E × Bool), (y : E × Bool)) ∉ used) → (∀ u, Win ⊤ b k (H u)) →
      G.Online b k used := by
  classical
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro used H hu hw L hL
    obtain ⟨T₀, i0, v0, n0⟩ := fiber_inv G.at_ (fun x y => x ≠ y) (fun u => by
      obtain ⟨t, a, b⟩ := pairing (Pts G.at_ u) (by
        have := hE u; rwa [Ends.degree, ← Fintype.card_subtype] at this)
      exact ⟨t, a, fun x h => b x (Subtype.ext h).symm⟩)
    have ct : ∀ u, (⊤ : SimpleGraph (E × Bool)).comap (Subtype.val : Pts G.at_ u → _) = ⊤ := fun u => by
      ext x y; simp [Subtype.ext_iff]
    let Z : ∀ u, SimpleGraph (Pts G.at_ u) := fun u =>
      { Adj := fun x y => x ≠ y ∧ s((x : E × Bool), (y : E × Bool)) ∈ L
        symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun x h => h.1 rfl⟩ }
    obtain ⟨T, vT, sT, h1, h2⟩ := round isBoard_top G.at_ flip T₀ flip_inv (fun z => (flip_ne z).symm) i0 n0 v0
      (conn_ends G hG) H (fun u x y h => fun e => h.ne (Subtype.ext e)) (fun u => by rw [ct]; exact hw u) Z
      (fun u x => by
        refine le_trans ?_ (hL x)
        refine Set.encard_le_encard_of_injOn (f := fun y => s((x : E × Bool), (y : E × Bool))) (fun y hy => ⟨hy.2, by simp⟩) ?_
        intro y _ y' _ h
        exact Subtype.ext (Sym2.congr_right.1 h))
    obtain ⟨t, t1, -⟩ := exists_tour G T vT sT hne.some
    have tr : ∀ q ∈ t.transitions, ∃ z, q = s(z, T z) := by
      rintro _ ⟨i, rfl⟩; exact ⟨_, by rw [t1]⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro q hq
      obtain ⟨z, rfl⟩ := tr q hq
      exact hu _ _ _ (h1 z).1
    · rw [Set.disjoint_left]; intro q hq hqL
      obtain ⟨z, rfl⟩ := tr q hq
      exact (h1 z).2 ⟨(h1 z).1.ne, hqL⟩
    · choose P hP hW using h2
      refine ih _ (fun u => remove (H u) (P u)) (fun u x y h => ?_) (fun u => by have := hW u; rwa [ct] at this)
      rintro (h' | h')
      · exact hu u x y h.1 h'
      · obtain ⟨z, hz⟩ := tr _ h'
        rcases Sym2.eq_iff.1 hz with ⟨a, b⟩ | ⟨a, b⟩
        · exact h.2.1 (Subtype.ext (by rw [hP, b, a]))
        · exact h.2.2 (Subtype.ext (by rw [hP, a, b]))

omit [Fintype V] in
lemma out_card (G : Ends V E) (u : V) :
    (univ.filter fun x : Pts G.at_ u => x.1.2 = false).card = G.outDegree u := by
  classical
  refine card_bij (fun x _ => x.1.1) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun e he => ?_)
  · have := x.2; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simpa [Ends.at_, hx] using this
  · simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Subtype.ext (Prod.ext h (hx.trans hy.symm))
  · exact ⟨⟨(e, false), by simpa [Ends.at_] using he⟩, by simp, rfl⟩

omit [Fintype V] in
lemma in_card (G : Ends V E) (u : V) :
    (univ.filter fun x : Pts G.at_ u => x.1.2 = true).card = G.inDegree u := by
  classical
  refine card_bij (fun x _ => x.1.1) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun e he => ?_)
  · have := x.2; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simpa [Ends.at_, hx] using this
  · simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Subtype.ext (Prod.ext h (hx.trans hy.symm))
  · exact ⟨⟨(e, true), by simpa [Ends.at_] using he⟩, by simp, rfl⟩

theorem dionline_step (G : Ends V E) (hG : G.Connected) (hE : ∀ v, G.inDegree v = G.outDegree v) (hne : Nonempty E)
    (b k : ℕ) :
    ∀ (used : Set (E × E)) (H : ∀ u, SimpleGraph (Pts G.at_ u)),
      (∀ u x y, (H u).Adj x y → (x : E × Bool).2 ≠ (y : E × Bool).2) →
      (∀ u x y, (H u).Adj x y → (x : E × Bool).2 = true → ((x : E × Bool).1, (y : E × Bool).1) ∉ used) →
      (∀ u, Win (bip fun x : Pts G.at_ u => x.1.2) b k (H u)) → G.DiOnline b k used := by
  classical
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro used H hb hu hw L hL
    obtain ⟨T₀, i0, v0, n0⟩ := fiber_inv G.at_ (fun x y => x.2 ≠ y.2) (fun u =>
      pairing_bip (Pts G.at_ u) (fun x => x.1.2) (by rw [out_card, in_card, hE]))
    let K : SimpleGraph (E × Bool) := bip Prod.snd
    let Z : ∀ u, SimpleGraph (Pts G.at_ u) := fun u =>
      { Adj := fun x y => x.1.2 ≠ y.1.2 ∧ ((x.1.2 = true ∧ (x.1.1, y.1.1) ∈ L) ∨ (y.1.2 = true ∧ (y.1.1, x.1.1) ∈ L))
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h => h.1 rfl⟩ }
    obtain ⟨T, vT, sT, h1, h2⟩ := round (K := K) (isBoard_bip _) G.at_ flip T₀ flip_inv
      (fun z => by simp [K, bip, flip]) i0 n0 v0 (conn_ends G hG) H hb hw Z
      (fun u x => by
        cases hx : x.1.2
        · refine le_trans ?_ (hL x.1.1).2
          refine Set.encard_le_encard_of_injOn (f := fun y => (y.1.1, x.1.1)) (fun y hy => ?_) ?_
          · rcases hy.2 with h | h
            · rw [hx] at h; exact absurd h.1 (by simp)
            · exact ⟨h.2, rfl⟩
          · intro y hy y' hy' h
            have a := hy.1; have a' := hy'.1
            rw [hx] at a a'
            exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h).1 (by revert a a'; cases y.1.2 <;> cases y'.1.2 <;> simp))
        · refine le_trans ?_ (hL x.1.1).1
          refine Set.encard_le_encard_of_injOn (f := fun y => (x.1.1, y.1.1)) (fun y hy => ?_) ?_
          · rcases hy.2 with h | h
            · exact ⟨h.2, rfl⟩
            · have := hy.1; rw [hx, h.1] at this; exact absurd rfl this
          · intro y hy y' hy' h
            have a := hy.1; have a' := hy'.1
            rw [hx] at a a'
            exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h).2 (by revert a a'; cases y.1.2 <;> cases y'.1.2 <;> simp)))
    have cross : ∀ z, z.2 ≠ (T z).2 := fun z => hb _ _ _ (h1 z).1
    obtain ⟨t, t1, t2⟩ := exists_tour G T vT sT (hne.some, true)
    have hout : ∀ i, t.out i = true := fun i => by
      obtain ⟨m, hm⟩ := t2 i
      have : ∀ m, ((flip ∘ T)^[m] (hne.some, true)).2 = true := fun m => by
        induction m with
        | zero => rfl
        | succ m im =>
          rw [iterate_succ_apply']
          have := cross ((flip ∘ T)^[m] (hne.some, true))
          rw [im] at this
          simp only [comp_apply, flip]
          revert this; cases (T ((flip ∘ T)^[m] (hne.some, true))).2 <;> simp
      rw [← this m, ← hm]
    let t' : G.DiTour := ⟨t.edge, t.bij, fun i => by
      have := t.next i; simpa [Ends.at_, hout] using this⟩
    have tr : ∀ q ∈ t'.transitions, ∃ e, q = (e, (T (e, true)).1) ∧ (T (e, true)).2 = false := by
      rintro _ ⟨i, rfl⟩
      have := t1 i; rw [hout, hout] at this
      exact ⟨t.edge i, by rw [this], by rw [this]; rfl⟩
    refine ⟨t', ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro q hq
      obtain ⟨e, rfl, -⟩ := tr q hq
      exact hu _ _ _ (h1 (e, true)).1 rfl
    · rw [Set.disjoint_left]; intro q hq hqL
      obtain ⟨e, rfl, -⟩ := tr q hq
      exact (h1 (e, true)).2 ⟨cross _, Or.inl ⟨rfl, hqL⟩⟩
    · choose P hP hW using h2
      refine ih _ (fun u => remove (H u) (P u)) (fun u x y h => hb u x y h.1) (fun u x y h hx => ?_) hW
      rintro (h' | h')
      · exact hu u x y h.1 hx h'
      · obtain ⟨e, he, hf⟩ := tr _ h'
        have h3 : x.1 = (e, true) := Prod.ext (Prod.ext_iff.1 he).1 hx
        refine h.2.1 (Subtype.ext ?_)
        rw [hP, h3]
        refine Prod.ext (Prod.ext_iff.1 he).2.symm ?_
        have := hb u x y h.1
        rw [hx] at this
        rw [hf]; revert this; cases y.1.2 <;> simp

end Main

/-- What has to be proved about the ordinary game. -/
def OrdinaryGame : Prop := ∀ b : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V], Even (Fintype.card V) →
  Win (⊤ : SimpleGraph V) b (Fintype.card V - C) ⊤

/-- What has to be proved about the bipartite game. -/
def BipartiteGame : Prop := ∀ b : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V] (s : V → Bool) (N : ℕ),
  (univ.filter fun x => s x = true).card = N → (univ.filter fun x => s x = false).card = N →
  Win (bip s) b (N - C) (bip s)

theorem undirectedOnline_of_game (h : OrdinaryGame) : UndirectedOnline := fun b => by
  classical
  obtain ⟨C, hC⟩ := h b
  refine ⟨C, fun V E _ _ _ G hG hE δ hδ => ?_⟩
  rcases Nat.eq_zero_or_pos (δ - C) with h0 | h0
  · rw [h0]; trivial
  refine online_step G hG hE (edge_exists hG (by omega) hδ) b _ ∅ (fun u => ⊤) (by simp) (fun u => ?_)
  have hd : Fintype.card (Pts G.at_ u) = G.degree u := by rw [Ends.degree, ← Fintype.card_subtype]
  exact (hC _ (by rw [hd]; exact hE u)).mono (by rw [hd]; have := hδ u; omega)

theorem directedOnline_of_game (h : BipartiteGame) : DirectedOnline := fun b => by
  classical
  obtain ⟨C, hC⟩ := h b
  refine ⟨C, fun V E _ _ _ G hG hE δ hδ => ?_⟩
  rcases Nat.eq_zero_or_pos (δ - C) with h0 | h0
  · rw [h0]; trivial
  have hne : Nonempty E := by
    obtain ⟨v⟩ := hG.1
    obtain ⟨x, -⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (hδ v))
    exact ⟨x⟩
  refine dionline_step G hG hE hne b _ ∅ (fun u => bip fun x => x.1.2) (fun u x y h => h) (by simp) (fun u => ?_)
  exact (hC _ _ (G.outDegree u) (by rw [in_card, hE]) (out_card G u)).mono (by have := hδ u; omega)

theorem undirected_of_online (h : UndirectedOnline) : UndirectedTheorem := by
  obtain ⟨C, hC⟩ := h 0
  refine ⟨C, fun V E _ _ _ G hG hE δ hδ => ?_⟩
  have key : ∀ k used, G.Online 0 k used → ∃ T : Fin k → G.Tour, (∀ i, Disjoint (T i).transitions used) ∧
      ∀ i j, i ≠ j → (T i).Compatible (T j) := by
    intro k
    induction k with
    | zero => exact fun _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro used ho
      obtain ⟨t, t1, -, t3⟩ := ho ∅ (fun x => by simp)
      obtain ⟨T, a, c⟩ := ih _ t3
      refine ⟨Fin.cons t T, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases t1 (fun i => ?_) i
        exact (a i).mono_right Set.subset_union_left
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact ((a j).mono_right Set.subset_union_right).symm
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (a i).mono_right Set.subset_union_right
          | succ j => exact c i j fun e => hij (e ▸ rfl)
  obtain ⟨T, -, h⟩ := key _ _ (hC V E G hG hE δ hδ)
  exact ⟨T, h⟩

theorem directed_of_online (h : DirectedOnline) : DirectedTheorem := by
  obtain ⟨C, hC⟩ := h 0
  refine ⟨C, fun V E _ _ _ G hG hE δ hδ => ?_⟩
  have key : ∀ k used, G.DiOnline 0 k used → ∃ T : Fin k → G.DiTour, (∀ i, Disjoint (T i).transitions used) ∧
      ∀ i j, i ≠ j → (T i).Compatible (T j) := by
    intro k
    induction k with
    | zero => exact fun _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro used ho
      obtain ⟨t, t1, -, t3⟩ := ho ∅ (fun x => by simp)
      obtain ⟨T, a, c⟩ := ih _ t3
      refine ⟨Fin.cons t T, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases t1 (fun i => ?_) i
        exact (a i).mono_right Set.subset_union_left
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact ((a j).mono_right Set.subset_union_right).symm
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (a i).mono_right Set.subset_union_right
          | succ j => exact c i j fun e => hij (e ▸ rfl)
  obtain ⟨T, -, h⟩ := key _ _ (hC V E G hG hE δ hδ)
  exact ⟨T, h⟩

end Jackson
