module

public import Decomp.Net.Connect
public import Decomp.Net.Rest

@[expose] public section

/-!
# The network at one scale

`network_at`: under all the hypotheses `Setup`, the three matchings exist, with the free sectors. First all the transitions except the junctions, then
the junctions, which use the packets defined by the other ones.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The phase of an offset. -/
def fo (o : ℕ) : Fin 6 := Fin.ofNat 6 (o / 314)

lemma fo_val {o : ℕ} (ho : o < 1883) : (fo o : ℕ) = o / 314 := by
  simp only [fo, Fin.ofNat]; exact Nat.mod_eq_of_lt (by omega)

lemma junc_iff {o : ℕ} (ho : o < 1883) : Junc (fo o) (o % 314) ↔ o = 941 := by
  unfold Junc; rw [fo_val ho]; omega

/-- The window and the offset are determined by the stage. -/
lemma off_uniq {j j' : Fin L.r} {o o' : ℕ} (ho : o < 1884) (ho' : o' < 1884) (h : L.wa j + o = L.wa j' + o') : j = j' ∧ o = o' := by
  have e1 : j = j' := by
    by_contra c
    rcases L.wa_disj _ _ c with h | h <;> omega
  subst e1
  exact ⟨rfl, by omega⟩

/-- The matchings of all the transitions. -/
def Fam (G : SimpleGraph V) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (l : Fin T) (Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop) (A : Set ℕ) : Prop :=
  ∀ j, ∀ o < 1883, o ∈ A → Trans G cell copies l (fo o) (o % 314) (L.wa j + o) (Ef j o)

open Classical in
/-- The next vertex. -/
def nxt (cell : V → L.Cell) (Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop) (c : Fin 3) (v : V) : V :=
  if h : ∃ w, ∃ j, ∃ o < 1883, sg' cell v = L.wa j + o ∧ Ef j o c v w then h.choose else v

lemma nxt_spec {l : Fin T} {Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop} {A : Set ℕ} (h : Fam G cell copies l Ef A) (c : Fin 3) {j : Fin L.r} {o : ℕ} (ho : o < 1883) (hA : o ∈ A)
    {v : V} (hv : sg' cell v = L.wa j + o) : Ef j o c v (nxt cell Ef c v) := by
  obtain ⟨w, hw⟩ := (h j o ho hA).tot c v hv
  have ex : ∃ w, ∃ j, ∃ o < 1883, sg' cell v = L.wa j + o ∧ Ef j o c v w := ⟨w, j, o, ho, hv, hw⟩
  unfold nxt
  rw [dif_pos ex]
  obtain ⟨j', o', ho', h1, h2⟩ := ex.choose_spec
  obtain ⟨rfl, rfl⟩ := off_uniq (by omega) (by omega) (hv.symm.trans h1)
  exact h2

/-- Between two offsets, the principal matchings give a run. -/
lemma nxt_run {l : Fin T} {Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop} {A : Set ℕ} (h : Fam G cell copies l Ef A) (j : Fin L.r) {o₁ o₂ : ℕ} (h2 : o₂ ≤ 1883)
    (hA : ∀ o, o₁ ≤ o → o < o₂ → o ∈ A) : Run cell j (nxt cell Ef 1) o₁ o₂ := by
  refine ⟨h2, fun v a1 a2 => ?_, fun v v' a1 a2 a3 e => ?_⟩
  · obtain ⟨o, ho⟩ : ∃ o, sg' cell v = L.wa j + o := ⟨sg' cell v - L.wa j, by omega⟩
    have hoA := hA o (by omega) (by omega)
    rw [((h j o (by omega) hoA).stage 1 v _ (nxt_spec h 1 (by omega) hoA ho)).2, ho]
  · obtain ⟨o, ho⟩ : ∃ o, sg' cell v = L.wa j + o := ⟨sg' cell v - L.wa j, by omega⟩
    have hoA := hA o (by omega) (by omega)
    have k1 := nxt_spec h 1 (by omega) hoA ho
    have k2 := nxt_spec h 1 (by omega) hoA (a3.trans ho)
    rw [← e] at k2
    exact (h j o (by omega) hoA).inj 1 v v' _ k1 k2

lemma nxt_cls {l : Fin T} {Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop} {A : Set ℕ} (h : Fam G cell copies l Ef A) (j : Fin L.r) {o₁ o₂ : ℕ} (h2 : o₂ ≤ 1883)
    (hA : ∀ o, o₁ ≤ o → o < o₂ → o ∈ A ∧ o ≠ 941) (v : V) (a1 : L.wa j + o₁ ≤ sg' cell v) (a2 : sg' cell v < L.wa j + o₂) :
    (cell (nxt cell Ef 1 v)).2 = (cell v).2 := by
  obtain ⟨o, ho⟩ : ∃ o, sg' cell v = L.wa j + o := ⟨sg' cell v - L.wa j, by omega⟩
  obtain ⟨hoA, hj⟩ := hA o (by omega) (by omega)
  exact (h j o (by omega) hoA).cls v _ (nxt_spec h 1 (by omega) hoA ho) (by rw [junc_iff (by omega)]; exact hj)

/-- The property of the linked request depends only on the runs of the two passes. -/
lemma linked_congr (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies) {j : Fin L.r} {P P' : V → V} (h : Run cell j P 0 941) (h' : Run cell j P 942 1883)
    (e1 : ∀ v, L.wa j + 0 ≤ sg' cell v → sg' cell v < L.wa j + 941 → P' v = P v) (e2 : ∀ v, L.wa j + 942 ≤ sg' cell v → sg' cell v < L.wa j + 1883 → P' v = P v)
    {l : Fin T} {e : ZMod 3} {A : V → V → Prop} (hA : Linked cell copies P l j e A) : Linked cell copies P' l j e A := by
  refine fun x y => (hA x y).mono fun x y hxy => ?_
  obtain ⟨p, q, rfl, rfl, w, v, v', h1, ⟨h2, h3⟩, h4⟩ := hxy
  have i3 := p.1.1.2.2
  have q3 := q.1.1.2.2
  refine ⟨p, q, rfl, rfl, w, v, v', ?_, ⟨h2, ?_⟩, h4⟩
  · unfold OnA at h1 ⊢
    rw [h1]
    exact (h.it_congr e1 (o := 314 * p.1.1.2) (Nat.zero_le _) (by omega) (by rw [(pk_cell E p w).1]; simp)).symm
  · rw [← h3]
    exact h'.it_congr e2 le_rfl (by omega) h2

/-- **The network at one scale.** -/
theorem network_at (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies) (hC : 8340 ≤ Cₑ) (hCm : Cₑ + 3 * (3 ^ T * 30 + 3) * inc T C₁ ≤ Cm) (l : Fin T) :
    ∃ mt : Fin 3 → V → V, Network G cell copies l mt ∧ FreeSectors cell mt sd i₀ j₀ a β D F nn n d M G I J := by
  classical
  have Cm0 : 0 ≤ Cm := by have := inc_pos T C₁; exact le_trans (by positivity) hCm
  have num : ∀ o < 1883, 314 * (fo o : ℕ) + o % 314 = o ∧ o % 314 ≤ 313 := fun o ho => by rw [fo_val ho]; omega
  -- all the transitions except the junctions
  have exA : ∀ (j : Fin L.r) (o : ℕ), ∃ Ec : Fin 3 → V → V → Prop, o < 1883 → o ∈ ({941}ᶜ : Set ℕ) →
      Trans G cell copies l (fo o) (o % 314) (L.wa j + o) Ec ∧ St G I J d M L.u (L.wa j + o) Cm fun v w => ∃ c, Ec c v w := by
    intro j o
    by_cases ho : o < 1883
    · by_cases h9 : o = 941
      · exact ⟨fun _ _ _ => False, fun _ h => absurd h9 h⟩
      · have hK := L.wa_end j
        obtain ⟨Ec, h1, -, h2⟩ := transition E hC hCm l (f := fo o) (r := o % 314) (num o ho).2 (by rw [(num o ho).1]; exact ho) (j := j) (s := L.wa j + o) (by rw [(num o ho).1])
          (by omega) (by omega) (LP := fun _ _ => True) fun hj => absurd ((junc_iff ho).1 hj) h9
        exact ⟨Ec, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ _ => False, fun h => absurd h ho⟩
  choose EA hEA using exA
  have famA : Fam G cell copies l EA {941}ᶜ := fun j o ho h => (hEA j o ho h).1
  set P' := nxt cell EA 1 with hP'
  have r1 : ∀ j, Run cell j P' 0 941 := fun j => nxt_run famA j (by norm_num) fun o _ h => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega
  have r2 : ∀ j, Run cell j P' 942 1883 := fun j => nxt_run famA j le_rfl fun o h _ => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega
  -- the junctions
  have exB : ∀ j : Fin L.r, ∃ Ec : Fin 3 → V → V → Prop, Trans G cell copies l (fo 941) (941 % 314) (L.wa j + 941) Ec ∧
      (∀ e, ∃ A, Linked cell copies P' l j e A ∧ ∀ v w, A v w → Ec 1 v w) ∧ St G I J d M L.u (L.wa j + 941) Cm fun v w => ∃ c, Ec c v w := by
    intro j
    have hK := L.wa_end j
    have hj := (junc_iff (o := 941) (by norm_num)).2 rfl
    obtain ⟨Ec, h1, h2, h3⟩ := transition E hC hCm l (f := fo 941) (r := 941 % 314) (num 941 (by norm_num)).2 (by rw [(num 941 (by norm_num)).1]; norm_num) (j := j) (s := L.wa j + 941)
      (by rw [(num 941 (by norm_num)).1]) (by omega) (by omega) (LP := fun e A => Linked cell copies P' l j e A) fun _ e C R C0 hC' hR =>
        linked_request E (r1 j) (nxt_cls famA j (by norm_num) fun o _ h => ⟨by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega, by omega⟩) (r2 j)
          (nxt_cls famA j le_rfl fun o h _ => ⟨by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega, by omega⟩) l e _ _ C0 hC' hR
    exact ⟨Ec, h1, h2 hj, h3⟩
  choose EB hB1 hB2 hB3 using exB
  let Ef : Fin L.r → ℕ → Fin 3 → V → V → Prop := fun j o => if o = 941 then EB j else EA j o
  have ef1 : ∀ j, Ef j 941 = EB j := fun j => if_pos rfl
  have ef2 : ∀ j o, o ≠ 941 → Ef j o = EA j o := fun j o h => if_neg h
  have fam : Fam G cell copies l Ef Set.univ := fun j o ho _ => by
    by_cases h : o = 941
    · subst h; rw [ef1]; exact hB1 j
    · rw [ef2 j o h]; exact famA j o ho h
  have state : ∀ j, ∀ o < 1883, St G I J d M L.u (L.wa j + o) Cm fun v w => ∃ c, Ef j o c v w := fun j o ho => by
    by_cases h : o = 941
    · subst h; rw [ef1]; exact hB3 j
    · rw [ef2 j o h]; exact (hEA j o ho h).2
  set mt := nxt cell Ef with hmt
  have spec : ∀ c {j : Fin L.r} {o : ℕ}, o < 1883 → ∀ {v}, sg' cell v = L.wa j + o → Ef j o c v (mt c v) := fun c {j o} ho {v} hv => nxt_spec fam c ho (Set.mem_univ _) hv
  have offs : ∀ {j : Fin L.r} {v : V}, InW cell j v → ∃ o < 1883, sg' cell v = L.wa j + o := fun {j v} h => ⟨sg' cell v - L.wa j, by have := h.1; have := h.2; omega, by have := h.1; omega⟩
  have agree : ∀ j v, L.wa j ≤ sg' cell v → sg' cell v < L.wa j + 1883 → sg' cell v ≠ L.wa j + 941 → mt 1 v = P' v := by
    intro j v a1 a2 a3
    obtain ⟨o, ho, hv⟩ := offs ⟨a1, a2⟩
    have h9 : o ≠ 941 := by omega
    have k1 := spec 1 ho hv
    rw [ef2 j o h9] at k1
    exact (famA j o ho h9).func 1 v _ _ k1 (nxt_spec famA 1 ho h9 hv)
  refine ⟨mt, ⟨fun j v hv c => ?_, fun j v v' hv hv' c e => ?_, fun j v hv c => ?_, fun j v hv c c' e => ?_, fun τ φ hφ t ht c w => ?_, fun j v hv c => ?_,
    fun j v hv c hc => ?_, fun j v v' h => ?_⟩, ?_⟩
  · obtain ⟨o, ho, hv⟩ := offs hv
    rw [((fam j o ho trivial).stage c v _ (spec c ho hv)).2, hv]
  · obtain ⟨o, ho, h1⟩ := offs hv
    obtain ⟨o', ho', h1'⟩ := offs hv'
    have k1 := spec c ho h1
    have k2 := spec c ho' h1'
    have s1 := ((fam j o ho trivial).stage c v _ k1).2
    have s2 := ((fam j o' ho' trivial).stage c v' _ k2).2
    rw [← e, s1] at s2
    obtain rfl : o = o' := by omega
    rw [← e] at k2
    exact (fam j o ho trivial).inj c v v' _ k1 k2
  · obtain ⟨o, ho, hv⟩ := offs hv
    exact (fam j o ho trivial).adj c v _ (spec c ho hv)
  · obtain ⟨o, ho, hv⟩ := offs hv
    have k2 := spec c' ho hv
    simp only at e
    rw [← e] at k2
    exact (fam j o ho trivial).disj c c' v _ (spec c ho hv) k2
  · have h1 := (cp_stage E hφ c ht.le w).1
    have f6 := τ.2.1.2
    rw [add_assoc] at h1
    have ho : 314 * (τ.2.1 : ℕ) + t < 1883 := by omega
    exact (fam τ.1 _ ho trivial).func c _ _ _ (spec c ho h1) ((fam τ.1 _ ho trivial).copy c _ _ ⟨h1, τ, φ, hφ, t, ht, w, rfl, rfl⟩)
  · obtain ⟨o, ho, hv⟩ := offs hv
    exact (fam j o ho trivial).digit c v _ (spec c ho hv)
  · obtain ⟨o, ho, hv⟩ := offs hv
    refine (fam j o ho trivial).word c v _ (spec c ho hv) ?_
    rw [junc_iff ho]
    rintro ⟨rfl, rfl⟩
    rcases hc with hc | hc
    · exact hc rfl
    · exact hc hv
  · refine connected_entries E (nxt_run fam j le_rfl fun _ _ _ => trivial) (fun v a1 a2 => ?_) l (fun e => ?_) v v' h
    · change (cell (mt 1 v)).2 = _
      rw [agree j v a1 (by omega) (by omega)]
      exact nxt_cls famA j (o₁ := 0) (o₂ := 941) (by norm_num) (fun o _ h => ⟨by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; omega, by omega⟩) v a1 a2
    · obtain ⟨A, h1, h2⟩ := hB2 j e
      refine ⟨A, linked_congr E (r1 j) (r2 j) (fun v a1 a2 => agree j v (by omega) (by omega) (by omega)) (fun v a1 a2 => agree j v (by omega) (by omega) (by omega)) h1, fun v w hA => ?_⟩
      have k1 := h2 v w hA
      have hv := ((hB1 j).stage 1 v w k1).1
      have k2 := spec 1 (j := j) (o := 941) (by norm_num) hv
      rw [ef1] at k2
      exact (hB1 j).func 1 v _ _ k2 k1
  · -- the free sectors
    have even : ∀ s s' : Fin L.K, Consec L s s' → Even (s : ℕ) → sd s = i₀ → sd s' = j₀ → ∀ z z', FreeAt cell mt a β D F nn n d M G I J (s, z) (s', z') := by
      rintro s s' ⟨j, o, ho, hs⟩ ev h1 h2 z z'
      have hst := state j o ho
      have nsh : ∀ (x : Fin L.K) (o' : ℕ), o' ≤ 1883 → (x : ℕ) = L.wa j + o' → ∀ y ∈ L.Sh, y.1 ≠ x := fun x o' ho' hx y hy e => by
        have := L.sh_win y hy j
        rw [e] at this; omega
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · unfold St at hst
        rw [← e1] at hst
        simp only [ev, if_true] at hst
        refine free_even E h1 h2 (nsh s o ho.le e1) (nsh s' (o + 1) ho (by omega)) Cm0 (R := fun v w => ∃ c, Ef j o c v w) hst (fun v w hv hw hd => ?_) z z'
        obtain ⟨j', c, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hd
        · exact ⟨c, spec c ho (hv.trans e1)⟩
        · obtain ⟨o', ho', hw'⟩ := offs hi
          have := ((fam j' o' ho' trivial).stage c w _ (spec c ho' hw')).2
          omega
      · unfold St at hst
        have odd : ¬ Even (L.wa j + o) := by rw [e2, Nat.even_add_one] at ev; exact ev
        simp only [odd, if_false] at hst
        refine free_even E h1 h2 (nsh s (o + 1) ho (by omega)) (nsh s' o ho.le e1) Cm0 (R := fun v w => ∃ c, Ef j o c w v) hst (fun v w hv hw hd => ?_) z z'
        obtain ⟨j', c, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hd
        · obtain ⟨o', ho', hw'⟩ := offs hi
          have := ((fam j' o' ho' trivial).stage c v _ (spec c ho' hw')).2
          omega
        · exact ⟨c, spec c ho (hw.trans e1)⟩
    intro s s' hs h1 h2 z z'
    by_cases ev : Even (s : ℕ)
    · exact even s s' hs ev h1 h2 z z'
    · -- only one part
      have ev' : Even (s' : ℕ) := by
        obtain ⟨j, o, ho, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hs
        · rw [e2, Nat.even_add_one, ← e1]; exact ev
        · rw [e2, Nat.even_add_one, not_not, ← e1] at ev; exact ev
      have k1 : sd s = j₀ := by rw [E.alt]; exact if_neg ev
      have k2 : sd s' = i₀ := by rw [E.alt]; exact if_pos ev'
      have ij : i₀ = j₀ := h1.symm.trans k1
      have IJ : J = I := by
        ext v; rw [E.frame.mem_I, E.frame.mem_J, ij]
      have hs' : Consec L s' s := by
        obtain ⟨j, o, ho, h | h⟩ := hs
        · exact ⟨j, o, ho, .inr h⟩
        · exact ⟨j, o, ho, .inl h⟩
      have := even s' s hs' ev' k2 k1 z' z
      revert this
      subst IJ
      exact free_swap

end

end Decomp.Net
