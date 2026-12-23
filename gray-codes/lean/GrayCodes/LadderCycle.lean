module

public import GrayCodes.Splicing

@[expose] public section

/-!
# The ladder cycle

If `t` is a path of `G`, the product `G □ Sq`, where `Sq` contains a square `s0 – s1 – s2 – s3 – s0`, has a cycle through all
copies of the square above `t` which contains the edge `(y, s0) – (y, s1)` (the "rung") for every `y` in `t`.

It is obtained by successive insertions: we move along the path, removing at each step an edge of the previous square other than
the rung, alternately `s1 – s2` and `s3 – s0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LadderCycle

open CycleLists Splicing SimpleGraph

variable {Y A : Type*} [DecidableEq Y] [DecidableEq A]

theorem ladder (G : SimpleGraph Y) (Sq : SimpleGraph A) {s0 s1 s2 s3 : A}
    (h01 : Sq.Adj s0 s1) (h12 : Sq.Adj s1 s2) (h23 : Sq.Adj s2 s3) (h30 : Sq.Adj s3 s0)
    (hd02 : s0 ≠ s2) (hd13 : s1 ≠ s3) :
    ∀ (t : List Y), t ≠ [] → t.Nodup → t.IsChain G.Adj →
      ∃ l, IsCycOn (G □ Sq) {p | p.1 ∈ t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} l ∧
        (∀ y ∈ t, s((y, s0), (y, s1)) ∈ cE l) ∧
        (∀ h ∈ t.head?, s((h, s1), (h, s2)) ∈ cE l ∨ s((h, s3), (h, s0)) ∈ cE l)
  | [], hne, _, _ => absurd rfl hne
  | [y], _, _, _ => by
    have d01 : s0 ≠ s1 := h01.ne
    have d12 : s1 ≠ s2 := h12.ne
    have d23 : s2 ≠ s3 := h23.ne
    have d30 : s3 ≠ s0 := h30.ne
    refine ⟨[(y, s0), (y, s1), (y, s2), (y, s3)], ⟨?_, ?_, ?_, by simp⟩, ?_, ?_⟩
    · simp [d01, d12, d23, d30.symm, hd02, hd13, d01.symm, d12.symm, d23.symm, d30]
    · rintro ⟨x, k⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Set.mem_ofPred_eq]
      tauto
    · simp [boxProd_adj, h01, h12, h23, h30]
    · intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      simp [cE, pE_cons_cons]
    · intro h hh
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
      subst hh
      left
      simp [cE, pE_cons_cons]
  | y :: h :: t, _, hnd, hch => by
    have d01 : s0 ≠ s1 := h01.ne
    have d30 : s3 ≠ s0 := h30.ne
    have d12 : s1 ≠ s2 := h12.ne
    have d23 : s2 ≠ s3 := h23.ne
    rw [List.nodup_cons] at hnd
    rw [List.isChain_cons_cons] at hch
    obtain ⟨l, hl, hR, hH⟩ := ladder G Sq h01 h12 h23 h30 hd02 hd13 (h :: t) (by simp) hnd.2 hch.2
    have hyh : G.Adj y h := hch.1
    have hT : ∀ (P : List (Y × A)), (∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3)) →
        Disjoint {p : Y × A | p.1 ∈ h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)}
          {p | p ∈ P} := by
      intro P hP
      rw [Set.disjoint_left]
      rintro ⟨x, k⟩ h1 h2
      have hx : x = y := ((hP _).mp h2).1
      have hx1 : x ∈ h :: t := h1.1
      exact hnd.1 (hx ▸ hx1)
    have hset : ∀ (P : List (Y × A)), (∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3)) →
        {p : Y × A | p.1 ∈ h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} ∪ {p | p ∈ P} =
          {p | p.1 ∈ y :: h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} := by
      intro P hP
      ext ⟨x, k⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, hP, List.mem_cons]
      tauto
    rcases hH h (by simp) with hg | hg
    · -- remove `s1 – s2` at `h`; insert `y,s1 → y,s0 → y,s3 → y,s2`
      set P : List (Y × A) := [(y, s1), (y, s0), (y, s3), (y, s2)] with hPdef
      have hPm : ∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3) := by
        rintro ⟨x, k⟩
        simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      have hP : IsPathOn (G □ Sq) {p | p ∈ P} P := by
        refine ⟨?_, fun w => Iff.rfl, ?_⟩
        · simp [hPdef, d01, d01.symm, d12, d12.symm, d23, d23.symm, d30, d30.symm, hd02, hd02.symm, hd13, hd13.symm]
        · simp [hPdef, boxProd_adj, h01.symm, h30.symm, h23.symm]
      obtain ⟨l', hl', -, hkeep, hnew⟩ := insert_path hl hg hP rfl rfl (hT P hPm)
        (by simp [boxProd_adj, hyh.symm]) (by simp [boxProd_adj, hyh])
      refine ⟨l', hset P hPm ▸ hl', ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons] at hz
        rcases hz with hz | hz
        · rw [hz]
          have := hnew s((y, s1), (y, s0)) (by simp [hPdef, pE_cons_cons])
          rwa [Sym2.eq_swap] at this
        · refine hkeep _ (hR z hz) ?_
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact d01 (congrArg Prod.snd h1)
          · exact hd02 (congrArg Prod.snd h1)
      · intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hz]
        right
        have := hnew s((y, s0), (y, s3)) (by simp [hPdef, pE_cons_cons])
        rwa [Sym2.eq_swap] at this
    · -- remove `s3 – s0` at `h`; insert `y,s3 → y,s2 → y,s1 → y,s0`
      set P : List (Y × A) := [(y, s3), (y, s2), (y, s1), (y, s0)] with hPdef
      have hPm : ∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3) := by
        rintro ⟨x, k⟩
        simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      have hP : IsPathOn (G □ Sq) {p | p ∈ P} P := by
        refine ⟨?_, fun w => Iff.rfl, ?_⟩
        · simp [hPdef, d01, d01.symm, d12, d12.symm, d23, d23.symm, d30, d30.symm, hd02, hd02.symm, hd13, hd13.symm]
        · simp [hPdef, boxProd_adj, h23.symm, h12.symm, h01.symm]
      obtain ⟨l', hl', -, hkeep, hnew⟩ := insert_path hl hg hP rfl rfl (hT P hPm)
        (by simp [boxProd_adj, hyh.symm]) (by simp [boxProd_adj, hyh])
      refine ⟨l', hset P hPm ▸ hl', ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons] at hz
        rcases hz with hz | hz
        · rw [hz]
          have := hnew s((y, s1), (y, s0)) (by simp [hPdef, pE_cons_cons])
          rwa [Sym2.eq_swap] at this
        · refine hkeep _ (hR z hz) ?_
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact d30 (congrArg Prod.snd h1).symm
          · exact hd13 (congrArg Prod.snd h2)
      · intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hz]
        left
        have := hnew s((y, s2), (y, s1)) (by simp [hPdef, pE_cons_cons])
        rwa [Sym2.eq_swap] at this

end LadderCycle
