module

public import RuskeySavage.Grid.Extremes.LocalArgument

@[expose] public section

/-!
# The lemma on extreme ranks: cycle components
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Extremes

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} (X : Ctx n)

/-- The partner of a vertex of a cycle carries exactly one edge of `G`. -/
lemma cycle_partner_G {u x y : V n} (hc : IsCycleComp X.F u) (hx : Reach X.F u x)
    (h : s(x, y) ∈ X.M) : deg X.G y ≠ 0 := by
  have h1 := hc y (X.reach_M hx h)
  have h2 := X.deg_F y
  have h3 := X.M_deg y
  omega

lemma cycle_step_top {u : V n} (hc : IsCycleComp X.F u) (hclean : CleanComp X.M X.G X.k u) :
    Step X IsEvenV X.k (Reach X.F u) := by
  intro b hb hr _ hcov
  obtain ⟨c, h⟩ := X.exists_partner hcov
  have hp := X.M_parity h
  refine ⟨c, by tauto, X.reach_M hr h, cycle_partner_G X hc hr h,
    X.clean_le hclean hr h hb, fun e => X.level_both h e.symm⟩

lemma cycle_step_bottom {u : V n} (hc : IsCycleComp X.F u) (hclean : CleanComp X.M X.G X.k u) :
    Step X (fun v => ¬ IsEvenV v) (fun v => -X.k v) (Reach X.F u) := by
  refine step_neg X fun a ha hr _ hcov => ?_
  obtain ⟨c, h⟩ := X.exists_partner hcov
  have hp := X.M_parity h
  exact ⟨c, hp.1 ha, X.reach_M hr h, cycle_partner_G X hc hr h,
    X.clean_ge hclean hr h ha, fun e => X.level_both h e.symm⟩

lemma cycle_double {u h : V n} (hc : IsCycleComp X.F u) (hr : Reach X.F u h)
    (hh : h ∈ holes X.M) : DoubleHole X.M X.G h := by
  refine ⟨hh, ?_⟩
  have h1 := hc h hr
  have h2 := X.deg_F h
  rw [X.hole_iff] at hh
  omega

lemma cycle_top {u : V n} (hc : IsCycleComp X.F u) (hclean : CleanComp X.M X.G X.k u)
    {g : Sym2 (V n)} (hg : TopEdge X.F X.G X.k u g) :
    ∃ h ∈ g, ¬ IsEvenV h ∧ DoubleHole X.M X.G h := by
  obtain ⟨h, hm, hp, hh, hr, _⟩ := top_hole X (cycle_step_top X hc hclean) hg
  exact ⟨h, hm, hp, cycle_double X hc hr hh⟩

lemma cycle_bottom {u : V n} (hc : IsCycleComp X.F u) (hclean : CleanComp X.M X.G X.k u)
    {g : Sym2 (V n)} (hg : BottomEdge X.F X.G X.k u g) :
    ∃ h ∈ g, IsEvenV h ∧ DoubleHole X.M X.G h := by
  obtain ⟨h, hm, hp, hh, hr, _⟩ := bottom_hole X (cycle_step_bottom X hc hclean) hg
  exact ⟨h, hm, hp, cycle_double X hc hr hh⟩

/-- Two holes are not adjacent in the cube. -/
lemma holes_not_adj {a b : V n} (ha : a ∈ holes X.M) (hb : b ∈ holes X.M)
    (hab : (Q n).Adj a b) : False := by
  have hnM : s(a, b) ∉ X.M := fun h => X.not_hole_of_mem h ha
  refine X.max.2 s(a, b) hab hnM ⟨fun e he => ?_, fun v => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    · exact hab
    · exact X.max.1.1 e he
  · rw [deg_insert hnM]
    split_ifs with hv
    · have h0 : deg X.M v = 0 := by
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact X.hole_iff.1 ha
        · exact X.hole_iff.1 hb
      omega
    · exact X.M_deg v

lemma cycle_lt {u : V n} (hc : IsCycleComp X.F u) (hclean : CleanComp X.M X.G X.k u) :
    ∃ g ∈ X.G, ∃ g' ∈ X.G, InComp X.F u g ∧ InComp X.F u g' ∧
      ∃ w ∈ g, ∃ w' ∈ g', X.k w < X.k w' := by
  classical
  set S := univ.filter (fun x => Reach X.F u x ∧ deg X.G x ≠ 0) with hS
  have hne : S.Nonempty := by
    obtain ⟨g, hg, hu⟩ := hclean.2
    obtain ⟨a, b, rfl, _, _, hra, _⟩ := ends_of_inComp X hg hu
    exact ⟨a, mem_filter.2 ⟨mem_univ _, hra, X.deg_G_ne hg⟩⟩
  obtain ⟨p, hp, hpmin⟩ := S.exists_min_image X.k hne
  obtain ⟨q, hq, hqmax⟩ := S.exists_max_image X.k hne
  obtain ⟨_, hpr, hpG⟩ := mem_filter.1 hp
  obtain ⟨_, hqr, hqG⟩ := mem_filter.1 hq
  obtain ⟨p', hpp⟩ := X.exists_G hpG
  obtain ⟨q', hqq⟩ := X.exists_G hqG
  refine ⟨_, hpp, _, hqq, inComp_of_reach X hpr, inComp_of_reach X hqr,
    p, Sym2.mem_mk_left _ _, q, Sym2.mem_mk_left _ _, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hall : ∀ x, Reach X.F u x → deg X.G x ≠ 0 → X.k x = X.k p := fun x hx hG => by
    have hxS : x ∈ S := mem_filter.2 ⟨mem_univ _, hx, hG⟩
    exact le_antisymm ((hqmax x hxS).trans hlt) (hpmin x hxS)
  obtain ⟨a, b, hab, ha, hb, hra, hrb⟩ := ends_of_inComp X hpp (inComp_of_reach X hpr)
  have habG : s(a, b) ∈ X.G := hab ▸ hpp
  have hbaG : s(b, a) ∈ X.G := by rwa [Sym2.eq_swap]
  have haG := X.deg_G_ne habG
  have hbG := X.deg_G_ne hbaG
  have h1 : b ∈ holes X.M :=
    max_hole X (cycle_step_top X hc hclean) hb hrb hbG fun x hx h => by
      rw [hall x hx h, hall b hrb hbG]
  have h2 : a ∈ holes X.M :=
    min_hole X (cycle_step_bottom X hc hclean) ha hra haG fun x hx h => by
      rw [hall x hx h, hall a hra haG]
  exact holes_not_adj X h2 h1 (mem_freeE.1 (X.G_free habG)).1

end Combined.Extremes
