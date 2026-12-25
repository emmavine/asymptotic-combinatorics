module

public import IndepPos.Pair.Detour2
public import IndepPos.Pair.GammaGap
public import IndepPos.Reinsert

/-!
# From the truncated family to all independent sets (general case)

A list of the truncated family, with four suitable vertical edges in each block where something was omitted, is extended to
a list of all independent sets with the same ends.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Pack

variable {s : Pack V}

/-- Detours exist in the block of `X` for all edges which do not change an element of `D`. -/
def HasDet (s : Pack V) (X D : Finset V) : Prop :=
  ∀ y y' : Fin 4 → Finset V, (∀ i, Us s.H (s.kept X) D (y i) (y' i)) → ∃ M, Det s.H (s.kept X) (s.av X) y y' M

lemma mem_block_out (hs : s.Good) {X : Finset V} (hX : X ∈ s.base) (Y : Finset V) :
    (∃ Z, (Z ∈ sub s.H (s.av X) ∧ Z ∉ sub s.H (s.kept X)) ∧ symmDiff Z X = Y) ↔
      s.Ind Y ∧ Y \ s.R = X ∧ Y ∉ s.Γ := by
  have hXR := (mem_base.1 hX).2
  constructor
  · rintro ⟨Z, ⟨h1, h2⟩, rfl⟩
    have hZR := (mem_sub.1 h1).1.trans (av_subset X)
    rw [Setup.union_eq_symmDiff hXR hZR]
    refine ⟨union_indep hX h1, union_sdiff_R hX hZR, fun hc => h2 (mem_sub.2 ⟨?_, (mem_sub.1 h1).2⟩)⟩
    have := (mem_Γ.1 hc).2
    rwa [union_inter_R hX hZR, hs.kept_congr _ _ (eqv_union hZR)] at this
  · rintro ⟨h1, h2, h3⟩
    have hav : s.av Y = s.av X := by rw [← h2]; exact (av_congr (eqv_sdiff Y)).symm
    have hkept : s.kept Y = s.kept X := by rw [← h2]; exact (hs.kept_congr _ _ (eqv_sdiff Y)).symm
    refine ⟨Y ∩ s.R, ⟨mem_sub.2 ⟨?_, h1.mono inter_subset_left⟩, fun hc => h3 (mem_Γ.2 ⟨h1, ?_⟩)⟩, ?_⟩
    · rw [← hav]; exact inter_R_subset_av h1
    · rw [hkept]; exact (mem_sub.1 hc).1
    · rw [Setup.union_eq_symmDiff hXR inter_subset_right, ← h2]; exact sdiff_union_inter Y s.R

/-- **Reinsertion.** -/
theorem reinsert (hs : s.Good) {l : List (Finset V)} (hnd : l.Nodup) (hmem : ∀ S, S ∈ l ↔ S ∈ s.Γ)
    (hch : l.IsChain Step)
    (hvert : ∀ X ∈ s.base, s.kept X ≠ s.av X → ∃ D, s.HasDet X D ∧ ∃ idx : Fin 4 → ℕ, Function.Injective idx ∧
      ∀ k, ∃ h : idx k + 1 < l.length, l[idx k] \ s.R = X ∧ ∃ r ∈ s.kept X, r ∉ D ∧ l[idx k + 1] = tog r l[idx k]) :
    ∃ l' : List (Finset V), l'.Nodup ∧ (∀ S, S ∈ l' ↔ s.Ind S) ∧ l'.IsChain Step ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? := by
  classical
  have key : ∀ X, X ∈ s.base ∧ s.kept X ≠ s.av X → ∃ idx : Fin 4 → ℕ, ∃ hi : ∀ k, idx k + 1 < l.length,
      Function.Injective idx ∧ (∀ k, (l[idx k]'(Nat.lt_of_succ_lt (hi k))) \ s.R = X) ∧ ∃ t : Fin 4 → List (Finset V),
        (∀ k, (t k).Nodup) ∧ (∀ Y, (∃ k, Y ∈ t k) ↔ s.Ind Y ∧ Y \ s.R = X ∧ Y ∉ s.Γ) ∧
        (∀ k, (l[idx k]'(Nat.lt_of_succ_lt (hi k)) :: t k).IsChain Step) ∧
        (∀ k, ∀ z ∈ (l[idx k]'(Nat.lt_of_succ_lt (hi k)) :: t k).getLast?, Step z (l[idx k + 1]'(hi k))) ∧
        ∀ i j, i ≠ j → ∀ Y ∈ t i, Y ∉ t j := by
    rintro X ⟨hX, hne⟩
    obtain ⟨D, hdet, idx, hinj, h⟩ := hvert X hX hne
    choose hi h1 r hr hrD h2 using h
    have hXR := (mem_base.1 hX).2
    have hkR : s.kept X ⊆ s.R := (hs.kept_sub X).trans (av_subset X)
    have hΓ : ∀ (i : ℕ) (hi : i < l.length), l[i] ∈ s.Γ := fun i hi => (hmem _).1 (List.getElem_mem _)
    have hsub : ∀ S ∈ s.Γ, S \ s.R = X → S ∩ s.R ∈ sub s.H (s.kept X) ∧ symmDiff (S ∩ s.R) X = S := by
      intro S hS hSX
      obtain ⟨a1, a2⟩ := mem_Γ.1 hS
      refine ⟨mem_sub.2 ⟨?_, a1.mono inter_subset_left⟩, ?_⟩
      · rw [← hSX, hs.kept_congr _ _ (eqv_sdiff S)]; exact a2
      · rw [Setup.union_eq_symmDiff hXR inter_subset_right, ← hSX]; exact sdiff_union_inter S s.R
    have h1' : ∀ k, (l[idx k + 1]'(hi k)) \ s.R = X := by
      intro k
      rw [h2 k, ← h1 k]
      ext a
      rw [mem_sdiff, mem_sdiff]
      refine and_congr_left fun ha => mem_tog_of_ne ?_
      rintro rfl; exact ha (hkR (hr k))
    have p1 := fun k => hsub _ (hΓ (idx k) (Nat.lt_of_succ_lt (hi k))) (h1 k)
    have p2 := fun k => hsub _ (hΓ (idx k + 1) (hi k)) (h1' k)
    obtain ⟨M, hM⟩ := hdet (fun k => (l[idx k]'(Nat.lt_of_succ_lt (hi k))) ∩ s.R)
      (fun k => (l[idx k + 1]'(hi k)) ∩ s.R) fun k => ⟨(p1 k).1, (p2 k).1, r k, hr k, hrD k, by
        rw [h2 k]; ext a
        by_cases ha : a = r k
        · subst ha; simp [mem_tog, hkR (hr k)]
        · rw [mem_inter, mem_tog_of_ne ha, mem_tog_of_ne ha, mem_inter]⟩
    refine ⟨idx, hi, hinj, h1, fun k => (M k).map fun Y => symmDiff Y X, fun k => (hM.nodup k).map (shift_injective X),
      fun Y => ?_, fun k => ?_, fun k z hz => ?_, fun i j hij Y hY hY' => ?_⟩
    · rw [← mem_block_out hs hX]
      simp only [List.mem_map, ← hM.mem]
      constructor
      · rintro ⟨k, Z, hZ, h⟩; exact ⟨Z, ⟨k, hZ⟩, h⟩
      · rintro ⟨Z, ⟨k, hZ⟩, h⟩; exact ⟨k, Z, hZ, h⟩
    · have := chain_shift (hM.chain k) X
      rwa [List.map_cons, (p1 k).2] at this
    · have e : l[idx k]'(Nat.lt_of_succ_lt (hi k)) :: (M k).map (fun Y => symmDiff Y X) =
          ((l[idx k]'(Nat.lt_of_succ_lt (hi k))) ∩ s.R :: M k).map fun Y => symmDiff Y X := by
        rw [List.map_cons, (p1 k).2]
      rw [e, List.getLast?_map] at hz
      obtain ⟨u, hu, rfl⟩ := Option.mem_map.1 hz
      have := (hM.last k u hu).shift X
      rwa [(p2 k).2] at this
    · obtain ⟨Z, hZ, e⟩ := List.mem_map.1 hY
      obtain ⟨Z', hZ', e'⟩ := List.mem_map.1 hY'
      have : Z = Z' := shift_injective X (e.trans e'.symm)
      rw [← this] at hZ'
      exact hM.disj i j hij Z hZ hZ'
  choose idx hi hinj h1 t h2 h3 h4 h5 h6 using key
  set g : Finset V → List (Finset V) := fun S =>
    if h : S \ s.R ∈ s.base ∧ s.kept (S \ s.R) ≠ s.av (S \ s.R) then
      (if h' : ∃ k, l[idx _ h k]'(Nat.lt_of_succ_lt (hi _ h k)) = S then t _ h h'.choose else []) else [] with hg
  have g1 : ∀ X (h : X ∈ s.base ∧ s.kept X ≠ s.av X) (k : Fin 4),
      g (l[idx X h k]'(Nat.lt_of_succ_lt (hi X h k))) = t X h k := by
    intro X h k
    have key : ∀ S, l[idx X h k]'(Nat.lt_of_succ_lt (hi X h k)) = S → S \ s.R = X → g S = t X h k := by
      rintro S hS rfl
      have h' : ∃ k, l[idx _ h k]'(Nat.lt_of_succ_lt (hi _ h k)) = S := ⟨k, hS⟩
      simp only [hg]; rw [dif_pos h, dif_pos h']
      have h7 := h'.choose_spec
      have : h'.choose = k := hinj _ h ((hnd.getElem_inj_iff).1 (h7.trans hS.symm))
      rw [this]
    exact key _ rfl (h1 X h k)
  have g2 : ∀ S, g S ≠ [] → ∃ h : S \ s.R ∈ s.base ∧ s.kept (S \ s.R) ≠ s.av (S \ s.R),
      ∃ k, l[idx _ h k]'(Nat.lt_of_succ_lt (hi _ h k)) = S := by
    intro S hS
    simp only [hg] at hS
    split_ifs at hS with h h'
    · exact ⟨h, h'⟩
    · exact absurd rfl hS
    · exact absurd rfl hS
  have g3 : ∀ S Y, Y ∈ g S → s.Ind Y ∧ Y \ s.R = S \ s.R ∧ Y ∉ s.Γ := by
    intro S Y hY
    obtain ⟨h, k, h'⟩ := g2 S (List.ne_nil_of_mem hY)
    rw [← h', g1] at hY
    exact (h3 _ h Y).1 ⟨k, hY⟩
  have g4 : ∀ S ∈ l, (S :: g S).Nodup ∧ (S :: g S).IsChain Step := by
    intro S hSl
    refine ⟨List.nodup_cons.2 ⟨fun hc => (g3 S S hc).2.2 ((hmem S).1 hSl), ?_⟩, ?_⟩ <;> by_cases hS : g S = []
    · rw [hS]; exact List.nodup_nil
    · obtain ⟨h, k, h'⟩ := g2 S hS
      rw [← h', g1]; exact h2 _ h k
    · rw [hS]; exact List.isChain_singleton _
    · obtain ⟨h, k, h'⟩ := g2 S hS
      rw [← h', g1]; exact h4 _ h k
  refine ⟨l.flatMap fun S => S :: g S, ?_, fun Y => ?_, ?_, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun S hS => (g4 S hS).1, hnd.pairwise_of_forall_ne fun S hS T hT hST => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro Y hY hY'
    rcases List.mem_cons.1 hY with rfl | hY <;> rcases List.mem_cons.1 hY' with rfl | hY'
    · exact hST rfl
    · exact (g3 T _ hY').2.2 ((hmem _).1 hS)
    · exact (g3 S _ hY).2.2 ((hmem _).1 hT)
    · obtain ⟨h, k, h'⟩ := g2 S (List.ne_nil_of_mem hY)
      obtain ⟨m, k', m'⟩ := g2 T (List.ne_nil_of_mem hY')
      have e : S \ s.R = T \ s.R := (g3 S Y hY).2.1.symm.trans (g3 T Y hY').2.1
      have key : ∀ X (hX : X ∈ s.base ∧ s.kept X ≠ s.av X), S \ s.R = X →
          l[idx X hX k']'(Nat.lt_of_succ_lt (hi X hX k')) = T → False := by
        rintro X hX rfl h7
        rw [← h', g1] at hY
        rw [← h7, g1] at hY'
        by_cases hkk : k = k'
        · subst hkk; exact hST (h'.symm.trans h7)
        · exact h6 _ _ k k' hkk Y hY hY'
      exact key _ m e m'
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨S, hS, hY⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · exact (mem_Γ.1 ((hmem _).1 hS)).1
      · exact (g3 S Y hY).1
    · intro hY
      by_cases hYΓ : Y ∈ s.Γ
      · exact ⟨Y, (hmem Y).2 hYΓ, by simp⟩
      · have hb := sdiff_R_mem_base hY
        have hw : s.kept (Y \ s.R) ≠ s.av (Y \ s.R) := by
          intro hc
          refine hYΓ (mem_Γ.2 ⟨hY, ?_⟩)
          rw [← hs.kept_congr _ _ (eqv_sdiff Y), hc, av_congr (eqv_sdiff Y)]; exact inter_R_subset_av hY
        obtain ⟨k, hk⟩ := (h3 _ ⟨hb, hw⟩ Y).2 ⟨hY, rfl, hYΓ⟩
        refine ⟨_, List.getElem_mem (Nat.lt_of_succ_lt (hi _ ⟨hb, hw⟩ k)), List.mem_cons_of_mem _ ?_⟩
        rw [g1]; exact hk
  · refine chain_flatMap l (fun S hS => (g4 S hS).2) (List.isChain_iff_getElem.2 fun j hj z hz => ?_)
    by_cases hS : g l[j] = []
    · rw [hS] at hz
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
      rw [← hz]; exact List.isChain_iff_getElem.1 hch j hj
    · obtain ⟨h, k, h'⟩ := g2 _ hS
      have hij : idx _ h k = j := (hnd.getElem_inj_iff).1 h'
      rw [← h', g1] at hz
      have := h5 _ h k z hz
      simp only [hij] at this
      exact this
  · cases l with
    | nil => rfl
    | cons a l => rw [List.flatMap_cons, List.cons_append]; rfl
  · rcases List.eq_nil_or_concat l with rfl | ⟨l₀, a, hl⟩
    · rfl
    · rw [List.concat_eq_append] at hl
      have ha : g a = [] := by
        by_contra hc
        obtain ⟨h, k, h'⟩ := g2 a hc
        have hlen : l.length = l₀.length + 1 := by rw [hl]; simp
        have hlast : l[l₀.length]'(by omega) = a := by simp only [hl]; simp
        have := (hnd.getElem_inj_iff).1 (h'.trans hlast.symm)
        have := hi _ h k
        omega
      rw [hl, List.flatMap_append, List.getLast?_append]
      simp [ha]

end Pack

end IndepPos
