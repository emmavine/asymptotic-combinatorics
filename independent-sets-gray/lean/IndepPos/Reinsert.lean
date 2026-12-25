module

public import IndepPos.Cube
public import IndepPos.GammaGap

/-!
# From the truncated family to all independent sets

A list of the truncated family, with one vertical edge in each block where something was omitted, is extended to a list of
all independent sets with the same ends.
-/

@[expose] public section

namespace IndepPos

open Finset

lemma chain_flatMap {α : Type} {A : α → α → Prop} {g : α → List α} : ∀ l : List α,
    (∀ S ∈ l, (S :: g S).IsChain A) → l.IsChain (fun S T => ∀ z ∈ (S :: g S).getLast?, A z T) →
      (l.flatMap fun S => S :: g S).IsChain A
  | [], _, _ => by simp
  | [S], h, _ => by simpa using h S (by simp)
  | S :: T :: l, h, h' => by
    rw [List.isChain_cons_cons] at h'
    have ih := chain_flatMap (T :: l) (fun S hS => h S (List.mem_cons_of_mem _ hS)) h'.2
    rw [List.flatMap_cons]
    refine List.isChain_append.2 ⟨h S (by simp), ih, fun x hx y hy => ?_⟩
    simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]; exact h'.1 x hx

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Setup

variable {s : Setup V}

omit [Fintype V] in
lemma union_eq_symmDiff {X Y R : Finset V} (hX : Disjoint X R) (hY : Y ⊆ R) : symmDiff Y X = X ∪ Y := by
  have : Disjoint Y X := (disjoint_of_subset_right hY hX).symm
  rw [this.symmDiff_eq_sup, sup_eq_union, union_comm]

/-- The detour in one block. -/
lemma block_ext {S T : Finset V} (hS : S ∈ s.Γ) {r : V} (hr : r ∈ s.kept S) (hT : T = tog r S) :
    ∃ t : List (Finset V), (S :: t).Nodup ∧ (∀ Y, Y ∈ t ↔ s.Ind Y ∧ Y \ s.R = S \ s.R ∧ Y ∉ s.Γ) ∧
      (S :: t).IsChain Step ∧ ∀ z ∈ (S :: t).getLast?, Step z T := by
  set X := S \ s.R with hX
  have hXb : X ∈ s.base := sdiff_R_mem_base (mem_Γ.1 hS).1
  have hXR := (mem_base.1 hXb).2
  have hav : s.av X = s.av S := av_sdiff_R S
  have hkept : s.kept X = s.kept S := kept_congr hav
  have hS' : symmDiff (S ∩ s.R) X = S := by
    rw [union_eq_symmDiff hXR inter_subset_right]; exact sdiff_union_inter S s.R
  obtain ⟨t, h1, h2, h3, h4⟩ := detour (mem_Γ.1 hS).2 hr (s.av S \ s.kept S) disjoint_sdiff
  rw [union_sdiff_of_subset (kept_subset S)] at h2
  have e : S :: t.map (fun Y => symmDiff Y X) = ((S ∩ s.R) :: t).map fun Y => symmDiff Y X := by
    rw [List.map_cons, hS']
  refine ⟨t.map fun Y => symmDiff Y X, ?_, fun Y => ?_, ?_, fun z hz => ?_⟩
  · rw [e]; exact h1.map (shift_injective X)
  · rw [List.mem_map]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      obtain ⟨hZ1, hZ2⟩ := (h2 Z).1 hZ
      have hZR := hZ1.trans (av_subset S)
      rw [union_eq_symmDiff hXR hZR]
      refine ⟨fun a ha b hb hadj => ?_, union_sdiff_R hXb hZR, fun hc => hZ2 ?_⟩
      · have hav' : ∀ r ∈ Z, ∀ a ∈ X, ¬ s.H.Adj r a := fun r hr => (mem_av.1 (by rw [hav]; exact hZ1 hr)).2
        rw [mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact (mem_base.1 hXb).1 a ha b hb hadj
        · exact hav' b hb a ha hadj.symm
        · exact hav' a ha b hb hadj
        · exact s.indep a (hZR ha) b (hZR hb) hadj
      · have := (mem_Γ.1 hc).2
        rwa [union_inter_R hXb hZR, kept_congr (av_union hZR), hkept] at this
    · rintro ⟨hY1, hY2, hY3⟩
      have hY : symmDiff (Y ∩ s.R) X = Y := by
        rw [union_eq_symmDiff hXR inter_subset_right, ← hY2]; exact sdiff_union_inter Y s.R
      have hav' : s.av Y = s.av S := by rw [← av_sdiff_R Y, hY2, hav]
      refine ⟨Y ∩ s.R, (h2 _).2 ⟨?_, fun hc => hY3 (mem_Γ.2 ⟨hY1, ?_⟩)⟩, hY⟩
      · rw [← hav']; exact inter_R_subset_av hY1
      · rw [kept_congr hav']; exact hc
  · rw [e]; exact chain_shift h3 X
  · rw [e, List.getLast?_map] at hz
    obtain ⟨u, hu, rfl⟩ := Option.mem_map.1 hz
    have h5 := (h4 u hu).shift X
    rwa [← tog_symmDiff, hS', ← hT] at h5

/-- **Reinsertion.** -/
theorem reinsert {l : List (Finset V)} (hnd : l.Nodup) (hmem : ∀ S, S ∈ l ↔ S ∈ s.Γ) (hch : l.IsChain Step)
    (hvert : ∀ X ∈ s.base, s.θ < s.w X → ∃ i, ∃ h : i + 1 < l.length, l[i] \ s.R = X ∧ ∃ r ∈ s.kept X,
      l[i + 1] = tog r l[i]) :
    ∃ l' : List (Finset V), l'.Nodup ∧ (∀ S, S ∈ l' ↔ s.Ind S) ∧ l'.IsChain Step ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? := by
  classical
  have key : ∀ X, X ∈ s.base ∧ s.θ < s.w X → ∃ i, ∃ h : i + 1 < l.length, l[i] \ s.R = X ∧
      ∃ t : List (Finset V), (l[i] :: t).Nodup ∧ (∀ Y, Y ∈ t ↔ s.Ind Y ∧ Y \ s.R = X ∧ Y ∉ s.Γ) ∧
        (l[i] :: t).IsChain Step ∧ ∀ z ∈ (l[i] :: t).getLast?, Step z l[i + 1] := by
    rintro X ⟨hX, hw⟩
    obtain ⟨i, h, h1, r, hr, h2⟩ := hvert X hX hw
    have hS : l[i] ∈ s.Γ := (hmem _).1 (List.getElem_mem _)
    have hr' : r ∈ s.kept l[i] := by
      rw [← kept_congr (av_sdiff_R l[i]), h1]; exact hr
    obtain ⟨t, a1, a2, a3, a4⟩ := block_ext hS hr' h2
    rw [h1] at a2
    exact ⟨i, h, h1, t, a1, a2, a3, a4⟩
  choose i hi h1 t h2 h3 h4 h5 using key
  set g : Finset V → List (Finset V) := fun S =>
    if h : S \ s.R ∈ s.base ∧ s.θ < s.w (S \ s.R) then
      (if l[i _ h]'(Nat.lt_of_succ_lt (hi _ h)) = S then t _ h else []) else [] with hg
  have g1 : ∀ X (h : X ∈ s.base ∧ s.θ < s.w X), g (l[i X h]'(Nat.lt_of_succ_lt (hi X h))) = t X h := by
    intro X h
    have key : ∀ S, l[i X h]'(Nat.lt_of_succ_lt (hi X h)) = S → S \ s.R = X → g S = t X h := by
      rintro S hS rfl
      simp only [hg]; rw [dif_pos h, if_pos hS]
    exact key _ rfl (h1 X h)
  have g2 : ∀ S, g S ≠ [] → ∃ h : S \ s.R ∈ s.base ∧ s.θ < s.w (S \ s.R),
      l[i _ h]'(Nat.lt_of_succ_lt (hi _ h)) = S := by
    intro S hS
    simp only [hg] at hS
    split_ifs at hS with h h'
    · exact ⟨h, h'⟩
    · exact absurd rfl hS
    · exact absurd rfl hS
  have g3 : ∀ S Y, Y ∈ g S → s.Ind Y ∧ Y \ s.R = S \ s.R ∧ Y ∉ s.Γ := by
    intro S Y hY
    obtain ⟨h, h'⟩ := g2 S (List.ne_nil_of_mem hY)
    rw [← h', g1] at hY
    exact (h3 _ h Y).1 hY
  have g4 : ∀ S ∈ l, (S :: g S).Nodup ∧ (S :: g S).IsChain Step := by
    intro S _
    by_cases hS : g S = []
    · rw [hS]; simp
    · obtain ⟨h, h'⟩ := g2 S hS
      rw [← h', g1]
      exact ⟨h2 _ h, h4 _ h⟩
  refine ⟨l.flatMap fun S => S :: g S, ?_, fun Y => ?_, ?_, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun S hS => (g4 S hS).1, hnd.pairwise_of_forall_ne fun S hS T hT hST => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro Y hY hY'
    rcases List.mem_cons.1 hY with rfl | hY <;> rcases List.mem_cons.1 hY' with rfl | hY'
    · exact hST rfl
    · exact (g3 T _ hY').2.2 ((hmem _).1 hS)
    · exact (g3 S _ hY).2.2 ((hmem _).1 hT)
    · obtain ⟨h, h'⟩ := g2 S (List.ne_nil_of_mem hY)
      obtain ⟨k, k'⟩ := g2 T (List.ne_nil_of_mem hY')
      have e : S \ s.R = T \ s.R := (g3 S Y hY).2.1.symm.trans (g3 T Y hY').2.1
      refine hST (h'.symm.trans (Eq.trans ?_ k'))
      congr 1
      congr 1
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
        have hw : s.θ < s.w (Y \ s.R) := by
          by_contra hc
          refine hYΓ (mem_Γ.2 ⟨hY, ?_⟩)
          have e : s.w Y = s.w (Y \ s.R) := by unfold w; rw [av_sdiff_R]
          rw [kept_eq_av (by omega)]; exact inter_R_subset_av hY
        refine ⟨_, List.getElem_mem (Nat.lt_of_succ_lt (hi _ ⟨hb, hw⟩)), List.mem_cons_of_mem _ ?_⟩
        rw [g1]; exact (h3 _ _ Y).2 ⟨hY, rfl, hYΓ⟩
  · refine chain_flatMap l (fun S hS => (g4 S hS).2) (List.isChain_iff_getElem.2 fun j hj z hz => ?_)
    by_cases hS : g l[j] = []
    · rw [hS] at hz
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
      rw [← hz]; exact List.isChain_iff_getElem.1 hch j hj
    · obtain ⟨h, h'⟩ := g2 _ hS
      have hij : i _ h = j := (hnd.getElem_inj_iff).1 h'
      rw [← h', g1] at hz
      have := h5 _ h z hz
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
        obtain ⟨h, h'⟩ := g2 a hc
        have hlen : l.length = l₀.length + 1 := by rw [hl]; simp
        have hlast : l[l₀.length]'(by omega) = a := by simp only [hl]; simp
        have := (hnd.getElem_inj_iff).1 (h'.trans hlast.symm)
        have := hi _ h
        omega
      rw [hl, List.flatMap_append, List.getLast?_append]
      simp [ha]

end Setup

end IndepPos
