module

public import Tours.Rotation

/-!
# Merging the cycles (deterministic part of Lemma 5.2)
-/

@[expose] public section

open Finset

namespace Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A family of disjoint cycles covering all the vertices. -/
structure Cov (C : List (List V)) : Prop where
  ne : ∀ c ∈ C, c ≠ []
  nodup : C.flatten.Nodup
  cover : ∀ v, v ∈ C.flatten

/-- The total cost of a family of cycles. -/
def scost (ℓ : V → V → ℝ) (C : List (List V)) : ℝ := (C.map (ccost ℓ)).sum

omit [Fintype V] [DecidableEq V] in
lemma scost_split (ℓ : V → V → ℝ) (X Y : List (List V)) (c : List V) :
    scost ℓ (X ++ c :: Y) = ccost ℓ c + scost ℓ (X ++ Y) := by
  simp [scost]; ring

omit [Fintype V] [DecidableEq V] in
/-- A cycle can be read from any of its vertices. -/
lemma exists_rot {c : List V} {y : V} (hy : y ∈ c) :
    ∃ t, (y :: t).Perm c ∧ ∀ ℓ : V → V → ℝ, ccost ℓ (y :: t) = ccost ℓ c := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  refine ⟨B ++ A, ?_, fun ℓ => ?_⟩
  · have := (List.perm_append_comm (l₁ := A) (l₂ := y :: B)).symm
    simpa using this
  · cases A with
    | nil => simp
    | cons a A =>
      simp only [ccost, List.cons_append, List.append_assoc]
      have e1 := lcost_append ℓ (y :: B) a (A ++ [y])
      have e2 := lcost_append ℓ (a :: A) y (B ++ [a])
      simp only [List.cons_append] at e1 e2
      rw [e1, e2]; ring

omit [Fintype V] [DecidableEq V] in
/-- A cycle can be read so that a given vertex is the last one. -/
lemma exists_rot_last {c : List V} {x : V} (hx : x ∈ c) :
    ∃ D, (D ++ [x]).Perm c ∧ ∀ ℓ : V → V → ℝ, ccost ℓ (D ++ [x]) = ccost ℓ c := by
  obtain ⟨t, h1, h2⟩ := exists_rot hx
  cases t with
  | nil => exact ⟨[], h1, h2⟩
  | cons b D =>
    refine ⟨b :: D, ?_, fun ℓ => ?_⟩
    · exact (List.perm_append_comm (l₁ := b :: D) (l₂ := [x])).trans h1
    · rw [← h2 ℓ]
      simp only [ccost, List.cons_append, List.append_assoc]
      have e1 := lcost_append ℓ (b :: D) x [b]
      have e2 : lcost ℓ (x :: b :: (D ++ [x])) = ℓ x b + lcost ℓ (b :: (D ++ [x])) := rfl
      simp only [List.cons_append] at e1
      simp only [List.nil_append]
      rw [e1, e2]; simp only [lcost]; ring

omit [Fintype V] [DecidableEq V] in
lemma lcost_le_ccost {ℓ : V → V → ℝ} (h0 : ∀ a b, 0 ≤ ℓ a b) {c : List V} (hc : c ≠ []) :
    lcost ℓ c ≤ ccost ℓ c := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc
  obtain ⟨b, hb⟩ : ∃ b, (a :: l).getLast? = some b :=
    Option.isSome_iff_exists.1 (by rw [List.getLast?_isSome]; exact hc)
  obtain ⟨D, hD⟩ := List.getLast?_eq_some_iff.1 hb
  simp only [ccost]
  rw [hD, List.append_assoc, List.singleton_append, lcost_append ℓ D b [a]]
  have := lcost_nonneg h0 [b, a]
  linarith

omit [Fintype V] [DecidableEq V] in
lemma ccost_eq (ℓ : V → V → ℝ) {c : List V} {a b : V} (ha : c.head? = some a)
    (hb : c.getLast? = some b) : ccost ℓ c = lcost ℓ c + ℓ b a := by
  cases c with
  | nil => simp at ha
  | cons a' l =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    obtain ⟨D, hD⟩ := List.getLast?_eq_some_iff.1 hb
    simp only [ccost]
    rw [hD, List.append_assoc, List.singleton_append, lcost_append]
    simp [lcost]

omit [Fintype V] [DecidableEq V] in
/-- Joining a path to a cycle through an edge `xy`. -/
lemma lcost_join (ℓ : V → V → ℝ) {Q : List V} {x : V} (hx : Q.getLast? = some x) (y : V)
    (t : List V) : lcost ℓ (Q ++ y :: t) = lcost ℓ Q + ℓ x y + lcost ℓ (y :: t) := by
  obtain ⟨D, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  rw [List.append_assoc, List.singleton_append, lcost_concat]

variable {J : V → V → Prop} {h : ℝ} {i₀ : ℕ}

/-- The pairs which close the current path, once all possible extensions have been made. -/
theorem merge_path (hJ : Expand0 J h) (h1 : 1 ≤ h) (hhn : h < Fintype.card V)
    (hi₀ : (Fintype.card V : ℝ) < 4 ^ i₀) :
    ∀ (m : ℕ) (Q : List V) (C : List (List V)), C.length = m → Q ≠ [] → (∀ c ∈ C, c ≠ []) →
      (Q ++ C.flatten).Nodup → (∀ v, v ∈ Q ++ C.flatten) →
      ∃ Pr : Finset (V × V), h ^ 2 ≤ #Pr ∧ ∀ p ∈ Pr, p.1 ≠ p.2 ∧ ∃ C' : List (List V), Cov C' ∧
        C'.length ≤ C.length + 1 ∧ ∀ ℓ B₀, CostOK J ℓ B₀ →
          scost ℓ C' ≤ lcost ℓ Q + scost ℓ C + (C.length + 1) * (2 * i₀ + 1) * B₀ + ℓ p.2 p.1 := by
  intro m
  induction m with
  | zero =>
    intro Q C hC hQ hne hnd hcov
    obtain rfl := List.length_eq_zero_iff.1 hC
    simp only [List.flatten_nil, List.append_nil] at hnd hcov
    rcases extend_or_close hJ h1 hhn hnd hQ hi₀ with ⟨Q', -, -, x, y, -, -, hy⟩ | ⟨Pr, hPr, hp⟩
    · exact absurd (hcov y) hy
    · refine ⟨Pr, hPr, fun p hpP => ?_⟩
      obtain ⟨hpne, Q', hperm, hcost, hhead, hlast⟩ := hp p hpP
      refine ⟨hpne, [Q'], ⟨?_, ?_, ?_⟩, by simp, fun ℓ B₀ hc => ?_⟩
      · intro c hc; rw [List.mem_singleton] at hc; subst hc
        intro h; rw [h] at hhead; simp at hhead
      · simpa using hperm.nodup_iff.2 hnd
      · intro v; simpa using hperm.mem_iff.2 (hcov v)
      · have := hcost ℓ B₀ hc
        have e1 : scost ℓ [Q'] = ccost ℓ Q' := by simp [scost]
        have e2 : scost ℓ ([] : List (List V)) = 0 := by simp [scost]
        rw [e1, e2, ccost_eq ℓ hhead hlast]
        have := hc.B
        simp only [List.length_nil, Nat.cast_zero]
        linarith
  | succ m ih =>
    intro Q C hC hQ hne hnd hcov
    have hQnd : Q.Nodup := (List.nodup_append.1 hnd).1
    rcases extend_or_close hJ h1 hhn hQnd hQ hi₀ with
      ⟨Q', hperm, hcost, x, y, hx, hxy, hy⟩ | ⟨Pr, hPr, hp⟩
    · -- extension
      have hyC : y ∈ C.flatten := by
        rcases List.mem_append.1 (hcov y) with h | h
        exacts [absurd h hy, h]
      obtain ⟨c, hcC, hyc⟩ := List.mem_flatten.1 hyC
      obtain ⟨X, Y, rfl⟩ := List.append_of_mem hcC
      obtain ⟨t, htp, htc⟩ := exists_rot hyc
      have hlen : (X ++ Y).length = m := by simp at hC ⊢; omega
      have hpermAll : ((Q' ++ y :: t) ++ (X ++ Y).flatten).Perm (Q ++ (X ++ c :: Y).flatten) := by
        rw [List.append_assoc]
        refine List.Perm.append hperm ?_
        simp only [List.flatten_append, List.flatten_cons]
        refine (List.Perm.append_right _ htp).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      obtain ⟨Pr, hPr, hp⟩ := ih (Q' ++ y :: t) (X ++ Y) hlen (by simp)
        (fun c' hc' => hne c' (by
          rcases List.mem_append.1 hc' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)))
        (hpermAll.nodup_iff.2 hnd) (fun v => hpermAll.mem_iff.2 (hcov v))
      refine ⟨Pr, hPr, fun p hpP => ?_⟩
      obtain ⟨hpne, C', hcv, hl, hcst⟩ := hp p hpP
      refine ⟨hpne, C', hcv, by rw [hlen] at hl; rw [hC]; omega, fun ℓ B₀ hc => ?_⟩
      have a1 := hcst ℓ B₀ hc
      have a2 := hcost ℓ B₀ hc
      rw [lcost_join ℓ hx] at a1
      have a3 := hc.le x y hxy
      have a4 := lcost_le_ccost hc.nonneg (List.cons_ne_nil y t)
      rw [htc ℓ] at a4
      rw [scost_split]
      rw [hlen] at a1
      rw [hC]
      push_cast
      have := hc.B
      nlinarith
    · refine ⟨Pr, hPr, fun p hpP => ?_⟩
      obtain ⟨hpne, Q', hperm, hcost, hhead, hlast⟩ := hp p hpP
      have hpermAll : (Q' ++ C.flatten).Perm (Q ++ C.flatten) := List.Perm.append_right _ hperm
      refine ⟨hpne, Q' :: C, ⟨?_, ?_, ?_⟩, by simp, fun ℓ B₀ hc => ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · intro h; rw [h] at hhead; simp at hhead
        · exact hne c hc
      · exact hpermAll.nodup_iff.2 hnd
      · intro v; exact hpermAll.mem_iff.2 (hcov v)
      · have a1 := hcost ℓ B₀ hc
        have e1 : scost ℓ (Q' :: C) = ccost ℓ Q' + scost ℓ C := by simp [scost]
        rw [e1, ccost_eq ℓ hhead hlast]
        have := hc.B
        have h3 : 0 ≤ (C.length : ℝ) * (2 * i₀ + 1) * B₀ := by positivity
        nlinarith

lemma Expand0.connected (hJ : Expand0 J h) (S : Finset V) (hS : S.Nonempty) (hS' : S ≠ univ) :
    ∃ x ∈ S, ∃ y ∉ S, J x y := by
  by_contra hcon
  push Not at hcon
  have hc : (Sᶜ).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; exact hS' ((compl_eq_empty_iff _).1 h)
  by_cases h1 : (#S : ℝ) ≤ h
  · have := hJ.nbr S h1 S fun u hu v hv => by
      by_contra hvS; exact hcon u hu v hvS hv
    have := card_pos.2 hS; omega
  · by_cases h2 : (#Sᶜ : ℝ) ≤ h
    · have := hJ.nbr Sᶜ h2 Sᶜ fun u hu v hv => by
        rw [mem_compl] at hu ⊢
        exact fun hvS => hcon v hvS u hu (hJ.symm _ _ hv)
      have := card_pos.2 hc; omega
    · obtain ⟨u, hu, v, hv, huv⟩ := hJ.big S Sᶜ (not_le.1 h1) (not_le.1 h2)
      exact hcon u hu v (mem_compl.1 hv) huv

/-- **One stage**: from at least two cycles to fewer cycles, with one fresh edge. -/
theorem merge_stage (hJ : Expand0 J h) (h1 : 1 ≤ h) (hhn : h < Fintype.card V)
    (hi₀ : (Fintype.card V : ℝ) < 4 ^ i₀) {C : List (List V)} (hC : Cov C)
    (hlen : 2 ≤ C.length) :
    ∃ Pr : Finset (V × V), h ^ 2 ≤ #Pr ∧ ∀ p ∈ Pr, p.1 ≠ p.2 ∧ ∃ C' : List (List V), Cov C' ∧
      C'.length < C.length ∧ ∀ ℓ B₀, CostOK J ℓ B₀ →
        scost ℓ C' ≤ scost ℓ C + C.length * (2 * i₀ + 1) * B₀ + ℓ p.2 p.1 := by
  obtain ⟨c, D, rfl⟩ : ∃ c D, C = c :: D := by
    cases C with
    | nil => simp at hlen
    | cons c D => exact ⟨c, D, rfl⟩
  have hcne : c ≠ [] := hC.ne c (by simp)
  have hnd := hC.nodup
  rw [List.flatten_cons] at hnd
  have hdis := (List.nodup_append.1 hnd).2.2
  -- an edge from the first cycle to the others
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ.connected c.toFinset (by
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hcne
      exact ⟨a, by simp⟩) (by
    intro h
    obtain ⟨c', D', rfl⟩ : ∃ c' D', D = c' :: D' := by
      cases D with
      | nil => simp at hlen
      | cons c' D' => exact ⟨c', D', rfl⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hC.ne c' (by simp))
    have ha : a ∈ c := by
      have : a ∈ c.toFinset := h ▸ mem_univ a
      simpa using this
    exact hdis a ha a (by simp) rfl)
  rw [List.mem_toFinset] at hx hy
  have hyD : y ∈ D.flatten := by
    have := hC.cover y
    rw [List.flatten_cons, List.mem_append] at this
    exact this.resolve_left hy
  obtain ⟨c', hcD, hyc⟩ := List.mem_flatten.1 hyD
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hcD
  obtain ⟨t, htp, htc⟩ := exists_rot hyc
  obtain ⟨E, hEp, hEc⟩ := exists_rot_last hx
  have hpermAll : (((E ++ [x]) ++ y :: t) ++ (X ++ Y).flatten).Perm
      (c :: (X ++ c' :: Y)).flatten := by
    rw [List.append_assoc, List.flatten_cons]
    refine List.Perm.append hEp ?_
    simp only [List.flatten_append, List.flatten_cons]
    refine (List.Perm.append_right _ htp).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  obtain ⟨Pr, hPr, hp⟩ := merge_path hJ h1 hhn hi₀ _ ((E ++ [x]) ++ y :: t) (X ++ Y) rfl (by simp)
    (fun c'' hc'' => hC.ne c'' (by
      rcases List.mem_append.1 hc'' with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
    (hpermAll.nodup_iff.2 hC.nodup) (fun v => hpermAll.mem_iff.2 (hC.cover v))
  refine ⟨Pr, hPr, fun p hpP => ?_⟩
  obtain ⟨hpne, C', hcv, hl, hcst⟩ := hp p hpP
  have hlen2 : (c :: (X ++ c' :: Y)).length = (X ++ Y).length + 2 := by simp; omega
  refine ⟨hpne, C', hcv, by omega, fun ℓ B₀ hc => ?_⟩
  have a1 := hcst ℓ B₀ hc
  rw [lcost_join ℓ (List.getLast?_concat)] at a1
  have a3 := hc.le x y hxy
  have a4 := lcost_le_ccost hc.nonneg (List.cons_ne_nil y t)
  have a5 := lcost_le_ccost hc.nonneg (c := E ++ [x]) (by simp)
  rw [htc ℓ] at a4
  rw [hEc ℓ] at a5
  have e1 : scost ℓ (c :: (X ++ c' :: Y)) = ccost ℓ c + (ccost ℓ c' + scost ℓ (X ++ Y)) := by
    rw [← scost_split]; simp [scost]
  rw [e1, hlen2]
  push_cast
  have := hc.B
  have h3 : 0 ≤ (i₀:ℝ) * B₀ := by positivity
  nlinarith

end Tours
