module

public import Intercalates.Cov.Mean

@[expose] public section

/-!
# The second moment of `Q` (lemma 11 (b))
-/

namespace Intercalates.Cov

open Finset Equiv Filter
open Intercalates

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

/-! ## The second moment of `Q` -/

theorem sq_me {j : ℝ} (e : Fin n × Fin n) (σ : Perm (Fin n)) :
    me j e σ ^ 2 = (1 - 2 / j) * me j e σ + (1 / j - 1 / j ^ 2) := by
  unfold me; split_ifs <;> ring

/-- The conclusion of `MomentBound` for the host after `h`, in list form. -/
def Lists (h : List (Perm (Fin n))) (j Cm R : ℝ) : Prop :=
  ∀ L : List (Fin n × Fin n), (∀ e ∈ L, e ∈ edges (hostG h)) → L.length ≤ 8 →
    ∀ I : Finset (Fin n × Fin n), Isolated L.toFinset I → (∀ e ∈ I, L.count e = 1) →
    |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ L.toFinset.card ∧
      (I.Nonempty → |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ (L.toFinset.card + 1)) ∧
      (3 ≤ I.card → |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤
        Cm * R / (n : ℝ) ^ (L.toFinset.card + 2))

/-- Two configurations have a common edge. -/
def ShE (h : List (Perm (Fin n))) (α β : ℕ × (Fin n × Fin n)) : Prop :=
  (e1 h α = e1 h β ∨ e1 h α = e2 h β) ∨ (e2 h α = e1 h β ∨ e2 h α = e2 h β)

/-- A common vertex. -/
def Sh1 (h : List (Perm (Fin n))) (α β : ℕ × (Fin n × Fin n)) : Prop := ∃ u ∈ vset h α, u ∈ vset h β

/-- Two common vertices. -/
def Sh2 (h : List (Perm (Fin n))) (α β : ℕ × (Fin n × Fin n)) : Prop :=
  ∃ u ∈ vset h α, ∃ w ∈ vset h α, u ≠ w ∧ u ∈ vset h β ∧ w ∈ vset h β

instance (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : DecidablePred (ShE h α) := fun β => by
  unfold ShE; infer_instance

instance (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : DecidablePred (Sh1 h α) := fun β => by
  unfold Sh1; infer_instance

instance (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : DecidablePred (Sh2 h α) := fun β => by
  unfold Sh2; infer_instance

set_option maxHeartbeats 800000 in
/-- One term outside the diagonal. -/
theorem off_term {j Cm R : ℝ} (Cm0 : 0 ≤ Cm) (R0 : 0 ≤ R) (hh : Rect h) (lem : Lists h j Cm R)
    {α β : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) (hβ : β ∈ cfg A h) (ne : β ≠ α) :
    |ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ))| ≤
      (if ShE h α β then Cm / (n : ℝ) ^ 4 else 0) + Cm * R / (n : ℝ) ^ 6 +
        (if Sh1 h α β then Cm / (n : ℝ) ^ 5 else 0) + (if Sh2 h α β then Cm / (n : ℝ) ^ 4 else 0) := by
  have x0 : 0 ≤ Cm / (n : ℝ) ^ 4 := div_nonneg Cm0 (by positivity)
  have y0 : 0 ≤ Cm * R / (n : ℝ) ^ 6 := div_nonneg (mul_nonneg Cm0 R0) (by positivity)
  have z0 : 0 ≤ Cm / (n : ℝ) ^ 5 := div_nonneg Cm0 (by positivity)
  have apa := apart_e12 hα
  have apb := apart_e12 hβ
  have na : e1 h α ≠ e2 h α := fun x => apa.1 (by rw [x])
  have nb : e1 h β ≠ e2 h β := fun x => apb.1 (by rw [x])
  set L := [e1 h α, e2 h α, e1 h β, e2 h β] with hL
  have mem : ∀ e ∈ L, e ∈ edges (hostG h) := by
    intro e he
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [e1_mem hα, e2_mem hα, e1_mem hβ, e2_mem hβ]
  have prod : (fun σ => me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ)) =
      fun σ => (L.map fun e => me j e σ).prod := by
    funext σ; simp [hL, mul_assoc]
  rw [prod]
  have p1 : 0 ≤ (if ShE h α β then Cm / (n : ℝ) ^ 4 else 0) := by split_ifs <;> [exact x0; exact le_rfl]
  have p2 : 0 ≤ (if Sh1 h α β then Cm / (n : ℝ) ^ 5 else 0) := by split_ifs <;> [exact z0; exact le_rfl]
  have p3 : 0 ≤ (if Sh2 h α β then Cm / (n : ℝ) ^ 4 else 0) := by split_ifs <;> [exact x0; exact le_rfl]
  by_cases se : ShE h α β
  · rw [if_pos se]
    unfold ShE at se
    have key : ∀ g f f', (g = e1 h α ∧ f = e2 h α ∨ g = e2 h α ∧ f = e1 h α) →
        (g = e1 h β ∧ f' = e2 h β ∨ g = e2 h β ∧ f' = e1 h β) → L.toFinset = {g, f, f'} → L.count f = 1 →
        |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ 4 := by
      intro g f f' qa qb LF cnt
      have ff := partner hh hα hβ ne.symm qa qb
      have gf : Apart g f ∧ Apart g f' := by
        constructor
        · rcases qa with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
          exacts [apa, ⟨apa.1.symm, apa.2.symm⟩]
        · rcases qb with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
          exacts [apb, ⟨apb.1.symm, apb.2.symm⟩]
      have ngf : g ≠ f := fun q => gf.1.1 (by rw [q])
      have ngf' : g ≠ f' := fun q => gf.2.1 (by rw [q])
      have nff : f ≠ f' := fun q => ff.1 (by rw [q])
      have iso : Isolated L.toFinset {f} := by
        refine ⟨by rw [LF]; simp, fun i hi x hx nx => ?_⟩
        rw [mem_singleton] at hi
        subst hi
        rw [LF] at hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [⟨gf.1.1.symm, gf.1.2.symm⟩, absurd rfl nx, ff]
      have r := (lem L mem (by simp [hL]) {f} iso (fun x hx => by
        rw [mem_singleton] at hx; rw [hx]; exact cnt)).2.1 (singleton_nonempty _)
      have k : L.toFinset.card = 3 := by
        rw [LF, card_insert_of_notMem (by simp [ngf, ngf']), card_pair nff]
      rw [k] at r
      exact r
    have dist : ∀ g f f', (g = e1 h α ∧ f = e2 h α ∨ g = e2 h α ∧ f = e1 h α) →
        (g = e1 h β ∧ f' = e2 h β ∨ g = e2 h β ∧ f' = e1 h β) → g ≠ f ∧ f ≠ f' ∧ g ≠ f' := by
      intro g f f' qa qb
      have ff := partner hh hα hβ ne.symm qa qb
      refine ⟨?_, fun q => ff.1 (by rw [q]), ?_⟩
      · rcases qa with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
        exacts [na, na.symm]
      · rcases qb with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
        exacts [nb, nb.symm]
    have main : |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ 4 := by
      have go : ∀ g f f', (g = e1 h α ∧ f = e2 h α ∨ g = e2 h α ∧ f = e1 h α) →
          (g = e1 h β ∧ f' = e2 h β ∨ g = e2 h β ∧ f' = e1 h β) →
          |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm / (n : ℝ) ^ 4 := by
        intro g f f' qa qb
        obtain ⟨d1, d2, d3⟩ := dist g f f' qa qb
        have perm : L.Perm [g, f, g, f'] := by
          have e : L = [e1 h α, e2 h α, e1 h β, e2 h β] := hL
          rcases qa with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases qb with ⟨q3, q4⟩ | ⟨q3, q4⟩ <;>
            rw [e, ← q1, ← q2, ← q3, ← q4]
          · exact ((List.Perm.swap g f' []).cons f).cons g
          · exact List.Perm.swap g f _
          · exact (List.Perm.swap g f _).trans (((List.Perm.swap g f' []).cons f).cons g)
        have LF : L.toFinset = {g, f, f'} := by
          rw [List.toFinset_eq_of_perm _ _ perm]
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rw [Finset.insert_comm f g, Finset.insert_idem]
        have cnt : L.count f = 1 := by
          rw [perm.count_eq]
          simp [List.count_cons, d1, d2.symm]
        exact key g f f' qa qb LF cnt
      rcases se with (q | q) | (q | q)
      · exact go (e1 h α) (e2 h α) (e2 h β) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨q, rfl⟩)
      · exact go (e1 h α) (e2 h α) (e1 h β) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨q, rfl⟩)
      · exact go (e2 h α) (e1 h α) (e2 h β) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨q, rfl⟩)
      · exact go (e2 h α) (e1 h α) (e1 h β) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨q, rfl⟩)
    linarith
  rw [if_neg se]
  unfold ShE at se
  simp only [not_or] at se
  obtain ⟨⟨n11, n12⟩, n21, n22⟩ := se
  have nd : L.Nodup := by
    simp [hL, na, nb, n11, n12, n21, n22]
  have cnt : ∀ e ∈ L, L.count e = 1 := fun e he => List.count_eq_one_of_mem nd he
  have card : L.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup nd]; rfl
  by_cases s2 : Sh2 h α β
  · rw [if_pos s2]
    have r := (lem L mem (by simp [hL]) ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
    rw [card] at r
    linarith
  rw [if_neg s2]
  -- an edge of `β` which meets an edge of `α` gives a common vertex
  have meet : ∀ x ∈ [e1 h α, e2 h α], ∀ y ∈ [e1 h β, e2 h β], ¬Apart x y →
      ∃ u : Fin n ⊕ Fin n, (u = Sum.inl x.1 ∨ u = Sum.inr x.2) ∧ u ∈ vset h α ∧ u ∈ vset h β := by
    intro x hx y hy q
    have vx : ∀ γ, x ∈ [e1 h γ, e2 h γ] → Sum.inl x.1 ∈ vset h γ ∧ Sum.inr x.2 ∈ vset h γ := by
      intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with hγ | hγ <;> rw [hγ] <;> simp [e1, e2, vset]
    have vy : Sum.inl y.1 ∈ vset h β ∧ Sum.inr y.2 ∈ vset h β := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | hy <;> rw [hy] <;> simp [e1, e2, vset]
    unfold Apart at q
    rcases not_and_or.1 q with q | q
    · have q' := not_not.1 q
      exact ⟨_, Or.inl rfl, (vx α hx).1, q' ▸ vy.1⟩
    · have q' := not_not.1 q
      exact ⟨_, Or.inr rfl, (vx α hx).2, q' ▸ vy.2⟩
  by_cases s1 : Sh1 h α β
  · rw [if_pos s1]
    have some : ∃ x ∈ [e1 h α, e2 h α], Apart x (e1 h β) ∧ Apart x (e2 h β) := by
      by_contra no
      push Not at no
      have one : ∀ x ∈ [e1 h α, e2 h α], ∃ y ∈ [e1 h β, e2 h β], ¬Apart x y := by
        intro x hx
        by_cases q : Apart x (e1 h β)
        · exact ⟨_, by simp, no x hx q⟩
        · exact ⟨_, by simp, q⟩
      obtain ⟨y1, hy1, m1⟩ := one (e1 h α) (by simp)
      obtain ⟨y2, hy2, m2⟩ := one (e2 h α) (by simp)
      obtain ⟨u, pu, u1, u2⟩ := meet _ (by simp) _ hy1 m1
      obtain ⟨w, pw, w1, w2⟩ := meet _ (by simp) _ hy2 m2
      refine s2 ⟨u, u1, w, w1, fun q => ?_, u2, w2⟩
      subst q
      rcases pu with pu | pu <;> rcases pw with pw | pw <;> rw [pu] at pw
      · exact apa.1 (Sum.inl.inj pw)
      · exact Sum.inl_ne_inr pw
      · exact Sum.inr_ne_inl pw
      · exact apa.2 (Sum.inr.inj pw)
    obtain ⟨x, hx, x1, x2⟩ := some
    have xL : x ∈ L := by
      simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
    have iso : Isolated L.toFinset {x} := by
      refine ⟨singleton_subset_iff.2 (List.mem_toFinset.2 xL), fun i hi y hy ny => ?_⟩
      rw [mem_singleton] at hi
      subst hi
      simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hy hx
      rcases hy with q | q | q | q
      · rcases hx with r | r
        · exact absurd (q.trans r.symm) ny
        · rw [q, r]; exact ⟨apa.1.symm, apa.2.symm⟩
      · rcases hx with r | r
        · rw [q, r]; exact apa
        · exact absurd (q.trans r.symm) ny
      · rw [q]; exact x1
      · rw [q]; exact x2
    have r := (lem L mem (by simp [hL]) {x} iso (fun y hy => by
      rw [mem_singleton] at hy; rw [hy]; exact cnt x xL)).2.1 (singleton_nonempty _)
    rw [card] at r
    have : (4 : ℕ) + 1 = 5 := rfl
    rw [this] at r
    linarith
  rw [if_neg s1]
  have ap : ∀ x ∈ [e1 h α, e2 h α], ∀ y ∈ [e1 h β, e2 h β], Apart x y := by
    intro x hx y hy
    by_contra q
    obtain ⟨u, -, u1, u2⟩ := meet x hx y hy q
    exact s1 ⟨u, u1, u2⟩
  have iso : Isolated L.toFinset L.toFinset := by
    refine ⟨Subset.rfl, fun x hx y hy nxy => ?_⟩
    simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have ac := ap (e1 h α) (by simp) (e1 h β) (by simp)
    have ad := ap (e1 h α) (by simp) (e2 h β) (by simp)
    have bc := ap (e2 h α) (by simp) (e1 h β) (by simp)
    have bd := ap (e2 h α) (by simp) (e2 h β) (by simp)
    have sym : ∀ u w : Fin n × Fin n, Apart u w → Apart w u := fun u w q => ⟨q.1.symm, q.2.symm⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl nxy
      | assumption
      | exact sym _ _ (by assumption)
  have r := (lem L mem (by simp [hL]) _ iso (fun x hx => cnt x (List.mem_toFinset.1 hx))).2.2
    (by omega)
  rw [card] at r
  have : (4 : ℕ) + 2 = 6 := rfl
  rw [this] at r
  linarith

set_option maxHeartbeats 800000 in
/-- The terms outside the diagonal, one configuration fixed. -/
theorem off_row {j Cm R : ℝ} (Cm0 : 0 ≤ Cm) (R0 : 0 ≤ R) (hh : Rect h) (tln : h.length ≤ n) (lem : Lists h j Cm R)
    {a c : ℝ} (a0 : 0 ≤ a) (ha : aA A h.length = a) (hc : ((cfg A h).card : ℝ) = c)
    {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) :
    ∑ β ∈ (cfg A h).erase α, |ex (hostG h) (fun σ =>
      me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ))| ≤
      2 * a * (Cm / (n : ℝ) ^ 4) + c * (Cm * R / (n : ℝ) ^ 6) + 4 * (a * n) * (Cm / (n : ℝ) ^ 5) +
        32 * n * (Cm / (n : ℝ) ^ 4) := by
  have x0 : 0 ≤ Cm / (n : ℝ) ^ 4 := div_nonneg Cm0 (by positivity)
  have y0 : 0 ≤ Cm * R / (n : ℝ) ^ 6 := div_nonneg (mul_nonneg Cm0 R0) (by positivity)
  have z0 : 0 ≤ Cm / (n : ℝ) ^ 5 := div_nonneg Cm0 (by positivity)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  subst ha hc
  set a := aA A h.length with ha
  -- counting
  have count : ∀ (P : ℕ × (Fin n × Fin n) → Prop) [DecidablePred P] (x B : ℝ), 0 ≤ x →
      (((cfg A h).filter P).card : ℝ) ≤ B → ∑ β ∈ (cfg A h).erase α, (if P β then x else 0) ≤ B * x := by
    intro P _ x B hx hB
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hB) hx
    exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset _ _))
  have union : ∀ {ι : Type} (S : Finset ι) (Q : ι → ℕ × (Fin n × Fin n) → Prop) [∀ i, DecidablePred (Q i)]
      (P : ℕ × (Fin n × Fin n) → Prop) [DecidablePred P] (B : ℝ), (∀ β, P β → ∃ i ∈ S, Q i β) →
      (∀ i ∈ S, (((cfg A h).filter (Q i)).card : ℝ) ≤ B) → (((cfg A h).filter P).card : ℝ) ≤ S.card * B := by
    intro ι S Q _ P _ B imp bnd
    classical
    have sub : (cfg A h).filter P ⊆ S.biUnion fun i => (cfg A h).filter (Q i) := by
      intro β hβ
      obtain ⟨m, p⟩ := mem_filter.1 hβ
      obtain ⟨i, hi, q⟩ := imp β p
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨m, q⟩⟩
    have h1 : (((cfg A h).filter P).card : ℝ) ≤ ∑ i ∈ S, (((cfg A h).filter (Q i)).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    refine h1.trans ((sum_le_sum bnd).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  have nE : (((cfg A h).filter (ShE h α)).card : ℝ) ≤ 2 * a := by
    have r := union ({e1 h α, e2 h α} : Finset _) (fun g β => g = e1 h β ∨ g = e2 h β) (ShE h α) a
      (fun β q => by
        unfold ShE at q
        rcases q with q | q
        · exact ⟨_, mem_insert_self _ _, q⟩
        · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), q⟩)
      (fun g _ => by
        exact card_edge (A := A) (h := h) g)
    have k : (({e1 h α, e2 h α} : Finset _).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    exact r.trans (mul_le_mul_of_nonneg_right k a0)
  have n1' : (((cfg A h).filter (Sh1 h α)).card : ℝ) ≤ 4 * (a * n) := by
    have r := union (vset h α) (fun u β => u ∈ vset h β) (Sh1 h α) (a * n) (fun β q => q) (fun u _ => by
      exact card_vertex (A := A) (h := h) u)
    have k : ((vset h α).card : ℝ) ≤ 4 := by exact_mod_cast card_vset_le (h := h) α
    exact r.trans (mul_le_mul_of_nonneg_right k (mul_nonneg a0 n0))
  have n2' : (((cfg A h).filter (Sh2 h α)).card : ℝ) ≤ 32 * n := by
    have r := union (vset h α ×ˢ vset h α) (fun p β => p.1 ≠ p.2 ∧ p.1 ∈ vset h β ∧ p.2 ∈ vset h β) (Sh2 h α) (2 * n)
      (fun β q => by
        obtain ⟨u, hu, w, hw, uw, p1, p2⟩ := q
        exact ⟨(u, w), mem_product.2 ⟨hu, hw⟩, uw, p1, p2⟩)
      (fun p _ => by
        by_cases uw : p.1 = p.2
        · rw [filter_false_of_mem fun β _ q => q.1 uw, card_empty, Nat.cast_zero]; positivity
        · have e : (cfg A h).filter (fun β => p.1 ≠ p.2 ∧ p.1 ∈ vset h β ∧ p.2 ∈ vset h β) =
              (cfg A h).filter (fun β => p.1 ∈ vset h β ∧ p.2 ∈ vset h β) :=
            filter_congr fun β _ => and_iff_right uw
          rw [e]; exact card_two hh tln uw)
    have k : ((vset h α ×ˢ vset h α).card : ℝ) ≤ 16 := by
      rw [card_product]
      have := Nat.mul_le_mul (card_vset_le (h := h) α) (card_vset_le (h := h) α)
      exact_mod_cast this
    refine r.trans ((mul_le_mul_of_nonneg_right k (by positivity)).trans (le_of_eq (by ring)))
  refine (sum_le_sum fun β hβ => off_term Cm0 R0 hh lem hα (mem_erase.1 hβ).2 (mem_erase.1 hβ).1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (count (ShE h α) _ _ x0 nE) ?_) (count (Sh1 h α) _ _ z0 n1'))
    (count (Sh2 h α) _ _ x0 n2')
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ y0
  exact_mod_cast card_erase_le

set_option maxHeartbeats 800000 in
/-- One diagonal term. -/
theorem diag_term {j Cm : ℝ} (Cm0 : 0 ≤ Cm) (nL : (10000000000 : ℝ) ≤ n) (j1 : (n : ℝ) / 2 ≤ j)
    (ne' : (matchings (hostG h)).Nonempty)
    (single : ∀ e ∈ edges (hostG h), |ex (hostG h) (me j e)| ≤ Cm / (n : ℝ) ^ 2)
    {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h)
    (pair : |ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ)| ≤ Cm / (n : ℝ) ^ 3) :
    |ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ *
      (me j (e1 h α) σ * me j (e2 h α) σ)) - 1 / j ^ 2| ≤ (5 * Cm + 16) / (n : ℝ) ^ 3 := by
  have n0 : (0 : ℝ) < n := by linarith
  have j0 : 0 < j := by linarith
  set c0 := 1 / j - 1 / j ^ 2 with hc0
  set d := 1 - 2 / j with hd
  have pt : ∀ σ ∈ matchings (hostG h), me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h α) σ * me j (e2 h α) σ) =
      d ^ 2 * (me j (e1 h α) σ * me j (e2 h α) σ) + d * c0 * me j (e1 h α) σ + d * c0 * me j (e2 h α) σ + c0 ^ 2 := by
    intro σ _
    have e : me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h α) σ * me j (e2 h α) σ) =
        me j (e1 h α) σ ^ 2 * me j (e2 h α) σ ^ 2 := by ring
    rw [e, sq_me, sq_me]; ring
  rw [ex_congr pt, ex_add, ex_add, ex_add, ex_const_mul, ex_const_mul, ex_const_mul, ex_const ne']
  have j100 : 100 ≤ j := by linarith
  have q1 : 1 / j ≤ 2 / n := by rw [div_le_div_iff₀ j0 n0]; linarith
  have q2 : 0 ≤ 1 / j ^ 2 := by positivity
  have q3 : 1 / j ^ 2 ≤ 1 / j := by
    refine one_div_le_one_div_of_le j0 ?_
    rw [sq]; exact le_mul_of_one_le_left j0.le (by linarith)
  have c00 : 0 ≤ c0 := by linarith
  have c01 : c0 ≤ 2 / n := by linarith
  have d0 : 0 ≤ d := by
    have : 2 / j ≤ 1 := by rw [div_le_one j0]; linarith
    linarith
  have d1 : d ≤ 1 := by
    have : 0 ≤ 2 / j := div_nonneg (by norm_num) j0.le
    linarith
  have t1 : |d ^ 2 * ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ)| ≤ Cm / (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ d0 d1)).trans pair
  have t2 : ∀ e ∈ edges (hostG h), |d * c0 * ex (hostG h) (me j e)| ≤ 2 * Cm / (n : ℝ) ^ 3 := by
    intro e he
    rw [abs_mul, abs_of_nonneg (mul_nonneg d0 c00)]
    have h1 : d * c0 ≤ 2 / n := (mul_le_of_le_one_left c00 d1).trans c01
    refine (mul_le_mul h1 (single e he) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have t3 : |c0 ^ 2 - 1 / j ^ 2| ≤ 16 / (n : ℝ) ^ 3 := by
    have e : c0 ^ 2 - 1 / j ^ 2 = -((2 - 1 / j) / j ^ 3) := by rw [hc0]; field_simp; ring
    have h1 : 0 ≤ 1 / j := div_nonneg zero_le_one j0.le
    have h2 : 1 / j ≤ 1 := by rw [div_le_one j0]; linarith
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    rw [div_le_div_iff₀ (pow_pos j0 3) (pow_pos n0 3)]
    have h3 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) j1 3
    have h4 : (2 - 1 / j) * (n : ℝ) ^ 3 ≤ 2 * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [h3, h4]
  have r1 := t2 _ (e1_mem hα)
  have r2 := t2 _ (e2_mem hα)
  have tot : (5 * Cm + 16) / (n : ℝ) ^ 3 =
      Cm / (n : ℝ) ^ 3 + 2 * Cm / (n : ℝ) ^ 3 + 2 * Cm / (n : ℝ) ^ 3 + 16 / (n : ℝ) ^ 3 := by ring
  rw [tot, abs_le]
  have a1 := abs_le.1 t1
  have a2 := abs_le.1 r1
  have a3 := abs_le.1 r2
  have a4 := abs_le.1 t3
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

set_option maxHeartbeats 3200000 in
/-- The diagonal terms, and the other ones. -/
theorem abs_ex_QQ {Cm : ℝ} (Cm0 : 0 ≤ Cm)
    (mom : ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
      ∀ H ⊆ edges G, H.card ≤ 8 → ∀ I, Isolated H I → ∀ k : Fin n × Fin n → ℕ, (∀ e ∈ H, 1 ≤ k e) → (∀ e ∈ I, k e = 1) →
      |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ Cm / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ Cm / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ Cm * R / (n : ℝ) ^ (H.card + 2)))
    (b : Big n) {t : ℕ} (ht : t ≤ n / 1000) (len : h.length = t) (gd : Good n h) :
    |ex (hostG h) (fun σ => Qa A h ((n : ℝ) - t) σ ^ 2) - (cfg A h).card / ((n : ℝ) - t) ^ 2| ≤
        (44 * Cm + 16) * Rn n ∧
      |ex (hostG h) (Qa A h ((n : ℝ) - t))| ≤ Cm ∧
      |ex (hostG h) (La A h ((n : ℝ) - t))| ≤ 4 * Cm := by
  have s := sizes_of b ht
  obtain ⟨j0, j1, j2⟩ := s.j
  have nL := s.large
  have n0 : (0 : ℝ) < n := by linarith
  have tn := s.small
  set a := aA A t with ha
  have a0 : 0 ≤ a := aA_nonneg _ _
  have at' : a ≤ t := aA_le _ _
  have an : a ≤ n := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
  set j := (n : ℝ) - t with hj
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have R0 : 0 ≤ Rn n := by linarith
  have host := isHost_of_rect gd.1
  have reg := gd.2
  rw [len] at host reg
  have tn' : 1000 * t ≤ n := by omega
  have tln : h.length ≤ n := by omega
  set c := ((cfg A h).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have cle : c ≤ a * (n : ℝ) ^ 2 := by
    have := card_cfg_le (A := A) (h := h)
    rwa [len] at this
  have cle3 : c ≤ (n : ℝ) ^ 3 := by
    refine cle.trans ?_
    rw [pow_succ (n : ℝ) 2, mul_comm ((n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right an (sq_nonneg _)
  have lem := fun (L : List (Fin n × Fin n)) (hL : ∀ e ∈ L, e ∈ edges (hostG h)) (ll : L.length ≤ 8)
      (I : Finset (Fin n × Fin n)) (hI : Isolated L.toFinset I) (one : ∀ e ∈ I, L.count e = 1) =>
    abs_ex_list (mom (hostG h) t host tn') L hL ll I hI one
  rw [← hj] at lem
  have lists : Lists h j Cm (Rn n) := fun L hL ll I hI one =>
    ⟨(lem L hL ll I hI one).1, (lem L hL ll I hI one).2.1, fun h3 => (lem L hL ll I hI one).2.2 h3 (Rn n) R1 RN reg⟩
  -- one and two edges
  have single : ∀ e ∈ edges (hostG h), |ex (hostG h) (me j e)| ≤ Cm / (n : ℝ) ^ 2 := by
    intro e he
    have r := (lem [e] (by simpa using he) (by simp) {e} ⟨by simp, fun i hi x hx ne => by
      rw [mem_singleton] at hi; simp at hx; exact absurd (hx.trans hi.symm) ne⟩ (by simp)).2.1
      (singleton_nonempty _)
    simpa using r
  have pair : ∀ α ∈ cfg A h, |ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ)| ≤ Cm / (n : ℝ) ^ 3 := by
    intro α hα
    have ap := apart_e12 hα
    have ne : e1 h α ≠ e2 h α := fun x => ap.1 (by rw [x])
    have iso : Isolated [e1 h α, e2 h α].toFinset [e1 h α, e2 h α].toFinset := by
      refine ⟨Subset.rfl, fun x hx y hy nxy => ?_⟩
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl nxy, ap, ⟨ap.1.symm, ap.2.symm⟩, absurd rfl nxy]
    have r := (lem [e1 h α, e2 h α] (by simp [e1_mem hα, e2_mem hα]) (by simp) _ iso (fun x hx => by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [List.count_cons, ne, ne.symm])).2.1
      ⟨e1 h α, by simp⟩
    have k : [e1 h α, e2 h α].toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup (by simpa using ne)]; rfl
    rw [k] at r
    simpa using r
  -- the mean of `Q`
  have EQ : |ex (hostG h) (Qa A h j)| ≤ Cm := by
    have e : ex (hostG h) (Qa A h j) = ∑ α ∈ cfg A h, ex (hostG h) (fun σ => me j (e1 h α) σ * me j (e2 h α) σ) :=
      ex_sum _ _
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum pair).trans ?_)
    rw [sum_const, nsmul_eq_mul, ← hc, mul_div_assoc', div_le_iff₀ (pow_pos n0 3), mul_comm Cm]
    exact mul_le_mul_of_nonneg_right cle3 Cm0
  have EL : |ex (hostG h) (La A h j)| ≤ 4 * Cm := by
    have e : ex (hostG h) (La A h j) =
        1 / j * ∑ α ∈ cfg A h, (ex (hostG h) (me j (e1 h α)) + ex (hostG h) (me j (e2 h α))) := by
      have e0 : La A h j = fun σ => 1 / j * ∑ α ∈ cfg A h, (me j (e1 h α) σ + me j (e2 h α) σ) := rfl
      rw [e0, ex_const_mul, ex_sum]
      congr 1
      exact sum_congr rfl fun α _ => ex_add _ _
    have bsum : |∑ α ∈ cfg A h, (ex (hostG h) (me j (e1 h α)) + ex (hostG h) (me j (e2 h α)))| ≤
        c * (2 * (Cm / (n : ℝ) ^ 2)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun α hα => ?_).trans (le_of_eq (by
        rw [sum_const, nsmul_eq_mul])))
      refine (abs_add_le _ _).trans ?_
      have h1 := single _ (e1_mem hα)
      have h2 := single _ (e2_mem hα)
      linarith
    have q : 1 / j ≤ 2 / n := by
      rw [div_le_div_iff₀ j0 n0]; linarith
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 1 / j from div_nonneg zero_le_one j0.le)]
    refine (mul_le_mul q bsum (abs_nonneg _) (by positivity)).trans ?_
    have h1 : c * (2 * (Cm / (n : ℝ) ^ 2)) ≤ 2 * Cm * n := by
      have e1' : c * (2 * (Cm / (n : ℝ) ^ 2)) = 2 * Cm * (c / (n : ℝ) ^ 2) := by ring
      rw [e1']
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_iff₀ (pow_pos n0 2), ← pow_succ']; exact cle3
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  refine ⟨?_, EQ, EL⟩
  have ne' : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect gd.1) (by have := len; have := tn'; have := b.large; omega)
  have diag := fun α (hα : α ∈ cfg A h) => diag_term Cm0 nL j1 ne' single hα (pair α hα)
  have off := fun α (hα : α ∈ cfg A h) => off_row Cm0 R0 gd.1 tln lists a0 (by rw [len]) hc.symm hα
  have expand : ex (hostG h) (fun σ => Qa A h j σ ^ 2) = ∑ α ∈ cfg A h, ∑ β ∈ cfg A h, ex (hostG h) (fun σ =>
      me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ)) := by
    have e : (fun σ => Qa A h j σ ^ 2) = fun σ => ∑ α ∈ cfg A h, ∑ β ∈ cfg A h,
        me j (e1 h α) σ * me j (e2 h α) σ * (me j (e1 h β) σ * me j (e2 h β) σ) := by
      funext σ; unfold Qa; rw [sq, sum_mul_sum]
    rw [e, ex_sum]
    exact sum_congr rfl fun α _ => ex_sum _ _
  have base : c / j ^ 2 = ∑ α ∈ cfg A h, 1 / j ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_one_div]
  rw [expand, base, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (5 * Cm + 16) / (n : ℝ) ^ 3 + (2 * a * (Cm / (n : ℝ) ^ 4) +
      c * (Cm * Rn n / (n : ℝ) ^ 6) + 4 * (a * n) * (Cm / (n : ℝ) ^ 5) + 32 * n * (Cm / (n : ℝ) ^ 4)))
      fun α hα => ?_).trans ?_
  · rw [← add_sum_erase _ _ hα, add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add (diag α hα) ?_)
    exact (abs_sum_le_sum_abs _ _).trans (off α hα)
  rw [sum_const, nsmul_eq_mul, ← hc]
  have cn : c ≤ (n : ℝ) ^ 3 := cle3
  have s1 : c * ((5 * Cm + 16) / (n : ℝ) ^ 3) ≤ 5 * Cm + 16 := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos n0 3), mul_comm (5 * Cm + 16)]
    exact mul_le_mul_of_nonneg_right cn (by linarith)
  have s2 : c * (2 * a * (Cm / (n : ℝ) ^ 4)) ≤ 2 * Cm := by
    have h1 : c * (2 * a * (Cm / (n : ℝ) ^ 4)) ≤ (a * (n : ℝ) ^ 2) * (2 * a * (Cm / (n : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_right cle (mul_nonneg (by linarith) (div_nonneg Cm0 (by positivity)))
    have e : (a * (n : ℝ) ^ 2) * (2 * a * (Cm / (n : ℝ) ^ 4)) = 2 * Cm * (a / n) ^ 2 := by field_simp
    have h2 : (a / n) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg a0 n0.le) (by rw [div_le_one n0]; exact an)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Cm by linarith)
    linarith
  have s3 : c * (c * (Cm * Rn n / (n : ℝ) ^ 6)) ≤ Cm * Rn n := by
    have h1 : c * c ≤ (n : ℝ) ^ 6 := by
      refine (mul_le_mul cn cn c0 (by positivity)).trans (le_of_eq (by ring))
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (pow_pos n0 6), mul_comm (Cm * Rn n)]
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg Cm0 R0)
  have s4 : c * (4 * (a * n) * (Cm / (n : ℝ) ^ 5)) ≤ 4 * Cm := by
    have h1 : c * (4 * (a * n) * (Cm / (n : ℝ) ^ 5)) ≤ (a * (n : ℝ) ^ 2) * (4 * (a * n) * (Cm / (n : ℝ) ^ 5)) :=
      mul_le_mul_of_nonneg_right cle (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg a0 n0.le))
        (div_nonneg Cm0 (by positivity)))
    have e : (a * (n : ℝ) ^ 2) * (4 * (a * n) * (Cm / (n : ℝ) ^ 5)) = 4 * Cm * (a / n) ^ 2 := by field_simp
    have h2 : (a / n) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg a0 n0.le) (by rw [div_le_one n0]; exact an)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Cm by linarith)
    linarith
  have s5 : c * (32 * n * (Cm / (n : ℝ) ^ 4)) ≤ 32 * Cm := by
    have h1 : c * (32 * n * (Cm / (n : ℝ) ^ 4)) ≤ (n : ℝ) ^ 3 * (32 * n * (Cm / (n : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_right cn (mul_nonneg (by positivity) (div_nonneg Cm0 (by positivity)))
    have e : (n : ℝ) ^ 3 * (32 * n * (Cm / (n : ℝ) ^ 4)) = 32 * Cm := by field_simp
    linarith
  have r1 : 43 * Cm + 16 ≤ (43 * Cm + 16) * Rn n := le_mul_of_one_le_right (by linarith) R1
  have e : c * ((5 * Cm + 16) / (n : ℝ) ^ 3 + (2 * a * (Cm / (n : ℝ) ^ 4) + c * (Cm * Rn n / (n : ℝ) ^ 6) +
      4 * (a * n) * (Cm / (n : ℝ) ^ 5) + 32 * n * (Cm / (n : ℝ) ^ 4))) =
      c * ((5 * Cm + 16) / (n : ℝ) ^ 3) + c * (2 * a * (Cm / (n : ℝ) ^ 4)) + c * (c * (Cm * Rn n / (n : ℝ) ^ 6)) +
      c * (4 * (a * n) * (Cm / (n : ℝ) ^ 5)) + c * (32 * n * (Cm / (n : ℝ) ^ 4)) := by ring
  rw [e]
  nlinarith only [s1, s2, s3, s4, s5, r1]

end Intercalates.Cov
