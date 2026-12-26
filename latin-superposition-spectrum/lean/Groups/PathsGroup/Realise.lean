module

public import Groups.PathsGroup.Setup

/-!
# A choice without defect realises the operation
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem partRealise : PartRealise := by
  intro G _ _ _ I0
  obtain ⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩ := I0
  intro ω hω c hc good
  let I : Inp G := ⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩
  set L := 2 * m + 8 with hL
  set σ : Fin k → Fin 2 := fun l => sig (s l) with hσ
  set κ2 : Fin 2 → Fin 3 := fun x => x.castSucc with hκ2
  set xx : Fin k → G := fun l => pj (e l) (1 - σ l) with hxx
  set yy : Fin k → G := fun l => pj (f l) (1 - σ l) with hyy
  set uu : Fin k → G := fun l => pj (e l) (σ l) with huu
  set vv : Fin k → G := fun l => pj (f l) (σ l) with hvv
  set lam := I.lam ω with hlam
  set D : Fin k → Data G := I.D ω with hD
  set Sl := (Fin k × Fin 2) ⊕ (Fin k × Fin (L + 1)) with hSl
  set W : Sl → Fin 2 × G := Sum.elim (fun p => (1 - σ p.1, ![xx p.1, yy p.1] p.2))
    (fun p => (side (σ p.1) p.2.val, vert (D p.1) (c p.1) p.2.val)) with hW
  set OO : Finset (G × G) := I.OO ω c with hOO'
  set II : Finset (G × G) := I.II ω c with hII'
  have hOO : OO = univ.image fun p : Fin k × Fin (m + 4) => edge (D p.1) (c p.1) (2 * p.2.val) := rfl
  have hII : II = univ.image fun p : Fin k × Fin (m + 4) => edge (D p.1) (c p.1) (2 * p.2.val + 1) := rfl
  show Realises (grModel G) e f s OO II
  have vL : ∀ l, vert (D l) (c l) L = vv l := fun l => (mem_filter.1 (Fintype.mem_piFinset.1 hc l)).2
  obtain ⟨gW, gV⟩ : Function.Injective W ∧ Function.Injective (val D c) := good
  set nam : G × G → Fin 3 → G := PG.nam with hnam
  have na_eq : ∀ c κ, (grModel G).na c κ = nam c κ := fun _ _ => rfl
  have nam_pj : ∀ (p : G × G) (κ : Fin 2), nam p (κ2 κ) = pj p κ := by
    intro p κ
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) κ with q | q <;> simp [q, hκ2, hnam, PG.nam, pj]
  have sk : ∀ l, s l = κ2 (1 - σ l) := by
    intro l
    have two : s l = 0 ∨ s l = 1 := (show ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 by decide) _ (hs l)
    rcases two with q | q <;> simp [hσ, hκ2, sig, q]
  have side0 : ∀ x : Fin 2, side x 0 = x := fun x => rfl
  have sideL : ∀ x : Fin 2, side x L = x := fun x => by
    unfold side
    rw [if_pos (by omega)]
  have dLt : ∀ j : Fin (m + 5), j.val ≠ 0 → 2 * j.val - 1 < L + 1 ∧ 2 * j.val < L + 1 ∧ 2 * j.val - 2 < L + 1 := by
    intro j _
    have := j.isLt
    omega
  set vS : Fin k → (t : ℕ) → t < L + 1 → Sl := fun l t h => .inr (l, ⟨t, h⟩) with hvS
  set lS : Fin 2 → Fin k × Fin (m + 5) → Sl := fun κ p =>
    if κ = 1 - σ p.1 then
      (if h : p.2.val = 0 then .inl (p.1, 0) else vS p.1 (2 * p.2.val - 1) (dLt p.2 h).1)
    else (if h : p.2.val = 0 then vS p.1 0 (by omega) else vS p.1 (2 * p.2.val) (dLt p.2 h).2.1) with hlS
  set rS : Fin 2 → Fin k × Fin (m + 5) → Sl := fun κ p =>
    if κ = 1 - σ p.1 then
      (if h : p.2.val = 0 then .inl (p.1, 1) else vS p.1 (2 * p.2.val - 1) (dLt p.2 h).1)
    else (if h : p.2.val = 0 then vS p.1 L (by omega) else vS p.1 (2 * p.2.val - 2) (dLt p.2 h).2.2) with hrS
  set left : Fin k × Fin (m + 5) → G × G := fun p =>
    if p.2.val = 0 then e p.1 else edge (D p.1) (c p.1) (2 * p.2.val - 1) with hleft
  set right : Fin k × Fin (m + 5) → G × G := fun p =>
    if p.2.val = 0 then f p.1 else edge (D p.1) (c p.1) (2 * p.2.val - 2) with hright
  have other : ∀ (κ : Fin 2) (x : Fin 2), κ ≠ 1 - x → κ = x := by decide
  have side_odd : ∀ (x : Fin 2) t, t % 2 = 1 → side x t = 1 - x := fun x t h => by
    unfold side; rw [if_neg (by omega)]
  have side_even : ∀ (x : Fin 2) t, t % 2 = 0 → side x t = x := fun x t h => by
    unfold side; rw [if_pos h]
  have Wv : ∀ l t (h : t < L + 1), W (vS l t h) = (side (σ l) t, vert (D l) (c l) t) := fun _ _ _ => rfl
  have edge_name : ∀ l t (κ : Fin 2),
      pj (edge (D l) (c l) t) κ = if κ = side (σ l) t then vert (D l) (c l) t
        else vert (D l) (c l) (t + 1) := by
    intro l t κ
    have h := pj_edge (D l) (c l) t
    change pj _ (side (σ l) t) = _ ∧ pj _ (side (σ l) (t + 1)) = _ at h
    split_ifs with q
    · rw [q]; exact h.1
    · have : κ = side (σ l) (t + 1) := by
        rw [side_succ]
        exact (show ∀ a b : Fin 2, a ≠ b → a = 1 - b by decide) _ _ q
      rw [this]; exact h.2
  have nlS : ∀ (κ : Fin 2) p, W (lS κ p) = (κ, pj (left p) κ) := by
    rintro κ ⟨l, j⟩
    simp only [hlS, hleft]
    by_cases q : κ = 1 - σ l
    · rw [if_pos q]
      by_cases h : j.val = 0
      · rw [dif_pos h, if_pos h, q]; rfl
      · rw [dif_neg h, if_neg h, Wv, edge_name, side_odd _ _ (by omega), if_pos q, q]
    · rw [if_neg q]
      have q' := other _ _ q
      by_cases h : j.val = 0
      · rw [dif_pos h, if_pos h, Wv, side0, q']; rfl
      · rw [dif_neg h, if_neg h, Wv, side_even _ _ (by omega), edge_name, side_odd _ _ (by omega), if_neg q,
          show 2 * j.val - 1 + 1 = 2 * j.val by omega, q']
  have nrS : ∀ (κ : Fin 2) p, W (rS κ p) = (κ, pj (right p) κ) := by
    rintro κ ⟨l, j⟩
    simp only [hrS, hright]
    by_cases q : κ = 1 - σ l
    · rw [if_pos q]
      by_cases h : j.val = 0
      · rw [dif_pos h, if_pos h, q]; rfl
      · have ne : κ ≠ side (σ l) (2 * j.val - 2) := by
          rw [side_even _ _ (by omega), q]
          exact (show ∀ x : Fin 2, 1 - x ≠ x by decide) _
        rw [dif_neg h, if_neg h, Wv, side_odd _ _ (by omega), edge_name, if_neg ne,
          show 2 * j.val - 2 + 1 = 2 * j.val - 1 by omega, q]
    · rw [if_neg q]
      have q' := other _ _ q
      by_cases h : j.val = 0
      · rw [dif_pos h, if_pos h, Wv, sideL, vL, q']
      · rw [dif_neg h, if_neg h, Wv, side_even _ _ (by omega), edge_name, side_even _ _ (by omega), if_pos q', q']
  have vsinj : ∀ (l : Fin k) (t t' : ℕ) (h : t < L + 1) (h' : t' < L + 1), vS l t h = vS l t' h' → t = t' := by
    intro l t t' h h' q
    exact Fin.mk.inj (Prod.mk.inj (Sum.inr.inj q)).2
  have lS_fst : ∀ κ p, Sum.elim Prod.fst Prod.fst (lS κ p) = p.1 := by
    intro κ p
    simp only [hlS, hvS]
    split_ifs <;> rfl
  have rS_fst : ∀ κ p, Sum.elim Prod.fst Prod.fst (rS κ p) = p.1 := by
    intro κ p
    simp only [hrS, hvS]
    split_ifs <;> rfl
  have lS_inj : ∀ κ, Function.Injective (lS κ) := by
    rintro κ ⟨l, i⟩ ⟨l', j⟩ h
    have ll : l = l' := by
      have := congrArg (Sum.elim Prod.fst Prod.fst) h
      rwa [lS_fst, lS_fst] at this
    subst ll
    have ij : i.val = j.val := by
      simp only [hlS, hvS] at h
      have il := i.isLt
      have jl := j.isLt
      split_ifs at h
      all_goals first
        | omega
        | (have := vsinj _ _ _ _ _ h; omega)
        | exact absurd h (by simp [hvS])
    rw [Fin.ext ij]
  have rS_inj : ∀ κ, Function.Injective (rS κ) := by
    rintro κ ⟨l, i⟩ ⟨l', j⟩ h
    have ll : l = l' := by
      have := congrArg (Sum.elim Prod.fst Prod.fst) h
      rwa [rS_fst, rS_fst] at this
    subst ll
    have ij : i.val = j.val := by
      have il := i.isLt
      have jl := j.isLt
      simp only [hrS, hvS] at h
      have il := i.isLt
      have jl := j.isLt
      split_ifs at h
      all_goals first
        | omega
        | (have := vsinj _ _ _ _ _ h; omega)
        | exact absurd h (by simp [hvS])
    rw [Fin.ext ij]
  -- colours
  have lbij : Function.Bijective fun p : Fin k × Fin (m + 5) => ((p.1, lk m p.2) : Fin k × Sym m) := by
    have b := lk_bij meven m2
    refine ⟨fun a a' h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (b.1 h2)
    · obtain ⟨j, hj⟩ := b.2 q.2
      exact ⟨(q.1, j), Prod.ext rfl hj⟩
  set τ : Fin k × Sym m → Fin k × Sym m := fun q => (if q.2 = .inl 2 then Z.nxt q.1 else q.1, q.2) with hτ
  have nb : Function.Bijective Z.nxt := Finite.injective_iff_bijective.1 fun x y h =>
    Z.nxt_inj x (mem_univ _) y (mem_univ _) h
  have τinj : Function.Injective τ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2 : x = y := h2
    subst h2
    split_ifs at h1
    · exact Prod.ext (nb.1 h1) rfl
    · exact Prod.ext h1 rfl
  have rb : Function.Bijective fun p : Fin k × Fin (m + 5) => τ (p.1, rk m p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (τinj h)
      exact Prod.ext h1 ((rk_bij meven m2).1 h2)
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      congr 1; omega
  have colL : ∀ p, (left p).1 * (left p).2 = val D c (p.1, lk m p.2) := by
    rintro ⟨l, j⟩
    simp only [hleft]
    unfold lk
    by_cases h : j.val = 0
    · rw [if_pos h, if_pos h]; rfl
    · have jl := j.isLt
      rw [if_neg h, if_neg h, colour_edge, word_eq D Z.nxt (fun _ => rfl) c l m2]
      have ne : 2 * j.val - 1 ≠ m + 4 := by
        obtain ⟨r, hr⟩ := meven
        omega
      unfold tau
      rw [if_neg ne]
  have colR : ∀ p, (right p).1 * (right p).2 = val D c (τ (p.1, rk m p.2)) := by
    rintro ⟨l, j⟩
    simp only [hright]
    unfold rk
    by_cases h : j.val = 0
    · have e1 : τ (l, .inl 1) = (l, .inl 1) := by
        simp only [hτ]
        rw [if_neg (show (Sum.inl 1 : Sym m) ≠ .inl 2 from fun q => absurd (Sum.inl.inj q) (by decide))]
      rw [if_pos h, if_pos h, e1]; rfl
    · have jl := j.isLt
      rw [if_neg h, if_neg h, colour_edge, word_eq D Z.nxt (fun _ => rfl) c l m2]
      have iff : (2 * j.val - 2 = m + 4) ↔ kd m (2 * j.val - 2) = .inl 2 := by
        obtain ⟨r, hr⟩ := meven
        have lt : 2 * j.val - 2 < 2 * m + 8 := by omega
        rcases kd_cases m _ lt with ⟨i, e', cs⟩ | ⟨e', cs⟩ | ⟨e', cs⟩ | ⟨e', cs⟩ <;> rw [e']
        · refine ⟨fun q => ?_, fun q => absurd q (by simp)⟩
          have := i.isLt; omega
        · exact ⟨fun q => by omega, fun q => absurd (Sum.inl.inj q) (by decide)⟩
        · exact ⟨fun q => by omega, fun q => absurd (Sum.inl.inj q) (by decide)⟩
        · exact ⟨fun _ => rfl, fun _ => by omega⟩
      unfold tau
      simp only [hτ, iff]
  have colLinj : Function.Injective fun p => (left p).1 * (left p).2 := by
    intro a b h
    simp only [colL] at h
    exact lbij.1 (gV h)
  have colRinj : Function.Injective fun p => (right p).1 * (right p).2 := by
    intro a b h
    simp only [colR] at h
    exact rb.1 (gV h)
  have two3 : ∀ κ : Fin 3, κ = 2 ∨ ∃ x : Fin 2, κ = κ2 x := by
    intro κ
    have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases three κ with q | q | q
    · exact Or.inr ⟨0, q⟩
    · exact Or.inr ⟨1, q⟩
    · exact Or.inl q
  have injL : ∀ κ : Fin 3, Function.Injective fun p => nam (left p) κ := by
    intro κ a b h
    rcases two3 κ with rfl | ⟨x, rfl⟩
    · exact colLinj h
    · simp only [nam_pj] at h
      refine lS_inj x (gW ?_)
      rw [nlS, nlS, h]
  have injR : ∀ κ : Fin 3, Function.Injective fun p => nam (right p) κ := by
    intro κ a b h
    rcases two3 κ with rfl | ⟨x, rfl⟩
    · exact colRinj h
    · simp only [nam_pj] at h
      refine rS_inj x (gW ?_)
      rw [nrS, nrS, h]
  have matching : ∀ (g : Fin k × Fin (m + 5) → G × G), (∀ κ : Fin 3, Function.Injective fun p => nam (g p) κ) →
      (grModel G).Matching (univ.image g) ∧ ∀ v : (grModel G).Nam,
        (grModel G).deg (univ.image g) v = (univ.filter fun p => nam (g p) v.1 = v.2).card := by
    intro g ginj
    have gi : Function.Injective g := fun a b h => ginj 0 (show nam (g a) 0 = nam (g b) 0 by rw [h])
    have d : ∀ v : (grModel G).Nam, (grModel G).deg (univ.image g) v =
        (univ.filter fun p => nam (g p) v.1 = v.2).card := by
      intro v
      unfold Model.deg
      rw [filter_image, card_image_of_injective _ gi]
      rfl
    refine ⟨fun v => ?_, d⟩
    rw [d]
    exact card_le_one.2 fun a ha b hb => ginj v.1 ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have Lm' := matching left injL
  have Rm' := matching right injR
  have uL : univ.image e ∪ II = univ.image left := by
    ext q
    simp only [hII, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨l, h⟩ | ⟨⟨l, j⟩, h⟩)
      · exact ⟨(l, 0), h⟩
      · refine ⟨(l, j.succ), ?_⟩
        simp only [hleft, Fin.val_succ]
        rw [if_neg (by omega), show 2 * (j.val + 1) - 1 = 2 * j.val + 1 by omega]
        exact h
    · rintro ⟨⟨l, j⟩, h⟩
      refine Fin.cases (motive := fun j => left (l, j) = q → _) (fun h => ?_) (fun i h => ?_) j h
      · exact Or.inl ⟨l, h⟩
      · refine Or.inr ⟨(l, i), ?_⟩
        simp only [hleft, Fin.val_succ] at h
        rwa [if_neg (by omega), show 2 * (i.val + 1) - 1 = 2 * i.val + 1 by omega] at h
  have uR : univ.image f ∪ OO = univ.image right := by
    ext q
    simp only [hOO, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨l, h⟩ | ⟨⟨l, j⟩, h⟩)
      · exact ⟨(l, 0), h⟩
      · refine ⟨(l, j.succ), ?_⟩
        simp only [hright, Fin.val_succ]
        rw [if_neg (by omega), show 2 * (j.val + 1) - 2 = 2 * j.val by omega]
        exact h
    · rintro ⟨⟨l, j⟩, h⟩
      refine Fin.cases (motive := fun j => right (l, j) = q → _) (fun h => ?_) (fun i h => ?_) j h
      · exact Or.inl ⟨l, h⟩
      · refine Or.inr ⟨(l, i), ?_⟩
        simp only [hright, Fin.val_succ] at h
        rwa [if_neg (by omega), show 2 * (i.val + 1) - 2 = 2 * i.val by omega] at h
  have eI : ∀ q ∈ II, ∃ p : Fin k × Fin (m + 5), p.2.val ≠ 0 ∧ left p = q := by
    intro q hq
    obtain ⟨⟨l, j⟩, -, h⟩ := mem_image.1 hq
    refine ⟨(l, j.succ), by simp, ?_⟩
    simp only [hleft, Fin.val_succ]
    rw [if_neg (by omega), show 2 * (j.val + 1) - 1 = 2 * j.val + 1 by omega]
    exact h
  have eO : ∀ q ∈ OO, ∃ p : Fin k × Fin (m + 5), p.2.val ≠ 0 ∧ right p = q := by
    intro q hq
    obtain ⟨⟨l, j⟩, -, h⟩ := mem_image.1 hq
    refine ⟨(l, j.succ), by simp, ?_⟩
    simp only [hright, Fin.val_succ]
    rw [if_neg (by omega), show 2 * (j.val + 1) - 2 = 2 * j.val by omega]
    exact h
  have cross : ∀ a b : Fin k × Fin (m + 5), left a = right b → a.2.val ≠ 0 → b.2.val = 0 := by
    rintro ⟨l, i⟩ ⟨l', j⟩ h hi
    by_contra hj
    have eq : ∀ x : Fin 2, lS x (l, i) = rS x (l', j) := fun x => gW (by rw [nlS, nrS, h])
    have ll : l = l' := by
      have := congrArg (Sum.elim Prod.fst Prod.fst) (eq 0)
      rwa [lS_fst, rS_fst] at this
    subst ll
    have a := eq (1 - σ l)
    have b := eq (σ l)
    have ne : σ l ≠ 1 - σ l := (show ∀ x : Fin 2, x ≠ 1 - x by decide) _
    have hi : i.val ≠ 0 := hi
    have hj : j.val ≠ 0 := hj
    have il := i.isLt
    have jl := j.isLt
    have a' : vS l (2 * i.val - 1) (dLt i hi).1 = vS l (2 * j.val - 1) (dLt j hj).1 := by
      simpa only [hlS, hrS, if_true, dif_neg hi, dif_neg hj] using a
    have b' : vS l (2 * i.val) (dLt i hi).2.1 = vS l (2 * j.val - 2) (dLt j hj).2.2 := by
      simpa only [hlS, hrS, if_neg ne, dif_neg hi, dif_neg hj] using b
    have a'' := vsinj _ _ _ _ _ a'
    have b'' := vsinj _ _ _ _ _ b'
    omega
  have xin : ∀ l, e l ∉ OO := by
    intro l hl
    obtain ⟨⟨l', j⟩, hj, h⟩ := eO _ hl
    have q : rS (1 - σ l) (l', j) = lS (1 - σ l) (l, 0) := by
      refine gW ?_
      rw [nrS, nlS, h]
      simp [hleft]
    have ll : l' = l := by
      have := congrArg (Sum.elim Prod.fst Prod.fst) q
      rwa [rS_fst, lS_fst] at this
    subst ll
    have hj : j.val ≠ 0 := hj
    have x0 : lS (1 - σ l') (l', 0) = .inl (l', 0) := by simp [hlS]
    have x1 : rS (1 - σ l') (l', j) = vS l' (2 * j.val - 1) (dLt j hj).1 := by simp only [hrS, if_true]; exact dif_neg hj
    rw [x0, x1] at q
    exact Sum.inr_ne_inl q
  have yin : ∀ l, f l ∉ II := by
    intro l hl
    obtain ⟨⟨l', j⟩, hj, h⟩ := eI _ hl
    have q : lS (1 - σ l) (l', j) = rS (1 - σ l) (l, 0) := by
      refine gW ?_
      rw [nlS, nrS, h]
      simp [hright]
    have ll : l' = l := by
      have := congrArg (Sum.elim Prod.fst Prod.fst) q
      rwa [lS_fst, rS_fst] at this
    subst ll
    have hj : j.val ≠ 0 := hj
    have y0 : rS (1 - σ l') (l', 0) = .inl (l', 1) := by simp [hrS]
    have y1 : lS (1 - σ l') (l', j) = vS l' (2 * j.val - 1) (dLt j hj).1 := by simp only [hlS, if_true]; exact dif_neg hj
    rw [y0, y1] at q
    exact Sum.inr_ne_inl q
  have gl : Function.Injective left := fun a b h => injL 0 (show nam (left a) 0 = nam (left b) 0 by rw [h])
  have gr : Function.Injective right := fun a b h => injR 0 (show nam (right a) 0 = nam (right b) 0 by rw [h])
  refine ⟨?_, fun l => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro q hO hI
    obtain ⟨a, ha, h1⟩ := eI q hI
    obtain ⟨b, hb, h2⟩ := eO q hO
    exact hb (cross a b (h1.trans h2.symm) ha)
  · rw [mem_union, not_or]
    refine ⟨xin l, fun h => ?_⟩
    obtain ⟨a, ha, h1⟩ := eI _ h
    have : a = (l, 0) := gl (h1.trans (by simp [hleft]))
    exact ha (by rw [this]; rfl)
  · rw [mem_union, not_or]
    refine ⟨fun h => ?_, yin l⟩
    obtain ⟨a, ha, h1⟩ := eO _ h
    have : a = (l, 0) := gr (h1.trans (by simp [hright]))
    exact ha (by rw [this]; rfl)
  · rw [uL]; exact Lm'.1
  · rw [uR]; exact Rm'.1
  · intro v
    rw [uL, uR, Lm'.2, Rm'.2]
    have split : ∀ (g : Fin k × Fin (m + 5) → G × G),
        ((univ.filter fun p => nam (g p) v.1 = v.2).card : ℤ) =
          ∑ l, ∑ j, if nam (g (l, j)) v.1 = v.2 then (1 : ℤ) else 0 := by
      intro g
      rw [← Fintype.sum_prod_type' (f := fun l j => if nam (g (l, j)) v.1 = v.2 then (1 : ℤ) else 0), sum_boole]
    rw [split, split, ← sum_sub_distrib]
    rcases two3 v.1 with hv | ⟨x, hv⟩
    · have z : ∀ l, (((if v = (s l, (grModel G).na (e l) (s l)) then (1 : ℤ) else 0) -
          if v = (s l, (grModel G).na (f l) (s l)) then 1 else 0)) = 0 := by
        intro l
        have q : ∀ w, v ≠ (s l, w) := fun w h => hs l (by rw [← hv, h])
        rw [if_neg (q _), if_neg (q _), sub_self]
      rw [sum_congr rfl fun l _ => z l, sum_const_zero, sum_sub_distrib, sub_eq_zero]
      have count : ∀ (g : Fin k × Fin (m + 5) → G × G) (β : Fin k × Fin (m + 5) → Fin k × Sym m),
          Function.Bijective β → (∀ p, (g p).1 * (g p).2 = val D c (β p)) →
          ∑ l, ∑ j, (if nam (g (l, j)) v.1 = v.2 then (1 : ℤ) else 0) =
            ∑ q, if val D c q = v.2 then (1 : ℤ) else 0 := by
        intro g β bβ h
        rw [← Fintype.sum_prod_type' (f := fun l j => if nam (g (l, j)) v.1 = v.2 then (1 : ℤ) else 0),
          ← bβ.sum_comp fun q => if val D c q = v.2 then (1 : ℤ) else 0]
        refine sum_congr rfl fun p _ => ?_
        have e2 : nam (g p) v.1 = val D c (β p) := by rw [hv]; exact h p
        rw [e2]
      rw [count left _ lbij colL, count right _ rb colR]
    · have val_eq : ∀ (g : Fin k × Fin (m + 5) → G × G) (slot : Fin 2 → Fin k × Fin (m + 5) → Sl),
          (∀ κ p, W (slot κ p) = (κ, pj (g p) κ)) → ∀ p,
          (if nam (g p) v.1 = v.2 then (1 : ℤ) else 0) = if W (slot x p) = (x, v.2) then 1 else 0 := by
        intro g slot h p
        rw [h, hv, nam_pj]
        simp
      refine sum_congr rfl fun l _ => ?_
      simp only [val_eq left lS nlS, val_eq right rS nrS]
      have p1 : (grModel G).na (e l) (s l) = xx l := by rw [na_eq, sk l, nam_pj]
      have p2 : (grModel G).na (f l) (s l) = yy l := by rw [na_eq, sk l, nam_pj]
      rw [p1, p2]
      have this' : v.1 = s l ↔ x = 1 - σ l := by
        have inj2 : Function.Injective κ2 := fun a b h => Fin.castSucc_injective _ h
        rw [hv, sk l]; exact inj2.eq_iff
      have vx : (v = (s l, xx l)) = (x = 1 - σ l ∧ v.2 = xx l) := by
        apply propext; rw [Prod.ext_iff]; simp only [this']
      have vy : (v = (s l, yy l)) = (x = 1 - σ l ∧ v.2 = yy l) := by
        apply propext; rw [Prod.ext_iff]; simp only [this']
      simp only [vx, vy]
      rw [Fin.sum_univ_succ (fun j => if W (lS x (l, j)) = (x, v.2) then (1 : ℤ) else 0),
        Fin.sum_univ_succ (fun j => if W (rS x (l, j)) = (x, v.2) then (1 : ℤ) else 0)]
      have jl : ∀ i : Fin (m + 4), 2 * (i.val + 1) - 1 < L + 1 ∧ 2 * (i.val + 1) < L + 1 ∧
          2 * (i.val + 1) - 2 < L + 1 := fun i => by have := i.isLt; omega
      by_cases q : x = 1 - σ l
      · have a : lS x (l, 0) = .inl (l, 0) := by simp [hlS, q]
        have b : rS x (l, 0) = .inl (l, 1) := by simp [hrS, q]
        have same : ∀ i : Fin (m + 4), lS x (l, i.succ) = rS x (l, i.succ) := by
          intro i
          simp only [hlS, hrS, if_pos q, Fin.val_succ, Nat.succ_ne_zero, dif_neg, not_false_eq_true]
        have wx : W (.inl (l, 0)) = (x, xx l) := by rw [q]; rfl
        have wy : W (.inl (l, 1)) = (x, yy l) := by rw [q]; rfl
        rw [a, b, wx, wy, sum_congr rfl fun i _ => by rw [same i]]
        simp only [Prod.mk.injEq, true_and, q, eq_comm (a := v.2)]
        ring
      · rw [if_neg (show ¬(x = 1 - σ l ∧ v.2 = xx l) from fun h => q h.1),
          if_neg (show ¬(x = 1 - σ l ∧ v.2 = yy l) from fun h => q h.1), sub_self]
        set g : ℕ → ℤ := fun t => if h : t < L + 1 then
          (if W (vS l t h) = (x, v.2) then 1 else 0) else 0 with hg
        have gv : ∀ t (h : t < L + 1), g t = if W (vS l t h) = (x, v.2) then 1 else 0 := fun t h => dif_pos h
        have a : (if W (lS x (l, 0)) = (x, v.2) then (1 : ℤ) else 0) = g 0 := by
          have : lS x (l, 0) = vS l 0 (by omega) := by simp [hlS, q]
          rw [this, gv]
        have b : (if W (rS x (l, 0)) = (x, v.2) then (1 : ℤ) else 0) = g L := by
          have : rS x (l, 0) = vS l L (by omega) := by simp [hrS, q]
          rw [this, gv]
        have a' : ∀ i : Fin (m + 4), (if W (lS x (l, i.succ)) = (x, v.2) then (1 : ℤ) else 0) =
            g (2 * (i.val + 1)) := by
          intro i
          have : lS x (l, i.succ) = vS l (2 * (i.val + 1)) (jl i).2.1 := by
            simp only [hlS, if_neg q, Fin.val_succ, Nat.succ_ne_zero, dif_neg, not_false_eq_true]
          rw [this, gv]
        have b' : ∀ i : Fin (m + 4), (if W (rS x (l, i.succ)) = (x, v.2) then (1 : ℤ) else 0) =
            g (2 * i.val) := by
          intro i
          have : rS x (l, i.succ) = vS l (2 * (i.val + 1) - 2) (jl i).2.2 := by
            simp only [hrS, if_neg q, Fin.val_succ, Nat.succ_ne_zero, dif_neg, not_false_eq_true]
          rw [this, ← gv]
          congr 1
        rw [a, b, sum_congr rfl fun i _ => a' i, sum_congr rfl fun i _ => b' i]
        have s1 := Fin.sum_univ_succ (n := m + 4) fun j => g (2 * j.val)
        have s2 := Fin.sum_univ_castSucc (n := m + 4) fun j => g (2 * j.val)
        simp only [Fin.val_zero, Fin.val_succ, Nat.mul_zero] at s1
        simp only [Fin.val_castSucc, Fin.val_last] at s2
        have e3 : 2 * (m + 4) = L := by omega
        rw [e3] at s2
        omega

end Groups.PG
