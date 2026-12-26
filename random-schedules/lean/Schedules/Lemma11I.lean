module

public import Schedules.Lemma11H

/-!
# Lemma 11 (b): expectation over the history
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

/-- `E |V^A - E V^A| ≤ 4 · 10^6 N^{1.8}`. -/
theorem E_V_sub (b : Big N) (A : Finset ℕ) {k : ℕ} (hk : k ≤ N / 1000) :
    (qKern N).E k (fun h => |Vst A h - (qKern N).E k (Vst A) []|) [] ≤
      4000000 * Real.sqrt ((N : ℝ) ^ 3 * Rn N) := by
  obtain ⟨v, hv⟩ := lemma9 b A
  set vE := (qKern N).E k (Vst A) [] with hvE
  have h1 := hv k hk
  have h2 : |vE - v k| ≤ (qKern N).E k (fun h => |Vst A h - v k|) [] := by
    have e : vE - v k = (qKern N).E k (fun h => Vst A h - v k) [] := by
      rw [(qKern N).E_sub (F := ℝ), (qKern N).E_const, ← hvE]
    rw [e, abs_le]
    constructor
    · have := (qKern N).E_mono (n := k) (h := []) (f := fun h => -|Vst A h - v k|) (g := fun h => Vst A h - v k)
        (fun h _ => neg_abs_le _)
      rwa [(qKern N).E_neg (F := ℝ)] at this
    · exact (qKern N).E_mono fun h _ => le_abs_self _
  have tri : ∀ h : List (Perm (Fin N)), |Vst A h - vE| ≤ |Vst A h - v k| + |vE - v k| := by
    intro h
    rw [abs_sub_comm vE]
    exact abs_sub_le _ _ _
  refine ((qKern N).E_mono fun h _ => tri h).trans ?_
  rw [(qKern N).E_add, (qKern N).E_const]
  linarith

def CB (A A' : Finset ℕ) (κ : Fin 2 → Fin k) : Prop := (κ 0 : ℕ) ∈ A ∧ (κ 1 : ℕ) ∈ A' ∧ κ 0 ≠ κ 1

instance (A A' : Finset ℕ) : DecidablePred (CB (k := k) A A') := fun κ => by unfold CB; infer_instance

/-- Vertices `x, y, σ_i x, σ_i y`: the two edges used by `σ_i`, and crosswise by `σ_i'`. -/
def EB : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (1, 3), (0, 3), (1, 2)]

def χB : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem motif_B (A A' : Finset ℕ) : Motif k 4 (patI N k 4 2 (CB (k := k) A A')) (patH (N := N) (t := k) EB χB) := by
  refine motif_pat (by norm_num) (by decide) (by decide) fun κ c e e' ne q => ?_
  obtain ⟨-, -, a⟩ := c
  fin_cases e <;> fin_cases e' <;> first
    | exact absurd rfl ne
    | decide
    | exact absurd q a
    | exact absurd q.symm a

theorem Bch_le_motif {A A' : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = k) :
    Bch A A' h ≤ 4 * (motif (patI N k 4 2 (CB (k := k) A A')) (patH (N := N) (t := k) EB χB) h : ℝ) := by
  classical
  set I := patI N k 4 2 (CB (k := k) A A') with hI
  set F : ℕ × (Fin N × Fin N) → Finset (ℕ × (Fin N × Fin N)) := fun α =>
    (al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α' with hF
  set S := (al A h).filter fun α => (F α).Nonempty with hS
  have four : ∀ α ∈ al A h, ((F α).card : ℝ) ≤ 4 := by
    intro α hα
    obtain ⟨-, il, -, a1, a2⟩ := mem_al hα
    obtain ⟨ds, dc⟩ := diag_set (G := hostGraph h) (used_of_sched hh il) a1
    rcases (F α).eq_empty_or_nonempty with e | ⟨β, hβ⟩
    · rw [e]; simp
    obtain ⟨mβ, neβ, eβ⟩ := mem_filter.1 hβ
    have sub : F α ⊆ (univ.filter fun p' => eY (rnd h α.1) p' = eY (rnd h α.1) α.2).image
        (fun p' => (β.1, p')) := by
      intro α' hα'
      obtain ⟨m, ne, e⟩ := mem_filter.1 hα'
      obtain ⟨-, il', -, b1, b2⟩ := mem_al m
      have u' := used_of_sched hh il'
      have i' : α'.1 = β.1 := by
        have key : ∀ γ ∈ al A' h, γ.1 ≠ α.1 → es h α = es h γ → rnd h γ.1 α.2.1 = rnd h α.1 α.2.2 := by
          intro γ mγ neγ eγ
          obtain ⟨-, ig, -, -, -⟩ := mem_al mγ
          have ug := used_of_sched hh ig
          have ab := cY_apart (used_of_sched hh il) a1
          have ne2 : nrm α.2.1 α.2.2 ≠ nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) := fun q => ab.1 (by rw [q])
          have mem1 : nrm α.2.1 α.2.2 ∈ es h γ := by rw [← eγ]; exact mem_insert_self _ _
          have other : nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) ∈ es h γ := by
            rw [← eγ]; exact mem_insert_of_mem (mem_singleton_self _)
          have img : ∀ z ∈ verts (nrm γ.2.1 γ.2.2), rnd h γ.1 z ∈
              verts (nrm (rnd h γ.1 γ.2.1) (rnd h γ.1 γ.2.2)) := by
            intro z hz
            rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
          have img' : ∀ z ∈ verts (nrm (rnd h γ.1 γ.2.1) (rnd h γ.1 γ.2.2)), rnd h γ.1 z ∈
              verts (nrm γ.2.1 γ.2.2) := by
            intro z hz
            rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp [ug.inv]
          have v1 : α.2.1 ∈ verts (nrm α.2.1 α.2.2) := by rw [verts_nrm]; exact mem_insert_self _ _
          have s1 : rnd h γ.1 α.2.1 ∈ verts (nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)) := by
            simp only [es, eY, mem_insert, mem_singleton] at mem1 other
            rcases mem1 with p | p <;> rcases other with q | q
            · exact absurd (p.trans q.symm) ne2
            · rw [q]; exact img _ (p ▸ v1)
            · rw [q]; exact img' _ (p ▸ v1)
            · exact absurd (p.trans q.symm) ne2
          rw [verts_nrm, mem_insert, mem_singleton] at s1
          exact s1.resolve_left (rnd_ne hh ig il neγ _)
        have k1 := key α' m ne e
        have k2 := key β mβ neβ eβ
        obtain ⟨-, ib, -⟩ := mem_al mβ
        by_contra c
        exact rnd_ne hh il' ib c _ (k1.trans k2.symm)
      refine mem_image.2 ⟨α'.2, mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext i'.symm rfl⟩
      -- the pair of `α'` is one of the four orientations
      have m2 : nrm α'.2.1 α'.2.2 ∈ es h α := by rw [e]; exact mem_insert_self _ _
      have : α'.2 ∈ ({α.2, (α.2.2, α.2.1), (rnd h α.1 α.2.1, rnd h α.1 α.2.2),
          (rnd h α.1 α.2.2, rnd h α.1 α.2.1)} : Finset (Fin N × Fin N)) := by
        simp only [es, eY, mem_insert, mem_singleton] at m2 ⊢
        rcases m2 with m2 | m2 <;> rcases nrm_eq m2 with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl (Prod.ext p q)
        · exact Or.inr (Or.inl (Prod.ext p q))
        · exact Or.inr (Or.inr (Or.inl (Prod.ext p q)))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext p q)))
      rw [← ds] at this
      exact (mem_filter.1 this).2
    have := (card_le_card sub).trans card_image_le
    rw [ds, dc] at this
    exact_mod_cast this
  have B : Bch A A' h ≤ 4 * S.card := by
    have e : Bch A A' h = ∑ α ∈ S, ((F α).card : ℝ) := by
      unfold Bch
      rw [hS, sum_filter]
      refine sum_congr rfl fun α _ => ?_
      split_ifs with q
      · rfl
      · have : F α = ∅ := not_nonempty_iff_eq_empty.1 q
        show ((F α).card : ℝ) = 0
        rw [this]; simp
    rw [e]
    refine (sum_le_card_nsmul _ _ 4 fun α hα => four α (mem_filter.1 hα).1).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, mul_comm]
  refine B.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have card : S.card ≤ (I.filter fun p => ∀ c ∈ patH EB χB p, Holds c h).card := by
    set P := I.filter fun p => ∀ c ∈ patH EB χB p, Holds c h with hP
    set g : (Fin 2 → Fin k) × (Fin 4 → Fin N) → ℕ × (Fin N × Fin N) :=
      fun p => ((p.1 0 : ℕ), (p.2 0, p.2 1)) with hg
    have sub : S ⊆ P.image g := by
      intro α hα
      obtain ⟨mα, β, hβ⟩ := mem_filter.1 hα
      obtain ⟨mβ, neβ, eβ⟩ := mem_filter.1 hβ
      obtain ⟨iA, il, -, a1, a2⟩ := mem_al mα
      obtain ⟨iA', ig, -, -, -⟩ := mem_al mβ
      have ug := used_of_sched hh ig
      have u := used_of_sched hh il
      have ab := cY_apart u a1
      have ne2 : nrm α.2.1 α.2.2 ≠ nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) := fun q => ab.1 (by rw [q])
      have mem1 : nrm α.2.1 α.2.2 ∈ es h β := by rw [← eβ]; exact mem_insert_self _ _
      have other : nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) ∈ es h β := by
        rw [← eβ]; exact mem_insert_of_mem (mem_singleton_self _)
      have img : ∀ z ∈ verts (nrm β.2.1 β.2.2), rnd h β.1 z ∈
          verts (nrm (rnd h β.1 β.2.1) (rnd h β.1 β.2.2)) := by
        intro z hz
        rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      have img' : ∀ z ∈ verts (nrm (rnd h β.1 β.2.1) (rnd h β.1 β.2.2)), rnd h β.1 z ∈
          verts (nrm β.2.1 β.2.2) := by
        intro z hz
        rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp [ug.inv]
      have all : ∀ w ∈ verts (nrm α.2.1 α.2.2),
          rnd h β.1 w ∈ verts (nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)) := by
        intro w hw
        simp only [es, eY, mem_insert, mem_singleton] at mem1 other
        rcases mem1 with p | p <;> rcases other with q | q
        · exact absurd (p.trans q.symm) ne2
        · rw [q]; exact img _ (p ▸ hw)
        · rw [q]; exact img' _ (p ▸ hw)
        · exact absurd (p.trans q.symm) ne2
      have s1 := all α.2.1 (by rw [verts_nrm]; exact mem_insert_self _ _)
      have s2 := all α.2.2 (by rw [verts_nrm]; exact mem_insert_of_mem (mem_singleton_self _))
      rw [verts_nrm, mem_insert, mem_singleton] at s1 s2
      have r1 : rnd h β.1 α.2.1 = rnd h α.1 α.2.2 := s1.resolve_left (rnd_ne hh ig il neβ _)
      have r2 : rnd h β.1 α.2.2 = rnd h α.1 α.2.1 := s2.resolve_right (rnd_ne hh ig il neβ _)
      set κ : Fin 2 → Fin k := ![⟨α.1, hl ▸ il⟩, ⟨β.1, hl ▸ ig⟩] with hκ
      set v : Fin 4 → Fin N := ![α.2.1, α.2.2, rnd h α.1 α.2.1, rnd h α.1 α.2.2] with hv
      have pres : ∀ e, rnd h (κ (χB e)) (v (EB e).1) = v (EB e).2 := by
        intro e
        fin_cases e
        exacts [rfl, rfl, r1, r2]
      have cb : CB A A' κ := by
        refine ⟨(mem_filter.1 iA).2, (mem_filter.1 iA').2, fun q => neβ ?_⟩
        exact (congrArg Fin.val q).symm
      have inj : Function.Injective v := by
        have xy : α.2.1 ≠ α.2.2 := a1.ne
        have x1 : α.2.1 ≠ rnd h α.1 α.2.1 := (u.ne _).symm
        have y1 : α.2.2 ≠ rnd h α.1 α.2.2 := (u.ne _).symm
        have xty : α.2.1 ≠ rnd h α.1 α.2.2 := fun e => u.nadj α.2.2 (by rw [← e]; exact a1.symm)
        have ytx : α.2.2 ≠ rnd h α.1 α.2.1 := fun e => u.nadj α.2.1 (e ▸ a1)
        have txy : rnd h α.1 α.2.1 ≠ rnd h α.1 α.2.2 := fun e => xy ((rnd h α.1).injective e)
        intro a c e
        fin_cases a <;> fin_cases c <;> first
          | rfl
          | exact absurd e xy | exact absurd e.symm xy
          | exact absurd e x1 | exact absurd e.symm x1
          | exact absurd e y1 | exact absurd e.symm y1
          | exact absurd e xty | exact absurd e.symm xty
          | exact absurd e ytx | exact absurd e.symm ytx
          | exact absurd e txy | exact absurd e.symm txy
      refine mem_image.2 ⟨(κ, v), mem_filter.2 ⟨?_, (present_pat hh hl (κ, v)).2 pres⟩, rfl⟩
      rw [hI]
      unfold patI
      rw [mem_product, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, cb⟩, mem_univ _, inj⟩
    exact (card_le_card sub).trans card_image_le
  unfold motif
  exact_mod_cast card

theorem E_Bch_le (b : Big N) (A A' : Finset ℕ) {k : ℕ} (hk : k < N / 1000) :
    (qKern N).E k (Bch A A') [] ≤ 8 * (N : ℝ) ^ 2 / 1000000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  have s := sizes_of b hk.le
  have kN : 1000 * (k : ℝ) ≤ N := by exact_mod_cast (show 1000 * k ≤ N by omega)
  set I := patI N k 4 2 (CB (k := k) A A') with hI
  have le : (qKern N).E k (Bch A A') [] ≤ (qKern N).E k (fun h => 4 * (motif I (patH (N := N) (t := k) EB χB) h : ℝ)) [] :=
    E_mono_sched' s b.even fun h hl hh => Bch_le_motif hh hl
  rw [(qKern N).E_mul] at le
  have m := (abs_le.1 (abs_E_motif_sub_le (T := k) (r := 4) s b.even (motif_B (N := N) (k := k) A A') (by norm_num))).2
  rw [← hI] at m
  have card : (I.card : ℝ) / (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 / 1000000 := by
    rw [div_le_iff₀ (pow_pos hN0 4), hI, card_patI]
    have d : (N.descFactorial 4 : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast Nat.descFactorial_le_pow N 4
    have c : ((univ.filter (CB (k := k) A A')).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (univ.filter (CB (k := k) A A')).card ≤ k ^ 2 := (card_le_univ _).trans (by simp)
      exact_mod_cast this
    have c2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 1000000 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) (show (k : ℝ) ≤ N / 1000 by linarith) 2
      refine this.trans (le_of_eq (by ring))
    rw [Nat.cast_mul]
    exact mul_le_mul (c.trans c2) d (Nat.cast_nonneg _) (by positivity)
  have c0 : 0 ≤ (I.card : ℝ) / (N : ℝ) ^ 4 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0.le _)
  have e1 : 100000000 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; linarith
  have m2 := mul_le_mul_of_nonneg_right e1 c0
  have e : 8 * (N : ℝ) ^ 2 / 1000000 = 4 * (2 * ((N : ℝ) ^ 2 / 1000000)) := by ring
  rw [e]
  refine le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  linarith

/-- The conditional covariance of `Y^A` and `Y^A'`. -/
noncomputable def covY (A A' : Finset ℕ) (h : List (Perm (Fin N))) : ℝ :=
  ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) * (YA A' h σ - Bst A' h))

theorem YA_bounds (A : Finset ℕ) (h : List (Perm (Fin N))) (σ : Perm (Fin N)) :
    0 ≤ YA A h σ ∧ YA A h σ ≤ aA A h.length * N := by
  refine ⟨sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
  unfold YA
  refine (sum_le_card_nsmul _ _ (N : ℝ) fun i _ => Yst_le _ _).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, At_card]

theorem Bst_bounds (A : Finset ℕ) (h : List (Perm (Fin N))) : 0 ≤ Bst A h ∧ Bst A h ≤ aA A h.length * N := by
  rw [Bst_eq]
  have a0 : 0 ≤ aA A h.length * (N : ℝ) := mul_nonneg (aA_bounds A _).1 (Nat.cast_nonneg _)
  unfold ex
  rcases (pm (hostGraph h) univ).eq_empty_or_nonempty with e | ne
  · rw [e]; simpa using a0
  have c : (0 : ℝ) < (pm (hostGraph h) univ).card := by exact_mod_cast ne.card_pos
  refine ⟨div_nonneg (sum_nonneg fun σ _ => (YA_bounds A h σ).1) c.le, ?_⟩
  rw [div_le_iff₀ c]
  refine (sum_le_card_nsmul _ _ _ fun σ _ => (YA_bounds A h σ).2).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 1600000 in
/-- **Lemma 11 (b).** -/
theorem E_cov_le (b : Big N) (A A' : Finset ℕ) (AA : A = A' ∨ Disjoint A A') {k : ℕ} (hk : k < N / 1000) :
    (qKern N).E k (fun h => |covY A A' h - (if A = A' then 4 * aA A k else 0)|) [] ≤
      2000000000000000000000000000 * Rn N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hk.le
  have kN : 1000 * (k : ℝ) ≤ N := by exact_mod_cast (show 1000 * k ≤ N by omega)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have al1 : ∀ B : Finset ℕ, aA B k ≤ N / 1000 := fun B => (aA_bounds B _).2.trans (by linarith)
  set r := Real.sqrt N with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have rR : r ≤ R := by rw [hr]; exact Real.sqrt_le_iff.2 ⟨R0, NR⟩
  set V := (qKern N).E k (Vst A) [] with hV
  set g : List (Perm (Fin N)) → ℝ := fun h =>
    1000000000000000000000000000 * R + 400000000 / (N : ℝ) ^ 3 * r * (Dst A h + Dst A' h) +
      10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h +
      5 / (N : ℝ) ^ 2 * (|Vst A h - V| + |V - aA A k * (k : ℝ) ^ 2|) with hg
  have B0 : ∀ h : List (Perm (Fin N)), 0 ≤ Bch A A' h := fun h => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have g0 : ∀ h, 0 ≤ g h := by
    intro h
    have d := add_nonneg (Dst_nonneg A h) (Dst_nonneg A' h)
    have t2 : 0 ≤ 400000000 / (N : ℝ) ^ 3 * r * (Dst A h + Dst A' h) :=
      mul_nonneg (mul_nonneg (by positivity) r0) d
    have t3 : 0 ≤ 10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h := mul_nonneg (by positivity) (B0 h)
    have t4 : 0 ≤ 5 / (N : ℝ) ^ 2 * (|Vst A h - V| + |V - aA A k * (k : ℝ) ^ 2|) :=
      mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simp only [hg]; linarith
  have good : ∀ h : List (Perm (Fin N)), h.length = k → Good N h →
      |covY A A' h - (if A = A' then 4 * aA A k else 0)| ≤ g h := by
    intro h hl gd
    have c := cov_good b A A' AA h (hl ▸ hk) gd
    rw [hl, ← hR, ← hr] at c
    refine c.trans ?_
    simp only [hg]
    refine add_le_add le_rfl ?_
    have tri := abs_sub_le (Vst A h) V (aA A k * (k : ℝ) ^ 2)
    split_ifs
    · refine le_of_eq_of_le (show _ = 5 / (N : ℝ) ^ 2 * |Vst A h - aA A k * (k : ℝ) ^ 2| by ring)
        (mul_le_mul_of_nonneg_left tri (by positivity))
    · exact mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  set K : ℝ := (N : ℝ) ^ 4 with hK
  have bad : ∀ h : List (Perm (Fin N)), h.length = k → Sched h →
      |covY A A' h - (if A = A' then 4 * aA A k else 0)| ≤ K := by
    intro h hl hh
    have bd : ∀ (B : Finset ℕ) (σ : Perm (Fin N)), |YA B h σ - Bst B h| ≤ (N : ℝ) ^ 2 / 1000 := by
      intro B σ
      have y := YA_bounds B h σ
      have z := Bst_bounds B h
      have : aA B h.length * N ≤ (N : ℝ) ^ 2 / 1000 := by
        rw [hl]
        refine (mul_le_mul_of_nonneg_right (al1 B) hN0.le).trans (le_of_eq (by ring))
      rw [abs_le]; constructor <;> linarith [y.1, y.2, z.1, z.2]
    have c : |covY A A' h| ≤ (N : ℝ) ^ 4 / 1000000 := by
      unfold covY ex
      rcases (pm (hostGraph h) univ).eq_empty_or_nonempty with e | ne
      · rw [e]; simp only [sum_empty, zero_div, abs_zero]; positivity
      have cp : (0 : ℝ) < (pm (hostGraph h) univ).card := by exact_mod_cast ne.card_pos
      rw [abs_div, abs_of_pos cp, div_le_iff₀ cp]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((N : ℝ) ^ 4 / 1000000) fun σ _ => ?_).trans
        (le_of_eq (by rw [nsmul_eq_mul, mul_comm])))
      rw [abs_mul]
      refine (mul_le_mul (bd A σ) (bd A' σ) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have d : |(if A = A' then 4 * aA A k else 0)| ≤ N := by
      split_ifs
      · rw [abs_of_nonneg (mul_nonneg (by norm_num) (aA_bounds A k).1)]
        linarith [al1 A]
      · rw [abs_zero]; exact hN0.le
    have N4 : (N : ℝ) ≤ (N : ℝ) ^ 4 / 2 := by
      have p : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have m := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ N by linarith) hN0.le
      nlinarith
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
    refine (abs_sub _ _).trans ((add_le_add c d).trans ?_)
    rw [hK]; linarith
  have main := E_good_le b hk.le (fun h => |covY A A' h - (if A = A' then 4 * aA A k else 0)|) g K (by positivity)
    g0 good bad
  refine main.trans ?_
  have tiny : K * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) b.tiny
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have ED : ∀ B : Finset ℕ, (qKern N).E k (Dst B) [] ≤ 5 * (N : ℝ) ^ 3 := fun B => by
    have d := E_D_le B s b.even
    change (qKern N).E k (Dst B) [] ≤ _ at d
    exact d
  have EB' := E_Bch_le b A A' hk
  have EV : (qKern N).E k (fun h => |Vst A h - V|) [] ≤ 4000000 * Real.sqrt ((N : ℝ) ^ 3 * R) := E_V_sub b A hk.le
  have Sb : Real.sqrt ((N : ℝ) ^ 3 * R) ≤ (N : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨sq_nonneg _, ?_⟩
    have := mul_le_mul_of_nonneg_left RN (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity)
    refine this.trans (le_of_eq (by ring))
  have EV2 : |V - aA A k * (k : ℝ) ^ 2| ≤ (N : ℝ) ^ 2 := by
    refine (abs_E_Vst A s b.even).trans ?_
    have a0 := (aA_bounds A k).1
    have m := mul_le_mul (al1 A) (show (k : ℝ) + 1 ≤ N / 500 by linarith) (by linarith) (by positivity)
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have e : (N : ℝ) / 1000 * (N / 500) = (N : ℝ) ^ 2 / 500000 := by ring
    linarith
  have Eg : (qKern N).E k g [] ≤ 1000000000000000000000000000 * R +
      400000000 / (N : ℝ) ^ 3 * r * (5 * (N : ℝ) ^ 3 + 5 * (N : ℝ) ^ 3) +
      10 ^ 13 / (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / 1000000) +
      5 / (N : ℝ) ^ 2 * (4000000 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
    have e : g = fun h => 1000000000000000000000000000 * R + (400000000 / (N : ℝ) ^ 3 * r * (Dst A h + Dst A' h) +
        (10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h +
          5 / (N : ℝ) ^ 2 * (|Vst A h - V| + |V - aA A k * (k : ℝ) ^ 2|))) := by
      funext h; simp only [hg]; ring
    rw [e]
    simp only [(qKern N).E_add, (qKern N).E_mul, (qKern N).E_const]
    have c1 : (0 : ℝ) ≤ 400000000 / (N : ℝ) ^ 3 * r := mul_nonneg (by positivity) r0
    have a1 := mul_le_mul_of_nonneg_left (add_le_add (ED A) (ED A')) c1
    have a2 := mul_le_mul_of_nonneg_left EB' (show (0 : ℝ) ≤ 10 ^ 13 / (N : ℝ) ^ 2 by positivity)
    have a3 := mul_le_mul_of_nonneg_left (add_le_add (EV.trans (mul_le_mul_of_nonneg_left Sb (by norm_num))) EV2)
      (show (0 : ℝ) ≤ 5 / (N : ℝ) ^ 2 by positivity)
    linarith
  have e2 : 400000000 / (N : ℝ) ^ 3 * r * (5 * (N : ℝ) ^ 3 + 5 * (N : ℝ) ^ 3) = 4000000000 * r := by
    field_simp; ring
  have e3 : 10 ^ 13 / (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / 1000000) = 80000000 := by field_simp; norm_num
  have e4 : 5 / (N : ℝ) ^ 2 * (4000000 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2) = 20000005 := by field_simp; ring
  rw [e2, e3, e4] at Eg
  linarith

end Schedules
