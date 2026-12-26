module

public import Schedules.Lemma9A
public import Schedules.Rec

/-!
# Lemma 9: the estimate (5) on `c_A`, and the second moment of one `Y`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

theorem holds_nrm {h : List (Perm (Fin N))} (hh : Sched h) {i : ℕ} (hi : i < h.length) (u v : Fin N) :
    Holds (i, nrm u v) h ↔ rnd h i u = v :=
  nrm_holds (rnd_matching hh hi).2 u v

theorem nrm_lt {u v : Fin N} (uv : u ≠ v) : (nrm u v).1 < (nrm u v).2 := by
  unfold nrm
  split_ifs with q
  · exact q
  · exact lt_of_le_of_ne (not_lt.1 q) uv.symm

theorem nrm_eq {a b c d : Fin N} (h : nrm a b = nrm c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold nrm at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem apart_nrm {a b c d : Fin N} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Apart2 (nrm a b) (nrm c d) := by
  unfold nrm Apart2
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- The motifs counted by `c_A(x, y)`. -/
def Ic (N k : ℕ) (A : Finset ℕ) (x y : Fin N) : Finset ((ℕ × ℕ) × (Fin N × Fin N)) :=
  ((((range k).filter (· ∈ A)) ×ˢ range k).filter fun p => p.2 ≠ p.1) ×ˢ
    ((univ \ {x, y}) ×ˢ (univ \ {x, y})).filter fun p => p.1 ≠ p.2

def Hc (x y : Fin N) (p : (ℕ × ℕ) × (Fin N × Fin N)) : Finset (Cons N) :=
  {(p.1.1, nrm x p.2.1), (p.1.1, nrm y p.2.2), (p.1.2, nrm p.2.1 p.2.2)}

theorem mem_Ic {A : Finset ℕ} {x y : Fin N} {p : (ℕ × ℕ) × (Fin N × Fin N)} (hp : p ∈ Ic N k A x y) :
    p.1.1 < k ∧ p.1.1 ∈ A ∧ p.1.2 < k ∧ p.1.2 ≠ p.1.1 ∧ p.2.1 ≠ x ∧ p.2.1 ≠ y ∧ p.2.2 ≠ x ∧ p.2.2 ≠ y ∧
      p.2.1 ≠ p.2.2 := by
  simp only [Ic, mem_product, mem_filter, mem_range, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or,
    true_and] at hp
  exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2.1.1.1, hp.2.1.1.2, hp.2.1.2.1, hp.2.1.2.2, hp.2.2⟩

theorem motif_c {A : Finset ℕ} {x y : Fin N} (xy : x ≠ y) (s : Sizes N k) :
    Motif k 3 (Ic N k A x y) (Hc x y) := by
  have edges3 : ∀ p ∈ Ic N k A x y, Apart2 (nrm x p.2.1) (nrm y p.2.2) ∧ nrm p.2.1 p.2.2 ≠ nrm x p.2.1 ∧
      nrm p.2.1 p.2.2 ≠ nrm y p.2.2 := by
    intro p hp
    obtain ⟨-, -, -, -, zx, zy, wx, wy, zw⟩ := mem_Ic hp
    refine ⟨apart_nrm xy wx.symm zy zw, fun q => ?_, fun q => ?_⟩
    · rcases nrm_eq q with ⟨a, -⟩ | ⟨-, b⟩
      exacts [zx a, wx b]
    · rcases nrm_eq q with ⟨a, -⟩ | ⟨-, b⟩
      exacts [zy a, wy b]
  have lt3 : ∀ p ∈ Ic N k A x y, ∀ c ∈ Hc x y p, c.2.1 < c.2.2 := by
    intro p hp c hc
    obtain ⟨-, -, -, -, zx, zy, wx, wy, zw⟩ := mem_Ic hp
    simp only [Hc, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [nrm_lt zx.symm, nrm_lt wy.symm, nrm_lt zw]
  refine ⟨fun p hp => ⟨lt3 p hp, fun c hc c' hc' ne => ?_⟩, fun p hp => ?_, fun p hp r => ?_, fun p hp c hc => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := edges3 p hp
    obtain ⟨-, -, -, li, -⟩ := mem_Ic hp
    have ne12 : nrm x p.2.1 ≠ nrm y p.2.2 := fun q => e1.1 (by rw [q])
    simp only [Hc, mem_insert, mem_singleton] at hc hc'
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl ne
      | exact ⟨ne12, fun _ => e1⟩
      | exact ⟨ne12.symm, fun _ => apart2_symm e1⟩
      | exact ⟨e2, fun q => absurd q li⟩
      | exact ⟨e2.symm, fun q => absurd q.symm li⟩
      | exact ⟨e3, fun q => absurd q li⟩
      | exact ⟨e3.symm, fun q => absurd q.symm li⟩
  · obtain ⟨e1, e2, e3⟩ := edges3 p hp
    obtain ⟨-, -, -, li, -⟩ := mem_Ic hp
    have ne12 : nrm x p.2.1 ≠ nrm y p.2.2 := fun q => e1.1 (by rw [q])
    unfold Hc
    rw [card_insert_of_notMem, card_pair]
    · exact fun q => li (congrArg Prod.fst q).symm
    · simp only [mem_insert, mem_singleton, not_or, Prod.mk.injEq, not_and]
      exact ⟨fun _ => ne12, fun q => absurd q.symm li⟩
  · obtain ⟨-, -, -, li, -⟩ := mem_Ic hp
    by_cases q : r = p.1.1
    · refine le_trans (card_le_card (t := {(p.1.1, nrm x p.2.1), (p.1.1, nrm y p.2.2)}) fun c hc => ?_) card_le_two
      obtain ⟨hc, cr⟩ := mem_filter.1 hc
      simp only [Hc, mem_insert, mem_singleton] at hc ⊢
      rcases hc with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, absurd (cr.trans q) li]
    · refine le_trans (card_le_card (t := {(p.1.2, nrm p.2.1 p.2.2)}) fun c hc => ?_) (by simp)
      obtain ⟨hc, cr⟩ := mem_filter.1 hc
      simp only [Hc, mem_insert, mem_singleton] at hc ⊢
      rcases hc with rfl | rfl | rfl
      exacts [absurd cr.symm q, absurd cr.symm q, rfl]
  · obtain ⟨il, -, ll, -⟩ := mem_Ic hp
    simp only [Hc, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [il, il, ll]

theorem sat_c {A : Finset ℕ} {x y : Fin N} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = k)
    {p : (ℕ × ℕ) × (Fin N × Fin N)} (hp : p ∈ Ic N k A x y) (sat : ∀ c ∈ Hc x y p, Holds c h) :
    rnd h p.1.1 x = p.2.1 ∧ rnd h p.1.1 y = p.2.2 ∧ rnd h p.1.2 p.2.1 = p.2.2 := by
  obtain ⟨il, -, ll, -⟩ := mem_Ic hp
  subst hl
  refine ⟨(holds_nrm hh il _ _).1 (sat _ ?_), (holds_nrm hh il _ _).1 (sat _ ?_), (holds_nrm hh ll _ _).1 (sat _ ?_)⟩
  all_goals simp [Hc]

/-- On the host, `c_A(x, y)` is a number of motifs. -/
theorem wA_eq_motif {A : Finset ℕ} {x y : Fin N} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = k)
    (a : (hostGraph h).Adj x y) : wA A h x y = (motif (Ic N k A x y) (Hc x y) h : ℝ) := by
  have e : wA A h x y = ((At A h).filter fun i => rnd h i y ∈ fN (hostGraph h) (rnd h i x)).card := by
    unfold wA; simp only [fm_apply]; rw [sum_boole]
  rw [e]
  congr 1
  symm
  unfold motif
  refine card_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun i hi => ?_)
  · obtain ⟨m, sat⟩ := mem_filter.1 hp
    obtain ⟨il, iA, ll, -⟩ := mem_Ic m
    obtain ⟨s1, s2, s3⟩ := sat_c hh hl m sat
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (hl ▸ il), iA⟩, ?_⟩
    rw [s1, s2]
    exact (mem_fN_host hh).2 ⟨_, rnd_mem (hl ▸ ll), s3⟩
  · obtain ⟨m, sat⟩ := mem_filter.1 hp
    obtain ⟨m', sat'⟩ := mem_filter.1 hq
    obtain ⟨s1, s2, s3⟩ := sat_c hh hl m sat
    obtain ⟨s1', s2', s3'⟩ := sat_c hh hl m' sat'
    obtain ⟨-, -, ll, -⟩ := mem_Ic m
    obtain ⟨-, -, ll', -⟩ := mem_Ic m'
    have z : p.2.1 = q.2.1 := by rw [← s1, ← s1', e]
    have w : p.2.2 = q.2.2 := by rw [← s2, ← s2', e]
    have l : p.1.2 = q.1.2 := by
      by_contra ne
      exact rnd_ne hh (hl ▸ ll) (hl ▸ ll') ne p.2.1 (by rw [s3, z, s3', w])
    exact Prod.ext (Prod.ext e l) (Prod.ext z w)
  · obtain ⟨hi, f⟩ := mem_filter.1 hi
    obtain ⟨ir, iA⟩ := mem_filter.1 hi
    have il : i < h.length := mem_range.1 ir
    obtain ⟨σ, hσ, q⟩ := (mem_fN_host hh).1 f
    obtain ⟨l, ll, le⟩ := List.getElem_of_mem hσ
    have rl : rnd h l = σ := by unfold rnd; rw [List.getD_eq_getElem _ _ ll, le]
    have M := rnd_matching hh il
    have xy : x ≠ y := a.ne
    have ny : rnd h i x ≠ y := fun c => a.2 _ (rnd_mem il) |>.1 c
    have nx : rnd h i y ≠ x := fun c => a.2 _ (rnd_mem il) |>.2 c
    have zw : rnd h i x ≠ rnd h i y := fun c => xy ((rnd h i).injective c)
    have li : l ≠ i := by
      intro c
      rw [← rl, c, M.2] at q
      exact nx q.symm
    refine ⟨((i, l), (rnd h i x, rnd h i y)), mem_filter.2 ⟨?_, fun c hc => ?_⟩, rfl⟩
    · simp only [Ic, mem_product, mem_filter, mem_range, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or,
        true_and]
      exact ⟨⟨⟨⟨hl ▸ il, iA⟩, hl ▸ ll⟩, li⟩, ⟨⟨M.1 x, ny⟩, ⟨nx, M.1 y⟩⟩, zw⟩
    · simp only [Hc, mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact (holds_nrm hh il _ _).2 rfl
      · exact (holds_nrm hh il _ _).2 rfl
      · exact (holds_nrm hh ll _ _).2 (by rw [rl, q])

/-- At most two present motifs share a coloured edge with a given present one. -/
theorem share_c {A : Finset ℕ} {x y : Fin N} (xy : x ≠ y) {h : List (Perm (Fin N))} (hl : h.length = k)
    (hh : Sched h) (p : (ℕ × ℕ) × (Fin N × Fin N)) (hp : p ∈ Ic N k A x y) (sat : ∀ c ∈ Hc x y p, Holds c h) :
    (((Ic N k A x y).filter fun p' => (∀ c ∈ Hc x y p', Holds c h) ∧ ¬Disjoint (Hc x y p) (Hc x y p')).card : ℝ) ≤
      2 := by
  obtain ⟨il, -, ll, li, zx, zy, wx, wy, zw⟩ := mem_Ic hp
  obtain ⟨s1, s2, s3⟩ := sat_c hh hl hp sat
  set S := (Ic N k A x y).filter fun p' => (∀ c ∈ Hc x y p', Holds c h) ∧ ¬Disjoint (Hc x y p) (Hc x y p') with hS
  -- a present motif is determined by its first round
  have det : Set.InjOn (fun p' : (ℕ × ℕ) × (Fin N × Fin N) => p'.1.1) (S : Set _) := by
    intro a ha b hb e
    obtain ⟨ma, sa, -⟩ := mem_filter.1 ha
    obtain ⟨mb, sb, -⟩ := mem_filter.1 hb
    obtain ⟨a1, a2, a3⟩ := sat_c hh hl ma sa
    obtain ⟨b1, b2, b3⟩ := sat_c hh hl mb sb
    obtain ⟨-, -, al, -⟩ := mem_Ic ma
    obtain ⟨-, -, bl, -⟩ := mem_Ic mb
    simp only at e
    have z : a.2.1 = b.2.1 := by rw [← a1, ← b1, e]
    have w : a.2.2 = b.2.2 := by rw [← a2, ← b2, e]
    have l : a.1.2 = b.1.2 := by
      by_contra ne
      exact rnd_ne hh (hl ▸ al) (hl ▸ bl) ne a.2.1 (by rw [a3, z, b3, w])
    exact Prod.ext (Prod.ext e l) (Prod.ext z w)
  -- the first round of a sharing motif
  set J := (range k).filter (fun i => rnd h i x = p.2.2) with hJ
  have image : S.image (fun p' => p'.1.1) ⊆ insert p.1.1 J := by
    intro i hi
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hi
    obtain ⟨m', s', nd⟩ := mem_filter.1 hp'
    obtain ⟨il', -, ll', li', zx', zy', wx', wy', zw'⟩ := mem_Ic m'
    obtain ⟨a1, a2, a3⟩ := sat_c hh hl m' s'
    obtain ⟨c, c1, c2⟩ := not_disjoint_iff.1 nd
    rw [mem_insert, hJ, mem_filter, mem_range]
    simp only [Hc, mem_insert, mem_singleton] at c1 c2
    rcases c1 with rfl | rfl | rfl <;> rcases c2 with q | q | q <;> simp only [Prod.mk.injEq] at q <;>
      obtain ⟨qr, qe⟩ := q <;> rcases nrm_eq qe with ⟨u, v⟩ | ⟨u, v⟩
    all_goals try (first
      | exact Or.inl qr.symm
      | exact absurd u xy
      | exact absurd u xy.symm
      | exact absurd u.symm zx'
      | exact absurd u.symm zy'
      | exact absurd u.symm wx'
      | exact absurd u.symm wy'
      | exact absurd v.symm zx'
      | exact absurd v.symm zy'
      | exact absurd v.symm wx'
      | exact absurd v.symm wy'
      | exact absurd u zx
      | exact absurd u zy
      | exact absurd u wx
      | exact absurd u wy
      | exact absurd v zx
      | exact absurd v zy
      | exact absurd v wx
      | exact absurd v wy)
    -- the common edge is the third one of both
    · exact Or.inl (by
        by_contra ne
        exact rnd_ne hh (hl ▸ il') (hl ▸ il) ne x (by rw [a1, s1, u]))
    · exact Or.inr ⟨il', by rw [a1, v]⟩
  have J1 : J.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2⟩ := mem_filter.1 ha
    obtain ⟨b1, b2⟩ := mem_filter.1 hb
    by_contra ne
    exact rnd_ne hh (hl ▸ mem_range.1 a1) (hl ▸ mem_range.1 b1) ne x (a2.trans b2.symm)
  have : S.card ≤ 2 := by
    rw [← card_image_of_injOn det]
    exact (card_le_card image).trans ((card_insert_le _ _).trans (by omega))
  exact_mod_cast this

theorem card_Ic (A : Finset ℕ) {x y : Fin N} (xy : x ≠ y) (N3 : 3 ≤ N) :
    ((Ic N k A x y).card : ℝ) = ((range k).filter (· ∈ A)).card * ((k : ℝ) - 1) * ((N - 2) * (N - 3)) := by
  set J := (range k).filter (· ∈ A) with hJ
  have off : ∀ {α : Type} [DecidableEq α] (s : Finset α), ((s ×ˢ s).filter fun p => p.1 ≠ p.2) = s.offDiag := by
    intro α _ s; ext p; simp [mem_offDiag, and_assoc]
  have c1 : (((J ×ˢ range k).filter fun p => p.2 ≠ p.1).card : ℝ) = J.card * ((k : ℝ) - 1) := by
    have sub : J ⊆ range k := filter_subset _ _
    have e : ((J ×ˢ range k).filter fun p => p.2 ≠ p.1).card = ∑ i ∈ J, ((range k).erase i).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter, filter_ne']
    rw [e]
    have : ∀ i ∈ J, ((range k).erase i).card = k - 1 := fun i hi => by
      rw [card_erase_of_mem (sub hi), card_range]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos k with q | q
    · have : J = ∅ := by rw [hJ, q]; rfl
      simp [this]
    · push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
  have c2 : (((((univ : Finset (Fin N)) \ {x, y}) ×ˢ (univ \ {x, y})).filter fun p => p.1 ≠ p.2).card : ℝ) =
      (N - 2) * (N - 3) := by
    have c : ((univ : Finset (Fin N)) \ {x, y}).card = N - 2 := by
      rw [card_univ_diff, Fintype.card_fin, card_pair xy]
    rw [off, offDiag_card, c]
    have : (N - 2) * (N - 2) - (N - 2) = (N - 2) * (N - 3) := by
      rw [show N - 3 = (N - 2) - 1 by omega, Nat.mul_sub_one]
    rw [this]
    push_cast [Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_sub (show 3 ≤ N by omega)]
    ring
  unfold Ic
  rw [← hJ, card_product]
  push_cast
  rw [c1, c2]

/-- Second moment of `c_A(x, y) - a t / N`. -/
theorem E_motif_c_le {A : Finset ℕ} {x y : Fin N} (xy : x ≠ y) (s : Sizes N k) (hev : Even N) :
    (qKern N).E k (fun h => ((motif (Ic N k A x y) (Hc x y) h : ℝ) -
      ((range k).filter (· ∈ A)).card * ((k : ℝ) / N)) ^ 2) [] ≤ 5 * N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (k : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have N3 : 3 ≤ N := by have := s.large; omega
  set I := Ic N k A x y with hI
  set H := Hc (N := N) x y with hH
  set a := ((range k).filter (· ∈ A)).card with ha
  have ak : (a : ℝ) ≤ k := by
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  set μ := (I.card : ℝ) / (N : ℝ) ^ 3 with hμ
  have v := E_motif_sq_le (T := k) (r := 3) s hev (motif_c (A := A) xy s) (by norm_num) (M := 2) (by norm_num)
    (fun h hl hh p hp sat => share_c (A := A) xy hl hh p hp sat)
  rw [← hI, ← hH, ← hμ] at v
  have Icard : (I.card : ℝ) = a * ((k : ℝ) - 1) * ((N - 2) * (N - 3)) := card_Ic A xy N3
  have μ0 : 0 ≤ μ := by positivity
  have akk : (a : ℝ) * ((k : ℝ) - 1) ≤ a * k := mul_le_mul_of_nonneg_left (by linarith) a0
  have ak0 : 0 ≤ (a : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with q | q
    · have : a = 0 := by rw [ha, q]; rfl
      rw [this]; simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast q
      exact mul_nonneg a0 (by linarith)
  have μle : μ ≤ N / 1000000 := by
    have n2 : (2 : ℝ) ≤ N := by linarith
    have n3 : (3 : ℝ) ≤ N := by linarith
    have p : ((N : ℝ) - 2) * (N - 3) ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) hN0.le
    have k1 : (a : ℝ) * ((k : ℝ) - 1) ≤ (N : ℝ) ^ 2 / 1000000 := by
      refine akk.trans ?_
      have := mul_le_mul (ak.trans (show (k : ℝ) ≤ N / 1000 by linarith)) (show (k : ℝ) ≤ N / 1000 by linarith) k0
        (by positivity)
      refine this.trans (le_of_eq (by ring))
    rw [hμ, Icard, div_le_iff₀ (pow_pos hN0 3)]
    have := mul_le_mul k1 p (mul_nonneg (by linarith) (by linarith)) (by positivity)
    refine this.trans (le_of_eq (by ring))
  have close : |μ - a * ((k : ℝ) / N)| ≤ 1 / 100 := by
    have e : μ - a * ((k : ℝ) / N) = -((a : ℝ) / N) * (1 + ((k : ℝ) - 1) * (5 * N - 6) / (N : ℝ) ^ 2) := by
      rw [hμ, Icard]; field_simp; ring
    have aN : (a : ℝ) / N ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have aN0 : 0 ≤ (a : ℝ) / N := by positivity
    have inner : |1 + ((k : ℝ) - 1) * (5 * N - 6) / (N : ℝ) ^ 2| ≤ 2 := by
      have q : |((k : ℝ) - 1) * (5 * N - 6) / (N : ℝ) ^ 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (pow_pos hN0 2), div_le_one (pow_pos hN0 2), abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ 5 * N - 6 by linarith)]
        have b : |(k : ℝ) - 1| ≤ N / 5 := by rw [abs_le]; constructor <;> linarith
        have := mul_le_mul b (show 5 * (N : ℝ) - 6 ≤ 5 * N by linarith) (by linarith) (by positivity)
        refine this.trans (le_of_eq (by ring))
      have := abs_add_le (1 : ℝ) (((k : ℝ) - 1) * (5 * N - 6) / (N : ℝ) ^ 2)
      rw [abs_one] at this
      linarith
    rw [e, abs_mul, abs_neg, abs_of_nonneg aN0]
    refine (mul_le_mul aN inner (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have var : (qKern N).E k (fun h => ((motif I H h : ℝ) - μ) ^ 2) [] ≤ 2 * N := by
    refine v.trans ?_
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ μ0 μle 2)
      (show (0 : ℝ) ≤ 400000000 / N by positivity)
    have e : 400000000 / (N : ℝ) * ((N : ℝ) / 1000000) ^ 2 = N / 2500 := by field_simp; ring
    rw [e] at b
    linarith
  have split : ∀ h : List (Perm (Fin N)), ((motif I H h : ℝ) - a * ((k : ℝ) / N)) ^ 2 ≤
      2 * ((motif I H h : ℝ) - μ) ^ 2 + 1 := by
    intro h
    have s2 : (μ - a * ((k : ℝ) / N)) ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) close 2
      rw [sq_abs] at this
      exact this.trans (by norm_num)
    nlinarith [sq_nonneg (((motif I H h : ℝ) - μ) - (μ - a * ((k : ℝ) / N)))]
  refine ((qKern N).E_mono fun h _ => split h).trans ?_
  rw [(qKern N).E_add, (qKern N).E_mul, (qKern N).E_const]
  linarith

/-- **Estimate (5)**, on all pairs. -/
theorem E_D_le (A : Finset ℕ) (s : Sizes N k) (hev : Even N) :
    (qKern N).E k (fun h => ∑ x, ∑ y, gi (hostGraph h) x y *
      (wA A h x y - (At A h).card * ((h.length : ℝ) / N)) ^ 2) [] ≤ 5 * (N : ℝ) ^ 3 := by
  set D : List (Perm (Fin N)) → ℝ := fun h => ∑ x, ∑ y, if x ≠ y then
    ((motif (Ic N k A x y) (Hc x y) h : ℝ) - ((range k).filter (· ∈ A)).card * ((k : ℝ) / N)) ^ 2 else 0 with hD
  have le : (qKern N).E k (fun h => ∑ x, ∑ y, gi (hostGraph h) x y *
      (wA A h x y - (At A h).card * ((h.length : ℝ) / N)) ^ 2) [] ≤ (qKern N).E k D [] := by
    refine E_mono_sched' s hev fun h hl hh => ?_
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold gi
    split_ifs with a ne ne
    · rw [one_mul, wA_eq_motif hh hl a, show At A h = (range k).filter (· ∈ A) by rw [At, hl], hl]
    · exact absurd a.ne ne
    · rw [zero_mul]; exact sq_nonneg _
    · rw [zero_mul]
  refine le.trans ?_
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [hD, (qKern N).E_sum]
  have row : ∀ x : Fin N, (qKern N).E k (fun h => ∑ y, if x ≠ y then
      ((motif (Ic N k A x y) (Hc x y) h : ℝ) - ((range k).filter (· ∈ A)).card * ((k : ℝ) / N)) ^ 2 else 0) [] ≤
      (N : ℝ) * (5 * N) := by
    intro x
    rw [(qKern N).E_sum]
    have each : ∀ y ∈ (univ : Finset (Fin N)), (qKern N).E k (fun h => if x ≠ y then
        ((motif (Ic N k A x y) (Hc x y) h : ℝ) - ((range k).filter (· ∈ A)).card * ((k : ℝ) / N)) ^ 2 else 0) [] ≤
        5 * N := by
      intro y _
      by_cases q : x ≠ y
      · simp only [if_pos q]; exact E_motif_c_le q s hev
      · simp only [if_neg q]
        rw [(qKern N).E_const]; positivity
    refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ fun x _ => row x).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Schedules
