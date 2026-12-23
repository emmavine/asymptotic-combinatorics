module

public import RibbonTilings.Walks
public import RibbonTilings.Rectangle

/-!
# The closing lemma

Every exponential rate of legal histories is reached by rectangles (the proposition of the article on moving bands inside rectangles).
-/

@[expose] public section

open scoped Real Topology
open List Finset Filter

namespace RibbonTilings

variable {n : ℕ}

/-! ## Words as lists -/

/-- The word `0 1 … (n-1)` repeated `m` times. -/
def block (n m : ℕ) : List (Fin n) := (List.replicate m (finRange n)).flatten

lemma length_block (n m : ℕ) : (block n m).length = n * m := by
  simp [block, Nat.mul_comm]

lemma count_block (n m : ℕ) (r : Fin n) : (block n m).count r = m := by
  unfold block
  rw [count_flatten, map_replicate, sum_replicate,
    count_eq_one_of_mem (nodup_finRange n) (mem_finRange r)]
  simp

lemma block_add (n a b : ℕ) : block n (a + b) = block n a ++ block n b := by
  unfold block
  rw [replicate_add, flatten_append]

lemma getElem_block (n m : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < (block n m).length) :
    ((block n m)[j]).val = j % n := by
  induction m generalizing j with
  | zero => simp [block] at hj
  | succ m ih =>
    have e : block n (m + 1) = finRange n ++ block n m := by
      unfold block; rw [replicate_succ, flatten_cons]
    have hj' : j < (finRange n ++ block n m).length := e ▸ hj
    rw [getElem_of_eq e hj, getElem_append]
    split_ifs with h
    · rw [getElem_finRange]
      simp only [length_finRange] at h
      simp [Nat.mod_eq_of_lt h]
    · simp only [length_finRange] at h
      rw [ih]
      simp only [length_finRange]
      exact (Nat.mod_eq_sub_mod (by omega)).symm

/-- Number of occurrences of a colour in a word. -/
lemma count_ofFn {N : ℕ} (w : Fin N → Fin n) (r : Fin n) :
    (ofFn w).count r = (univ.filter fun j => w j = r).card := by
  rw [ofFn_eq_map, count_eq_countP, countP_map]
  have : ((univ.filter fun j => w j = r) : Finset (Fin N)).card
      = (finRange N).countP (fun j => w j == r) := by
    rw [countP_eq_length_filter]
    have nd : ((finRange N).filter fun j => w j == r).Nodup := (nodup_finRange N).filter _
    rw [← toFinset_card_of_nodup nd]
    congr 1
    ext j
    simp
  rw [this]
  rfl

/-- A legal step between balanced words, on lists. -/
lemma LS_of_legalStep {m : ℕ} {d : Bool} {a : Fin n} {w w' : BWord n m} (hw : Balanced w)
    (hw' : Balanced w') (h : LegalStep d a.val w w') : LS d a.val (ofFn w) (ofFn w') := by
  obtain ⟨f, hc, hs, hm⟩ := h
  refine ⟨by simp, ?_⟩
  set P : Fin (n * m) → Bool := fun j => decide ((w j).val ≠ a.val) with hP
  set P' : Fin (n * m) → Bool := fun j => decide ((w' j).val ≠ a.val) with hP'
  have sv : ∀ u : BWord n m, survL a.val (ofFn u)
      = ((finRange (n * m)).filter fun j => decide ((u j).val ≠ a.val)).map fun j => (u j, j.val) := by
    intro u
    have e : (ofFn u).zipIdx = (finRange (n * m)).map fun j => (u j, j.val) := by
      refine ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    unfold survL
    rw [e, filter_map]
    rfl
  rw [sv, sv]
  set l := (finRange (n * m)).filter P with hl
  set l' := (finRange (n * m)).filter P' with hl'
  have sorted : ∀ Q : Fin (n * m) → Bool, ((finRange (n * m)).filter Q).Pairwise (· < ·) :=
    fun Q => (pairwise_lt_finRange _).filter _
  have memP : ∀ j, j ∈ l ↔ (w j).val ≠ a.val := by simp [hl, hP]
  have memP' : ∀ j, j ∈ l' ↔ (w' j).val ≠ a.val := by simp [hl', hP']
  have maps : ∀ j, (w j).val ≠ a.val → (w' (f j)).val ≠ a.val := fun j hj => by
    rw [hc j hj]; exact hj
  have ml : (l.map f).Pairwise (· < ·) := by
    rw [pairwise_map]
    refine (sorted P).imp_of_mem fun hx hy hxy => ?_
    exact hm ((memP _).1 hx) ((memP _).1 hy) hxy
  have len : ∀ u : BWord n m, Balanced u →
      ((finRange (n * m)).filter fun j => decide ((u j).val ≠ a.val)).length = n * m - m := by
    intro u hu
    have nd : ((finRange (n * m)).filter fun j => decide ((u j).val ≠ a.val)).Nodup :=
      (nodup_finRange _).filter _
    rw [← toFinset_card_of_nodup nd]
    have : ((finRange (n * m)).filter fun j => decide ((u j).val ≠ a.val)).toFinset
        = (univ.filter fun j => u j = a)ᶜ := by
      ext j
      simp [Fin.val_inj]
    rw [this, card_compl, hu a, Fintype.card_fin]
  have e : l.map f = l' := by
    have nd : (l.map f).Nodup := ml.imp fun h => h.ne
    have sub : l.map f ⊆ l' := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      exact (memP' _).2 (maps j ((memP j).1 hj))
    have perm : (l.map f).Perm l' := by
      refine (nd.subperm sub).perm_of_length_le ?_
      rw [length_map, hl, hl', hP, hP', len w hw, len w' hw']
    exact perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) ml (sorted P')
  rw [← e, List.map_map]
  refine forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun j hj => ?_))
  have hj' := (memP j).1 hj
  exact ⟨(Fin.ext (hc j hj')).symm, hs j hj'⟩

/-! ## Gathering the pieces -/

lemma LS_flatten {d : Bool} {a : ℕ} {J : ℕ} (u v : Fin J → List (Fin n))
    (h : ∀ j, LS d a (u j) (v j)) : LS d a (ofFn u).flatten (ofFn v).flatten := by
  induction J with
  | zero => simpa using LS.refl d a ([] : List (Fin n))
  | succ J ih =>
    rw [ofFn_succ, ofFn_succ, flatten_cons, flatten_cons]
    exact (h 0).append (ih _ _ fun j => h j.succ)

/-- A band which moves by one cell, between the two parts of the reservoir. -/
lemma LS_shift {a : ℕ} (A C X X' : List (Fin n)) (c : Fin n) (hc : c.val = a) (h : LS true a X X') :
    LS false a (A ++ X ++ (C ++ [c])) (c :: A ++ X' ++ C) := by
  refine ⟨by simp [h.1]; omega, ?_⟩
  have s1 : survL a [c] = [] := by simp [survL, zipIdx_cons, hc]
  have l1 : survL a (A ++ X ++ (C ++ [c])) = survL a A
      ++ (survL a X).map (fun p => (p.1, p.2 + A.length))
      ++ (survL a C).map (fun p => (p.1, p.2 + (A ++ X).length)) := by
    rw [survL_append, survL_append, survL_append a C, s1, map_nil, append_nil]
  have l2 : survL a (c :: A ++ X' ++ C) = (survL a A).map (fun p => (p.1, p.2 + 1))
      ++ (survL a X').map (fun p => (p.1, p.2 + (A.length + 1)))
      ++ (survL a C).map (fun p => (p.1, p.2 + (A.length + 1 + X'.length))) := by
    rw [survL_append, survL_append]
    have e : c :: A = [c] ++ A := rfl
    rw [e, survL_append a [c] A, s1, nil_append]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) ?_
    all_goals exact map_congr_left fun p _ => Prod.ext rfl (by simp; try omega)
  rw [l1, l2]
  refine rel_append (rel_append ?_ ?_) ?_
  · exact forall₂_map_right_iff.2 (forall₂_same.2 fun p _ => ⟨rfl, by simp⟩)
  · refine forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (h.2.imp ?_))
    rintro p q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [if_true] at h2
    simp only [Bool.false_eq_true, if_false]
    omega
  · refine forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun p _ => ⟨rfl, ?_⟩))
    simp only [Bool.false_eq_true, if_false, length_append, h.1]
    omega

/-- Colours of the steps with `δ = 1` among the first `i` steps. -/
def moves (hn : 0 < n) (δ : ℕ → Bool) (i : ℕ) : List (Fin n) :=
  ((List.range i).filter fun k => δ k).map fun k => ⟨k % n, Nat.mod_lt _ hn⟩

lemma moves_succ (hn : 0 < n) (δ : ℕ → Bool) (i : ℕ) :
    moves hn δ (i + 1) = moves hn δ i ++ if δ i then [⟨i % n, Nat.mod_lt _ hn⟩] else [] := by
  unfold moves
  rw [List.range_succ, filter_append, map_append]
  cases h : δ i <;> simp [h]

lemma moves_add (hn : 0 < n) (δ : ℕ → Bool) {L : ℕ} (hL : n ∣ L) (hp : ∀ k, δ (L + k) = δ k)
    (i : ℕ) : moves hn δ (L + i) = moves hn δ L ++ moves hn δ i := by
  unfold moves
  rw [List.range_add, filter_append, map_append, filter_map, List.map_map]
  congr 1
  have e : (fun k => δ k) ∘ (fun x => L + x) = fun k => δ k := funext hp
  rw [e]
  refine map_congr_left fun k _ => ?_
  refine Fin.ext ?_
  show (L + k) % n = k % n
  obtain ⟨q, rfl⟩ := hL
  rw [Nat.mul_add_mod]

/-- **The strip.** `J` bands run side by side while the reservoir turns around them. -/
lemma walk_strip (hn : 0 < n) {J T : ℕ} (δ : ℕ → Bool) (B : ℕ → Fin J → List (Fin n))
    (hB : ∀ j, Walk δ T fun i => B i j) :
    Walk (fun _ => false) T fun i =>
      (moves hn δ T).reverse.drop ((moves hn δ T).length - (moves hn δ i).length)
        ++ (ofFn (B i)).flatten
        ++ (moves hn δ T).reverse.take ((moves hn δ T).length - (moves hn δ i).length) := by
  intro i hi
  set R := (moves hn δ T).reverse with hR
  set len := (moves hn δ T).length with hlen
  set s := (moves hn δ i).length with hs
  have band := LS_flatten (B i) (B (i + 1)) fun j => hB j i hi
  simp only
  rw [← hs]
  cases hd : δ i
  · have e : (moves hn δ (i + 1)).length = s := by
      rw [moves_succ, hd]; simp [hs]
    rw [e]
    rw [hd] at band
    exact ((LS.refl false _ _).append band).append (LS.refl false _ _)
  · rw [hd] at band
    have e : (moves hn δ (i + 1)).length = s + 1 := by
      rw [moves_succ, hd]; simp [hs]
    rw [e]
    set c : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩ with hc
    -- the moves up to `T` begin with the moves up to `i` followed by `c`
    have pre : moves hn δ (i + 1) <+: moves hn δ T := by
      unfold moves
      refine (IsPrefix.filter _ ?_).map _
      obtain ⟨d, hd'⟩ : ∃ d, T = i + 1 + d := ⟨T - (i + 1), by omega⟩
      rw [hd']; exact ⟨_, List.range_add.symm⟩
    obtain ⟨rest, hrest⟩ := pre
    rw [moves_succ, hd, if_pos rfl, ← hc] at hrest
    have Rv : R = rest.reverse ++ c :: (moves hn δ i).reverse := by
      rw [hR, ← hrest]; simp
    have ll : len - s = rest.length + 1 := by
      rw [hlen, ← hrest]; simp [hs]
    have ll' : len - (s + 1) = rest.length := by omega
    have t1 : R.take (len - s) = rest.reverse ++ [c] := by
      rw [ll, Rv]
      have e1 : rest.reverse ++ c :: (moves hn δ i).reverse
          = (rest.reverse ++ [c]) ++ (moves hn δ i).reverse := by simp
      rw [e1, take_left' (by simp)]
    have d1 : R.drop (len - s) = (moves hn δ i).reverse := by
      rw [ll, Rv]
      have e1 : rest.reverse ++ c :: (moves hn δ i).reverse
          = (rest.reverse ++ [c]) ++ (moves hn δ i).reverse := by simp
      rw [e1, drop_left' (by simp)]
    have t2 : R.take (len - (s + 1)) = rest.reverse := by
      rw [ll', Rv, take_left' (by simp)]
    have d2 : R.drop (len - (s + 1)) = c :: (moves hn δ i).reverse := by
      rw [ll', Rv, drop_left' (by simp)]
    rw [t1, d1, t2, d2]
    exact LS_shift _ _ _ _ c rfl band

/-! ## The period -/

/-- A period: go from `v` to the initial word of a history, follow it, come back, and do the same
with a reflected history. -/
def period {α : Type*} (c t : ℕ) (p1 h1 p2 p3 h2 p4 : ℕ → α) : ℕ → α :=
  glue c p1 (glue t h1 (glue c p2 (glue c p3 (glue t h2 p4))))

lemma walk_period {c t : ℕ} (hc : n ∣ c) (ht : n ∣ t) {δ : ℕ → Bool}
    {p1 h1 p2 p3 h2 p4 : ℕ → List (Fin n)}
    (w1 : Walk (fun _ => false) c p1) (wh1 : Walk δ t h1) (w2 : Walk (fun _ => false) c p2)
    (w3 : Walk (fun _ => false) c p3) (wh2 : Walk δ t h2) (w4 : Walk (fun _ => false) c p4)
    (e1 : p1 c = h1 0) (e2 : h1 t = p2 0) (e3 : p2 c = p3 0) (e4 : p3 c = (h2 0).reverse)
    (e5 : (h2 t).reverse = p4 0) :
    Walk (period c t (fun _ => false) δ (fun _ => false) (fun _ => false) (fun i => !δ i)
        fun _ => false) (c + (t + (c + (c + (t + c)))))
      (period c t p1 h1 p2 p3 (fun i => (h2 i).reverse) p4) := by
  have z : ∀ (T : ℕ) (f g : ℕ → List (Fin n)), f T = g 0 → glue T f g 0 = f 0 :=
    fun T f g e => glue_le e (Nat.zero_le _)
  have s5 := wh2.reverse.glue w4 e5 ht
  have s4 := w3.glue s5 (e4.trans (z t (fun i => (h2 i).reverse) p4 e5).symm) hc
  have z4 : glue c p3 (glue t (fun i => (h2 i).reverse) p4) 0 = p3 0 :=
    z _ _ _ (e4.trans (z t (fun i => (h2 i).reverse) p4 e5).symm)
  have s3 := w2.glue s4 (e3.trans z4.symm) hc
  have z3 : glue c p2 (glue c p3 (glue t (fun i => (h2 i).reverse) p4)) 0 = p2 0 :=
    z _ _ _ (e3.trans z4.symm)
  have s2 := wh1.glue s3 (e2.trans z3.symm) ht
  have z2 : glue t h1 (glue c p2 (glue c p3 (glue t (fun i => (h2 i).reverse) p4))) 0 = h1 0 :=
    z _ _ _ (e2.trans z3.symm)
  exact w1.glue s2 (e1.trans z2.symm) hc

/-! ## Assembly -/

lemma mu_nonneg (n : ℕ) : 0 ≤ mu n := by
  refine Real.sSup_nonneg fun x hx => ?_
  obtain ⟨a, b, -, -, rfl⟩ := hx
  unfold entropyPerTile
  refine div_nonneg ?_ (by positivity)
  exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two)

/-- Many loops in a band of width `n M` give a lower bound for `μ_n`. -/
lemma le_mu_of_loops {M T : ℕ} (hn : 0 < n) (hM : 0 < M) (hT : 0 < T) (hdiv : n ∣ T) (N : ℕ)
    (hN : 0 < N) (hloops : ∀ r, N ^ r ≤ (loops n M hn (r * T)).card) :
    Real.log N / (M * T) ≤ mu n * Real.log 2 := by
  obtain ⟨τ, rfl⟩ := hdiv
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have bound : ∀ r : ℕ, 0 < r →
      (r : ℝ) * Real.log N ≤ mu n * Real.log 2 * (M * (n * M + r * (n * τ) + 3 * n) / n * n) := by
    intro r hr
    set R := rect (n * M) (height n M (r * τ)) with hR
    have h1 : N ^ r ≤ tilingCount n R := by
      refine (hloops r).trans ?_
      have e : r * (n * τ) = n * (r * τ) := by ring
      rw [e]
      exact card_loops_le n M (r * τ) hn
    have hpos : 0 < tilingCount n R := lt_of_lt_of_le (pow_pos hN r) h1
    have card : R.card = (n * M) * height n M (r * τ) := by
      rw [hR, rect, card_product, Int.card_Ico, Int.card_Ico, sub_zero, sub_zero,
        Int.toNat_natCast, Int.toNat_natCast]
    have hh : 0 < height n M (r * τ) := by unfold height; omega
    have Rne : R.Nonempty := by
      rw [← card_pos, card]
      exact Nat.mul_pos (Nat.mul_pos hn hM) hh
    have h2 : entropyPerTile n R ≤ mu n := by
      refine le_csSup ?_ ⟨n * M, height n M (r * τ), Rne, hpos, rfl⟩
      exact (bddAbove_regionValues n hn).mono (rectValues_subset n)
    have e : (R.card : ℝ) / n = M * (height n M (r * τ)) := by
      rw [card]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    unfold entropyPerTile Real.logb at h2
    have hh' : (0 : ℝ) < height n M (r * τ) := by exact_mod_cast hh
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [e, div_le_iff₀ (mul_pos hM' hh'), div_le_iff₀ l2] at h2
    have h3 : (r : ℝ) * Real.log N ≤ Real.log (tilingCount n R) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (pow_pos (by exact_mod_cast hN) r) ?_
      exact_mod_cast h1
    refine h3.trans (h2.trans_eq ?_)
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold height
    push_cast
    field_simp
  -- let the number of loops grow
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : (0 : ℝ) < τ := by
    have : 0 < τ := Nat.pos_of_mul_pos_left hT
    exact_mod_cast this
  have lim : Tendsto (fun r : ℕ => mu n * Real.log 2 * (M * (n * τ))
        + mu n * Real.log 2 * (M * (n * M + 3 * n)) * (1 / r)) atTop
      (𝓝 (mu n * Real.log 2 * (M * (n * τ)))) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (mu n * Real.log 2 * (M * (n * M + 3 * n)))
    simpa using this.const_add (mu n * Real.log 2 * (M * (n * τ)))
  have key : Real.log N ≤ mu n * Real.log 2 * (M * (n * τ)) := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have := bound r hr
    refine le_of_mul_le_mul_left (this.trans_eq ?_) hr'
    field_simp
    ring
  rw [div_le_iff₀ (mul_pos hM' (by push_cast; exact mul_pos hn' hτ))]
  push_cast
  exact key

/-- Sequences of steps with `δ = 0` from the vertical word to itself are loops. -/
lemma card_le_loops {M T : ℕ} (hn : 0 < n) {α : Type*} (S : Finset α) (f : α → ℕ → List (Fin n))
    (hw : ∀ x ∈ S, Walk (fun _ => false) T (f x))
    (h0 : ∀ x ∈ S, f x 0 = block n M) (hT : ∀ x ∈ S, f x T = block n M)
    (hlen : ∀ x ∈ S, ∀ i ≤ T, (f x i).length = n * M ∧ ∀ r, (f x i).count r = M)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ≤ T, f x i = f y i) → x = y) :
    S.card ≤ (loops n M hn T).card := by
  classical
  set g : α → Fin (T + 1) → BWord n M := fun x i j => ((f x i.val)[j.val]?).getD ⟨0, hn⟩ with hg
  have of : ∀ x ∈ S, ∀ i : Fin (T + 1), ofFn (g x i) = f x i.val := by
    intro x hx i
    have l := (hlen x hx i.val (by omega)).1
    refine ext_getElem (by rw [length_ofFn, l]) fun j h1 h2 => ?_
    rw [List.getElem_ofFn]
    simp only [hg]
    rw [getElem?_eq_getElem h2, Option.getD_some]
  have vert : ∀ x ∈ S, ∀ i : Fin (T + 1), f x i.val = block n M → g x i = vword n M hn := by
    intro x hx i h
    apply ofFn_injective
    rw [of x hx, h]
    refine ext_getElem (by rw [length_block, length_ofFn]) fun j h1 h2 => ?_
    rw [List.getElem_ofFn]
    exact Fin.ext (getElem_block n M hn j h1)
  refine card_le_card_of_injOn g (fun x hx => ?_) fun x hx y hy e => ?_
  · rw [mem_coe] at hx
    refine mem_filter.2 ⟨mem_univ _, ⟨fun i r => ?_, fun i => ?_⟩, ?_, ?_⟩
    · rw [← count_ofFn, of x hx]
      exact (hlen x hx i.val (by omega)).2 r
    · refine legalStep_of_LS ?_
      rw [of x hx, of x hx]
      exact hw x hx i.val i.isLt
    · exact vert x hx 0 (h0 x hx)
    · exact vert x hx (Fin.last T) (hT x hx)
  · rw [mem_coe] at hx hy
    refine inj x hx y hy fun i hi => ?_
    have := congrFun e ⟨i, by omega⟩
    have h1 := of x hx ⟨i, by omega⟩
    have h2 := of y hy ⟨i, by omega⟩
    rw [this] at h1
    exact h1.symm.trans h2

end RibbonTilings
