module

public import RibbonTilings.Closing
public import RibbonTilings.Limits

/-!
# Proof of the closing lemma
-/

@[expose] public section

open scoped Real Topology
open List Finset Filter

namespace RibbonTilings

variable {n : ℕ}

lemma le_of_forall_mul_le {a b c : ℝ} (h : ∀ J : ℕ, 0 < J → a * J ≤ b * J + c) : a ≤ b := by
  by_contra hc
  push Not at hc
  have : Tendsto (fun J : ℕ => (a - b) * J) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hc)
  obtain ⟨J, h1, h2⟩ := ((this.eventually_gt_atTop c).and (eventually_gt_atTop 0)).exists
  have := h J h2
  linarith

/-- Two loops can be performed one after the other. -/
lemma card_loops_mul {M a b : ℕ} (hn : 0 < n) (ha : n ∣ a) :
    (loops n M hn a).card * (loops n M hn b).card ≤ (loops n M hn (a + b)).card := by
  classical
  set f : ∀ T, (Fin (T + 1) → BWord n M) → ℕ → List (Fin n) :=
    fun T h i => ofFn (h ⟨min i T, by omega⟩) with hf
  have facts : ∀ T (h : Fin (T + 1) → BWord n M), h ∈ loops n M hn T →
      Walk (fun _ => false) T (f T h) ∧ f T h 0 = block n M ∧ f T h T = block n M ∧
      ∀ i, (f T h i).length = n * M ∧ ∀ r, (f T h i).count r = M := by
    intro T h hh
    obtain ⟨-, ⟨hb, hl⟩, h0, hlast⟩ := mem_filter.1 hh
    have vert : ofFn (vword n M hn) = block n M := by
      refine ext_getElem (by rw [length_ofFn, length_block]) fun j h1 h2 => ?_
      rw [List.getElem_ofFn]
      exact Fin.ext (getElem_block n M hn j h2).symm
    refine ⟨fun i hi => ?_, ?_, ?_, fun i => ⟨by simp [hf], fun r => ?_⟩⟩
    · have e1 : (⟨min i T, by omega⟩ : Fin (T + 1)) = (⟨i, hi⟩ : Fin T).castSucc :=
        Fin.ext (by simp; omega)
      have e2 : (⟨min (i + 1) T, by omega⟩ : Fin (T + 1)) = (⟨i, hi⟩ : Fin T).succ :=
        Fin.ext (by simp; omega)
      simp only [hf, e1, e2]
      exact LS_of_legalStep (a := ⟨i % n, Nat.mod_lt _ hn⟩) (hb _) (hb _) (hl ⟨i, hi⟩)
    · have : (⟨min 0 T, by omega⟩ : Fin (T + 1)) = 0 := Fin.ext (by simp)
      simp only [hf, this, h0, vert]
    · have : (⟨min T T, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simp)
      simp only [hf, this, hlast, vert]
    · simp only [hf]
      rw [count_ofFn]
      exact hb _ r
  rw [← card_product]
  have back : ∀ T (h h' : Fin (T + 1) → BWord n M), (∀ i ≤ T, f T h i = f T h' i) → h = h' := by
    intro T h h' e
    funext i
    have hi : (⟨min i.val T, by omega⟩ : Fin (T + 1)) = i := Fin.ext (by simp; omega)
    have := e i.val (by omega)
    simp only [hf, hi] at this
    exact ofFn_injective this
  refine card_le_loops hn (loops n M hn a ×ˢ loops n M hn b)
    (fun p => glue a (f a p.1) (f b p.2)) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp i hi => ?_) fun p hp q hq e => ?_
  all_goals obtain ⟨h1, h2⟩ := mem_product.1 hp
  all_goals obtain ⟨w1, s1, t1, c1⟩ := facts a _ h1
  all_goals obtain ⟨w2, s2, t2, c2⟩ := facts b _ h2
  all_goals have j : f a p.1 a = f b p.2 0 := t1.trans s2.symm
  · have := w1.glue w2 j ha
    have c : glue a (fun _ => false) (fun _ => false) = fun _ : ℕ => false := by
      funext i; unfold glue; split_ifs <;> rfl
    rwa [c] at this
  · rw [glue_le j (Nat.zero_le _), s1]
  · rw [glue_right, t2]
  · unfold glue
    split_ifs
    · exact c1 _
    · exact c2 _
  · obtain ⟨k1, k2⟩ := mem_product.1 hq
    obtain ⟨-, v1, u1, -⟩ := facts a _ k1
    obtain ⟨-, v2, u2, -⟩ := facts b _ k2
    have j' : f a q.1 a = f b q.2 0 := u1.trans v2.symm
    refine Prod.ext (back a _ _ fun i hi => ?_) (back b _ _ fun i hi => ?_)
    · have := e i (by omega)
      rwa [glue_le j hi, glue_le j' hi] at this
    · have := e (a + i) (by omega)
      rwa [glue_right, glue_right] at this

lemma card_loops_pow {M T : ℕ} (hn : 0 < n) (hT : n ∣ T) (r : ℕ) :
    (loops n M hn T).card ^ r ≤ (loops n M hn (r * T)).card := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    classical
    refine card_pos.2 ⟨fun _ => vword n M hn, mem_filter.2 ⟨mem_univ _,
      ⟨fun _ => balanced_vword n M hn, fun i => i.elim0⟩, rfl, rfl⟩⟩
  | succ r ih =>
    have e : (r + 1) * T = r * T + T := by ring
    rw [pow_succ, e]
    exact (Nat.mul_le_mul_right _ ih).trans (card_loops_mul hn (hT.mul_left r))

/-- Occurrences of the residue `r` among the times `< L` which satisfy `δ`. -/
lemma count_moves (hn : 0 < n) (δ : ℕ → Bool) (L : ℕ) (r : Fin n) :
    (moves hn δ L).count r = (List.range L).countP fun k => δ k && decide (k % n = r.val) := by
  unfold moves
  rw [count_eq_countP, countP_map, countP_filter]
  refine countP_congr fun k _ => ?_
  simp [Fin.ext_iff, and_comm]

lemma countP_residue (hn : 0 < n) (q : ℕ) (r : Fin n) :
    (List.range (n * q)).countP (fun k => decide (k % n = r.val)) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have one : (List.range n).countP (fun k => decide (k % n = r.val)) = 1 := by
      have : (List.range n).countP (fun k => decide (k % n = r.val)) = (List.range n).count r.val := by
        rw [count_eq_countP]
        refine countP_congr fun k hk => ?_
        rw [Nat.mod_eq_of_lt (List.mem_range.1 hk)]
        simp
      rw [this]
      exact count_eq_one_of_mem List.nodup_range (List.mem_range.2 r.isLt)
    rw [Nat.mul_succ, List.range_add, countP_append, ih, countP_map]
    congr 1
    rw [← one]
    refine countP_congr fun k _ => ?_
    simp

/-- The main construction: many loops from a finite set of histories with common ends. -/
lemma loops_of_histories {m q c t : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : 0 < q)
    (ht : t < n * q) (δ : ℕ → Bool) (w w' : BWord n m)
    (S : Finset (Fin (t + 1) → BWord n m)) (hS : ∀ h ∈ S, IsHistory δ t h ∧ h 0 = w ∧
      h (Fin.last t) = w')
    (hc : n ∣ c) (p1 p2 p3 p4 : ℕ → List (Fin n))
    (hp1 : Walk (fun _ => false) c p1 ∧ p1 0 = block n m ∧ p1 c = ofFn w ∧
      ∀ i, (p1 i).Perm (block n m))
    (hp2 : Walk (fun _ => false) c p2 ∧ p2 0 = ofFn w' ∧ p2 c = block n m ∧
      ∀ i, (p2 i).Perm (block n m))
    (hp3 : Walk (fun _ => false) c p3 ∧ p3 0 = block n m ∧ p3 c = (ofFn w).reverse ∧
      ∀ i, (p3 i).Perm (block n m))
    (hp4 : Walk (fun _ => false) c p4 ∧ p4 0 = (ofFn w').reverse ∧ p4 c = block n m ∧
      ∀ i, (p4 i).Perm (block n m))
    (hw : (ofFn w).Perm (block n m)) (hw' : (ofFn w').Perm (block n m)) (hS0 : 0 < S.card)
    (μ' : ℝ) (hμ : ∀ (M T N : ℕ), 0 < M → 0 < T → n ∣ T → 0 < N →
      (∀ r, N ^ r ≤ (loops n M hn (r * T)).card) → Real.log N / (M * T) ≤ μ') :
    Real.log S.card ≤ μ' * (m * (n * q + 2 * c)) := by
  classical
  set t' := n * q with ht'
  set δ' : ℕ → Bool := fun i => if i < t then δ i else false with hδ'
  set H : (Fin (t + 1) → BWord n m) → ℕ → List (Fin n) :=
    fun h i => ofFn (h ⟨min i t, by omega⟩) with hH
  have Hw : ∀ h ∈ S, Walk δ' t' (H h) ∧ H h 0 = ofFn w ∧ H h t' = ofFn w' ∧
      ∀ i, (H h i).Perm (block n m) := by
    intro h hh
    obtain ⟨⟨hb, hl⟩, h0, hlast⟩ := hS h hh
    refine ⟨fun i hi => ?_, ?_, ?_, fun i => ?_⟩
    · by_cases hit : i < t
      · have e1 : (⟨min i t, by omega⟩ : Fin (t + 1)) = (⟨i, hit⟩ : Fin t).castSucc :=
          Fin.ext (by simp; omega)
        have e2 : (⟨min (i + 1) t, by omega⟩ : Fin (t + 1)) = (⟨i, hit⟩ : Fin t).succ :=
          Fin.ext (by simp; omega)
        simp only [hH, e1, e2, hδ', if_pos hit]
        exact LS_of_legalStep (a := ⟨i % n, Nat.mod_lt _ hn⟩) (hb _) (hb _) (hl ⟨i, hit⟩)
      · have e : (⟨min (i + 1) t, by omega⟩ : Fin (t + 1)) = ⟨min i t, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [hH, e]
        exact LS.refl _ _ _
    · have : (⟨min 0 t, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
      simp only [hH, this, h0]
    · have : (⟨min t' t, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp; omega)
      simp only [hH, this, hlast]
    · rw [perm_iff_count]
      intro r
      rw [count_block]
      simp only [hH]
      rw [count_ofFn]
      exact hb _ r
  -- the period
  set Lp := c + (t' + (c + (c + (t' + c)))) with hLp
  set δP := period c t' (fun _ => false) δ' (fun _ => false) (fun _ => false) (fun i => !δ' i)
    (fun _ => false) with hδP
  set P : (Fin (t + 1) → BWord n m) × (Fin (t + 1) → BWord n m) → ℕ → List (Fin n) :=
    fun x => period c t' p1 (H x.1) p2 p3 (fun i => (H x.2 i).reverse) p4 with hP
  have nt' : n ∣ t' := dvd_mul_right _ _
  have nLp : n ∣ Lp := by
    simp only [hLp]
    exact hc.add (nt'.add (hc.add (hc.add (nt'.add hc))))
  have tpos : 0 < t' := Nat.mul_pos hn hq
  have Lppos : 0 < Lp := by omega
  have Pw : ∀ x ∈ S ×ˢ S, Walk δP Lp (P x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    obtain ⟨w1, a1, b1, -⟩ := Hw _ h1
    obtain ⟨w2, a2, b2, -⟩ := Hw _ h2
    exact walk_period hc nt' hp1.1 w1 hp2.1 hp3.1 w2 hp4.1 (hp1.2.2.1.trans a1.symm)
      (b1.trans hp2.2.1.symm) (hp2.2.2.1.trans hp3.2.1.symm)
      (by rw [a2]; exact hp3.2.2.1) (by rw [b2]; exact hp4.2.1.symm)
  have Pperm : ∀ x ∈ S ×ˢ S, ∀ i, (P x i).Perm (block n m) := by
    intro x hx i
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    obtain ⟨-, -, -, q1⟩ := Hw _ h1
    obtain ⟨-, -, -, q2⟩ := Hw _ h2
    simp only [hP, period, glue]
    split_ifs
    exacts [hp1.2.2.2 _, q1 _, hp2.2.2.2 _, hp3.2.2.2 _, (reverse_perm _).trans (q2 _),
      hp4.2.2.2 _]
  have seg1 : ∀ x, ∀ i < t', P x (c + i) = H x.1 i := by
    intro x i hi
    simp only [hP, period]
    rw [glue_right, glue_left hi]
  have seg2 : ∀ x, ∀ i < t', P x (c + (t' + (c + (c + i)))) = (H x.2 i).reverse := by
    intro x i hi
    simp only [hP, period]
    rw [glue_right, glue_right, glue_right, glue_right, glue_left hi]
  have P0 : ∀ x ∈ S ×ˢ S, P x 0 = block n m := by
    intro x hx
    obtain ⟨h1, -⟩ := mem_product.1 hx
    obtain ⟨-, a1, -, -⟩ := Hw _ h1
    simp only [hP, period]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have : glue c p1 (glue t' (H x.1) (glue c p2 (glue c p3 (glue t'
          (fun i => (H x.2 i).reverse) p4)))) 0 = H x.1 0 := by
        have e : (0 : ℕ) = c + 0 := by omega
        conv_lhs => rw [e]
        rw [h0, Nat.zero_add, show glue 0 p1 _ 0 = _ from glue_right (T := 0) (f := p1) 0,
          glue_left tpos]
      rw [this, a1, ← hp1.2.2.1, h0, hp1.2.1]
    · rw [glue_left h0, hp1.2.1]
  have PL : ∀ x ∈ S ×ˢ S, P x Lp = block n m := by
    intro x _
    simp only [hP, period, hLp]
    rw [glue_right, glue_right, glue_right, glue_right, glue_right, hp4.2.2.1]
  -- the moves of one period
  set b := (moves hn δP Lp).reverse with hb
  have bcount : ∀ r, b.count r = q := by
    intro r
    rw [hb, count_reverse, count_moves]
    have zero : ∀ (f : ℕ → ℕ), (List.range c).countP
        ((fun k => δP k && decide (k % n = r.val)) ∘ f) = 0 → True := fun _ _ => trivial
    have part : ∀ (off : ℕ) (d e : ℕ → Bool) (T : ℕ), n ∣ off → (∀ i < T, δP (off + i) = d i) →
        (List.range T).countP ((fun k => δP k && decide (k % n = r.val)) ∘ fun i => off + i)
          = (List.range T).countP (fun i => d i && decide (i % n = r.val)) := by
      intro off d _ T hoff hd
      refine countP_congr fun i hi => ?_
      obtain ⟨u, hu⟩ := hoff
      have e : (off + i) % n = i % n := by rw [hu, Nat.mul_add_mod]
      simp only [Function.comp, hd i (List.mem_range.1 hi), e]
    have off0 : ∀ (off T : ℕ), (∀ i < T, δP (off + i) = false) →
        (List.range T).countP ((fun k => δP k && decide (k % n = r.val)) ∘ fun i => off + i) = 0 := by
      intro off T h
      refine countP_eq_zero.2 fun i hi => ?_
      simp [Function.comp, h i (List.mem_range.1 hi)]
    have d1 : ∀ i < c, δP i = false := by
      intro i hi; simp only [hδP, period]; rw [glue_left hi]
    have d2 : ∀ i < t', δP (c + i) = δ' i := by
      intro i hi; simp only [hδP, period]; rw [glue_right, glue_left hi]
    have d3 : ∀ i < c, δP (c + t' + i) = false := by
      intro i hi; simp only [hδP, period]
      rw [Nat.add_assoc, glue_right, glue_right, glue_left hi]
    have d4 : ∀ i < c, δP (c + t' + c + i) = false := by
      intro i hi; simp only [hδP, period]
      rw [show c + t' + c + i = c + (t' + (c + i)) by omega, glue_right, glue_right, glue_right,
        glue_left hi]
    have d5 : ∀ i < t', δP (c + t' + c + c + i) = !δ' i := by
      intro i hi; simp only [hδP, period]
      rw [show c + t' + c + c + i = c + (t' + (c + (c + i))) by omega, glue_right, glue_right,
        glue_right, glue_right, glue_left hi]
    have d6 : ∀ i < c, δP (c + t' + c + c + t' + i) = false := by
      intro i hi; simp only [hδP, period]
      rw [show c + t' + c + c + t' + i = c + (t' + (c + (c + (t' + i)))) by omega, glue_right,
        glue_right, glue_right, glue_right, glue_right]
    have split : Lp = c + t' + c + c + t' + c := by omega
    have first : (List.range c).countP (fun k => δP k && decide (k % n = r.val)) = 0 := by
      refine countP_eq_zero.2 fun i hi => ?_
      simp [d1 i (List.mem_range.1 hi)]
    rw [split, List.range_add, List.range_add, List.range_add, List.range_add, List.range_add]
    simp only [countP_append, countP_map]
    rw [first, part c δ' δ' t' hc d2, off0 (c + t') c d3, off0 (c + t' + c) c d4,
      part (c + t' + c + c) (fun i => !δ' i) δ' t' (((hc.add nt').add hc).add hc) d5,
      off0 (c + t' + c + c + t') c d6]
    simp only [Nat.zero_add, Nat.add_zero]
    have both : ∀ l : List ℕ, l.countP (fun i => δ' i && decide (i % n = r.val))
        + l.countP (fun i => !δ' i && decide (i % n = r.val))
        = l.countP (fun i => decide (i % n = r.val)) := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [countP_cons]
        rw [← ih]
        cases δ' x <;> simp <;> omega
    rw [both, ht', countP_residue hn]
  have bperm : b.Perm (block n q) := by
    rw [perm_iff_count]
    intro r
    rw [bcount, count_block]
  have blen : b.length = n * q := by rw [bperm.length_eq, length_block]
  -- the connections of the reservoir, there and back
  obtain ⟨g1, pad1⟩ := (Reach.of_perm bperm.symm).pad
  obtain ⟨g2, pad2⟩ := (Reach.of_perm bperm).pad
  set cb := n * max g1 g2 with hcb
  obtain ⟨α, α0, α1, αw, αp⟩ := pad1 _ (le_max_left g1 g2)
  obtain ⟨β, β0, β1, βw, βp⟩ := pad2 _ (le_max_right g1 g2)
  rw [← hcb] at α1 αw β1 βw
  have rep : ∀ (γ : ℕ → List (Fin n)), Walk (fun _ => false) cb γ → ∀ Q,
      Walk (fun _ => false) cb (fun i => (replicate Q (γ i)).flatten) := by
    intro γ hγ Q
    induction Q with
    | zero => exact Walk.const _ _ _
    | succ Q ih =>
      simp only [replicate_succ, flatten_cons]
      exact hγ.append ih
  have blockq : ∀ Q, (replicate Q (block n q)).flatten = block n (q * Q) := by
    intro Q
    induction Q with
    | zero => rfl
    | succ Q ih => rw [replicate_succ, flatten_cons, ih, ← block_add, Nat.mul_succ, Nat.add_comm]
  have permrep : ∀ (Q : ℕ) (x : List (Fin n)), x.Perm (block n q) →
      ((replicate Q x).flatten).Perm (block n (q * Q)) := by
    intro Q x hx
    rw [← blockq]
    induction Q with
    | zero => exact Perm.refl _
    | succ Q ih =>
      simp only [replicate_succ, flatten_cons]
      exact hx.append ih
  have blockJ : ∀ J, (ofFn fun _ : Fin J => block n m).flatten = block n (m * J) := by
    intro J
    induction J with
    | zero => rfl
    | succ J ih => rw [ofFn_succ, flatten_cons, ih, ← block_add, Nat.mul_succ, Nat.add_comm]
  have permJ : ∀ (J : ℕ) (u : Fin J → List (Fin n)), (∀ j, (u j).Perm (block n m)) →
      ((ofFn u).flatten).Perm (block n (m * J)) := by
    intro J u hu
    rw [← blockJ]
    induction J with
    | zero => exact Perm.refl _
    | succ J ih =>
      rw [ofFn_succ, ofFn_succ, flatten_cons, flatten_cons]
      exact (hu 0).append (ih _ fun j => hu j.succ)
  -- many loops
  have main : ∀ J Q : ℕ, 0 < J → 0 < Q →
      Real.log (((S ×ˢ S).card ^ (J * Q) : ℕ) : ℝ)
        ≤ μ' * (((m * J + q * Q : ℕ) : ℝ) * ((cb + (Q * Lp + cb) : ℕ) : ℝ)) := by
    intro J Q hJ hQ
    set M := m * J + q * Q with hM
    set T := cb + (Q * Lp + cb) with hT
    have Mpos : 0 < M := by
      have := Nat.mul_pos hm hJ
      omega
    have Tpos : 0 < T := by
      have := Nat.mul_pos hQ Lppos
      omega
    have nT : n ∣ T := (dvd_mul_right _ _).add ((nLp.mul_left Q).add (dvd_mul_right _ _))
    set δs : ℕ → Bool := fun i => δP (i % Lp) with hδs
    have per : ∀ i, δs (Lp + i) = δs i := by
      intro i; simp only [hδs]; rw [Nat.add_mod_left]
    have mv1 : moves hn δs Lp = moves hn δP Lp := by
      unfold moves
      congr 1
      refine filter_congr fun i hi => ?_
      simp only [hδs, Nat.mod_eq_of_lt (List.mem_range.1 hi)]
    have mv : ∀ Q, moves hn δs (Q * Lp) = (replicate Q (moves hn δP Lp)).flatten := by
      intro Q
      induction Q with
      | zero => simp [moves]
      | succ Q ih =>
        rw [show (Q + 1) * Lp = Lp + Q * Lp by ring, moves_add hn δs nLp per, ih, mv1,
          replicate_succ, flatten_cons]
    set R := (moves hn δs (Q * Lp)).reverse with hR
    have Rb : R = (replicate Q b).flatten := by
      rw [hR, mv, reverse_flatten, map_replicate, reverse_replicate]
    have Rlen : (moves hn δs (Q * Lp)).length = R.length := by rw [hR, length_reverse]
    have Rperm : R.Perm (block n (q * Q)) := Rb ▸ permrep Q b bperm
    set X := Fin Q → Fin J → ↥(S ×ˢ S) with hX
    set B : X → ℕ → Fin J → List (Fin n) := fun f i j =>
      if h : i / Lp < Q then P (f ⟨i / Lp, h⟩ j).1 (i % Lp) else block n m with hB
    have Bval : ∀ (f : X) (u : Fin Q) (j : Fin J) (s : ℕ), s ≤ Lp →
        B f (u.val * Lp + s) j = P (f u j).1 s := by
      intro f u j s hs
      rcases hs.lt_or_eq with hs | hs
      · have d : (u.val * Lp + s) / Lp = u.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ Lppos, Nat.div_eq_of_lt hs, Nat.zero_add]
        have md : (u.val * Lp + s) % Lp = s := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
        simp only [hB, d, md, dif_pos u.isLt, Fin.eta]
      · subst hs
        have d : (u.val * Lp + Lp) / Lp = u.val + 1 := by
          rw [Nat.add_div_right _ Lppos, Nat.mul_div_cancel _ Lppos]
        have md : (u.val * Lp + Lp) % Lp = 0 := by
          rw [Nat.add_mod_right, Nat.mul_mod_left]
        rw [PL _ (f u j).2]
        simp only [hB, d, md]
        split_ifs with h
        · exact P0 _ (f _ j).2
        · rfl
    have Bperm : ∀ f i j, (B f i j).Perm (block n m) := by
      intro f i j
      simp only [hB]
      split_ifs
      · exact Pperm _ (f _ j).2 _
      · exact Perm.refl _
    have Bw : ∀ (f : X) (j : Fin J), Walk δs (Q * Lp) fun i => B f i j := by
      intro f j i hi
      have hu : i / Lp < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hs : i % Lp < Lp := Nat.mod_lt _ Lppos
      have e : i / Lp * Lp + i % Lp = i := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i Lp
      have e1 := Bval f ⟨i / Lp, hu⟩ j (i % Lp) hs.le
      have e2 := Bval f ⟨i / Lp, hu⟩ j (i % Lp + 1) hs
      simp only [← Nat.add_assoc, e] at e1 e2
      show LS (δs i) (i % n) (B f i j) (B f (i + 1) j)
      rw [e1, e2]
      have := Pw _ (f ⟨i / Lp, hu⟩ j).2 (i % Lp) hs
      rwa [Nat.mod_mod_of_dvd _ nLp] at this
    set σ : X → ℕ → List (Fin n) := fun f i =>
      R.drop (R.length - (moves hn δs i).length) ++ (ofFn (B f i)).flatten
        ++ R.take (R.length - (moves hn δs i).length) with hσ
    have σw : ∀ f, Walk (fun _ => false) (Q * Lp) (σ f) := by
      intro f
      have := walk_strip hn (T := Q * Lp) δs (B f) (Bw f)
      simp only [Rlen, ← hR] at this
      exact this
    have B0 : ∀ f : X, B f 0 = fun _ => block n m := by
      intro f
      funext j
      have := Bval f ⟨0, hQ⟩ j 0 (Nat.zero_le _)
      simp only [Nat.zero_mul, Nat.add_zero] at this
      rw [this, P0 _ (f _ j).2]
    have BT : ∀ f : X, B f (Q * Lp) = fun _ => block n m := by
      intro f
      funext j
      simp only [hB, Nat.mul_div_cancel _ Lppos, lt_irrefl, dif_neg, not_false_eq_true]
    have σ0 : ∀ f, σ f 0 = block n (m * J) ++ R := by
      intro f
      have m0 : moves hn δs 0 = [] := by simp [moves]
      simp only [hσ, m0, length_nil, Nat.sub_zero, drop_length, take_length, nil_append, B0, blockJ]
    have σT : ∀ f, σ f (Q * Lp) = R ++ block n (m * J) := by
      intro f
      simp only [hσ, Rlen, Nat.sub_self, drop_zero, take_zero, append_nil, BT, blockJ]
    set A : ℕ → List (Fin n) := fun i => block n (m * J) ++ (replicate Q (α i)).flatten with hA
    set Z : ℕ → List (Fin n) := fun i => (replicate Q (β i)).flatten ++ block n (m * J) with hZ
    have Aw : Walk (fun _ => false) cb A := (Walk.const _ _ _).append (rep α αw Q)
    have Zw : Walk (fun _ => false) cb Z := (rep β βw Q).append (Walk.const _ _ _)
    have vM : block n M = block n (m * J) ++ block n (q * Q) := by rw [hM, block_add]
    have vM' : (block n (q * Q) ++ block n (m * J)) = block n M := by
      rw [hM, Nat.add_comm, block_add]
    have A0 : A 0 = block n M := by simp only [hA, α0, blockq, vM]
    have Zc : Z cb = block n M := by simp only [hZ, β1, blockq, vM']
    have j2 : ∀ f, σ f (Q * Lp) = Z 0 := fun f => by simp only [σT, hZ, β0, Rb]
    have j1 : ∀ f, A cb = glue (Q * Lp) (σ f) Z 0 := by
      intro f
      rw [glue_le (j2 f) (Nat.zero_le _), σ0]
      simp only [hA, α1, Rb]
    set W : X → ℕ → List (Fin n) := fun f => glue cb A (glue (Q * Lp) (σ f) Z) with hW
    have Wperm : ∀ f i, (W f i).Perm (block n M) := by
      intro f i
      simp only [hW, glue]
      split_ifs
      · rw [vM]
        exact (Perm.refl _).append (permrep Q _ (αp _))
      · have h1 : (σ f (i - cb)).Perm (R ++ (ofFn (B f (i - cb))).flatten) := by
          simp only [hσ]
          refine perm_append_comm.trans ?_
          rw [← append_assoc, take_append_drop]
        refine h1.trans ?_
        rw [← vM']
        exact Rperm.append (permJ J _ (Bperm f _))
      · rw [← vM']
        exact (permrep Q _ ((βp _).trans bperm)).append (Perm.refl _)
    have count : (univ : Finset X).card ≤ (loops n M hn T).card := by
      refine card_le_loops hn univ W (fun f _ => ?_) (fun f _ => ?_) (fun f _ => ?_)
        (fun f _ i _ => ?_) fun f _ g _ e => ?_
      · have w2 := (σw f).glue Zw (j2 f) (nLp.mul_left Q)
        have w1 := Aw.glue w2 (j1 f) (dvd_mul_right _ _)
        have c : ∀ T : ℕ, glue T (fun _ => false) (fun _ => false) = fun _ : ℕ => false := by
          intro T; funext i; unfold glue; split_ifs <;> rfl
        rw [c, c] at w1
        exact w1
      · simp only [hW]
        rw [glue_le (j1 f) (Nat.zero_le _), A0]
      · simp only [hW, hT]
        rw [glue_right, glue_right, Zc]
      · refine ⟨by rw [(Wperm f i).length_eq, length_block], fun r => ?_⟩
        rw [(Wperm f i).count_eq, count_block]
      · -- the choices can be read on the words
        have strip : ∀ i ≤ Q * Lp, B f i = B g i := by
          intro i hi
          have h1 := e (cb + i) (by omega)
          simp only [hW, glue_right] at h1
          rw [glue_le (j2 f) hi, glue_le (j2 g) hi] at h1
          simp only [hσ] at h1
          have h2 := append_cancel_left (append_cancel_right h1)
          have h3 : ofFn (B f i) = ofFn (B g i) := by
            refine eq_iff_flatten_eq.2 ⟨h2, ?_⟩
            rw [map_ofFn, map_ofFn]
            congr 1
            funext j
            simp only [Function.comp, (Bperm _ _ _).length_eq]
          exact ofFn_injective h3
        funext u j
        have Peq : ∀ s < Lp, P (f u j).1 s = P (g u j).1 s := by
          intro s hs
          have hi : u.val * Lp + s ≤ Q * Lp := by
            have h1 : (u.val + 1) * Lp ≤ Q * Lp := Nat.mul_le_mul_right _ u.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have := congrFun (strip _ hi) j
          rwa [Bval f u j s hs.le, Bval g u j s hs.le] at this
        have back : ∀ h h' : Fin (t + 1) → BWord n m, (∀ i ≤ t, H h i = H h' i) → h = h' := by
          intro h h' e
          funext i
          have hi : (⟨min i.val t, by omega⟩ : Fin (t + 1)) = i := Fin.ext (by simp; omega)
          have := e i.val (by omega)
          simp only [hH, hi] at this
          exact ofFn_injective this
        refine Subtype.ext (Prod.ext (back _ _ fun i hi => ?_) (back _ _ fun i hi => ?_))
        · have hit : i < t' := lt_of_le_of_lt hi ht
          have h1 : c + i < Lp := by rw [hLp]; omega
          have := Peq (c + i) h1
          rwa [seg1 _ i hit, seg1 _ i hit] at this
        · have hit : i < t' := lt_of_le_of_lt hi ht
          have h1 : c + (t' + (c + (c + i))) < Lp := by rw [hLp]; omega
          have := Peq (c + (t' + (c + (c + i)))) h1
          rw [seg2 _ i hit, seg2 _ i hit] at this
          exact reverse_injective this
    have cardX : (univ : Finset X).card = (S ×ˢ S).card ^ (J * Q) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul]
    rw [cardX] at count
    have Npos : 0 < (S ×ˢ S).card ^ (J * Q) := by
      refine pow_pos ?_ _
      rw [card_product]; exact Nat.mul_pos hS0 hS0
    have := hμ M T _ Mpos Tpos nT Npos fun r =>
      (Nat.pow_le_pow_left count r).trans (card_loops_pow hn nT r)
    have pos : (0 : ℝ) < (M : ℝ) * T := by
      have h1 : (0 : ℝ) < M := by exact_mod_cast Mpos
      have h2 : (0 : ℝ) < T := by exact_mod_cast Tpos
      positivity
    rw [div_le_iff₀ pos] at this
    exact this
  -- let the number of bands, then the number of periods, grow
  have logN : ∀ J Q : ℕ, Real.log (((S ×ˢ S).card ^ (J * Q) : ℕ) : ℝ)
      = J * Q * (2 * Real.log S.card) := by
    intro J Q
    rw [card_product, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hS0.ne') (by exact_mod_cast hS0.ne')]
    ring
  have stepJ : ∀ Q : ℕ, 0 < Q →
      (2 * Real.log S.card) * Q ≤ (μ' * m * Lp) * Q + 2 * (μ' * m * cb) := by
    intro Q hQ
    have := le_of_forall_mul_le (a := Q * (2 * Real.log S.card))
      (b := μ' * m * ((cb + (Q * Lp + cb) : ℕ) : ℝ))
      (c := μ' * (q * Q) * ((cb + (Q * Lp + cb) : ℕ) : ℝ)) fun J hJ => by
        have h := main J Q hJ hQ
        rw [logN] at h
        refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
        push_cast; ring
    refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
    push_cast; ring
  have final := le_of_forall_mul_le stepJ
  have : (Lp : ℝ) = 2 * ((n : ℝ) * q + 2 * c) := by
    have : Lp = 2 * (t' + 2 * c) := by omega
    rw [this, ht']; push_cast; ring
  rw [this] at final
  linarith

/-- **The closing lemma**: rates of legal histories are reached by rectangles. -/
theorem closingLemma : ClosingLemma := by
  intro n m hn2 hm c h
  classical
  have hn : 0 < n := by omega
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set μ' := mu n * Real.log 2 with hμ'
  have μ0 : 0 ≤ μ' := mul_nonneg (mu_nonneg n) l2.le
  have hμ : ∀ (M T N : ℕ), 0 < M → 0 < T → n ∣ T → 0 < N →
      (∀ r, N ^ r ≤ (loops n M hn (r * T)).card) → Real.log N / (M * T) ≤ μ' :=
    fun M T N hM hT hd hN hl => le_mu_of_loops hn hM hT hd N hN hl
  by_contra hc
  push Not at hc
  have cpos : 0 < c := lt_of_le_of_lt μ0 hc
  -- uniform length of the connections between words of length `n m`
  have perm_block : ∀ w : BWord n m, Balanced w → (ofFn w).Perm (block n m) := by
    intro w hw
    rw [perm_iff_count]
    intro r
    rw [count_block, count_ofFn]
    exact hw r
  have conn : ∀ p : BWord n m × BWord n m, ∃ k0, (ofFn p.1).Perm (ofFn p.2) → ∀ k, k0 ≤ k →
      ∃ f, f 0 = ofFn p.1 ∧ f (n * k) = ofFn p.2 ∧ Walk (fun _ => false) (n * k) f ∧
        ∀ i, (f i).Perm (ofFn p.1) := by
    intro p
    by_cases hp : (ofFn p.1).Perm (ofFn p.2)
    · obtain ⟨k0, hk⟩ := (Reach.of_perm hp).pad
      exact ⟨k0, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose k0 hk0 using conn
  set K0 := univ.sup k0 with hK0
  set cW := n * K0 with hcW
  have path : ∀ u v : BWord n m, (ofFn u).Perm (block n m) → (ofFn v).Perm (block n m) →
      ∃ f, f 0 = ofFn u ∧ f cW = ofFn v ∧ Walk (fun _ => false) cW f ∧
        ∀ i, (f i).Perm (block n m) := by
    intro u v hu hv
    obtain ⟨f, f0, f1, fw, fp⟩ := hk0 (u, v) (hu.trans hv.symm) K0 (le_sup (mem_univ (u, v)))
    exact ⟨f, f0, f1, fw, fun i => (fp i).trans hu⟩
  set W : ℝ := (Fintype.card (BWord n m) : ℝ) with hW
  have Wpos : 0 < W := by
    have : 0 < Fintype.card (BWord n m) := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hn⟩⟩
    rw [hW]; exact_mod_cast this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have large : ∀ᶠ t : ℕ in atTop,
      2 * Real.log W + μ' * (m * (n + 2 * cW)) < (c - μ') * m * t := by
    have : Tendsto (fun t : ℕ => (c - μ') * m * t) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (sub_pos.2 hc) hm')
    exact this.eventually_gt_atTop _
  obtain ⟨t, ⟨δ, hL⟩, ht⟩ := (h.and_eventually large).exists
  -- histories with common ends
  set X := histories n m δ t with hX
  have Xpos : 0 < X.card := by
    have : (0 : ℝ) < L n m δ t := lt_of_lt_of_le (Real.exp_pos _) hL
    exact_mod_cast this
  set key : (Fin (t + 1) → BWord n m) → BWord n m × BWord n m := fun h => (h 0, h (Fin.last t))
    with hkey
  have Xne : X.Nonempty := card_pos.1 Xpos
  obtain ⟨y, -, hy⟩ : ∃ y ∈ X.image key, ∀ z ∈ X.image key,
      (X.filter fun h => key h = z).card ≤ (X.filter fun h => key h = y).card :=
    exists_max_image _ _ (Xne.image key)
  set S := X.filter fun h => key h = y with hS
  have bound : X.card ≤ Fintype.card (BWord n m) ^ 2 * S.card := by
    have h1 : X.card ≤ (X.image key).card * S.card := by
      rw [card_eq_sum_card_image key X]
      exact (sum_le_card_nsmul _ _ _ hy).trans_eq (smul_eq_mul _ _)
    refine h1.trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_))
    rw [Fintype.card_prod, sq]
  have S0 : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0, mul_zero] at bound; omega
    · exact h0
  have facts : ∀ h ∈ S, IsHistory δ t h ∧ h 0 = y.1 ∧ h (Fin.last t) = y.2 := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    refine ⟨mem_histories.1 h1, ?_, ?_⟩
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h2
  obtain ⟨h0, hh0⟩ := card_pos.1 S0
  obtain ⟨hist, e0, e1⟩ := facts h0 hh0
  have hw : (ofFn y.1).Perm (block n m) := perm_block _ (e0 ▸ hist.1 0)
  have hw' : (ofFn y.2).Perm (block n m) := perm_block _ (e1 ▸ hist.1 (Fin.last t))
  -- words as functions
  have asfun : ∀ l : List (Fin n), l.Perm (block n m) → ∃ u : BWord n m, ofFn u = l := by
    intro l hl
    have len : l.length = n * m := by rw [hl.length_eq, length_block]
    refine ⟨fun j => l[j.val]'(by omega), ?_⟩
    refine ext_getElem (by rw [length_ofFn, len]) fun j h1 h2 => ?_
    rw [List.getElem_ofFn]
  obtain ⟨v, hv⟩ := asfun _ (Perm.refl (block n m))
  obtain ⟨wr, hwr⟩ := asfun _ ((reverse_perm _).trans hw)
  obtain ⟨wr', hwr'⟩ := asfun _ ((reverse_perm _).trans hw')
  have pv : (ofFn v).Perm (block n m) := by rw [hv]
  have pwr : (ofFn wr).Perm (block n m) := hwr ▸ (reverse_perm _).trans hw
  have pwr' : (ofFn wr').Perm (block n m) := hwr' ▸ (reverse_perm _).trans hw'
  obtain ⟨p1, a1, b1, w1, q1⟩ := path v y.1 pv hw
  obtain ⟨p2, a2, b2, w2, q2⟩ := path y.2 v hw' pv
  obtain ⟨p3, a3, b3, w3, q3⟩ := path v wr pv pwr
  obtain ⟨p4, a4, b4, w4, q4⟩ := path wr' v pwr' pv
  set q := t / n + 1 with hq
  have htq : t < n * q := by
    have h1 := Nat.div_add_mod t n
    have h2 := Nat.mod_lt t hn
    rw [hq, Nat.mul_add, Nat.mul_one]; omega
  have main := loops_of_histories (m := m) (q := q) (c := cW) (t := t) hn hm (Nat.succ_pos _) htq δ
    y.1 y.2 S facts (dvd_mul_right _ _) p1 p2 p3 p4
    ⟨w1, a1.trans hv, b1, q1⟩ ⟨w2, a2, b2.trans hv, q2⟩ ⟨w3, a3.trans hv, b3.trans hwr, q3⟩
    ⟨w4, a4.trans hwr', b4.trans hv, q4⟩ hw hw' S0 μ' hμ
  have lS : c * m * t - 2 * Real.log W ≤ Real.log S.card := by
    have h1 : Real.exp (c * m * t) ≤ W ^ 2 * S.card := by
      refine hL.trans ?_
      rw [hW]
      exact_mod_cast bound
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul (pow_pos Wpos 2).ne' (by exact_mod_cast S0.ne'),
      Real.log_pow] at h2
    push_cast at h2
    linarith
  have nq : (n : ℝ) * q ≤ t + n := by
    have : n * q ≤ t + n := by
      rw [hq, Nat.mul_add, Nat.mul_one]
      have := Nat.mul_div_le t n
      omega
    exact_mod_cast this
  have : μ' * (m * ((n : ℝ) * q + 2 * cW)) ≤ μ' * (m * (t + n + 2 * cW)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm'.le) μ0
  nlinarith

end RibbonTilings
