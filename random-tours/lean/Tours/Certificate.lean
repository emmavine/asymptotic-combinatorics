module

public import Tours.CapOrd

/-!
# Messages on a graph, and a certificate of optimality

On any finite graph, the messages started from `±L` at depth `k` give a partial `r`-factor `M`
and a dual solution. Together they show that `M` is almost optimal, up to errors which only
depend on the difference of the two families of messages.
-/

@[expose] public section

open Finset

namespace Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric function `f(a,b) + f(b,a)` on unordered pairs. -/
def symF (f : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => f a b + f b a, fun _ _ => add_comm _ _⟩

@[simp] lemma symF_mk (f : V → V → ℝ) (a b : V) : symF f s(a, b) = f a b + f b a := rfl

lemma sum_mem_sym2 {e : Sym2 V} (he : ¬ e.IsDiag) (y : V → ℝ) :
    ∑ v ∈ univ.filter (fun v => v ∈ e), y v = symF (fun a _ => y a) e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    have : univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
    rw [this, sum_pair hab, symF_mk]

lemma sum_deg {M : Finset (Sym2 V)} (hM : ∀ e ∈ M, ¬ e.IsDiag) (y : V → ℝ) :
    ∑ e ∈ M, symF (fun a _ => y a) e = ∑ v, (#{e ∈ M | v ∈ e} : ℝ) * y v := by
  rw [sum_congr rfl fun e he => (sum_mem_sym2 (hM e he) y).symm]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma edge_not_diag {e : Sym2 V} (he : e ∈ G.edgeFinset) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)

lemma deg_eq {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) (v : V) :
    #{e ∈ M | v ∈ e} = #{u ∈ G.neighborFinset v | s(v, u) ∈ M} := by
  symm
  refine card_bij (fun u _ => s(v, u)) (fun u hu => ?_) (fun u _ u' _ h => ?_) fun e he => ?_
  · rw [mem_filter] at hu ⊢; exact ⟨hu.2, by simp⟩
  · exact Sym2.congr_right.1 h
  · rw [mem_filter] at he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 he.2
    refine ⟨u, ?_, rfl⟩
    rw [mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨by simpa using hM he.1, he.1⟩

/-- A pair of families of messages, bracketing the true ones. -/
structure Bracket (L : ℝ) (r : ℕ) (W : Sym2 V → ℝ) (q p : V → V → ℝ) : Prop where
  hq : ∀ v u, q v u ≤ capOrd L r ((G.neighborFinset v).erase u) fun u' => W s(v, u') - q u' v
  hq' : ∀ v u, q v u ≤ p v u
  hp : ∀ v u, capOrd L r ((G.neighborFinset v).erase u) (fun u' => W s(v, u') - q u' v) ≤ p v u
  hp' : ∀ v u, capOrd L r ((G.neighborFinset v).erase u) (fun u' => W s(v, u') - p u' v) ≤ p v u
  lo : ∀ v u, -L ≤ q v u

variable (L : ℝ) (r : ℕ) (W : Sym2 V → ℝ) (q p : V → V → ℝ)

/-- The factor chosen by the messages. -/
noncomputable def fac : Finset (Sym2 V) := {e ∈ G.edgeFinset | W e < symF q e}
/-- The larger set chosen by the upper messages. -/
noncomputable def facP : Finset (Sym2 V) := {e ∈ G.edgeFinset | W e ≤ symF p e}

/-- The `j`-th score at `v`, cut off at `L`. -/
noncomputable def ordAt (j : ℕ) (v : V) : ℝ :=
  capOrd L j (G.neighborFinset v) fun u => W s(v, u) - q u v

/-- The dual variable, `(a_r + a_{r+1}) / 2`. -/
noncomputable def zPot (v : V) : ℝ := (ordAt G L W q r v + ordAt G L W q (r + 1) v) / 2

/-- The slack of an edge. -/
noncomputable def slack (e : Sym2 V) : ℝ := symF (fun a _ => zPot G L r W q a) e - W e

variable {G L r W q p}

lemma fac_subset : fac G W q ⊆ G.edgeFinset := filter_subset _ _

lemma zPot_le (hr : 1 ≤ r) (v : V) : zPot G L r W q v ≤ L := by
  have h1 : ordAt G L W q r v ≤ L := capOrd_le hr
  have h2 : ordAt G L W q (r + 1) v ≤ L := capOrd_le (by omega)
  unfold zPot; linarith

lemma Bracket.le (hB : Bracket G L r W q p) (hr : 1 ≤ r) (v u : V) : q v u ≤ L :=
  (hB.hq v u).trans (capOrd_le hr)

lemma ordAt_ge (hB : Bracket G L r W q p) (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e)
    {j : ℕ} (hj : 1 ≤ j) (v : V) : -L ≤ ordAt G L W q j v :=
  neg_le_capOrd hj hL fun u _ => by linarith [hW s(v, u), hB.le hr u v]

/-- (F1) An edge outside `M` has slack at most the error. -/
lemma slack_le (hB : Bracket G L r W q p) (hr : 1 ≤ r) {v u : V} (hvu : G.Adj v u)
    (h : s(v, u) ∉ fac G W q) :
    slack G L r W q s(v, u) ≤ symF (fun a b => p a b - q a b) s(v, u) := by
  have hW : q v u + q u v ≤ W s(v, u) := by
    by_contra hc
    exact h (mem_filter.2 ⟨by simpa using hvu, by simpa using hc⟩)
  have key : ∀ v u : V, G.Adj v u → q v u + q u v ≤ W s(v, u) →
      ordAt G L W q (r+1) v + ordAt G L W q r u
        ≤ W s(v, u) + (p v u - q v u) + (p u v - q u v) := by
    intro v u hvu hW
    have hu : u ∈ G.neighborFinset v := by simpa using hvu
    have hv : v ∈ G.neighborFinset u := by simpa using hvu.symm
    have h1 := capOrd_succ_le_max (L := L) (f := fun u' => W s(v, u') - q u' v) hr hu
    have h2 := hB.hp v u
    have h3 : ordAt G L W q r u ≤ _ :=
      capOrd_le_erase (L := L) (f := fun u' => W s(u, u') - q u' u) hr hv
    have h4 := hB.hp u v
    have h5 : ordAt G L W q (r+1) v ≤ W s(v, u) - q u v + (p v u - q v u) := by
      refine h1.trans (max_le ?_ ?_)
      · linarith
      · linarith [hB.hq' v u]
    linarith
  have h1 := key v u hvu hW
  have h2 := key u v hvu.symm (by rw [Sym2.eq_swap, add_comm]; exact hW)
  rw [Sym2.eq_swap] at h2
  simp only [slack, symF_mk, zPot]
  linarith

/-- (F2) An edge of `M` has nonnegative slack. -/
lemma slack_nonneg (hB : Bracket G L r W q p) (hr : 1 ≤ r) {v u : V}
    (h : s(v, u) ∈ fac G W q) : 0 ≤ slack G L r W q s(v, u) := by
  obtain ⟨hvu, hW⟩ := mem_filter.1 h
  have hvu : G.Adj v u := by simpa using hvu
  simp only [symF_mk] at hW
  have key : ∀ v u : V, G.Adj v u → W s(v, u) < q v u + q u v →
      W s(v, u) ≤ ordAt G L W q r v + ordAt G L W q (r+1) u := by
    intro v u hvu hW
    have hu : u ∈ G.neighborFinset v := by simpa using hvu
    have hv : v ∈ G.neighborFinset u := by simpa using hvu.symm
    have h1 : W s(v, u) - q u v ≤ ordAt G L W q r v :=
      le_capOrd_of_le_erase (f := fun u' => W s(v, u') - q u' v) hr hu
        ((by linarith : W s(v, u) - q u v ≤ q v u).trans (hB.hq v u))
    have h2 : _ ≤ ordAt G L W q (r+1) u :=
      erase_le_capOrd_succ (L := L) (f := fun u' => W s(u, u') - q u' u) hr hv
    linarith [hB.hq u v]
  have h1 := key v u hvu hW
  have h2 := key u v hvu.symm (by rw [Sym2.eq_swap, add_comm]; exact hW)
  rw [Sym2.eq_swap] at h2
  simp only [slack, symF_mk, zPot]
  linarith

/-- (F3) `M` has degrees at most `r`. -/
lemma deg_fac_le (hB : Bracket G L r W q p) (hr : 1 ≤ r) (v : V) :
    #{e ∈ fac G W q | v ∈ e} ≤ r := by
  rw [deg_eq G fac_subset]
  set f : V → ℝ := fun u => W s(v, u) - q u v with hf
  set D := {u ∈ G.neighborFinset v | s(v, u) ∈ fac G W q} with hD
  by_contra hc
  rw [not_le] at hc
  obtain ⟨u, hu, hmax⟩ := exists_max_image D f (card_pos.1 (by omega))
  obtain ⟨huN, huM⟩ := mem_filter.1 hu
  have h1 : f u < q v u := by
    have := (mem_filter.1 huM).2
    simp only [symF_mk] at this
    simp only [hf]; linarith
  obtain ⟨-, h2⟩ := (le_capOrd hr).1 (hB.hq v u)
  have h3 : D.erase u ⊆ {u' ∈ (G.neighborFinset v).erase u | f u' < q v u} := by
    intro u' hu'
    obtain ⟨h4, h5⟩ := mem_erase.1 hu'
    exact mem_filter.2 ⟨mem_erase.2 ⟨h4, (mem_filter.1 h5).1⟩, (hmax u' h5).trans_lt h1⟩
  have h4 := card_le_card h3
  rw [card_erase_of_mem hu] at h4
  change #{u' ∈ (G.neighborFinset v).erase u | f u' < q v u} < r at h2
  omega

/-- (F4) Where the upper set has degree less than `r`, the dual variable is trivial. -/
lemma zPot_eq (hB : Bracket G L r W q p) (hr : 1 ≤ r) {v : V}
    (h : #{e ∈ facP G W p | v ∈ e} < r) : zPot G L r W q v = L := by
  have hsub : facP G W p ⊆ G.edgeFinset := filter_subset _ _
  rw [deg_eq G hsub] at h
  set f : V → ℝ := fun u => W s(v, u) - p u v with hf
  set D := {u ∈ G.neighborFinset v | s(v, u) ∈ facP G W p} with hD
  have h1 : L ≤ capOrd L r (G.neighborFinset v) f := by
    refine (le_capOrd hr).2 ⟨le_rfl, ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hne : ({u ∈ G.neighborFinset v | f u < L ∧ s(v, u) ∉ facP G W p}).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
      have : {u ∈ G.neighborFinset v | f u < L} ⊆ D := by
        intro u hu
        obtain ⟨a, b⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨a, by by_contra hc; exact hemp a ⟨b, hc⟩⟩
      have := card_le_card this
      omega
    obtain ⟨u, hu, hmin⟩ := exists_min_image _ f hne
    obtain ⟨huN, huL, huM⟩ := mem_filter.1 hu
    have h2 : p v u < f u := by
      by_contra hc'
      refine huM (mem_filter.2 ⟨by simpa using huN, ?_⟩)
      simp only [symF_mk]; simp only [hf] at hc'; linarith
    have h3 : ¬ f u ≤ capOrd L r ((G.neighborFinset v).erase u) f :=
      not_le.2 ((hB.hp' v u).trans_lt h2)
    rw [le_capOrd hr, not_and, not_lt] at h3
    have h4 := h3 huL.le
    have h5 : {u' ∈ (G.neighborFinset v).erase u | f u' < f u} ⊆ D := by
      intro u' hu'
      obtain ⟨a, b⟩ := mem_filter.1 hu'
      have a' := mem_of_mem_erase a
      refine mem_filter.2 ⟨a', ?_⟩
      by_contra hc'
      exact absurd (hmin u' (mem_filter.2 ⟨a', b.trans huL, hc'⟩)) (not_le.2 b)
    have := card_le_card h5
    omega
  have h2 : L ≤ ordAt G L W q r v :=
    h1.trans (capOrd_mono hr fun u _ => by simp only [hf]; linarith [hB.hq' u v])
  have h3 : L ≤ ordAt G L W q (r+1) v := h2.trans (capOrd_succ_ge hr)
  have h4 : ordAt G L W q r v ≤ L := capOrd_le hr
  have h5 : ordAt G L W q (r+1) v ≤ L := capOrd_le (by omega)
  unfold zPot; linarith

lemma fac_subset_facP (hB : Bracket G L r W q p) : fac G W q ⊆ facP G W p := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨h1, ?_⟩
  induction e using Sym2.ind with
  | _ a b => simp only [symF_mk] at h2 ⊢; linarith [hB.hq' a b, hB.hq' b a]

/-- The total error of the certificate. -/
noncomputable def cerr (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (W : Sym2 V → ℝ)
    (q p : V → V → ℝ) : ℝ :=
  2 * ∑ e ∈ G.edgeFinset with W e ≤ 2 * L, symF (fun a b => p a b - q a b) e
    + 4 * L * #(facP G W p \ fac G W q)

/-- **The certificate.** Every partial `r`-factor `M'` gains at most as much as `M`, up to the
error; and the sum of the slacks over `M ∆ M'` is controlled by the difference. -/
theorem certificate (hB : Bracket G L r W q p) (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e)
    {M' : Finset (Sym2 V)} (hM' : M' ⊆ G.edgeFinset) (hdeg : ∀ v, #{e ∈ M' | v ∈ e} ≤ r) :
    ∑ e ∈ symmDiff (fac G W q) M', |slack G L r W q e|
      ≤ ∑ e ∈ fac G W q, (2 * L - W e) - ∑ e ∈ M', (2 * L - W e) + cerr G L W q p := by
  classical
  set M := fac G W q with hMdef
  set y : V → ℝ := fun v => L - zPot G L r W q v with hy
  have hy0 : ∀ v, 0 ≤ y v := fun v => sub_nonneg.2 (zPot_le hr v)
  have hy1 : ∀ v, y v ≤ 2 * L := fun v => by
    have h1 := ordAt_ge hB hr hL hW hr v
    have h2 := ordAt_ge hB hr hL hW (j := r + 1) (by omega) v
    simp only [hy, zPot]; linarith
  have hgain : ∀ M₁ : Finset (Sym2 V), M₁ ⊆ G.edgeFinset → ∑ e ∈ M₁, (2 * L - W e)
      = ∑ e ∈ M₁, slack G L r W q e + ∑ v, (#{e ∈ M₁ | v ∈ e} : ℝ) * y v := by
    intro M₁ h₁
    rw [← sum_deg (fun e he => edge_not_diag G (h₁ he)) y, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => simp only [slack, symF_mk, hy]; ring
  -- the open edges outside `M`
  set err : Sym2 V → ℝ := symF (fun a b => p a b - q a b) with herr
  have herr0 : ∀ e, 0 ≤ err e := fun e => by
    induction e using Sym2.ind with
    | _ a b => simp only [herr, symF_mk]; linarith [hB.hq' a b, hB.hq' b a]
  have hout : ∀ e ∈ G.edgeFinset, e ∉ M →
      slack G L r W q e ≤ if W e ≤ 2 * L then err e else 0 := by
    intro e he hne
    induction e using Sym2.ind with
    | _ a b =>
      split_ifs with h
      · exact slack_le hB hr (by simpa using he) hne
      · have h1 := zPot_le (G := G) (L := L) (W := W) (q := q) hr a
        have h2 := zPot_le (G := G) (L := L) (W := W) (q := q) hr b
        simp only [slack, symF_mk]; linarith
  have hin : ∀ e ∈ M, 0 ≤ slack G L r W q e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact slack_nonneg hB hr he
  -- the slacks
  have hs1 : ∑ e ∈ symmDiff M M', |slack G L r W q e|
      ≤ ∑ e ∈ M, slack G L r W q e - ∑ e ∈ M', slack G L r W q e
        + 2 * ∑ e ∈ G.edgeFinset with W e ≤ 2 * L, err e := by
    have e1 : ∑ e ∈ symmDiff M M', |slack G L r W q e|
        = ∑ e ∈ M \ M', |slack G L r W q e| + ∑ e ∈ M' \ M, |slack G L r W q e| := by
      rw [symmDiff_def]
      exact sum_union (disjoint_sdiff_sdiff)
    have e2 : ∑ e ∈ M \ M', |slack G L r W q e| = ∑ e ∈ M \ M', slack G L r W q e :=
      sum_congr rfl fun e he => abs_of_nonneg (hin e (mem_sdiff.1 he).1)
    have e3 : ∑ e ∈ M' \ M, |slack G L r W q e|
        ≤ ∑ e ∈ M' \ M, (2 * (if W e ≤ 2 * L then err e else 0) - slack G L r W q e) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 he
      have h3 := hout e (hM' h1) h2
      have h4 : (0:ℝ) ≤ if W e ≤ 2 * L then err e else 0 := by
        split_ifs; exacts [herr0 e, le_rfl]
      rw [abs_le]; constructor <;> linarith
    have e4 : ∑ e ∈ M' \ M, (if W e ≤ 2 * L then err e else 0)
        ≤ ∑ e ∈ G.edgeFinset with W e ≤ 2 * L, err e := by
      rw [sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hM') fun e _ _ => ?_
      split_ifs; exacts [herr0 e, le_rfl]
    have e5 := sum_sdiff_sub_sum_sdiff (s₁ := M) (s₂ := M') (f := slack G L r W q)
    rw [sum_sub_distrib, ← mul_sum] at e3
    rw [e1, e2]; linarith
  -- the degrees
  have hs2 : ∑ v, (#{e ∈ M' | v ∈ e} : ℝ) * y v - ∑ v, (#{e ∈ M | v ∈ e} : ℝ) * y v
      ≤ 4 * L * #(facP G W p \ M) := by
    have e1 : (4 * L * #(facP G W p \ M) : ℝ)
        = ∑ v, (#{e ∈ facP G W p \ M | v ∈ e} : ℝ) * (2 * L) := by
      rw [← sum_deg (M := facP G W p \ M)
        (fun e he => edge_not_diag G ((mem_filter.1 (mem_sdiff.1 he).1).1)) (fun _ => 2 * L)]
      rw [sum_congr rfl fun e _ => (show symF (fun _ _ => 2 * L) e = 4 * L by
        induction e using Sym2.ind with
        | _ a b => simp only [symF_mk]; ring), sum_const, nsmul_eq_mul]
      ring
    rw [e1, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h : #{e ∈ facP G W p | v ∈ e} < r
    · have : y v = 0 := by simp only [hy]; rw [zPot_eq hB hr h, sub_self]
      rw [this]; simp only [mul_zero, sub_zero]; positivity
    · have h1 : #{e ∈ facP G W p | v ∈ e} = #{e ∈ facP G W p \ M | v ∈ e} + #{e ∈ M | v ∈ e} := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext e
          simp only [mem_filter, mem_union, mem_sdiff]
          constructor
          · rintro ⟨a, b⟩
            by_cases hc : e ∈ M
            · exact Or.inr ⟨hc, b⟩
            · exact Or.inl ⟨⟨a, hc⟩, b⟩
          · rintro (⟨⟨a, _⟩, b⟩ | ⟨a, b⟩)
            · exact ⟨a, b⟩
            · exact ⟨fac_subset_facP hB a, b⟩
        · rw [disjoint_left]
          intro e he he'
          exact (mem_sdiff.1 (mem_filter.1 he).1).2 (mem_filter.1 he').1
      have h2 : (#{e ∈ M' | v ∈ e} : ℝ) ≤ #{e ∈ facP G W p \ M | v ∈ e} + #{e ∈ M | v ∈ e} := by
        have := hdeg v
        exact_mod_cast (by omega)
      have h3 := hy0 v
      have h4 := hy1 v
      have h5 : (0:ℝ) ≤ #{e ∈ facP G W p \ M | v ∈ e} := Nat.cast_nonneg _
      nlinarith
  rw [hgain M fac_subset, hgain M' hM']
  unfold cerr
  linarith

/-! ## The messages of depth `k` -/

/-- The message from `v` to `u` computed at depth `k` from the values `L` (`true`) or `-L`
(`false`). -/
noncomputable def msg (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (r : ℕ)
    (W : Sym2 V → ℝ) : ℕ → Bool → V → V → ℝ
  | 0, b => fun _ _ => if b then L else -L
  | k + 1, b => fun v u => capOrd L r ((G.neighborFinset v).erase u)
      fun u' => W s(v, u') - msg G L r W k (!b) u' v

lemma msg_mem (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) (k : ℕ) (b : Bool) (v u : V) :
    -L ≤ msg G L r W k b v u ∧ msg G L r W k b v u ≤ L := by
  induction k generalizing b v u with
  | zero => cases b <;> simp [msg] <;> linarith
  | succ k ih =>
    exact ⟨neg_le_capOrd hr hL fun u' _ => by linarith [hW s(v, u'), (ih (!b) u' v).2],
      capOrd_le hr⟩

lemma msg_step (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) (k : ℕ) :
    (∀ v u, msg G L r W k false v u ≤ msg G L r W (k+1) false v u) ∧
    ∀ v u, msg G L r W (k+1) true v u ≤ msg G L r W k true v u := by
  induction k with
  | zero =>
    exact ⟨fun v u => (msg_mem hr hL hW 1 false v u).1, fun v u => (msg_mem hr hL hW 1 true v u).2⟩
  | succ k ih =>
    exact ⟨fun v u => capOrd_mono hr fun u' _ => sub_le_sub_left (ih.2 u' v) _,
      fun v u => capOrd_mono hr fun u' _ => sub_le_sub_left (ih.1 u' v) _⟩

lemma msg_le (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) (k : ℕ) (v u : V) :
    msg G L r W k false v u ≤ msg G L r W k true v u := by
  induction k generalizing v u with
  | zero => simp [msg]; linarith
  | succ k ih => exact capOrd_mono hr fun u' _ => sub_le_sub_left (ih u' v) _

theorem bracket_msg (hr : 1 ≤ r) (hL : 0 ≤ L) (hW : ∀ e, 0 ≤ W e) (k : ℕ) :
    Bracket G L r W (msg G L r W (k+1) false) (msg G L r W (k+1) true) := by
  have hs := msg_step (G := G) hr hL hW k
  have hle := msg_le (G := G) hr hL hW
  refine ⟨fun v u => ?_, fun v u => hle _ v u, fun v u => ?_, fun v u => ?_,
    fun v u => (msg_mem hr hL hW _ _ v u).1⟩
  · exact capOrd_mono hr fun u' _ => sub_le_sub_left ((hle (k+1) u' v).trans (hs.2 u' v)) _
  · exact capOrd_mono hr fun u' _ => sub_le_sub_left (hs.1 u' v) _
  · exact capOrd_mono hr fun u' _ => sub_le_sub_left ((hs.1 u' v).trans (hle (k+1) u' v)) _

end Tours
