module

public import LatinSeq.Moments.Step

@[expose] public section

/-!
# Paths of new vertices

A path from the column `u` to the symbol `v` through the pairs (column, symbol) of a list `l`: its edges are
`(u, hd v l)` and, for every `x :: l'`, the edges `x` and `(x.1, hd v l')`.

* `Lev.chain`: the edge `uv` may be replaced by a path, at the cost of `(-1/pq)^|l|`;
* `exists_family`: a large family of paths whose sum is a matrix product, controlled by the norm.
-/

namespace LatinSeq.Moments

open Finset Equiv
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- The symbol reached by the first edge. -/
def hd (v : Fin n) : List (Fin n × Fin n) → Fin n
  | [] => v
  | x :: _ => x.2

/-- `H` and the edges of the path after the first one. -/
def RS (H : Finset (Fin n × Fin n)) (v : Fin n) : List (Fin n × Fin n) → Finset (Fin n × Fin n)
  | [] => H
  | x :: l => insert x (insert (x.1, hd v l) (RS H v l))

/-- The vertices of the list are new and distinct. -/
def Val (VL VR : Finset (Fin n)) : List (Fin n × Fin n) → Prop
  | [] => True
  | x :: l => Val VL VR l ∧ (x.1 ∉ VL ∧ x.2 ∉ VR) ∧ ∀ e ∈ l, e.1 ≠ x.1 ∧ e.2 ≠ x.2

/-- The product of the centred variables of the path after the first edge. -/
def cr (j : ℕ) (v : Fin n) (G : Bip n) : List (Fin n × Fin n) → ℝ
  | [] => 1
  | x :: l => cen j G x * (cen j G (x.1, hd v l) * cr j v G l)

/-- The columns met so far. -/
def aL (V : Finset (Fin n)) (l : List (Fin n × Fin n)) : Finset (Fin n) := V ∪ (l.map Prod.fst).toFinset

/-- The symbols met so far. -/
def aR (V : Finset (Fin n)) (l : List (Fin n × Fin n)) : Finset (Fin n) := V ∪ (l.map Prod.snd).toFinset

lemma card_aL (V : Finset (Fin n)) (l : List (Fin n × Fin n)) : (aL V l).card ≤ V.card + l.length :=
  (card_union_le _ _).trans (Nat.add_le_add_left ((List.toFinset_card_le _).trans (by simp)) _)

lemma card_aR (V : Finset (Fin n)) (l : List (Fin n × Fin n)) : (aR V l).card ≤ V.card + l.length :=
  (card_union_le _ _).trans (Nat.add_le_add_left ((List.toFinset_card_le _).trans (by simp)) _)

lemma aL_mono (V : Finset (Fin n)) (x) (l : List (Fin n × Fin n)) : aL V l ⊆ aL V (x :: l) := by
  intro y hy
  simp only [aL, mem_union, List.mem_toFinset, List.map_cons, List.mem_cons] at hy ⊢
  tauto

lemma aR_mono (V : Finset (Fin n)) (x) (l : List (Fin n × Fin n)) : aR V l ⊆ aR V (x :: l) := by
  intro y hy
  simp only [aR, mem_union, List.mem_toFinset, List.map_cons, List.mem_cons] at hy ⊢
  tauto

section Path
variable {VL VR : Finset (Fin n)} {H : Finset (Fin n × Fin n)} {u v : Fin n}

lemma Val.new {x} {l : List (Fin n × Fin n)} (h : Val VL VR (x :: l)) : x.1 ∉ aL VL l ∧ x.2 ∉ aR VR l := by
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h
  simp only [aL, aR, mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
  exact ⟨⟨h1, fun e he => (h3 e he).1⟩, h2, fun e he => (h3 e he).2⟩

lemma hd_mem (hv : v ∈ VR) (l : List (Fin n × Fin n)) : hd v l ∈ aR VR l := by
  cases l with
  | nil => exact mem_union_left _ hv
  | cons x l => exact mem_union_right _ (by simp [hd])

lemma RS_mem (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) (hv : v ∈ VR) (l : List (Fin n × Fin n)) :
    ∀ e ∈ RS H v l, e.1 ∈ aL VL l ∧ e.2 ∈ aR VR l := by
  induction l with
  | nil => exact fun e he => ⟨mem_union_left _ (h1 e he), mem_union_left _ (h2 e he)⟩
  | cons x l ih =>
    intro e he
    have q1 : x.1 ∈ aL VL (x :: l) := mem_union_right _ (by simp)
    have q2 : x.2 ∈ aR VR (x :: l) := mem_union_right _ (by simp)
    rcases mem_insert.1 he with rfl | he
    · exact ⟨q1, q2⟩
    rcases mem_insert.1 he with rfl | he
    · exact ⟨q1, aR_mono _ _ _ (hd_mem hv l)⟩
    · exact ⟨aL_mono _ _ _ (ih e he).1, aR_mono _ _ _ (ih e he).2⟩

lemma first_notMem (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) (hu : u ∈ VL) (hv : v ∈ VR) (he : (u, v) ∉ H)
    {l : List (Fin n × Fin n)} (hl : Val VL VR l) : (u, hd v l) ∉ RS H v l := by
  cases l with
  | nil => exact he
  | cons x l =>
    have hne : u ≠ x.1 := fun e => hl.2.1.1 (e ▸ hu)
    have hnew := hl.new
    simp only [RS, hd, mem_insert, not_or]
    refine ⟨fun e => hne (congrArg Prod.fst e), fun e => hne (congrArg Prod.fst e), fun h => ?_⟩
    exact hnew.2 (RS_mem h1 h2 hv l _ h).2

lemma cons_notMem (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) (hv : v ∈ VR) {x}
    {l : List (Fin n × Fin n)} (hl : Val VL VR (x :: l)) :
    (x.1, hd v l) ∉ RS H v l ∧ x ∉ insert (x.1, hd v l) (RS H v l) := by
  have hnew := hl.new
  refine ⟨fun h => hnew.1 (RS_mem h1 h2 hv l _ h).1, fun h => ?_⟩
  rcases mem_insert.1 h with h | h
  · refine hnew.2 ?_
    rw [congrArg Prod.snd h]
    exact hd_mem hv l
  · exact hnew.1 (RS_mem h1 h2 hv l _ h).1

lemma card_RS (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) (hv : v ∈ VR) :
    ∀ l : List (Fin n × Fin n), Val VL VR l → (RS H v l).card = H.card + 2 * l.length
  | [], _ => rfl
  | x :: l, hl => by
    obtain ⟨q1, q2⟩ := cons_notMem h1 h2 hv hl
    rw [RS, card_insert_of_notMem q2, card_insert_of_notMem q1, card_RS h1 h2 hv l hl.1, List.length_cons]
    ring

lemma aH_RS (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR) (hv : v ∈ VR) (G : Bip n) :
    ∀ l : List (Fin n × Fin n), Val VL VR l → aH j (RS H v l) G = aH j H G * cr j v G l
  | [], _ => by simp [RS, cr]
  | x :: l, hl => by
    obtain ⟨q1, q2⟩ := cons_notMem h1 h2 hv hl
    rw [RS, aH_insert q2, aH_insert q1, aH_RS h1 h2 hv G l hl.1, cr]
    ring

variable {K : ℕ} {B : ℕ → ℝ}

/-- The edge `uv` is replaced by a path. -/
lemma Lev.chain (L : Lev n j K B) (hj2 : 2 * j ≤ n) (h1 : ∀ e ∈ H, e.1 ∈ VL) (h2 : ∀ e ∈ H, e.2 ∈ VR)
    (hu : u ∈ VL) (hv : v ∈ VR) (he : (u, v) ∉ H) {ν m : ℕ} (hν : 2 * ν ≤ n) (hm : m ≤ H.card - 1) :
    ∀ l : List (Fin n × Fin n), Val VL VR l → VL.card + l.length ≤ ν → VR.card + l.length ≤ ν →
      H.card + 2 * l.length + 1 ≤ K →
      |EL n j (aH j (insert (u, v) H)) - (-(pdens n j * (1 - pdens n j))⁻¹) ^ l.length *
          EL n j (aH j (insert (u, hd v l) (RS H v l)))| ≤
        l.length * (64 * ν / n * (pdens n j ^ H.card * B m)) := by
  have hp0 := pdens_pos L.j1 L.jn
  set p := pdens n j with hp
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos u
  have hp2 : 2 * p ≤ 1 := by
    rw [hp, pdens, mul_div_assoc', div_le_one hn]; exact_mod_cast hj2
  set c := p * (1 - p) with hc
  have hc0 : p / 2 ≤ c := by rw [hc]; nlinarith
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have hci : c⁻¹ ≤ 2 / p := by
    rw [← inv_div]; exact inv_anti₀ (by positivity) hc0
  intro l
  induction l with
  | nil => intro _ _ _ _; simp [hd, RS]
  | cons x l ih =>
    intro hl hL hR hK
    rw [List.length_cons] at hL hR hK
    have i := ih hl.1 (by omega) (by omega) (by omega)
    have hnew := hl.new
    have cR := card_RS (H := H) h1 h2 hv l hl.1
    have key := L.recursion (VL := aL VL l) (VR := aR VR l) (ν := ν) (H := RS H v l)
      (by have := card_aL VL l; omega) (by have := card_aR VR l; omega) (by have := card_aL VL l; omega)
      (by have := card_aR VR l; omega) (fun e h => (RS_mem h1 h2 hv l e h).1) (fun e h => (RS_mem h1 h2 hv l e h).2)
      (u := u) (v := hd v l) (a := x.1) (b := x.2) (mem_union_left _ hu) (hd_mem hv l) hnew.1 hnew.2
      (first_notMem h1 h2 hu hv he hl.1) (by omega) (m := m) (by omega)
    rw [← hp, ← hc, cR] at key
    set X := EL n j (aH j (insert (u, hd v l) (RS H v l))) with hX
    have eX' : insert (u, x.2) (insert (x.1, x.2) (insert (x.1, hd v l) (RS H v l))) =
        insert (u, hd v (x :: l)) (RS H v (x :: l)) := rfl
    rw [eX'] at key
    set X' := EL n j (aH j (insert (u, hd v (x :: l)) (RS H v (x :: l)))) with hX'
    set k := l.length with hk
    rw [List.length_cons, ← hk]
    have split : EL n j (aH j (insert (u, v) H)) - (-c⁻¹) ^ (k + 1) * X' =
        (EL n j (aH j (insert (u, v) H)) - (-c⁻¹) ^ k * X) + -((-c⁻¹) ^ (k + 1) * (c * X + X')) := by
      have : (-c⁻¹) ^ (k + 1) * (c * X) = -((-c⁻¹) ^ k * X) := by
        rw [pow_succ]; field_simp
      rw [mul_add, this]; ring
    rw [split]
    have B0 := L.B0 m
    have step : |-((-c⁻¹) ^ (k + 1) * (c * X + X'))| ≤ 64 * ν / n * (p ^ H.card * B m) := by
      rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos (inv_pos.2 hcpos)]
      refine (mul_le_mul (pow_le_pow_left₀ (inv_pos.2 hcpos).le hci _) key (abs_nonneg _) (by positivity)).trans ?_
      have e : (2 / p) ^ (k + 1) * (32 * ν / n * (p ^ (H.card + 2 * k + 1) * B m)) =
          (2 * p) ^ k * (64 * ν / n * (p ^ H.card * B m)) := by
        rw [div_pow, show H.card + 2 * k + 1 = H.card + k + (k + 1) by ring, pow_add p _ (k + 1), pow_add p H.card,
          mul_pow, pow_succ (2 : ℝ)]
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hp2)
    refine (abs_add_le _ _).trans ((add_le_add i step).trans_eq ?_)
    push_cast; ring

end Path

/-! ## The norm -/

/-- The bound for the transposed matrix. -/
lemma op_transpose {τ : ℝ} {G : Bip n}
    (h : ∀ x : Fin n → ℝ, ∑ c, (∑ s, cen j G (c, s) * x s) ^ 2 ≤ τ ^ 2 * ∑ s, x s ^ 2) (x : Fin n → ℝ) :
    ∑ s, (∑ c, cen j G (c, s) * x c) ^ 2 ≤ τ ^ 2 * ∑ c, x c ^ 2 := by
  set y : Fin n → ℝ := fun s => ∑ c, cen j G (c, s) * x c with hy
  set S := ∑ s, y s ^ 2 with hS
  have e : S = ∑ c, x c * ∑ s, cen j G (c, s) * y s := by
    simp only [hS, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sq]
    nth_rewrite 1 [hy]
    dsimp only
    rw [sum_mul]
    exact sum_congr rfl fun c _ => by ring
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq univ x fun c => ∑ s, cen j G (c, s) * y s
  rw [← e] at cs
  have X0 : 0 ≤ ∑ c, x c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 := cs.trans (mul_le_mul_of_nonneg_left (h y) X0)
  rcases S0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc S * S = S ^ 2 := by ring
      _ ≤ (∑ c, x c ^ 2) * (τ ^ 2 * ∑ s, y s ^ 2) := h2
      _ = τ ^ 2 * (∑ c, x c ^ 2) * S := by rw [hS]; ring

lemma sum_ite_sq_le (A : Finset (Fin n)) (w : Fin n → ℝ) : ∑ a, (if a ∈ A then w a else 0) ^ 2 ≤ ∑ a, w a ^ 2 :=
  sum_le_sum fun a _ => by split_ifs; exacts [le_rfl, by simpa using sq_nonneg (w a)]

/-- A family of `t^(2k)` paths with `k` new pairs; its sum is controlled by the norm. -/
lemma exists_family (VL VR : Finset (Fin n)) (v : Fin n) (t : ℕ) : ∀ k : ℕ, VL.card + k * t ≤ n →
    VR.card + k * t ≤ n → ∃ (Λ : Finset (List (Fin n × Fin n))) (UL UR : Finset (Fin n)), VL ⊆ UL ∧ VR ⊆ UR ∧
      UL.card ≤ VL.card + k * t ∧ UR.card ≤ VR.card + k * t ∧ Λ.card = (t * t) ^ k ∧
      (∀ l ∈ Λ, Val VL VR l ∧ l.length = k ∧ ∀ e ∈ l, e.1 ∈ UL ∧ e.2 ∈ UR) ∧
      ∀ (j : ℕ) (G : Bip n) (τ : ℝ),
        (∀ x : Fin n → ℝ, ∑ c, (∑ s, cen j G (c, s) * x s) ^ 2 ≤ τ ^ 2 * ∑ s, x s ^ 2) →
        ∑ x, (∑ l ∈ Λ, cen j G (x, hd v l) * cr j v G l) ^ 2 ≤ (τ ^ 2) ^ (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨{[]}, VL, VR, subset_rfl, subset_rfl, by simp, by simp, by simp, ?_, fun j G τ h => ?_⟩
    · intro l hl
      rw [mem_singleton] at hl
      subst hl
      exact ⟨trivial, rfl, by simp⟩
    · have := h (Pi.single v 1)
      simpa [Pi.single_apply, hd, cr] using this
  | succ k ih =>
    intro hL hR
    have ek : (k + 1) * t = k * t + t := by ring
    obtain ⟨Λ, UL, UR, sL, sR, cL, cR, cΛ, hΛ, nΛ⟩ := ih (by omega) (by omega)
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := ULᶜ) (n := t) (by rw [card_compl, Fintype.card_fin]; omega)
    obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := URᶜ) (n := t) (by rw [card_compl, Fintype.card_fin]; omega)
    have inj : Set.InjOn (fun q : (Fin n × Fin n) × List (Fin n × Fin n) => q.1 :: q.2)
        (((A ×ˢ B) ×ˢ Λ : Finset _) : Set _) := by
      rintro ⟨a, l⟩ _ ⟨a', l'⟩ _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    refine ⟨((A ×ˢ B) ×ˢ Λ).image fun q => q.1 :: q.2, UL ∪ A, UR ∪ B, sL.trans subset_union_left,
      sR.trans subset_union_left, ?_, ?_, ?_, ?_, fun j G τ h => ?_⟩
    · exact (card_union_le _ _).trans (by omega)
    · exact (card_union_le _ _).trans (by omega)
    · rw [card_image_of_injOn inj, card_product, card_product, cA, cB, cΛ, pow_succ]; ring
    · intro l hl
      obtain ⟨⟨x, l'⟩, hq, rfl⟩ := mem_image.1 hl
      rw [mem_product, mem_product] at hq
      obtain ⟨⟨hx1, hx2⟩, hl'⟩ := hq
      obtain ⟨q1, q2, q3⟩ := hΛ l' hl'
      have nx1 := mem_compl.1 (hA hx1)
      have nx2 := mem_compl.1 (hB hx2)
      refine ⟨⟨q1, ⟨fun h => nx1 (sL h), fun h => nx2 (sR h)⟩, fun e he => ⟨fun h => nx1 (h ▸ (q3 e he).1),
        fun h => nx2 (h ▸ (q3 e he).2)⟩⟩, by simp [q2], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨mem_union_right _ hx1, mem_union_right _ hx2⟩
      · exact ⟨mem_union_left _ (q3 e he).1, mem_union_left _ (q3 e he).2⟩
    · set w : Fin n → ℝ := fun x => ∑ l ∈ Λ, cen j G (x, hd v l) * cr j v G l with hw
      set y : Fin n → ℝ := fun s => ∑ a, cen j G (a, s) * if a ∈ A then w a else 0 with hy
      have e : ∀ x, ∑ l ∈ ((A ×ˢ B) ×ˢ Λ).image (fun q => q.1 :: q.2), cen j G (x, hd v l) * cr j v G l =
          ∑ s, cen j G (x, s) * if s ∈ B then y s else 0 := by
        intro x
        rw [sum_image inj, sum_product, sum_product, sum_comm]
        simp only [mul_ite, mul_zero]
        rw [sum_ite_mem, univ_inter]
        refine sum_congr rfl fun b _ => ?_
        simp only [hy, mul_ite, mul_zero]
        rw [sum_ite_mem, univ_inter, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [hw]
        dsimp only
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [cr]
        simp only [hd]
      simp only [e]
      have T0 : 0 ≤ τ ^ 2 := sq_nonneg _
      refine (h _).trans ((mul_le_mul_of_nonneg_left ((sum_ite_sq_le B y).trans ((op_transpose h _).trans
        (mul_le_mul_of_nonneg_left ((sum_ite_sq_le A w).trans (nΛ j G τ h)) T0))) T0).trans_eq ?_)
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]; ring

end

end LatinSeq.Moments
