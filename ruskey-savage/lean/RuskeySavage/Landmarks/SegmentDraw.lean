module

public import RuskeySavage.Landmarks.SegmentKernel

@[expose] public section

/-!
# The landmark theorem: the law on segment actions (three windows)
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (A Z : Finset ι) (R t : ℕ)

/-! ## A window as a pair of chains -/

/-- `a` = the forward circuits, `b` = the backward ones, last first. -/
def cmb (a b : Fin t → κ) : Fin (2 * t) → κ := fun s =>
  if h : (s : ℕ) < t then a ⟨s, h⟩ else b ⟨2 * t - 1 - s, by have := s.2; omega⟩

def halves : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨j, by have := j.2; omega⟩)
      (fun j => ⟨2 * t - 1 - j, by have := j.2; omega⟩)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [two_mul]⟩
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg _ (Fin.ext h)
    · have := i.2; have := j.2; omega
    · have := i.2; have := j.2; omega
    · have := i.2; have := j.2
      exact congrArg _ (Fin.ext (by omega))

lemma cmb_inl (a b : Fin t → κ) (j : Fin t) : cmb t a b (halves t (Sum.inl j)) = a j := by
  unfold cmb
  rw [dif_pos (show ((halves t (Sum.inl j) : Fin (2 * t)) : ℕ) < t from j.2)]
  rfl

lemma cmb_inr (a b : Fin t → κ) (j : Fin t) : cmb t a b (halves t (Sum.inr j)) = b j := by
  have h : ((halves t (Sum.inr j) : Fin (2 * t)) : ℕ) = 2 * t - 1 - j := rfl
  have := j.2
  unfold cmb
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by change 2 * t - 1 - (2 * t - 1 - (j : ℕ)) = j; omega)

lemma cmb_inj : Function.Injective fun p : (Fin t → κ) × (Fin t → κ) => cmb t p.1 p.2 := by
  intro p q h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have := congrFun h (halves t (Sum.inl j))
    simpa only [cmb_inl] using this
  · have := congrFun h (halves t (Sum.inr j))
    simpa only [cmb_inr] using this

lemma prod_cmb (w : Equiv.Perm ι) (a b : Fin t → κ) :
    ∏ s, F.K w (cmb t a b s) = wt F w (List.ofFn a) * wt F w (List.ofFn b) := by
  rw [← (halves t).prod_comp, Fintype.prod_sum_type]
  simp only [cmb_inl, cmb_inr]
  unfold wt
  rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  rfl

/-! ## Good circuits of a window -/

variable (w : Equiv.Perm ι) (S : Finset ι)

open Classical in
def goodW (g d gT dT : ι) : Finset (Fin (2 * t) → κ) :=
  ((univ.filter fun a : Fin t → κ => fok F A w S (List.ofFn a) {gT} g) ×ˢ
    (univ.filter fun b : Fin t → κ => bok F Z w S (List.ofFn b) {dT} d)).image
      fun p => cmb t p.1 p.2

open Classical in
def massW (g d gT dT : ι) : ℝ := ∑ c ∈ goodW F A Z t w S g d gT dT, ∏ s, F.K w (c s)

open Classical in
lemma massW_eq (g d gT dT : ι) : massW F A Z t w S g d gT dT =
    (∑ l ∈ words κ t, if fok F A w S l {gT} g then wt F w l else 0) *
      ∑ l ∈ words κ t, if bok F Z w S l {dT} d then wt F w l else 0 := by
  unfold massW goodW
  rw [sum_image (cmb_inj t).injOn, sum_product, ← sum_ofFn t, ← sum_ofFn t, ← sum_filter,
    ← sum_filter, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => prod_cmb F t w a b

/-! ## Three good windows form a valid action -/

variable {x₀ : ι}

open Classical in
lemma window_valid (ht : 0 < t) (hw : w ∈ F.Om) (hS : S = segSet R w x₀)
    (inj : ∀ i ≤ R, ∀ j ≤ R, (w : ι → ι)^[i] x₀ = (w : ι → ι)^[j] x₀ → i = j)
    (free : ∀ m, ¬ F.ex ((w : ι → ι)^[m] x₀))
    (i : Fin 3 → Fin (R + 1)) (sep01 : (i 0 : ℕ) + 2 * t ≤ i 1) (sep12 : (i 1 : ℕ) + 2 * t ≤ i 2)
    (sep2 : (i 2 : ℕ) + 2 * t ≤ R)
    (lv : Function.Injective fun j : Fin 3 × Fin (2 * t) =>
      (((i j.1 : ℕ) + (j.2 : ℕ) : ℕ) : ZMod k))
    (c : Fin 3 → Fin (2 * t) → κ)
    (hc : ∀ q, c q ∈ goodW F A Z t w S ((w : ι → ι)^[i q] x₀)
      ((w : ι → ι)^[(i q : ℕ) + 2 * t] x₀) ((w : ι → ι)^[i q] x₀)
      ((w : ι → ι)^[(i q : ℕ) + 2 * t - 1] x₀)) :
    SegValid F R t ht A Z w (x₀, i, fun j => c j.1 j.2) := by
  have sepR : ∀ q, (i q : ℕ) + 2 * t ≤ R := by
    intro q
    match q with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  have H : ∀ q, ∃ a b : Fin t → κ, fok F A w S (List.ofFn a) {(w : ι → ι)^[i q] x₀}
        ((w : ι → ι)^[i q] x₀) ∧
      bok F Z w S (List.ofFn b) {(w : ι → ι)^[(i q : ℕ) + 2 * t - 1] x₀}
        ((w : ι → ι)^[(i q : ℕ) + 2 * t] x₀) ∧ cmb t a b = c q := by
    intro q
    obtain ⟨p, hp, e⟩ := mem_image.1 (hc q)
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact ⟨p.1, p.2, (mem_filter.1 h1).2, (mem_filter.1 h2).2, e⟩
  choose a b ha hb hab using H
  set cc : Fin 3 × Fin (2 * t) → κ := fun j => c j.1 j.2 with hcc
  set an : Fin 3 → ℕ → κ := fun q m => cq t ht cc q m with han
  set bn : Fin 3 → ℕ → κ := fun q e => cq t ht cc q (2 * t - 1 - e) with hbn
  have ea : ∀ q, ∀ j : Fin t, an q j = a q j := by
    intro q j
    have := j.2
    have h1 : an q j = cc (q, halves t (Sum.inl j)) := by
      rw [← cq_val t ht cc]; rfl
    rw [h1, hcc]
    change c q _ = _
    rw [← hab q, cmb_inl]
  have eb : ∀ q, ∀ j : Fin t, bn q j = b q j := by
    intro q j
    have h1 : bn q j = cc (q, halves t (Sum.inr j)) := by
      rw [← cq_val t ht cc]; rfl
    rw [h1, hcc]
    change c q _ = _
    rw [← hab q, cmb_inr]
  have SA : ∀ q, (∀ s < t, al F w (an q) ((w : ι → ι)^[i q] x₀) s ∈ F.rows (an q s) ∧
      F.K w (an q s) ≠ 0 ∧ ∀ v ∈ F.rows (an q s), v ∈ S → s = 0 ∧ v ∈
        ({(w : ι → ι)^[i q] x₀} : Finset ι)) ∧ al F w (an q) ((w : ι → ι)^[i q] x₀) t ∈ A := by
    intro q
    refine fok_spec F A w S t (an q) _ _ ?_
    rw [show (fun j : Fin t => an q j) = a q from funext (ea q)]
    exact ha q
  have SB : ∀ q, (∀ s < t, w⁻¹ (be F w (bn q) ((w : ι → ι)^[(i q : ℕ) + 2 * t] x₀) s) ∈
      F.rows (bn q s) ∧ F.K w (bn q s) ≠ 0 ∧ ∀ v ∈ F.rows (bn q s), v ∈ S → s = 0 ∧ v ∈
        ({(w : ι → ι)^[(i q : ℕ) + 2 * t - 1] x₀} : Finset ι)) ∧
      be F w (bn q) ((w : ι → ι)^[(i q : ℕ) + 2 * t] x₀) t ∈ Z := by
    intro q
    refine bok_spec F Z w S t (bn q) _ _ ?_
    rw [show (fun j : Fin t => bn q j) = b q from funext (eb q)]
    exact hb q
  -- every circuit is one of the `an`, `bn`
  have cases' : ∀ (q : Fin 3) (s : Fin (2 * t)),
      ((s : ℕ) < t ∧ cc (q, s) = an q s) ∨
        (2 * t - 1 - (s : ℕ) < t ∧ cc (q, s) = bn q (2 * t - 1 - s)) := by
    intro q s
    have := s.2
    rcases lt_or_ge (s : ℕ) t with h | h
    · exact Or.inl ⟨h, (cq_val t ht cc q s).symm⟩
    · refine Or.inr ⟨by omega, ?_⟩
      simp only [hbn]
      rw [show 2 * t - 1 - (2 * t - 1 - (s : ℕ)) = s by omega, cq_val]
  refine ⟨sep01, sep12, sep2, inj, fun m _ => free m, lv, fun q s hs => ((SA q).1 s hs).1,
    fun q => (SA q).2, fun q e he => ((SB q).1 e he).1, fun q => (SB q).2, ?_, ?_⟩
  · intro q s v hv m hm e
    change v ∈ F.rows (cc (q, s)) at hv
    change v = (w : ι → ι)^[m] x₀ at e
    change ((s : ℕ) = 0 ∧ m = (i q : ℕ)) ∨ ((s : ℕ) = 2 * t - 1 ∧ m = (i q : ℕ) + 2 * t - 1)
    have vS : v ∈ S := by rw [hS, e]; exact segSet_mem R hm
    have := s.2
    have := sepR q
    rcases cases' q s with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h'] at hv
      obtain ⟨s0, hg⟩ := ((SA q).1 s h).2.2 v hv vS
      rw [mem_singleton, e] at hg
      exact Or.inl ⟨s0, inj m hm.le _ (by omega) hg⟩
    · rw [h'] at hv
      obtain ⟨s0, hg⟩ := ((SB q).1 _ h).2.2 v hv vS
      rw [mem_singleton, e] at hg
      exact Or.inr ⟨by omega, inj m hm.le _ (by omega) hg⟩
  · rintro ⟨q, s⟩
    change F.K w (cc (q, s)) ≠ 0
    rcases cases' q s with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h']; exact ((SA q).1 _ h).2.1
    · rw [h']; exact ((SB q).1 _ h).2.1

/-! ## The kernel -/

set_option maxHeartbeats 2000000 in
open Classical in
lemma seg_kernel (ht : 0 < t) (hw : w ∈ F.Om) {c ε χa ηl : ℝ} (c0 : 0 < c) (χ0 : 0 < χa) (ε0 : 0 ≤ ε)
    (hR : 1 ≤ R) {gmin : ℕ} (g0 : 0 < gmin) (k6 : 6 * t ≤ k) (hlen : 2 * t ≤ R / 10)
    (count : (gmin : ℝ) + 2 * ε * R + 4 * ηl / χa + 2 ≤ ((R / 10 / k : ℕ) : ℝ))
    (ε1 : ε ≤ 1)
    (inj : ∀ i ≤ R, ∀ j ≤ R, (w : ι → ι)^[i] x₀ = (w : ι → ι)^[j] x₀ → i = j)
    (free : ∀ m, ¬ F.ex ((w : ι → ι)^[m] x₀))
    (avail : ∀ S : Finset ι, S.card ≤ R → ∃ Ex : Finset ι, (Ex.card : ℝ) ≤ ε * S.card ∧
      (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c * F.P u (w v) ≤
        ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
          ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
      ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2)
    (accA : ∀ v, ¬ F.ex v → χa ≤ iterP F.P t (ind A) v)
    (accZ : ∀ v, ¬ F.en v → χa ≤ iterP (fun a b => F.P b a) t (ind Z) v)
    (lossA : ∀ U F0 : Finset ι, U.card ≤ R → F0.card ≤ 4 * R →
      ∑ u ∈ U, (iterP F.P t (ind A) u - iterP (restr F.P F0) t (ind A) u) ≤ ηl)
    (lossZ : ∀ U F0 : Finset ι, U.card ≤ R → F0.card ≤ 4 * R →
      ∑ u ∈ U, (iterP (fun a b => F.P b a) t (ind Z) u -
        iterP (restr (fun a b => F.P b a) F0) t (ind Z) u) ≤ ηl) :
    ∃ q : Ds ι κ R t → ℝ, (∀ d, 0 ≤ q d) ∧ ∑ d, q d = 1 ∧
      ∀ d, q d ≠ 0 → SegValid F R t ht A Z w d ∧ d.1 = x₀ ∧
        q d ≤ ((1 / (gmin : ℝ)) ^ 3 * (1 / (c ^ t * (χa / 2)) ^ 2) ^ 3) *
          wt F w (segCirc R t d) := by
  have c0' := c0.le
  set u : ℕ → ι := fun m => (w : ι → ι)^[m] x₀ with hu
  set S := segSet R w x₀ with hSdef
  have Sc : S.card ≤ R := card_image_le.trans_eq (card_range R)
  obtain ⟨Ex, hE, hcirc, _⟩ := avail S Sc
  have hE' : (Ex.card : ℝ) ≤ ε * R :=
    hE.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Sc) ε0)
  set S1 := (range (R + 1)).image u with hS1
  set F0 := S1 ∪ Ex ∪ Ex.image w with hF0
  have S1c : S1.card ≤ R + 1 := card_image_le.trans_eq (card_range _)
  have Exc : Ex.card ≤ R := by
    have h1 : (Ex.card : ℝ) ≤ R := hE'.trans (mul_le_of_le_one_left (Nat.cast_nonneg R) ε1)
    exact_mod_cast h1
  have F0c : F0.card ≤ 4 * R := by
    have h1 := card_union_le (S1 ∪ Ex) (Ex.image w)
    have h2 := card_union_le S1 Ex
    have h3 : (Ex.image w).card ≤ Ex.card := card_image_le
    rw [hF0]; omega
  have Ssub : S ⊆ F0 := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hm
    exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨m, mem_range.2 (by omega), rfl⟩))
  have wSsub : S.image w ⊆ F0 := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hm
    refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨m + 1, mem_range.2 (by omega), ?_⟩))
    exact Function.iterate_succ_apply' _ _ _
  have Esub : Ex ⊆ F0 := fun v hv => mem_union_left _ (mem_union_right _ hv)
  have wEsub : Ex.image w ⊆ F0 := fun v hv => mem_union_right _ hv
  -- the windows that fail
  set lA : ι → ℝ := fun v => iterP F.P t (ind A) v - iterP (restr F.P F0) t (ind A) v with hlA
  set lZ : ι → ℝ := fun v => iterP (fun a b => F.P b a) t (ind Z) v -
    iterP (restr (fun a b => F.P b a) F0) t (ind Z) v with hlZ
  set U1 := (range R).image u with hU1
  set U2 := (range R).image fun m => u (m + 1) with hU2
  have lnn : ∀ (Q : ι → ι → ℝ), (∀ a b, 0 ≤ Q a b) → ∀ (X : Finset ι) (j : ℕ) (v : ι),
      iterP (restr Q F0) j (ind X) v ≤ iterP Q j (ind X) v := by
    intro Q Q0 X j
    induction j with
    | zero => intro v; exact le_rfl
    | succ j ih =>
      intro v
      refine sum_le_sum fun y _ => ?_
      have i0 : 0 ≤ iterP (restr Q F0) j (ind X) y := iterP_nn (fun a b => by
        unfold restr; split_ifs
        · exact le_rfl
        · exact Q0 a b) (fun x => by unfold ind; split_ifs <;> norm_num) j y
      refine mul_le_mul ?_ (ih y) i0 (Q0 _ _)
      unfold restr; split_ifs
      · exact Q0 _ _
      · exact le_rfl
  have lA0 : ∀ v, 0 ≤ lA v := fun v => sub_nonneg.2 (lnn F.P F.P0 A t v)
  have lZ0 : ∀ v, 0 ≤ lZ v := fun v => sub_nonneg.2 (lnn _ (fun a b => F.P0 b a) Z t v)
  have η0 : 0 ≤ ηl := by simpa using lossA ∅ F0 (by simp) F0c
  have injR : ∀ a < R, ∀ b < R, u a = u b → a = b := fun a ha b hb e => inj a ha.le b hb.le e
  have injR1 : ∀ a < R, ∀ b < R, u (a + 1) = u (b + 1) → a = b := fun a ha b hb e => by
    have := inj (a + 1) (by omega) (b + 1) (by omega) e; omega
  have few : ∀ (f : ℕ → ι) (l : ι → ℝ), (∀ v, 0 ≤ l v) → (∀ a < R, ∀ b < R, f a = f b → a = b) →
      (∑ v ∈ (range R).image f, l v ≤ ηl) →
      (((range R).filter fun m => χa / 2 < l (f m)).card : ℝ) ≤ 2 * ηl / χa := by
    intro f l l0 finj hsum
    rw [sum_image (fun a ha b hb e => finj a (mem_range.1 ha) b (mem_range.1 hb) e)] at hsum
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun m => l (f m))
      (filter_subset (fun m => χa / 2 < l (f m)) (range R)) (fun _ _ _ => l0 _)
    have h2 := card_nsmul_le_sum ((range R).filter fun m => χa / 2 < l (f m)) (fun m => l (f m))
      (χa / 2) (fun m hm => (mem_filter.1 hm).2.le)
    rw [nsmul_eq_mul] at h2
    rw [le_div_iff₀ χ0]
    nlinarith
  set Bad := (range R).filter fun m => u m ∈ Ex ∨ u (m + 2 * t - 1) ∈ Ex ∨ χa / 2 < lA (u m) ∨
    χa / 2 < lZ (u (m + 2 * t)) with hBad
  -- shifted sums for the two ends
  have preEx : ∀ a : ℕ, (((range (R - a)).filter fun m => u (m + a) ∈ Ex).card : ℝ) ≤ ε * R := by
    intro a
    refine le_trans ?_ hE'
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun m => u (m + a))
      (fun m hm => (mem_filter.1 hm).2) fun x hx y hy e => ?_)
    have h1 := mem_range.1 (mem_filter.1 hx).1
    have h2 := mem_range.1 (mem_filter.1 hy).1
    have := inj (x + a) (by omega) (y + a) (by omega) e
    omega
  -- candidates of the tranche `q`
  set len := R / 10 with hlenD
  have len6 : 6 * len ≤ R := by omega
  set cand : Fin 3 → Finset ℕ := fun q =>
    (range (len / k - 2)).image fun j => k * (2 * q.1 * len / k + 1 + j) + 2 * t * q.1 with hcand
  have k0 : 0 < k := by omega
  have gk : 2 ≤ len / k := by
    by_contra h
    have h1 : ((len / k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show len / k ≤ 2 by omega)
    have h2 : (0 : ℝ) ≤ 2 * ε * R := by positivity
    have h3 : (1 : ℝ) ≤ gmin := by exact_mod_cast g0
    have h4 : 0 ≤ 4 * ηl / χa := by positivity
    linarith
  have candr : ∀ q : Fin 3, ∀ m ∈ cand q, 2 * q.1 * len ≤ m ∧ m < 2 * q.1 * len + len ∧
      m % k = 2 * t * q.1 := by
    intro q m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hm
    rw [mem_range] at hj
    have hq := q.2
    have h1 := Nat.div_add_mod (2 * q.1 * len) k
    have h2 := Nat.mod_lt (2 * q.1 * len) k0
    have h3 : k * (len / k) ≤ len := Nat.mul_div_le len k
    have h4 : k * (j + 2) ≤ k * (len / k) := Nat.mul_le_mul_left k (by omega)
    have h5 : 2 * t * q.1 < k := by
      have : 2 * t * q.1 ≤ 2 * t * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    have h6 : 2 * t * q.1 < k := h5
    refine ⟨?_, ?_, ?_⟩
    · have : k * (2 * q.1 * len / k + 1 + j) =
          k * (2 * q.1 * len / k) + k + k * j := by ring
      omega
    · have : k * (2 * q.1 * len / k + 1 + j) =
          k * (2 * q.1 * len / k) + k + k * j := by ring
      have e : k * (j + 2) = k * j + k + k := by ring
      omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h6]
  have candc : ∀ q : Fin 3, (cand q).card = len / k - 2 := by
    intro q
    rw [hcand, card_image_of_injective, card_range]
    intro a b h
    have := Nat.eq_of_mul_eq_mul_left k0 (Nat.add_right_cancel h)
    omega
  have candR : ∀ q : Fin 3, ∀ m ∈ cand q, m + 2 * t ≤ R := by
    intro q m hm
    have h := (candr q m hm).2.1
    have : 2 * q.1 * len ≤ 4 * len := Nat.mul_le_mul_right len (by omega)
    omega
  set Gi : Fin 3 → Finset (Fin (R + 1)) := fun q =>
    univ.filter fun i : Fin (R + 1) => (i : ℕ) ∈ cand q ∧ (i : ℕ) ∉ Bad with hGi
  have Gic : ∀ q, gmin ≤ (Gi q).card := by
    intro q
    have h1 : (cand q \ Bad).card ≤ (Gi q).card := by
      refine card_le_card_of_surjOn (fun i : Fin (R + 1) => (i : ℕ)) fun m hm => ?_
      obtain ⟨hm1, hm2⟩ := mem_sdiff.1 (mem_coe.1 hm)
      have := candR q m hm1
      exact ⟨⟨m, by omega⟩, by simp [hGi, hm1, hm2], rfl⟩
    have h2 := card_le_card_sdiff_add_card (s := cand q) (t := cand q ∩ Bad)
    have h3 : cand q \ (cand q ∩ Bad) = cand q \ Bad := sdiff_inter_self_left _ _
    rw [h3, candc] at h2
    have h4 : (((cand q ∩ Bad).card : ℕ) : ℝ) ≤ 2 * ε * R + 4 * ηl / χa := by
      set B1 := (range (R - 0)).filter fun m => u (m + 0) ∈ Ex with hB1
      set B2 := (range (R - (2 * t - 1))).filter fun m => u (m + (2 * t - 1)) ∈ Ex with hB2
      set B3 := (range R).filter fun m => χa / 2 < lA (u m) with hB3
      set B4 := (range (R + 1 - 2 * t)).filter fun m => χa / 2 < lZ (u (m + 2 * t)) with hB4
      have sub : cand q ∩ Bad ⊆ ((B1 ∪ B2) ∪ B3) ∪ B4 := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_inter.1 hm
        have := candR q m hm1
        obtain ⟨hmR, hbad⟩ := mem_filter.1 hm2
        rw [mem_range] at hmR
        simp only [mem_union, hB1, hB2, hB3, hB4, mem_filter, mem_range, Nat.add_zero, Nat.sub_zero]
        rcases hbad with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hmR, h⟩))
        · refine Or.inl (Or.inl (Or.inr ⟨by omega, ?_⟩))
          rwa [show m + (2 * t - 1) = m + 2 * t - 1 by omega]
        · exact Or.inl (Or.inr ⟨hmR, h⟩)
        · exact Or.inr ⟨by omega, h⟩
      have c3 : (B3.card : ℝ) ≤ 2 * ηl / χa :=
        few u lA lA0 injR (lossA U1 F0 (card_image_le.trans_eq (card_range R)) F0c)
      have c4 : (B4.card : ℝ) ≤ 2 * ηl / χa := by
        have h1 := few (fun m => u (m + 1)) lZ lZ0 injR1
          (lossZ U2 F0 (card_image_le.trans_eq (card_range R)) F0c)
        refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun m => m + (2 * t - 1))
          (fun m hm => ?_) fun x _ y _ e => Nat.add_right_cancel e)) h1
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        rw [mem_range] at hm1
        refine mem_filter.2 ⟨mem_range.2 (show m + (2 * t - 1) < R by omega), ?_⟩
        rwa [show m + (2 * t - 1) + 1 = m + 2 * t by omega]
      have c1 := preEx 0
      have c2 := preEx (2 * t - 1)
      have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have h' : (((cand q ∩ Bad).card : ℕ) : ℝ) ≤ B1.card + B2.card + B3.card + B4.card := by
        exact_mod_cast this
      have e : 4 * ηl / χa = 2 * ηl / χa + 2 * ηl / χa := by ring
      linarith
    have h5 : (gmin : ℝ) + ((cand q ∩ Bad).card : ℝ) ≤ ((len / k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub gk, Nat.cast_ofNat]; linarith
    have h6 : gmin + (cand q ∩ Bad).card ≤ len / k - 2 := by exact_mod_cast h5
    omega
  set M0 : ℝ := (c ^ t * (χa / 2)) ^ 2 with hM0
  have M0pos : 0 < M0 := by positivity
  set gW : Fin 3 → Fin (R + 1) → Finset (Fin (2 * t) → κ) := fun _ i =>
    goodW F A Z t w S (u i) (u ((i : ℕ) + 2 * t)) (u i) (u ((i : ℕ) + 2 * t - 1)) with hgW
  set mW : Fin 3 → Fin (R + 1) → ℝ := fun _ i =>
    massW F A Z t w S (u i) (u ((i : ℕ) + 2 * t)) (u i) (u ((i : ℕ) + 2 * t - 1)) with hmW
  have mass : ∀ q, ∀ i ∈ Gi q, M0 ≤ mW q i := by
    intro q i hi
    obtain ⟨_, hc, hbad⟩ := mem_filter.1 hi
    have hmR := candR q i hc
    have hnb : ¬ (u i ∈ Ex ∨ u ((i : ℕ) + 2 * t - 1) ∈ Ex ∨ χa / 2 < lA (u i) ∨
        χa / 2 < lZ (u ((i : ℕ) + 2 * t))) := fun h =>
      hbad (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)
    rw [not_or, not_or, not_or, not_lt, not_lt] at hnb
    obtain ⟨n1, n2, n3, n4⟩ := hnb
    have step : u ((i : ℕ) + 2 * t) = w (u ((i : ℕ) + 2 * t - 1)) := by
      have e : (i : ℕ) + 2 * t = ((i : ℕ) + 2 * t - 1) + 1 := by omega
      conv_lhs => rw [e]
      exact Function.iterate_succ_apply' _ _ _
    have winv : w⁻¹ (u ((i : ℕ) + 2 * t)) = u ((i : ℕ) + 2 * t - 1) := by
      rw [step]; exact w.symm_apply_apply _
    have enf : ¬ F.en (u ((i : ℕ) + 2 * t)) := by
      rw [step, ← F.exen w hw]; exact free _
    have f1 : c ^ t * (χa / 2) ≤ ∑ l ∈ words κ t,
        if fok F A w S l {u i} (u i) then wt F w l else 0 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg c0' _))
        (fwd_lower F A c0' hcirc Esub wEsub Ssub wSsub t {u i} (u i) n1
          (fun _ => mem_singleton_self _))
      have h1 := accA (u i) (free _)
      have h2 : lA (u i) = iterP F.P t (ind A) (u i) - iterP (restr F.P F0) t (ind A) (u i) := rfl
      linarith
    have f2 : c ^ t * (χa / 2) ≤ ∑ l ∈ words κ t,
        if bok F Z w S l {u ((i : ℕ) + 2 * t - 1)} (u ((i : ℕ) + 2 * t)) then wt F w l else 0 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg c0' _))
        (bwd_lower F Z c0' hcirc Esub wEsub Ssub wSsub t {u ((i : ℕ) + 2 * t - 1)}
          (u ((i : ℕ) + 2 * t)) (by rw [winv]; exact n2)
          (fun _ => by rw [winv]; exact mem_singleton_self _))
      have h1 := accZ (u ((i : ℕ) + 2 * t)) enf
      have h2 : lZ (u ((i : ℕ) + 2 * t)) =
          iterP (fun a b => F.P b a) t (ind Z) (u ((i : ℕ) + 2 * t)) -
            iterP (restr (fun a b => F.P b a) F0) t (ind Z) (u ((i : ℕ) + 2 * t)) := rfl
      linarith
    change M0 ≤ massW F A Z t w S _ _ _ _
    rw [massW_eq, hM0, sq]
    exact mul_le_mul f1 f2 (by positivity) (le_trans (by positivity) f1)
  have Gipos : ∀ q, (0 : ℝ) < (Gi q).card := fun q => by
    exact_mod_cast lt_of_lt_of_le g0 (Gic q)
  have wq : ∀ q i, i ∈ Gi q → 0 < mW q i := fun q i hi => lt_of_lt_of_le M0pos (mass q i hi)
  set cur : (Fin 3 × Fin (2 * t) → κ) → Fin 3 → Fin (2 * t) → κ := fun cc q s => cc (q, s) with hcur
  set good : (Fin 3 → Fin (R + 1)) → (Fin 3 × Fin (2 * t) → κ) → Prop := fun i cc =>
    (∀ q, i q ∈ Gi q) ∧ ∀ q, cur cc q ∈ gW q (i q) with hgood
  set val : (Fin 3 → Fin (R + 1)) → (Fin 3 × Fin (2 * t) → κ) → ℝ := fun i cc =>
    ∏ q, (1 / ((Gi q).card : ℝ)) * ((∏ s, F.K w (cur cc q s)) / mW q (i q)) with hval
  set qd : Ds ι κ R t → ℝ := fun d => if d.1 = x₀ ∧ good d.2.1 d.2.2 then val d.2.1 d.2.2 else 0
    with hqd
  have val0 : ∀ i cc, good i cc → 0 ≤ val i cc := by
    intro i cc h
    refine prod_nonneg fun q _ => mul_nonneg (by positivity)
      (div_nonneg (prod_nonneg fun _ _ => F.K0 _ _) (wq q _ (h.1 q)).le)
  have inner : ∀ i : Fin 3 → Fin (R + 1), (∀ q, i q ∈ Gi q) →
      ∑ cc : Fin 3 × Fin (2 * t) → κ, (if good i cc then val i cc else 0) =
        ∏ q, (1 / ((Gi q).card : ℝ)) := by
    intro i hi
    set e : (Fin 3 → Fin (2 * t) → κ) ≃ (Fin 3 × Fin (2 * t) → κ) :=
      (Equiv.curry _ _ _).symm with he
    rw [← e.sum_comp]
    have h1 : ∀ c' : Fin 3 → Fin (2 * t) → κ, (if good i (e c') then val i (e c') else 0) =
        if c' ∈ Fintype.piFinset (fun q => gW q (i q)) then
          ∏ q, (1 / ((Gi q).card : ℝ)) * ((∏ s, F.K w (c' q s)) / mW q (i q)) else 0 := by
      intro c'
      refine if_congr ?_ rfl rfl
      rw [Fintype.mem_piFinset]
      exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    rw [sum_congr rfl fun c' _ => h1 c', ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← prod_univ_sum (fun q => gW q (i q))
        (fun q x => (1 / ((Gi q).card : ℝ)) * ((∏ s, F.K w (x s)) / mW q (i q)))]
    refine prod_congr rfl fun q _ => ?_
    rw [← mul_sum, ← sum_div]
    have : ∑ x ∈ gW q (i q), ∏ s, F.K w (x s) = mW q (i q) := rfl
    rw [this, div_self (wq q _ (hi q)).ne', mul_one]
  refine ⟨qd, fun d => ?_, ?_, fun d hd => ?_⟩
  · simp only [hqd]
    split_ifs with h
    · exact val0 _ _ h.2
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_eq_single x₀]
    rotate_left
    · intro x _ hx
      refine sum_eq_zero fun p _ => if_neg fun h => hx h.1
    · exact fun h => absurd (mem_univ _) h
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin 3 → Fin (R + 1), ∑ cc, qd (x₀, i, cc) =
        if i ∈ Fintype.piFinset Gi then ∏ q, (1 / ((Gi q).card : ℝ)) else 0 := by
      intro i
      split_ifs with h
      · rw [Fintype.mem_piFinset] at h
        rw [← inner i h]
        exact sum_congr rfl fun cc _ => if_congr (and_iff_right rfl) rfl rfl
      · rw [Fintype.mem_piFinset] at h
        exact sum_eq_zero fun cc _ => if_neg fun g => h g.2.1
    rw [sum_congr rfl fun i _ => h1 i, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← prod_univ_sum Gi (fun q _ => 1 / ((Gi q).card : ℝ))]
    refine prod_eq_one fun q _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (Gipos q).ne'
  · simp only [hqd] at hd ⊢
    split_ifs at hd ⊢ with h
    swap
    · exact absurd rfl hd
    obtain ⟨x, i, cc⟩ := d
    obtain ⟨rfl, hi, hc⟩ := h
    have cd : ∀ q, (i q : ℕ) ∈ cand q := fun q => (mem_filter.1 (hi q)).2.1
    have r0 := candr 0 _ (cd 0)
    have r1 := candr 1 _ (cd 1)
    have r2 := candr 2 _ (cd 2)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at r0 r1 r2
    have lv : Function.Injective fun j : Fin 3 × Fin (2 * t) =>
        (((i j.1 : ℕ) + (j.2 : ℕ) : ℕ) : ZMod k) := by
      have red : ∀ j : Fin 3 × Fin (2 * t), (((i j.1 : ℕ) + (j.2 : ℕ) : ℕ) : ZMod k) =
          ((2 * t * j.1 + j.2 : ℕ) : ZMod k) := by
        intro j
        have h := (candr j.1 _ (cd j.1)).2.2
        rw [Nat.cast_add, Nat.cast_add, ← h, ZMod.natCast_mod]
      have small : ∀ j : Fin 3 × Fin (2 * t), 2 * t * (j.1 : ℕ) + (j.2 : ℕ) < k := by
        intro j
        have h1 : 2 * t * (j.1 : ℕ) ≤ 2 * t * 2 := Nat.mul_le_mul_left _ (by have := j.1.2; omega)
        have := j.2.2
        omega
      intro a b e
      simp only [red] at e
      have e' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rw [Nat.mod_eq_of_lt (small a), Nat.mod_eq_of_lt (small b)] at e'
      have d1 : ∀ j : Fin 3 × Fin (2 * t), (2 * t * (j.1 : ℕ) + (j.2 : ℕ)) / (2 * t) = j.1 ∧
          (2 * t * (j.1 : ℕ) + (j.2 : ℕ)) % (2 * t) = j.2 := by
        intro j
        rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt j.2.2,
          Nat.mod_eq_of_lt j.2.2]
        exact ⟨rfl, rfl⟩
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [← (d1 a).1, ← (d1 b).1, e']
      · rw [← (d1 a).2, ← (d1 b).2, e']
    have valid := window_valid F A Z R t w S ht hw rfl inj free i (by omega) (by omega) (by omega)
      lv (cur cc) hc
    refine ⟨valid, rfl, ?_⟩
    rw [wt_segCirc, Fintype.prod_prod_type]
    have e : ((1 / (gmin : ℝ)) ^ 3 * (1 / M0) ^ 3) * ∏ q : Fin 3, ∏ s, F.K w (cc (q, s)) =
        ∏ q : Fin 3, (1 / (gmin : ℝ)) * (1 / M0) * ∏ s, F.K w (cc (q, s)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow]
    rw [e]
    refine prod_le_prod₀ (fun q _ => mul_nonneg (one_div_nonneg.2 (Nat.cast_nonneg _))
      (div_nonneg (prod_nonneg fun _ _ => F.K0 _ _) (wq q _ (hi q)).le)) fun q _ => ?_
    have a1 : 1 / ((Gi q).card : ℝ) ≤ 1 / (gmin : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast g0) (by exact_mod_cast Gic q)
    have a2 : (∏ s, F.K w (cur cc q s)) / mW q (i q) ≤ (1 / M0) * ∏ s, F.K w (cc (q, s)) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (prod_nonneg fun _ _ => F.K0 _ _) M0pos (mass q _ (hi q))
    rw [mul_assoc]
    exact mul_le_mul a1 a2 (div_nonneg (prod_nonneg fun _ _ => F.K0 _ _) (wq q _ (hi q)).le)
      (one_div_nonneg.2 (Nat.cast_nonneg _))

end

end Combined.Landmarks
