module

public import HamBip.Dec.Path
public import HamBip.Dec.Edges

/-!
# The coincidences which are not direct are rare

`endc`: the end of the path of `p` in the pair of columns. `tt`: a point where the path of the pair of rows has to arrive if it has the
same end; its cell is free, that is, its bijection has no influence on the pair of columns of `β`. `hit_moment`: under the law of `ZU U`
the path arrives there within `ℓ` steps with probability `O(ℓ k / n)`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open LatinSeq.SmallBlock (cells Tup mem_cells fiber_le)
open HamiltonDecompositions.Crs (Reach PM longP hitP Inv)
open HamiltonDecompositions.LH (Dj inv_of_mem ne_of_mem)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-! ## The other index of a pair -/

def sw (i : Fin (2 * m)) : Fin (2 * m) := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

theorem sw_val (i : Fin (2 * m)) : (sw i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := rfl

theorem pr_sw (i : Fin (2 * m)) : pr (sw i) = pr i := by
  refine Fin.ext ?_
  change (sw i).val / 2 = i.val / 2
  rw [sw_val]; split_ifs <;> omega

theorem sw_ne (i : Fin (2 * m)) : sw i ≠ i := fun h => by
  have := congrArg Fin.val h
  rw [sw_val] at this; split_ifs at this <;> omega

theorem sw_sw (i : Fin (2 * m)) : sw (sw i) = i := by
  refine Fin.ext ?_
  rw [sw_val, sw_val]; split_ifs <;> omega

theorem pr_eq {i j : Fin (2 * m)} (h : pr j = pr i) : j = i ∨ j = sw i := by
  have h : j.val / 2 = i.val / 2 := congrArg Fin.val h
  rw [Fin.ext_iff, Fin.ext_iff, sw_val]; split_ifs <;> omega

theorem sw_ix0 (a : Fin m) : sw (ix a 0) = ix a 1 := by
  refine Fin.ext ?_
  rw [sw_val]; change (if (2 * a.val + 0) % 2 = 0 then _ else _) = 2 * a.val + 1
  rw [if_pos (by omega)]; rfl

theorem sw_ix1 (a : Fin m) : sw (ix a 1) = ix a 0 := by rw [← sw_ix0, sw_sw]

/-- The cell `β*`. -/
def st (β : Ce (2 * m)) : Ce (2 * m) := toLex (sw (ofLex β).1, sw (ofLex β).2)

theorem st_st (β : Ce (2 * m)) : st (st β) = β := ofLex.injective (Prod.ext (sw_sw _) (sw_sw _))
theorem st_ne (β : Ce (2 * m)) : st β ≠ β := fun h => sw_ne _ (congrArg (fun c : Ce (2 * m) => (ofLex c).1) h)

/-- The pairs of rows and of columns of a cell. -/
abbrev R (π ψ : Fin n → Perm (Fin (2 * m))) (β : Ce (2 * m)) : Line π ψ := RL (pr (ofLex β).1)
abbrev K (π ψ : Fin n → Perm (Fin (2 * m))) (β : Ce (2 * m)) : Line π ψ := CL (pr (ofLex β).2)

theorem st_K (β : Ce (2 * m)) : st β ∈ (K π ψ β).all := mem_CL'.2 (pr_sw _)
theorem mem_R (β : Ce (2 * m)) : β ∈ (R π ψ β).all := mem_RL'.2 rfl
theorem mem_K (β : Ce (2 * m)) : β ∈ (K π ψ β).all := mem_CL'.2 rfl

/-- The other half-edge in a pair of rows. -/
theorem RL_V {a : Fin m} {p : HE (2 * m) n} (hp : p ∈ HD π ψ (RL (π := π) (ψ := ψ) a).all) :
    (RL (π := π) (ψ := ψ) a).V p = (toLex (sw (ofLex p.1).1, ph π ψ p.2 (sw (ofLex p.1).1)), p.2) := by
  rcases (Line.mem_all _).1 (mem_HD.1 hp).1 with h | h
  · have e : (ofLex p.1).1 = ix a 0 := (mem_filter.1 h).2
    rw [Line.V_zero _ hp h, e, sw_ix0]; rfl
  · have e : (ofLex p.1).1 = ix a 1 := (mem_filter.1 h).2
    rw [Line.V_one _ hp h, e, sw_ix1]; rfl

/-- Only one cell of the pair of rows follows `p` in the pair of columns of `p`. -/
theorem V_st {a : Fin m} {p : HE (2 * m) n} (hp : p ∈ HD π ψ (RL (π := π) (ψ := ψ) a).all)
    (h : ((RL (π := π) (ψ := ψ) a).V p).1 ∈ (K π ψ p.1).all) : ((RL (π := π) (ψ := ψ) a).V p).1 = st p.1 := by
  rw [RL_V hp] at h ⊢
  have h1 : pr (ph π ψ p.2 (sw (ofLex p.1).1)) = pr (ofLex p.1).2 := mem_CL'.1 h
  rcases pr_eq h1 with h2 | h2
  · exact absurd ((ph π ψ p.2).injective (h2.trans (mem_HD.1 hp).2.symm)) (sw_ne _)
  · exact ofLex.injective (Prod.ext rfl h2)

/-! ## The end of a path in the columns, the target -/

theorem reach_unique {α : Type} {V G : Perm α} {B : Finset α} {y w w' : α} (h : Reach V G B y w) (h' : Reach V G B y w') : w = w' := by
  induction h with
  | base hb => cases h' with
    | base _ => rfl
    | step hb' _ => exact absurd hb hb'
  | step hb _ ih => cases h' with
    | base hb' => exact absurd hb' hb
    | step _ h' => exact ih h'

/-- The end of the path of `p` in the columns. -/
def endc (β : Ce (2 * m)) (μ : Tup (cells π) (cells ψ)) (p : HE (2 * m) n) : HE (2 * m) n :=
  if h : ∃ w, Reach (K π ψ β).V ((K π ψ β).G μ β) (HD π ψ {β}) ((K π ψ β).V p) w then h.choose else p

theorem endc_congr {β : Ce (2 * m)} {μ μ' : Tup (cells π) (cells ψ)} (h : (K π ψ β).G μ β = (K π ψ β).G μ' β) (p : HE (2 * m) n) :
    endc β μ p = endc β μ' p := by unfold endc; rw [h]

theorem endc_eq {β : Ce (2 * m)} {μ : Tup (cells π) (cells ψ)} {M : Perm (HE (2 * m) n)} {p : HE (2 * m) n}
    (h : PM (K π ψ β).V ((K π ψ β).G μ β) (HD π ψ {β}) M) (hp : p ∈ HD π ψ {β}) : endc β μ p = M p := by
  rcases h p hp with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 ((K π ψ β).V_notMem (mem_K β) hp)
  · have ex : ∃ w, Reach (K π ψ β).V ((K π ψ β).G μ β) (HD π ψ {β}) ((K π ψ β).V p) w := ⟨_, h2⟩
    unfold endc
    rw [dif_pos ex]
    exact reach_unique ex.choose_spec h2

/-- The target. -/
def tt (β : Ce (2 * m)) (U : Finset (Ce (2 * m))) (τ : Tup (cells π) (cells ψ)) (w : HE (2 * m) n) : HE (2 * m) n :=
  if st β ∈ U ∧ ((R π ψ β).V w).1 = st β then (R π ψ β).V ((R π ψ β).G τ β ((R π ψ β).V w)) else (R π ψ β).V w

/-- The path of `p` in the rows arrives at the target of the end of the path in the columns, within `ℓ` steps. -/
def Ht (β : Ce (2 * m)) (ℓ : ℕ) (U : Finset (Ce (2 * m))) (τ τ' : Tup (cells π) (cells ψ)) (p : HE (2 * m) n) : Prop :=
  endc β (mix U τ τ') p ∈ HD π ψ {β} ∧
    hitP (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) (tt β U τ (endc β (mix U τ τ') p)) ℓ ((R π ψ β).V p)

/-! ## Edges in one cell -/

/-- The half-edges of `e` are the ends of the edge `u v` of the cell `c`. -/
def Ed (c : Ce (2 * m)) (u : {x // x ∈ cells π c}) (v : {y // y ∈ cells ψ c}) (e : HE (2 * m) n × HE (2 * m) n) : Prop :=
  e = ((c, .inl u.1), (c, .inr v.1)) ∨ e = ((c, .inr v.1), (c, .inl u.1))

theorem Ed.unique {c : Ce (2 * m)} {u u' : {x // x ∈ cells π c}} {v v' : {y // y ∈ cells ψ c}} {e : HE (2 * m) n × HE (2 * m) n}
    (h : Ed c u v e) (h' : Ed c u' v' e) : u = u' ∧ v = v' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    true_and, and_false, false_and, and_self] at h'
  · exact ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
  · exact ⟨Subtype.ext h'.2, Subtype.ext h'.1⟩

theorem edge_iff (g : Tup (cells π) (cells ψ)) {c : Ce (2 * m)} {e : HE (2 * m) n × HE (2 * m) n} (hc : e.1.1 = c)
    (h : In π ψ c e.1.2) : edge g e.1 = e.2 ↔ ∃ u v, Ed c u v e ∧ g c u = v := by
  obtain ⟨⟨c', x⟩, f⟩ := e
  dsimp only at hc h ⊢
  subst hc
  rcases x with u | v
  · have hu := in_inl.1 h
    rw [edge_l g hu]
    constructor
    · intro e; exact ⟨⟨u, hu⟩, g c' ⟨u, hu⟩, .inl (Prod.ext rfl e.symm), rfl⟩
    · rintro ⟨u', v', h1 | h1, h2⟩
      · simp only [Prod.mk.injEq, Sum.inl.injEq, true_and] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [← h2]
      · simp at h1
  · have hv := in_inr.1 h
    rw [edge_r g hv]
    constructor
    · intro e; exact ⟨(g c').symm ⟨v, hv⟩, ⟨v, hv⟩, .inr (Prod.ext rfl e.symm), (g c').apply_symm_apply _⟩
    · rintro ⟨u', v', h1 | h1, h2⟩
      · simp at h1
      · simp only [Prod.mk.injEq, Sum.inr.injEq, true_and] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have : (g c').symm ⟨v'.1, hv⟩ = u' := by
          have q : (⟨v'.1, hv⟩ : {y // y ∈ cells ψ c'}) = g c' u' := Subtype.ext (by rw [h2])
          rw [q, Equiv.symm_apply_apply]
        rw [this]

/-- The prescribed edges in the cell `c`. -/
def Sl (c : Ce (2 * m)) (l : List (HE (2 * m) n × HE (2 * m) n)) : Finset ({x // x ∈ cells π c} × {y // y ∈ cells ψ c}) :=
  univ.filter fun q => ∃ e ∈ l, Ed c q.1 q.2 e

theorem card_Sl (c : Ce (2 * m)) (l : List (HE (2 * m) n × HE (2 * m) n)) : (Sl (π := π) (ψ := ψ) c l).card ≤ l.length := by
  refine le_trans (card_le_card_of_forall_subsingleton (fun q e => Ed c q.1 q.2 e) (t := l.toFinset) (fun q hq => ?_) fun e _ => ?_)
    (List.toFinset_card_le l)
  · obtain ⟨e, he, h⟩ := (mem_filter.1 hq).2
    exact ⟨e, List.mem_toFinset.2 he, h⟩
  · intro q hq q' hq'
    obtain ⟨a, b⟩ := Ed.unique hq.2 hq'.2
    exact Prod.ext a b

/-! ## The probability of an edge which arrives at the target -/

theorem G_apply {k : ℕ} {π ψ : Fin n → Perm (Fin k)} (L : Line π ψ) (g : Tup (cells π) (cells ψ)) {β : Ce k} {p : HE k n}
    (h : p.1 ∈ L.all) (h' : p.1 ≠ β) : L.G g β p = edge g p := by
  unfold Line.G; rw [TD_apply, if_pos (mem_erase.2 ⟨h', h⟩)]

theorem G_fst {k : ℕ} {π ψ : Fin n → Perm (Fin k)} (L : Line π ψ) (g : Tup (cells π) (cells ψ)) {β : Ce k} (p : HE k n) :
    (L.G g β p).1 = p.1 := by unfold Line.G; rw [TD_apply]; split_ifs; exacts [edge_fst g p, rfl]

theorem G_upd {k : ℕ} {π ψ : Fin n → Perm (Fin k)} (L : Line π ψ) (g : Tup (cells π) (cells ψ)) {β c : Ce k} (σ : Forth π ψ c) {p : HE k n}
    (h : p.1 ≠ c) : L.G (Function.update g c σ) β p = L.G g β p := by
  have e : edge (Function.update g c σ) p = edge g p := by
    obtain ⟨c', x⟩ := p
    have : Function.update g c σ c' = g c' := Function.update_of_ne h _ _
    rcases x with u | v <;> simp only [edge, this]
  unfold Line.G; rw [TD_apply, TD_apply, e]

section moment
variable {β : Ce (2 * m)} {U : Finset (Ce (2 * m))} {τ' : Tup (cells π) (cells ψ)} {p w h : HE (2 * m) n}

/-- The families for which the end is `w` and the target is `h`. -/
def Zwh (β : Ce (2 * m)) (U : Finset (Ce (2 * m))) (τ' : Tup (cells π) (cells ψ)) (p w h : HE (2 * m) n) : Finset (Tup (cells π) (cells ψ)) :=
  univ.filter fun τ => ZU U τ τ' ∧ endc β (mix U τ τ') p = w ∧ tt β U τ w = h

/-- The cell of the target is free. -/
theorem free {τ : Tup (cells π) (cells ψ)} (hw : w ∈ HD π ψ {β}) (ht : tt β U τ w = h) (hh : h ∈ HD π ψ (R π ψ β).all \ HD π ψ {β}) :
    h.1 ≠ β ∧ h.1 ∈ (R π ψ β).all ∧ (h.1 ∈ U → h.1 ∉ (K π ψ β).all) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hh
  obtain ⟨h3, h4⟩ := mem_HD.1 h1
  have hβ : h.1 ≠ β := fun e => h2 (mem_HDs.2 ⟨e, e ▸ h4⟩)
  refine ⟨hβ, h3, fun hU hK => ?_⟩
  obtain ⟨w1, w2⟩ := mem_HDs.1 hw
  have hw' : w ∈ HD π ψ (R π ψ β).all := mem_HD.2 ⟨w1.symm ▸ mem_R β, w1.symm ▸ w2⟩
  unfold tt at ht
  split_ifs at ht with hc
  · set v := (R π ψ β).V w with hv
    have mv : v ∈ HD π ψ (R π ψ β).all \ HD π ψ {β} := mem_sdiff.2 ⟨mOn_apply_mem (R π ψ β).V_mem hw', (R π ψ β).V_notMem (mem_R β) hw⟩
    have mz := (mem_sdiff.1 (mOn_apply_mem ((R π ψ β).G_mem τ β) mv)).1
    have ez : ((R π ψ β).G τ β v).1 = st β := (G_fst _ _ _).trans hc.2
    have eK : K π ψ (((R π ψ β).G τ β v).1) = K π ψ β := by rw [ez]; exact congrArg CL (pr_sw _)
    have := V_st mz (by rw [eK, ht]; exact hK)
    rw [ht, ez, st_st] at this
    exact hβ this
  · have eK : K π ψ w.1 = K π ψ β := by rw [w1]
    have := V_st hw' (by rw [eK, ht]; exact hK)
    rw [w1] at this
    exact hc ⟨by rw [← this, ht]; exact hU, this⟩

/-- The bijection of a free cell has no influence on the end and on the target. -/
theorem free_upd {τ : Tup (cells π) (cells ψ)} {c : Ce (2 * m)} (hc : c ∈ U → c ∉ (K π ψ β).all) (σ : Forth π ψ c) :
    endc β (mix U (Function.update τ c σ) τ') p = endc β (mix U τ τ') p ∧ tt β U (Function.update τ c σ) w = tt β U τ w := by
  constructor
  · refine endc_congr ((K π ψ β).G_congr _ fun d hd _ => ?_) p
    unfold mix
    split_ifs with hU
    · exact Function.update_of_ne (fun e => hc (by rw [← e]; exact hU) (by rw [← e]; exact hd)) _ _
    · rfl
  · unfold tt
    split_ifs with h
    · rw [G_upd]
      rw [h.2]
      exact fun e => hc (e ▸ h.1) (e ▸ st_K β)
    · rfl

/-- The end is `w`, the target is `h`, the edges of `l` are present. -/
def Pl (β : Ce (2 * m)) (U : Finset (Ce (2 * m))) (τ' : Tup (cells π) (cells ψ)) (p w h : HE (2 * m) n)
    (l : List (HE (2 * m) n × HE (2 * m) n)) (τ : Tup (cells π) (cells ψ)) : Prop :=
  (ZU U τ τ' ∧ endc β (mix U τ τ') p = w ∧ tt β U τ w = h) ∧ Cn l ((R π ψ β).G τ β)

/-- `fiber_le`, for two sets of families. -/
theorem fib_le {c : Ce (2 * m)} {r : ℝ} (hr : 0 ≤ r) (P Q : Tup (cells π) (cells ψ) → Prop) {A B : Finset (Tup (cells π) (cells ψ))}
    (hA : ∀ τ ∈ A, P τ) (hB : ∀ τ, Q τ → τ ∈ B)
    (h : ∀ τ, ((univ.filter fun σ : Forth π ψ c => P (Function.update τ c σ)).card : ℝ) ≤
      r * (univ.filter fun σ : Forth π ψ c => Q (Function.update τ c σ)).card) : (A.card : ℝ) ≤ r * B.card := by
  have h1 : ((univ.filter P).card : ℝ) ≤ r * (univ.filter Q).card := fiber_le h
  have h2 : (A.card : ℝ) ≤ (univ.filter P).card := by
    exact_mod_cast card_le_card fun τ hτ => mem_filter.2 ⟨mem_univ _, hA τ hτ⟩
  have h3 : ((univ.filter Q).card : ℝ) ≤ B.card := by
    exact_mod_cast card_le_card fun τ hτ => hB τ (mem_filter.1 hτ).2
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left h3 hr))

/-- **An edge which arrives at the target.** -/
theorem edge_target (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (π ψ : Fin n → Perm (Fin (2 * m))) (β : Ce (2 * m))
    (U : Finset (Ce (2 * m))) (τ' : Tup (cells π) (cells ψ)) (p w h : HE (2 * m) n) (ℓ : ℕ) (Km : ℝ), 0 < Km →
      (∀ c, Km ≤ (cells π c).card) → (∀ c, 2 * ℓ + 2 ≤ (cells π c).card) → w ∈ HD π ψ {β} →
      EP1 (Zwh β U τ' p w h) (fun τ => (R π ψ β).G τ β) (HD π ψ (R π ψ β).all \ HD π ψ {β}) h (C / Km) ℓ := by
  obtain ⟨C, C0, H⟩ := edge_given hE
  refine ⟨2 * C, by positivity, ?_⟩
  intro n m π ψ β U τ' p w h ℓ Km hKm hK hℓ hw l y hl hdj hpts hy hh hyh hnew
  have δ0 : 0 ≤ 2 * C / Km := by positivity
  rcases (Zwh β U τ' p w h).eq_empty_or_nonempty with h0 | ⟨τ₀, h0⟩
  · rw [h0]; simp
  obtain ⟨c1, c2, c3⟩ := free hw (mem_filter.1 h0).2.2.2 hh
  obtain ⟨c, hc⟩ : ∃ c, h.1 = c := ⟨_, rfl⟩
  rw [hc] at c1 c2 c3
  have hne : (cells π c).Nonempty := card_pos.1 (by have := hℓ c; omega)
  refine fib_le (c := c) δ0 (Pl β U τ' p w h ((y, h) :: l))
    (Pl β U τ' p w h l)
    (fun τ hτ => ⟨(mem_filter.1 (mem_filter.1 hτ).1).2, (mem_filter.1 hτ).2⟩)
    (fun τ hτ => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hτ.1⟩, hτ.2⟩) fun τ => ?_
  have zero : (∀ σ : Forth π ψ c, ¬(Pl β U τ' p w h ((y, h) :: l) (Function.update τ c σ))) →
      ((univ.filter fun σ : Forth π ψ c => Pl β U τ' p w h ((y, h) :: l) (Function.update τ c σ)).card : ℝ) ≤
      2 * C / Km * ((univ.filter fun σ : Forth π ψ c => Pl β U τ' p w h l (Function.update τ c σ)).card : ℝ) := by
    intro q
    rw [filter_false_of_mem fun σ _ => q σ, card_empty, Nat.cast_zero]
    exact mul_nonneg δ0 (Nat.cast_nonneg _)
  by_cases a1 : endc β (mix U τ τ') p = w ∧ tt β U τ w = h
  swap
  · exact zero fun σ q => a1 ⟨by rw [← (free_upd (p := p) (w := w) (τ := τ) (τ' := τ') c3 σ).1]; exact q.1.2.1,
      by rw [← (free_upd (p := p) (w := w) (τ := τ) (τ' := τ') c3 σ).2]; exact q.1.2.2⟩
  rcases zu_fibre hne U τ τ' with a2 | ⟨r₁, r₂, a2⟩
  · exact zero fun σ q => a2 σ q.1.1
  -- the edges in the cell `c`, the other edges
  have inT : ∀ x ∈ HD π ψ (R π ψ β).all \ HD π ψ {β}, x.1 = c → In π ψ c x.2 := fun x hx e => by
    have := (mem_HD.1 (mem_sdiff.1 hx).1).2; rwa [e] at this
  have inc : ∀ (σ : Forth π ψ c) (e : HE (2 * m) n × HE (2 * m) n), e.1.1 = c → In π ψ c e.1.2 →
      ((R π ψ β).G (Function.update τ c σ) β e.1 = e.2 ↔ ∃ u v, Ed c u v e ∧ σ u = v) := by
    intro σ e he hi
    rw [G_apply _ _ (by rw [he]; exact c2) (by rw [he]; exact c1), edge_iff _ he hi]
    simp only [Function.update_self]
  by_cases a3 : ∀ e ∈ l, e.1.1 ≠ c → (R π ψ β).G τ β e.1 = e.2
  swap
  · refine zero fun σ q => a3 fun e he hec => ?_
    rw [← G_upd _ τ σ hec]; exact q.2 e (List.mem_cons_of_mem _ he)
  by_cases a4 : ∀ e ∈ l, e.1.1 = c → ∃ u v, Ed (π := π) (ψ := ψ) c u v e
  swap
  · refine zero fun σ q => a4 fun e he hec => ?_
    obtain ⟨u, v, hd, _⟩ := (inc σ e hec (inT _ (hpts e he).1 hec)).1 (q.2 e (List.mem_cons_of_mem _ he))
    exact ⟨u, v, hd⟩
  by_cases a5 : y.1 = c
  swap
  · refine zero fun σ q => a5 ?_
    have := congrArg Prod.fst (q.2 _ List.mem_cons_self)
    dsimp only at this
    rw [G_fst] at this
    exact this.trans hc
  by_cases a6 : ∃ u v, Ed (π := π) (ψ := ψ) c u v (y, h)
  swap
  · refine zero fun σ q => a6 ?_
    obtain ⟨u, v, hd, _⟩ := (inc σ (y, h) a5 (inT _ hy a5)).1 (q.2 _ List.mem_cons_self)
    exact ⟨u, v, hd⟩
  obtain ⟨u₀, v₀, a6⟩ := a6
  have low : ∀ σ : Forth π ψ c, σ ∈ pre r₁ r₂ (Sl c l) ↔ Pl β U τ' p w h l (Function.update τ c σ) := by
    intro σ
    obtain ⟨f1, f2⟩ := free_upd (p := p) (w := w) (τ := τ) (τ' := τ') c3 σ
    unfold Pl
    rw [mem_pre, a2, f1, f2, and_iff_left a1]
    refine and_congr_right fun _ => ⟨fun q e he => ?_, fun q x hx => ?_⟩
    · by_cases hec : e.1.1 = c
      · obtain ⟨u, v, hd⟩ := a4 e he hec
        exact (inc σ e hec (inT _ (hpts e he).1 hec)).2 ⟨u, v, hd, q (u, v) (mem_filter.2 ⟨mem_univ _, e, he, hd⟩)⟩
      · rw [G_upd _ τ σ hec]; exact a3 e he hec
    · obtain ⟨e, he, hd⟩ := (mem_filter.1 hx).2
      have hec : e.1.1 = c := by rcases hd with hd | hd <;> rw [hd]
      obtain ⟨u, v, hd', e'⟩ := (inc σ e hec (inT _ (hpts e he).1 hec)).1 (q e he)
      obtain ⟨b1, b2⟩ := hd.unique hd'
      rw [b1, b2]; exact e'
  have up : ∀ σ : Forth π ψ c, (Pl β U τ' p w h ((y, h) :: l) (Function.update τ c σ)) →
        σ ∈ pre r₁ r₂ (insert (u₀, v₀) (Sl c l)) := by
    intro σ q
    have q1 := (low σ).2 ⟨q.1, fun e he => q.2 e (List.mem_cons_of_mem _ he)⟩
    refine mem_pre.2 ⟨(mem_pre.1 q1).1, fun x hx => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · obtain ⟨u, v, hd, e'⟩ := (inc σ (y, h) a5 (inT _ hy a5)).1 (q.2 _ List.mem_cons_self)
      obtain ⟨b1, b2⟩ := a6.unique hd
      change σ u₀ = v₀
      rw [b1, b2]; exact e'
    · exact (mem_pre.1 q1).2 x hx
  have hx : ∀ x ∈ Sl (π := π) (ψ := ψ) c l, x.1 ≠ u₀ := by
    intro x hx e
    obtain ⟨f, hf, hd⟩ := (mem_filter.1 hx).2
    have dj := hnew f hf
    unfold Dj at dj
    rw [e] at hd
    rcases a6 with a6 | a6 <;> rcases hd with hd | hd <;> rw [hd] at dj <;> simp only [Prod.mk.injEq] at a6 <;>
      rw [a6.1, a6.2] at dj <;> simp at dj
  have main := H l.length _ _ r₁ r₂ (Sl c l) u₀ v₀ (card_Sl c l) hx
  have e1 : ((univ.filter fun σ : Forth π ψ c => Pl β U τ' p w h ((y, h) :: l) (Function.update τ c σ)).card : ℝ) ≤
      (pre r₁ r₂ (insert (u₀, v₀) (Sl c l))).card := by
    exact_mod_cast card_le_card fun σ hσ => up σ (mem_filter.1 hσ).2
  have e2 : ((pre r₁ r₂ (Sl c l)).card : ℝ) ≤ ((univ.filter fun σ : Forth π ψ c => Pl β U τ' p w h l (Function.update τ c σ)).card : ℝ) := by
    exact_mod_cast card_le_card fun σ hσ => mem_filter.2 ⟨mem_univ _, (low σ).1 hσ⟩
  refine e1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e2 δ0))
  have kc : (Fintype.card {x // x ∈ cells π c} : ℝ) = (cells π c).card := by rw [Fintype.card_coe]
  rw [kc] at main
  have k1 : Km / 2 ≤ ((cells π c).card : ℝ) - l.length - 1 := by
    have k2 : ((2 * ℓ + 2 : ℕ) : ℝ) ≤ (cells π c).card := by exact_mod_cast hℓ c
    have k3 : ((l.length + 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hl
    push_cast at k2 k3
    linarith [hK c]
  have k4 := (mul_le_mul_of_nonneg_right k1 (Nat.cast_nonneg (pre r₁ r₂ (insert (u₀, v₀) (Sl c l))).card)).trans main
  rw [div_mul_eq_mul_div, le_div_iff₀ hKm]
  linarith

/-- **The first moment.** -/
theorem hit_moment (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (π ψ : Fin n → Perm (Fin (2 * m))) (β : Ce (2 * m))
    (U : Finset (Ce (2 * m))) (τ' : Tup (cells π) (cells ψ)) (p : HE (2 * m) n) (ℓ : ℕ) (Km : ℝ), 0 < Km →
      (∀ c, Km ≤ (cells π c).card) → (∀ c, 2 * ℓ + 2 ≤ (cells π c).card) → p ∈ HD π ψ {β} →
      ((univ.filter fun τ => ZU U τ τ' ∧ Ht β ℓ U τ τ' p).card : ℝ) ≤ C * ℓ / Km * (univ.filter fun τ => ZU U τ τ').card := by
  obtain ⟨C, C0, H⟩ := edge_target hE
  refine ⟨C, C0, fun n m π ψ β U τ' p ℓ Km hKm hK hℓ hp => ?_⟩
  have δ0 : 0 ≤ C / Km := by positivity
  set f : Tup (cells π) (cells ψ) → HE (2 * m) n × HE (2 * m) n := fun τ =>
    (endc β (mix U τ τ') p, tt β U τ (endc β (mix U τ τ') p)) with hf
  obtain ⟨p1, p2⟩ := mem_HDs.1 hp
  have hp' : p ∈ HD π ψ (R π ψ β).all := mem_HD.2 ⟨p1.symm ▸ mem_R β, p1.symm ▸ p2⟩
  have hBS : HD π ψ {β} ⊆ HD π ψ (R π ψ β).all := fun q hq => by
    obtain ⟨a, b⟩ := mem_HDs.1 hq
    exact mem_HD.2 ⟨a.symm ▸ mem_R β, a.symm ▸ b⟩
  have one : ∀ q : HE (2 * m) n × HE (2 * m) n,
      (((univ.filter fun τ => ZU U τ τ' ∧ Ht β ℓ U τ τ' p).filter fun τ => f τ = q).card : ℝ) ≤
        ℓ * (C / Km) * ((univ.filter fun τ => ZU U τ τ').filter fun τ => f τ = q).card := by
    rintro ⟨w, h⟩
    have e : ((univ.filter fun τ => ZU U τ τ').filter fun τ => f τ = (w, h)) = Zwh β U τ' p w h := by
      unfold Zwh
      rw [filter_filter]
      refine filter_congr fun τ _ => and_congr_right fun _ => ?_
      rw [hf, Prod.mk.injEq]
      exact ⟨fun q => ⟨q.1, q.1 ▸ q.2⟩, fun q => ⟨q.1, q.1.symm ▸ q.2⟩⟩
    by_cases hw : w ∈ HD π ψ {β}
    · have h1 := hit1_start δ0 (R π ψ β).V_mem (fun τ _ => (R π ψ β).G_mem τ β) (H n m π ψ β U τ' p w h ℓ Km hKm hK hℓ hw)
        ((R π ψ β).V p) (Inv.start (R π ψ β).V_mem hBS hp ((R π ψ β).V_notMem (mem_R β) hp))
      rw [e]
      refine le_trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) h1
      obtain ⟨h2, h3⟩ := mem_filter.1 hτ
      obtain ⟨h2, h4⟩ := (mem_filter.1 h2).2
      rw [← e]
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, h3⟩, ?_⟩
      have h5 := h4.2
      have h6 : endc β (mix U τ τ') p = w := congrArg Prod.fst h3
      have h7 : tt β U τ (endc β (mix U τ τ') p) = h := congrArg Prod.snd h3
      rwa [h7] at h5
    · rw [filter_false_of_mem fun τ hτ q => hw ?_, card_empty, Nat.cast_zero]
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) δ0) (Nat.cast_nonneg _)
      · have h6 : endc β (mix U τ τ') p = w := congrArg Prod.fst q
        rw [← h6]; exact ((mem_filter.1 hτ).2.2).1
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
    card_eq_sum_card_fiberwise (s := univ.filter fun τ => ZU U τ τ') (f := f) (t := univ) fun _ _ => mem_univ _]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun q _ => (one q).trans (le_of_eq ?_)
  ring

end moment

end

end HamBip.Dec
