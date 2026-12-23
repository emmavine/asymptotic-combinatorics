module

public import SpanningTree.Components
public import SpanningTree.Bernoulli

/-!
# Exploration of a component, edge by edge

`cl S D` is the set of vertices joined to `D` by edges of `S`.  The expectation of `s ^ |cl S D|` is
compared with a product over the edges leaving `D`; the factors are given by a function `F` on the
vertices which is a super- or subsolution of the equation of the branching process.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree
namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- Vertices joined to `D` by edges of `S`. -/
noncomputable def cl (M : MGraph V E) (S : Finset E) (D : Finset V) : Finset V :=
  univ.filter fun v => ∃ d ∈ D, M.conn S d v

lemma mem_cl {S : Finset E} {D : Finset V} {v : V} : v ∈ M.cl S D ↔ ∃ d ∈ D, M.conn S d v := by
  simp [cl]

lemma subset_cl (S : Finset E) (D : Finset V) : D ⊆ M.cl S D := fun v hv =>
  mem_cl.2 ⟨v, hv, (M.conn S).refl' v⟩

/-- `e` leads from `D` to the vertex `b` outside `D`. -/
def Leads (M : MGraph V E) (D : Finset V) (e : E) (b : V) : Prop :=
  b ∉ D ∧ ((M.src e ∈ D ∧ M.tgt e = b) ∨ (M.tgt e ∈ D ∧ M.src e = b))

lemma cl_insert {S : Finset E} {D : Finset V} {e : E} {b : V} (h : M.Leads D e b) :
    M.cl (insert e S) D = M.cl S (insert b D) := by
  have R := fun x => (M.conn S).refl' x
  ext v
  simp only [mem_cl, conn_insert_iff]
  constructor
  · rintro ⟨d, hd, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨d, mem_insert_of_mem hd, h1⟩
    · rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨b, mem_insert_self _ _, h4 ▸ h2⟩
      · exact ⟨_, mem_insert_of_mem h3, h2⟩
    · rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨_, mem_insert_of_mem h3, h2⟩
      · exact ⟨b, mem_insert_self _ _, h4 ▸ h2⟩
  · rintro ⟨d, hd, h1⟩
    rcases mem_insert.1 hd with rfl | hd
    · rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨_, h3, Or.inr (Or.inl ⟨R _, h4 ▸ h1⟩)⟩
      · exact ⟨_, h3, Or.inr (Or.inr ⟨R _, h4 ▸ h1⟩)⟩
    · exact ⟨d, hd, Or.inl h1⟩

/-- Generating function of the part reached from `D` when only the edges of `H` are used. -/
noncomputable def gf (M : MGraph V E) (t s : ℝ) (H : Finset E) (D : Finset V) : ℝ :=
  Ex t fun S => s ^ (M.cl (S ∩ H) D).card

lemma gf_step (t s : ℝ) {H : Finset E} {D : Finset V} {e : E} {b : V} (he : e ∈ H)
    (h : M.Leads D e b) :
    M.gf t s H D = (1 - t) * M.gf t s (H.erase e) D + t * M.gf t s (H.erase e) (insert b D) := by
  unfold gf
  rw [Ex_cond e]
  congr 2
  · congr 1; funext S
    have : S.erase e ∩ H = S ∩ H.erase e := by ext x; simp; tauto
    rw [this]
  · congr 1; funext S
    have : insert e S ∩ H = insert e (S ∩ H.erase e) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [this, cl_insert h]

/-- Weight of the edge `e` if it leaves `D`: the weight of its outer end. -/
noncomputable def ow (M : MGraph V E) (a : V → ℝ) (D : Finset V) (e : E) : ℝ :=
  if M.src e ∈ D then (if M.tgt e ∈ D then 0 else a (M.tgt e))
  else (if M.tgt e ∈ D then a (M.src e) else 0)

lemma ow_nonneg {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (D : Finset V) (e : E) : 0 ≤ M.ow a D e := by
  unfold ow; split_ifs <;> first | exact le_rfl | exact ha _

lemma ow_of_leads {a : V → ℝ} {D : Finset V} {e : E} {b : V} (h : M.Leads D e b) :
    M.ow a D e = a b := by
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · simp [ow, h1, h2, hb]
  · simp [ow, h1, h2, hb]

lemma ow_insert_le {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) {D : Finset V} {b : V} (hb : b ∉ D) (e : E) :
    M.ow a (insert b D) e ≤ M.ow a D e + M.ow a {b} e := by
  have h1 := ha (M.src e)
  have h2 := ha (M.tgt e)
  simp only [ow, mem_insert, mem_singleton]
  by_cases a1 : M.src e = b
  · have a3 : M.src e ∉ D := a1 ▸ hb
    by_cases a2 : M.tgt e = b
    · have a4 : M.tgt e ∉ D := a2 ▸ hb
      simp [a1, a2, hb]
    · by_cases a4 : M.tgt e ∈ D
      · simp only [a1, a2, a4, hb, or_true, true_or, if_true, if_false]
        rw [a1] at h1; linarith
      · simp [a1, a2, a4, hb]
  · by_cases a2 : M.tgt e = b
    · by_cases a4 : M.src e ∈ D
      · simp only [a1, a2, a4, hb, or_true, true_or, if_true, if_false]
        rw [a2] at h2; linarith
      · simp [a1, a2, a4, hb]
    · simp [a1, a2]

/-- Total weight of the edges of `H` leaving `D`. -/
noncomputable def ows (M : MGraph V E) (a : V → ℝ) (H : Finset E) (D : Finset V) : ℝ :=
  ∑ e ∈ H, M.ow a D e

lemma gf_of_no_exit (t s : ℝ) (a : V → ℝ) {H : Finset E} {D : Finset V}
    (h : ∀ e ∈ H, ∀ b, ¬ M.Leads D e b) : M.gf t s H D = s ^ D.card ∧ M.ows a H D = 0 := by
  have h' : ∀ e ∈ H, (M.src e ∈ D ↔ M.tgt e ∈ D) := by
    intro e he
    constructor
    · intro h1; by_contra h2; exact h e he _ ⟨h2, Or.inl ⟨h1, rfl⟩⟩
    · intro h1; by_contra h2; exact h e he _ ⟨h2, Or.inr ⟨h1, rfl⟩⟩
  constructor
  · unfold gf
    have : ∀ S : Finset E, M.cl (S ∩ H) D = D := by
      intro S
      refine Finset.Subset.antisymm (fun v hv => ?_) (subset_cl _ _)
      obtain ⟨d, hd, hdv⟩ := mem_cl.1 hv
      have hle : M.conn (S ∩ H) ≤ Setoid.ker (fun v => v ∈ D) :=
        conn_le fun e he => propext (h' e (mem_inter.1 he).2)
      have : (d ∈ D) = (v ∈ D) := hle hdv
      exact this ▸ hd
    simp only [this, Ex_const]
  · refine Finset.sum_eq_zero fun e he => ?_
    unfold ow
    have := h' e he
    split_ifs <;> first | rfl | tauto

/-- Every edge that has been removed from `H` touches `D`. -/
def Inv (M : MGraph V E) (H : Finset E) (D : Finset V) : Prop :=
  ∀ e ∉ H, M.src e ∈ D ∨ M.tgt e ∈ D

lemma Inv.step {H : Finset E} {D : Finset V} {e : E} {b : V} (h : M.Inv H D)
    (he : M.Leads D e b) : M.Inv (H.erase e) D := by
  intro f hf
  by_cases hfe : f = e
  · subst hfe; rcases he.2 with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  · exact h f fun h1 => hf (mem_erase.2 ⟨hfe, h1⟩)

lemma Inv.mono {H : Finset E} {D D' : Finset V} (h : M.Inv H D) (hD : D ⊆ D') : M.Inv H D' :=
  fun e he => (h e he).imp (fun x => hD x) (fun x => hD x)

/-- Lower bound: the component is dominated by the branching process. -/
lemma gf_lower {t s τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hs : 0 ≤ s)
    (hτ0 : 0 ≤ τ) (hτ : Real.exp (-τ) ≤ 1 - t) {F : V → ℝ} (hF0 : ∀ v, 0 ≤ F v) (hF1 : ∀ v, F v ≤ 1)
    (hF : ∀ v, F v ≤ s * Real.exp (-M.ows (fun w => τ * (1 - F w)) univ {v})) :
    ∀ (n : ℕ) (H : Finset E) (D : Finset V), H.card = n → M.Inv H D →
      s ^ D.card * Real.exp (-M.ows (fun w => τ * (1 - F w)) H D) ≤ M.gf t s H D := by
  set a : V → ℝ := fun w => τ * (1 - F w) with ha
  have ha0 : ∀ v, 0 ≤ a v := fun v => mul_nonneg hτ0 (sub_nonneg.2 (hF1 v))
  intro n
  induction n with
  | zero =>
    intro H D hH _
    rw [Finset.card_eq_zero] at hH
    obtain ⟨h2, h3⟩ := gf_of_no_exit (M := M) t s a (H := H) (D := D) (by simp [hH])
    rw [h2, h3]; simp
  | succ n ih =>
    intro H D hH hI
    by_cases hex : ∃ e ∈ H, ∃ b, M.Leads D e b
    · obtain ⟨e, he, b, hb⟩ := hex
      have hc : (H.erase e).card = n := by rw [Finset.card_erase_of_mem he, hH]; rfl
      have i1 := ih (H.erase e) D hc (hI.step hb)
      have i2 := ih (H.erase e) (insert b D) hc ((hI.step hb).mono (subset_insert _ _))
      rw [gf_step t s he hb]
      have hW : M.ows a H D = a b + M.ows a (H.erase e) D := by
        unfold ows; rw [← Finset.add_sum_erase H _ he, ow_of_leads hb]
      have hW2 : M.ows a (H.erase e) (insert b D) ≤ M.ows a (H.erase e) D + M.ows a univ {b} := by
        unfold ows
        refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (H.erase e)) fun f _ _ => ow_nonneg ha0 _ f))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun f _ => ?_
        exact ow_insert_le ha0 hb.1 f
      set P := s ^ D.card * Real.exp (-M.ows a (H.erase e) D) with hP
      have hP0 : 0 ≤ P := by positivity
      have j2 : P * F b ≤ M.gf t s (H.erase e) (insert b D) := by
        refine le_trans ?_ i2
        rw [Finset.card_insert_of_notMem hb.1, pow_succ, hP]
        have k1 := hF b
        have k2 : Real.exp (-(M.ows a (H.erase e) D + M.ows a univ {b}))
            ≤ Real.exp (-M.ows a (H.erase e) (insert b D)) :=
          Real.exp_le_exp.2 (neg_le_neg hW2)
        rw [neg_add, Real.exp_add] at k2
        calc s ^ D.card * Real.exp (-M.ows a (H.erase e) D) * F b
            ≤ s ^ D.card * Real.exp (-M.ows a (H.erase e) D)
                * (s * Real.exp (-M.ows a univ {b})) := mul_le_mul_of_nonneg_left k1 hP0
          _ = s ^ D.card * s * (Real.exp (-M.ows a (H.erase e) D)
                * Real.exp (-M.ows a univ {b})) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)
      have j3 : Real.exp (-a b) ≤ 1 - t + t * F b := by
        have := convexOn_exp.2 (Set.mem_univ (-τ)) (Set.mem_univ 0)
          (sub_nonneg.2 (hF1 b)) (hF0 b) (by ring)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
        have e1 : -a b = (1 - F b) * -τ := by simp only [ha]; ring
        rw [e1]
        have := mul_le_mul_of_nonneg_left hτ (sub_nonneg.2 (hF1 b))
        nlinarith
      calc s ^ D.card * Real.exp (-M.ows a H D) = P * Real.exp (-a b) := by
            rw [hW, neg_add, Real.exp_add, hP]; ring
        _ ≤ P * (1 - t + t * F b) := mul_le_mul_of_nonneg_left j3 hP0
        _ = (1 - t) * P + t * (P * F b) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left i1 (by linarith))
            (mul_le_mul_of_nonneg_left j2 h0)
    · push Not at hex
      obtain ⟨h2, h3⟩ := gf_of_no_exit (M := M) t s a hex
      rw [h2, h3]; simp

/-- No loops, no parallel edges. -/
def Simple (M : MGraph V E) : Prop :=
  (∀ e, M.src e ≠ M.tgt e) ∧ Function.Injective fun e => s(M.src e, M.tgt e)

/-- `e` joins `b` and `D`. -/
def Back (M : MGraph V E) (D : Finset V) (b : V) (e : E) : Prop :=
  (M.src e = b ∧ M.tgt e ∈ D) ∨ (M.tgt e = b ∧ M.src e ∈ D)

lemma card_back (hM : M.Simple) (D : Finset V) (b : V) :
    (univ.filter (M.Back D b)).card ≤ D.card := by
  let f : E → V := fun e => if M.src e = b then M.tgt e else M.src e
  refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e he e' he' h => ?_)
  · have he := (mem_filter.1 (mem_coe.1 he)).2
    have := hM.1 e
    simp only [f, mem_coe]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [if_pos h1]
    · rwa [if_neg (fun h => this (h.trans h1.symm))]
  · have he := (mem_filter.1 (mem_coe.1 he)).2
    have he' := (mem_filter.1 (mem_coe.1 he')).2
    apply hM.2
    have := hM.1 e
    have := hM.1 e'
    simp only [f] at h
    show s(_, _) = s(_, _)
    rw [Sym2.eq_iff]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      split_ifs at h <;> simp_all

lemma ows_back {a : V → ℝ} {t : ℝ} (h0 : 0 ≤ t) (ha0 : ∀ v, 0 ≤ a v) (hat : ∀ v, a v ≤ t)
    (hM : M.Simple) {H : Finset E} {D : Finset V} {b : V} (hb : b ∉ D) (hI : M.Inv H D) :
    M.ows a H D + M.ows a univ {b} ≤ M.ows a H (insert b D) + 2 * t * D.card := by
  have h1 : ∀ X : Finset V, M.ows a H X = ∑ e, if e ∈ H then M.ow a X e else 0 := by
    intro X; unfold ows; rw [← Finset.sum_filter]; congr 1; ext e; simp
  have h2 : ∑ e, (if M.Back D b e then 2 * t else 0) ≤ 2 * t * D.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_back hM D b)) (by linarith)
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [h1, h1]
  unfold ows
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  have b1 := ha0 (M.src f)
  have b2 := ha0 (M.tgt f)
  have b3 := hat (M.src f)
  have b4 := hat (M.tgt f)
  have b5 := hM.1 f
  have b6 := hI f
  simp only [ow, Back, mem_insert, mem_singleton]
  by_cases a1 : M.src f = b
  · have a2 : M.tgt f ≠ b := fun h => b5 (a1.trans h.symm)
    have a3 : M.src f ∉ D := a1 ▸ hb
    by_cases a4 : M.tgt f ∈ D <;> by_cases a5 : f ∈ H
    · simp [a1, a2, a4, a5, hb]; rw [a1] at b1 b3; linarith
    · simp [a1, a2, a4, a5]; linarith
    · simp [a1, a2, a4, a5, hb]
    · exact absurd (b6 a5) (by tauto)
  · by_cases a2 : M.tgt f = b
    · have a3 : M.tgt f ∉ D := a2 ▸ hb
      by_cases a4 : M.src f ∈ D <;> by_cases a5 : f ∈ H
      · simp [a1, a2, a4, a5, hb]; rw [a2] at b2 b4; linarith
      · simp [a1, a2, a4, a5]; linarith
      · simp [a1, a2, a4, a5, hb]
      · exact absurd (b6 a5) (by tauto)
    · simp [a1, a2]

/-- Upper bound: up to `J` vertices the component is almost as large as the branching process. -/
lemma gf_upper (hM : M.Simple) {t s : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {F : V → ℝ} (hF0 : ∀ v, 0 ≤ F v) (hF1 : ∀ v, F v ≤ 1)
    (hF : ∀ v, s * Real.exp (-M.ows (fun w => t * (1 - F w)) univ {v}) ≤ F v) (J : ℕ) :
    ∀ (n : ℕ) (H : Finset E) (D : Finset V), H.card = n → M.Inv H D → D.Nonempty → D.card ≤ J →
      M.gf t s H D ≤ s ^ D.card * Real.exp (-M.ows (fun w => t * (1 - F w)) H D) + s ^ J
        + s * (Real.exp (2 * t * J) - 1) * ((J : ℝ) - D.card) := by
  set a : V → ℝ := fun w => t * (1 - F w) with ha
  set κ : ℝ := Real.exp (2 * t * J) - 1 with hκ
  have hκ0 : 0 ≤ κ := by
    have : Real.exp 0 ≤ Real.exp (2 * t * J) := Real.exp_le_exp.2 (by positivity)
    rw [Real.exp_zero] at this; linarith
  have ha0 : ∀ v, 0 ≤ a v := fun v => mul_nonneg h0 (sub_nonneg.2 (hF1 v))
  have hat : ∀ v, a v ≤ t := fun v => by
    simp only [ha]; nlinarith [hF0 v]
  have hsJ : 0 ≤ s ^ J := by positivity
  intro n
  induction n with
  | zero =>
    intro H D hH _ _ hDJ
    rw [Finset.card_eq_zero] at hH
    obtain ⟨h2, h3⟩ := gf_of_no_exit (M := M) t s a (H := H) (D := D) (by simp [hH])
    have hDJ' : (D.card : ℝ) ≤ J := by exact_mod_cast hDJ
    have := mul_nonneg (mul_nonneg hs hκ0) (sub_nonneg.2 hDJ')
    rw [h2, h3, neg_zero, Real.exp_zero]; linarith
  | succ n ih =>
    intro H D hH hI hD hDJ
    have hDJ' : (D.card : ℝ) ≤ J := by exact_mod_cast hDJ
    have herr := mul_nonneg (mul_nonneg hs hκ0) (sub_nonneg.2 hDJ')
    by_cases hex : ∃ e ∈ H, ∃ b, M.Leads D e b
    · rcases hDJ.eq_or_lt with hEq | hlt
      · have : M.gf t s H D ≤ s ^ J := by
          rw [← Ex_const (E := E) t (s ^ J)]
          refine Ex_mono h0 h1 fun S => pow_le_pow_of_le_one hs hs1 ?_
          rw [← hEq]; exact Finset.card_le_card (subset_cl _ _)
        have h5 : 0 ≤ s ^ D.card * Real.exp (-M.ows a H D) := by positivity
        linarith
      obtain ⟨e, he, b, hb⟩ := hex
      have hc : (H.erase e).card = n := by rw [Finset.card_erase_of_mem he, hH]; rfl
      have i1 := ih (H.erase e) D hc (hI.step hb) hD hDJ
      have hcard := Finset.card_insert_of_notMem hb.1
      have i2 := ih (H.erase e) (insert b D) hc ((hI.step hb).mono (subset_insert _ _))
        (insert_nonempty _ _) (by rw [hcard]; exact hlt)
      rw [gf_step t s he hb]
      have hW : M.ows a H D = a b + M.ows a (H.erase e) D := by
        unfold ows; rw [← Finset.add_sum_erase H _ he, ow_of_leads hb]
      have hW2 := ows_back h0 ha0 hat hM hb.1 (hI.step hb)
      have hW3 : 2 * t * (D.card : ℝ) ≤ 2 * t * J :=
        mul_le_mul_of_nonneg_left hDJ' (by linarith)
      set P := s ^ D.card * Real.exp (-M.ows a (H.erase e) D) with hP
      have hP0 : 0 ≤ P := by positivity
      have hPs : P ≤ s := by
        have k1 : s ^ D.card ≤ s := by
          simpa using pow_le_pow_of_le_one hs hs1 (Finset.card_pos.2 hD)
        have k2 : Real.exp (-M.ows a (H.erase e) D) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.2 (Finset.sum_nonneg fun f _ => ow_nonneg ha0 _ f)
        calc P ≤ s ^ D.card * 1 := mul_le_mul_of_nonneg_left k2 (by positivity)
          _ ≤ s := by linarith
      have j2 : s ^ (insert b D).card * Real.exp (-M.ows a (H.erase e) (insert b D))
          ≤ P * F b + s * κ := by
        have k2 : Real.exp (-M.ows a (H.erase e) (insert b D))
            ≤ Real.exp (-M.ows a (H.erase e) D) * Real.exp (-M.ows a univ {b})
              * Real.exp (2 * t * J) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        rw [hcard, pow_succ]
        calc s ^ D.card * s * Real.exp (-M.ows a (H.erase e) (insert b D))
            ≤ s ^ D.card * s * (Real.exp (-M.ows a (H.erase e) D)
                * Real.exp (-M.ows a univ {b}) * Real.exp (2 * t * J)) :=
              mul_le_mul_of_nonneg_left k2 (by positivity)
          _ = P * Real.exp (2 * t * J) * (s * Real.exp (-M.ows a univ {b})) := by
              rw [hP]; ring
          _ ≤ P * Real.exp (2 * t * J) * F b := mul_le_mul_of_nonneg_left (hF b) (by positivity)
          _ = P * F b + P * κ * F b := by rw [hκ]; ring
          _ ≤ P * F b + s * κ * 1 := by
              refine add_le_add le_rfl (mul_le_mul ?_ (hF1 b) (hF0 b) (by positivity))
              exact mul_le_mul_of_nonneg_right hPs hκ0
          _ = _ := by ring
      have j3 : 1 - t + t * F b ≤ Real.exp (-a b) := by
        have := Real.add_one_le_exp (-a b)
        simp only [ha] at *; linarith
      have hcast : ((insert b D).card : ℝ) = D.card + 1 := by rw [hcard]; push_cast; ring
      rw [hcast] at i2
      have i1' := mul_le_mul_of_nonneg_left i1 (by linarith : 0 ≤ 1 - t)
      have i2' := mul_le_mul_of_nonneg_left (i2.trans (add_le_add_left (add_le_add_left j2 _) _)) h0
      have j3' := mul_le_mul_of_nonneg_left j3 hP0
      have hfin : s ^ D.card * Real.exp (-M.ows a H D) = P * Real.exp (-a b) := by
        rw [hW, neg_add, Real.exp_add, hP]; ring
      rw [hfin]
      nlinarith
    · push Not at hex
      obtain ⟨h2, h3⟩ := gf_of_no_exit (M := M) t s a hex
      rw [h2, h3, neg_zero, Real.exp_zero]; linarith

/-- The number of components is the sum of the reciprocal sizes. -/
lemma cc_eq_sum (S : Finset E) : (M.cc S : ℝ) = ∑ v, 1 / ((M.cl S {v}).card : ℝ) := by
  have h1 : ∀ v, M.cl S {v} = univ.filter fun w => Quotient.mk (M.conn S) w = Quotient.mk _ v := by
    intro v; ext w
    simp only [mem_cl, mem_singleton, exists_eq_left, mem_filter, mem_univ, true_and]
    exact ⟨fun h => (Quotient.sound h).symm, fun h => (M.conn S).symm' (Quotient.exact h)⟩
  rw [← Finset.sum_fiberwise univ (fun v => Quotient.mk (M.conn S) v)]
  have h2 : ∀ q : Quotient (M.conn S), ∑ v ∈ univ.filter (fun v => Quotient.mk (M.conn S) v = q),
      1 / ((M.cl S {v}).card : ℝ) = 1 := by
    intro q
    have h3 : ∀ v ∈ univ.filter (fun v => Quotient.mk (M.conn S) v = q),
        1 / ((M.cl S {v}).card : ℝ)
          = 1 / ((univ.filter fun v => Quotient.mk (M.conn S) v = q).card : ℝ) := by
      intro v hv; rw [h1, (mem_filter.1 hv).2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have : (univ.filter fun v => Quotient.mk (M.conn S) v = q).Nonempty := by
      induction q using Quotient.inductionOn with | _ v
      exact ⟨v, by simp⟩
    have : ((univ.filter fun v => Quotient.mk (M.conn S) v = q).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 this).ne'
    field_simp
  rw [Finset.sum_congr rfl fun q _ => h2 q]
  simp [cc, Nat.card_eq_fintype_card]

end MGraph
end SpanningTree
