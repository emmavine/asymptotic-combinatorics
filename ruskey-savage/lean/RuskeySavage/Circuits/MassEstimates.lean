module

public import RuskeySavage.Circuits.GeneratingFunction

@[expose] public section

/-!
# Circuits: estimates of the masses
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Combined.Circuits

open Finset Matrix SimpleGraph RuskeySavage Filter Topology Combined.Proofs

section Fixed

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

noncomputable instance : DecidableEq (Circuit ρ) := Classical.decEq _

def loopC (u : ρ) : Circuit ρ := ⟨1, {u}, Or.inr ⟨rfl, u, rfl⟩⟩

open Classical in
noncomputable def circOf (u : ρ) (cr : List ρ) : Circuit ρ :=
  if h : (u :: cr).Nodup ∧ 2 ≤ (u :: cr).length then
    ⟨(u :: cr).formPerm, (u :: cr).toFinset, Or.inl (circ_valid h.1 h.2)⟩
  else loopC u

lemma eq_loop {c : Circuit ρ} {u : ρ} (hu : u ∈ c.rows) (hσ : c.σ u = u) : c = loopC u := by
  obtain ⟨σ, rows, hv⟩ := c
  rcases hv with ⟨_, h2⟩ | ⟨h1, v, h3⟩
  · subst h2
    exact absurd hσ (Equiv.Perm.mem_support.1 hu)
  · subst h1; subst h3
    obtain rfl := mem_singleton.1 hu
    rfl

/-- The two sides of the mass estimates, for one doubly stochastic matrix `A`. -/
structure Data (A : Matrix ρ ρ ℝ) (L : ℕ) (z : ℝ) (J : ℕ) (η₁ η₂ : ℝ) : Prop where
  dbl : Dbl A
  L100 : 100 ≤ L
  z_eq : z = 1 - 1 / (L : ℝ)
  JL : 4 * J ≤ L
  eta1 : 0 ≤ η₁
  eta2 : 0 ≤ η₂
  first : ∀ d, 1 ≤ d → ∀ x y, (A ^ d) x y ≤ η₁
  late : ∀ d, J ≤ d → ∀ x y, (A ^ d) x y ≤ η₂
  mix : ∀ t, L ≤ 4 * t → ∀ x y, 1 / 2 / (Fintype.card ρ : ℝ) ≤ (A ^ t) x y ∧
    (A ^ t) x y ≤ 3 / 2 / (Fintype.card ρ : ℝ)
  small1 : ((J : ℝ) + 1) ^ 2 * η₁ ≤ 1 / 2000
  small2 : (2 * (L : ℝ) + 1) * (2 * L + 2) * η₂ ≤ 1 / 2000

variable {A : Matrix ρ ρ ℝ} {L J : ℕ} {z η₁ η₂ : ℝ}

lemma Data.zbounds (D : Data A L z J η₁ η₂) : 1 / 2 ≤ z ∧ z < 1 ∧ (1 - z)⁻¹ = L := by
  have hL : (100 : ℝ) ≤ L := by exact_mod_cast D.L100
  have h1 : 1 / (L : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hL
  have h2 : (0 : ℝ) < 1 / L := by positivity
  refine ⟨by rw [D.z_eq]; linarith, by rw [D.z_eq]; linarith, ?_⟩
  rw [D.z_eq, sub_sub_cancel, one_div, inv_inv]

/-- Entry bound by distance. -/
def Mb (J : ℕ) (η₁ η₂ : ℝ) (d : ℕ) : ℝ := if d = 0 then 0 else if d < J then η₁ else η₂

lemma Data.Mb_nonneg (D : Data A L z J η₁ η₂) (d : ℕ) : 0 ≤ Mb J η₁ η₂ d := by
  unfold Mb
  split_ifs <;> [exact le_rfl; exact D.eta1; exact D.eta2]

lemma Data.le_Mb (D : Data A L z J η₁ η₂) {d : ℕ} (hd : 1 ≤ d) (x y : ρ) :
    (A ^ d) x y ≤ Mb J η₁ η₂ d := by
  unfold Mb
  rw [if_neg (by omega)]
  split_ifs with h
  · exact D.first d hd x y
  · exact D.late d (by omega) x y

lemma Data.Msum (D : Data A L z J η₁ η₂) :
    ∑ d ∈ range (2 * L + 1), ((d : ℝ) + 1) * Mb J η₁ η₂ d ≤ 1 / 1000 := by
  have h1 := D.eta1
  have h2 := D.eta2
  have h3 : ∀ d ∈ range (2 * L + 1), ((d : ℝ) + 1) * Mb J η₁ η₂ d ≤
      (if d < J then ((J : ℝ) + 1) * η₁ else 0) + (2 * (L : ℝ) + 2) * η₂ := by
    intro d hd
    have hd' : (d : ℝ) ≤ 2 * L := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hd)
    have h4 : 0 ≤ (2 * (L : ℝ) + 2) * η₂ := by positivity
    unfold Mb
    by_cases h0 : d = 0
    · rw [if_pos h0, mul_zero]
      exact add_nonneg (by split_ifs <;> positivity) h4
    rw [if_neg h0]
    split_ifs with h
    · have : (d : ℝ) ≤ J := by exact_mod_cast h.le
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) h1) h4
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (by linarith) h2
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul]
  have h5 : (((range (2 * L + 1)).filter fun d => d < J).card : ℝ) ≤ (J : ℝ) + 1 := by
    have : ((range (2 * L + 1)).filter fun d => d < J) ⊆ range J := fun d hd =>
      mem_range.2 (mem_filter.1 hd).2
    have := (card_le_card this).trans_eq (card_range J)
    exact_mod_cast this.trans (Nat.le_succ J)
  have h6 : (((range (2 * L + 1)).filter fun d => d < J).card : ℝ) * (((J : ℝ) + 1) * η₁) ≤
      ((J : ℝ) + 1) ^ 2 * η₁ := by
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    ring
  have h7 : ((2 * L + 1 : ℕ) : ℝ) * ((2 * (L : ℝ) + 2) * η₂) =
      (2 * (L : ℝ) + 1) * (2 * L + 2) * η₂ := by push_cast; ring
  have := D.small1
  have := D.small2
  linarith

lemma Data.gfM_bounds (D : Data A L z J η₁ η₂) (u : ρ) : 1 ≤ gfM A z u u ∧ gfM A z u u ≤ 2 := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hs := D.dbl.sub.summable hz u u
  have h0 : ∀ k, 0 ≤ z ^ k * (A ^ k) u u := fun k =>
    mul_nonneg (pow_nonneg hz0 _) (pow_nonneg' D.dbl.nonneg _ _ _)
  refine ⟨?_, ?_⟩
  · have := hs.le_tsum 0 fun k _ => h0 k
    simpa [gfM] using this
  have h1 := D.eta1
  have h2 := D.eta2
  set f : ℕ → ℝ := fun k => (if k = 0 then 1 else 0) + (if k ∈ range J then η₁ else 0) with hf
  have hf1 : Summable fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  have hf2 : Summable fun k : ℕ => (if k ∈ range J then η₁ else 0) :=
    summable_of_ne_finset_zero (s := range J) fun k hk => if_neg hk
  have hg := (summable_geometric_of_lt_one hz0 hz1).mul_right η₂
  have hle : ∀ k, z ^ k * (A ^ k) u u ≤ f k + z ^ k * η₂ := by
    intro k
    have hge : 0 ≤ z ^ k * η₂ := mul_nonneg (pow_nonneg hz0 _) h2
    simp only [hf]
    by_cases hk : k = 0
    · subst hk
      simp only [pow_zero, Matrix.one_apply_eq, one_mul, if_true]
      have : (0 : ℝ) ≤ if (0 : ℕ) ∈ range J then η₁ else 0 := by split_ifs <;> [exact h1; exact le_rfl]
      linarith
    rw [if_neg hk, zero_add]
    by_cases hkJ : k ∈ range J
    · rw [if_pos hkJ]
      refine le_add_of_le_of_nonneg ?_ hge
      exact (mul_le_of_le_one_left (pow_nonneg' D.dbl.nonneg _ _ _) (pow_le_one₀ hz0 hz1.le)).trans
        (D.first k (by omega) u u)
    · rw [if_neg hkJ, zero_add]
      exact mul_le_mul_of_nonneg_left (D.late k (by simpa using hkJ) u u) (pow_nonneg hz0 _)
  have := Summable.tsum_le_tsum hle hs ((hf1.add hf2).add hg)
  rw [(hf1.add hf2).tsum_add hg, hf1.tsum_add hf2, tsum_ite_eq, tsum_mul_right,
    tsum_geometric_of_lt_one hz0 hz1, hzi,
    tsum_eq_sum (s := range J) (fun k hk => if_neg hk), sum_ite_mem, inter_self, sum_const,
    card_range, nsmul_eq_mul] at this
  refine this.trans ?_
  have h3 : (J : ℝ) * η₁ ≤ 1 / 2000 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h1) D.small1
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have h4 : (L : ℝ) * η₂ ≤ 1 / 2000 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h2) D.small2
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  linarith

lemma Data.ratio (D : Data A L z J η₁ η₂) {u : ρ} {l : List ρ} (hl : l ∈ paths univ u)
    (hlen : l.length ≤ 2 * L) :
    Real.exp (Tr J z A - Tr J z (res A l.toFinsetᶜ)) * wl A u z l ≤ gen A u z l univ ∧
      gen A u z l univ ≤ 2 * (Real.exp (Tr J z A - Tr J z (res A l.toFinsetᶜ)) * wl A u z l) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  refine gen_bounds D.dbl.sub u (by linarith) hz1 hl J D.eta2
    (fun i hi x => D.late i hi.le x x) ?_
  rw [hzi]
  have h1 : (l.toFinset.card : ℝ) ≤ 2 * L := by
    exact_mod_cast (List.toFinset_card_le l).trans hlen
  have h2 := D.eta2
  have h3 := D.small2
  have h4 : 2 * (l.toFinset.card : ℝ) * η₂ * L ≤ 2 * (2 * L) * η₂ * L := by gcongr
  nlinarith [mul_nonneg h2 (Nat.cast_nonneg (α := ℝ) L)]

/-! ### (ii) -/

variable (K : Circuit ρ → ℝ)

/-- Upper bound for the circuits through one step. -/
lemma upper_pair (D : Data A L z J η₁ η₂) (hK0 : ∀ c, 0 ≤ K c)
    (hKloop : ∀ u, K (loopC u) ≤ A u u)
    (hKne : ∀ c, c.rows.card ≠ 1 → K c ≠ 0 → L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)
    (hKlong : ∀ c, L ≤ c.rows.card → c.rows.card ≤ 2 * L → c.rows.card ≠ 1 →
      K c ≤ (Fintype.card ρ : ℝ) / L * (∏ x ∈ c.rows, z * A x (c.σ x)) *
        Real.exp (Tr J z A - Tr J z (res A c.rowsᶜ)))
    (u r : ρ) :
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r), K c ≤ 3 * A u r := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hAur := D.dbl.nonneg u r
  have hL := D.L100
  by_cases hur : r = u
  · subst hur
    have : univ.filter (fun c : Circuit ρ => r ∈ c.rows ∧ c.σ r = r) ⊆ {loopC r} := fun c hc => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
      exact mem_singleton.2 (eq_loop h1 h2)
    refine (sum_le_sum_of_subset_of_nonneg this fun c _ _ => hK0 c).trans ?_
    rw [sum_singleton]
    exact (hKloop r).trans (by linarith)
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set F := (univ.filter fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r).filter fun c => K c ≠ 0 with hF
  rw [← sum_filter_ne_zero, ← hF]
  set t : Circuit ρ → List ρ := fun c => (c.σ.toList u).tail with ht
  set g : List ρ → ℝ := fun cr => 2 * (m / L) * (z * A u r) * gen A u z cr (univ.erase u) with hg
  set P := (paths (univ.erase u) r).filter fun cr => L - 1 ≤ cr.length with hP
  have main : ∀ c ∈ F, c.σ.toList u = u :: t c ∧ (u :: t c).formPerm = c.σ ∧
      (u :: t c).toFinset = c.rows ∧ t c ∈ P ∧ K c ≤ g (t c) := by
    intro c hc
    obtain ⟨hc1, hKc⟩ := mem_filter.1 hc
    obtain ⟨hu, hσ⟩ := (mem_filter.1 hc1).2
    have hmove : c.σ u ≠ u := by rw [hσ]; exact hur
    have hcyc : c.σ.IsCycle ∧ c.rows = c.σ.support := by
      rcases c.valid with h | ⟨h1, _⟩
      · exact h
      · exact absurd (by rw [h1]; rfl) hmove
    have hof : c.σ.cycleOf u = c.σ := hcyc.1.cycleOf_eq hmove
    have hlen : (c.σ.toList u).length = c.rows.card := by
      rw [Equiv.Perm.length_toList, hof, hcyc.2]
    have hnd : (c.σ.toList u).Nodup := Equiv.Perm.nodup_toList _ _
    have h2 : 2 ≤ c.rows.card := by rw [hcyc.2]; exact hcyc.1.two_le_card_support
    have hcard1 : c.rows.card ≠ 1 := by omega
    obtain ⟨hlo, hhi⟩ := hKne c hcard1 hKc
    have h0 : ∀ (i : ℕ) (hi : i < (c.σ.toList u).length), (c.σ.toList u)[i] = (c.σ ^ i) u :=
      fun i hi => Equiv.Perm.getElem_toList _ _ i hi
    obtain ⟨rest, hrest⟩ : ∃ rest, c.σ.toList u = u :: r :: rest := by
      have h2' : 2 ≤ (c.σ.toList u).length := by omega
      match hl : c.σ.toList u, h2' with
      | a :: b :: rest, _ =>
        have e0 := h0 0 (by omega)
        have e1 := h0 1 (by omega)
        simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ, pow_zero, pow_one] at e0 e1
        refine ⟨rest, ?_⟩
        rw [e0, e1, hσ]; rfl
    have htc : t c = r :: rest := by simp [ht, hrest]
    have hfp : (u :: r :: rest).formPerm = c.σ := by
      rw [← hrest, Equiv.Perm.formPerm_toList, hof]
    have hfs : (u :: r :: rest).toFinset = c.rows := by
      rw [← hrest, hcyc.2]
      ext x
      rw [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
      constructor
      · rintro ⟨hs, hus⟩
        exact hs.mem_support_iff.1 hus
      · intro hx
        refine ⟨hcyc.1.sameCycle hmove (Equiv.Perm.mem_support.1 hx), ?_⟩
        exact Equiv.Perm.mem_support.2 hmove
    rw [hrest] at hnd hlen
    have hmemu : u :: r :: rest ∈ paths univ u := mem_paths.2 ⟨rfl, hnd, fun _ _ => mem_univ _⟩
    have hmemr : r :: rest ∈ paths (univ.erase u) r := mem_paths.2
      ⟨rfl, (List.nodup_cons.1 hnd).2, fun x hx => mem_erase.2
        ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ hx), mem_univ _⟩⟩
    have hlenl : (u :: r :: rest).length = (r :: rest).length + 1 := rfl
    rw [htc]
    refine ⟨hrest, hfp, hfs, mem_filter.2 ⟨hmemr, by omega⟩, ?_⟩
    have hK1 := hKlong c hlo hhi hcard1
    have hwl : wl A u z (u :: r :: rest) = ∏ x ∈ c.rows, z * A x (c.σ x) := by
      rw [wl_formPerm A u z _ hnd, hfs, hfp]
    have hR := (D.ratio hmemu (by omega)).1
    rw [hfs] at hR
    have hgc := gen_cons hA hz0 hz1 hmemu hmemr
    have hgf := D.gfM_bounds u
    have hgn := gen_nonneg hA u hz0 (r :: rest) (univ.erase u)
    refine hK1.trans ?_
    rw [← hwl, mul_assoc, mul_comm (wl _ _ _ _)]
    refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
    rw [hgc]
    simp only [hg]
    have : z * A u r * (gfM A z u u * gen A u z (r :: rest) (univ.erase u)) ≤
        z * A u r * (2 * gen A u z (r :: rest) (univ.erase u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgf.2 hgn) (mul_nonneg hz0 hAur)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    ring
  have hg0 : ∀ cr, 0 ≤ g cr := fun cr => by
    have := gen_nonneg hA u hz0 cr (univ.erase u)
    simp only [hg]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hz0 hAur)) this
  have hinj : Set.InjOn t F := by
    intro c1 h1 c2 h2 e
    obtain ⟨-, f1, s1, -⟩ := main c1 h1
    obtain ⟨-, f2, s2, -⟩ := main c2 h2
    have eσ : c1.σ = c2.σ := by rw [← f1, ← f2, e]
    have er : c1.rows = c2.rows := by rw [← s1, ← s2, e]
    obtain ⟨σ1, r1, _⟩ := c1
    obtain ⟨σ2, r2, _⟩ := c2
    simp only at eσ er
    subst eσ er
    rfl
  calc ∑ c ∈ F, K c ≤ ∑ c ∈ F, g (t c) := sum_le_sum fun c hc => (main c hc).2.2.2.2
    _ = ∑ cr ∈ F.image t, g cr := (sum_image hinj).symm
    _ ≤ ∑ cr ∈ P, g cr := by
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun c hc => (main c hc).2.2.2.1)
          fun cr _ _ => hg0 cr
    _ = 2 * (m / L) * (z * A u r) * ∑ cr ∈ P, gen A u z cr (univ.erase u) := by
        simp only [hg, mul_sum]
    _ ≤ 2 * (m / L) * (z * A u r) * (3 / 2 / m * L) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (mul_nonneg hz0 hAur))
        rw [← hzi]
        refine sum_gen_le hA u hz0 hz1 (mem_erase.2 ⟨hur, mem_univ _⟩) (L - 1) (by positivity)
          fun n hn => ?_
        refine (hit_le hA _ u r (by omega)).trans ?_
        exact (D.mix n (by omega) r u).2
    _ = 3 * (z * A u r) := by field_simp
    _ ≤ 3 * A u r := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_of_le_one_left hAur hz1.le

/-! ### (iii) -/

/-- Mass of the walks of `b` steps from `r` to `u` whose erasure is a circuit of admissible length avoiding
`S`. -/
lemma good_walks (D : Data A L z J η₁ η₂) {S : Finset ρ} {u r : ρ} (hur : r ≠ u)
    (hQ : ∀ v ∈ ({r, u} : Finset ρ), ∀ (B : Matrix ρ ρ ℝ), (B = A ∨ B = Aᵀ) →
      ∑ j ∈ Icc 1 (2 * L), ∑ w ∈ S, (B ^ j) v w ≤ 1 / 100)
    (b : ℕ) (hb1 : 4 * L / 3 + 1 ≤ b) (hb2 : b < 5 * L / 3 + 1) :
    2 / 5 / (Fintype.card ρ : ℝ) ≤
      ∑ cr ∈ (paths ((insert u S).erase r)ᶜ r).filter
          (fun cr => L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1),
        term A u ((insert u S).erase r)ᶜ b cr := by
  set S' := ((insert u S).erase r)ᶜ with hS'
  set G := (paths S' r).filter (fun cr => L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1) with hG
  have hA := D.dbl.sub
  have hA0 := D.dbl.nonneg
  have hL := D.L100
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  have hrS : r ∈ S' := by simp [hS']
  have hbL : (L : ℝ) ≤ b := by exact_mod_cast (by omega : L ≤ b)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hb3 : 3 * (b : ℝ) ≤ 5 * L := by exact_mod_cast (by omega : 3 * b ≤ 5 * L)
  set κ : ℝ := 3 / 2 / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hp : ∀ n x y, 0 ≤ (A ^ n) x y := fun n x y => pow_nonneg' hA0 n x y
  -- short circuits
  have hsplit : hit A S' u r b ≤ ∑ cr ∈ G, term A u S' b cr + 3 / L * phi A S' u r b := by
    have hc0 : ∀ cr, 0 ≤ coef A u cr S' (b - cr.length) := fun cr => coef_nonneg hA _ _ _ _
    have hpt : ∀ cr ∈ paths S' r, term A u S' b cr ≤
        (if L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1 then term A u S' b cr else 0) +
          3 / L * eterm A u S' b cr := by
      intro cr _
      have he : 0 ≤ eterm A u S' b cr := by
        unfold eterm
        split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hc0 cr); exact le_rfl]
      have h3L : (0 : ℝ) ≤ 3 / L := by positivity
      split_ifs with h
      · exact le_add_of_nonneg_right (mul_nonneg h3L he)
      rw [zero_add]
      unfold term eterm
      split_ifs with hlb
      swap
      · rw [mul_zero]
      have hshort : cr.length < L - 1 := by
        rcases not_and_or.1 h with h | h
        · omega
        · omega
      have h1 : (L : ℝ) ≤ 3 * ((b - cr.length : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L ≤ 3 * (b - cr.length))
      have h2 : 1 ≤ 3 / (L : ℝ) * ((b - cr.length : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hL0]; exact h1
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hc0 cr) h2
    rw [← sum_term u S' r hrS]
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← hG, ← mul_sum]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_eterm_le hA u S' r hrS b) (by positivity))
  -- the total length of the repetitions
  have hphi : phi A S' u r b ≤ 3 * b / (1000 * m) := by
    set M := Mb J η₁ η₂ with hM
    have hM0 : ∀ j, 0 ≤ M j := D.Mb_nonneg
    set M' : ℕ → ℝ := fun j => if 2 * j ≤ b then M j else κ with hM'
    refine (phi_le hA S' u r b M' (fun j hj1 hj2 w => ?_) (fun j => ?_)).trans ?_
    · simp only [hM']
      split_ifs with h
      · exact D.le_Mb hj1 w w
      · exact (D.mix j (by omega) w w).2
    · simp only [hM']; split_ifs <;> [exact hM0 j; exact hκ0]
    have hterm : ∀ j ∈ range b, ((b - j : ℕ) : ℝ) * ((j : ℝ) * M' j * (A ^ (b - j)) r u) ≤
        b * κ * (((j : ℝ) + 1) * M j + (((b - j : ℕ) : ℝ) + 1) * M (b - j)) := by
      intro j hj
      have hjb := mem_range.1 hj
      have h1 : 0 ≤ ((j : ℝ) + 1) * M j := mul_nonneg (by positivity) (hM0 j)
      have h2 : 0 ≤ (((b - j : ℕ) : ℝ) + 1) * M (b - j) := mul_nonneg (by positivity) (hM0 _)
      have hbj : ((b - j : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b j
      have hjb' : (j : ℝ) ≤ b := by exact_mod_cast hjb.le
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (add_nonneg (by simpa using h1) h2)
      rw [mul_add]
      simp only [hM']
      split_ifs with h
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) h2)
        have h3 : (A ^ (b - j)) r u ≤ κ := (D.mix (b - j) (by omega) r u).2
        calc ((b - j : ℕ) : ℝ) * ((j : ℝ) * M j * (A ^ (b - j)) r u)
            ≤ b * (((j : ℝ) + 1) * M j * κ) := by
              refine mul_le_mul hbj ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 j)) (hp _ _ _))
                (Nat.cast_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (hM0 j)) h3 (hp _ _ _) h1
          _ = b * κ * (((j : ℝ) + 1) * M j) := by ring
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) h1) ?_
        have h3 : (A ^ (b - j)) r u ≤ M (b - j) := D.le_Mb (by omega) r u
        calc ((b - j : ℕ) : ℝ) * ((j : ℝ) * κ * (A ^ (b - j)) r u)
            ≤ (((b - j : ℕ) : ℝ) + 1) * ((b : ℝ) * κ * M (b - j)) := by
              refine mul_le_mul (by linarith) ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ0)
                (hp _ _ _)) (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hjb' hκ0) h3 (hp _ _ _)
                (mul_nonneg (Nat.cast_nonneg _) hκ0)
          _ = b * κ * ((((b - j : ℕ) : ℝ) + 1) * M (b - j)) := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, sum_add_distrib]
    have hs1 : ∑ j ∈ range b, ((j : ℝ) + 1) * M j ≤ 1 / 1000 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        fun j _ _ => mul_nonneg (by positivity) (hM0 j)) D.Msum
    have hs2 : ∑ j ∈ range b, (((b - j : ℕ) : ℝ) + 1) * M (b - j) ≤ 1 / 1000 := by
      have e : ∑ j ∈ range b, (((b - j : ℕ) : ℝ) + 1) * M (b - j) =
          ∑ j ∈ range b, ((((j + 1 : ℕ)) : ℝ) + 1) * M (j + 1) := by
        rw [← sum_range_reflect (fun j => ((((j + 1 : ℕ)) : ℝ) + 1) * M (j + 1)) b]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        simp only [show b - 1 - j + 1 = b - j by omega]
      rw [e]
      refine le_trans ?_ D.Msum
      have e' := sum_range_succ' (fun j : ℕ => ((j : ℝ) + 1) * M j) b
      have h0 : M 0 = 0 := by simp [hM, Mb]
      rw [h0, mul_zero, add_zero] at e'
      rw [← e']
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        fun j _ _ => mul_nonneg (by positivity) (hM0 j)
    refine (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (mul_nonneg (Nat.cast_nonneg _) hκ0)).trans_eq ?_
    rw [hκ]; field_simp; ring
  -- visits to `S` and to `u`
  have hvis : ∑ j ∈ Ico 1 b, ∑ v ∈ S'ᶜ, (A ^ j) r v * (A ^ (b - j)) v u ≤ κ * (22 / 1000) := by
    have hsub : S'ᶜ ⊆ insert u S := by rw [hS', compl_compl]; exact erase_subset _ _
    have h1 : ∀ j, ∑ v ∈ S'ᶜ, (A ^ j) r v * (A ^ (b - j)) v u ≤
        (A ^ j) r u * (A ^ (b - j)) u u + ∑ v ∈ S, (A ^ j) r v * (A ^ (b - j)) v u := by
      intro j
      refine (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => mul_nonneg (hp _ _ _) (hp _ _ _)).trans ?_
      by_cases hu : u ∈ S
      · rw [insert_eq_of_mem hu]
        exact le_add_of_nonneg_left (mul_nonneg (hp _ _ _) (hp _ _ _))
      · rw [sum_insert hu]
    have hIco : ∑ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ j) r v ≤ 1 / 100 :=
      (sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [mem_Ico] at hj; rw [mem_Icc]; omega) fun j _ _ => sum_nonneg fun v _ => hp _ _ _).trans
        (hQ r (by simp) A (Or.inl rfl))
    have hIco' : ∑ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ (b - j)) v u ≤ 1 / 100 := by
      have e : ∑ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ (b - j)) v u = ∑ j ∈ Ico 1 b, ∑ v ∈ S, (Aᵀ ^ j) u v := by
        have := sum_Ico_reflect (fun j => ∑ v ∈ S, (A ^ j) v u) 1 (m := b) (n := b) (by omega)
        rw [show b + 1 - b = 1 by omega, show b + 1 - 1 = b by omega] at this
        rw [this]
        exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by
          rw [← Matrix.transpose_pow, Matrix.transpose_apply]
      rw [e]
      exact (sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [mem_Ico] at hj; rw [mem_Icc]; omega) fun j _ _ => sum_nonneg fun v _ => by
          rw [← Matrix.transpose_pow, Matrix.transpose_apply]; exact hp _ _ _).trans
        (hQ u (by simp) Aᵀ (Or.inr rfl))
    have h2 : ∀ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ j) r v * (A ^ (b - j)) v u ≤
        κ * (∑ v ∈ S, (A ^ j) r v + ∑ v ∈ S, (A ^ (b - j)) v u) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [mul_add]
      by_cases h : 2 * j ≤ b
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hκ0 (hp _ _ _))
        rw [mul_comm κ]
        exact mul_le_mul_of_nonneg_left (D.mix (b - j) (by omega) v u).2 (hp _ _ _)
      · refine le_add_of_nonneg_of_le (mul_nonneg hκ0 (hp _ _ _)) ?_
        exact mul_le_mul_of_nonneg_right (D.mix j (by omega) r v).2 (hp _ _ _)
    have h3 : ∀ j ∈ Ico 1 b, (A ^ j) r u * (A ^ (b - j)) u u ≤
        κ * (Mb J η₁ η₂ j + Mb J η₁ η₂ (b - j)) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [mul_add]
      by_cases h : 2 * j ≤ b
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hκ0 (D.Mb_nonneg _))
        rw [mul_comm κ]
        exact mul_le_mul (D.le_Mb hj.1 r u) (D.mix (b - j) (by omega) u u).2 (hp _ _ _)
          (D.Mb_nonneg _)
      · refine le_add_of_nonneg_of_le (mul_nonneg hκ0 (D.Mb_nonneg _)) ?_
        exact mul_le_mul (D.mix j (by omega) r u).2 (D.le_Mb (by omega) u u) (hp _ _ _) hκ0
    have hMb : ∀ d, Mb J η₁ η₂ d ≤ ((d : ℝ) + 1) * Mb J η₁ η₂ d := fun d =>
      le_mul_of_one_le_left (D.Mb_nonneg d) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hs : ∑ j ∈ Ico 1 b, Mb J η₁ η₂ j ≤ 1 / 1000 := by
      refine (sum_le_sum fun j _ => hMb j).trans (le_trans ?_ D.Msum)
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [mem_Ico] at hj; rw [mem_range]; omega)
        fun j _ _ => mul_nonneg (by positivity) (D.Mb_nonneg j)
    have hs' : ∑ j ∈ Ico 1 b, Mb J η₁ η₂ (b - j) ≤ 1 / 1000 := by
      have := sum_Ico_reflect (Mb J η₁ η₂) 1 (m := b) (n := b) (by omega)
      rw [show b + 1 - b = 1 by omega, show b + 1 - 1 = b by omega] at this
      rw [this]; exact hs
    calc ∑ j ∈ Ico 1 b, ∑ v ∈ S'ᶜ, (A ^ j) r v * (A ^ (b - j)) v u
        ≤ ∑ j ∈ Ico 1 b, (κ * (Mb J η₁ η₂ j + Mb J η₁ η₂ (b - j)) +
            κ * (∑ v ∈ S, (A ^ j) r v + ∑ v ∈ S, (A ^ (b - j)) v u)) :=
          sum_le_sum fun j hj => (h1 j).trans (add_le_add (h3 j hj) (h2 j hj))
      _ = κ * ((∑ j ∈ Ico 1 b, Mb J η₁ η₂ j + ∑ j ∈ Ico 1 b, Mb J η₁ η₂ (b - j)) +
            (∑ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ j) r v +
              ∑ j ∈ Ico 1 b, ∑ v ∈ S, (A ^ (b - j)) v u)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib]; ring
      _ ≤ κ * (22 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have hhit := pow_le_hit_add hA S' u b (by omega) r hrS
  have hmix := (D.mix b (by omega) r u).1
  have h15 : 3 / (L : ℝ) * phi A S' u r b ≤ 15 / 1000 / m := by
    refine (mul_le_mul_of_nonneg_left hphi (by positivity)).trans ?_
    rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb3 hm0.le]
  have hfin : 2 / 5 / m ≤ 1 / 2 / m - κ * (22 / 1000) - 15 / 1000 / m := by
    have e : 1 / 2 / m - κ * (22 / 1000) - 15 / 1000 / m = (452 / 1000) / m := by
      rw [hκ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) hm0.le
  linarith

lemma lower_pair (D : Data A L z J η₁ η₂) (hK0 : ∀ c, 0 ≤ K c)
    (hKlong : ∀ c, L ≤ c.rows.card → c.rows.card ≤ 2 * L → c.rows.card ≠ 1 →
      K c = (Fintype.card ρ : ℝ) / L * (∏ x ∈ c.rows, z * A x (c.σ x)) *
        Real.exp (Tr J z A - Tr J z (res A c.rowsᶜ)))
    {S : Finset ρ} {u r : ρ} (hur : r ≠ u)
    (hQ : ∀ v ∈ ({r, u} : Finset ρ), ∀ (B : Matrix ρ ρ ℝ), (B = A ∨ B = Aᵀ) →
      ∑ j ∈ Icc 1 (2 * L), ∑ w ∈ S, (B ^ j) v w ≤ 1 / 100) :
    1 / 4000 * A u r ≤ ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
      ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K c := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hAur := D.dbl.nonneg u r
  have hL := D.L100
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set S' := ((insert u S).erase r)ᶜ with hS'
  set G := (paths S' r).filter (fun cr => L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1) with hG
  have hrS : r ∈ S' := by simp [hS']
  have huS : u ∉ S' := by simp [hS', Ne.symm hur]
  have hS'e : S' ⊆ univ.erase u := fun x hx => mem_erase.2 ⟨fun e => huS (e ▸ hx), mem_univ _⟩
  set W := Ico (4 * L / 3 + 1) (5 * L / 3 + 1) with hW
  -- mass of the good paths
  have hmass : (L : ℝ) / (810 * m) ≤ ∑ cr ∈ G, gen A u z cr S' := by
    have h1 : ∑ b ∈ W, z ^ b * ∑ cr ∈ G, term A u S' b cr ≤ ∑ cr ∈ G, gen A u z cr S' := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun cr hcr => sum_term_le_gen hA u hz0 hz1 hrS (mem_filter.1 hcr).1 W
    have hz3 : 1 / 81 ≤ z ^ (2 * L) := by
      have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (100 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      have h2 : Real.exp (-(1 / ((L : ℝ) - 1))) ≤ z := by
        have h3 := Real.add_one_le_exp (1 / ((L : ℝ) - 1))
        have h4 : 1 / z = 1 / ((L : ℝ) - 1) + 1 := by
          rw [D.z_eq]; field_simp; ring
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_eq_one_div, h4]
        exact h3
      have h5 : Real.exp (-3) ≤ z ^ (2 * L) := by
        refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h2 (2 * L))
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        have : (2 * (L : ℝ)) * (1 / ((L : ℝ) - 1)) ≤ 3 := by
          rw [mul_one_div, div_le_iff₀ hL1]
          have : (100 : ℝ) ≤ L := by exact_mod_cast hL
          linarith
        linarith
      have h6 : Real.exp 3 ≤ 81 := by
        have h7 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h7, show (81 : ℝ) = 3 ^ 4 by norm_num]
        have h8 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le h8 3).trans (by norm_num)
      refine le_trans ?_ h5
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) h6
    have hWc : (L : ℝ) ≤ 4 * (W.card : ℝ) := by
      rw [hW, Nat.card_Ico]
      exact_mod_cast (by omega : L ≤ 4 * (5 * L / 3 + 1 - (4 * L / 3 + 1)))
    have h9 : (W.card : ℝ) * (1 / 81 * (2 / 5 / m)) ≤
        ∑ b ∈ W, z ^ b * ∑ cr ∈ G, term A u S' b cr := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun b hb => ?_
      rw [hW, mem_Ico] at hb
      refine mul_le_mul (hz3.trans (pow_le_pow_of_le_one hz0 hz1.le (by omega))) ?_
        (by positivity) (pow_nonneg hz0 _)
      exact good_walks D hur hQ b hb.1 hb.2
    refine le_trans ?_ (h9.trans h1)
    have e : (W.card : ℝ) * (1 / 81 * (2 / 5 / m)) = (4 * W.card) / (810 * m) := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right hWc (by positivity)
  -- each good path is a good circuit
  have key : ∀ cr ∈ G, circOf u cr ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
        ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r) ∧
      m / (2 * L) * (z * A u r) * gen A u z cr S' ≤ K (circOf u cr) ∧
      (circOf u cr).σ.toList u = u :: cr := by
    intro cr hcr
    obtain ⟨hp, hlo, hhi⟩ := mem_filter.1 hcr
    obtain ⟨hhead, hnd, hsub⟩ := mem_paths.1 hp
    obtain ⟨rest, rfl⟩ : ∃ rest, cr = r :: rest := by
      cases cr with
      | nil => simp at hhead
      | cons a t => exact ⟨t, by simp at hhead; rw [hhead]⟩
    have hucr : u ∉ r :: rest := fun h => huS (hsub u h)
    have hndu : (u :: r :: rest).Nodup := List.nodup_cons.2 ⟨hucr, hnd⟩
    have h2 : 2 ≤ (u :: r :: rest).length := by simp
    have hlen : (u :: r :: rest).length = (r :: rest).length + 1 := rfl
    have hc : circOf u (r :: rest) = ⟨(u :: r :: rest).formPerm, (u :: r :: rest).toFinset,
        Or.inl (circ_valid hndu h2)⟩ := by rw [circOf, dif_pos ⟨hndu, h2⟩]
    have hcard : (u :: r :: rest).toFinset.card = (r :: rest).length + 1 := by
      rw [List.toFinset_card_of_nodup hndu, hlen]
    have hmemu : u :: r :: rest ∈ paths univ u := mem_paths.2 ⟨rfl, hndu, fun _ _ => mem_univ _⟩
    have hmemr : r :: rest ∈ paths (univ.erase u) r := mem_paths.2
      ⟨rfl, hnd, fun x hx => hS'e (hsub x hx)⟩
    rw [hc]
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact List.mem_toFinset.2 (by simp)
    · exact List.formPerm_apply_head u r rest hndu
    · intro v hv hvS
      rcases List.mem_cons.1 (List.mem_toFinset.1 hv) with h | h
      · exact Or.inl h
      refine Or.inr (by_contra fun hvr => ?_)
      have := hsub v h
      rw [hS', mem_compl] at this
      exact this (mem_erase.2 ⟨hvr, mem_insert_of_mem hvS⟩)
    · rw [hKlong _ (by show L ≤ _; rw [hcard]; omega) (by show _ ≤ 2 * L; rw [hcard]; omega)
        (by show _ ≠ 1; rw [hcard]; omega)]
      show _ ≤ m / L * (∏ x ∈ (u :: r :: rest).toFinset, z * A x ((u :: r :: rest).formPerm x)) *
        Real.exp (Tr J z A - Tr J z (res A (u :: r :: rest).toFinsetᶜ))
      rw [← wl_formPerm A u z _ hndu]
      have hR := (D.ratio hmemu (by rw [hlen]; omega)).2
      have hgc := gen_cons hA hz0 hz1 hmemu hmemr
      have hgf := D.gfM_bounds u
      have hgn := gen_nonneg hA u hz0 (r :: rest) (univ.erase u)
      have hmono : gen A u z (r :: rest) S' ≤ gen A u z (r :: rest) (univ.erase u) := by
        refine Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (coef_mono hA u _ hS'e t)
          (pow_nonneg hz0 _)) (summable_gen hA u hz0 hz1 hrS hp)
          (summable_gen hA u hz0 hz1 (hS'e hrS) hmemr)
      have h3 : z * A u r * gen A u z (r :: rest) S' ≤ gen A u z (u :: r :: rest) univ := by
        rw [hgc]
        refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (mul_nonneg hz0 hAur)
        exact le_mul_of_one_le_left hgn hgf.1
      have h4 := mul_le_mul_of_nonneg_left (h3.trans hR) (show (0 : ℝ) ≤ m / (2 * L) by positivity)
      rw [← mul_assoc] at h4
      refine h4.trans_eq ?_
      field_simp
    · have := Equiv.Perm.toList_formPerm_nontrivial (u :: r :: rest) h2 hndu
      simpa using this
  have hinj : Set.InjOn (circOf u) G := by
    intro a ha b hb e
    have h1 := (key a ha).2.2
    have h2 := (key b hb).2.2
    rw [e, h2] at h1
    exact (List.cons.inj h1).2.symm
  have hsum : m / (2 * L) * (z * A u r) * ∑ cr ∈ G, gen A u z cr S' ≤
      ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
        ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K c := by
    rw [mul_sum]
    refine (sum_le_sum fun cr hcr => (key cr hcr).2.1).trans ?_
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun cr hcr => (key cr hcr).1)
      fun c _ _ => hK0 c
  refine le_trans ?_ hsum
  have h1 : m / (2 * L) * (z * A u r) * (L / (810 * m)) = z * A u r / 1620 := by
    field_simp; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass
    (mul_nonneg (by positivity) (mul_nonneg hz0 hAur)))
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_right hz2 hAur
  linarith

end Fixed

end Combined.Circuits
