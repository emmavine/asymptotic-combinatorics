module

public import HamBip.Cmp.Cycle
public import LatinSeq.Comparison.Pattern

/-!
# One pattern, then the Taylor polynomial

`per_patternH`: the mean number of copies of a pattern with a cycle in the union of `m` random colours, and in a random `2 m`-regular graph.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Filter Equiv
open LatinSeq (Bip Emu regs IsPartial Pat inj IsCopy comps cherries Word pdens bsize tendsto_bsize InclusionExpansion mem_regs)
open LatinSeq.Compare (Fac Em Cyc word word_letters_le word_surj Dpairs card_Dpairs Emu_inj two_le_card)
open OneFactorizations.Sequential (Del Del_nonneg Del_le_pow sum_inv_sq)
open scoped Classical Topology

noncomputable section

variable {n t L v w m : ℕ}

/-! ## The union of `m` colours is regular -/

theorem uni_regs (Λ : Lst n t L) (S : Finset (Fin L)) : uni Λ.P S ∈ regs n (2 * S.card) := by
  have hh := Λ.h
  let g : Fin L × Fin 2 ↪ Fin n := ⟨fun q => ⟨2 * q.1.val + q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩, fun q q' h => by
    have h := congrArg Fin.val h
    have a := q.2.isLt; have b := q'.2.isLt
    simp only at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have e : uni Λ.P S = LatinSeq.colourGraphOn Λ.Φ.T ((S ×ˢ (univ : Finset (Fin 2))).map g) := by
    funext x y
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i, hi, he⟩
      have k := (Λ.ed i x y).1 he
      refine ⟨Λ.Φ.col x y, Finset.mem_map.2 ⟨(i, par (Λ.Φ.col x y)), mem_product.2 ⟨hi, mem_univ _⟩, Fin.ext ?_⟩, Λ.Φ.apply_col x y⟩
      change 2 * i.val + (Λ.Φ.col x y).val % 2 = (Λ.Φ.col x y).val
      omega
    · rintro ⟨r, hr, he⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hr
      refine ⟨q.1, (mem_product.1 hq).1, (Λ.ed _ x y).2 ?_⟩
      rw [Λ.Φ.col_iff.2 he]
      have := q.2.isLt
      change (2 * q.1.val + q.2.val) / 2 = q.1.val
      omega
  have h := LatinSeq.colourGraphOn_mem_regs Λ.Φ.partl ((S ×ˢ (univ : Finset (Fin 2))).map g)
  rw [card_map, card_product, card_univ, Fintype.card_fin, mul_comm] at h
  rw [e]; exact h

/-! ## One pattern -/

variable (H : Pat v w)

/-- The words attached to the partitions of the edges into at most `e - 2` classes, along the cycle `γ`. -/
def UwH (γ : Cyc H) : Finset Word :=
  ((range (H.card - 1)).biUnion fun ν => (univ : Finset (H → Fin ν)).image (word γ)).filter AdmW

/-- The number of these partitions. -/
def npt : ℕ := ∑ ν ∈ range (H.card - 1), Fintype.card (H → Fin ν)

/-- The mean of the main part. -/
theorem sum_mn (Λ : Lst n t L) (hn : 2 ≤ n) : ∑ f : Em v w n, mn Λ H m f = (Fintype.card (Em v w n) : ℝ) *
    (Del L m H.card * (1 - H.card * t / n) + ((Dpairs H).card * pr2 n t + 2 * cherries H * pr1 n t) / 2 * (Del L m (H.card - 1) - Del L m H.card)) := by
  have a := sum_alone Λ H (by omega)
  have b := sum_same Λ H hn
  rw [N2_eq, Rk_eq Λ.h Λ.ht] at b
  have e : ∀ f : Em v w n, mn Λ H m f = Del L m H.card - Del L m H.card * sg1 Λ H f + (Del L m (H.card - 1) - Del L m H.card) / 2 * cp Λ H f := fun f => by
    unfold mn; ring
  rw [sum_congr rfl fun f _ => e f, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum, ← mul_sum, a, b]
  unfold pr1 pr2; ring

/-- The constants. -/
def R1c (H : Pat v w) (l : ℕ) : ℝ := (1 + (H.card : ℝ) ^ 2) * (2 ^ H.card * (npt H * (4 * 4 ^ l + 1)))
def R2c (e : ℕ) : ℝ := (e + (e : ℝ) ^ 2) * ((e : ℝ) ^ 3 * 2 * 2 ^ e)

/-- Copies with few colours. -/
theorem few_le (Λ : Lst n t L) (γ : Cyc H) (hm : 2 * H.card + 4 ≤ m) (hmL : m ≤ L) :
    ∑ f : Em v w n, (if sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ H.card then (1 + (H.card : ℝ) ^ 2) * Del L m (usd Λ H f).card else 0) ≤
      (n : ℝ) ^ (comps H - 1) * ((2 * m : ℕ) : ℝ) ^ (H.card - 2) * (R1c H γ.m * (1 + ∑ W ∈ UwH H γ, XwH W Λ.P)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * m := ⟨_, rfl⟩
  rw [← hj]
  set e := H.card with he
  set χ := comps H with hχ
  set N : ℝ := (n : ℝ) with hNdef
  have : NeZero L := ⟨by omega⟩
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have jm : (j : ℝ) = 2 * m := by rw [hj]; push_cast; ring
  set SX : ℝ := ∑ W ∈ UwH H γ, XwH W Λ.P with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun W _ => XwH_nonneg _ _
  set T : ℝ := N ^ (χ - 1) * (j : ℝ) ^ (e - 2) with hT
  have hT0 : 0 ≤ T := by positivity
  set R1 : ℝ := R1c H γ.m with hR1'
  have hR1 : R1 = (1 + (e : ℝ) ^ 2) * (2 ^ e * (npt H * (4 * 4 ^ γ.m + 1))) := rfl
  have h5 : ∑ f : Em v w n, (if sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ e then (1 + (e : ℝ) ^ 2) * Del L m (usd Λ H f).card else 0) ≤ (1 + (e : ℝ) ^ 2) *
      ∑ ν ∈ range (e - 1), ((univ.filter fun f : Em v w n => sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν).card : ℝ) * ((m : ℝ) / L) ^ ν := by
    rw [mul_sum]
    have e1 : ∀ ν, (1 + (e : ℝ) ^ 2) *
        (((univ.filter fun f : Em v w n => sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν).card : ℝ) * ((m : ℝ) / L) ^ ν) =
        ∑ f : Em v w n, if sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν then (1 + (e : ℝ) ^ 2) * ((m : ℝ) / L) ^ ν else 0 := by
      intro ν
      rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    simp only [e1]
    rw [sum_comm]
    refine sum_le_sum fun f _ => ?_
    by_cases h : sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ e
    · rw [if_pos h]
      have := single_le_sum (f := fun ν => if sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν then (1 + (e : ℝ) ^ 2) * ((m : ℝ) / L) ^ ν else 0)
        (fun ν _ => by split_ifs <;> positivity) (mem_range.2 (by omega : (usd Λ H f).card < e - 1))
      refine le_trans ?_ this
      rw [if_pos ⟨h.1, rfl⟩]
      exact mul_le_mul_of_nonneg_left (Del_le_pow hmL (by omega) _ (by omega)) (by positivity)
    · rw [if_neg h]
      exact sum_nonneg fun ν _ => by split_ifs <;> positivity
  refine h5.trans ?_
  have h6 : ∀ ν ∈ range (e - 1), ((univ.filter fun f : Em v w n => sg1 Λ H f = 0 ∧ (usd Λ H f).card = ν).card : ℝ) * ((m : ℝ) / L) ^ ν ≤
      T * (2 ^ e * ((Fintype.card (H → Fin ν) : ℝ) * (4 * 4 ^ γ.m + SX))) := by
    intro ν hν
    rw [mem_range] at hν
    have h7 := card_usd_le (ν := ν) Λ γ
    rw [← hχ, ← hNdef, ← he] at h7
    have h8 : ∑ π : H → Fin ν, XwH (word γ π) Λ.P ≤ (Fintype.card (H → Fin ν) : ℝ) * (4 * 4 ^ γ.m + SX) := by
      have h9 : ∀ π ∈ (univ : Finset (H → Fin ν)), XwH (word γ π) Λ.P ≤ 4 * 4 ^ γ.m + SX := by
        intro π _
        by_cases ha : AdmW (word γ π)
        · have : XwH (word γ π) Λ.P ≤ SX := by
            refine single_le_sum (f := fun W => XwH W Λ.P) (fun W _ => XwH_nonneg _ _) ?_
            refine mem_filter.2 ⟨mem_biUnion.2 ⟨ν, mem_range.2 (by rw [← he]; omega),
              mem_image_of_mem _ (mem_univ π)⟩, ha⟩
          exact le_add_of_nonneg_of_le (by positivity) this
        · have hl := word_letters_le γ π
          obtain ⟨a, ha⟩ : ∃ a, (univ.filter fun i => (word γ π).up i = a).card + (univ.filter fun i => (word γ π).down i = a).card < 2 := by
            by_contra h
            push Not at h
            exact ha ⟨γ.hm, h⟩
          have ha1 : (univ.filter fun i => (word γ π).up i = a).card + (univ.filter fun i => (word γ π).down i = a).card = 1 := by
            have : 0 < (univ.filter fun i => (word γ π).up i = a).card + (univ.filter fun i => (word γ π).down i = a).card := by
              rcases word_surj γ π a with ⟨i, hi⟩ | ⟨i, hi⟩
              · have : 0 < (univ.filter fun i => (word γ π).up i = a).card := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
                omega
              · have : 0 < (univ.filter fun i => (word γ π).down i = a).card := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
                omega
            omega
          exact le_add_of_le_of_nonneg (XwH_le Λ (word γ π) a ha1 (by omega)) hSX0
      refine (sum_le_card_nsmul _ _ _ h9).trans ?_
      rw [nsmul_eq_mul, card_univ]
    have h10 : (L : ℝ) ^ ν * ((m : ℝ) / L) ^ ν = (m : ℝ) ^ ν := by rw [← mul_pow, mul_div_cancel₀ _ hL0.ne']
    have h11 : (m : ℝ) ^ ν ≤ (j : ℝ) ^ (e - 2) :=
      (pow_le_pow_left₀ hm0.le (by rw [jm]; linarith) ν).trans (pow_le_pow_right₀ hjr (by omega))
    refine (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
      (pow_nonneg (by positivity) ν)).trans ?_
    have e1 : (L : ℝ) ^ ν * N ^ (χ - 1) * 2 ^ e * ((Fintype.card (H → Fin ν) : ℝ) * (4 * 4 ^ γ.m + SX)) * ((m : ℝ) / L) ^ ν =
        N ^ (χ - 1) * (m : ℝ) ^ ν * (2 ^ e * ((Fintype.card (H → Fin ν) : ℝ) * (4 * 4 ^ γ.m + SX))) := by
      rw [← h10]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h6) (by positivity)).trans ?_
  rw [← mul_sum, ← mul_sum, ← sum_mul]
  have e1 : ∑ ν ∈ range (e - 1), (Fintype.card (H → Fin ν) : ℝ) = (npt H : ℝ) := by
    unfold npt; rw [Nat.cast_sum]
  rw [e1, hR1]
  have x : (4 * 4 ^ γ.m + SX : ℝ) ≤ (4 * 4 ^ γ.m + 1) * (1 + SX) := by
    have : (0 : ℝ) ≤ 4 * 4 ^ γ.m := by positivity
    nlinarith [mul_nonneg this hSX0]
  calc (1 + (e : ℝ) ^ 2) * (T * (2 ^ e * (npt H * (4 * 4 ^ γ.m + SX)))) ≤ (1 + (e : ℝ) ^ 2) * (T * (2 ^ e * (npt H * ((4 * 4 ^ γ.m + 1) * (1 + SX))))) := by gcongr
    _ = _ := by ring

/-- Copies with an edge in the single matching and a coincidence. -/
theorem dbl_le (Λ : Lst n t L) (he2 : 2 ≤ H.card) (hF : v + w + 1 ≤ H.card + comps H) (hχ1 : 1 ≤ comps H) (hm : 2 * H.card + 4 ≤ m) (hmL : m ≤ L) :
    ∑ f : Em v w n, (if sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0 then (H.card + (H.card : ℝ) ^ 2) * Del L m (H.card - 1) else 0) ≤
      (n : ℝ) ^ (comps H - 1) * ((2 * m : ℕ) : ℝ) ^ (H.card - 2) * R2c H.card := by
  have hh := Λ.h
  have ht := Λ.ht
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * m := ⟨_, rfl⟩
  rw [← hj]
  set e := H.card with he
  set χ := comps H with hχ
  set N : ℝ := (n : ℝ) with hNdef
  have : NeZero L := ⟨by omega⟩
  set p : ℝ := (j : ℝ) / n with hp
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 1 ≤ n)
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : 0 < p := div_pos hj0 hN0
  have hpN : p * N = j := div_mul_cancel₀ _ hN0.ne'
  have jm : (j : ℝ) = 2 * m := by rw [hj]; push_cast; ring
  have jN : (j : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : j ≤ n)
  have hvw : N ^ (v + w) ≤ N ^ (χ - 1) * N ^ e := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hN1 (by omega)
  set T : ℝ := N ^ (χ - 1) * (j : ℝ) ^ (e - 2) with hT
  set R2 : ℝ := R2c e with hR2'
  have hR2 : R2 = (e + (e : ℝ) ^ 2) * ((e : ℝ) ^ 3 * 2 * 2 ^ e) := rfl
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have x0 := double Λ H
  rw [← he] at x0
  generalize (univ.filter fun f : Em v w n => sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0).card = c0 at x0 ⊢
  set c2 : ℝ := (c0 : ℝ) with hc2
  have x1 : c2 * N ^ 2 ≤ (e : ℝ) ^ 3 * (2 * N ^ (v + w)) := by rw [hc2, hNdef]; exact_mod_cast x0
  have x2 : Del L m (e - 1) ≤ 2 ^ e * p ^ (e - 1) := by
    refine (Del_le_pow hmL (by omega) (e - 1) (by omega)).trans ?_
    have a1 : (m : ℝ) / L ≤ 2 * p := by
      rw [hp, jm, div_le_iff₀ hL0]
      have : (n : ℝ) ≤ 4 * L := by exact_mod_cast (by omega : n ≤ 4 * L)
      rw [← hNdef] at this
      have h4 : 2 * (2 * (m : ℝ) / N) * L = m * (4 * L / N) := by ring
      rw [h4]
      exact le_mul_of_one_le_right hm0.le ((one_le_div hN0).2 this)
    refine (pow_le_pow_left₀ (by positivity) a1 _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (pow_nonneg hp0.le _)
  have x3 : N ^ (v + w) * p ^ (e - 1) ≤ T * N ^ 2 := by
    have a1 : N ^ e * p ^ (e - 1) = N * (j : ℝ) ^ (e - 1) := by
      rw [← hpN, mul_pow]
      obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [he', Nat.add_sub_cancel]; ring
    have a2 : (j : ℝ) ^ (e - 1) = (j : ℝ) ^ (e - 2) * j := by rw [← pow_succ]; congr 1; omega
    calc N ^ (v + w) * p ^ (e - 1) ≤ N ^ (χ - 1) * N ^ e * p ^ (e - 1) := mul_le_mul_of_nonneg_right hvw (pow_nonneg hp0.le _)
      _ = N ^ (χ - 1) * (N * ((j : ℝ) ^ (e - 2) * j)) := by rw [mul_assoc, a1, a2]
      _ ≤ N ^ (χ - 1) * (N * ((j : ℝ) ^ (e - 2) * N)) := by gcongr
      _ = _ := by rw [hT]; ring
  have d0 := Del_nonneg L m (e - 1)
  refine le_of_mul_le_mul_right ?_ (pow_pos hN0 2)
  calc c2 * ((e + (e : ℝ) ^ 2) * Del L m (e - 1)) * N ^ 2 = (e + (e : ℝ) ^ 2) * ((c2 * N ^ 2) * Del L m (e - 1)) := by ring
    _ ≤ (e + (e : ℝ) ^ 2) * (((e : ℝ) ^ 3 * (2 * N ^ (v + w))) * (2 ^ e * p ^ (e - 1))) := by gcongr
    _ = (e + (e : ℝ) ^ 2) * ((e : ℝ) ^ 3 * 2 * 2 ^ e) * (N ^ (v + w) * p ^ (e - 1)) := by ring
    _ ≤ (e + (e : ℝ) ^ 2) * ((e : ℝ) ^ 3 * 2 * 2 ^ e) * (T * N ^ 2) := mul_le_mul_of_nonneg_left x3 (by positivity)
    _ = _ := by rw [hR2]; ring

set_option maxHeartbeats 1000000 in
theorem per_patternH (γ : Cyc H) (hF : v + w + 1 ≤ H.card + comps H) (inc : InclusionExpansion) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ (t L : ℕ) (Λ : Lst n t L) (m : ℕ), bsize n ≤ 2 * m → m ≤ L → ∀ c : ℝ,
        |c| * (n : ℝ) ^ comps H * ((2 * m : ℕ) : ℝ) ^ H.card ≤ C0 * n →
        |c| * |avgSubH m Λ.P (inj H) - Emu n (2 * m) (inj H)| ≤
          D * ((((2 * m : ℕ) : ℝ) ^ 2)⁻¹ * (1 + ∑ W ∈ UwH H γ, XwH W Λ.P)) := by
  obtain ⟨CI, hI⟩ := inc v w H
  have he2 := two_le_card H γ
  set e := H.card with he
  set χ := comps H with hχ
  have hχ1 : 1 ≤ χ := by
    have : Nonempty H.graph.ConnectedComponent :=
      ⟨H.graph.connectedComponentMk (Sum.inl (γ.x ⟨0, by have := γ.hm; omega⟩))⟩
    exact Nat.card_pos
  set κ : ℝ := (cherries H : ℝ) with hκ
  set k2 : ℝ := K2 e κ e with hk2
  have hk20 : 0 ≤ k2 := by rw [hk2]; unfold K2 K1; positivity
  set R1 : ℝ := R1c H γ.m with hR1
  set R2 : ℝ := R2c e with hR2
  have hR10 : 0 ≤ R1 := by rw [hR1]; unfold R1c; positivity
  have hR20 : 0 ≤ R2 := by rw [hR2]; unfold R2c; positivity
  set A : ℝ := C0 * (4 * k2 + max CI 0) with hA
  set B : ℝ := C0 * (R1 + R2) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hI, tendsto_bsize.eventually_ge_atTop (4 * e + 8), eventually_ge_atTop 12] with n hn hb hn0
  intro t L Λ m hbm hmL c hc
  have hh := Λ.h
  have ht := Λ.ht
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * m := ⟨_, rfl⟩
  rw [← hj] at hc ⊢
  have hjn : j ≤ n := by omega
  have hme : 2 * e + 4 ≤ m := by omega
  have : NeZero L := ⟨by omega⟩
  set N : ℝ := (n : ℝ) with hNdef
  set p : ℝ := (j : ℝ) / n with hp
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 1 ≤ n)
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : 0 < p := div_pos hj0 hN0
  have hpN : p * N = j := div_mul_cancel₀ _ hN0.ne'
  have hpd : pdens n j = p := rfl
  have jm : (j : ℝ) = 2 * m := by rw [hj]; push_cast; ring
  have jN : (j : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hjn
  have hιD : ((Dpairs H).card : ℝ) / 2 + κ = (e.choose 2 : ℝ) := by
    have h := card_Dpairs H
    rw [Nat.cast_choose_two, he]
    linarith
  set cnt : ℝ := (Fintype.card (Em v w n) : ℝ) with hcnt
  have hcntN : cnt ≤ N ^ (v + w) := by
    rw [hcnt, hNdef, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, pow_add]
    exact_mod_cast Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hvw : N ^ (v + w) ≤ N ^ (χ - 1) * N ^ e := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hN1 (by omega)
  set err : ℝ := ((j : ℝ) ^ 2)⁻¹ with herr
  have herr0 : 0 ≤ err := by positivity
  set val : ℝ := p ^ e * (1 - κ * (1 / j - 1 / n)) with hval
  have hpe : 0 < p ^ e := pow_pos hp0 e
  -- the main part
  have h1 : |∑ f : Em v w n, mn Λ H m f - cnt * val| ≤ cnt * (4 * k2 * err * p ^ e) := by
    rw [sum_mn H Λ (by omega), ← hcnt, ← mul_sub, abs_mul, abs_of_nonneg hcnt0]
    refine mul_le_mul_of_nonneg_left ?_ hcnt0
    have x := first_order (n := n) (t := t) (L := L) (m := m) (e := e) hn0 hh ht (by omega) hme hmL (D := (Dpairs H).card) (κ := κ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hιD
    rw [← jm, ← hk2, ← hp] at x
    refine x.trans (le_of_eq ?_)
    rw [herr, jm]; field_simp; ring
  -- the random regular graph
  have h3 : |Emu n j (inj H) - cnt * val| ≤ cnt * (max CI 0 * err * p ^ e) := by
    have e1 : cnt * val = ∑ _f : Em v w n, val := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [Emu_inj, e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e2 : cnt * (max CI 0 * err * p ^ e) = ∑ _f : Em v w n, max CI 0 * err * p ^ e := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [e2]
    refine sum_le_sum fun f _ => ?_
    have h := hn j (by omega) hjn f.1 f.2
    rw [hpd] at h
    set E := Emu n j (fun G => if IsCopy H f.1 f.2 G then 1 else 0) with hE
    have e3 : E - val = (E / p ^ e - (1 - κ * (1 / j - 1 / n))) * p ^ e := by
      rw [sub_mul, div_mul_cancel₀ _ hpe.ne', hval, mul_comm (p ^ e)]
    rw [e3, abs_mul, abs_of_pos hpe]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) hpe.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) herr0
  set SX : ℝ := ∑ W ∈ UwH H γ, XwH W Λ.P with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun W _ => XwH_nonneg _ _
  set T : ℝ := N ^ (χ - 1) * (j : ℝ) ^ (e - 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have few : ∑ f : Em v w n, (if sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ e then (1 + (e : ℝ) ^ 2) * Del L m (usd Λ H f).card else 0) ≤ T * (R1 * (1 + SX)) := by
    have := few_le H Λ γ hme hmL
    rwa [← hj] at this
  have dbl : ∑ f : Em v w n, (if sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0 then (e + (e : ℝ) ^ 2) * Del L m (e - 1) else 0) ≤ T * R2 := by
    have := dbl_le H Λ he2 hF hχ1 hme hmL
    rwa [← hj] at this
  have h4 : |avgSubH m Λ.P (inj H) - ∑ f : Em v w n, mn Λ H m f| ≤ T * ((R1 + R2) * (1 + SX)) := by
    rw [avgSubH_inj Λ H (by omega) hmL, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => wt_main Λ H (by omega) hmL f).trans ?_)
    rw [sum_add_distrib, ← he]
    refine (add_le_add few dbl).trans ?_
    have : 0 ≤ T * (R2 * SX) := by positivity
    nlinarith
  -- collect
  have h12 : |avgSubH m Λ.P (inj H) - Emu n j (inj H)| ≤ cnt * p ^ e * ((4 * k2 + max CI 0) * err) + T * ((R1 + R2) * (1 + SX)) := by
    have h13 : cnt * (4 * k2 * err * p ^ e) + cnt * (max CI 0 * err * p ^ e) = cnt * p ^ e * ((4 * k2 + max CI 0) * err) := by ring
    rw [abs_le] at h1 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]
  -- the coefficient
  have hNχ : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
  have hc'' : |c| * (N ^ (χ - 1) * (j : ℝ) ^ e) ≤ C0 := by
    rw [hNχ] at hc
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) hc) hN0
    ring
  have h16 : |c| * (cnt * p ^ e) ≤ C0 := by
    have h19 : cnt * p ^ e ≤ N ^ (χ - 1) * (j : ℝ) ^ e := by
      refine (mul_le_mul_of_nonneg_right (hcntN.trans hvw) (pow_nonneg hp0.le e)).trans_eq ?_
      rw [← hpN, mul_pow]; ring
    exact (mul_le_mul_of_nonneg_left h19 (abs_nonneg c)).trans hc''
  have h20 : |c| * T ≤ C0 * err := by
    have e2 : (j : ℝ) ^ (e - 2) = (j : ℝ) ^ e * ((j : ℝ) ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel he2]
    rw [hT, e2, ← mul_assoc (N ^ (χ - 1)), ← mul_assoc |c|]
    exact mul_le_mul_of_nonneg_right hc'' (by positivity)
  refine (mul_le_mul_of_nonneg_left h12 (abs_nonneg c)).trans ?_
  have h21 : |c| * (cnt * p ^ e * ((4 * k2 + max CI 0) * err)) ≤ A * err := by
    have := mul_le_mul_of_nonneg_right h16 (show 0 ≤ (4 * k2 + max CI 0) * err by positivity)
    rw [hA]
    linarith
  have h22 : |c| * (T * ((R1 + R2) * (1 + SX))) ≤ B * (err * (1 + SX)) := by
    have := mul_le_mul_of_nonneg_right h20 (show 0 ≤ (R1 + R2) * (1 + SX) by positivity)
    rw [hB]
    linarith
  rw [mul_add]
  refine (add_le_add h21 h22).trans ?_
  have h25 := mul_nonneg hA0 (mul_nonneg herr0 hSX0)
  nlinarith

/-! ## All the patterns, summed over the degrees -/

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorComparisonH : Prop :=
  ∀ d : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ W ∈ U, AdmW W) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (t L : ℕ) (Λ : Lst n t L),
      ∑ m ∈ Ioc (bh n) L, (avgSubH m Λ.P (TaylorH d n (2 * m)) - Emu n (2 * m) (TaylorH d n (2 * m))) ≤
        ε + C / bsize n * ∑ W ∈ U, XwH W Λ.P

theorem taylorComparisonH (inc : InclusionExpansion) (tpl : TemplatesH) : TaylorComparisonH := by
  intro d
  obtain ⟨K, v, w, H, hcyc, hF, C0, hC⟩ := tpl d
  have γ : ∀ i, Cyc (H i) := fun i => by
    have h := hcyc i
    have hx := h.choose_spec
    have hx1 := hx.2.choose_spec
    have hx2 := hx1.choose_spec
    exact ⟨h.choose, hx.1, hx.2.choose, hx1.choose, fun t => (hx2 t).1, fun t => (hx2 t).2⟩
  have hpg := fun i => per_patternH (H i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => UwH (H i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro W hW
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hW
    exact (mem_filter.1 hi).2
  intro ε hε
  have hsmall : Tendsto (fun n => C / (bsize n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).const_div_atTop _
  filter_upwards [hC, eventually_all.2 hD, hsmall.eventually_le_const hε,
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hn hDn hsm hb hn0
  intro t L Λ
  have hh := Λ.h
  set X : ℝ := ∑ W ∈ U, XwH W Λ.P with hX
  have hX0 : 0 ≤ X := sum_nonneg fun W _ => XwH_nonneg _ _
  have b2 : bsize n + 2 ≤ 2 * bh n := by unfold bh; omega
  have hstep : ∀ m ∈ Ioc (bh n) L, avgSubH m Λ.P (TaylorH d n (2 * m)) - Emu n (2 * m) (TaylorH d n (2 * m)) ≤
      C * ((((2 * m : ℕ) : ℝ) ^ 2)⁻¹ * (1 + X)) := by
    intro m hm
    rw [mem_Ioc] at hm
    have hjn : 2 * m ≤ n := by omega
    obtain ⟨κ, c, hc, hP⟩ := hn (2 * m) (by omega) hjn
    have hcard : (0 : ℝ) < (powersetCard m (univ : Finset (Fin L))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hm.2
    have hR : (0 : ℝ) < (regs n (2 * m)).card := by exact_mod_cast card_pos.2 (LatinSeq.regs_nonempty hjn)
    have h1 : avgSubH m Λ.P (TaylorH d n (2 * m)) = κ + ∑ i, c i * avgSubH m Λ.P (inj (H i)) := by
      have h : ∀ S ∈ powersetCard m (univ : Finset (Fin L)),
          TaylorH d n (2 * m) (uni Λ.P S) = κ + ∑ i, c i * inj (H i) (uni Λ.P S) := by
        intro S hS
        have hm := uni_regs Λ S
        rw [(mem_powersetCard.1 hS).2] at hm
        exact hP _ hm
      unfold avgSubH
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu n (2 * m) (TaylorH d n (2 * m)) = κ + ∑ i, c i * Emu n (2 * m) (inj (H i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * (n : ℝ) ^ comps (H i) * ((2 * m : ℕ) : ℝ) ^ (H i).card ≤ max C0 0 * n :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have h3 := hDn i t L Λ m (by omega) hm.2 (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun W _ _ => XwH_nonneg _ _
    exact subset_biUnion_of_mem (fun i => UwH (H i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, ← sum_mul]
  have b0 : (0 : ℝ) < bsize n := by exact_mod_cast hb
  have h4 : ∑ m ∈ Ioc (bh n) L, (((2 * m : ℕ) : ℝ) ^ 2)⁻¹ ≤ (bsize n : ℝ)⁻¹ := by
    by_cases hbd : bh n ≤ L
    · have x := sum_inv_sq (b := bh n) (d := L) (by omega) hbd
      have y : ∑ m ∈ Ioc (bh n) L, (((2 * m : ℕ) : ℝ) ^ 2)⁻¹ ≤ ∑ m ∈ Ioc (bh n) L, ((m : ℝ) ^ 2)⁻¹ * (1 / 4) := by
        refine sum_le_sum fun m _ => le_of_eq ?_
        push_cast; rw [mul_pow, mul_inv]; norm_num; ring
      refine y.trans ?_
      rw [← sum_mul]
      have b1 : (bsize n : ℝ) ≤ 2 * bh n := by exact_mod_cast (by omega : bsize n ≤ 2 * bh n)
      have b3 : (0 : ℝ) < bh n := by linarith
      calc (∑ m ∈ Ioc (bh n) L, ((m : ℝ) ^ 2)⁻¹) * (1 / 4) ≤ (bh n : ℝ)⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_right x (by norm_num)
        _ ≤ (bh n : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (2 * (bh n : ℝ))⁻¹ := by rw [mul_inv]; ring
        _ ≤ _ := inv_anti₀ b0 b1
    · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) hC0
  refine h7.trans ?_
  have e1 : C * ((bsize n : ℝ)⁻¹ * (1 + X)) = C / (bsize n : ℝ) + C / bsize n * X := by ring
  rw [e1]
  exact add_le_add hsm le_rfl

end

end HamBip.Cmp
