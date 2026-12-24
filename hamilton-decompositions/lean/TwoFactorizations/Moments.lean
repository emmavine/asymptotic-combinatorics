module

public import TwoFactorizations.Regular

/-!
# Centred moments of uniform regular graphs, odd number of vertices

`|E ∏_{e ∈ H} (1_e - p)| ≤ C p^|H| j^(-⌈|H|/2⌉)` for the uniform `j`-regular graph on `2n + 1` vertices, `j` even.
Adapted from `CentredMoments/Bound.lean` of the library `OneFactorizations` (there: `2n` vertices). In this file `j` is the
degree. The density `p = 1/2`, impossible on `2n` vertices, is allowed here; the proof only uses `2p ≤ 1`.
-/

@[expose] public section

namespace TwoFactorizations.Moments

open Finset Filter Equiv Asymptotics OneFactorizations OneFactorizations.Inclusion
open OneFactorizations.CentredMoments hiding Stage big_of pr_half stage_zero level_of step sparse_step dense_end dense_step stage_succ stage moment_count
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

def Stage (h : ℕ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → j ≤ n → Even j → Bd (2 * n + 1) j K C h

lemma big_of {n j M : ℕ} (hn : 4 * M + 4 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ n) (hM : 1 ≤ M) :
    Big (2 * n + 1) j M :=
  ⟨hj1, by omega, by omega, hM⟩

lemma pr_half {n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) : pr (2 * n + 1) j ≤ 1 / 2 := by
  have h : (2 * j + 1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * n + 1)
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  rw [pr, div_le_iff₀ (by linarith)]
  linarith

lemma stage_zero : Stage 0 := by
  intro K
  refine ⟨65 ^ K, 4 * (2 * K + 4) + 4, by positivity, fun n j hn hj1 hj hje H hH hK => ?_⟩
  have hB : Big (2 * n + 1) j (2 * K + 4) := big_of hn hj1 hj (by omega)
  have hp := hB.p_pos
  rw [Nat.min_zero, pow_zero, mul_one]
  have h1 := abs_le_sum hB H hH (by omega)
  have h2 : |Mo j H| ≤ ∑ G ∈ regs (2 * n + 1) j, |∏ e ∈ H, cen j G e| := by
    unfold Mo S
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun G _ => by rw [F_nil])
  refine h2.trans (h1.trans ?_)
  rw [mul_pow, mul_comm (65 ^ H.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hK) (pow_nonneg hp.le _)) (Nat.cast_nonneg _)

lemma level_of {n j K h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hj : j ≤ n)
    (hBd : Bd (2 * n + 1) j K C h) :
    Level (2 * n + 1) j K (fun k => C * ((j : ℝ)⁻¹) ^ min ((k + 1) / 2) h) := by
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hs1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
  refine ⟨hj1, by omega, pr_half hj1 hj, fun k => by positivity, fun a b hab => ?_, hBd⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 ?_) hC
  exact min_le_min_right _ (Nat.div_le_div_right (by omega))

/-- The recursion, with the bounds of level `h` inserted. -/
lemma step {n j K h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hj : j ≤ n)
    (hBd : Bd (2 * n + 1) j K C h) (hn : 4 * K + 8 ≤ n)
    {V : Finset (Fin (2 * n + 1))} (hV : V.card ≤ 2 * K) {G : Finset (Sym2 (Fin (2 * n + 1)))}
    (hG : Good V G) {u v a b : Fin (2 * n + 1)} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hE : s(u, v) ∉ G) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b)
    (hK : G.card + 3 ≤ K) (hbig : 2 * h ≤ G.card) :
    |Mo j (insert s(u, v) G)| ≤
      2 * |Mo j (insert s(u, a) (insert s(a, b) (insert s(b, v) G)))| / pr (2 * n + 1) j +
        200 * (2 * (K : ℝ) + 1) ^ 2 * C * pr (2 * n + 1) j ^ (G.card + 1) *
          ((j : ℝ)⁻¹) ^ (h + 1) * (regs (2 * n + 1) j).card := by
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hs1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
  have L := level_of hC hj1 hj hBd
  have hp := L.p_pos
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  have T1 : s * (C * s ^ min ((G.card - 1 + 1) / 2) h) ≤ C * s ^ (h + 1) := by
    have e : min ((G.card - 1 + 1) / 2) h = h := by omega
    rw [e, pow_succ]
    exact le_of_eq (by ring)
  have T2 : s ^ 2 * (C * s ^ min ((G.card - 2 + 1) / 2) h) ≤ C * s ^ (h + 1) := by
    have e : h + 1 ≤ 2 + min ((G.card - 2 + 1) / 2) h := by omega
    rw [mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 e) hC
  have key := recursion L (V := V) (by omega) hG hu hv huv hE ha hb hab hK
    (T := C * s ^ (h + 1)) (mul_nonneg hC (pow_nonneg hs _)) T1 T2
  refine key.trans (add_le_add le_rfl ?_)
  have hw : (V.card : ℝ) ≤ 2 * K := by exact_mod_cast hV
  have h1 : 200 * ((V.card : ℝ) + 1) ^ 2 ≤ 200 * (2 * (K : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
  have h2 : 0 ≤ pr (2 * n + 1) j ^ (G.card + 1) * (C * s ^ (h + 1)) * (regs (2 * n + 1) j).card := by
    have := hp.le
    positivity
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h1 h2).trans_eq (by ring))

/-! ## Sparse degrees -/

lemma sparse_step {n j K h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hj : j ≤ n)
    (hBd : Bd (2 * n + 1) j K C h) (hn : 4 * K + 8 ≤ n)
    (sp : ((2 * n + 1 : ℕ) : ℝ) * pr (2 * n + 1) j ^ 5 ≤ 1)
    (H : Finset (Sym2 (Fin (2 * n + 1)))) (hH : NonLoop H) (hbig : h + 1 ≤ (H.card + 1) / 2)
    (hK : H.card + 12 ≤ K) :
    |Mo j H| ≤ pr (2 * n + 1) j ^ H.card *
      ((5 * (200 * (2 * (K : ℝ) + 1) ^ 2) + 32) * C * ((j : ℝ)⁻¹) ^ (h + 1)) *
        (regs (2 * n + 1) j).card := by
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  set p := pr (2 * n + 1) j with hpdef
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set R : ℝ := ((regs (2 * n + 1) j).card : ℝ) with hR
  set c0 : ℝ := 200 * (2 * (K : ℝ) + 1) ^ 2 with hc0
  have hR0 : 0 ≤ R := by positivity
  have hc00 : 0 ≤ c0 := by positivity
  have hp : 0 < p := (level_of hC hj1 hj hBd).p_pos
  have hp2 : 2 * p ≤ 1 := by
    have := pr_half hj1 hj
    rw [← hpdef] at this; linarith
  have iter : ∀ k : ℕ, k ≤ 5 → ∀ H : Finset (Sym2 (Fin (2 * n + 1))), NonLoop H →
      h + 1 ≤ (H.card + 1) / 2 → H.card + 2 * k + 2 ≤ K →
      |Mo j H| ≤ p ^ H.card * (k * (c0 * C * s ^ (h + 1)) + (2 * p) ^ k * (C * s ^ h)) * R := by
    intro k
    induction k with
    | zero =>
      intro _ H hH hbig hK
      have := hBd H hH (by omega)
      rw [show min ((H.card + 1) / 2) h = h by omega] at this
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
      exact this
    | succ k ih =>
      intro hk H hH hbig hK
      have hne : H.Nonempty := card_pos.1 (by omega)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.inductionOn with
      | hf u v =>
        have good := good_verts hH
        have huv : u ≠ v := by simpa using hH _ he
        have hu : u ∈ verts H := (good _ he).2 u (Sym2.mem_mk_left _ _)
        have hv : v ∈ verts H := (good _ he).2 v (Sym2.mem_mk_right _ _)
        have hVc : (verts H).card ≤ 2 * K := (card_verts H).trans (by omega)
        obtain ⟨a, b, hab, ha, hb⟩ := exists_two (V := verts H) (by omega)
        have hcard := card_erase_add_one he
        set G := H.erase s(u, v) with hG
        have hGgood : Good (verts H) G := fun x hx => good x (mem_of_mem_erase hx)
        have hins : insert s(u, v) G = H := insert_erase he
        have key := step (j := j) hC hj1 hj hBd hn hVc hGgood hu hv huv (notMem_erase _ _) ha hb
          hab (by omega) (by omega)
        rw [hins, ← hpdef, ← hsdef, ← hR, ← hc0, hcard] at key
        set H' := insert s(u, a) (insert s(a, b) (insert s(b, v) G)) with hH'
        have P : PathData (verts H) G u v [a, b] :=
          ⟨hGgood, hu, hv, huv, notMem_erase _ _, by simp [hab], by simp [ha, hb]⟩
        have eH : H' = G ∪ pe u v [a, b] := by
          rw [hH']
          simp [pe, union_insert]
        obtain ⟨nl, cd⟩ := P.facts
        rw [← eH] at nl cd
        have cd' : H'.card = H.card + 2 := by
          rw [cd]; simp only [List.length_cons, List.length_nil]; omega
        have i := ih (by omega) H' nl (by omega) (by omega)
        rw [cd'] at i
        have i' : 2 * |Mo j H'| / p ≤
            p ^ H.card * (2 * p * (k * (c0 * C * s ^ (h + 1))) +
              (2 * p) ^ (k + 1) * (C * s ^ h)) * R := by
          rw [div_le_iff₀ hp]
          refine (mul_le_mul_of_nonneg_left i zero_le_two).trans_eq ?_
          rw [pow_add p H.card 2, pow_succ (2 * p) k]; ring
        refine key.trans ((add_le_add i' le_rfl).trans ?_)
        have mono : 2 * p * (k * (c0 * C * s ^ (h + 1))) ≤ k * (c0 * C * s ^ (h + 1)) :=
          mul_le_of_le_one_left (by positivity) hp2
        have e : c0 * C * p ^ H.card * s ^ (h + 1) * R = p ^ H.card * (c0 * C * s ^ (h + 1)) * R :=
          by ring
        rw [e, ← add_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) hR0
        push_cast
        linarith
  have five := iter 5 le_rfl H hH hbig (by omega)
  have small : (2 * p) ^ 5 ≤ 32 * s := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hjN : (j : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * n + 1)
    have : p ^ 5 ≤ s := by
      rw [hsdef, ← one_div, le_div_iff₀ hj0, mul_comm]
      exact (mul_le_mul_of_nonneg_right hjN (pow_nonneg hp.le _)).trans sp
    rw [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  refine five.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg hp.le _)) hR0)
  have := mul_le_mul_of_nonneg_right small (show 0 ≤ C * s ^ h by positivity)
  have e : 32 * s * (C * s ^ h) = 32 * C * s ^ (h + 1) := by rw [pow_succ]; ring
  push_cast
  linarith

/-! ## Dense degrees: closing a long path with the norm -/

set_option maxHeartbeats 2000000 in
lemma dense_end {N n j h K : ℕ} (hNdef : N = 2 * n + 1) (hj1 : 1 ≤ j) (hj : j ≤ n) (hje : Even j) (hK : 1 ≤ K)
    (hn : 4 * (2 * K + 4) + 4 * plen h + 16 ≤ n)
    (ht16 : (16 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 3)
    (small : (N : ℝ) ^ (9 * N) *
      Real.exp (-(((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 6 / 1024)) *
        (N : ℝ) ^ (K + plen h + h + 2) ≤ 1)
    (dn : 1 < (N : ℝ) * pr N j ^ 5)
    {V0 : Finset (Fin N)} {G0 : Finset (Sym2 (Fin N))} {u v : Fin N}
    {l : List (Fin N)} (P : PathData V0 G0 u v l) (hl : l.length = plen h)
    (hV0 : V0.card ≤ 2 * K) (hG0 : G0.card ≤ K) :
    |Mo j (G0 ∪ pe u v l)| ≤ pr N j ^ (G0.card + plen h + 1) *
      ((65 ^ K * (4 * (plen h : ℝ)) ^ plen h + 1) * ((j : ℝ)⁻¹) ^ (h + 1)) *
        (regs N j).card := by
  have hB : Big N j (2 * K + 4) := hNdef ▸ big_of (n := n) (by omega) hj1 hj (by omega)
  have hp := hB.p_pos
  set p := pr N j with hpdef
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set R : ℝ := ((regs N j).card : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set m := plen h with hm
  have hmv : m = 6 * h + 10 := hm
  have hm0 : 0 < m := by omega
  set g := G0.card with hg
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  -- the classes of new vertices
  set t := (N - V0.card) / m with ht
  have htm : m * t ≤ N - V0.card := Nat.mul_div_le _ _
  have htlow : N ≤ 2 * m * t := by
    have h1 := Nat.div_add_mod (N - V0.card) m
    have h2 := Nat.mod_lt (N - V0.card) hm0
    rw [← ht] at h1
    have : 2 * m * t = 2 * (m * t) := by ring
    omega
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at htlow; omega
    · exact h0
  obtain ⟨gm, ginj, gout⟩ : ∃ gm : Fin m × Fin t → Fin N, gm.Injective ∧ ∀ x, gm x ∉ V0 := by
    have c : Fintype.card (Fin m × Fin t) ≤ Fintype.card {x : Fin N // x ∉ V0} := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_coe]
      exact htm
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
    exact ⟨fun x => (f x).1, Subtype.val_injective.comp f.injective, fun x => (f x).2⟩
  -- all choices have the same moment
  set lk : (Fin m → Fin t) → List (Fin N) := fun κ => List.ofFn fun i => gm (i, κ i) with hlk
  have Pk : ∀ κ, PathData V0 G0 u v (lk κ) := by
    intro κ
    refine ⟨P.good, P.hu, P.hv, P.huv, P.hE, ?_, ?_⟩
    · exact List.nodup_ofFn.2 fun a b e => (Prod.ext_iff.1 (ginj e)).1
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact gout _
  have same : ∀ κ, Mo j (G0 ∪ pe u v (lk κ)) = Mo j (G0 ∪ pe u v l) := by
    intro κ
    have get_inj : Function.Injective fun i : Fin m => l[(i : ℕ)]'(by omega) := by
      intro a b e
      exact Fin.ext ((P.nodup.getElem_inj_iff).1 e)
    obtain ⟨σ, hσ, hi⟩ := exists_perm V0 (fun i : Fin m => l[(i : ℕ)]'(by omega))
      (fun i => gm (i, κ i)) get_inj (fun a b e => (Prod.ext_iff.1 (ginj e)).1)
      (fun i => P.out _ (List.getElem_mem _)) (fun i => gout _)
    have eG : G0.image (Sym2.map σ) = G0 := by
      refine (image_congr fun e he => ?_).trans image_id
      refine (Sym2.map_congr (g := id) fun x hx => ?_).trans (by simp)
      exact hσ x ((P.good e he).2 x hx)
    have el : l.map σ = lk κ := by
      refine List.ext_getElem (by rw [List.length_map, hl, hlk, List.length_ofFn]) fun i h1 h2 => ?_
      have hi' : i < m := by rw [List.length_map, hl] at h1; exact h1
      simp only [hlk, List.getElem_map, List.getElem_ofFn]
      exact hi ⟨i, hi'⟩
    rw [← Mo_image (j := j) σ (G0 ∪ pe u v l), image_union, eG, pe_image, hσ u P.hu, hσ v P.hv,
      el]
  -- the sum over all choices is a matrix product
  have expand : ∑ κ : Fin m → Fin t, Mo j (G0 ∪ pe u v (lk κ)) =
      ∑ G ∈ regs N j, (∏ e ∈ G0, cen j G e) *
        iter (fun x y => cen j G s(x, y)) v t m (fun i k => gm (i, k)) u := by
    unfold Mo S
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [← sum_chain, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [F_nil, prod_union (Pk κ).disj, prod_pe (Pk κ).full]
  have total : ((t : ℝ) ^ m) * Mo j (G0 ∪ pe u v l) =
      ∑ G ∈ regs N j, (∏ e ∈ G0, cen j G e) *
        iter (fun x y => cen j G s(x, y)) v t m (fun i k => gm (i, k)) u := by
    rw [← expand, sum_congr rfl fun κ _ => same κ, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  -- good and bad graphs
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have x5 : x ^ 5 = N := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  set t0 : ℝ := x ^ 3 with ht0def
  have ht00 : 0 ≤ t0 := pow_nonneg hx0.le _
  set bad := (regs N j).filter fun G => ¬Nice p t0 G.edgeFinset with hbad
  have entry : ∀ (G : SimpleGraph (Fin N)) (e), |cen j G e| ≤ 1 := by
    intro G e
    have h1 := ind_nonneg G e
    have h2 := ind_le_one G e
    have h3 := hB.p_le_one
    rw [← hpdef] at h3
    unfold cen
    rw [abs_le, ← hpdef]
    constructor <;> linarith [hp]
  have bound : ∀ G ∈ regs N j,
      |(∏ e ∈ G0, cen j G e) *
          iter (fun x y => cen j G s(x, y)) v t m (fun i k => gm (i, k)) u| ≤
        |∏ e ∈ G0, cen j G e| * t0 ^ (m + 1) +
          (if ¬Nice p t0 G.edgeFinset then (t : ℝ) ^ m else 0) := by
    intro G _
    rw [abs_mul]
    by_cases hG : Nice p t0 G.edgeFinset
    · rw [if_neg (not_not.2 hG), add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hBn : ∀ w : Fin N → ℝ, ∑ a, (∑ b, cen j G s(a, b) * w b) ^ 2 ≤
          t0 ^ 2 * ∑ b, w b ^ 2 := by
        intro w
        have e : ∀ a b : Fin N, cen j G s(a, b) =
            (if s(a, b) ∈ G.edgeFinset then 1 else 0) - p := by
          intro a b
          simp only [cen, ind, SimpleGraph.mem_edgeFinset, ← hpdef]
        simp only [e]
        exact hG w
      have nm := iter_norm (fun a b => cen j G s(a, b)) v t t0 hBn m (fun i k => gm (i, k))
        (fun i a b e => (Prod.ext_iff.1 (ginj e)).2)
      have one := (single_le_sum (fun z _ => sq_nonneg _) (mem_univ u)).trans nm
      rw [← pow_mul, mul_comm 2, pow_mul] at one
      exact abs_le_of_sq_le_sq one (pow_nonneg ht00 _)
    · rw [if_pos hG]
      have c1 : |∏ e ∈ G0, cen j G e| ≤ 1 := by
        rw [abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun e _ => entry G e
      have c2 : |iter (fun x y => cen j G s(x, y)) v t m (fun i k => gm (i, k)) u| ≤
          (t : ℝ) ^ m := by
        rw [← sum_chain]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have ch : ∀ (w : List (Fin N)) (z), |chain (fun x y => cen j G s(x, y)) v z w| ≤ 1 := by
          intro w
          induction w with
          | nil => intro z; exact entry _ _
          | cons y ys ih =>
            intro z
            rw [chain, abs_mul]
            exact mul_le_one₀ (entry _ _) (abs_nonneg _) (ih y)
        refine (sum_le_card_nsmul _ _ (1 : ℝ) fun κ _ => ch _ _).trans_eq ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_pow]
      have := mul_le_mul c1 c2 (abs_nonneg _) zero_le_one
      rw [one_mul] at this
      exact this.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg ht00 _)))
  have sumb : (t : ℝ) ^ m * |Mo j (G0 ∪ pe u v l)| ≤
      (65 * p) ^ g * R * t0 ^ (m + 1) + (bad.card : ℝ) * (t : ℝ) ^ m := by
    have a : (t : ℝ) ^ m * |Mo j (G0 ∪ pe u v l)| = |(t : ℝ) ^ m * Mo j (G0 ∪ pe u v l)| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) m)]
    rw [a, total]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans ?_)
    rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht00 _)) le_rfl
    exact abs_le_sum hB G0 (fun e he => (P.good e he).1) (by omega)
  -- the bad graphs
  have badle : (bad.card : ℝ) ≤ p ^ (g + m + 1) * s ^ (h + 1) * R := by
    have nt := norm_tail (N := N) (j := j) (by omega) hj1 (by omega)
      (hje.mul_left N) (t := t0) ht16
    have e6 : t0 ^ 2 = x ^ 6 := by rw [ht0def, ← pow_mul]
    have pe' : (j : ℝ) / ((N : ℝ) - 1) = p := rfl
    rw [pe', e6] at nt
    refine nt.trans (mul_le_mul_of_nonneg_right ?_ hR0)
    have pinv : (N : ℝ)⁻¹ ≤ p := by
      have hN2 : (0 : ℝ) < (N : ℝ) - 1 := hB.d_pos
      rw [hpdef, pr, inv_eq_one_div, div_le_div_iff₀ hN0 hN2]
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      nlinarith
    have sinv : (N : ℝ)⁻¹ ≤ s := by
      rw [hsdef]
      exact inv_anti₀ hj0 (by exact_mod_cast (by omega : j ≤ N))
    have low : ((N : ℝ)⁻¹) ^ (g + m + 1 + (h + 1)) ≤ p ^ (g + m + 1) * s ^ (h + 1) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) pinv _)
        (pow_le_pow_left₀ (by positivity) sinv _) (by positivity) (by positivity)
    refine le_trans ?_ low
    rw [inv_pow, inv_eq_one_div, le_div_iff₀ (pow_pos hN0 _)]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega))
      (by positivity)) small
  -- the main term
  have main : (65 * p) ^ g * R * t0 ^ (m + 1) ≤
      (t : ℝ) ^ m * (p ^ (g + m + 1) * (65 ^ K * (4 * (m : ℝ)) ^ m * s ^ (h + 1)) * R) := by
    have px : x⁻¹ ≤ p := by
      have a : x⁻¹ ^ 5 < p ^ 5 := by
        rw [inv_pow, x5, inv_eq_one_div, div_lt_iff₀ hN0, mul_comm]
        exact dn
      exact (lt_of_pow_lt_pow_left₀ 5 hp.le a).le
    have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
    have jx : x ^ 4 ≤ 2 * j := by
      have h1 : (j : ℝ) = p * ((N : ℝ) - 1) := by
        have := hB.d_pos
        rw [hpdef, pr]; field_simp
      have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        linarith
      have h3 : x⁻¹ * ((N : ℝ) / 2) ≤ j := by
        rw [h1]; exact mul_le_mul px h2 (by positivity) hp.le
      have h4 : x⁻¹ * ((N : ℝ) / 2) = x ^ 4 / 2 := by
        rw [← x5]; field_simp
      linarith
    -- `t0 ≤ (4 m / x) p t`
    have ratio : t0 ≤ 4 * m * x⁻¹ * (p * t) := by
      have h1 : (j : ℝ) ≤ p * N := by
        have := hB.d_pos
        have e : (j : ℝ) = p * ((N : ℝ) - 1) := by rw [hpdef, pr]; field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      have h2 : (N : ℝ) ≤ 2 * m * t := by exact_mod_cast htlow
      have h3 : x ^ 4 ≤ 4 * m * (p * t) := by
        have := h1.trans (mul_le_mul_of_nonneg_left h2 hp.le)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hx0.le)
      have e : x⁻¹ * x ^ 4 = t0 := by rw [ht0def]; field_simp
      rw [e] at h4
      exact h4.trans_eq (by ring)
    have tp : t0 ≤ p * x ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right px (pow_nonneg hx0.le 4)
      have e : x⁻¹ * x ^ 4 = t0 := by rw [ht0def]; field_simp
      rwa [e] at h1
    have power : t0 ^ (m + 1) ≤
        (t : ℝ) ^ m * p ^ (m + 1) * ((4 * m) ^ m * s ^ (h + 1)) := by
      have h1 := mul_le_mul (pow_le_pow_left₀ ht00 ratio m) tp ht00 (by positivity)
      rw [← pow_succ] at h1
      refine h1.trans ?_
      have e : (4 * (m : ℝ) * x⁻¹ * (p * t)) ^ m * (p * x ^ 4) =
          (t : ℝ) ^ m * p ^ (m + 1) * ((4 * m) ^ m * (x⁻¹ ^ m * x ^ 4)) := by
        rw [mul_pow, mul_pow (4 * (m : ℝ)), mul_pow p, pow_succ p]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      have em : m = (6 * h + 6) + 4 := by omega
      have c : x⁻¹ ^ m * x ^ 4 = x⁻¹ ^ (6 * h + 6) := by
        rw [em, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow, mul_one]
      rw [c]
      have ix1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      refine (pow_le_pow_of_le_one (inv_nonneg.2 hx0.le) ix1
        (show 5 * (h + 1) ≤ 6 * h + 6 by omega)).trans ?_
      rw [pow_mul]
      refine pow_le_pow_left₀ (pow_nonneg (inv_nonneg.2 hx0.le) _) ?_ _
      rw [inv_pow, x5, hsdef]
      exact inv_anti₀ hj0 (by exact_mod_cast (by omega : j ≤ N))
    have c65 : (65 * p) ^ g ≤ 65 ^ K * p ^ g := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hG0) (pow_nonneg hp.le _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right c65 hR0) power (pow_nonneg ht00 _)
      (by positivity)).trans_eq ?_
    rw [show g + m + 1 = g + (m + 1) by ring, pow_add p g]; ring
  have htm0 : (0 : ℝ) < (t : ℝ) ^ m := pow_pos (by exact_mod_cast ht0) _
  refine le_of_mul_le_mul_left (sumb.trans ?_) htm0
  have := add_le_add main (mul_le_mul_of_nonneg_right badle htm0.le)
  refine this.trans_eq ?_
  ring

set_option maxHeartbeats 2000000 in
lemma dense_step {n j K h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hj : j ≤ n) (hje : Even j)
    (hBd : Bd (2 * n + 1) j K C h) (hn : 4 * K + 8 ≤ n) (M : ℕ) (hM : 1 ≤ M)
    (hMK : M + 2 * plen h + 4 ≤ K)
    (hn' : 4 * (2 * M + 4) + 4 * plen h + 16 ≤ n)
    (ht16 : (16 : ℝ) ≤ (((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)) ^ 3)
    (small : ((2 * n + 1 : ℕ) : ℝ) ^ (9 * (2 * n + 1)) *
      Real.exp (-((((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)) ^ 6 / 1024)) *
        ((2 * n + 1 : ℕ) : ℝ) ^ (M + plen h + h + 2) ≤ 1)
    (dn : 1 < ((2 * n + 1 : ℕ) : ℝ) * pr (2 * n + 1) j ^ 5)
    (H : Finset (Sym2 (Fin (2 * n + 1)))) (hH : NonLoop H) (hbig : h + 1 ≤ (H.card + 1) / 2)
    (hHM : H.card ≤ M) :
    |Mo j H| ≤ pr (2 * n + 1) j ^ H.card *
      (((3 * h + 5 : ℕ) * (200 * (2 * (K : ℝ) + 1) ^ 2 * C) +
          (65 ^ M * (4 * (plen h : ℝ)) ^ plen h + 1)) * ((j : ℝ)⁻¹) ^ (h + 1)) *
        (regs (2 * n + 1) j).card := by
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  set p := pr (2 * n + 1) j with hpdef
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set R : ℝ := ((regs (2 * n + 1) j).card : ℝ) with hR
  set c0 : ℝ := 200 * (2 * (K : ℝ) + 1) ^ 2 * C with hc0
  set E0 : ℝ := 65 ^ M * (4 * (plen h : ℝ)) ^ plen h + 1 with hE0
  set k0 := 3 * h + 5 with hk0
  have hR0 : 0 ≤ R := by positivity
  have hc00 : 0 ≤ c0 := by positivity
  have hE00 : 0 ≤ E0 := by positivity
  have hp : 0 < p := (level_of hC hj1 hj hBd).p_pos
  have hp2 : 2 * p ≤ 1 := by
    have := pr_half hj1 hj
    rw [← hpdef] at this; linarith
  obtain ⟨e, he⟩ : H.Nonempty := card_pos.1 (by omega)
  induction e using Sym2.inductionOn with
  | hf u v =>
    have good := good_verts hH
    have huv : u ≠ v := by simpa using hH _ he
    have hu : u ∈ verts H := (good _ he).2 u (Sym2.mem_mk_left _ _)
    have hv : v ∈ verts H := (good _ he).2 v (Sym2.mem_mk_right _ _)
    have hV0 : (verts H).card ≤ 2 * M := (card_verts H).trans (by omega)
    have hcard := card_erase_add_one he
    set G0 := H.erase s(u, v) with hG0
    set V0 := verts H with hV0def
    set g := G0.card with hg
    have hGgood : Good V0 G0 := fun x hx => good x (mem_of_mem_erase hx)
    have chainb : ∀ i : ℕ, i ≤ k0 → ∀ l : List (Fin (2 * n + 1)), PathData V0 G0 u v l →
        l.length + 2 * i = plen h →
        |Mo j (G0 ∪ pe u v l)| ≤ p ^ (g + l.length + 1) * ((i * c0 + E0) * s ^ (h + 1)) * R := by
      intro i
      induction i with
      | zero =>
        intro _ l P hl
        have hl' : l.length = plen h := by omega
        have := dense_end (N := 2 * n + 1) (K := M) (h := h) rfl hj1 hj hje hM hn' ht16 small dn P hl' hV0
          (show G0.card ≤ M by omega)
        rw [← hpdef, ← hsdef, ← hR, ← hE0, ← hg] at this
        rw [hl']
        simpa using this
      | succ i ih =>
        intro hi l P hl
        have hlen : l.length ≤ plen h := by omega
        -- the first edge of the path
        set c := l.headD v with hc
        set G := G0 ∪ rest v l with hG
        set V := V0 ∪ l.toFinset with hV
        have hVc : V.card ≤ 2 * K := by
          have h1 := card_union_le V0 l.toFinset
          have h2 := List.toFinset_card_le l
          rw [← hV] at h1
          omega
        have eG : insert s(u, c) G = G0 ∪ pe u v l := by
          rw [hG, pe_eq u v l, union_insert]
        have vertsub : ∀ x, x = u ∨ x = v ∨ x ∈ l → x ∈ V := by
          rintro x (rfl | rfl | hx)
          exacts [mem_union_left _ P.hu, mem_union_left _ P.hv,
            mem_union_right _ (List.mem_toFinset.2 hx)]
        have hcV : c ∈ V := by
          refine vertsub c (Or.inr ?_)
          rw [hc]
          cases l <;> simp
        have huc : u ≠ c := by
          have := P.full
          rw [hc]
          cases l with
          | nil => exact P.huv
          | cons y ys => exact fun e => P.out y (List.mem_cons_self ..) (by
              rw [List.headD_cons] at e; exact e ▸ P.hu)
        have full := P.full
        have cd := P.facts.2
        have huc_new : s(u, c) ∉ G := by
          intro hm
          have h1 := pe_facts full
          have : (insert s(u, c) G).card = G.card := by rw [insert_eq_of_mem hm]
          rw [eG, cd] at this
          have hGle : G.card ≤ g + l.length := by
            refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
            clear hm this h1 cd eG hG
            cases l with
            | nil => simp [rest]
            | cons y ys =>
              have f := full
              rw [List.cons_append, List.nodup_cons] at f
              rw [rest, (pe_facts f.2).2, List.length_cons]
          omega
        have hGcard : G.card = g + l.length := by
          have := card_insert_of_notMem huc_new
          rw [eG, cd] at this
          omega
        have hGg : Good V G := by
          intro e he'
          rcases mem_union.1 he' with h1 | h1
          · exact ⟨(hGgood e h1).1, fun x hx => mem_union_left _ ((hGgood e h1).2 x hx)⟩
          · have hmem : e ∈ pe u v l := by
              rw [pe_eq]; exact mem_insert_of_mem h1
            exact ⟨(pe_facts full).1 e hmem, fun x hx => vertsub x (pe_vert hmem hx)⟩
        obtain ⟨a, b, hab, ha, hb⟩ := exists_two (V := V) (by omega)
        have key := step (j := j) hC hj1 hj hBd hn hVc hGg (vertsub u (Or.inl rfl)) hcV huc
          huc_new ha hb hab (by omega) (by omega)
        rw [eG, ← hpdef, ← hsdef, ← hR] at key
        have al : a ∉ l := fun h => ha (mem_union_right _ (List.mem_toFinset.2 h))
        have bl : b ∉ l := fun h => hb (mem_union_right _ (List.mem_toFinset.2 h))
        have P' : PathData V0 G0 u v (a :: b :: l) := by
          refine ⟨P.good, P.hu, P.hv, P.huv, P.hE, ?_, ?_⟩
          · simp [al, bl, hab, P.nodup]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx
            exacts [fun h => ha (mem_union_left _ h), fun h => hb (mem_union_left _ h), P.out x hx]
        have eH : insert s(u, a) (insert s(a, b) (insert s(b, c) G)) =
            G0 ∪ pe u v (a :: b :: l) := by
          rw [pe, pe, pe_eq b v l, union_insert, union_insert, union_insert]
        rw [eH] at key
        have i' := ih (by omega) (a :: b :: l) P' (by simp only [List.length_cons]; omega)
        simp only [List.length_cons] at i'
        have i'' : 2 * |Mo j (G0 ∪ pe u v (a :: b :: l))| / p ≤
            p ^ (g + l.length + 1) * (2 * p * ((i * c0 + E0) * s ^ (h + 1))) * R := by
          rw [div_le_iff₀ hp]
          refine (mul_le_mul_of_nonneg_left i' zero_le_two).trans_eq ?_
          rw [show g + (l.length + 1 + 1) + 1 = (g + l.length + 1) + 2 by ring,
            pow_add p (g + l.length + 1) 2]
          ring
        refine key.trans ((add_le_add i'' le_rfl).trans ?_)
        have mono : 2 * p * ((i * c0 + E0) * s ^ (h + 1)) ≤ (i * c0 + E0) * s ^ (h + 1) :=
          mul_le_of_le_one_left (by positivity) hp2
        have e : 200 * (2 * (K : ℝ) + 1) ^ 2 * C * p ^ (G.card + 1) * s ^ (h + 1) * R =
            p ^ (g + l.length + 1) * (c0 * s ^ (h + 1)) * R := by
          rw [hc0, hGcard]; ring
        rw [e, ← add_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) hR0
        push_cast
        linarith
    have P0 : PathData V0 G0 u v [] :=
      ⟨hGgood, hu, hv, huv, notMem_erase _ _, List.nodup_nil, by simp⟩
    have final := chainb k0 le_rfl [] P0 (by simp [plen, hk0]; omega)
    have eH : G0 ∪ pe u v [] = H := by
      rw [pe, union_comm, ← insert_eq, hG0, insert_erase he]
    rw [eH, show g + ([] : List (Fin (2 * n + 1))).length + 1 = H.card by simp; omega] at final
    exact final

/-! ## The induction -/

lemma stage_succ {h : ℕ} (ih : Stage h) : Stage (h + 1) := by
  intro K
  set M := max K 1 with hMdef
  set K' := M + 2 * plen h + 16 with hK'
  obtain ⟨C, A, hC, hb⟩ := ih K'
  set C1 : ℝ := (5 * (200 * (2 * (K' : ℝ) + 1) ^ 2) + 32) * C with hC1
  set C2 : ℝ := (3 * h + 5 : ℕ) * (200 * (2 * (K' : ℝ) + 1) ^ 2 * C) +
    (65 ^ M * (4 * (plen h : ℝ)) ^ plen h + 1) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have ev : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)) ^ 3 ∧
      ((2 * n + 1 : ℕ) : ℝ) ^ (9 * (2 * n + 1)) *
        Real.exp (-((((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)) ^ 6 / 1024)) *
          ((2 * n + 1 : ℕ) : ℝ) ^ (M + plen h + h + 2) ≤ 1 := by
    have two : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
    refine Filter.Eventually.and ?_ (two.eventually (exp_small (M + plen h + h + 2)))
    have t : Tendsto (fun n : ℕ => (((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
        ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 5)).comp
          (tendsto_natCast_atTop_atTop.comp two))
    exact t.eventually_ge_atTop 16
  obtain ⟨A', hA'⟩ := eventually_atTop.1 ev
  refine ⟨C + C1 + C2, max (max A A') (8 * K' + 8 * plen h + 40), by positivity,
    fun n j hn hj1 hj hje H hH hK => ?_⟩
  have hA : A ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hA2 : A' ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hbign : 8 * K' + 8 * plen h + 40 ≤ n := le_trans (le_max_right _ _) hn
  have hBd := hb n j hA hj1 hj hje
  have hp := (level_of hC hj1 hj hBd).p_pos
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hHM : H.card ≤ M := hK.trans (le_max_left _ _)
  have enlarge : ∀ (D : ℝ) (e : ℕ), D ≤ C + C1 + C2 →
      |Mo j H| ≤ pr (2 * n + 1) j ^ H.card * (D * ((j : ℝ)⁻¹) ^ e) * (regs (2 * n + 1) j).card →
      |Mo j H| ≤ pr (2 * n + 1) j ^ H.card * ((C + C1 + C2) * ((j : ℝ)⁻¹) ^ e) *
        (regs (2 * n + 1) j).card := by
    intro D e hD hx
    exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hD (pow_nonneg hs _)) (pow_nonneg hp.le _)) (Nat.cast_nonneg _))
  by_cases hbig : h + 1 ≤ (H.card + 1) / 2
  · rw [show min ((H.card + 1) / 2) (h + 1) = h + 1 by omega]
    rcases le_or_gt (((2 * n + 1 : ℕ) : ℝ) * pr (2 * n + 1) j ^ 5) 1 with sp | dn
    · exact enlarge C1 _ (by linarith)
        (sparse_step hC hj1 hj hBd (by omega) sp H hH hbig (by omega))
    · exact enlarge C2 _ (by linarith)
        (dense_step hC hj1 hj hje hBd (by omega) M (le_max_right _ _) (by omega) (by omega)
          (hA' n hA2).1 (hA' n hA2).2 dn H hH hbig hHM)
  · rw [show min ((H.card + 1) / 2) (h + 1) = min ((H.card + 1) / 2) h by omega]
    exact enlarge C _ (by linarith) (hBd H hH (by omega))

lemma stage (h : ℕ) : Stage h := by
  induction h with
  | zero => exact stage_zero
  | succ h ih => exact stage_succ ih

/-! ## The centred moment bound -/

/-- The centred moment bound, unnormalised form, all the even degrees `1 ≤ j ≤ N - 2`, `N = 2n + 1`. -/
theorem moment_count (E : ℕ) : ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j →
    j + 2 ≤ 2 * n + 1 → Even j → ∀ H : Finset (Sym2 (Fin (2 * n + 1))), NonLoop H → H.card ≤ E →
    |Mo j H| ≤ C * pr (2 * n + 1) j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) *
      (regs (2 * n + 1) j).card := by
  obtain ⟨C, A, hC, hb⟩ := stage E E
  refine ⟨C, max A 1, hC, fun n j hn hj1 hj hje H hH hK => ?_⟩
  have hA : A ≤ n := le_trans (le_max_left _ _) hn
  have hmin : min ((H.card + 1) / 2) E = (H.card + 1) / 2 := by omega
  rcases le_or_gt j n with hjn | hjn
  · have := hb n j hA hj1 hjn hje H hH hK
    rw [hmin] at this
    exact this.trans_eq (by ring)
  · set j' := 2 * n + 1 - 1 - j with hj'
    have hj'1 : 1 ≤ j' := by omega
    have hj'n : j' ≤ n := by omega
    have hj'e : Even j' := by obtain ⟨r, hr⟩ := hje; exact ⟨n - r, by omega⟩
    have this := hb n j' hA hj'1 hj'n hj'e H hH hK
    rw [hmin] at this
    obtain ⟨e1, e2⟩ := Mo_compl (N := 2 * n + 1) (j := j) (by omega) (by omega) hH
    rw [← hj'] at e1 e2
    rw [e1, e2]
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hd : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n + 1)
      linarith
    set d : ℝ := ((2 * n + 1 : ℕ) : ℝ) - 1 with hddef
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj'r : (0 : ℝ) < j' := by exact_mod_cast hj'1
    have le : (j' : ℝ) ≤ j := by exact_mod_cast (by omega : j' ≤ j)
    set e := H.card with he
    set τ := (e + 1) / 2 with hτ
    have hτe : τ ≤ e := by omega
    have key : ∀ i : ℕ, 0 < i → pr (2 * n + 1) i ^ e * ((i : ℝ)⁻¹) ^ τ =
        pr (2 * n + 1) i ^ (e - τ) * (d⁻¹) ^ τ := by
      intro i hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
      have a : pr (2 * n + 1) i * (i : ℝ)⁻¹ = d⁻¹ := by
        rw [pr, ← hddef]; field_simp
      rw [← a, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hτe]
    have mono : pr (2 * n + 1) j' ≤ pr (2 * n + 1) j := by
      unfold pr; rw [← hddef]; exact div_le_div_of_nonneg_right le hd.le
    have p0 : 0 ≤ pr (2 * n + 1) j' := by
      unfold pr; rw [← hddef]; positivity
    have goal : pr (2 * n + 1) j' ^ e * ((j' : ℝ)⁻¹) ^ τ ≤ pr (2 * n + 1) j ^ e * ((j : ℝ)⁻¹) ^ τ := by
      rw [key j' (by omega), key j (by omega)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p0 mono _) (by positivity)
    have := mul_le_mul_of_nonneg_left goal hC
    refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))

end

end TwoFactorizations.Moments
