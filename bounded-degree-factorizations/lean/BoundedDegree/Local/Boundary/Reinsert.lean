module

public import BoundedDegree.Local.Boundary.Gauss
public import BoundedDegree.Local.Boundary.Dom
public import BoundedDegree.Local.Plan

@[expose] public section

/-!
# Relaxed configurations on the half-edges of the removed set (Lemmas IX.1(b), IX.2)
-/

namespace BoundedDegree.Local.Boundary

open Finset Real BoundedDegree
open scoped Classical

noncomputable section

variable {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (a j : ℕ)

/-- Half-edges of the removed set. -/
abbrev He (S : Finset (Fin N)) (a : ℕ) := ↥S × Fin a

def Conf : Finset (He S a → He S a ⊕ Fin N) :=
  univ.filter fun c => (∀ i k, c i = .inl k → c k = .inl i ∧ G.Adj i.1 k.1) ∧
    ∀ i v, c i = .inr v → v ∉ S ∧ G.Adj i.1 v

def wt {S : Finset (Fin N)} {a : ℕ} (j : ℕ) (c : He S a → He S a ⊕ Fin N) : ℝ :=
  ∏ i, Sum.elim (fun _ => √((a * j : ℝ)⁻¹)) (fun _ => (j : ℝ)⁻¹) (c i)

def lc {S : Finset (Fin N)} {a : ℕ} (c : He S a → He S a ⊕ Fin N) (v : Fin N) : ℕ :=
  (univ.filter fun i => c i = .inr v).card

lemma wt_nonneg {S : Finset (Fin N)} {a : ℕ} (c : He S a → He S a ⊕ Fin N) : 0 ≤ wt j c := by
  refine prod_nonneg fun i _ => ?_
  cases c i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity

/-- The graph `G[S]`. -/
def GS : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def eS : ℕ := (GS G S).edgeFinset.card

lemma sum_rdeg_S : ∑ u ∈ S, rdeg G S u = 2 * eS G S := by
  rw [eS, ← (GS G S).sum_degrees_eq_twice_card_edges]
  rw [← sum_subset (subset_univ S)]
  · refine sum_congr rfl fun u hu => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, rdeg]
    congr 1
    ext w
    rw [mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2, hu, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
  · intro u _ hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact hu hw.2.1

lemma nbr_card {G : SimpleGraph (Fin N)} {j : ℕ} (hG : IsRegular G j) (v : Fin N) :
    (univ.filter fun w => G.Adj v w).card = j := by
  rw [← hG v, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma rdeg_eq (v : Fin N) : rdeg G S v = (S.filter fun w => G.Adj v w).card := rfl

lemma rdeg_le {G : SimpleGraph (Fin N)} {j : ℕ} (hG : IsRegular G j) (S : Finset (Fin N)) (v : Fin N) :
    rdeg G S v ≤ j := by
  rw [← nbr_card hG v, rdeg_eq]
  exact card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩

/-- The half-edges at neighbours of `v`. -/
lemma card_half (v : Fin N) :
    (univ.filter fun i : He S a => G.Adj i.1 v).card = a * rdeg G S v := by
  have e : (univ.filter fun i : He S a => G.Adj i.1 v)
      = (univ.filter fun u : ↥S => G.Adj u v) ×ˢ (univ : Finset (Fin a)) := by
    ext i; simp
  rw [e, card_product, card_univ, Fintype.card_fin, mul_comm, rdeg_eq]
  congr 1
  refine card_bij (fun u _ => (u : Fin N)) (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
  · exact mem_filter.2 ⟨u.2, (mem_filter.1 hu).2.symm⟩
  · rw [mem_filter] at hw
    exact ⟨⟨w, hw.1⟩, mem_filter.2 ⟨mem_univ _, hw.2.symm⟩, rfl⟩

/-! ## The pair matrix -/

def Mh (i k : He S a) : ℝ := if G.Adj i.1 k.1 then (a * j : ℝ)⁻¹ else 0

lemma Mh_nonneg (i k : He S a) : 0 ≤ Mh G S a j i k := by
  unfold Mh; split_ifs <;> positivity

lemma Mh_symm (i k : He S a) : Mh G S a j i k = Mh G S a j k i := by
  unfold Mh; rw [G.adj_comm]

lemma card_adj_half (i : He S a) :
    (univ.filter fun k : He S a => G.Adj i.1 k.1).card = a * rdeg G S i.1 := by
  rw [← card_half G S a i.1]
  exact congrArg card (filter_congr fun k _ => G.adj_comm _ _)

lemma Mh_row (ha : 1 ≤ a) (i : He S a) : ∑ k, Mh G S a j i k = (rdeg G S i.1 : ℝ) / j := by
  unfold Mh
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_adj_half]
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  push_cast
  field_simp

lemma sum_half (f : Fin N → ℝ) : ∑ i : He S a, f i.1 = a * ∑ u ∈ S, f u := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, sum_coe_sort S f]

lemma Mh_total (ha : 1 ≤ a) : ∑ i, ∑ k, Mh G S a j i k = 2 * a * eS G S / j := by
  simp only [Mh_row G S a j ha]
  rw [sum_half S a (fun u => (rdeg G S u : ℝ) / j), ← sum_div]
  have : ∑ u ∈ S, (rdeg G S u : ℝ) = 2 * eS G S := by exact_mod_cast sum_rdeg_S G S
  rw [this]; ring

/-- The bound of Lemma IX.2 for the whole set of half-edges. -/
def Hb : ℝ :=
  Real.exp (-((a : ℝ) * eS G S / j) + 32 * (√(a * j : ℝ))⁻¹ * (a * S.card : ℕ)
    + Real.log (1 / (√(a * j : ℝ))⁻¹) / 2 * √((a * S.card : ℕ) * ((S.card : ℝ) / j)))

/-! ## Lemma IX.2 with prescribed targets -/

lemma prescribed {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {a j : ℕ} (hG : IsRegular G j)
    (ha : 1 ≤ a) (haj : 5 ≤ a * j) {m : Type*} [Fintype m] [DecidableEq m] (ϕ : m → He S a)
    (hϕ : Function.Injective ϕ) (t : m → Fin N) :
    ∑ c ∈ Conf G S a with ∀ p, c (ϕ p) = .inr (t p), wt j c
      ≤ Hb G S a j * (Real.exp 1 / j) ^ Fintype.card m := by
  have j0 : (0 : ℝ) < j := by
    have : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at haj
      · exact h
    exact_mod_cast this
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  set T : Finset (He S a) := univ.image ϕ with hT
  have Tc : T.card = Fintype.card m := by rw [hT, card_image_of_injective _ hϕ, card_univ]
  set M' : He S a → He S a → ℝ := fun i k => if i ∉ T ∧ k ∉ T then Mh G S a j i k else 0 with hM'
  have M'0 : ∀ i k, 0 ≤ M' i k := by
    intro i k; simp only [hM']; split_ifs
    exacts [Mh_nonneg .., le_rfl]
  have M'le : ∀ i k, M' i k ≤ Mh G S a j i k := by
    intro i k; simp only [hM']; split_ifs
    exacts [le_rfl, Mh_nonneg ..]
  have M's : ∀ i k, M' i k = M' k i := by
    intro i k; simp only [hM', Mh_symm G S a j i k, and_comm]
  have row1 : ∀ i, ∑ k, Mh G S a j i k ≤ 1 := by
    intro i
    rw [Mh_row G S a j ha, div_le_one j0]
    exact_mod_cast rdeg_le hG S i.1
  have M'row : ∀ i, ∑ k, M' i k ≤ 1 := fun i => (sum_le_sum fun k _ => M'le i k).trans (row1 i)
  set n := Fintype.card (He S a) with hn
  have nv : n = a * S.card := by
    rw [hn, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, mul_comm]
  set e : Fin n ≃ He S a := (Fintype.equivFin _).symm with he
  set Mf : Fin n → Fin n → ℝ := fun x y => M' (e x) (e y) with hMf
  have rowf : ∀ x, ∑ y, Mf x y = ∑ k, M' (e x) k := fun x => e.sum_comp (fun k => M' (e x) k)
  set tt : ℝ := (S.card : ℝ) / j with htt
  have sq_bound : ∑ x, ∑ y, Mf x y ^ 2 ≤ tt := by
    have h : ∀ x, ∑ y, Mf x y ^ 2 ≤ (a * j : ℝ)⁻¹ := by
      intro x
      have h1 : ∀ y, Mf x y ^ 2 ≤ (a * j : ℝ)⁻¹ * Mf x y := by
        intro y
        rw [sq]
        refine mul_le_mul_of_nonneg_right ((M'le _ _).trans ?_) (M'0 _ _)
        unfold Mh; split_ifs
        exacts [le_rfl, by positivity]
      refine (sum_le_sum fun y _ => h1 y).trans ?_
      rw [← mul_sum, rowf]
      exact (mul_le_mul_of_nonneg_left (M'row _) (by positivity)).trans_eq (mul_one _)
    refine (sum_le_sum fun x _ => h x).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nv, htt, Nat.cast_mul, mul_inv,
      mul_comm (a : ℝ) (S.card : ℝ), mul_assoc, ← mul_assoc (a : ℝ), mul_inv_cancel₀ a0.ne', one_mul,
      div_eq_mul_inv]
  set g : ℝ := (√(a * j : ℝ))⁻¹ with hg
  have s2 : 2 < √(a * j : ℝ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : (5 : ℝ) ≤ a * j := by exact_mod_cast haj
    linarith
  have g0 : 0 < g := inv_pos.2 (by linarith)
  have g1 : g < 1 / 2 := by
    rw [hg, one_div]
    exact inv_strictAnti₀ two_pos s2
  have mb := match_bound Mf (fun x y => M's _ _) (fun x y => M'0 _ _)
    (fun x => (rowf x).trans_le (M'row _)) sq_bound g0 g1
  -- the sum over configurations in terms of involutions
  set C := (Conf G S a).filter (fun c => ∀ p, c (ϕ p) = .inr (t p)) with hC
  set σ : (He S a → He S a ⊕ Fin N) → (He S a → He S a) := fun c i => Sum.elim id (fun _ => i) (c i) with hσ
  have invol : ∀ c ∈ C, Function.Involutive (σ c) := by
    intro c hc i
    have h := (mem_filter.1 (mem_filter.1 hc).1).2.1
    rcases hci : c i with k | v
    · have h1 : σ c i = k := by simp [hσ, hci]
      rw [h1]; simp [hσ, (h i k hci).1]
    · have h1 : σ c i = i := by simp [hσ, hci]
      rw [h1, h1]
  set τ : (He S a → He S a ⊕ Fin N) → Equiv.Perm (Fin n) := fun c =>
    if h : Function.Involutive (σ c) then (e.trans (h.toPerm _)).trans e.symm else 1 with hτ
  have τa : ∀ c ∈ C, ∀ x, e (τ c x) = σ c (e x) := by
    intro c hc x
    simp [hτ, dif_pos (invol c hc)]
  have τm : ∀ c ∈ C, τ c ∈ Inv (univ : Finset (Fin n)) := by
    intro c hc
    rw [mem_Inv]
    refine ⟨fun x => e.injective ?_, fun x hx => absurd (mem_univ x) hx⟩
    rw [τa c hc, τa c hc, invol c hc]
  rw [← sum_fiberwise_of_maps_to (s := C) (t := Inv (univ : Finset (Fin n))) (g := τ) τm]
  have fib : ∀ pe ∈ Inv (univ : Finset (Fin n)), ∑ c ∈ C with τ c = pe, wt j c
      ≤ (j : ℝ)⁻¹ ^ Fintype.card m * ∏ x, wg Mf (fun x => 1 - ∑ y, Mf x y) x (pe x) := by
    intro pe _
    have R0 : 0 ≤ (j : ℝ)⁻¹ ^ Fintype.card m * ∏ x, wg Mf (fun x => 1 - ∑ y, Mf x y) x (pe x) := by
      refine mul_nonneg (by positivity) (prod_nonneg fun x _ => ?_)
      unfold wg
      split_ifs
      · have h1 : ∑ y, Mf x y ≤ 1 := (rowf x).trans_le (M'row _)
        exact sub_nonneg.2 h1
      · exact Real.sqrt_nonneg _
    rcases (C.filter fun c => τ c = pe).eq_empty_or_nonempty with h | ⟨c0, hc0⟩
    · rw [h, sum_empty]; exact R0
    rw [mem_filter] at hc0
    obtain ⟨c0C, c0τ⟩ := hc0
    set p : He S a → He S a := fun i => e (pe (e.symm i)) with hp
    have pσ : ∀ c ∈ C, τ c = pe → σ c = p := by
      intro c hc h
      funext i
      have h1 := τa c hc (e.symm i)
      rw [h, e.apply_symm_apply] at h1
      exact h1.symm
    have p0 := pσ c0 c0C c0τ
    have c0conf := (mem_filter.1 (mem_filter.1 c0C).1).2
    have pT : ∀ i ∈ T, p i = i := by
      intro i hi
      rw [hT, mem_image] at hi
      obtain ⟨q, -, rfl⟩ := hi
      have hq := (mem_filter.1 c0C).2 q
      rw [← p0]; simp [hσ, hq]
    have padj : ∀ i, p i ≠ i → G.Adj i.1 (p i).1 ∧ i ∉ T ∧ p i ∉ T := by
      intro i hi
      have hinv : p (p i) = i := by rw [← p0]; exact invol c0 c0C i
      refine ⟨?_, fun h => hi (pT i h), fun h => hi ?_⟩
      · rcases hci : c0 i with k | v
        · have h1 : p i = k := by rw [← p0]; simp [hσ, hci]
          rw [h1]; exact (c0conf.1 i k hci).2
        · exact absurd (by rw [← p0]; simp [hσ, hci]) hi
      · have := pT _ h
        rw [hinv] at this
        exact this.symm
    set al : He S a → Finset (Fin N) := fun i =>
      if i ∈ T then (univ.filter fun v => ∃ q, ϕ q = i ∧ t q = v)
      else univ.filter fun v => v ∉ S ∧ G.Adj i.1 v with hal
    set opt : He S a → Finset (He S a ⊕ Fin N) := fun i =>
      if p i = i then (al i).image .inr else {.inl (p i)} with hopt
    have sub : (C.filter fun c => τ c = pe) ⊆ Fintype.piFinset opt := by
      intro c hc
      rw [mem_filter] at hc
      obtain ⟨cC, cτ⟩ := hc
      have cσ := pσ c cC cτ
      have cconf := (mem_filter.1 (mem_filter.1 cC).1).2
      rw [Fintype.mem_piFinset]
      intro i
      rcases hci : c i with k | v
      · have h1 : p i = k := by rw [← cσ]; simp [hσ, hci]
        have ne : p i ≠ i := by
          rw [h1]; intro h
          exact (cconf.1 i k hci).2.ne (by rw [h])
        simp [hopt, if_neg ne, h1]
      · have h1 : p i = i := by rw [← cσ]; simp [hσ, hci]
        simp only [hopt, if_pos h1, mem_image]
        refine ⟨v, ?_, rfl⟩
        simp only [hal]
        split_ifs with hT'
        · rw [hT, mem_image] at hT'
          obtain ⟨q, -, rfl⟩ := hT'
          have hq := (mem_filter.1 cC).2 q
          rw [hci] at hq
          exact mem_filter.2 ⟨mem_univ _, q, rfl, (Sum.inr.inj hq).symm⟩
        · exact mem_filter.2 ⟨mem_univ _, cconf.2 i v hci⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun c _ _ => wt_nonneg j c).trans ?_
    unfold wt
    rw [← prod_univ_sum opt (fun _ o => Sum.elim (fun _ => √((a * j : ℝ)⁻¹)) (fun _ => (j : ℝ)⁻¹) o)]
    have site : ∀ i, ∑ o ∈ opt i, Sum.elim (fun _ => √((a * j : ℝ)⁻¹)) (fun _ => (j : ℝ)⁻¹) o
        ≤ (if i ∈ T then (j : ℝ)⁻¹ else 1) * wg Mf (fun x => 1 - ∑ y, Mf x y) (e.symm i) (pe (e.symm i)) := by
      intro i
      have ep : e (pe (e.symm i)) = p i := rfl
      have eq : pe (e.symm i) = e.symm i ↔ p i = i := by
        rw [← e.apply_eq_iff_eq, ep, e.apply_symm_apply]
      by_cases h : p i = i
      · rw [wg, if_pos (eq.2 h), rowf, e.apply_symm_apply]
        simp only [hopt, if_pos h]
        rw [sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        simp only [Sum.elim_inr, sum_const, nsmul_eq_mul]
        by_cases hT' : i ∈ T
        · have z : ∑ k, M' i k = 0 := sum_eq_zero fun k _ => by simp [hM', hT']
          rw [if_pos hT', z, sub_zero, mul_one]
          have : (al i).card ≤ 1 := by
            refine card_le_one.2 fun v hv w hw => ?_
            simp only [hal, if_pos hT', mem_filter, mem_univ, true_and] at hv hw
            obtain ⟨q, hq, rfl⟩ := hv
            obtain ⟨q', hq', rfl⟩ := hw
            rw [hϕ (hq.trans hq'.symm)]
          have : ((al i).card : ℝ) ≤ 1 := by exact_mod_cast this
          exact mul_le_of_le_one_left (by positivity) this
        · rw [if_neg hT', one_mul]
          have hcard : (al i).card + rdeg G S i.1 = j := by
            have h1 := card_filter_add_card_filter_not (s := univ.filter fun v => G.Adj i.1 v) (fun v => v ∈ S)
            rw [nbr_card hG, filter_filter, filter_filter] at h1
            have e1 : (univ.filter fun v => G.Adj i.1 v ∧ v ∈ S) = S.filter fun w => G.Adj i.1 w := by
              ext v; simp [and_comm]
            have e2 : (univ.filter fun v => G.Adj i.1 v ∧ ¬v ∈ S) = al i := by
              ext v; simp [hal, if_neg hT', and_comm]
            rw [e1, e2, ← rdeg_eq] at h1
            omega
          have v1 : ((al i).card : ℝ) * (j : ℝ)⁻¹ = 1 - ∑ k, Mh G S a j i k := by
            rw [Mh_row G S a j ha]
            have : ((al i).card : ℝ) = j - rdeg G S i.1 := by
              rw [eq_sub_iff_add_eq]; exact_mod_cast hcard
            rw [this]; field_simp
          rw [v1]
          exact sub_le_sub_left (sum_le_sum fun k _ => M'le i k) _
      · obtain ⟨ad, iT, pT'⟩ := padj i h
        rw [wg, if_neg (fun hh => h (eq.1 hh)), if_neg iT, one_mul]
        simp only [hopt, if_neg h, sum_singleton, Sum.elim_inl]
        have : Mf (e.symm i) (pe (e.symm i)) = (a * j : ℝ)⁻¹ := by
          simp only [hMf, ep, e.apply_symm_apply, hM', if_pos (And.intro iT pT'), Mh, if_pos ad]
        rw [this]
    refine (prod_le_prod₀ (fun i _ => sum_nonneg fun o _ => ?_) fun i _ => site i).trans (le_of_eq ?_)
    · cases o <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
    rw [prod_mul_distrib]
    congr 1
    · rw [prod_ite_mem, univ_inter, prod_const, Tc]
    · rw [← e.prod_comp]
      exact prod_congr rfl fun x _ => by rw [e.symm_apply_apply]
  refine (sum_le_sum fib).trans ?_
  rw [← mul_sum, div_eq_inv_mul (Real.exp 1), mul_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mb.trans ?_
  unfold Hb
  rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, Real.exp_le_exp]
  have loss : ∑ i, ∑ k, Mh G S a j i k ≤ ∑ x, ∑ y, Mf x y + 2 * Fintype.card m := by
    have e1 : ∑ x, ∑ y, Mf x y = ∑ i, ∑ k, M' i k := by
      rw [← e.sum_comp (fun i => ∑ k, M' i k)]
      exact sum_congr rfl fun x _ => rowf x
    have pt : ∀ i k, Mh G S a j i k ≤ M' i k + (if i ∈ T then Mh G S a j i k else 0)
        + (if k ∈ T then Mh G S a j i k else 0) := by
      intro i k
      have := Mh_nonneg G S a j i k
      simp only [hM']
      by_cases h1 : i ∈ T <;> by_cases h2 : k ∈ T <;> simp [h1, h2, this]
    have r : ∑ i, ∑ k, (if i ∈ T then Mh G S a j i k else 0) ≤ Fintype.card m := by
      have h : ∀ i, ∑ k, (if i ∈ T then Mh G S a j i k else 0) ≤ if i ∈ T then (1 : ℝ) else 0 := by
        intro i
        split_ifs
        · exact row1 i
        · simp
      refine (sum_le_sum fun i _ => h i).trans_eq ?_
      rw [sum_boole, filter_mem_eq_inter, univ_inter, Tc]
    have c : ∑ i, ∑ k, (if k ∈ T then Mh G S a j i k else 0) ≤ Fintype.card m := by
      rw [sum_comm]
      exact (sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [Mh_symm]).trans_le r
    have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => pt i k
    simp only [sum_add_distrib] at h
    rw [e1]
    linarith
  rw [Mh_total G S a j ha] at loss
  have l2 : (a : ℝ) * eS G S / j ≤ (∑ x, ∑ y, Mf x y) / 2 + Fintype.card m := by
    have : (2 : ℝ) * a * eS G S / j = 2 * ((a : ℝ) * eS G S / j) := by ring
    linarith
  have nR : (n : ℝ) = ((a * S.card : ℕ) : ℝ) := by rw [nv]
  rw [htt, hg, nR]
  linarith

/-! ## Factorial moments -/

def muv (v : Fin N) : ℝ := if v ∈ S then 0 else Real.exp 1 * a * rdeg G S v / j

lemma muv_nonneg (v : Fin N) : 0 ≤ muv G S a j v := by unfold muv; split_ifs <;> positivity

lemma moments {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {a j : ℕ} (hG : IsRegular G j)
    (ha : 1 ≤ a) (haj : 5 ≤ a * j) (n : Fin N → ℕ) :
    ∑ c ∈ Conf G S a, wt j c * ffac n (lc c) ≤ Hb G S a j * ∏ v, muv G S a j v ^ n v := by
  set I := (v : Fin N) × Fin (n v) with hI
  set Φ : Finset (I → He S a) := Fintype.piFinset fun p => univ.filter fun i => p.1 ∉ S ∧ G.Adj i.1 p.1 with hΦ
  have Ic : Fintype.card I = ∑ v, n v := by
    change Fintype.card ((v : Fin N) × Fin (n v)) = _
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have Hb0 : 0 ≤ Hb G S a j := (Real.exp_pos _).le
  have count : ∀ c ∈ Conf G S a, ffac n (lc c)
      ≤ ((Φ.filter fun ϕ => Function.Injective ϕ ∧ ∀ p, c (ϕ p) = .inr p.1).card : ℝ) := by
    intro c hc
    have h1 : ∀ v, (lc c v).descFactorial (n v)
        = Fintype.card (Fin (n v) ↪ ↥(univ.filter fun i => c i = .inr v)) := by
      intro v
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
      rfl
    have h2 : Fintype.card (∀ v, Fin (n v) ↪ ↥(univ.filter fun i => c i = .inr v))
        ≤ (Φ.filter fun ϕ => Function.Injective ϕ ∧ ∀ p, c (ϕ p) = .inr p.1).card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun f p => ((f p.1 p.2) : He S a)) (fun f _ => ?_) (fun f _ g _ h => ?_)
      · have hc' : ∀ p : I, c ((f p.1 p.2) : He S a) = .inr p.1 := fun p => (mem_filter.1 (f p.1 p.2).2).2
        rw [mem_coe, mem_filter]
        refine ⟨Fintype.mem_piFinset.2 fun p => ?_, fun p q h => ?_, hc'⟩
        · have := (mem_filter.1 hc).2.2 _ _ (hc' p)
          exact mem_filter.2 ⟨mem_univ _, this⟩
        · have h' : ((f p.1 p.2) : He S a) = (f q.1 q.2 : He S a) := h
          have h1 : p.1 = q.1 := by
            have := hc' p
            rw [h', hc' q] at this
            exact (Sum.inr.inj this).symm
          obtain ⟨v, x⟩ := p
          obtain ⟨w, y⟩ := q
          dsimp only at h1 h'
          subst h1
          rw [(f v).injective (Subtype.ext h')]
      · funext v
        refine DFunLike.ext _ _ fun x => Subtype.ext ?_
        exact congrFun h ⟨v, x⟩
    unfold ffac
    rw [← Nat.cast_prod]
    simp only [h1]
    rw [← Fintype.card_pi]
    exact_mod_cast h2
  calc ∑ c ∈ Conf G S a, wt j c * ffac n (lc c)
      ≤ ∑ c ∈ Conf G S a, ∑ ϕ ∈ Φ,
          (if Function.Injective ϕ ∧ ∀ p, c (ϕ p) = .inr p.1 then wt j c else 0) := by
        refine sum_le_sum fun c hc => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm (wt j c)]
        exact mul_le_mul_of_nonneg_right (count c hc) (wt_nonneg j c)
    _ = ∑ ϕ ∈ Φ, ∑ c ∈ Conf G S a,
          (if Function.Injective ϕ ∧ ∀ p, c (ϕ p) = .inr p.1 then wt j c else 0) := sum_comm
    _ ≤ ∑ _ϕ ∈ Φ, Hb G S a j * (Real.exp 1 / j) ^ Fintype.card I := by
        refine sum_le_sum fun ϕ _ => ?_
        by_cases hi : Function.Injective ϕ
        · simp only [hi, true_and]
          rw [← sum_filter]
          exact prescribed hG ha haj ϕ hi (fun p => p.1)
        · simp only [hi, false_and, if_false, sum_const_zero]
          exact mul_nonneg Hb0 (by positivity)
    _ ≤ Hb G S a j * ∏ v, muv G S a j v ^ n v := by
        rw [sum_const, nsmul_eq_mul, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ Hb0
        have Φc : (Φ.card : ℝ) = ∏ v, ((if v ∈ S then 0 else (a : ℝ) * rdeg G S v)) ^ n v := by
          rw [hΦ, Fintype.card_piFinset, Nat.cast_prod, Fintype.prod_sigma]
          refine prod_congr rfl fun v _ => ?_
          refine (prod_congr rfl (g := fun _ : Fin (n v) =>
            ((univ.filter fun i : He S a => v ∉ S ∧ G.Adj i.1 v).card : ℝ)) fun _ _ => by congr!).trans ?_
          rw [prod_const, card_univ, Fintype.card_fin]
          congr 1
          split_ifs with h
          · simp [h]
          · simp only [h, not_false_eq_true, true_and]
            exact_mod_cast card_half G S a v
        rw [Φc, Ic, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        refine le_of_eq (prod_congr rfl fun v _ => ?_)
        rw [← mul_pow]
        congr 1
        unfold muv
        split_ifs
        · rw [zero_mul]
        · ring

/-! ## From the selected edges at `S` to the configurations (Lemma IX.1(b)) -/

/-- The selections of edges meeting `S`, of degree `a` at every vertex of `S`. -/
def Sig : Finset (SimpleGraph (Fin N)) :=
  univ.filter fun F => F ≤ G ∧ (∀ u v, F.Adj u v → u ∈ S ∨ v ∈ S) ∧ ∀ u ∈ S, F.degree u = a

def lF (F : SimpleGraph (Fin N)) (v : Fin N) : ℕ := if v ∈ S then 0 else F.degree v

/-- The weight of one numbered version. -/
def wF (F : SimpleGraph (Fin N)) : ℝ :=
  ((a * j : ℝ)⁻¹) ^ eS F S * ((j : ℝ)⁻¹) ^ ∑ v, lF S F v

lemma two_eS {F : SimpleGraph (Fin N)} (hF : F ∈ Sig G S a) :
    2 * eS F S + ∑ v, lF S F v = a * S.card := by
  obtain ⟨-, h2, h3⟩ := (mem_filter.1 hF).2
  -- count the pairs (u, w) with u ∈ S and w adjacent to u
  have h1 : ∑ u ∈ S, F.degree u = a * S.card := by
    rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
  have d : ∀ u, F.degree u = (univ.filter fun w => F.Adj u w).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp
  have split : ∀ u ∈ S, F.degree u = rdeg F S u + ∑ w ∈ Sᶜ, (if F.Adj u w then 1 else 0) := by
    intro u _
    rw [d, rdeg_eq, ← card_filter, ← card_union_of_disjoint]
    · congr 1; ext w
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl]
      tauto
    · refine disjoint_left.2 fun w hw hw' => ?_
      exact mem_compl.1 (mem_filter.1 hw').1 (mem_filter.1 hw).1
  have out : ∀ w ∈ Sᶜ, lF S F w = ∑ u ∈ S, (if F.Adj u w then 1 else 0) := by
    intro w hw
    have hw' := mem_compl.1 hw
    rw [lF, if_neg hw', d, ← card_filter]
    congr 1; ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨(h2 w u h).resolve_left hw', h.symm⟩
    · exact fun h => h.2.symm
  have zero : ∑ v, lF S F v = ∑ v ∈ Sᶜ, lF S F v := by
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
    rw [mem_compl, not_not] at hv
    rw [lF, if_pos hv]
  rw [zero, sum_congr rfl out, sum_comm, ← sum_rdeg_S, ← h1, sum_congr rfl split, sum_add_distrib]

lemma expansion {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {a j : ℕ} (f : (Fin N → ℕ) → ℝ)
    (f0 : ∀ l, 0 ≤ f l) :
    ∑ F ∈ Sig G S a with ∀ v, lF S F v ≤ a, (a.factorial : ℝ) ^ S.card * wF S a j F * f (lF S F)
      ≤ ∑ c ∈ Conf G S a with ∀ v, lc c v ≤ a, wt j c * f (lc c) := by
  set F0 := (Sig G S a).filter (fun F => ∀ v, lF S F v ≤ a) with hF0
  -- numberings
  let Nb (F : SimpleGraph (Fin N)) := ∀ u : ↥S, Fin a ≃ ↥(univ.filter fun w => F.Adj u w)
  have cardNb : ∀ F ∈ F0, Fintype.card (Nb F) = a.factorial ^ S.card := by
    intro F hF
    have h3 := (mem_filter.1 (mem_filter.1 hF).1).2.2.2
    have h : ∀ u : ↥S, Fintype.card (Fin a ≃ ↥(univ.filter fun w => F.Adj u w)) = a.factorial := by
      intro u
      have hc : Fintype.card ↥(univ.filter fun w => F.Adj (u : Fin N) w) = a := by
        refine (Fintype.card_coe _).trans ?_
        refine Eq.trans ?_ (h3 u u.2)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hc).symm, Fintype.card_fin]
    refine Fintype.card_pi.trans ?_
    rw [prod_congr rfl fun u _ => h u, prod_const, card_univ, Fintype.card_coe]
  -- the map to configurations
  let nb (F : SimpleGraph (Fin N)) (β : Nb F) (i : He S a) : Fin N := (β i.1 i.2 : Fin N)
  have nbA : ∀ F (β : Nb F) i, F.Adj i.1 (nb F β i) := fun F β i => (mem_filter.1 (β i.1 i.2).2).2
  have back : ∀ (F : SimpleGraph (Fin N)) (i : He S a) (w : Fin N), F.Adj i.1 w → (i.1 : Fin N) ∈ univ.filter fun x => F.Adj w x :=
    fun F i w h => mem_filter.2 ⟨mem_univ _, h.symm⟩
  let cf (F : SimpleGraph (Fin N)) (β : Nb F) (i : He S a) : He S a ⊕ Fin N :=
    if h : nb F β i ∈ S then
      .inl (⟨nb F β i, h⟩, (β ⟨nb F β i, h⟩).symm ⟨i.1, back F i _ (nbA F β i)⟩)
    else .inr (nb F β i)
  have cfl : ∀ F (β : Nb F) i k, cf F β i = .inl k →
      (k.1 : Fin N) = nb F β i ∧ nb F β k = i.1 := by
    intro F β i k h
    simp only [cf] at h
    split_ifs at h with hS
    obtain rfl := Sum.inl.inj h
    refine ⟨rfl, ?_⟩
    simp only [nb, Equiv.apply_symm_apply]
  have cfr : ∀ F (β : Nb F) i v, cf F β i = .inr v → v = nb F β i ∧ v ∉ S := by
    intro F β i v h
    simp only [cf] at h
    split_ifs at h with hS
    obtain rfl := Sum.inr.inj h
    exact ⟨rfl, hS⟩
  have cfr' : ∀ F (β : Nb F) i, nb F β i ∉ S → cf F β i = .inr (nb F β i) := by
    intro F β i h
    simp only [cf, dif_neg h]
  have cfinv : ∀ F (β : Nb F) i k, cf F β i = .inl k → cf F β k = .inl i := by
    intro F β i k h
    obtain ⟨h1, h2⟩ := cfl F β i k h
    have hS : nb F β k ∈ S := by rw [h2]; exact i.1.2
    simp only [cf, dif_pos hS]
    congr 1
    have e1 : (⟨nb F β k, hS⟩ : ↥S) = i.1 := Subtype.ext h2
    have key : ∀ (u : ↥S) (hu : u = i.1) (z : ↥(univ.filter fun w => F.Adj u w)), (z : Fin N) = k.1 →
        ((u, (β u).symm z) : He S a) = i := by
      intro u hu z hz
      subst hu
      have : z = β i.1 i.2 := Subtype.ext (hz.trans h1)
      rw [this, Equiv.symm_apply_apply]
    exact key _ e1 _ rfl
  have cf_conf : ∀ F ∈ F0, ∀ β : Nb F, cf F β ∈ Conf G S a := by
    intro F hF β
    have hle := (mem_filter.1 (mem_filter.1 hF).1).2.1
    refine mem_filter.2 ⟨mem_univ _, fun i k h => ⟨cfinv F β i k h, ?_⟩, fun i v h => ?_⟩
    · rw [(cfl F β i k h).1]; exact hle (nbA F β i)
    · obtain ⟨rfl, h2⟩ := cfr F β i v h
      exact ⟨h2, hle (nbA F β i)⟩
  have lc_eq : ∀ F ∈ F0, ∀ β : Nb F, lc (cf F β) = lF S F := by
    intro F hF β
    funext v
    by_cases hv : v ∈ S
    · rw [lF, if_pos hv, lc, card_eq_zero, filter_eq_empty_iff]
      intro i _ h
      exact (cfr F β i v h).2 hv
    · rw [lF, if_neg hv, lc, ← SimpleGraph.card_neighborFinset_eq_degree]
      have h2 := (mem_filter.1 (mem_filter.1 hF).1).2.2.1
      refine card_bij (fun i _ => (i.1 : Fin N)) (fun i hi => ?_) (fun i hi k hk h => ?_) (fun u hu => ?_)
      · rw [mem_filter] at hi
        have := (cfr F β i v hi.2).1
        rw [SimpleGraph.mem_neighborFinset, this]
        exact (nbA F β i).symm
      · rw [mem_filter] at hi hk
        have e1 : i.1 = k.1 := Subtype.ext h
        have n1 := (cfr F β i v hi.2).1
        have n2 := (cfr F β k v hk.2).1
        have n := n1.symm.trans n2
        obtain ⟨u, x⟩ := i
        obtain ⟨u', y⟩ := k
        dsimp only at e1
        subst e1
        have := (β u).injective (Subtype.ext n)
        dsimp only at this
        rw [this]
      · rw [SimpleGraph.mem_neighborFinset] at hu
        have huS : u ∈ S := (h2 v u hu).resolve_left hv
        have hm : v ∈ univ.filter fun w => F.Adj u w := mem_filter.2 ⟨mem_univ _, hu.symm⟩
        refine ⟨(⟨u, huS⟩, (β ⟨u, huS⟩).symm ⟨v, hm⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        have en : nb F β (⟨u, huS⟩, (β ⟨u, huS⟩).symm ⟨v, hm⟩) = v := by
          simp only [nb, Equiv.apply_symm_apply]
        rw [cfr' F β _ (by rw [en]; exact hv), en]
  have wt_eq : ∀ F ∈ F0, ∀ β : Nb F, wt j (cf F β) = wF S a j F := by
    intro F hF β
    have pt : ∀ i, Sum.elim (fun _ => √((a * j : ℝ)⁻¹)) (fun _ => (j : ℝ)⁻¹) (cf F β i)
        = if nb F β i ∈ S then √((a * j : ℝ)⁻¹) else (j : ℝ)⁻¹ := by
      intro i
      simp only [cf]
      split_ifs <;> rfl
    have nin : (univ.filter fun i => ¬nb F β i ∈ S).card = ∑ v, lF S F v := by
      rw [← lc_eq F hF β, card_eq_sum_card_fiberwise (f := nb F β) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun v _ => ?_
      rw [lc, filter_filter]
      refine congrArg card (filter_congr fun i _ => ⟨fun h => ?_, fun h => ?_⟩)
      · rw [← h.2]; exact cfr' F β i h.1
      · exact ⟨(cfr F β i v h).1 ▸ (cfr F β i v h).2, (cfr F β i v h).1.symm⟩
    have inn : (univ.filter fun i => nb F β i ∈ S).card = 2 * eS F S := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (He S a))) (fun i => nb F β i ∈ S)
      have h2 := two_eS G S a (mem_filter.1 hF).1
      rw [nin, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, mul_comm] at h1
      omega
    unfold wt wF
    rw [prod_congr rfl fun i _ => pt i, prod_ite, prod_const, prod_const, inn, nin, pow_mul,
      Real.sq_sqrt (by positivity)]
  have inj : ∀ F ∈ F0, ∀ F' ∈ F0, ∀ (β : Nb F) (β' : Nb F'), cf F β = cf F' β' →
      (⟨F, β⟩ : Σ F, Nb F) = ⟨F', β'⟩ := by
    intro F hF F' hF' β β' h
    have hn : ∀ i, nb F β i = nb F' β' i := by
      intro i
      have hi := congrFun h i
      rcases hc : cf F β i with k | v
      · rw [← (cfl F β i k hc).1, ← (cfl F' β' i k (hi ▸ hc)).1]
      · rw [← (cfr F β i v hc).1, ← (cfr F' β' i v (hi ▸ hc)).1]
    have half : ∀ (F1 F2 : SimpleGraph (Fin N)), F1 ∈ F0 → ∀ (β1 : Nb F1) (β2 : Nb F2),
        (∀ i, nb F1 β1 i = nb F2 β2 i) → ∀ u w, F1.Adj u w → F2.Adj u w := by
      intro F1 F2 h1 β1 β2 hn u w huw
      have one : ∀ u w, u ∈ S → F1.Adj u w → F2.Adj u w := by
        intro u w hu huw
        have hm : w ∈ univ.filter fun x => F1.Adj u x := mem_filter.2 ⟨mem_univ _, huw⟩
        have := nbA F2 β2 (⟨u, hu⟩, (β1 ⟨u, hu⟩).symm ⟨w, hm⟩)
        rw [← hn] at this
        simpa only [nb, Equiv.apply_symm_apply] using this
      rcases (mem_filter.1 (mem_filter.1 h1).1).2.2.1 u w huw with hu | hw
      · exact one u w hu huw
      · exact (one w u hw huw.symm).symm
    have eF : F = F' := by
      ext u w
      exact ⟨half F F' hF β β' hn u w, half F' F hF' β' β (fun i => (hn i).symm) u w⟩
    subst eF
    have : β = β' := by
      funext u
      refine Equiv.ext fun x => Subtype.ext ?_
      exact hn (u, x)
    rw [this]
  calc ∑ F ∈ F0, (a.factorial : ℝ) ^ S.card * wF S a j F * f (lF S F)
      = ∑ x ∈ F0.sigma (fun F => (univ : Finset (Nb F))), wF S a j x.1 * f (lF S x.1) := by
        rw [sum_sigma]
        refine sum_congr rfl fun F hF => ?_
        dsimp only
        rw [sum_const, card_univ, cardNb F hF, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
    _ = ∑ x ∈ F0.sigma (fun F => (univ : Finset (Nb F))), wt j (cf x.1 x.2) * f (lc (cf x.1 x.2)) := by
        refine sum_congr rfl fun x hx => ?_
        have h := (mem_sigma.1 hx).1
        rw [wt_eq x.1 h x.2, lc_eq x.1 h x.2]
    _ = ∑ c ∈ (F0.sigma (fun F => (univ : Finset (Nb F)))).image (fun x => cf x.1 x.2),
          wt j c * f (lc c) := by
        rw [sum_image]
        intro x hx y hy h
        exact inj x.1 (mem_sigma.1 hx).1 y.1 (mem_sigma.1 hy).1 x.2 y.2 h
    _ ≤ ∑ c ∈ Conf G S a with ∀ v, lc c v ≤ a, wt j c * f (lc c) := by
        refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => mul_nonneg (wt_nonneg j c) (f0 _)
        rw [mem_image] at hc
        obtain ⟨x, hx, rfl⟩ := hc
        have h := (mem_sigma.1 hx).1
        refine mem_filter.2 ⟨cf_conf x.1 h x.2, ?_⟩
        rw [lc_eq x.1 h x.2]
        exact (mem_filter.1 h).2

end

end BoundedDegree.Local.Boundary
