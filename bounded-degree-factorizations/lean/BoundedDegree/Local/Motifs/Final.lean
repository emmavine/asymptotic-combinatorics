module

public import BoundedDegree.Local.Motifs.Norm
public import BoundedDegree.Local.PatternDefs

@[expose] public section

/-!
# `MeanStep` (article (16)) for the family `fam L`, hence `PatternStep`
-/

namespace BoundedDegree.Local

open Finset BoundedDegree Filter
open scoped Classical Topology

noncomputable section

/-! ## Existence of regular graphs -/

lemma regs_nonempty {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N - 1) (he : Even (N * j)) : (regs N j).Nonempty := by
  have : NeZero N := ⟨by omega⟩
  set h := j / 2 with hh
  set B : Finset (Fin N) := univ.filter fun d => (1 ≤ d.val ∧ d.val ≤ h) ∨ N - h ≤ d.val with hB
  have hhN : 2 * h < N := by omega
  have valneg : ∀ d : Fin N, d.val ≠ 0 → (-d).val = N - d.val := by
    intro d hd
    have := d.isLt
    rw [Fin.val_neg, if_neg (fun c => hd (by rw [c]; rfl))]
  have val0 : ∀ d : Fin N, d.val = 0 ↔ d = 0 := fun d => by
    rw [← Fin.val_zero N, Fin.val_inj]
  have Bneg : ∀ d, d ∈ B → -d ∈ B := by
    intro d hd
    rw [hB, mem_filter] at hd ⊢
    have := d.isLt
    refine ⟨mem_univ _, ?_⟩
    have d0 : d.val ≠ 0 := by omega
    rw [valneg d d0]
    omega
  have B0 : (0 : Fin N) ∉ B := by
    rw [hB, mem_filter, Fin.val_zero]; omega
  have cB : B.card = 2 * h := by
    have e : B.image Fin.val = Ico 1 (h + 1) ∪ Ico (N - h) N := by
      ext t
      simp only [mem_image, hB, mem_filter, mem_univ, true_and, mem_union, mem_Ico]
      constructor
      · rintro ⟨d, hd, rfl⟩
        have := d.isLt
        omega
      · intro ht
        have tN : t < N := by omega
        exact ⟨⟨t, tN⟩, by dsimp only; omega, rfl⟩
    have := congrArg card e
    rw [card_image_of_injective _ Fin.val_injective, card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico] at this
    · omega
    · rw [disjoint_left]
      intro a ha hb
      rw [mem_Ico] at ha hb
      omega
  -- the set of differences
  obtain ⟨S, S0, Sneg, cS⟩ : ∃ S : Finset (Fin N), (0 : Fin N) ∉ S ∧ (∀ d ∈ S, -d ∈ S) ∧ S.card = j := by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨B, B0, Bneg, by omega⟩
    · have Ne : Even N := by
        rcases Nat.even_mul.1 he with c | c
        · exact c
        · exact absurd c (Nat.not_even_iff_odd.2 ⟨t, ht⟩)
      obtain ⟨M, hM⟩ := Ne
      have MN : M < N := by omega
      set d : Fin N := ⟨M, MN⟩ with hd
      have dv : d.val = M := rfl
      have dneg : -d = d := by
        refine Fin.ext ?_
        rw [valneg d (by omega), dv]; omega
      have dB : d ∉ B := by
        rw [hB, mem_filter, dv]
        rintro ⟨_, c⟩
        omega
      refine ⟨insert d B, ?_, fun x hx => ?_, ?_⟩
      · rw [mem_insert, not_or]
        refine ⟨fun c => ?_, B0⟩
        have := (val0 d).2 c.symm
        omega
      · rcases mem_insert.1 hx with rfl | hx
        · rw [dneg]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (Bneg x hx)
      · rw [card_insert_of_notMem dB]; omega
  set G : SimpleGraph (Fin N) :=
    { Adj := fun u w => w - u ∈ S
      symm := ⟨fun u w hu => by
        have := Sneg _ hu
        rwa [neg_sub] at this⟩
      loopless := ⟨fun u hu => by rw [sub_self] at hu; exact S0 hu⟩ } with hG
  refine ⟨G, mem_regs.2 (isRegular_iff_nb.2 fun v => ?_)⟩
  have : nb G v = S.image (v + ·) := by
    ext w
    rw [mem_nb, mem_image]
    constructor
    · intro hw
      exact ⟨w - v, hw, add_sub_cancel v w⟩
    · rintro ⟨d, hd, rfl⟩
      show v + d - v ∈ S
      rwa [add_sub_cancel_left]
  rw [this, card_image_of_injective _ (add_right_injective v), cS]

/-! ## The data of a member of the family -/

namespace Pattern

variable (F : Pattern)

def ea (k : Fin F.adjL.length) : Fin F.v := (F.adjL.get k).1
def eb (k : Fin F.adjL.length) : Fin F.v := (F.adjL.get k).2
def ec (k : Fin F.cstL.length) : Fin F.v := (F.cstL.get k).1
def ed (k : Fin F.cstL.length) : Fin F.v := (F.cstL.get k).2

lemma conn_of (h : F.Connected) : MConn F.ea F.eb F.ec F.ed := by
  intro S hS ne
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra c
    push Not at c
    exact ne (eq_univ_iff_forall.2 c)
  obtain ⟨p⟩ := h.preconnected x y
  obtain ⟨d, _, d1, d2⟩ := p.exists_boundary_dart (S : Set (Fin F.v)) hx hy
  have adj := d.adj
  rw [SimpleGraph.fromEdgeSet_adj] at adj
  obtain ⟨⟨q, hq, e⟩, _⟩ := adj
  have d1' : d.fst ∈ S := d1
  have d2' : d.snd ∉ S := d2
  have key : (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S) := by
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a ▸ d1', b ▸ d2'⟩
    · exact Or.inr ⟨b ▸ d1', a ▸ d2'⟩
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨k, hk⟩ := List.get_of_mem hq
    exact Or.inl ⟨k, by rw [ea, eb, hk]; exact key⟩
  · obtain ⟨k, hk⟩ := List.get_of_mem hq
    exact Or.inr ⟨k, by rw [ec, ed, hk]; exact key⟩

lemma ab_ne (h : ¬F.hasLoop) (k : Fin F.adjL.length) : F.ea k ≠ F.eb k := fun c =>
  h ⟨_, List.get_mem _ _, c⟩

lemma H_eq : F.H = univ.image fun k => s(F.ea k, F.eb k) := by
  ext e
  simp only [H, List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := List.get_of_mem hp
    exact ⟨k, by rw [ea, eb, hk]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, List.get_mem _ _, rfl⟩

lemma T_eq (h : ¬F.hasLoop) {N : ℕ} (j : ℕ) (G : SimpleGraph (Fin N)) :
    F.T N j G = cnt G F.ea F.eb / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
  rw [T, if_neg h]
  congr 1
  refine sum_bij (fun φ _ => ⇑φ) (fun φ _ => mem_injs.2 φ.injective) (fun a _ b _ e => DFunLike.coe_injective e)
    (fun ψ hψ => ⟨⟨ψ, mem_injs.1 hψ⟩, mem_univ _, rfl⟩) fun φ _ => ?_
  have : F.adjL.map (fun p => if G.Adj (φ p.1) (φ p.2) then (1 : ℝ) else 0)
      = List.ofFn fun k => adjI G (φ (F.ea k)) (φ (F.eb k)) := by
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp [ea, eb, adjI]
  rw [this, List.prod_ofFn]

end Pattern

lemma cnt_comap {N v m : ℕ} (σ : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) :
    cnt (G.comap σ) a b = cnt G a b := by
  unfold cnt
  refine sum_bij' (fun φ _ => σ ∘ φ) (fun φ _ => σ.symm ∘ φ)
    (fun φ h => mem_injs.2 (σ.injective.comp (mem_injs.1 h)))
    (fun φ h => mem_injs.2 (σ.symm.injective.comp (mem_injs.1 h)))
    (fun φ _ => by funext x; simp) (fun φ _ => by funext x; simp) fun φ _ => ?_
  exact prod_congr rfl fun k _ => by unfold adjI; exact if_congr Iff.rfl rfl rfl

lemma T_comap (F : Pattern) {N : ℕ} (j : ℕ) (σ : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    F.T N j (G.comap σ) = F.T N j G := by
  by_cases h : F.hasLoop
  · simp [Pattern.T, h]
  · rw [F.T_eq h, F.T_eq h, cnt_comap]

/-- The facts on a member of the family used below. -/
structure Good (L : ℕ) (F : Pattern) : Prop where
  v0 : 0 < F.v
  vL : F.v ≤ L + 1
  mL : F.adjL.length + F.cstL.length ≤ L
  conn : MConn F.ea F.eb F.ec F.ed
  loop : ¬F.hasLoop
  ab : ∀ k, F.ea k ≠ F.eb k
  vm : F.v ≤ F.adjL.length + F.cstL.length + 1
  zdef : F.z = if F.adjL.length + F.cstL.length + 1 = F.v then 1 else 0
  adm : F.v ≤ F.H.card + F.l + F.z

lemma good_fam {L : ℕ} (i : FamIdx L) : Good L (fam L i) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := i
  set F := D.toPattern with hF
  have v0 : 0 < F.v := by
    have := h2.nonempty
    exact Fin.pos_iff_nonempty.2 this
  have conn := F.conn_of h2
  have vm : F.v ≤ F.adjL.length + F.cstL.length + 1 := by
    set r : Fin F.v := ⟨0, v0⟩ with hr
    obtain ⟨Ta, Tc, _, _, h5, _⟩ := tree (N := 0) conn (j := 0) _ {r} (singleton_nonempty _) rfl
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton] at h5
    have a : Ta.card ≤ F.adjL.length := by simpa using card_le_univ Ta
    have b : Tc.card ≤ F.cstL.length := by simpa using card_le_univ Tc
    omega
  have mL : F.adjL.length + F.cstL.length ≤ L := h1
  have adm : F.v ≤ F.H.card + F.l + F.z := h4.resolve_left h3
  refine ⟨v0, (vm.trans (by omega) : F.v ≤ L + 1), mL, conn, h3, F.ab_ne h3, vm, ?_, adm⟩
  change (if F.adjL.length + F.cstL.length = F.v - 1 then 1 else 0)
    = if F.adjL.length + F.cstL.length + 1 = F.v then 1 else 0
  have v0' : 0 < F.v := v0
  exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

lemma Good.z1 {L : ℕ} {F : Pattern} (h : Good L F) : F.z ≤ 1 := by
  rw [h.zdef]; split_ifs <;> omega

/-- In the case `e + z = v` distinct adjacency links join distinct pairs. -/
lemma Good.simple {L : ℕ} {F : Pattern} (h : Good L F) (he : F.adjL.length + F.cstL.length + F.z = F.v) :
    Simp F.ea F.eb ∧ F.H.card = F.adjL.length := by
  have c : F.H.card = F.adjL.length := by
    refine le_antisymm ?_ ?_
    · rw [F.H_eq]; exact card_image_le.trans (by simp)
    · have := h.adm
      have l : F.l = F.cstL.length := rfl
      omega
  refine ⟨fun k k' e => ?_, c⟩
  have : Set.InjOn (fun k => s(F.ea k, F.eb k)) (univ : Finset (Fin F.adjL.length)) := by
    rw [← card_image_iff, ← F.H_eq, c, card_univ, Fintype.card_fin]
  exact this (mem_univ _) (mem_univ _) e

/-! ## Large `N` -/

def nS (L : ℕ) : ℕ := 3000 * (L + 60) + 1
def RS (L : ℕ) : ℕ := L + 3 + 4 * nS L
attribute [local irreducible] nS RS

def alph (L : ℕ) : ℝ := 1 / (1000 * (L + 60))

lemma alph_pos (L : ℕ) : 0 < alph L := by unfold alph; positivity

lemma alph_mul (L : ℕ) : alph L * (1000 * (L + 60)) = 1 := by
  unfold alph; rw [one_div_mul_cancel]; positivity

lemma alph_le (L : ℕ) : alph L ≤ 1 / 60000 := by
  unfold alph
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma ev_tail (ω K : ℝ) (hω : ω < 1 / 10) (hK : 0 ≤ K) : ∀ᶠ N : ℕ in atTop,
    Real.exp (2 * (K * (N : ℝ) ^ (1 + ω))) * ((N : ℝ) ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(((N : ℝ) ^ (0.6 : ℝ)) ^ 2 / 8)))))
      ≤ 1 / (N : ℝ) ^ 4 := by
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * K * x ^ (1 + ω) ≤ x ^ (1.2 : ℝ) / 32 := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1.2 - (1 + ω) by linarith)).eventually_ge_atTop (64 * K)
    filter_upwards [h, eventually_gt_atTop 0] with x hx x0
    have e : x ^ (1.2 : ℝ) = x ^ (1 + ω) * x ^ (1.2 - (1 + ω)) := by
      rw [← Real.rpow_add x0]; congr 1; ring
    have := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg x0.le (1 + ω))
    rw [e]; linarith
  have h2 : ∀ᶠ x : ℝ in atTop, 16 * x * Real.log x ≤ x ^ (1.2 : ℝ) / 32 := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.2 by norm_num)).bound (show (0 : ℝ) < 1 / 512 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with x hx x1
    have x0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg x1), Real.norm_of_nonneg (Real.rpow_nonneg x0.le _)] at hx
    have e : x ^ (1.2 : ℝ) = x * x ^ (0.2 : ℝ) := by
      rw [show (1.2 : ℝ) = 1 + 0.2 by norm_num, Real.rpow_add x0, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hx x0.le
    rw [e]; linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 8] with N a b N8
  set x : ℝ := (N : ℝ) with hx
  have x0 : 0 < x := by linarith
  have lx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le x0]
    exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) N8
  have sq : (x ^ (0.6 : ℝ)) ^ 2 = x ^ (1.2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
  have c4 : (4 : ℝ) ^ N ≤ x ^ N := pow_le_pow_left₀ (by norm_num) (by linarith) N
  have c2 : (2 : ℝ) ≤ x := by linarith
  have pw : (x ^ (N + 2) * (4 ^ N * 2)) * x ^ 4 ≤ x ^ (2 * N + 7) := by
    have e : x ^ (2 * N + 7) = x ^ (N + 2) * (x ^ N * x) * x ^ 4 := by
      rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    have := mul_le_mul c4 c2 zero_le_two (pow_nonneg x0.le N)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (pow_nonneg x0.le _)) (pow_nonneg x0.le _)
  have ex : x ^ (2 * N + 7) = Real.exp (((2 * N + 7 : ℕ) : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log x0]
  have tot : 2 * (K * x ^ (1 + ω)) + ((2 * N + 7 : ℕ) : ℝ) * Real.log x - x ^ (1.2 : ℝ) / 8 ≤ 0 := by
    have c : ((2 * N + 7 : ℕ) : ℝ) ≤ 16 * x := by
      push_cast; rw [← hx]; linarith
    have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ Real.log x by linarith)
    have := Real.rpow_nonneg x0.le (1.2 : ℝ)
    linarith
  rw [sq, le_div_iff₀ (pow_pos x0 4)]
  have e : Real.exp (2 * (K * x ^ (1 + ω))) * (x ^ (N + 2) * (4 ^ N * (2 * Real.exp (-(x ^ (1.2 : ℝ) / 8))))) * x ^ 4
      = Real.exp (2 * (K * x ^ (1 + ω))) * Real.exp (-(x ^ (1.2 : ℝ) / 8)) * ((x ^ (N + 2) * (4 ^ N * 2)) * x ^ 4) := by
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left pw (by positivity)).trans ?_
  rw [ex, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  linarith

lemma ev_theta : ∀ᶠ N : ℕ in atTop,
    4 * ((N : ℝ) ^ (0.6 : ℝ) + 2) * (1 + Real.log N) + 2 ≤ (N : ℝ) ^ (0.65 : ℝ) := by
  have h : ∀ᶠ x : ℝ in atTop, 4 * (x ^ (0.6 : ℝ) + 2) * (1 + Real.log x) + 2 ≤ x ^ (0.65 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.05 by norm_num)).bound (show (0 : ℝ) < 1 / 48 by norm_num)
    have h' := (tendsto_rpow_atTop (show (0 : ℝ) < 0.05 by norm_num)).eventually_ge_atTop 48
    filter_upwards [h, h', eventually_ge_atTop 1] with x hx hx' x1
    have x0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg x1), Real.norm_of_nonneg (Real.rpow_nonneg x0.le _)] at hx
    set y := x ^ (0.05 : ℝ) with hy
    set z := x ^ (0.6 : ℝ) with hz
    have z1 : 1 ≤ z := Real.one_le_rpow x1 (by norm_num)
    have e : x ^ (0.65 : ℝ) = z * y := by
      rw [hz, hy, ← Real.rpow_add x0]; norm_num
    have l0 := Real.log_nonneg x1
    have a1 : 4 * (z + 2) ≤ 12 * z := by linarith
    have a2 : 1 + Real.log x ≤ y / 24 := by linarith
    have := mul_le_mul a1 a2 (by linarith) (by linarith : (0 : ℝ) ≤ 12 * z)
    have := mul_le_mul z1 hx' (by norm_num) (by linarith)
    rw [e]; linarith
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h

/-! ## Elementary bounds -/

lemma rp_le {x a b : ℝ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx h

/-- The error term. -/
def Err (L N k : ℕ) (b : Prop) (ω : ℝ) (j : ℕ) : ℝ :=
  (k : ℝ) ^ (-2 + ω) + (N : ℝ) ^ (-1 - alph L / 2) + if b then (j : ℝ) ^ ω / N else 0

lemma Err_nonneg (L N k j : ℕ) (b : Prop) (ω : ℝ) : 0 ≤ Err L N k b ω j := by
  unfold Err; split_ifs <;> positivity

lemma bN_atTop : Tendsto bN atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

/-! ## The main estimate -/

set_option maxHeartbeats 20000000 in
/-- **Article (16)** for the family `fam L`. -/
theorem meanStep (L : ℕ) : MeanStep (fam L) (alph L / 40) := by
  intro Γ hΓ
  set α := alph L with hα
  set ω := α / 40 with hω
  have α0 : 0 < α := alph_pos L
  have αm : α * (1000 * (L + 60)) = 1 := alph_mul L
  have α1 : α ≤ 1 / 60000 := alph_le L
  have ω0 : 0 < ω := by rw [hω]; positivity
  have ω1 : ω ≤ 1 / 100 := by rw [hω]; linarith
  set nI : ℝ := (Fintype.card (FamIdx L) : ℝ) with hnI
  have nI0 : 0 ≤ nI := Nat.cast_nonneg _
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℕ, R0 = RS L := ⟨_, rfl⟩
  -- constants
  set Cv : ℝ := Γ * nI with hCv
  have Cv0 : 0 ≤ Cv := mul_nonneg hΓ.le nI0
  set Cr1 : ℝ := 8 ^ (R0 + L) * (8 * L * 2 ^ (2 * L + 1) * (4 + 2 * R0) ^ (L + 1)) * 2 with hCr1
  set Cd : ℝ := 2 ^ L * (16 * L + (2 + 2 * L) * (L * L * 256)) with hCd
  set Cavg : ℝ := 2 ^ L * (L * 8 * 2 * 2 * (2 + (L + 1) ^ 2) + 2 * (2 + 2 * L) * (L * L * 256)) with hCavg
  have Cd0 : 0 ≤ Cd := by rw [hCd]; positivity
  have Cavg0 : 0 ≤ Cavg := by rw [hCavg]; positivity
  have Cr10 : 0 ≤ Cr1 := by rw [hCr1]; positivity
  set Cδ : ℝ := 16 * L * 8 ^ R0 + Cr1 + 8 ^ R0 * (16 * L) + 2 * Cd * 3 ^ L * 8 ^ R0 + Cavg with hCδ
  have Cδ0 : 0 ≤ Cδ := by rw [hCδ]; positivity
  set C2 : ℝ := 2 * Γ * nI * Cδ with hC2
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  set CTs : ℝ := 4 ^ nS L * 9 ^ R0 with hCTs
  set CTl : ℝ := 64 * (2 ^ 12 * (12 ^ 12 + 1)) with hCTl
  have CTs0 : 0 ≤ CTs := by rw [hCTs]; positivity
  have CTl0 : 0 ≤ CTl := by rw [hCTl]; positivity
  set C4' : ℝ := Law.C4 R0 (nS L) C2 CTs + Law.C4 (L + 40) 6 C2 CTl with hC4'
  have c41 := Law.C4_nonneg R0 (nS L) C20 CTs0
  have c42 := Law.C4_nonneg (L + 40) 6 C20 CTl0
  have C4'0 : 0 ≤ C4' := add_nonneg c41 c42
  set Cfin : ℝ := 2 ^ L * (2 ^ (L + 3) * (20 + C4') * 4) with hCfin
  have Cfin0 : 0 < Cfin := by rw [hCfin]; positivity
  -- large `N`
  obtain ⟨J0, hJ0⟩ : ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j → 1 ≤ j ∧ (64 * L * Cv) * (j : ℝ) ^ (-1 + ω) ≤ 1 := by
    have h : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ (-1 + ω) ≤ 1 / (64 * L * Cv + 1) := by
      have t : Tendsto (fun x : ℝ => x ^ (-(1 - ω))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
      have t' := t.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have := t'.eventually_le_const (show (0 : ℝ) < 1 / (64 * L * Cv + 1) by positivity)
      filter_upwards [this] with j hj
      rwa [show (-1 + ω : ℝ) = -(1 - ω) by ring]
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
    refine ⟨J, fun j hj => ⟨(hJ j hj).2, ?_⟩⟩
    have a := (hJ j hj).1
    have P : (0 : ℝ) ≤ 64 * L * Cv := by positivity
    refine (mul_le_mul_of_nonneg_left a P).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((((ev_tail ω Cv (by linarith) Cv0).and ev_theta).and
    (bN_atTop.eventually_ge_atTop J0)).and (eventually_ge_atTop (32 * R0 + 4 * R0 + 2 * nS L + 2 * (L + 40) + 200)))
  refine ⟨Cfin, N1, Cfin0, fun N hN j hj1 hj2 hev s hs0 hs1 κ hκ i => ?_⟩
  obtain ⟨⟨⟨etail, eth⟩, ebN⟩, eN⟩ := hN1 N hN
  obtain ⟨j1, hjsmall⟩ := hJ0 j (ebN.trans hj1)
  have N200 : 200 ≤ N := by omega
  have NR : (200 : ℝ) ≤ N := by exact_mod_cast N200
  have N0 : (0 : ℝ) < N := by linarith
  have N1' : (1 : ℝ) ≤ N := by linarith
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have j1R : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have jN : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  have D1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have D0 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by rw [D1]; linarith
  have jD : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hj2
  have Rne : (regs N j).Nonempty := regs_nonempty (by omega) hj2 hev
  have G := fun i' => good_fam (L := L) i'
  have Cfin_nonneg : 0 ≤ Cfin * (j : ℝ) ^ (-1 - 2 * ω) := mul_nonneg Cfin0.le (Real.rpow_nonneg j0.le _)
  have sj : s ≤ (j : ℝ) ^ (1 + ω) := hs1
  by_cases full : j = N - 1
  · -- the complete graph
    have only : ∀ H ∈ regs N j, H = ⊤ := by
      intro H hH
      rw [mem_regs, isRegular_iff_nb] at hH
      refine eq_top_iff.2 fun u w uw => ?_
      have : nb H u = univ.erase u := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · exact mem_erase.2 ⟨(mem_nb.1 hz).ne', mem_univ _⟩
        · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hH u, full]
      have : w ∈ nb H u := by rw [this]; exact mem_erase.2 ⟨uw.ne', mem_univ _⟩
      exact mem_nb.1 this
    have e1 : regs N j = {⊤} := by
      obtain ⟨H, hH⟩ := Rne
      refine eq_singleton_iff_unique_mem.2 ⟨only H hH ▸ hH, only⟩
    have t0 : tilt (fam L) κ s N j ⊤ ≠ 0 := (Real.exp_pos _).ne'
    rw [e1, sum_singleton, sum_singleton, mul_div_cancel_left₀ _ t0]
    have g := G i
    set F := fam L i with hF
    have eT : F.T N j ⊤ = F.t N j := by
      rw [F.T_eq g.loop, Pattern.t, if_neg g.loop]
      have c : cnt (⊤ : SimpleGraph (Fin N)) F.ea F.eb = N.descFactorial F.v := by
        have one : ∀ φ ∈ injs F.v N, ∏ k, adjI (⊤ : SimpleGraph (Fin N)) (φ (F.ea k)) (φ (F.eb k)) = 1 := by
          intro φ hφ
          refine prod_eq_one fun k _ => ?_
          exact if_pos (fun c => g.ab k (mem_injs.1 hφ c))
        rw [cnt, sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
        have : (injs F.v N).card = Fintype.card (Fin F.v ↪ Fin N) := by
          rw [← card_univ]
          exact card_bij' (fun φ h => ⟨φ, mem_injs.1 h⟩) (fun e _ => ⇑e) (fun _ _ => mem_univ _)
            (fun e _ => mem_injs.2 e.injective) (fun _ _ => rfl) (fun _ _ => rfl)
        rw [this, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      have jd : (j : ℝ) = ((N - 1 : ℕ) : ℝ) := by rw [full]
      have p1 : (j : ℝ) / ((N - 1 : ℕ) : ℝ) = 1 := by rw [← jd]; exact div_self j0.ne'
      have p0 : 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) = 0 := by rw [← jd, sub_self]
      rw [c, p1, p0, one_pow, mul_one, mul_zero, sub_zero, mul_one]
    rw [eT, sub_self, abs_zero]
    exact Cfin_nonneg
  -- the main case
  obtain ⟨f, k, hk, hk2, hjk, hkev⟩ : ∃ (f : Bool) (k : ℕ), 1 ≤ k ∧ 2 * k ≤ N - 1 ∧
      (j = if f then N - 1 - k else k) ∧ Even (N * k) := by
    by_cases c : 2 * j ≤ N - 1
    · exact ⟨false, j, j1, c, by simp, hev⟩
    · refine ⟨true, N - 1 - j, by omega, by omega, ?_, ?_⟩
      · simp only [if_true]; omega
      · have e : N * (N - 1 - j) + N * j = N * (N - 1) := by
          rw [← mul_add]; congr 1; omega
        have ev : Even (N * (N - 1)) := Nat.even_mul_pred_self N
        rw [← e, Nat.even_add] at ev
        exact ev.2 hev
  have kj : k ≤ j := by
    rw [hjk]; cases f
    · simp
    · simp only [if_true]; omega
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kjR : (k : ℝ) ≤ j := by exact_mod_cast kj
  have kN : (k : ℝ) ≤ N := kjR.trans jN
  set Gf : SimpleGraph (Fin N) → SimpleGraph (Fin N) := fun A => if f then Aᶜ else A with hGf
  have Gf_reg : ∀ A ∈ regs N k, Gf A ∈ regs N j := by
    intro A hA
    have h := mem_regs.1 hA
    rw [hGf]; dsimp only
    cases f
    · simp only [Bool.false_eq_true, if_false] at hjk ⊢
      rw [hjk]; exact hA
    · simp only [if_true] at hjk ⊢
      rw [hjk]; exact mem_regs.2 h.compl
  have Gf_comap : ∀ (σ : Equiv.Perm (Fin N)) (A), Gf (A.comap σ) = (Gf A).comap σ := by
    intro σ A
    rw [hGf]; dsimp only
    cases f
    · simp
    · simp only [if_true]
      ext u w
      simp [SimpleGraph.compl_adj, σ.injective.eq_iff]
  have Gf_inv : ∀ A, Gf (Gf A) = A := by
    intro A; rw [hGf]; dsimp only; cases f <;> simp
  set V : SimpleGraph (Fin N) → ℝ := fun H => ∑ i', κ i' * (fam L i').T N j H with hV
  have Aex : (regs N k).Nonempty := by
    obtain ⟨H, hH⟩ := Rne
    refine ⟨Gf H, ?_⟩
    rw [hGf]; dsimp only
    cases f
    · simp only [Bool.false_eq_true, if_false] at hjk ⊢
      rwa [← hjk]
    · simp only [if_true] at hjk ⊢
      have h := (mem_regs.1 hH).compl
      rw [show N - 1 - j = k by omega] at h
      exact mem_regs.2 h
  let W : Law N k :=
    { w := fun A => Real.exp (s * V (Gf A))
      pos := fun _ => Real.exp_pos _
      inv := fun σ A => by
        have : V (Gf (A.comap σ)) = V (Gf A) := by
          rw [Gf_comap, hV]
          exact sum_congr rfl fun i' _ => by rw [T_comap]
        rw [this]
      ne := Aex
      hN := by omega
      hk := hk
      hk2 := hk2 }
  -- the statement in terms of `W`
  have ratio : (∑ H ∈ regs N j, tilt (fam L) κ s N j H * (fam L i).T N j H) / (∑ H ∈ regs N j, tilt (fam L) κ s N j H)
      = W.Ex (fun A => (fam L i).T N j (Gf A)) := by
    have re : ∀ φ : SimpleGraph (Fin N) → ℝ, ∑ H ∈ regs N j, φ H = ∑ A ∈ regs N k, φ (Gf A) := by
      intro φ
      refine sum_bij' (fun H _ => Gf H) (fun A _ => Gf A) (fun H hH => ?_) (fun A hA => Gf_reg A hA)
        (fun H _ => Gf_inv H) (fun A _ => Gf_inv A) (fun H _ => by rw [Gf_inv])
      rw [hGf]; dsimp only
      cases f
      · simp only [Bool.false_eq_true, if_false] at hjk ⊢
        rwa [← hjk]
      · simp only [if_true] at hjk ⊢
        have h := (mem_regs.1 hH).compl
        rw [show N - 1 - j = k by omega] at h
        exact mem_regs.2 h
    rw [re, re (fun H => tilt (fam L) κ s N j H)]
    rfl
  rw [ratio]
  set p := W.p with hpW
  have pk : p = (k : ℝ) / ((N - 1 : ℕ) : ℝ) := rfl
  have p0 : 0 < p := W.p_pos
  have p2 : p ≤ 1 / 2 := W.p_le
  have pkN : (k : ℝ) / N ≤ p := by
    rw [pk]; exact div_le_div_of_nonneg_left k0.le D0 (by rw [D1]; linarith)
  have pup : p ≤ 2 * k / N := by
    rw [pk, div_le_div_iff₀ D0 N0, D1]
    have := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2 * (N - 1) by linarith) k0.le
    linarith
  set small : Prop := (k : ℝ) < (N : ℝ) ^ (1 - α) with hsmall
  set R : ℕ := if small then R0 else L + 40 with hR
  set n : ℕ := if small then nS L else 6 with hn
  have RR0 : R ≤ R0 := by
    rw [hR]; split_ifs
    · exact le_rfl
    · rw [hR0]; unfold RS nS; omega
  have LR : L + 40 ≤ R := by
    rw [hR]; split_ifs
    · rw [hR0]; unfold RS nS; omega
    · exact le_rfl
  set Er : ℝ := Err L N k (f = false ∧ small) ω j with hEr
  have Er0 : 0 ≤ Er := Err_nonneg _ _ _ _ _ _
  have Er1 : (k : ℝ) ^ (-2 + ω) ≤ Er := by
    rw [hEr, Err, ← hα]
    have : (0 : ℝ) ≤ (N : ℝ) ^ (-1 - α / 2) := Real.rpow_nonneg N0.le _
    split_ifs
    · have : (0 : ℝ) ≤ (j : ℝ) ^ ω / N := by positivity
      linarith
    · linarith
  have Er2 : (N : ℝ) ^ (-1 - α / 2) ≤ Er := by
    rw [hEr, Err, ← hα]
    have : (0 : ℝ) ≤ (k : ℝ) ^ (-2 + ω) := Real.rpow_nonneg k0.le _
    split_ifs
    · have : (0 : ℝ) ≤ (j : ℝ) ^ ω / N := by positivity
      linarith
    · linarith
  -- size of `V` and of its changes
  have Tb : ∀ (i' : FamIdx L), ∀ H ∈ regs N j, s * |(fam L i').T N j H| ≤ (N : ℝ) ^ (1 + ω) := by
    intro i' H hH
    have g := G i'
    set F := fam L i' with hF
    have T0 : 0 ≤ F.T N j H := by
      rw [F.T_eq g.loop]; exact div_nonneg (cnt_nonneg _ _ _) (by positivity)
    rw [abs_of_nonneg T0]
    have m' : F.m = F.adjL.length := rfl
    have l' : F.l = F.cstL.length := rfl
    have vm := g.vm
    set e : ℕ := F.adjL.length + F.cstL.length + 1 - F.v with he
    have h := cnt_le (e := e) g.conn (show j ≤ N by omega) g.v0 (by omega) (mem_regs.1 hH)
    have den : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by positivity
    have Tle : F.T N j H * ((j : ℝ) ^ e * (N : ℝ) ^ F.z) ≤ N := by
      rw [F.T_eq g.loop, div_mul_eq_mul_div, div_le_iff₀ den, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
      rw [← m', ← l', pow_add]; ring
    have sN : s ≤ (N : ℝ) ^ (1 + ω) := sj.trans (Real.rpow_le_rpow j0.le jN (by linarith))
    by_cases tree' : F.adjL.length + F.cstL.length + 1 = F.v
    · have z : F.z = 1 := by rw [g.zdef, if_pos tree']
      have e0 : e = 0 := by omega
      rw [z, e0, pow_zero, one_mul, pow_one] at Tle
      have : F.T N j H ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) N0
      exact (mul_le_of_le_one_right hs0 this).trans sN
    · have z : F.z = 0 := by rw [g.zdef, if_neg tree']
      have e1 : 1 ≤ e := by omega
      rw [z, pow_zero, mul_one] at Tle
      have Tj : F.T N j H * j ≤ N := (mul_le_mul_of_nonneg_left (le_self_pow₀ j1R (by omega)) T0).trans Tle
      have eq : (N : ℝ) ^ (1 + ω) = (N : ℝ) ^ ω * N := by
        rw [add_comm, Real.rpow_add N0, Real.rpow_one]
      have eqj : (j : ℝ) ^ (1 + ω) = (j : ℝ) ^ ω * j := by
        rw [add_comm, Real.rpow_add j0, Real.rpow_one]
      refine (mul_le_mul_of_nonneg_right sj T0).trans ?_
      rw [eqj, eq, mul_assoc, mul_comm (j : ℝ)]
      exact mul_le_mul (Real.rpow_le_rpow j0.le jN ω0.le) Tj (mul_nonneg T0 j0.le) (Real.rpow_nonneg N0.le _)
  have Vb : ∀ A ∈ regs N k, |s * V (Gf A)| ≤ Cv * (N : ℝ) ^ (1 + ω) := by
    intro A hA
    rw [abs_mul, abs_of_nonneg hs0, hV]
    dsimp only
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs0).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (Γ * (N : ℝ) ^ (1 + ω)) fun i' _ => ?_).trans (le_of_eq ?_)
    · rw [abs_mul, mul_left_comm]
      exact mul_le_mul (hκ i') (Tb i' _ (Gf_reg A hA)) (mul_nonneg hs0 (abs_nonneg _)) hΓ.le
    · rw [card_univ, nsmul_eq_mul, hCv, hnI]; ring
  -- switching a single pattern
  have dT : ∀ (i' : FamIdx L) (q : Fin 4 → Fin N), ∀ H H', H ∈ regs N j → H' ∈ regs N j → Near q H H' →
      |(fam L i').T N j H' - (fam L i').T N j H| ≤ 16 * L / (j : ℝ) ^ 2 := by
    intro i' q H H' hH hH' near
    have g := G i'
    set F := fam L i' with hF
    have m' : F.m = F.adjL.length := rfl
    have l' : F.l = F.cstL.length := rfl
    have vm := g.vm
    have mL := g.mL
    set e : ℕ := F.adjL.length + F.cstL.length + 2 - F.v with he
    have h := cnt_near (e := e) g.conn (show j ≤ N by omega) g.ab (by omega) (mem_regs.1 hH) (mem_regs.1 hH') near
    have den : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by positivity
    have le : |F.T N j H' - F.T N j H| * ((j : ℝ) ^ e * (N : ℝ) ^ F.z) ≤ 16 * L := by
      rw [F.T_eq g.loop, F.T_eq g.loop, ← sub_div, abs_div, abs_of_pos den, div_mul_eq_mul_div, div_le_iff₀ den,
        ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      have : (F.adjL.length : ℝ) ≤ L := by exact_mod_cast (by omega : F.adjL.length ≤ L)
      rw [← m', ← l', pow_add]
      have P : (0 : ℝ) ≤ (j : ℝ) ^ F.m * (N : ℝ) ^ F.l * (N : ℝ) ^ F.z := by positivity
      have := mul_le_mul_of_nonneg_right (show (16 : ℝ) * F.m ≤ 16 * L by rw [m']; linarith) P
      linarith only [this]
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) le
    by_cases tree' : F.adjL.length + F.cstL.length + 1 = F.v
    · have z : F.z = 1 := by rw [g.zdef, if_pos tree']
      have e1 : e = 1 := by omega
      rw [z, e1, pow_one, pow_one, sq]
      exact mul_le_mul_of_nonneg_left jN j0.le
    · have z : F.z = 0 := by rw [g.zdef, if_neg tree']
      have e2 : 2 ≤ e := by omega
      rw [z, pow_zero, mul_one]
      exact pow_le_pow_right₀ j1R e2
  -- the switching on `A`
  have Gf_near : ∀ (q : Fin 4 → Fin N) (A A' : SimpleGraph (Fin N)), Near q A A' → Near q (Gf A) (Gf A') := by
    intro q A A' h u w hs'
    rw [hGf]; dsimp only
    cases f
    · exact h u w hs'
    · simp only [if_true, SimpleGraph.compl_adj, h u w hs']
  have sw_near : ∀ (q : Fin 4 → Fin N) (A : SimpleGraph (Fin N)), Near q A (sw A (q 0) (q 1) (q 2) (q 3)) := by
    intro q A u w h
    have no : ∀ i1 i2 : Fin 4, (∃ t : Fin 8, slot t = (i1, i2)) → ∀ t' : Fin 8, slot t' = (i2, i1) →
        s(u, w) ≠ s(q i1, q i2) := by
      rintro i1 i2 ⟨t, ht⟩ t' ht' c
      rcases Sym2.eq_iff.1 c with ⟨a, b⟩ | ⟨a, b⟩
      · exact h t ⟨by rw [ht]; exact a, by rw [ht]; exact b⟩
      · exact h t' ⟨by rw [ht']; exact a, by rw [ht']; exact b⟩
    have n1 := no 0 1 ⟨0, rfl⟩ 1 rfl
    have n2 := no 2 3 ⟨2, rfl⟩ 3 rfl
    have n3 := no 0 3 ⟨4, rfl⟩ 5 rfl
    have n4 := no 2 1 ⟨6, rfl⟩ 7 rfl
    rw [sw_adj]
    simp only [ne_eq, n1, n2, n3, n4, not_false_eq_true, and_true, or_false]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  have dV : ∀ (q : Fin 4 → Fin N) (A), A ∈ regs N k → Swable A (q 0) (q 1) (q 2) (q 3) →
      W.dlt (q 0) (q 1) (q 2) (q 3) A ≤ 2 * Γ * ∑ i', s * |(fam L i').T N j (Gf (sw A (q 0) (q 1) (q 2) (q 3)))
        - (fam L i').T N j (Gf A)| ∧ W.dlt (q 0) (q 1) (q 2) (q 3) A ≤ 1 / 2 := by
    intro q A hA hsw
    set A' := sw A (q 0) (q 1) (q 2) (q 3) with hA'
    have hA'r : A' ∈ regs N k := mem_regs.2 (sw_isRegular hsw (mem_regs.1 hA))
    have near := Gf_near q A A' (sw_near q A)
    set t : ℝ := s * V (Gf A') - s * V (Gf A) with ht
    have dl : W.dlt (q 0) (q 1) (q 2) (q 3) A = |Real.exp t - 1| := by
      rw [Law.dlt, ht, Real.exp_sub]
    set S := ∑ i', s * |(fam L i').T N j (Gf A') - (fam L i').T N j (Gf A)| with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => mul_nonneg hs0 (abs_nonneg _)
    have tS : |t| ≤ Γ * S := by
      rw [ht, ← mul_sub, abs_mul, abs_of_nonneg hs0, hV]
      dsimp only
      rw [← sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs0).trans ?_
      rw [mul_sum, hS, mul_sum]
      refine sum_le_sum fun i' _ => ?_
      rw [← mul_sub, abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hκ i') (mul_nonneg hs0 (abs_nonneg _))
    have t4 : |t| ≤ 1 / 4 := by
      have each : ∀ i' : FamIdx L, s * |(fam L i').T N j (Gf A') - (fam L i').T N j (Gf A)|
          ≤ 16 * L * (j : ℝ) ^ (-1 + ω) := by
        intro i'
        have h := dT i' q _ _ (Gf_reg A hA) (Gf_reg A' hA'r) near
        refine (mul_le_mul sj h (abs_nonneg _) (Real.rpow_nonneg j0.le _)).trans (le_of_eq ?_)
        have e : (j : ℝ) ^ (1 + ω) = (j : ℝ) ^ (-1 + ω) * (j : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_add j0]; congr 1; push_cast; ring
        rw [e]; field_simp
      have Sb : S ≤ nI * (16 * L * (j : ℝ) ^ (-1 + ω)) := by
        refine (sum_le_card_nsmul _ _ _ fun i' _ => each i').trans (le_of_eq ?_)
        rw [card_univ, nsmul_eq_mul, hnI]
      have := mul_le_mul_of_nonneg_left Sb hΓ.le
      have e : Γ * (nI * (16 * L * (j : ℝ) ^ (-1 + ω))) = 64 * L * Cv * (j : ℝ) ^ (-1 + ω) / 4 := by
        rw [hCv]; ring
      linarith
    have ex := Real.abs_exp_sub_one_le (x := t) (le_trans t4 (by norm_num))
    refine ⟨?_, ?_⟩
    · rw [dl]; refine ex.trans ?_
      have := mul_le_mul_of_nonneg_left tS zero_le_two
      linarith
    · rw [dl]; exact ex.trans (by linarith)
  -- inclusion probabilities
  have incl : W.Incl (R + L) := by
    intro F nd hF
    have le1 : W.Ex (fun A => ∏ e ∈ F, Law.ind A e) ≤ 1 := by
      refine le_trans (W.Ex_mono (g := fun _ => 1) fun A _ => ?_) (le_of_eq (W.Ex_const 1))
      exact prod_le_one₀ (fun _ _ => Law.ind_nonneg _ _) fun _ _ => Law.ind_le_one _ _
    by_cases c : 8 * k ≤ N
    swap
    · refine le1.trans (one_le_pow₀ ?_)
      have : (1 : ℝ) / 8 ≤ (k : ℝ) / N := by
        rw [div_le_div_iff₀ (by norm_num) N0, one_mul]
        have : (N : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : N ≤ 8 * k)
        linarith
      rw [← hpW]; linarith
    have hsw : ∀ H ∈ regs N k, ∀ x y x' y', Swable H x y x' y' → W.w H ≤ 2 * W.w (sw H x y x' y') := by
      intro H hH x y x' y' h
      have d := (dV ![x, y, x', y'] H hH h).2
      have e : W.dlt x y x' y' H ≤ 1 / 2 := d
      rw [Law.dlt, abs_le] at e
      have w0 := W.pos H
      have : (1 : ℝ) / 2 ≤ W.w (sw H x y x' y') / W.w H := by linarith [e.1]
      rw [le_div_iff₀ w0] at this
      linarith
    have hFk : 32 * F.card ≤ N * k := by
      have h1 : F.card ≤ R0 + L := hF.trans (by omega)
      have h2 : 32 * (R0 + L) ≤ N := by
        have : L ≤ R0 := by rw [hR0]; unfold RS; omega
        have : 32 * R0 + 4 * R0 ≤ N := by omega
        have : 8 * L ≤ R0 := by rw [hR0]; unfold RS nS; omega
        omega
      calc 32 * F.card ≤ 32 * (R0 + L) := Nat.mul_le_mul_left _ h1
        _ ≤ N := h2
        _ ≤ N * k := Nat.le_mul_of_pos_right _ (by omega)
    have h := incl_weight (N := N) (k := k) W.w (fun H => (W.pos H).le) (kap := 2) (by norm_num) hsw
      (by omega) hk c F nd hFk
    have eq : W.Ex (fun A => ∏ e ∈ F, Law.ind A e) = (∑ H ∈ withE N k F, W.w H) / W.Z := by
      unfold Law.Ex withE
      rw [sum_filter]
      congr 1
      refine sum_congr rfl fun A _ => ?_
      by_cases h : ∀ e ∈ F, e ∈ A.edgeSet
      · have one : ∏ e ∈ F, Law.ind A e = 1 := prod_eq_one fun e he => if_pos (h e he)
        change W.w A * (∏ e ∈ F, Law.ind A e) = ite _ _ _
        rw [if_pos h, one, mul_one]
      · have zero : ∏ e ∈ F, Law.ind A e = 0 := by
          simp only [not_forall] at h
          obtain ⟨e, he, ne⟩ := h
          exact prod_eq_zero he (if_neg ne)
        change W.w A * (∏ e ∈ F, Law.ind A e) = ite _ _ _
        rw [if_neg h, zero, mul_zero]
    rw [eq, div_le_iff₀ W.Z_pos]
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) W.Z_pos.le)
    rw [← hpW]
    have e : 2 * 2 * (k : ℝ) / N = 4 * ((k : ℝ) / N) := by ring
    rw [e]; linarith
  have inclR : W.Incl R := fun F nd h => incl F nd (by omega)
  -- the norm estimate
  have bad : ∀ θ, θ = 4 * ((N : ℝ) ^ (0.6 : ℝ) + 2) * (1 + Real.log N) + 2 →
      W.Ex (fun A => if GoodN p θ A then 0 else 1) ≤ 1 / (N : ℝ) ^ 4 := by
    intro θ hθ
    have t0 : (0 : ℝ) ≤ (N : ℝ) ^ (0.6 : ℝ) := Real.rpow_nonneg N0.le _
    have h := Ex_bad W hkev (c := Cv * (N : ℝ) ^ (1 + ω)) (θ := (N : ℝ) ^ (0.6 : ℝ)) t0 (fun A hA => by
      have := abs_le.1 (Vb A hA)
      exact ⟨Real.exp_le_exp.2 this.1, Real.exp_le_exp.2 this.2⟩)
    refine le_trans (W.Ex_mono fun A _ => ?_) (h.trans etail)
    by_cases c : DevUV W.p ((N : ℝ) ^ (0.6 : ℝ)) A
    · have : GoodN p θ A := by
        rw [hθ, pk]
        exact good_of_dev (by omega) hk hk2 t0 c
      rw [if_pos this, if_pos c]
    · rw [if_neg c]; split_ifs <;> norm_num
  set θ : ℝ := 4 * ((N : ℝ) ^ (0.6 : ℝ) + 2) * (1 + Real.log N) + 2 with hθ
  have θ0 : 0 ≤ θ := by
    have := Real.log_nonneg N1'
    have := Real.rpow_nonneg N0.le (0.6 : ℝ)
    rw [hθ]; positivity
  have pR : ¬small → ∀ r : ℕ, (N : ℝ) ^ (-(α * r)) ≤ p ^ r := by
    intro c r
    have h1 : (N : ℝ) ^ (-α) ≤ p := by
      refine le_trans ?_ pkN
      rw [le_div_iff₀ N0]
      have : (N : ℝ) ^ (-α) * N = (N : ℝ) ^ (1 - α) := by
        nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add N0]; congr 1; ring
      rw [this]; exact not_lt.1 c
    have := pow_le_pow_left₀ (Real.rpow_nonneg N0.le _) h1 r
    rwa [← Real.rpow_natCast, ← Real.rpow_mul N0.le, neg_mul] at this
  -- **the switching estimate, one pattern at a time**
  have swT : ∀ (i' : FamIdx L) (q : Fin 4 → Fin N), Function.Injective q → ∀ E0 : Finset (Sym2 (Fin N)),
      Law.ND E0 → s(q 0, q 1) ∈ E0 → s(q 2, q 3) ∈ E0 → E0.card ≤ R →
      W.Ex (fun A => (if Swable A (q 0) (q 1) (q 2) (q 3) then (1 : ℝ) else 0) * (∏ e ∈ E0, Law.ind A e)
          * (s * |(fam L i').T N j (Gf (sw A (q 0) (q 1) (q 2) (q 3))) - (fam L i').T N j (Gf A)|))
        ≤ Cδ * p ^ E0.card * Er := by
    intro i' q hq E0 nd0 _ _ hr
    have g := G i'
    set F := fam L i' with hF
    have m' : F.m = F.adjL.length := rfl
    have l' : F.l = F.cstL.length := rfl
    have vm := g.vm
    have mL := g.mL
    have vL := g.vL
    have mLR : (F.adjL.length : ℝ) ≤ L := by exact_mod_cast (by omega : F.adjL.length ≤ L)
    set ind1 : SimpleGraph (Fin N) → ℝ := fun A => if Swable A (q 0) (q 1) (q 2) (q 3) then 1 else 0 with hind1
    set swA : SimpleGraph (Fin N) → SimpleGraph (Fin N) := fun A => sw A (q 0) (q 1) (q 2) (q 3) with hswA
    set dd : SimpleGraph (Fin N) → ℝ := fun A => |F.T N j (Gf (swA A)) - F.T N j (Gf A)| with hdd
    set P0 : SimpleGraph (Fin N) → ℝ := fun A => ∏ e ∈ E0, Law.ind A e with hP0
    have ind10 : ∀ A, 0 ≤ ind1 A := fun A => by rw [hind1]; dsimp only; split_ifs <;> norm_num
    have ind11 : ∀ A, ind1 A ≤ 1 := fun A => by rw [hind1]; dsimp only; split_ifs <;> norm_num
    have P00 : ∀ A, 0 ≤ P0 A := fun A => prod_nonneg fun _ _ => Law.ind_nonneg _ _
    have P01 : ∀ A, P0 A ≤ 1 := fun A => prod_le_one₀ (fun _ _ => Law.ind_nonneg _ _) fun _ _ => Law.ind_le_one _ _
    change W.Ex (fun A => ind1 A * P0 A * (s * dd A)) ≤ Cδ * p ^ E0.card * Er
    have PE : W.Ex P0 ≤ 8 ^ R0 * p ^ E0.card := by
      refine (inclR E0 nd0 hr).trans ?_
      rw [mul_pow, ← hpW]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hr.trans RR0)) (pow_nonneg p0.le _)
    -- the valid switchings
    have data : ∀ A ∈ regs N k, Swable A (q 0) (q 1) (q 2) (q 3) →
        Gf A ∈ regs N j ∧ Gf (swA A) ∈ regs N j ∧ Near q (Gf A) (Gf (swA A)) := by
      intro A hA h
      have h' : swA A ∈ regs N k := mem_regs.2 (sw_isRegular h (mem_regs.1 hA))
      exact ⟨Gf_reg A hA, Gf_reg _ h', Gf_near q A _ (sw_near q A)⟩
    -- a deterministic bound on `s * dd` gives the estimate
    have det : ∀ B : ℝ, 0 ≤ B → (∀ A ∈ regs N k, Swable A (q 0) (q 1) (q 2) (q 3) → s * dd A ≤ B) →
        W.Ex (fun A => ind1 A * P0 A * (s * dd A)) ≤ 8 ^ R0 * p ^ E0.card * B := by
      intro B B0 h
      refine le_trans (W.Ex_mono (g := fun A => B * P0 A) fun A hA => ?_) ?_
      · by_cases c : Swable A (q 0) (q 1) (q 2) (q 3)
        · have i1 : ind1 A = 1 := if_pos c
          rw [i1, one_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (h A hA c) (P00 A)
        · have i0 : ind1 A = 0 := if_neg c
          rw [i0, zero_mul, zero_mul]
          exact mul_nonneg B0 (P00 A)
      · rw [W.Ex_const_mul, mul_comm (8 ^ R0 * p ^ E0.card)]
        exact mul_le_mul_of_nonneg_left PE B0
    have fin : ∀ C : ℝ, C ≤ Cδ → W.Ex (fun A => ind1 A * P0 A * (s * dd A)) ≤ C * p ^ E0.card * Er →
        W.Ex (fun A => ind1 A * P0 A * (s * dd A)) ≤ Cδ * p ^ E0.card * Er := fun C hC h =>
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg p0.le _)) Er0)
    have parts : 0 ≤ 16 * (L : ℝ) * 8 ^ R0 ∧ 0 ≤ Cr1 ∧ 0 ≤ (8 : ℝ) ^ R0 * (16 * L) ∧ 0 ≤ 2 * Cd * 3 ^ L * 8 ^ R0
        ∧ 0 ≤ Cavg := ⟨by positivity, Cr10, by positivity, by positivity, Cavg0⟩
    obtain ⟨pa, pb, pc, pd, pe⟩ := parts
    by_cases big : F.adjL.length + F.cstL.length + F.z ≠ F.v
    · -- at least two more links than vertices
      have z0 : F.z = 0 := by
        by_contra c
        have : F.z = 1 := by have := g.z1; omega
        rw [g.zdef] at this
        split_ifs at this with h
        exact big (by rw [g.zdef, if_pos h]; omega)
      have ge : F.v + 1 ≤ F.adjL.length + F.cstL.length := by
        have : F.adjL.length + F.cstL.length + 1 ≠ F.v := by
          intro c; rw [g.zdef, if_pos c] at z0; omega
        omega
      refine fin (16 * L * 8 ^ R0) (by rw [hCδ]; linarith only [pb, pc, pd, pe]) ?_
      refine (det (16 * L * (k : ℝ) ^ (-2 + ω)) (mul_nonneg (by positivity) (Real.rpow_nonneg k0.le _))
        fun A hA c => ?_).trans ?_
      swap
      · have := mul_le_mul_of_nonneg_left Er1 (show (0 : ℝ) ≤ 16 * L * 8 ^ R0 * p ^ E0.card by positivity)
        linarith only [this]
      obtain ⟨h1, h2, h3⟩ := data A hA c
      set e : ℕ := F.adjL.length + F.cstL.length + 2 - F.v with he
      have h := cnt_near (e := e) g.conn (show j ≤ N by omega) g.ab (by omega) (mem_regs.1 h1) (mem_regs.1 h2) h3
      have den : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by positivity
      have le : dd A * (j : ℝ) ^ 3 ≤ 16 * L := by
        have e3 : 3 ≤ e := by omega
        refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j1R e3) (abs_nonneg _)) ?_
        rw [hdd]; dsimp only
        rw [F.T_eq g.loop, F.T_eq g.loop, ← sub_div, abs_div, abs_of_pos den, div_mul_eq_mul_div, div_le_iff₀ den]
        refine h.trans ?_
        rw [m', l', z0, add_zero]
        have P : (0 : ℝ) ≤ (j : ℝ) ^ F.adjL.length * (N : ℝ) ^ F.cstL.length := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) P
      have dj : dd A ≤ 16 * L / (j : ℝ) ^ 3 := (le_div_iff₀ (by positivity)).2 le
      refine (mul_le_mul sj dj (abs_nonneg _) (Real.rpow_nonneg j0.le _)).trans ?_
      have ee : (j : ℝ) ^ (1 + ω) * (16 * L / (j : ℝ) ^ 3) = 16 * L * (j : ℝ) ^ (-2 + ω) := by
        have e : (j : ℝ) ^ (1 + ω) = (j : ℝ) ^ (-2 + ω) * (j : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast (j : ℝ) 3, ← Real.rpow_add j0]; congr 1; push_cast; ring
        rw [e]; field_simp
      rw [ee]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos k0 kjR (by linarith)) (by positivity)
    push Not at big
    obtain ⟨simp', uc⟩ := g.simple big
    have den : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by positivity
    have ddcnt : ∀ A, dd A = |cnt (Gf (swA A)) F.ea F.eb - cnt (Gf A) F.ea F.eb|
        / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
      intro A
      rw [hdd]; dsimp only
      rw [F.T_eq g.loop, F.T_eq g.loop, ← sub_div, abs_div, abs_of_pos den]
    have zcase : F.z = 0 ∨ F.z = 1 := by have := g.z1; omega
    by_cases sm : small
    · have Rs : R = R0 := by rw [hR, if_pos sm]
      cases hf : f
      · -- range 1
        have jk : j = k := by rw [hf] at hjk; simpa using hjk
        have Gid : ∀ A, Gf A = A := fun A => by rw [hGf]; simp [hf]
        have Er3 : (j : ℝ) ^ ω / N ≤ Er := by
          rw [hEr, Err, if_pos ⟨hf, sm⟩]
          have : (0 : ℝ) ≤ (k : ℝ) ^ (-2 + ω) := Real.rpow_nonneg k0.le _
          have : (0 : ℝ) ≤ (N : ℝ) ^ (-1 - alph L / 2) := Real.rpow_nonneg N0.le _
          linarith
        rcases zcase with z0 | z1
        swap
        · -- trees
          have tr : F.adjL.length + F.cstL.length + 1 = F.v := by
            rw [g.zdef] at z1; split_ifs at z1 with h
            exact h
          refine fin (8 ^ R0 * (16 * L)) (by rw [hCδ]; linarith only [pa, pb, pd, pe]) ?_
          refine (det (16 * L * ((j : ℝ) ^ ω / N)) (by positivity) fun A hA c => ?_).trans ?_
          swap
          · have := mul_le_mul_of_nonneg_left Er3 (show (0 : ℝ) ≤ 8 ^ R0 * (16 * L) * p ^ E0.card by positivity)
            linarith only [this]
          obtain ⟨h1, h2, h3⟩ := data A hA c
          have h := cnt_near (e := 1) g.conn (show j ≤ N by omega) g.ab (by omega) (mem_regs.1 h1)
            (mem_regs.1 h2) h3
          have le : dd A ≤ 16 * L / (j * N) := by
            rw [ddcnt, div_le_div_iff₀ den (mul_pos j0 N0), z1]
            rw [pow_one] at h
            have := mul_le_mul_of_nonneg_right h N0.le
            have P : (0 : ℝ) ≤ (j : ℝ) ^ F.m * (N : ℝ) ^ F.l * N := by positivity
            have c' := mul_le_mul_of_nonneg_right (show (16 : ℝ) * F.adjL.length ≤ 16 * L by linarith) P
            simp only [Pattern.m, Pattern.l, pow_succ] at this c' ⊢
            linarith only [this, c']
          refine (mul_le_mul sj le (abs_nonneg _) (Real.rpow_nonneg j0.le _)).trans (le_of_eq ?_)
          have e : (j : ℝ) ^ (1 + ω) = (j : ℝ) ^ ω * j := by
            rw [add_comm, Real.rpow_add j0, Real.rpow_one]
          rw [e]; field_simp
        -- one cycle
        have ev : F.adjL.length + F.cstL.length = F.v := by omega
        set Nm : Finset (Fin N) := univ.image q ∪ Law.Vs E0 with hNm
        have cNm : Nm.card ≤ 4 + 2 * R0 := by
          refine (card_union_le _ _).trans (add_le_add ?_ ?_)
          · exact card_image_le.trans (by simp)
          · exact (Law.card_Vs_le E0).trans (Nat.mul_le_mul_left _ (hr.trans RR0))
        have qNm : ∀ t, q t ∈ Nm := fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
        set kept : (Fin F.v → Fin N) → Finset (Fin F.adjL.length) := fun φ =>
          univ.filter fun k' => φ (F.ea k') ∉ Nm ∨ φ (F.eb k') ∉ Nm with hkept
        set hit : (Fin F.v → Fin N) → Fin F.adjL.length → Fin 8 → Prop := fun φ k' t =>
          φ (F.ea k') = q (slot t).1 ∧ φ (F.eb k') = q (slot t).2 with hhit
        set X : SimpleGraph (Fin N) → ℝ := fun A => ∑ φ ∈ injs F.v N, ∑ k', ∑ t : Fin 8,
          if hit φ k' t then ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) else 0 with hX
        have keptle : ∀ A φ, 0 ≤ ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) := fun A φ =>
          prod_nonneg fun _ _ => adjI_nonneg _ _ _
        have X0 : ∀ A, 0 ≤ X A := fun A => sum_nonneg fun φ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
          split_ifs
          exacts [keptle A φ, le_rfl]
        have dX : ∀ A ∈ regs N k, Swable A (q 0) (q 1) (q 2) (q 3) →
            |cnt (swA A) F.ea F.eb - cnt A F.ea F.eb| ≤ X A := by
          intro A _ _
          unfold cnt
          rw [← sum_sub_distrib, hX]
          dsimp only
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ?_)
          have same : ∀ k'' ∈ kept φ, adjI (swA A) (φ (F.ea k'')) (φ (F.eb k''))
              = adjI A (φ (F.ea k'')) (φ (F.eb k'')) := by
            intro k'' hk''
            have out := (mem_filter.1 hk'').2
            unfold adjI
            refine if_congr (sw_near q A _ _ fun t c => ?_) rfl rfl
            rcases out with o | o
            · exact o (c.1 ▸ qNm _)
            · exact o (c.2 ▸ qNm _)
          by_cases ex : ∃ k' t, hit φ k' t
          · obtain ⟨k', t, h⟩ := ex
            have le : ∀ H : SimpleGraph (Fin N), ∏ k'', adjI H (φ (F.ea k'')) (φ (F.eb k''))
                ≤ ∏ k'' ∈ kept φ, adjI H (φ (F.ea k'')) (φ (F.eb k'')) := fun H =>
              prod_univ_le _ _ (fun _ => adjI_nonneg _ _ _) (fun _ => adjI_le _ _ _)
            have le' : ∏ k'', adjI (swA A) (φ (F.ea k'')) (φ (F.eb k''))
                ≤ ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) := by
              refine (le (swA A)).trans (le_of_eq (prod_congr rfl same))
            have nn : ∀ k' t, 0 ≤ (if hit φ k' t then ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) else 0) := by
              intro k' t; split_ifs
              exacts [keptle A φ, le_rfl]
            have big' : (∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')))
                ≤ ∑ k', ∑ t : Fin 8, (if hit φ k' t then
                  ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) else 0) := by
              refine le_trans (le_of_eq (show _ = (if hit φ k' t then
                ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) else (0 : ℝ)) from (if_pos h).symm)) ?_
              exact (single_le_sum (fun t _ => nn k' t) (mem_univ t)).trans
                (single_le_sum (f := fun k' => ∑ t : Fin 8, if hit φ k' t then
                  ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) else 0)
                  (fun k' _ => sum_nonneg fun t _ => nn k' t) (mem_univ k'))
            refine le_trans ?_ big'
            have p0' : ∀ H : SimpleGraph (Fin N), 0 ≤ ∏ k'', adjI H (φ (F.ea k'')) (φ (F.eb k'')) :=
              fun H => prod_nonneg fun _ _ => adjI_nonneg _ _ _
            have := le A
            have := p0' A
            have := p0' (swA A)
            rw [abs_le]; constructor <;> linarith
          · have eq : ∏ k'', adjI (swA A) (φ (F.ea k'')) (φ (F.eb k''))
                = ∏ k'', adjI A (φ (F.ea k'')) (φ (F.eb k'')) := by
              refine prod_congr rfl fun k'' _ => ?_
              unfold adjI
              exact if_congr (sw_near q A _ _ fun t c => ex ⟨k'', t, c⟩) rfl rfl
            rw [eq, sub_self, abs_zero]
            refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
            split_ifs
            exacts [keptle A φ, le_rfl]
        -- the expectation of one term
        have term : ∀ φ ∈ injs F.v N, W.Ex (fun A => P0 A * ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')))
            ≤ 8 ^ (R0 + L) * p ^ (E0.card + (kept φ).card) := by
          intro φ hφ
          have inj := mem_injs.1 hφ
          set Im : Finset (Sym2 (Fin N)) := (kept φ).image fun k'' => s(φ (F.ea k''), φ (F.eb k'')) with hIm
          have imj : Set.InjOn (fun k'' => s(φ (F.ea k''), φ (F.eb k''))) (kept φ) := by
            intro a _ b _ e
            refine simp' a b (Sym2.map.injective inj ?_)
            simpa using e
          have cIm : Im.card = (kept φ).card := card_image_of_injOn imj
          have dis : Disjoint E0 Im := by
            rw [disjoint_left]
            intro e he hi
            obtain ⟨k'', hk'', rfl⟩ := mem_image.1 hi
            have out := (mem_filter.1 hk'').2
            have m1 : φ (F.ea k'') ∈ Nm := mem_union_right _ (Law.mem_Vs.2 ⟨_, he, Sym2.mem_mk_left _ _⟩)
            have m2 : φ (F.eb k'') ∈ Nm := mem_union_right _ (Law.mem_Vs.2 ⟨_, he, Sym2.mem_mk_right _ _⟩)
            exact out.elim (fun o => o m1) (fun o => o m2)
          have ndU : Law.ND (E0 ∪ Im) := by
            intro e he
            rcases mem_union.1 he with he | he
            · exact nd0 e he
            obtain ⟨k'', _, rfl⟩ := mem_image.1 he
            exact fun c => g.ab k'' (inj (Sym2.mk_isDiag_iff.1 c))
          have eq : ∀ A : SimpleGraph (Fin N), P0 A * ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k''))
              = ∏ e ∈ E0 ∪ Im, Law.ind A e := by
            intro A
            rw [prod_union dis, hIm, prod_image imj]
            congr 1
          have cU : (E0 ∪ Im).card = E0.card + (kept φ).card := by
            rw [card_union_of_disjoint dis, cIm]
          have small' : (E0 ∪ Im).card ≤ R + L := by
            have : (kept φ).card ≤ F.adjL.length := by simpa using card_le_univ (kept φ)
            omega
          simp only [eq]
          refine (incl _ ndU small').trans ?_
          rw [mul_pow, ← hpW, cU]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (pow_nonneg p0.le _)
          omega
        -- the sum over the maps
        set Q : ℝ := 1 / (j * N) + 1 / (j : ℝ) ^ 3 with hQ
        have Q0 : 0 ≤ Q := by positivity
        have kc : ∀ (k' : Fin F.adjL.length) (t : Fin 8),
            ∑ φ ∈ (injs F.v N).filter (fun φ => hit φ k' t), p ^ (kept φ).card
              ≤ 2 ^ F.v * (2 ^ F.m * (4 + 2 * R0) ^ F.v) * p ^ 0 * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q) := by
          intro k' t
          rw [pow_zero, mul_one]
          set Sf : (Fin F.v → Fin N) → Finset (Fin F.v) := fun φ => univ.filter fun x => φ x ∈ Nm with hSf
          rw [← sum_fiberwise_of_maps_to (s := (injs F.v N).filter fun φ => hit φ k' t)
            (t := (univ : Finset (Fin F.v)).powerset) (g := Sf)
            (fun φ _ => mem_powerset.2 (subset_univ _))]
          refine (sum_le_card_nsmul _ _ (2 ^ F.m * (4 + 2 * R0) ^ F.v * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q))
            fun S _ => ?_).trans (le_of_eq (by
              rw [card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))
          set C := ((injs F.v N).filter fun φ => hit φ k' t).filter fun φ => Sf φ = S with hC
          rcases C.eq_empty_or_nonempty with h | ⟨φ0, h0⟩
          · rw [h, sum_empty]; positivity
          have mem : ∀ φ ∈ C, Function.Injective φ ∧ hit φ k' t ∧ Sf φ = S := by
            intro φ hφ
            rw [hC, mem_filter, mem_filter, mem_injs] at hφ
            exact ⟨hφ.1.1, hφ.1.2, hφ.2⟩
          have inS : ∀ φ ∈ C, ∀ x, x ∈ S ↔ φ x ∈ Nm := by
            intro φ hφ x
            rw [← (mem φ hφ).2.2, hSf, mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
          have aS : F.ea k' ∈ S := (inS φ0 h0 _).2 ((mem φ0 h0).2.1.1 ▸ qNm _)
          have bS : F.eb k' ∈ S := (inS φ0 h0 _).2 ((mem φ0 h0).2.1.2 ▸ qNm _)
          have S2 : 2 ≤ S.card := by
            have := card_le_card (show ({F.ea k', F.eb k'} : Finset _) ⊆ S by
              intro x hx
              rcases mem_insert.1 hx with rfl | hx
              exacts [aS, mem_singleton.1 hx ▸ bS])
            rwa [card_pair (g.ab k')] at this
          have Sv : S.card ≤ F.v := by simpa using card_le_univ S
          -- the links inside `S`
          set inside : Finset (Fin F.adjL.length) := univ.filter fun k'' => F.ea k'' ∈ S ∧ F.eb k'' ∈ S with hins
          set fm : ℕ := if S.card = 2 then 1 else S.card with hfm
          have insb : inside.card ≤ fm := by
            rw [hfm]
            split_ifs with c
            · have Sab : S = {F.ea k', F.eb k'} := by
                refine (eq_of_subset_of_card_le ?_ (by rw [card_pair (g.ab k'), c])).symm
                intro x hx
                rcases mem_insert.1 hx with rfl | hx
                exacts [aS, mem_singleton.1 hx ▸ bS]
              refine card_le_one.2 fun a ha b hb => ?_
              have one : ∀ a ∈ inside, s(F.ea a, F.eb a) = s(F.ea k', F.eb k') := by
                intro a ha
                have h := (mem_filter.1 ha).2
                rw [Sab] at h
                simp only [mem_insert, mem_singleton] at h
                rcases h with ⟨x | x, y | y⟩
                · exact absurd (x.trans y.symm) (g.ab a)
                · rw [x, y]
                · rw [x, y, Sym2.eq_swap]
                · exact absurd (x.trans y.symm) (g.ab a)
              exact simp' a b ((one a ha).trans (one b hb).symm)
            · have h1 : inside.card + F.v ≤ F.adjL.length + F.cstL.length + S.card := by
                rw [hins]; exact links_in g.conn S ⟨_, aS⟩
              have h2 : F.adjL.length + F.cstL.length = F.v := ev
              omega
          have keq : ∀ φ ∈ C, (kept φ).card = F.m - inside.card := by
            intro φ hφ
            have e1 : kept φ = univ.filter fun k'' => ¬(F.ea k'' ∈ S ∧ F.eb k'' ∈ S) := by
              refine filter_congr fun k'' _ => ?_
              rw [inS φ hφ, inS φ hφ, not_and_or]
            have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin F.adjL.length)))
              (fun k'' => F.ea k'' ∈ S ∧ F.eb k'' ∈ S)
            rw [card_univ, Fintype.card_fin, ← e1] at h2
            have h3 : inside.card = (univ.filter fun k'' => F.ea k'' ∈ S ∧ F.eb k'' ∈ S).card := by
              rw [hins]
            have h4 : F.m = F.adjL.length := rfl
            omega
          have insm : inside.card ≤ F.m := by rw [m']; simpa using card_le_univ inside
          have Cc : C.card ≤ (4 + 2 * R0) ^ F.v * N ^ (F.v - S.card) := by
            set T : Finset (Fin F.v) := S \ {F.ea k', F.eb k'} with hT
            have sub : C ⊆ Fintype.piFinset fun x => if x = F.ea k' then {q (slot t).1}
                else if x = F.eb k' then {q (slot t).2} else if x ∈ S then Nm else univ := by
              intro φ hφ
              rw [Fintype.mem_piFinset]
              intro x
              split_ifs with c1 c2 c3
              · rw [mem_singleton, c1]; exact (mem φ hφ).2.1.1
              · rw [mem_singleton, c2]; exact (mem φ hφ).2.1.2
              · exact (inS φ hφ x).1 c3
              · exact mem_univ _
            refine (card_le_card sub).trans ?_
            rw [Fintype.card_piFinset]
            have each : ∀ x : Fin F.v, (if x = F.ea k' then ({q (slot t).1} : Finset (Fin N))
                  else if x = F.eb k' then {q (slot t).2} else if x ∈ S then Nm else univ).card
                ≤ (if x ∈ S then 4 + 2 * R0 else 1) * (if x ∈ S then 1 else N) := by
              intro x
              split_ifs with c1 c2 c3 <;> first
                | (rw [card_singleton]; omega)
                | (exfalso; rw [c1] at *; contradiction)
                | (exfalso; rw [c2] at *; contradiction)
                | (simpa using cNm)
                | simp
            refine (prod_le_prod' fun x _ => each x).trans ?_
            rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
            have e2 : ∏ x : Fin F.v, (if x ∈ S then 1 else N) = N ^ (F.v - S.card) := by
              rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, filter_mem_eq_inter, univ_inter,
                card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            rw [e2]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) Sv)
          have pj : p ≤ 2 * ((j : ℝ) / N) := by
            rw [jk, ← mul_div_assoc]; exact pup
          have jNr : 1 ≤ (N : ℝ) / j := by rw [le_div_iff₀ j0, one_mul]; exact jN
          have main : (N : ℝ) ^ (F.v - S.card) * p ^ (F.m - inside.card) ≤ 2 ^ F.m * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q) := by
            have ml : F.m + F.l = F.v := by rw [m', l']; exact ev
            have h1 : p ^ (F.m - inside.card) ≤ 2 ^ F.m * ((j : ℝ) / N) ^ (F.m - inside.card) := by
              refine (pow_le_pow_left₀ p0.le pj _).trans ?_
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) (by positivity)
            have h2 : (N : ℝ) ^ (F.v - S.card) * ((j : ℝ) / N) ^ (F.m - inside.card)
                = (j : ℝ) ^ F.m * (N : ℝ) ^ F.l * (((N : ℝ) / j) ^ inside.card / (N : ℝ) ^ S.card) := by
              have a1 : (j : ℝ) ^ F.m = (j : ℝ) ^ (F.m - inside.card) * (j : ℝ) ^ inside.card := by
                rw [← pow_add, Nat.sub_add_cancel insm]
              have a2 : (N : ℝ) ^ F.v = (N : ℝ) ^ (F.v - S.card) * (N : ℝ) ^ S.card := by
                rw [← pow_add, Nat.sub_add_cancel Sv]
              have a3 : (N : ℝ) ^ (F.m - inside.card) * (N : ℝ) ^ inside.card * (N : ℝ) ^ F.l = (N : ℝ) ^ F.v := by
                rw [← pow_add, Nat.sub_add_cancel insm, ← pow_add, ml]
              rw [a2] at a3
              rw [div_pow, div_pow, a1]
              field_simp
              linear_combination (-1) * a3
            have h3 : ((N : ℝ) / j) ^ inside.card / (N : ℝ) ^ S.card ≤ Q := by
              refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ jNr insb) (by positivity)) ?_
              rw [hfm, hQ]
              split_ifs with c
              · rw [c, pow_one]
                have : (N : ℝ) / j / (N : ℝ) ^ 2 = 1 / (j * N) := by field_simp
                rw [this]
                exact le_add_of_nonneg_right (by positivity)
              · have : ((N : ℝ) / j) ^ S.card / (N : ℝ) ^ S.card = 1 / (j : ℝ) ^ S.card := by
                  rw [div_pow]; field_simp
                rw [this]
                refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
                exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ j1R (by omega))
            refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
            rw [mul_left_comm, h2]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
          have CcR : (C.card : ℝ) ≤ (4 + 2 * R0) ^ F.v * (N : ℝ) ^ (F.v - S.card) := by exact_mod_cast Cc
          rw [sum_congr rfl fun φ hφ => by rw [keq φ hφ], sum_const, nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right CcR (pow_nonneg p0.le _)).trans ?_
          rw [mul_assoc]
          refine (mul_le_mul_of_nonneg_left main (by positivity)).trans (le_of_eq (by ring))
        have EX : W.Ex (fun A => P0 A * X A) ≤ 8 ^ (R0 + L) * p ^ E0.card
            * (F.m * 8 * (2 ^ F.v * (2 ^ F.m * (4 + 2 * R0) ^ F.v) * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q))) := by
          have e1 : W.Ex (fun A => P0 A * X A) = ∑ k', ∑ t : Fin 8, ∑ φ ∈ (injs F.v N).filter (fun φ => hit φ k' t),
              W.Ex (fun A => P0 A * ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k''))) := by
            have pt : ∀ A, P0 A * X A = ∑ k', ∑ t : Fin 8, ∑ φ ∈ (injs F.v N).filter (fun φ => hit φ k' t),
                P0 A * ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')) := by
              intro A
              rw [hX]; dsimp only
              rw [mul_sum]
              simp only [mul_sum, mul_ite, mul_zero]
              rw [sum_comm]
              refine sum_congr rfl fun k' _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun t _ => (sum_filter _ _).symm
            simp only [pt, W.Ex_sum]
          rw [e1]
          have each : ∀ (k' : Fin F.adjL.length) (t : Fin 8), ∑ φ ∈ (injs F.v N).filter (fun φ => hit φ k' t),
              W.Ex (fun A => P0 A * ∏ k'' ∈ kept φ, adjI A (φ (F.ea k'')) (φ (F.eb k'')))
              ≤ 8 ^ (R0 + L) * p ^ E0.card
                * (2 ^ F.v * (2 ^ F.m * (4 + 2 * R0) ^ F.v) * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q)) := by
            intro k' t
            refine (sum_le_sum fun φ hφ => term φ (mem_filter.1 hφ).1).trans ?_
            have h := kc k' t
            rw [pow_zero, mul_one] at h
            simp only [pow_add p, ← mul_assoc]
            rw [← mul_sum]
            refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))
          refine (sum_le_sum fun k' _ => sum_le_sum fun t _ => each k' t).trans (le_of_eq ?_)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← m']; push_cast; ring
        -- conclusion of range 1
        have step : W.Ex (fun A => ind1 A * P0 A * (s * dd A))
            ≤ s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) * W.Ex (fun A => P0 A * X A) := by
          rw [← W.Ex_const_mul]
          refine W.Ex_mono fun A hA => ?_
          by_cases c : Swable A (q 0) (q 1) (q 2) (q 3)
          · have i1 : ind1 A = 1 := if_pos c
            have h := dX A hA c
            rw [i1, one_mul, ddcnt, Gid, Gid]
            have : P0 A * (s * (|cnt (swA A) F.ea F.eb - cnt A F.ea F.eb| / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z))))
                = s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) * (P0 A * |cnt (swA A) F.ea F.eb - cnt A F.ea F.eb|) := by
              ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (P00 A)) (div_nonneg hs0 den.le)
          · have i0 : ind1 A = 0 := if_neg c
            rw [i0, zero_mul, zero_mul]
            exact mul_nonneg (div_nonneg hs0 den.le) (mul_nonneg (P00 A) (X0 A))
        refine fin Cr1 (by rw [hCδ]; linarith only [pa, pc, pd, pe]) ?_
        refine (step.trans (mul_le_mul_of_nonneg_left EX (div_nonneg hs0 den.le))).trans ?_
        have sQ : s * Q ≤ 2 * Er := by
          have h1 : s * Q ≤ (j : ℝ) ^ (1 + ω) * Q := mul_le_mul_of_nonneg_right sj Q0
          have e : (j : ℝ) ^ (1 + ω) * Q = (j : ℝ) ^ ω / N + (j : ℝ) ^ (-2 + ω) := by
            have a : (j : ℝ) ^ (1 + ω) = (j : ℝ) ^ ω * j := by
              rw [add_comm, Real.rpow_add j0, Real.rpow_one]
            have b : (j : ℝ) ^ (-2 + ω) = (j : ℝ) ^ ω / (j : ℝ) ^ 2 := by
              rw [add_comm, Real.rpow_add j0, Real.rpow_neg j0.le]
              rw [show (j : ℝ) ^ (2 : ℝ) = (j : ℝ) ^ 2 from Real.rpow_two _]
              rw [div_eq_mul_inv]
            rw [hQ, a, b]; field_simp
          have c : (j : ℝ) ^ (-2 + ω) ≤ Er := by
            refine le_trans (le_of_eq ?_) Er1
            rw [jk]
          linarith
        have cst : 8 ^ (R0 + L) * (F.m * 8 * (2 ^ F.v * (2 ^ F.m * (4 + 2 * (R0 : ℝ)) ^ F.v))) * 2 ≤ Cr1 := by
          have h1 : (F.m : ℝ) ≤ L := by rw [m']; exact mLR
          have h2 : (2 : ℝ) ^ F.v ≤ 2 ^ (L + 1) := pow_le_pow_right₀ one_le_two vL
          have h3 : (2 : ℝ) ^ F.m ≤ 2 ^ L := pow_le_pow_right₀ one_le_two (by omega)
          have h4 : (4 + 2 * (R0 : ℝ)) ^ F.v ≤ (4 + 2 * R0) ^ (L + 1) :=
            pow_le_pow_right₀ (by have : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _; linarith) vL
          have e : (8 : ℝ) ^ (R0 + L) * (L * 8 * (2 ^ (L + 1) * (2 ^ L * (4 + 2 * (R0 : ℝ)) ^ (L + 1)))) * 2
              = 8 ^ (R0 + L) * (8 * L * 2 ^ (2 * L + 1) * (4 + 2 * R0) ^ (L + 1)) * 2 := by
            rw [show 2 * L + 1 = (L + 1) + L by omega, pow_add]; ring
          have le : (8 : ℝ) ^ (R0 + L) * (F.m * 8 * (2 ^ F.v * (2 ^ F.m * (4 + 2 * (R0 : ℝ)) ^ F.v))) * 2
              ≤ 8 ^ (R0 + L) * (8 * L * 2 ^ (2 * L + 1) * (4 + 2 * R0) ^ (L + 1)) * 2 := by
            rw [← e]; gcongr
          exact le
        have e : s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) * (8 ^ (R0 + L) * p ^ E0.card
              * (F.m * 8 * (2 ^ F.v * (2 ^ F.m * (4 + 2 * R0) ^ F.v) * ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l * Q))))
            = 8 ^ (R0 + L) * (F.m * 8 * (2 ^ F.v * (2 ^ F.m * (4 + 2 * (R0 : ℝ)) ^ F.v))) * p ^ E0.card * (s * Q) := by
          rw [z0, add_zero]; field_simp
        rw [e]
        refine (mul_le_mul_of_nonneg_left sQ (by positivity)).trans ?_
        have := mul_le_mul_of_nonneg_right cst (mul_nonneg (pow_nonneg p0.le E0.card) Er0)
        linarith only [this]
      · -- range 2
        have jk : j = N - 1 - k := by rw [hf] at hjk; simpa using hjk
        have j3 : (N : ℝ) / 3 ≤ j := by
          have : N ≤ 3 * j := by omega
          have : (N : ℝ) ≤ 3 * j := by exact_mod_cast this
          linarith
        have Gc : ∀ A, Gf A = Aᶜ := fun A => by rw [hGf]; simp [hf]
        have bnd : ∀ A ∈ regs N k, Swable A (q 0) (q 1) (q 2) (q 3) →
            s * dd A ≤ 2 * Cd * 3 ^ L * (N : ℝ) ^ (-1 - α / 2) := by
          intro A hA c
          obtain ⟨h1, h2, h3⟩ := data A hA c
          have hA' : swA A ∈ regs N k := mem_regs.2 (sw_isRegular c (mem_regs.1 hA))
          set z : SimpleGraph (Fin N) → Fin N → Fin N → ℝ := fun B u w => if u = w then 0 else -adjI B u w with hz
          have zle : ∀ B u w, |z B u w| ≤ 1 := by
            intro B u w
            rw [hz]; dsimp only
            have := adjI_nonneg B u w
            have := adjI_le B u w
            split_ifs
            · simp
            · rw [abs_neg, abs_le]; constructor <;> linarith
          have expr : ∀ B : SimpleGraph (Fin N), cnt Bᶜ F.ea F.eb
              = ∑ φ ∈ injs F.v N, ∏ k', (1 + z B (φ (F.ea k')) (φ (F.eb k'))) := by
            intro B
            refine sum_congr rfl fun φ hφ => prod_congr rfl fun k' _ => ?_
            have ne : φ (F.ea k') ≠ φ (F.eb k') := fun e => g.ab k' (mem_injs.1 hφ e)
            rw [hz]; dsimp only
            rw [if_neg ne]
            unfold adjI
            rw [SimpleGraph.compl_adj]
            by_cases a : B.Adj (φ (F.ea k')) (φ (F.eb k'))
            · rw [if_neg (fun h => h.2 a), if_pos a]; ring
            · rw [if_pos ⟨ne, a⟩, if_neg a]; ring
          have near := sw_near q A
          have zsum : ∑ u, ∑ w, (z (swA A) u w - z A u w) = 0 := by
            have row : ∀ B ∈ regs N k, ∀ u, ∑ w, z B u w = -(k : ℝ) := by
              intro B hB u
              have e : ∀ w, z B u w = -adjI B u w := by
                intro w
                rw [hz]; dsimp only
                split_ifs with c'
                · rw [c']; unfold adjI; rw [if_neg (B.irrefl), neg_zero]
                · rfl
              simp only [e, sum_neg_distrib]
              congr 1
              unfold adjI
              rw [sum_boole]
              have : univ.filter (B.Adj u) = nb B u := by ext; simp [mem_nb]
              rw [this, isRegular_iff_nb.1 (mem_regs.1 hB) u]
            simp only [sum_sub_distrib, row _ hA', row _ hA, sub_self, sum_const_zero]
          have db := delta_bound (N := N) (a := F.ea) (b := F.eb) g.ab simp' hq (by omega) (z A) (z (swA A))
            (zle A) (zle (swA A)) (fun u w h => by
              rw [hz]; dsimp only
              have := near u w h
              unfold adjI
              rw [if_congr this rfl rfl])
            (fun u => by rw [hz]; simp) zsum (c := 1) (by simp) (B := 0) le_rfl
          rw [← expr, ← expr] at db
          have Om_le : ∀ K : Finset (Fin F.adjL.length), ∀ k1 ∈ K, 2 ≤ K.card → ∀ u w,
              |Om (z A) F.ea F.eb K k1 u w| ≤ k * (N : ℝ) ^ (F.v - 3) := by
            intro K k1 hk1 hK u w
            exact Om_sparse simp' g.ab (z A) (zle A) A (Δ := k)
              (fun u => (isRegular_iff_nb.1 (mem_regs.1 hA) u).le)
              (fun u w ne na => by rw [hz]; dsimp only; rw [if_neg ne]; unfold adjI; rw [if_neg na, neg_zero])
              hk1 hK u w
          have cntb : |cnt (swA A)ᶜ F.ea F.eb - cnt Aᶜ F.ea F.eb| ≤ Cd * (k + 1) * (N : ℝ) ^ (F.v - 3) := by
            refine db.trans ?_
            have each : ∀ K ∈ (univ : Finset (Fin F.adjL.length)).powerset.filter (fun K => 2 ≤ K.card),
                (∑ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q (slot t).1) (q (slot t).2)|)
                  + (2 + 2 * (F.adjL.length : ℝ)) * (F.adjL.length * F.adjL.length * (256 * (N : ℝ) ^ (F.v - 3)))
                ≤ (16 * L + (2 + 2 * L) * (L * L * 256)) * (k + 1) * (N : ℝ) ^ (F.v - 3) := by
              intro K hK
              have K2 := (mem_filter.1 hK).2
              have Kc : (K.card : ℝ) ≤ L := by
                have : K.card ≤ F.adjL.length := by simpa using card_le_univ K
                exact_mod_cast (by omega : K.card ≤ L)
              have s1 : (∑ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q (slot t).1) (q (slot t).2)|)
                  ≤ 16 * L * (k * (N : ℝ) ^ (F.v - 3)) := by
                have inner : ∀ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q (slot t).1) (q (slot t).2)|
                    ≤ 16 * (k * (N : ℝ) ^ (F.v - 3)) := by
                  intro k1 hk1
                  refine (sum_le_card_nsmul _ _ (2 * (k * (N : ℝ) ^ (F.v - 3))) fun t _ =>
                    mul_le_mul_of_nonneg_left (Om_le K k1 hk1 K2 _ _) zero_le_two).trans (le_of_eq ?_)
                  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
                refine (sum_le_card_nsmul _ _ _ inner).trans ?_
                rw [nsmul_eq_mul]
                have := mul_le_mul_of_nonneg_right Kc (show (0 : ℝ) ≤ 16 * (k * (N : ℝ) ^ (F.v - 3)) by positivity)
                linarith only [this]
              have s2 : (2 + 2 * (F.adjL.length : ℝ)) * (F.adjL.length * F.adjL.length * (256 * (N : ℝ) ^ (F.v - 3)))
                  ≤ (2 + 2 * L) * (L * L * 256) * (N : ℝ) ^ (F.v - 3) := by
                have e : (2 + 2 * (L : ℝ)) * (L * L * 256) * (N : ℝ) ^ (F.v - 3)
                    = (2 + 2 * L) * (L * L * (256 * (N : ℝ) ^ (F.v - 3))) := by ring
                rw [e]; gcongr
              have P : (0 : ℝ) ≤ (N : ℝ) ^ (F.v - 3) := by positivity
              have x1 : (0 : ℝ) ≤ 16 * L * (N : ℝ) ^ (F.v - 3) := by positivity
              have x2 : (0 : ℝ) ≤ (2 + 2 * L) * (L * L * 256) * (N : ℝ) ^ (F.v - 3) * k := by positivity
              linarith only [s1, s2, x1, x2]
            refine (sum_le_card_nsmul _ _ _ each).trans ?_
            rw [nsmul_eq_mul]
            have cnt2 : (((univ : Finset (Fin F.adjL.length)).powerset.filter (fun K => 2 ≤ K.card)).card : ℝ)
                ≤ 2 ^ L := by
              have : ((univ : Finset (Fin F.adjL.length)).powerset.filter (fun K => 2 ≤ K.card)).card ≤ 2 ^ L := by
                refine (card_filter_le _ _).trans ?_
                rw [card_powerset, card_univ, Fintype.card_fin]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            refine (mul_le_mul_of_nonneg_right cnt2 (by positivity)).trans (le_of_eq ?_)
            rw [hCd]; ring
          have vsum : F.m + (F.l + F.z) = F.v := by rw [m', l']; omega
          have dle : dd A ≤ Cd * 3 ^ L * (k + 1) / (N : ℝ) ^ 3 := by
            rw [ddcnt, Gc, Gc, div_le_div_iff₀ den (by positivity)]
            have h4 : (N : ℝ) ^ F.v ≤ 3 ^ L * ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
              rw [← vsum, pow_add]
              have a : (N : ℝ) ^ F.m ≤ 3 ^ L * (j : ℝ) ^ F.m := by
                have b : (N : ℝ) ^ F.m ≤ (3 * j) ^ F.m := pow_le_pow_left₀ N0.le (by linarith) _
                rw [mul_pow] at b
                exact b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                  (by positivity))
              have := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ (N : ℝ) ^ (F.l + F.z) by positivity)
              linarith only [this]
            have h5 : (N : ℝ) ^ (F.v - 3) * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ F.v ∨ F.adjL.length ≤ 1 := by
              by_cases c' : F.adjL.length ≤ 1
              · exact Or.inr c'
              refine Or.inl ?_
              have : 3 ≤ F.v := by
                obtain ⟨a, b, ab⟩ : ∃ a b : Fin F.adjL.length, a ≠ b :=
                  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
                exact (three_le g.ab simp' ab).trans ((card_le_univ _).trans (by simp))
              rw [← pow_add, Nat.sub_add_cancel this]
            rcases h5 with h5 | h5
            · have := mul_le_mul_of_nonneg_right cntb (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity)
              refine this.trans ?_
              have := mul_le_mul_of_nonneg_left (h5.trans h4) (show (0 : ℝ) ≤ Cd * (k + 1) by positivity)
              linarith only [this]
            · -- at most one adjacency link: nothing changes
              have zero : (cnt (swA A)ᶜ F.ea F.eb - cnt Aᶜ F.ea F.eb) = 0 := by
                have emp : (univ : Finset (Fin F.adjL.length)).powerset.filter (fun K => 2 ≤ K.card) = ∅ := by
                  refine filter_eq_empty_iff.2 fun K _ c' => ?_
                  have : K.card ≤ F.adjL.length := by simpa using card_le_univ K
                  omega
                rw [emp, sum_empty] at db
                exact abs_nonpos_iff.1 db
              rw [zero, abs_zero, zero_mul]
              positivity
          refine (mul_le_mul sj dle (abs_nonneg _) (Real.rpow_nonneg j0.le _)).trans ?_
          have kk : (k : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 - α) := by
            have : (k : ℝ) < (N : ℝ) ^ (1 - α) := sm
            linarith
          have jp : (j : ℝ) ^ (1 + ω) ≤ (N : ℝ) ^ (1 + ω) := Real.rpow_le_rpow j0.le jN (by linarith)
          have pw : (N : ℝ) ^ (1 + ω) * (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ (-1 - α / 2) * (N : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add N0, ← Real.rpow_add N0]
            refine rp_le N1' ?_
            push_cast; rw [hω]; linarith
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have P : (0 : ℝ) ≤ Cd * 3 ^ L := by positivity
          have a := mul_le_mul jp kk (by positivity) (Real.rpow_nonneg N0.le _)
          have b := mul_le_mul_of_nonneg_left (a.trans (le_of_eq (mul_left_comm _ _ _))) P
          have c' := mul_le_mul_of_nonneg_left pw (show (0 : ℝ) ≤ 2 * (Cd * 3 ^ L) by positivity)
          linarith only [b, c']
        refine fin (2 * Cd * 3 ^ L * 8 ^ R0) (by rw [hCδ]; linarith only [pa, pb, pc, pe]) ?_
        refine (det _ (mul_nonneg (by positivity) (Real.rpow_nonneg N0.le _)) bnd).trans ?_
        have := mul_le_mul_of_nonneg_left Er2
          (show (0 : ℝ) ≤ 2 * Cd * 3 ^ L * 8 ^ R0 * p ^ E0.card by positivity)
        linarith only [this]
    · -- range 3
      have Rl : R = L + 40 := by rw [hR, if_neg sm]
      set z : SimpleGraph (Fin N) → Fin N → Fin N → ℝ := fun A u w =>
        if u = w then 0 else adjI (Gf A) u w - j / ((N - 1 : ℕ) : ℝ) with hz
      set c0 : ℝ := (j : ℝ) / ((N - 1 : ℕ) : ℝ) with hc0
      have c00 : 0 ≤ c0 := by positivity
      have c01 : c0 ≤ 1 := by rw [hc0, div_le_one D0]; exact jD
      have zle : ∀ A u w, |z A u w| ≤ 1 := by
        intro A u w
        rw [hz]; dsimp only
        have := adjI_nonneg (Gf A) u w
        have := adjI_le (Gf A) u w
        split_ifs
        · simp
        · rw [abs_le]; constructor <;> linarith
      have zY : ∀ A, GoodN p θ A → ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
          |∑ u, ∑ w, x u * z A u w * y w| ≤ θ * N := by
        intro A hg x y hx hy
        have h := hg.bounded θ0 x y hx hy
        have e : ∀ u w, z A u w = (if f then -1 else 1) * Ym p A u w := by
          intro u w
          rw [hz, hGf]; dsimp only
          unfold Ym
          by_cases c : u = w
          · simp [c]
          rw [if_neg c, if_neg c]
          cases hf : f
          · simp only [Bool.false_eq_true, if_false, one_mul]
            rw [hf] at hjk
            simp only [Bool.false_eq_true, if_false] at hjk
            rw [pk, hc0, hjk]
          · simp only [if_true]
            rw [hf] at hjk
            simp only [if_true] at hjk
            have s1 : c0 = 1 - p := by
              rw [hc0, pk, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq D0.ne']
              exact_mod_cast (by omega : j + k = N - 1)
            have s2 : adjI Aᶜ u w = 1 - adjI A u w := by
              unfold adjI
              rw [SimpleGraph.compl_adj]
              by_cases a : A.Adj u w
              · rw [if_neg (fun h => h.2 a), if_pos a, sub_self]
              · rw [if_pos ⟨c, a⟩, if_neg a, sub_zero]
            rw [s2, s1]; ring
        have e2 : ∑ u, ∑ w, x u * z A u w * y w
            = (if f then -1 else 1) * ∑ u, ∑ w, x u * Ym p A u w * y w := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun w _ => by rw [e]; ring
        rw [e2, abs_mul]
        have : |if f then (-1 : ℝ) else 1| = 1 := by split_ifs <;> simp
        rw [this, one_mul]
        exact h
      have expr : ∀ A : SimpleGraph (Fin N), cnt (Gf A) F.ea F.eb
          = ∑ φ ∈ injs F.v N, ∏ k', (c0 + z A (φ (F.ea k')) (φ (F.eb k'))) := by
        intro A
        refine sum_congr rfl fun φ hφ => prod_congr rfl fun k' _ => ?_
        have ne : φ (F.ea k') ≠ φ (F.eb k') := fun e => g.ab k' (mem_injs.1 hφ e)
        rw [hz]; dsimp only
        rw [if_neg ne]; ring
      set Ks := (univ : Finset (Fin F.adjL.length)).powerset.filter (fun K => 2 ≤ K.card) with hKs
      set err : ℝ := (2 + 2 * (F.adjL.length : ℝ)) * (F.adjL.length * F.adjL.length * (256 * (N : ℝ) ^ (F.v - 3)))
        with herr
      -- the average over all switchings
      set Qs : Finset (Fin 4 → Fin N) := univ.filter Function.Injective with hQs
      set Ft : (Fin 4 → Fin N) → SimpleGraph (Fin N) → ℝ := fun q' A =>
        (if Swable A (q' 0) (q' 1) (q' 2) (q' 3) then 1 else 0)
          * |cnt (Gf (sw A (q' 0) (q' 1) (q' 2) (q' 3))) F.ea F.eb - cnt (Gf A) F.ea F.eb| with hFt
      have pt : ∀ q' ∈ Qs, ∀ A ∈ regs N k, Ft q' A ≤ ∑ K ∈ Ks,
          ((∑ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q' (slot t).1) (q' (slot t).2)|) + err) := by
        intro q' hq' A hA
        have q'i := (mem_filter.1 hq').2
        have err0 : 0 ≤ err := by rw [herr]; positivity
        have rhs0 : 0 ≤ ∑ K ∈ Ks,
            ((∑ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q' (slot t).1) (q' (slot t).2)|) + err) :=
          sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) err0
        rw [hFt]; dsimp only
        by_cases c : Swable A (q' 0) (q' 1) (q' 2) (q' 3)
        swap
        · rw [if_neg c, zero_mul]; exact rhs0
        rw [if_pos c, one_mul]
        set A' := sw A (q' 0) (q' 1) (q' 2) (q' 3) with hA'
        have hA'r : A' ∈ regs N k := mem_regs.2 (sw_isRegular c (mem_regs.1 hA))
        have near := Gf_near q' A A' (sw_near q' A)
        have zsum : ∑ u, ∑ w, (z A' u w - z A u w) = 0 := by
          have row : ∀ B ∈ regs N k, ∀ u, ∑ w, z B u w = (j : ℝ) - ((N : ℝ) - 1) * c0 := by
            intro B hB u
            have e : ∀ w, z B u w = adjI (Gf B) u w - c0 + if u = w then c0 else 0 := by
              intro w
              rw [hz]; dsimp only
              split_ifs with c'
              · rw [c']; unfold adjI; rw [if_neg (SimpleGraph.irrefl _)]; ring
              · ring
            simp only [e]
            rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            have : ∑ w, adjI (Gf B) u w = j := by
              unfold adjI
              rw [sum_boole]
              have : univ.filter ((Gf B).Adj u) = nb (Gf B) u := by ext; simp [mem_nb]
              rw [this, isRegular_iff_nb.1 (mem_regs.1 (Gf_reg B hB)) u]
            rw [this]; ring
          simp only [sum_sub_distrib, row _ hA'r, row _ hA, sub_self, sum_const_zero]
        have db := delta_bound (N := N) (a := F.ea) (b := F.eb) g.ab simp' q'i (by omega) (z A) (z A')
          (zle A) (zle A') (fun u w h => by
            rw [hz]; dsimp only
            have := near u w h
            unfold adjI
            rw [if_congr this rfl rfl])
          (fun u => by rw [hz]; simp) zsum (c := c0) (by rw [abs_of_nonneg c00]; exact c01) (B := 0) le_rfl
        rw [← expr, ← expr] at db
        exact db
      -- invariance
      have inv : ∀ q' ∈ Qs, W.Ex (Ft q') = W.Ex (Ft q) := by
        intro q' hq'
        have q'i := (mem_filter.1 hq').2
        obtain ⟨σ, hσ⟩ := Law.exists_perm q q' hq q'i
        rw [W.Ex_comap σ (Ft q)]
        refine W.Ex_congr fun A _ => ?_
        have adj : ∀ u w, (A.comap σ).Adj u w ↔ A.Adj (σ u) (σ w) := fun _ _ => Iff.rfl
        have swi : Swable (A.comap σ) (q 0) (q 1) (q 2) (q 3) ↔ Swable A (q' 0) (q' 1) (q' 2) (q' 3) := by
          have ne : ∀ a b : Fin 4, a ≠ b → q a ≠ q b ∧ q' a ≠ q' b := fun a b h =>
            ⟨fun e => h (hq e), fun e => h (q'i e)⟩
          constructor
          · intro h
            refine ⟨(ne 0 2 (by decide)).2, (ne 0 3 (by decide)).2, (ne 1 2 (by decide)).2,
              (ne 1 3 (by decide)).2, ?_, ?_, ?_, ?_⟩
            · have := h.a1; rwa [adj, hσ, hσ] at this
            · have := h.a2; rwa [adj, hσ, hσ] at this
            · have := h.n1; rwa [adj, hσ, hσ] at this
            · have := h.n2; rwa [adj, hσ, hσ] at this
          · intro h
            refine ⟨(ne 0 2 (by decide)).1, (ne 0 3 (by decide)).1, (ne 1 2 (by decide)).1,
              (ne 1 3 (by decide)).1, ?_, ?_, ?_, ?_⟩
            · rw [adj, hσ, hσ]; exact h.a1
            · rw [adj, hσ, hσ]; exact h.a2
            · rw [adj, hσ, hσ]; exact h.n1
            · rw [adj, hσ, hσ]; exact h.n2
        have swc : sw (A.comap σ) (q 0) (q 1) (q 2) (q 3)
            = (sw A (q' 0) (q' 1) (q' 2) (q' 3)).comap σ := by
          have pair : ∀ (u w : Fin N) (a b : Fin 4), s(u, w) = s(q a, q b) ↔ s(σ u, σ w) = s(q' a, q' b) := by
            intro u w a b
            rw [← hσ, ← hσ, Sym2.eq_iff, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
              σ.injective.eq_iff, σ.injective.eq_iff]
          ext u w
          show _ ↔ (sw A (q' 0) (q' 1) (q' 2) (q' 3)).Adj (σ u) (σ w)
          rw [sw_adj, sw_adj, adj]
          simp only [ne_eq, pair u w, σ.injective.eq_iff]
        rw [hFt]; dsimp only
        rw [swc, Gf_comap, Gf_comap, cnt_comap, cnt_comap]
        exact congrArg₂ _ (if_congr swi.symm rfl rfl) rfl
      have qQs : q ∈ Qs := mem_filter.2 ⟨mem_univ _, hq⟩
      -- averaging a function of two of the four vertices
      have avg : ∀ (a b : Fin 4), a ≠ b → ∀ h : Fin N → Fin N → ℝ,
          (∑ q' ∈ Qs, h (q' a) (q' b)) * ((N : ℝ) * ((N : ℝ) - 1))
            = Qs.card * ∑ u, ∑ w ∈ univ.erase u, h u w := by
        intro a b ab h
        set pairs : Finset (Fin N × Fin N) := univ.filter fun p => p.1 ≠ p.2 with hpairs
        have maps' : ∀ q' ∈ Qs, (q' a, q' b) ∈ pairs := fun q' hq' =>
          mem_filter.2 ⟨mem_univ _, fun e => ab ((mem_filter.1 hq').2 e)⟩
        have fibc : ∀ p ∈ pairs, ∀ p' ∈ pairs, (Qs.filter fun q' => (q' a, q' b) = p).card
            = (Qs.filter fun q' => (q' a, q' b) = p').card := by
          intro p hp p' hp'
          have e : ∀ r : Fin N × Fin N, (Qs.filter fun q' => (q' a, q' b) = r)
              = (injs 4 N).filter fun φ => φ a = r.1 ∧ φ b = r.2 := by
            intro r
            refine ext fun φ => ?_
            simp only [mem_filter, hQs, mem_injs, mem_univ, true_and, Prod.ext_iff]
          rw [e, e]
          exact card_fix ab (mem_filter.1 hp).2 (mem_filter.1 hp').2
        set p0' : Fin N × Fin N := (q a, q b) with hp0'
        have p0m : p0' ∈ pairs := maps' q qQs
        set c := (Qs.filter fun q' => (q' a, q' b) = p0').card with hc
        have s1 : ∑ q' ∈ Qs, h (q' a) (q' b) = c * ∑ p ∈ pairs, h p.1 p.2 := by
          rw [← sum_fiberwise_of_maps_to maps', mul_sum]
          refine sum_congr rfl fun p hp => ?_
          rw [show (c : ℝ) = (Qs.filter fun q' => (q' a, q' b) = p).card by rw [hc, fibc p hp p0' p0m],
            ← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun q' hq' => ?_
          rw [← (mem_filter.1 hq').2]
        have s2 : (Qs.card : ℝ) = c * pairs.card := by
          have : Qs.card = pairs.card * c := by
            rw [card_eq_sum_card_fiberwise maps', ← smul_eq_mul, ← sum_const]
            exact sum_congr rfl fun p hp => fibc p hp p0' p0m
          rw [this]; push_cast; ring
        have s3 : (pairs.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
          have : pairs.card = N * (N - 1) := by
            have e : pairs = (univ : Finset (Fin N)).offDiag := by
              ext p; simp [hpairs, mem_offDiag]
            rw [e, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
          rw [this, Nat.cast_mul, D1]
        have s4 : ∑ p ∈ pairs, h p.1 p.2 = ∑ u, ∑ w ∈ univ.erase u, h u w := by
          rw [hpairs, sum_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter]
          congr 1
          ext w; simp [eq_comm]
        rw [s1, s2, s3, s4]; ring
      -- the sum of `Om`
      set S : SimpleGraph (Fin N) → Finset (Fin F.adjL.length) → Fin F.adjL.length → ℝ := fun A K k1 =>
        ∑ u, ∑ w ∈ univ.erase u, |Om (z A) F.ea F.eb K k1 u w| with hS
      set bd : ℝ := (θ + (F.v : ℝ) * F.v) * (N : ℝ) ^ (F.v - 1) with hbd
      have bd0 : 0 ≤ bd := by rw [hbd]; positivity
      set badI : SimpleGraph (Fin N) → ℝ := fun A => if GoodN p θ A then 0 else 1 with hbadI
      have SE : ∀ K ∈ Ks, ∀ k1 ∈ K, W.Ex (fun A => S A K k1) ≤ bd + (N : ℝ) ^ (F.v + 2) * (1 / (N : ℝ) ^ 4) := by
        intro K hK k1 hk1
        have K2 := (mem_filter.1 hK).2
        have v3 : 3 ≤ F.v := by
          obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (show 1 < K.card by omega)
          exact (three_le g.ab simp' ab).trans ((card_le_univ _).trans (by simp))
        have le : ∀ A ∈ regs N k, S A K k1 ≤ bd + (N : ℝ) ^ (F.v + 2) * badI A := by
          intro A _
          by_cases c : GoodN p θ A
          · have i0 : badI A = 0 := if_pos c
            rw [i0, mul_zero, add_zero, hbd, add_mul]
            exact Om_norm simp' g.ab v3 (by omega) (z A) (zle A) (z A) (fun _ _ _ => rfl) (zY A c) hk1 K2 (zle A)
          · have i1 : badI A = 1 := if_neg c
            rw [i1, mul_one]
            refine le_trans ?_ (le_add_of_nonneg_left bd0)
            have om : ∀ u w, |Om (z A) F.ea F.eb K k1 u w| ≤ (N : ℝ) ^ F.v := by
              intro u w
              refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun φ _ => ?_).trans ?_)
              · rw [abs_prod]
                exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => zle _ _ _
              · rw [nsmul_eq_mul, mul_one]
                have : ((injs F.v N).filter fun φ => φ (F.ea k1) = u ∧ φ (F.eb k1) = w).card ≤ N ^ F.v := by
                  refine (card_le_univ _).trans (le_of_eq ?_)
                  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
                exact_mod_cast this
            have row : ∀ u, ∑ w ∈ univ.erase u, |Om (z A) F.ea F.eb K k1 u w| ≤ (N : ℝ) * (N : ℝ) ^ F.v := by
              intro u
              refine (sum_le_card_nsmul _ _ _ fun w _ => om u w).trans ?_
              rw [nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (card_erase_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin])))
            refine (sum_le_card_nsmul _ _ _ fun u _ => row u).trans (le_of_eq ?_)
            rw [card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add]; ring
        refine (W.Ex_mono le).trans ?_
        rw [W.Ex_add, W.Ex_const, W.Ex_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad θ hθ) (by positivity))
      set M : ℝ := (N : ℝ) * ((N : ℝ) - 1) with hM
      have M0 : 0 < M := mul_pos N0 (by linarith)
      have Qc : (0 : ℝ) < Qs.card := by exact_mod_cast card_pos.2 ⟨q, qQs⟩
      have total : W.Ex (Ft q) * M ≤ ∑ K ∈ Ks, ((∑ k1 ∈ K, ∑ _t : Fin 8, 2 * W.Ex (fun A => S A K k1)) + err * M) := by
        have h1 : (Qs.card : ℝ) * W.Ex (Ft q) = W.Ex (fun A => ∑ q' ∈ Qs, Ft q' A) := by
          rw [W.Ex_sum, sum_congr rfl inv, sum_const, nsmul_eq_mul]
        have h2 : W.Ex (fun A => ∑ q' ∈ Qs, Ft q' A) * M
            ≤ (Qs.card : ℝ) * ∑ K ∈ Ks, ((∑ k1 ∈ K, ∑ _t : Fin 8, 2 * W.Ex (fun A => S A K k1)) + err * M) := by
          have rhsE : (Qs.card : ℝ) * ∑ K ∈ Ks, ((∑ k1 ∈ K, ∑ _t : Fin 8, 2 * W.Ex (fun A => S A K k1)) + err * M)
              = W.Ex (fun A => (Qs.card : ℝ) * ∑ K ∈ Ks, ((∑ k1 ∈ K, ∑ _t : Fin 8, 2 * S A K k1) + err * M)) := by
            rw [W.Ex_const_mul, W.Ex_sum]
            congr 1
            refine sum_congr rfl fun K _ => ?_
            rw [W.Ex_add, W.Ex_const, W.Ex_sum]
            congr 1
            refine sum_congr rfl fun k1 _ => ?_
            exact ((W.Ex_sum _ _).trans (sum_congr rfl fun _ _ => W.Ex_const_mul 2 _)).symm
          rw [rhsE, mul_comm _ M, ← W.Ex_const_mul]
          refine W.Ex_mono fun A hA => ?_
          have s1 : ∑ q' ∈ Qs, Ft q' A ≤ ∑ q' ∈ Qs, ∑ K ∈ Ks,
              ((∑ k1 ∈ K, ∑ t : Fin 8, 2 * |Om (z A) F.ea F.eb K k1 (q' (slot t).1) (q' (slot t).2)|) + err) :=
            sum_le_sum fun q' hq' => pt q' hq' A hA
          refine (mul_le_mul_of_nonneg_left s1 M0.le).trans (le_of_eq ?_)
          rw [sum_comm, mul_sum, mul_sum]
          refine sum_congr rfl fun K _ => ?_
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, mul_add]
          congr 1
          swap
          · ring
          rw [sum_comm, mul_sum, mul_sum]
          refine sum_congr rfl fun k1 _ => ?_
          rw [sum_comm, mul_sum, mul_sum]
          refine sum_congr rfl fun t _ => ?_
          have h := avg (slot t).1 (slot t).2 (slot_ne t) (fun u w => |Om (z A) F.ea F.eb K k1 u w|)
          rw [← mul_sum]
          simp only [hS]
          linear_combination 2 * h
        refine le_of_mul_le_mul_left ?_ Qc
        rw [← mul_assoc, h1]
        exact h2
      have numb : W.Ex (Ft q) ≤ Cavg * (N : ℝ) ^ ((F.v : ℝ) - 2.35) := by
        rcases Ks.eq_empty_or_nonempty with he | ⟨K0, hK0⟩
        · rw [he, sum_empty] at total
          have : W.Ex (Ft q) ≤ 0 := by
            by_contra c
            exact absurd total (not_le.2 (mul_pos (not_le.1 c) M0))
          exact this.trans (mul_nonneg Cavg0 (Real.rpow_nonneg N0.le _))
        have v3 : 3 ≤ F.v := by
          have K2 := (mem_filter.1 hK0).2
          obtain ⟨a, _, b, _, ab⟩ := one_lt_card.1 (show 1 < K0.card by omega)
          exact (three_le g.ab simp' ab).trans ((card_le_univ _).trans (by simp))
        set P : ℝ := (N : ℝ) ^ ((F.v : ℝ) - 2.35) with hP
        have P0' : 0 ≤ P := Real.rpow_nonneg N0.le _
        have N2M : (N : ℝ) ^ 2 ≤ 2 * M := by
          rw [hM, sq]
          have := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2 * (N - 1) by linarith) N0.le
          linarith
        have npow : ∀ a : ℕ, (a : ℝ) ≤ (F.v : ℝ) - 2.35 → (N : ℝ) ^ a ≤ P := by
          intro a ha
          rw [← Real.rpow_natCast, hP]
          exact rp_le N1' ha
        have vc : ((F.v - 3 : ℕ) : ℝ) = F.v - 3 := by rw [Nat.cast_sub v3]; simp
        have e3 : (N : ℝ) ^ (F.v - 3) ≤ P := npow _ (by rw [vc]; norm_num; linarith)
        have b1 : bd + (N : ℝ) ^ (F.v + 2) * (1 / (N : ℝ) ^ 4) ≤ (2 + (L + 1) ^ 2) * P * (N : ℝ) ^ 2 := by
          have θb : θ ≤ (N : ℝ) ^ (0.65 : ℝ) := eth
          have t1 : θ * (N : ℝ) ^ (F.v - 1) ≤ P * (N : ℝ) ^ 2 := by
            have e : (N : ℝ) ^ (0.65 : ℝ) * (N : ℝ) ^ (F.v - 1) = P * (N : ℝ) ^ 2 := by
              rw [hP, ← Real.rpow_natCast (N : ℝ) (F.v - 1), ← Real.rpow_natCast (N : ℝ) 2,
                ← Real.rpow_add N0, ← Real.rpow_add N0, Nat.cast_sub (by omega : 1 ≤ F.v)]
              congr 1; push_cast; ring
            exact e ▸ mul_le_mul_of_nonneg_right θb (by positivity)
          have vv : (F.v : ℝ) * F.v ≤ (L + 1) ^ 2 := by
            have : (F.v : ℝ) ≤ L + 1 := by exact_mod_cast vL
            rw [sq]; exact mul_le_mul this this (Nat.cast_nonneg _) (by positivity)
          have e1 : (N : ℝ) ^ (F.v - 1) = (N : ℝ) ^ (F.v - 3) * (N : ℝ) ^ 2 := by
            rw [← pow_add]; congr 1; omega
          have t2 : (F.v : ℝ) * F.v * (N : ℝ) ^ (F.v - 1) ≤ (L + 1) ^ 2 * (P * (N : ℝ) ^ 2) := by
            rw [e1]
            exact mul_le_mul vv (mul_le_mul_of_nonneg_right e3 (by positivity)) (by positivity) (by positivity)
          have t3 : (N : ℝ) ^ (F.v + 2) * (1 / (N : ℝ) ^ 4) ≤ (N : ℝ) ^ (F.v - 3) * (N : ℝ) ^ 2 := by
            have e : (N : ℝ) ^ (F.v + 2) = (N : ℝ) ^ (F.v - 3) * (N : ℝ) ^ 4 * N := by
              rw [← pow_add, ← pow_succ]; congr 1; omega
            rw [e, mul_one_div, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sq]; exact le_mul_of_one_le_left N0.le N1'
          have t4 := t3.trans (mul_le_mul_of_nonneg_right e3 (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity))
          rw [hbd, add_mul]
          -- `θ N^{v-1} + v² N^{v-1} + N^{v-2}`
          linarith only [t1, t2, t4]
        have Kcard : (Ks.card : ℝ) ≤ 2 ^ L := by
          have : Ks.card ≤ 2 ^ L := by
            refine (card_filter_le _ _).trans ?_
            rw [card_powerset, card_univ, Fintype.card_fin]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have errb : err ≤ (2 + 2 * L) * (L * L * 256) * P := by
          have e : (2 + 2 * (L : ℝ)) * (L * L * 256) * P = (2 + 2 * L) * (L * L * (256 * P)) := by ring
          rw [e, herr]
          gcongr
        have each : ∀ K ∈ Ks, (∑ k1 ∈ K, ∑ _t : Fin 8, 2 * W.Ex (fun A => S A K k1)) + err * M
            ≤ (L * 8 * 2 * (2 + (L + 1) ^ 2) * P) * (N : ℝ) ^ 2 + (2 + 2 * L) * (L * L * 256) * P * (N : ℝ) ^ 2 := by
          intro K hK
          have Kc : (K.card : ℝ) ≤ L := by
            have : K.card ≤ F.adjL.length := by simpa using card_le_univ K
            exact_mod_cast (by omega : K.card ≤ L)
          refine add_le_add ?_ ?_
          · have inner : ∀ k1 ∈ K, ∑ _t : Fin 8, 2 * W.Ex (fun A => S A K k1)
                ≤ 8 * 2 * ((2 + (L + 1) ^ 2) * P * (N : ℝ) ^ 2) := by
              intro k1 hk1
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              have := (SE K hK k1 hk1).trans b1
              push_cast
              linarith
            refine (sum_le_card_nsmul _ _ _ inner).trans ?_
            rw [nsmul_eq_mul]
            have := mul_le_mul_of_nonneg_right Kc
              (show (0 : ℝ) ≤ 8 * 2 * ((2 + (L + 1) ^ 2) * P * (N : ℝ) ^ 2) by positivity)
            linarith only [this]
          · have MN : M ≤ (N : ℝ) ^ 2 := by
              rw [hM, sq]; exact mul_le_mul_of_nonneg_left (by linarith) N0.le
            exact mul_le_mul errb MN M0.le (by positivity)
        have tot := total.trans (sum_le_card_nsmul _ _ _ each)
        rw [nsmul_eq_mul] at tot
        have tot2 := tot.trans (mul_le_mul_of_nonneg_right Kcard (by positivity))
        set X : ℝ := 2 ^ L * (L * 8 * 2 * (2 + (L + 1) ^ 2) + (2 + 2 * L) * (L * L * 256)) * P with hX
        have tot3 : W.Ex (Ft q) * M ≤ (2 * X) * M := by
          have X0' : 0 ≤ X := mul_nonneg (by positivity) P0'
          have a := mul_le_mul_of_nonneg_left N2M X0'
          refine tot2.trans (le_trans (le_of_eq ?_) (a.trans (le_of_eq (by ring))))
          rw [hX]; ring
        refine (le_of_mul_le_mul_right tot3 M0).trans (le_of_eq ?_)
        rw [hX, hCavg]; ring
      -- conclusion of range 3
      have jlow : (N : ℝ) ^ (1 - α) ≤ j := (not_lt.1 sm).trans kjR
      have denb : (N : ℝ) ^ ((F.v : ℝ) - α * F.m) ≤ (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by
        have a := pow_le_pow_left₀ (Real.rpow_nonneg N0.le _) jlow F.m
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α)), ← Real.rpow_mul N0.le] at a
        have vsum : (F.v : ℝ) = F.m + (F.l + F.z : ℕ) := by
          exact_mod_cast (show F.v = F.m + (F.l + F.z) by rw [m', l']; omega)
        have e : (N : ℝ) ^ ((F.v : ℝ) - α * F.m) = (N : ℝ) ^ ((1 - α) * F.m) * (N : ℝ) ^ (F.l + F.z) := by
          rw [← Real.rpow_natCast (N : ℝ) (F.l + F.z), ← Real.rpow_add N0, vsum]; congr 1; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right a (by positivity)
      have step : W.Ex (fun A => ind1 A * P0 A * (s * dd A))
          ≤ s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) * W.Ex (Ft q) := by
        rw [← W.Ex_const_mul]
        refine W.Ex_mono fun A _ => ?_
        rw [ddcnt]
        have e : s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) * Ft q A
            = ind1 A * (s * (|cnt (Gf (swA A)) F.ea F.eb - cnt (Gf A) F.ea F.eb|
              / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)))) := by
          rw [hFt, hind1, hswA]; dsimp only; ring
        rw [e]
        refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ind10 A) (P01 A)) ?_
        exact mul_nonneg hs0 (div_nonneg (abs_nonneg _) den.le)
      refine fin Cavg (by rw [hCδ]; linarith only [pa, pb, pc, pd]) ?_
      have s1 : s / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) ≤ (N : ℝ) ^ (1 + ω) / (N : ℝ) ^ ((F.v : ℝ) - α * F.m) :=
        div_le_div₀ (Real.rpow_nonneg N0.le _) (sj.trans (Real.rpow_le_rpow j0.le jN (by linarith)))
          (Real.rpow_pos_of_pos N0 _) denb
      have Ft0 : 0 ≤ W.Ex (Ft q) := by
        refine le_trans (le_of_eq (W.Ex_const 0).symm) (W.Ex_mono fun A _ => ?_)
        rw [hFt]; dsimp only
        split_ifs <;> simp
      refine step.trans ((mul_le_mul s1 numb Ft0 (by positivity)).trans ?_)
      have pw : (N : ℝ) ^ (1 + ω) / (N : ℝ) ^ ((F.v : ℝ) - α * F.m) * (N : ℝ) ^ ((F.v : ℝ) - 2.35)
          ≤ (N : ℝ) ^ (-(α * E0.card)) * (N : ℝ) ^ (-1 - α / 2) := by
        rw [← Real.rpow_sub N0, ← Real.rpow_add N0, ← Real.rpow_add N0]
        refine rp_le N1' ?_
        have r1 : (E0.card : ℝ) ≤ L + 40 := by exact_mod_cast (Rl ▸ hr)
        have m1 : (F.m : ℝ) ≤ L := by rw [m']; exact mLR
        have a1 := mul_le_mul_of_nonneg_left r1 α0.le
        have a2 := mul_le_mul_of_nonneg_left m1 α0.le
        have L0 : (0 : ℝ) ≤ α * L := mul_nonneg α0.le (Nat.cast_nonneg _)
        rw [hω]; linarith
      have fin2 := pw.trans (mul_le_mul (pR sm E0.card) Er2 (Real.rpow_nonneg N0.le _) (pow_nonneg p0.le _))
      have := mul_le_mul_of_nonneg_left fin2 Cavg0
      linarith only [this]
  -- the switching estimate (18)
  have SW : W.Sw R C2 Er := by
    intro x y x' y' n1 n2 n3 n4 n5 n6 E0 nd0 h1 h2 hr
    set q : Fin 4 → Fin N := ![x, y, x', y'] with hq
    have qi : Function.Injective q := Law.inj4 n1 n2 n3 n4 n5 n6
    have each := fun i' => swT i' q qi E0 nd0 h1 h2 hr
    have pt : ∀ A ∈ regs N k, (if Swable A x y x' y' then (1 : ℝ) else 0) * (∏ e ∈ E0, Law.ind A e) * W.dlt x y x' y' A
        ≤ 2 * Γ * ∑ i', (if Swable A (q 0) (q 1) (q 2) (q 3) then (1 : ℝ) else 0) * (∏ e ∈ E0, Law.ind A e)
          * (s * |(fam L i').T N j (Gf (sw A (q 0) (q 1) (q 2) (q 3))) - (fam L i').T N j (Gf A)|) := by
      intro A hA
      have P00 : 0 ≤ ∏ e ∈ E0, Law.ind A e := prod_nonneg fun _ _ => Law.ind_nonneg _ _
      rw [← mul_sum]
      change (if Swable A x y x' y' then (1 : ℝ) else 0) * (∏ e ∈ E0, Law.ind A e) * W.dlt x y x' y' A
        ≤ 2 * Γ * ((if Swable A x y x' y' then (1 : ℝ) else 0) * (∏ e ∈ E0, Law.ind A e)
          * ∑ i', s * |(fam L i').T N j (Gf (sw A x y x' y')) - (fam L i').T N j (Gf A)|)
      by_cases c : Swable A x y x' y'
      swap
      · rw [if_neg c]; simp
      rw [if_pos c, one_mul]
      have d := (dV q A hA c).1
      change W.dlt x y x' y' A ≤ 2 * Γ * ∑ i', s * |(fam L i').T N j (Gf (sw A x y x' y')) - (fam L i').T N j (Gf A)| at d
      have := mul_le_mul_of_nonneg_left d P00
      linarith only [this]
    refine (W.Ex_mono pt).trans ?_
    rw [W.Ex_const_mul, W.Ex_sum]
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun i' _ => each i') (by positivity)).trans
      (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul, hC2, hnI]; ring
  -- the last term of the iteration
  have TL : ∃ CT, 0 ≤ CT ∧ Law.C4 R n C2 CT ≤ C4' ∧ W.Tail n R (CT / (k : ℝ) ^ 2) := by
    by_cases sm : small
    · have Rs : R = R0 := by rw [hR, if_pos sm]
      have ns : n = nS L := by rw [hn, if_pos sm]
      refine ⟨CTs, CTs0, by rw [Rs, ns, hC4']; linarith, ?_⟩
      intro E0 x y L' val len card
      obtain ⟨nd, cE⟩ := val.spec
      have cR : (Law.EL E0 x y L').card ≤ R := by omega
      have M9 := W.abs_M_le inclR nd cR
      have M9' : |W.M (Law.EL E0 x y L')| ≤ 9 ^ R0 :=
        M9.trans (pow_le_pow_right₀ (by norm_num) (cR.trans RR0))
      rw [← hpW]
      have r0 : 0 ≤ p / (1 - p) := div_nonneg p0.le (by linarith)
      have r4 : p / (1 - p) ≤ 4 * (N : ℝ) ^ (-α) := by
        have a : p / (1 - p) ≤ 2 * p := by
          rw [div_le_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - p) by linarith) p0.le
          linarith
        have b : p ≤ 2 * (N : ℝ) ^ (-α) := by
          refine pup.trans ?_
          rw [div_le_iff₀ N0]
          have e : (N : ℝ) ^ (-α) * N = (N : ℝ) ^ (1 - α) := by
            nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add N0]; congr 1; ring
          have : (k : ℝ) < (N : ℝ) ^ (1 - α) := sm
          rw [mul_assoc, e]; linarith
        linarith
      have pw : (p / (1 - p)) ^ n ≤ 4 ^ nS L / (k : ℝ) ^ 2 := by
        refine (pow_le_pow_left₀ r0 r4 n).trans ?_
        rw [mul_pow, ns, ← Real.rpow_natCast ((N : ℝ) ^ (-α)), ← Real.rpow_mul N0.le, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 : 3 ≤ α * (nS L : ℝ) := by
          have e : α * (nS L : ℝ) = 3 * (α * (1000 * (L + 60))) + α := by
            unfold nS; push_cast; ring
          rw [e, αm]; linarith
        refine (rp_le N1' (show -α * (nS L : ℝ) ≤ -(2 : ℝ) by rw [neg_mul]; linarith)).trans ?_
        rw [Real.rpow_neg N0.le, Real.rpow_two]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ k0.le kN 2)
      refine (mul_le_mul pw M9' (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [hCTs]; ring
    · have Rl : R = L + 40 := by rw [hR, if_neg sm]
      have nl : n = 6 := by rw [hn, if_neg sm]
      refine ⟨CTl, CTl0, by rw [Rl, nl, hC4']; linarith, ?_⟩
      intro E0 x y L' val len card
      obtain ⟨nd, cE⟩ := val.spec
      have len12 : L'.length = 12 := by omega
      have NR40 : 4 * (E0.card + 1) + 48 ≤ N := by
        have : E0.card ≤ L + 40 := by omega
        have : 8 * L ≤ R0 := by rw [hR0]; unfold RS nS; omega
        have : 1000 ≤ R0 := by rw [hR0]; unfold RS nS; omega
        omega
      have lp := long_path W val len12 NR40 θ0
      rw [← hpW] at lp
      set X := |W.Ex (fun A => W.Yp A (Law.EL E0 x y L'))| with hX
      have b1 : θ ^ 12 * Real.sqrt N ≤ (N : ℝ) ^ (8.3 : ℝ) := by
        have a := pow_le_pow_left₀ θ0 (show θ ≤ (N : ℝ) ^ (0.65 : ℝ) from eth) 12
        rw [← Real.rpow_natCast ((N : ℝ) ^ (0.65 : ℝ)), ← Real.rpow_mul N0.le] at a
        rw [Real.sqrt_eq_rpow]
        refine (mul_le_mul_of_nonneg_right a (Real.rpow_nonneg N0.le _)).trans (le_of_eq ?_)
        rw [← Real.rpow_add N0]; norm_num
      have b2 : (N : ℝ) ^ 12 * W.Ex (fun A => if GoodN p θ A then 0 else 1) ≤ (N : ℝ) ^ (8.3 : ℝ) := by
        refine (mul_le_mul_of_nonneg_left (bad θ hθ) (by positivity)).trans ?_
        have e : (N : ℝ) ^ 12 * (1 / (N : ℝ) ^ 4) = (N : ℝ) ^ 8 := by
          rw [mul_one_div, show (N : ℝ) ^ 12 = (N : ℝ) ^ 8 * (N : ℝ) ^ 4 by rw [← pow_add],
            mul_div_cancel_right₀ _ (by positivity)]
        rw [e, ← Real.rpow_natCast]
        exact rp_le N1' (by norm_num)
      have Xb : X ≤ 2 ^ 12 * (12 ^ 12 + 1) * (N : ℝ) ^ (-(3.7 : ℝ)) := by
        have h : X * (N : ℝ) ^ 12 ≤ 2 ^ 12 * (12 ^ 12 + 1) * (N : ℝ) ^ (8.3 : ℝ) := by
          refine lp.trans ?_
          have c : 12 ^ 12 * (θ ^ 12 * Real.sqrt N)
              + (N : ℝ) ^ 12 * W.Ex (fun A => if GoodN p θ A then 0 else 1)
              ≤ (12 ^ 12 + 1) * (N : ℝ) ^ (8.3 : ℝ) := by
            rw [add_mul, one_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) b2
          rw [mul_assoc (2 ^ 12 : ℝ)]
          exact mul_le_mul_of_nonneg_left c (by positivity)
        have e : (N : ℝ) ^ (8.3 : ℝ) = (N : ℝ) ^ (-(3.7 : ℝ)) * (N : ℝ) ^ 12 := by
          rw [← Real.rpow_natCast (N : ℝ) 12, ← Real.rpow_add N0]; congr 1; norm_num
        rw [e, ← mul_assoc] at h
        exact le_of_mul_le_mul_right h (by positivity)
      rw [← hpW, nl]
      have cEL : (Law.EL E0 x y L').card = E0.card + 13 := by omega
      have MX : |W.M (Law.EL E0 x y L')| = X / p ^ (E0.card + 13) := by
        rw [Law.M, abs_div, cEL, abs_of_pos (pow_pos p0 _)]
        try rfl
      rw [MX]
      have r0 : 0 ≤ p / (1 - p) := div_nonneg p0.le (by linarith)
      have r2 : p / (1 - p) ≤ 2 * p := by
        rw [div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - p) by linarith) p0.le
        linarith
      have h1 : (p / (1 - p)) ^ 6 * (X / p ^ (E0.card + 13)) ≤ 64 * X / p ^ (E0.card + 7) := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r2 6)
          (div_nonneg (abs_nonneg _) (pow_nonneg p0.le _))).trans (le_of_eq ?_)
        rw [show E0.card + 13 = (E0.card + 7) + 6 by omega, pow_add p (E0.card + 7), mul_pow]
        field_simp
        ring
      refine h1.trans ?_
      have h2 := pR sm (E0.card + 7)
      have h3 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ p ^ (E0.card + 7) := by
        refine le_trans (rp_le N1' ?_) h2
        have r1 : ((E0.card + 7 : ℕ) : ℝ) ≤ L + 47 := by
          exact_mod_cast (show E0.card + 7 ≤ L + 47 by omega)
        have a1 := mul_le_mul_of_nonneg_left r1 α0.le
        have L0 : (0 : ℝ) ≤ α * L := mul_nonneg α0.le (Nat.cast_nonneg _)
        linarith
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left Xb (by norm_num))
        (Real.rpow_pos_of_pos N0 _) h3).trans ?_
      have h4 : (N : ℝ) ^ (-(3.7 : ℝ)) / (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / (k : ℝ) ^ 2 := by
        rw [← Real.rpow_sub N0]
        refine (rp_le N1' (show (-(3.7 : ℝ)) - (-(1 : ℝ) / 2) ≤ -(2 : ℝ) by norm_num)).trans ?_
        rw [Real.rpow_neg N0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ k0.le kN 2)
      have e : 64 * (2 ^ 12 * (12 ^ 12 + 1) * (N : ℝ) ^ (-(3.7 : ℝ))) / (N : ℝ) ^ (-(1 : ℝ) / 2)
          = CTl * ((N : ℝ) ^ (-(3.7 : ℝ)) / (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [hCTl]; ring
      rw [e, div_eq_mul_one_div CTl]
      exact mul_le_mul_of_nonneg_left h4 CTl0
  obtain ⟨CT, CT0, C4le, tail⟩ := TL
  -- the moments
  have mom : ∀ T : Finset (Sym2 (Fin N)), Law.ND T → 3 ≤ T.card → T.card ≤ L + 3 →
      |W.M T| ≤ C4' * (1 / (k : ℝ) ^ 2 + Er) := by
    intro T nd h3 hL
    have h := W.moment_bound (R := R) (n := n) (Lm := L + 3) inclR SW C20 Er0 CT0 tail
      (by
        rw [hR, hn]; split_ifs
        · rw [hR0]; unfold RS; omega
        · omega)
      (by
        have : R ≤ R0 := RR0
        have : n ≤ nS L := by rw [hn]; split_ifs <;> [exact le_rfl; (unfold nS; omega)]
        omega) nd h3 hL
    exact h.trans (mul_le_mul_of_nonneg_right C4le (by positivity))
  -- conclusion
  have g := G i
  set F := fam L i with hF
  have m' : F.m = F.adjL.length := rfl
  have l' : F.l = F.cstL.length := rfl
  have mL := g.mL
  set Eb : ℝ := 4 * (j : ℝ) ^ (-1 - 2 * ω) with hEb
  have Eb0 : 0 ≤ Eb := mul_nonneg (by norm_num) (Real.rpow_nonneg j0.le _)
  have J : ∀ a : ℝ, a ≤ -1 - 2 * ω → (j : ℝ) ^ a ≤ (j : ℝ) ^ (-1 - 2 * ω) := fun a ha => rp_le j1R ha
  have JN : 1 / ((j : ℝ) * N) ≤ Eb := by
    have e1 : 1 / ((j : ℝ) * N) ≤ (j : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg j0.le, Real.rpow_two, one_div]
      exact inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left jN j0.le)
    have := e1.trans (J _ (by linarith))
    have := Real.rpow_nonneg j0.le (-1 - 2 * ω)
    rw [hEb]; linarith
  have rEb : ((k : ℝ) / j) ^ 3 * (1 / (k : ℝ) ^ 2 + Er) ≤ Eb := by
    set r : ℝ := (k : ℝ) / j with hr
    have r0 : 0 ≤ r := by positivity
    have r1 : r ≤ 1 := by rw [hr, div_le_one j0]; exact kjR
    have t1 : r ^ 3 * (1 / (k : ℝ) ^ 2) ≤ (j : ℝ) ^ (-1 - 2 * ω) := by
      have e : r ^ 3 * (1 / (k : ℝ) ^ 2) = k / (j : ℝ) ^ 3 := by rw [hr]; field_simp
      rw [e]
      have a : (k : ℝ) / (j : ℝ) ^ 3 ≤ (j : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg j0.le, Real.rpow_two, div_le_iff₀ (by positivity)]
        have : ((j : ℝ) ^ 2)⁻¹ * (j : ℝ) ^ 3 = j := by field_simp
        rwa [this]
      exact a.trans (J _ (by linarith))
    have t2 : r ^ 3 * (k : ℝ) ^ (-2 + ω) ≤ (j : ℝ) ^ (-1 - 2 * ω) := by
      have a : r ^ 3 * (k : ℝ) ^ (-2 + ω) = (k : ℝ) ^ (1 + ω) / (j : ℝ) ^ 3 := by
        have : (k : ℝ) ^ (1 + ω) = (k : ℝ) ^ (-2 + ω) * (k : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_add k0]; congr 1; push_cast; ring
        rw [this, hr, div_pow]; ring
      rw [a]
      have b : (k : ℝ) ^ (1 + ω) / (j : ℝ) ^ 3 ≤ (j : ℝ) ^ (-2 + ω) := by
        rw [div_le_iff₀ (by positivity)]
        have : (j : ℝ) ^ (-2 + ω) * (j : ℝ) ^ 3 = (j : ℝ) ^ (1 + ω) := by
          rw [← Real.rpow_natCast (j : ℝ) 3, ← Real.rpow_add j0]; congr 1; push_cast; ring
        rw [this]
        exact Real.rpow_le_rpow k0.le kjR (by linarith)
      exact b.trans (J _ (by linarith))
    have t3 : r ^ 3 * (N : ℝ) ^ (-1 - α / 2) ≤ (j : ℝ) ^ (-1 - 2 * ω) := by
      refine (mul_le_of_le_one_left (Real.rpow_nonneg N0.le _) (pow_le_one₀ r0 r1)).trans ?_
      refine (Real.rpow_le_rpow_of_nonpos j0 jN (by linarith)).trans (J _ ?_)
      rw [hω]; linarith
    have t4 : r ^ 3 * (if f = false ∧ small then (j : ℝ) ^ ω / N else 0) ≤ (j : ℝ) ^ (-1 - 2 * ω) := by
      split_ifs with c
      swap
      · rw [mul_zero]; exact Real.rpow_nonneg j0.le _
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ r0 r1)).trans ?_
      have jk : j = k := by rw [c.1] at hjk; simpa using hjk
      have jsm : (j : ℝ) < (N : ℝ) ^ (1 - α) := by rw [jk]; exact c.2
      have Nj : (j : ℝ) ^ (1 + α) ≤ N := by
        have a := Real.rpow_le_rpow j0.le jsm.le (show 0 ≤ 1 + α by linarith)
        rw [← Real.rpow_mul N0.le] at a
        refine a.trans ?_
        nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
        refine rp_le N1' ?_
        have := mul_pos α0 α0
        linarith
      have a : (j : ℝ) ^ ω / N ≤ (j : ℝ) ^ ω / (j : ℝ) ^ (1 + α) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg j0.le _) (Real.rpow_pos_of_pos j0 _) Nj
      rw [← Real.rpow_sub j0] at a
      exact a.trans (J _ (by rw [hω]; linarith))
    have e : r ^ 3 * (1 / (k : ℝ) ^ 2 + Er) = r ^ 3 * (1 / (k : ℝ) ^ 2) + r ^ 3 * (k : ℝ) ^ (-2 + ω)
        + r ^ 3 * (N : ℝ) ^ (-1 - α / 2) + r ^ 3 * (if f = false ∧ small then (j : ℝ) ^ ω / N else 0) := by
      rw [hEr, Err, ← hα]; ring
    rw [e, hEb]; linarith
  -- the inclusion formula along each injective map
  set u : ℕ := F.H.card with hu
  have um : u ≤ F.m := by
    rw [hu, m', F.H_eq]; exact card_image_le.trans (by simp)
  set cst : ℝ := (j : ℝ) / ((N - 1 : ℕ) : ℝ) with hcst
  have cst0 : 0 ≤ cst := by positivity
  set io : ℝ := 1 - F.iota * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) with hio
  have one : ∀ φ ∈ injs F.v N, |W.Ex (fun A => ∏ k', adjI (Gf A) (φ (F.ea k')) (φ (F.eb k'))) - cst ^ u * io|
      ≤ cst ^ u * (2 ^ (L + 3) * (20 + C4') * Eb) := by
    intro φ hφ
    have inj := mem_injs.1 hφ
    set E := F.H.image (Sym2.map φ) with hE
    have cardE : E.card = u := card_image_of_injective _ (Sym2.map.injective inj)
    have ndE : Law.ND E := by
      intro e he
      obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
      rw [F.H_eq] at he0
      obtain ⟨k', _, rfl⟩ := mem_image.1 he0
      rw [Sym2.map_mk]
      exact fun c => g.ab k' (inj (Sym2.mk_isDiag_iff.1 c))
    have iotaEq : Law.iotaE E = F.iota := by
      have h1 : E.powersetCard 2 = (F.H.powersetCard 2).image (Finset.image (Sym2.map φ)) := by
        have e := powersetCard_map (⟨Sym2.map φ, Sym2.map.injective inj⟩ : Sym2 (Fin F.v) ↪ Sym2 (Fin N)) 2 F.H
        rw [map_eq_image, map_eq_image] at e
        refine e.trans (image_congr fun P _ => ?_)
        exact map_eq_image _ _
      unfold Law.iotaE Pattern.iota
      rw [h1, filter_image, card_image_of_injective _ (image_injective (Sym2.map.injective inj))]
      refine congrArg card (filter_congr fun P hP => ?_)
      constructor
      · rintro ⟨v, hv⟩
        have P2 := (mem_powersetCard.1 hP).2
        obtain ⟨e1, he1⟩ := card_pos.1 (show 0 < P.card by omega)
        obtain ⟨x, _, hx⟩ := Sym2.mem_map.1 (hv _ (mem_image_of_mem _ he1))
        refine ⟨x, fun e he => ?_⟩
        obtain ⟨y, hy, hy'⟩ := Sym2.mem_map.1 (hv _ (mem_image_of_mem _ he))
        rw [← inj (hy'.trans hx.symm)]; exact hy
      · rintro ⟨x, hx⟩
        refine ⟨φ x, fun e he => ?_⟩
        obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
        exact Sym2.mem_map.2 ⟨x, hx _ he0, rfl⟩
    have prodEq : ∀ A, ∏ k', adjI (Gf A) (φ (F.ea k')) (φ (F.eb k')) = ∏ e ∈ E, Law.indG f A e := by
      intro A
      have h1 : ∀ e ∈ E, Law.indG f A e = if e ∈ (Gf A).edgeSet then (1 : ℝ) else 0 := by
        intro e he
        have nd := ndE e he
        unfold Law.indG Law.ind
        rw [hGf]; dsimp only
        cases f
        · simp
        · simp only [if_true]
          induction e using Sym2.ind with
          | _ a b =>
            have ab : a ≠ b := fun c => nd (Sym2.mk_isDiag_iff.2 c)
            simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
            by_cases h : A.Adj a b
            · rw [if_pos h, if_neg (fun c => c.2 h), sub_self]
            · rw [if_neg h, if_pos ⟨ab, h⟩, sub_zero]
      rw [prod_congr rfl h1]
      have iff : (∀ k', (Gf A).Adj (φ (F.ea k')) (φ (F.eb k'))) ↔ ∀ e ∈ E, e ∈ (Gf A).edgeSet := by
        constructor
        · intro h e he
          obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
          rw [F.H_eq] at he0
          obtain ⟨k', _, rfl⟩ := mem_image.1 he0
          exact h k'
        · intro h k'
          have : s(φ (F.ea k'), φ (F.eb k')) ∈ E := by
            refine mem_image.2 ⟨s(F.ea k', F.eb k'), ?_, rfl⟩
            rw [F.H_eq]; exact mem_image_of_mem _ (mem_univ _)
          exact h _ this
      by_cases c : ∀ e ∈ E, e ∈ (Gf A).edgeSet
      · rw [prod_eq_one fun e he => if_pos (c e he)]
        exact prod_eq_one fun k' _ => if_pos (iff.2 c k')
      · have c' := mt iff.1 c
        simp only [not_forall] at c c'
        obtain ⟨e, he, ne⟩ := c
        obtain ⟨k', nk⟩ := c'
        rw [prod_eq_zero he (if_neg ne)]
        exact prod_eq_zero (mem_univ k') (if_neg nk)
    have incl' := W.incl_formula (Er := Er) (Lm := L + 3) (j := j) (f := f) hjk (C4' := C4') (Eb := Eb) C4'0 Eb0 JN
      (fun T nd h3 hL => by rw [mul_zero, add_zero]; exact mom T nd h3 hL) rEb Er0 (E := E) ndE (by omega)
    simp only [prodEq]
    rw [cardE, iotaEq] at incl'
    exact incl'
  have sumT : W.Ex (fun A => F.T N j (Gf A))
      = (∑ φ ∈ injs F.v N, W.Ex (fun A => ∏ k', adjI (Gf A) (φ (F.ea k')) (φ (F.eb k'))))
        / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
    have : ∀ A, F.T N j (Gf A) = (1 / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z))) * cnt (Gf A) F.ea F.eb := by
      intro A; rw [F.T_eq g.loop, one_div_mul_eq_div]
    simp only [this, W.Ex_const_mul, cnt]
    rw [W.Ex_sum, one_div_mul_eq_div]
  have icard : (injs F.v N).card = N.descFactorial F.v := by
    have : (injs F.v N).card = Fintype.card (Fin F.v ↪ Fin N) := by
      rw [← card_univ]
      exact card_bij' (fun φ h => ⟨φ, mem_injs.1 h⟩) (fun e _ => ⇑e) (fun _ _ => mem_univ _)
        (fun e _ => mem_injs.2 e.injective) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [this, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have den : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z) := by positivity
  have tF : F.t N j = (∑ _φ ∈ injs F.v N, cst ^ u * io) / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
    rw [sum_const, nsmul_eq_mul, icard, Pattern.t, if_neg g.loop]
    simp only [hcst, hio, hu, Pattern.u]
    ring
  have size : (N.descFactorial F.v : ℝ) * cst ^ u ≤ 2 ^ L * ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z)) := by
    have d : (N.descFactorial F.v : ℝ) ≤ (N : ℝ) ^ (u + (F.l + F.z)) := by
      have a : N.descFactorial F.v ≤ N ^ F.v := Nat.descFactorial_le_pow _ _
      have b : N ^ F.v ≤ N ^ (u + (F.l + F.z)) :=
        Nat.pow_le_pow_right (by omega) (by have := g.adm; omega)
      exact_mod_cast a.trans b
    have c2 : cst ≤ 2 * (j : ℝ) / N := by
      rw [hcst, div_le_div_iff₀ D0 N0, D1]
      have := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2 * (N - 1) by linarith) j0.le
      linarith
    refine (mul_le_mul d (pow_le_pow_left₀ cst0 c2 u) (pow_nonneg cst0 _) (by positivity)).trans ?_
    have e : (N : ℝ) ^ (u + (F.l + F.z)) * (2 * (j : ℝ) / N) ^ u = 2 ^ u * (j : ℝ) ^ u * (N : ℝ) ^ (F.l + F.z) := by
      rw [pow_add, div_pow, mul_pow]; field_simp
    rw [e, mul_assoc]
    refine mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ j1R um) (by positivity)) (by positivity) (by positivity)
  rw [sumT, tF, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos den, div_le_iff₀ den]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
  rw [nsmul_eq_mul, icard, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans (le_of_eq ?_)
  rw [hEb, hCfin]; ring

/-- **Corollary II.10**: the pattern step for the family `fam L`, for every `L`. -/
theorem patternStep_devL (L : ℕ) : ∃ ω > (0 : ℝ), ∀ D : Data,
    (∀ N j a G, D.Dev N j a G = devL L N j G) → ∀ Δ, PatternStep D Δ ω := by
  refine ⟨alph L / 40, div_pos (alph_pos L) (by norm_num), fun D hD Δ => ?_⟩
  refine patternStep_of_mean D (fam L) ?_ Δ (div_pos (alph_pos L) (by norm_num)) (meanStep L)
  funext N j a G
  rw [hD, devF_fam]

end

end BoundedDegree.Local
