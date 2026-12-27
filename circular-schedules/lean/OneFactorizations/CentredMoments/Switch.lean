module

public import OneFactorizations.CentredMoments.Moments

@[expose] public section

/-!
# One switching step for the centred moments

`Mo H = - Mo(H - uv + {ua, ab, bv}) / (p q)` up to an error which gains one factor `1/j`.
-/

namespace OneFactorizations.CentredMoments

open Finset OneFactorizations.Inclusion
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- The switching identity with an arbitrary product of centred factors as test function. -/
lemma switch_identity {u v a b : Fin N} (huv : u ≠ v) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) {G0 : Finset (Sym2 (Fin N))}
    (h1 : s(u, v) ∉ G0) (h2 : s(a, b) ∉ G0) (h3 : s(u, a) ∉ G0) (h4 : s(v, b) ∉ G0) :
    ∑ G ∈ regs N j, (∏ e ∈ G0, cen j G e) *
        (ind G s(u, v) * ind G s(a, b) * (1 - ind G s(u, a)) * (1 - ind G s(v, b))) =
      ∑ G ∈ regs N j, (∏ e ∈ G0, cen j G e) *
        (ind G s(u, a) * ind G s(v, b) * (1 - ind G s(u, v)) * (1 - ind G s(a, b))) := by
  have expand : ∀ G : SimpleGraph (Fin N), (∏ e ∈ G0, cen j G e) =
      ∑ T ∈ G0.powerset, has G T * (-pr N j) ^ (G0 \ T).card := by
    intro G
    unfold cen has
    simp only [sub_eq_add_neg]
    rw [prod_add]
    exact sum_congr rfl fun T _ => by rw [prod_const]
  simp only [expand, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hsub := mem_powerset.1 hT
  have sw := switching (j := j) huv hab hua hub hva hvb (E := T) (fun h => h1 (hsub h))
    (fun h => h2 (hsub h)) (fun h => h3 (hsub h)) (fun h => h4 (hsub h))
  have pull : ∀ g : SimpleGraph (Fin N) → ℝ,
      ∑ G ∈ regs N j, has G T * (-pr N j) ^ (G0 \ T).card * g G =
        (-pr N j) ^ (G0 \ T).card * ∑ G ∈ regs N j, has G T * g G := by
    intro g
    rw [mul_sum]
    exact sum_congr rfl fun G _ => by ring
  rw [pull, pull, sw]

/-- The same identity written with the centred variables. -/
lemma switch_centred {u v a b : Fin N} (huv : u ≠ v) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) {G0 : Finset (Sym2 (Fin N))}
    (h1 : s(u, v) ∉ G0) (h2 : s(a, b) ∉ G0) (h3 : s(u, a) ∉ G0) (h4 : s(v, b) ∉ G0) :
    pr N j * (1 - pr N j) *
        (S j G0 [s(u, v)] + S j G0 [s(a, b)] - S j G0 [s(u, a)] - S j G0 [s(v, b)]) +
      (pr N j - (1 - pr N j)) *
        (S j G0 [s(u, a), s(v, b)] - S j G0 [s(u, v), s(a, b)]) +
      S j G0 [s(u, v), s(u, a), s(v, b)] + S j G0 [s(a, b), s(u, a), s(v, b)] -
      S j G0 [s(u, v), s(a, b), s(u, a)] - S j G0 [s(u, v), s(a, b), s(v, b)] = 0 := by
  have key := switch_identity (j := j) huv hab hua hub hva hvb h1 h2 h3 h4
  rw [← sub_eq_zero, ← sum_sub_distrib] at key
  rw [← key]
  unfold S
  simp only [mul_add, mul_sub, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun G _ => ?_
  simp only [F, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cen]
  ring

/-- Standing hypotheses of one step. `B` bounds the moments at the previous level. -/
structure Level (N j K : ℕ) (B : ℕ → ℝ) : Prop where
  j1 : 1 ≤ j
  jN : j + 1 ≤ N
  half : pr N j ≤ 1 / 2
  B0 : ∀ k, 0 ≤ B k
  anti : Antitone B
  mom : ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ K →
    |Mo j H| ≤ pr N j ^ H.card * B H.card * (regs N j).card

section
variable {K : ℕ} {B : ℕ → ℝ}

lemma Level.d_pos (L : Level N j K B) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h1 := L.j1
  have h2 := L.jN
  have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  linarith

lemma Level.p_pos (L : Level N j K B) : 0 < pr N j :=
  div_pos (by exact_mod_cast L.j1) L.d_pos

lemma Level.two_le (L : Level N j K B) : 2 ≤ N := by have := L.j1; have := L.jN; omega

/-- A factor `m ≥ (N-1)/2` can be divided out at the cost of `2 p / j`. -/
lemma Level.div (L : Level N j K B) {m x y : ℝ} (hm : ((N : ℝ) - 1) / 2 ≤ m) (h : |m * x| ≤ y) :
    |x| ≤ 2 * pr N j * (j : ℝ)⁻¹ * y := by
  have hd := L.d_pos
  have hj : (0 : ℝ) < j := by exact_mod_cast L.j1
  have e : 2 * pr N j * (j : ℝ)⁻¹ = (((N : ℝ) - 1) / 2)⁻¹ := by
    unfold pr; field_simp
  have hm0 : (0 : ℝ) ≤ m := le_trans (by positivity) hm
  rw [abs_mul, abs_of_nonneg hm0] at h
  have h2 : ((N : ℝ) - 1) / 2 * |x| ≤ y := (mul_le_mul_of_nonneg_right hm (abs_nonneg x)).trans h
  rw [e, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h2

lemma Level.rep (L : Level N j K B) (H : Finset (Sym2 (Fin N))) (l) (hH : NonLoop H)
    (hl : ∀ e ∈ l, ¬e.IsDiag) (hK : H.card + l.length ≤ K) :
    |S j H l| ≤ 2 ^ l.length *
      (pr N j ^ H.card * B (H.card - l.length) * (regs N j).card) :=
  rep_bound (Nat.cast_nonneg _) L.B0 L.anti L.p_pos.le (L.half.trans (by norm_num)) L.mom l H hH
    hl hK

lemma sum_pairs_le {V : Finset (Fin N)} {g : Fin N → Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ V, ∀ y ∈ V.erase x, |g x y| ≤ c) :
    |∑ x ∈ V, ∑ y ∈ V.erase x, g x y| ≤ (V.card : ℝ) ^ 2 * c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ x ∈ V, |∑ y ∈ V.erase x, g x y| ≤ V.card * c := by
    intro x hx
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c (h x hx)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset _ _)) hc
  refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
  rw [nsmul_eq_mul]; ring

lemma sum_one_le {V : Finset (Fin N)} {v : Fin N} {g : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ V.erase v, |g x| ≤ c) : |∑ x ∈ V.erase v, g x| ≤ (V.card : ℝ) * c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset _ _)) hc

lemma nd {x y : Fin N} (h : x ≠ y) : ¬(s(x, y)).IsDiag := by simpa using h

lemma mem_edge {V : Finset (Fin N)} {x y : Fin N} (hx : x ∈ V) (hy : y ∈ V) :
    ∀ z ∈ s(x, y), z ∈ V := by
  intro z hz
  rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption

/-- Bound for a monomial with two pendant edges at two different vertices of `V`. -/
lemma two_pendants (L : Level N j K B) {V : Finset (Fin N)} (hV : 2 * V.card + 4 ≤ N)
    {Γ : Finset (Sym2 (Fin N))} (hΓ : Good V Γ) (hK : Γ.card + 2 ≤ K)
    {u v a b : Fin N} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (ha : a ∉ V) (hb : b ∉ V)
    (hab : a ≠ b) :
    |S j Γ [s(u, a), s(v, b)]| ≤
      (2 * pr N j ^ (Γ.card + 3) * (j : ℝ)⁻¹ * B (Γ.card + 2) +
        16 * (V.card : ℝ) ^ 2 * pr N j ^ (Γ.card + 2) * ((j : ℝ)⁻¹) ^ 2 * B (Γ.card - 2)) *
        (regs N j).card := by
  have hp := L.p_pos
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  set R : ℝ := ((regs N j).card : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set p := pr N j with hpdef
  have hNV : V.card ≤ N := by omega
  have eN : ∀ x : Fin N, ∀ y ∈ Γ, ∀ z ∈ y, z ∈ V := fun _ y hy => (hΓ y hy).2
  have hΓ' : NonLoop Γ := fun e he => (hΓ e he).1
  have hav : a ≠ v := fun e => ha (e ▸ hv)
  have hau : u ≠ a := fun e => ha (e ▸ hu)
  have hbv : v ≠ b := fun e => hb (e ▸ hv)
  have hbu : u ≠ b := fun e => hb (e ▸ hu)
  have hbV' : b ∉ insert a V := by simp [hb, hab.symm]
  have inv1 : Inv (insert a V) (F j Γ [s(u, a)]) := by
    refine inv_F (fun e he x hx => mem_insert_of_mem ((hΓ e he).2 x hx)) fun e he => ?_
    rw [List.mem_singleton] at he
    subst he
    exact mem_edge (mem_insert_of_mem hu) (mem_insert_self _ _)
  have key := pendant (j := j) L.two_le inv1 (v := v) (a := b) (mem_insert_of_mem hv) hbV'
  have conv1 : ∀ e, ∑ G ∈ regs N j, F j Γ [s(u, a)] G * cen j G e = S j Γ [e, s(u, a)] :=
    fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
  simp only [conv1] at key
  rw [S_swap] at key
  have split : (insert a V).erase v = insert a (V.erase v) := by
    rw [erase_insert_of_ne hav]
  have hav' : a ∉ V.erase v := fun h => ha (mem_of_mem_erase h)
  rw [split, sum_insert hav', card_insert_of_notMem ha] at key
  -- the path of length two
  have P2 : |S j Γ [s(v, a), s(u, a)]| ≤ p ^ (Γ.card + 2) * B (Γ.card + 2) * R := by
    have n1 : s(v, a) ∉ Γ := hΓ.notMem ha
    have n2 : s(u, a) ∉ Γ := hΓ.notMem ha
    have n12 : s(v, a) ≠ s(u, a) := fun h => huv (Sym2.congr_left.1 h).symm
    rw [S_two n1 n2 n12]
    have c : (insert s(u, a) (insert s(v, a) Γ)).card = Γ.card + 2 := by
      rw [card_insert_of_notMem (by simp [n2, n12.symm]), card_insert_of_notMem n1]
    have nl : NonLoop (insert s(u, a) (insert s(v, a) Γ)) := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact nd hau
      rcases mem_insert.1 he with rfl | he
      · exact nd (Ne.symm hav)
      exact hΓ' e he
    have := L.mom _ nl (by rw [c]; omega)
    rwa [c] at this
  -- the terms attached inside `V`
  have Q : ∀ c ∈ V.erase v, |S j Γ [s(v, c), s(u, a)]| ≤
      8 * (V.card : ℝ) * p ^ (Γ.card + 1) * s * B (Γ.card - 2) * R := by
    intro c hc
    have hcV := mem_of_mem_erase hc
    have hvc : v ≠ c := (ne_of_mem_erase hc).symm
    have inv2 : Inv V (F j Γ [s(v, c)]) := by
      refine inv_F (fun e he => (hΓ e he).2) fun e he => ?_
      rw [List.mem_singleton] at he
      subst he
      exact mem_edge hv hcV
    have key2 := pendant (j := j) L.two_le inv2 (v := u) (a := a) hu ha
    have conv2 : ∀ e, ∑ G ∈ regs N j, F j Γ [s(v, c)] G * cen j G e = S j Γ [e, s(v, c)] :=
      fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
    simp only [conv2] at key2
    rw [S_swap] at key2
    have bound : |((N - V.card : ℕ) : ℝ) * S j Γ [s(v, c), s(u, a)]| ≤
        (V.card : ℝ) * (4 * (p ^ Γ.card * B (Γ.card - 2) * R)) := by
      rw [key2, abs_neg]
      refine sum_one_le (by have := L.B0 (Γ.card - 2); positivity) fun c' hc' => ?_
      have := L.rep Γ [s(u, c'), s(v, c)] hΓ' (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        exacts [nd (ne_of_mem_erase hc').symm, nd hvc]) (by simpa using hK)
      norm_num at this
      exact this
    have m : ((N : ℝ) - 1) / 2 ≤ ((N - V.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNV]
      have : (2 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast hV
      linarith
    refine (L.div m bound).trans_eq ?_
    rw [← hpdef, ← hsdef, pow_succ]; ring
  have bound : |((N - (V.card + 1) : ℕ) : ℝ) * S j Γ [s(u, a), s(v, b)]| ≤
      p ^ (Γ.card + 2) * B (Γ.card + 2) * R +
        (V.card : ℝ) * (8 * (V.card : ℝ) * p ^ (Γ.card + 1) * s * B (Γ.card - 2) * R) := by
    rw [key, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add P2 (sum_one_le ?_ Q))
    have := L.B0 (Γ.card - 2); positivity
  have m : ((N : ℝ) - 1) / 2 ≤ ((N - (V.card + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast hV
    push_cast
    linarith
  refine (L.div m bound).trans_eq ?_
  rw [← hpdef, ← hsdef]
  ring

/-- Bound for a monomial with a pendant path of length two at `u ∈ V`, the edges of `V` given. -/
lemma pendant_path (L : Level N j K B) {V : Finset (Fin N)} (hV : 2 * V.card + 4 ≤ N)
    {H : Finset (Sym2 (Fin N))} (hH : Good V H) (hK : H.card + 2 ≤ K)
    {u a b : Fin N} (hu : u ∈ V) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b) :
    |S j H [s(a, b), s(u, a)]| ≤
      2 * pr N j * (j : ℝ)⁻¹ *
        ((V.card : ℝ) * (pr N j ^ (H.card + 2) * B (H.card + 2)) +
          (V.card : ℝ) * (4 * pr N j ^ (H.card + 1) * (j : ℝ)⁻¹ * B (H.card - 1)) +
          pr N j ^ (H.card + 1) * B H.card) * (regs N j).card := by
  have hp := L.p_pos
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  set R : ℝ := ((regs N j).card : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set p := pr N j with hpdef
  have hp1 : p ≤ 1 := L.half.trans (by norm_num)
  have hNV : V.card ≤ N := by omega
  have hH' : NonLoop H := fun e he => (hH e he).1
  have hau : u ≠ a := fun e => ha (e ▸ hu)
  have hbV' : b ∉ insert a V := by simp [hb, hab.symm]
  have inv1 : Inv (insert a V) (F j H [s(u, a)]) := by
    refine inv_F (fun e he x hx => mem_insert_of_mem ((hH e he).2 x hx)) fun e he => ?_
    rw [List.mem_singleton] at he
    subst he
    exact mem_edge (mem_insert_of_mem hu) (mem_insert_self _ _)
  have key := pendant (j := j) L.two_le inv1 (v := a) (a := b) (mem_insert_self _ _) hbV'
  have conv1 : ∀ e, ∑ G ∈ regs N j, F j H [s(u, a)] G * cen j G e = S j H [e, s(u, a)] :=
    fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
  simp only [conv1] at key
  rw [erase_insert ha, card_insert_of_notMem ha, ← sum_erase_add V _ hu] at key
  -- the edge `au` is the edge `ua`
  have same : |S j H [s(a, u), s(u, a)]| ≤
      4 * p ^ (H.card + 1) * s * B (H.card - 1) * R * V.card + p ^ (H.card + 1) * B H.card * R := by
    rw [Sym2.eq_swap (a := a), S_sq]
    have inv2 : Inv V (F j H []) := inv_F (fun e he => (hH e he).2) (by simp)
    have key2 := pendant (j := j) L.two_le inv2 (v := u) (a := a) hu ha
    have conv2 : ∀ e, ∑ G ∈ regs N j, F j H [] G * cen j G e = S j H [e] :=
      fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
    simp only [conv2] at key2
    have bound : |((N - V.card : ℕ) : ℝ) * S j H [s(u, a)]| ≤
        (V.card : ℝ) * (2 * (p ^ H.card * B (H.card - 1) * R)) := by
      rw [key2, abs_neg]
      refine sum_one_le (by have := L.B0 (H.card - 1); positivity) fun c' hc' => ?_
      have := L.rep H [s(u, c')] hH' (by
        intro e he
        rw [List.mem_singleton] at he
        subst he
        exact nd (ne_of_mem_erase hc').symm) (by simp; omega)
      simpa using this
    have m : ((N : ℝ) - 1) / 2 ≤ ((N - V.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNV]
      have : (2 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast hV
      linarith
    have one := L.div m bound
    rw [← hpdef, ← hsdef] at one
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      have c : |1 - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      refine (mul_le_of_le_one_left (abs_nonneg _) c).trans (one.trans_eq ?_)
      rw [pow_succ]; ring
    · have c0 : 0 ≤ p * (1 - p) := mul_nonneg hp.le (by linarith)
      have c1 : p * (1 - p) ≤ p := mul_le_of_le_one_right hp.le (by linarith)
      rw [abs_mul, abs_of_nonneg c0]
      refine (mul_le_mul c1 (L.mom H hH' (by omega)) (abs_nonneg _) hp.le).trans_eq ?_
      rw [← hR, ← hpdef, pow_succ]; ring
  have other : ∀ c ∈ V.erase u, |S j H [s(a, c), s(u, a)]| ≤ p ^ (H.card + 2) * B (H.card + 2) * R := by
    intro c hc
    have hcu : c ≠ u := ne_of_mem_erase hc
    have hca : a ≠ c := fun e => ha (e ▸ mem_of_mem_erase hc)
    have n1 : s(a, c) ∉ H := by rw [Sym2.eq_swap]; exact hH.notMem ha
    have n2 : s(u, a) ∉ H := hH.notMem ha
    have n12 : s(a, c) ≠ s(u, a) := by
      rw [Sym2.eq_swap (a := u)]
      exact fun h => hcu (Sym2.congr_right.1 h)
    rw [S_two n1 n2 n12]
    have c2 : (insert s(u, a) (insert s(a, c) H)).card = H.card + 2 := by
      rw [card_insert_of_notMem (by simp [n2, n12.symm]), card_insert_of_notMem n1]
    have nl : NonLoop (insert s(u, a) (insert s(a, c) H)) := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact nd hau
      rcases mem_insert.1 he with rfl | he
      · exact nd hca
      exact hH' e he
    have := L.mom _ nl (by rw [c2]; omega)
    rwa [c2] at this
  have bound : |((N - (V.card + 1) : ℕ) : ℝ) * S j H [s(a, b), s(u, a)]| ≤
      (V.card : ℝ) * (p ^ (H.card + 2) * B (H.card + 2) * R) +
        (4 * p ^ (H.card + 1) * s * B (H.card - 1) * R * V.card +
          p ^ (H.card + 1) * B H.card * R) := by
    rw [key, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add (sum_one_le ?_ other) same)
    have := L.B0 (H.card + 2); positivity
  have m : ((N : ℝ) - 1) / 2 ≤ ((N - (V.card + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast hV
    push_cast
    linarith
  refine (L.div m bound).trans_eq ?_
  rw [← hpdef, ← hsdef]
  ring

set_option maxHeartbeats 2000000 in
/-- **The recursion.** One switching step at the edge `uv`, with two new vertices `a`, `b`. -/
lemma recursion (L : Level N j K B) {V : Finset (Fin N)} (hV : 2 * V.card + 4 ≤ N)
    {G0 : Finset (Sym2 (Fin N))} (hG : Good V G0) {u v a b : Fin N} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (hE : s(u, v) ∉ G0) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b)
    (hK : G0.card + 3 ≤ K) {T : ℝ} (hT0 : 0 ≤ T)
    (hT1 : (j : ℝ)⁻¹ * B (G0.card - 1) ≤ T) (hT2 : ((j : ℝ)⁻¹) ^ 2 * B (G0.card - 2) ≤ T) :
    |Mo j (insert s(u, v) G0)| ≤
      2 * |Mo j (insert s(u, a) (insert s(a, b) (insert s(b, v) G0)))| / pr N j +
        200 * ((V.card : ℝ) + 1) ^ 2 * pr N j ^ (G0.card + 1) * T * (regs N j).card := by
  have hp := L.p_pos
  have hs : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hs1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast L.j1)
  set R : ℝ := ((regs N j).card : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set s : ℝ := (j : ℝ)⁻¹ with hsdef
  set p := pr N j with hpdef
  have hph : p ≤ 1 / 2 := L.half
  have hp1 : p ≤ 1 := hph.trans (by norm_num)
  set H := insert s(u, v) G0 with hHdef
  set g := G0.card with hg
  set w : ℝ := (V.card : ℝ) with hw
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hNV : V.card ≤ N := by omega
  have hHc : H.card = g + 1 := card_insert_of_notMem hE
  have hHgood : Good V H := hG.insert huv hu hv
  have hH' : NonLoop H := fun e he => (hHgood e he).1
  have hG' : NonLoop G0 := fun e he => (hG e he).1
  have hua : u ≠ a := fun e => ha (e ▸ hu)
  have hub : u ≠ b := fun e => hb (e ▸ hu)
  have hva : v ≠ a := fun e => ha (e ▸ hv)
  have hvb : v ≠ b := fun e => hb (e ▸ hv)
  have nab : s(a, b) ∉ G0 := fun h => ha ((hG _ h).2 a (Sym2.mem_mk_left _ _))
  have nua : s(u, a) ∉ G0 := hG.notMem ha
  have nvb : s(v, b) ∉ G0 := hG.notMem hb
  -- all the B's and powers
  have B1 : ∀ k, g - 1 ≤ k → s * B k ≤ T := fun k hk =>
    (mul_le_mul_of_nonneg_left (L.anti hk) hs).trans hT1
  have B2 : ∀ k, g - 2 ≤ k → s ^ 2 * B k ≤ T := fun k hk =>
    (mul_le_mul_of_nonneg_left (L.anti hk) (pow_nonneg hs 2)).trans hT2
  have pw : ∀ k, g + 1 ≤ k → p ^ k ≤ p ^ (g + 1) := fun k hk =>
    pow_le_pow_of_le_one hp.le hp1 hk
  set Q := p ^ (g + 1) * T with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (pow_nonneg hp.le _) hT0
  have term : ∀ (k : ℕ) (x : ℝ), g + 1 ≤ k → x ≤ T → 0 ≤ x → p ^ k * x ≤ Q := fun k x hk hx hx0 =>
    mul_le_mul (pw k hk) hx hx0 (pow_nonneg hp.le _)
  have sB0 : ∀ k, 0 ≤ s * B k := fun k => mul_nonneg hs (L.B0 k)
  have ssB0 : ∀ k, 0 ≤ s ^ 2 * B k := fun k => mul_nonneg (pow_nonneg hs 2) (L.B0 k)
  have s2le : ∀ k, s ^ 2 * B k ≤ s * B k := fun k => by
    refine mul_le_mul_of_nonneg_right ?_ (L.B0 k)
    rw [sq]; exact mul_le_of_le_one_left hs hs1
  -- the disjoint edge
  have mm : ∀ x : ℝ, ((N : ℝ) - 1) / 2 ≤ ((N - V.card : ℕ) : ℝ) ∧
      ((N : ℝ) - 1) / 2 ≤ ((N - V.card - 1 : ℕ) : ℝ) := by
    intro _
    have : (2 * V.card + 4 : ℝ) ≤ N := by exact_mod_cast hV
    rw [Nat.cast_sub (show 1 ≤ N - V.card by omega), Nat.cast_sub hNV]
    push_cast
    constructor <;> linarith
  have dis : ∀ (Γ : Finset (Sym2 (Fin N))), Good V Γ → Γ.card + 1 ≤ K →
      |S j Γ [s(a, b)]| ≤ 8 * w ^ 2 * p ^ (Γ.card + 2) * s ^ 2 * B (Γ.card - 1) * R := by
    intro Γ hΓ hΓK
    have inv0 : Inv V (F j Γ []) := inv_F (fun e he => (hΓ e he).2) (by simp)
    have key := disjoint_edge (j := j) L.two_le inv0 hab ha hb
    have conv : ∀ e, ∑ G ∈ regs N j, F j Γ [] G * cen j G e = S j Γ [e] :=
      fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
    simp only [conv] at key
    have bound : |((N - V.card : ℕ) : ℝ) * (((N - V.card - 1 : ℕ) : ℝ) * S j Γ [s(a, b)])| ≤
        w ^ 2 * (2 * (p ^ Γ.card * B (Γ.card - 1) * R)) := by
      rw [← mul_assoc, key]
      refine sum_pairs_le (by have := L.B0 (Γ.card - 1); positivity) fun x hx y hy => ?_
      have := L.rep Γ [s(x, y)] (fun e he => (hΓ e he).1) (by
        intro e he
        rw [List.mem_singleton] at he
        subst he
        exact nd (ne_of_mem_erase hy).symm) (by simpa using hΓK)
      simpa using this
    have h1 := L.div (mm 0).1 bound
    have h2 := L.div (mm 0).2 h1
    refine h2.trans_eq ?_
    rw [← hpdef, ← hsdef]
    ring
  -- the pendant edges
  have pen : ∀ x y : Fin N, x ∈ V → y ∉ V → |S j G0 [s(x, y)]| ≤ 4 * w * Q * R := by
    intro x y hx hy
    have inv0 : Inv V (F j G0 []) := inv_F (fun e he => (hG e he).2) (by simp)
    have key := pendant (j := j) L.two_le inv0 (v := x) (a := y) hx hy
    have conv : ∀ e, ∑ G ∈ regs N j, F j G0 [] G * cen j G e = S j G0 [e] :=
      fun e => sum_congr rfl fun G _ => (F_cons _ _ _ _).symm
    simp only [conv] at key
    have bound : |((N - V.card : ℕ) : ℝ) * S j G0 [s(x, y)]| ≤
        w * (2 * (p ^ g * B (g - 1) * R)) := by
      rw [key, abs_neg]
      refine sum_one_le (by have := L.B0 (g - 1); positivity) fun c hc => ?_
      have := L.rep G0 [s(x, c)] hG' (by
        intro e he
        rw [List.mem_singleton] at he
        subst he
        exact nd (ne_of_mem_erase hc).symm) (by simp; omega)
      simpa using this
    refine (L.div (mm 0).1 bound).trans ?_
    rw [← hpdef, ← hsdef]
    have h := term (g + 1) (s * B (g - 1)) le_rfl (B1 _ le_rfl) (sB0 _)
    have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 * w * R by positivity)
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    rw [pow_succ]; ring
  have Y : |S j G0 [s(a, b)]| ≤ 8 * w ^ 2 * Q * R := by
    refine (dis G0 hG (by omega)).trans ?_
    have h := term (g + 2) (s ^ 2 * B (g - 1)) (by omega) (B2 _ (by omega)) (ssB0 _)
    have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8 * w ^ 2 * R by positivity)
    refine le_trans (le_of_eq (by rw [← hg]; ring)) (this.trans_eq (by ring))
  have XY : |S j G0 [s(u, v), s(a, b)]| ≤ p * (8 * w ^ 2 * Q * R) := by
    rw [S_insert hE]
    refine (dis H hHgood (by omega)).trans ?_
    have h := term (g + 2) (s ^ 2 * B g) (by omega) (B2 _ (by omega)) (ssB0 _)
    have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8 * w ^ 2 * R * p by positivity)
    have e1 : H.card - 1 = g := by omega
    rw [e1, hHc]
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    rw [show g + 1 + 2 = (g + 2) + 1 by ring, pow_succ]; ring
  -- two pendant edges
  have two : ∀ Γ : Finset (Sym2 (Fin N)), Good V Γ → g ≤ Γ.card → Γ.card ≤ g + 1 →
      |S j Γ [s(u, a), s(v, b)]| ≤ p ^ (Γ.card - g + 1) * ((2 + 16 * w ^ 2) * Q * R) := by
    intro Γ hΓ h1 h2
    refine (two_pendants L hV hΓ (by omega) hu hv huv ha hb hab).trans ?_
    rw [← hpdef, ← hsdef, ← hR, ← hw]
    obtain ⟨d, hd⟩ : ∃ d, Γ.card = g + d := ⟨Γ.card - g, by omega⟩
    have e : Γ.card - g + 1 = d + 1 := by omega
    rw [e]
    have t1 := term (g + 2) (s * B (Γ.card + 2)) (by omega) (B1 _ (by omega)) (sB0 _)
    have t2 := term (g + 1) (s ^ 2 * B (Γ.card - 2)) le_rfl (B2 _ (by omega)) (ssB0 _)
    have a1 := mul_le_mul_of_nonneg_left t1 (show (0:ℝ) ≤ 2 * p ^ (d + 1) * R by positivity)
    have a2 := mul_le_mul_of_nonneg_left t2
      (show (0:ℝ) ≤ 16 * w ^ 2 * p ^ (d + 1) * R by positivity)
    have e1 : 2 * p ^ (Γ.card + 3) * s * B (Γ.card + 2) * R =
        2 * p ^ (d + 1) * R * (p ^ (g + 2) * (s * B (Γ.card + 2))) := by
      rw [show Γ.card + 3 = (d + 1) + (g + 2) by omega, pow_add]; ring
    have e2 : 16 * w ^ 2 * p ^ (Γ.card + 2) * s ^ 2 * B (Γ.card - 2) * R =
        16 * w ^ 2 * p ^ (d + 1) * R * (p ^ (g + 1) * (s ^ 2 * B (Γ.card - 2))) := by
      rw [show Γ.card + 2 = (d + 1) + (g + 1) by omega, pow_add]; ring
    rw [add_mul, e1, e2]
    exact (add_le_add a1 a2).trans_eq (by ring)
  have ZW : |S j G0 [s(u, a), s(v, b)]| ≤ p * ((2 + 16 * w ^ 2) * Q * R) := by
    have := two G0 hG le_rfl (by omega)
    rwa [show G0.card - g + 1 = 1 by omega, pow_one] at this
  have XZW : |S j G0 [s(u, v), s(u, a), s(v, b)]| ≤ p * ((2 + 16 * w ^ 2) * Q * R) := by
    rw [S_insert hE]
    refine (two H hHgood (by omega) (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show H.card - g + 1 = 2 by omega, sq]
    exact mul_le_of_le_one_left hp.le hp1
  -- pendant paths
  have path : ∀ x y z : Fin N, x ∈ V → y ∉ V → z ∉ V → y ≠ z →
      |S j H [s(y, z), s(x, y)]| ≤ p * ((12 * w + 2) * Q * R) := by
    intro x y z hx hy hz hyz
    refine (pendant_path L hV hHgood (by omega) hx hy hz hyz).trans ?_
    rw [← hpdef, ← hsdef, ← hR, ← hw, hHc, show g + 1 - 1 = g by omega]
    have t1 := term (g + 3) (s * B (g + 3)) (by omega) (B1 _ (by omega)) (sB0 _)
    have t2 := term (g + 2) (s ^ 2 * B g) (by omega) (B2 _ (by omega)) (ssB0 _)
    have t3 := term (g + 2) (s * B (g + 1)) (by omega) (B1 _ (by omega)) (sB0 _)
    have a1 := mul_le_mul_of_nonneg_left t1 (show (0:ℝ) ≤ 2 * p * w * R by positivity)
    have a2 := mul_le_mul_of_nonneg_left t2 (show (0:ℝ) ≤ 8 * p * w * R by positivity)
    have a3 := mul_le_mul_of_nonneg_left t3 (show (0:ℝ) ≤ 2 * p * R by positivity)
    have a4 : 0 ≤ p * (2 * w * Q * R) := by positivity
    have e : 2 * p * s * (w * (p ^ (g + 1 + 2) * B (g + 1 + 2)) +
          w * (4 * p ^ (g + 1 + 1) * s * B g) + p ^ (g + 1 + 1) * B (g + 1)) * R =
        2 * p * w * R * (p ^ (g + 3) * (s * B (g + 3))) +
          8 * p * w * R * (p ^ (g + 2) * (s ^ 2 * B g)) +
          2 * p * R * (p ^ (g + 2) * (s * B (g + 1))) := by
      rw [show g + 1 + 2 = g + 3 by ring, show g + 1 + 1 = g + 2 by ring]; ring
    rw [e]
    exact (add_le_add (add_le_add a1 a2) a3).trans (by
      have : 2 * p * w * R * Q + 8 * p * w * R * Q + 2 * p * R * Q ≤
          p * ((12 * w + 2) * Q * R) := by nlinarith [a4]
      exact this)
  have XYZ : |S j G0 [s(u, v), s(a, b), s(u, a)]| ≤ p * ((12 * w + 2) * Q * R) := by
    rw [S_insert hE]
    exact path u a b hu ha hb hab
  have XYW : |S j G0 [s(u, v), s(a, b), s(v, b)]| ≤ p * ((12 * w + 2) * Q * R) := by
    rw [S_insert hE, Sym2.eq_swap (a := a)]
    exact path v b a hv hb ha hab.symm
  -- the main term
  have X : S j G0 [s(u, v)] = Mo j H := S_insert hE []
  have P : S j G0 [s(a, b), s(u, a), s(v, b)] =
      Mo j (insert s(u, a) (insert s(a, b) (insert s(b, v) G0))) := by
    have n1 : s(b, v) ∉ G0 := by rw [Sym2.eq_swap]; exact nvb
    have n2 : s(a, b) ∉ insert s(b, v) G0 := by
      rw [mem_insert, not_or]
      refine ⟨?_, nab⟩
      rw [Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      exacts [hab h, hva h.symm]
    have n3 : s(u, a) ∉ insert s(a, b) (insert s(b, v) G0) := by
      rw [mem_insert, mem_insert, not_or, not_or]
      refine ⟨?_, ?_, nua⟩ <;> rw [Sym2.eq_iff] <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [hua h, hub h, hub h, huv h]
    rw [S_swap, Mo, ← S_insert n3, ← S_insert n2, ← S_insert n1, Sym2.eq_swap (a := b)]
    refine sum_congr rfl fun G _ => ?_
    simp only [F_cons]; ring
  have id := switch_centred (j := j) huv hab hua hub hva hvb hE nab nua nvb
  rw [← hpdef, X, P] at id
  set x := Mo j H
  set m := Mo j (insert s(u, a) (insert s(a, b) (insert s(b, v) G0)))
  have pq : p / 2 ≤ p * (1 - p) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by norm_num; linarith) hp.le
  have pq0 : 0 ≤ p * (1 - p) := mul_nonneg hp.le (by linarith)
  have pq1 : p * (1 - p) ≤ p := mul_le_of_le_one_right hp.le (by linarith)
  have c1 : |p - (1 - p)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  -- assemble
  have main : p * (1 - p) * |x| ≤ |m| +
      p * ((8 * w ^ 2 + 8 * w + 2 * (2 + 16 * w ^ 2) + 8 * w ^ 2 + 2 * (12 * w + 2)) * Q * R) := by
    have e : p * (1 - p) * x = -(m + p * (1 - p) *
          (S j G0 [s(a, b)] - S j G0 [s(u, a)] - S j G0 [s(v, b)]) +
        (p - (1 - p)) * (S j G0 [s(u, a), s(v, b)] - S j G0 [s(u, v), s(a, b)]) +
        S j G0 [s(u, v), s(u, a), s(v, b)] -
        S j G0 [s(u, v), s(a, b), s(u, a)] - S j G0 [s(u, v), s(a, b), s(v, b)]) := by
      linear_combination id
    have h1 : p * (1 - p) * |x| = |p * (1 - p) * x| := by rw [abs_mul _ x, abs_of_nonneg pq0]
    rw [h1, e, abs_neg]
    have t1 : |p * (1 - p) * (S j G0 [s(a, b)] - S j G0 [s(u, a)] - S j G0 [s(v, b)])| ≤
        p * (8 * w ^ 2 * Q * R + 4 * w * Q * R + 4 * w * Q * R) := by
      rw [abs_mul, abs_of_nonneg pq0]
      refine mul_le_mul pq1 ?_ (abs_nonneg _) hp.le
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add Y ?_)) ?_)
      exacts [pen u a hu ha, pen v b hv hb]
    have t2 : |(p - (1 - p)) * (S j G0 [s(u, a), s(v, b)] - S j G0 [s(u, v), s(a, b)])| ≤
        p * ((2 + 16 * w ^ 2) * Q * R) + p * (8 * w ^ 2 * Q * R) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans
        ((abs_sub _ _).trans (add_le_add ZW XY))
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add le_rfl t1)) t2)) XZW)) XYZ)) XYW).trans_eq ?_)
    ring
  have C : 8 * w ^ 2 + 8 * w + 2 * (2 + 16 * w ^ 2) + 8 * w ^ 2 + 2 * (12 * w + 2) ≤
      100 * (w + 1) ^ 2 := by nlinarith
  have main' : p / 2 * |x| ≤ |m| + p * (100 * (w + 1) ^ 2 * Q * R) := by
    refine (mul_le_mul_of_nonneg_right pq (abs_nonneg _)).trans (main.trans ?_)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C hQ0) hR0
  have goal : p * (2 * |m| / p + 200 * (w + 1) ^ 2 * p ^ (g + 1) * T * R) =
      2 * (|m| + p * (100 * (w + 1) ^ 2 * Q * R)) := by
    rw [hQ]; field_simp; ring
  refine le_of_mul_le_mul_left ?_ hp
  rw [goal]
  linarith

end

end

end OneFactorizations.CentredMoments
