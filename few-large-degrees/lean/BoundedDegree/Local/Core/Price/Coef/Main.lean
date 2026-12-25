module

public import BoundedDegree.Local.Core.Price.Coef.Bound

@[expose] public section

/-!
# `CoefCore`
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open scoped Real Classical Topology

noncomputable section

variable {N L Δ j a n : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}

/-- The items of a type assignment and a placement. -/
def itm (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) (i : Fin n) : It N L :=
  (τ i, (g (i, 0), g (i, 1)))

def itmEquiv : (Fin n → It N L) ≃ (Fin n → TT L) × (Fin n × Fin 2 → Fin N) where
  toFun h := (fun i => (h i).1, fun p => if p.2 = 0 then (h p.1).2.1 else (h p.1).2.2)
  invFun q := itm q.1 q.2
  left_inv h := by funext i; simp [itm]
  right_inv q := by
    refine Prod.ext rfl (funext fun p => ?_)
    obtain ⟨i, k⟩ := p
    fin_cases k <;> simp [itm]

/-- Only links contribute. -/
lemma sum_links (F : (Fin n → Al N L) → ℂ) (hF : ∀ f, (∃ i v, f i = Sum.inr v) → F f = 0) :
    ∑ f, F f = ∑ τ : Fin n → TT L, ∑ g : Fin n × Fin 2 → Fin N,
      F fun i => Sum.inl (itm τ g i) := by
  have inj : Function.Injective fun (h : Fin n → It N L) (i : Fin n) => (Sum.inl (h i) : Al N L) :=
    fun h h' e => funext fun i => Sum.inl_injective (congrFun e i)
  have e1 : ∑ f, F f = ∑ h : Fin n → It N L, F fun i => Sum.inl (h i) := by
    refine (Fintype.sum_of_injective _ inj _ F (fun f hf => hF f ?_) fun _ => rfl).symm
    by_contra hc
    refine hf ?_
    have : ∀ i, ∃ x : It N L, Sum.inl x = f i := by
      intro i
      rcases hfi : f i with x | v
      · exact ⟨x, rfl⟩
      · exact absurd ⟨i, v, hfi⟩ hc
    choose x hx using this
    exact ⟨x, funext hx⟩
  rw [e1, ← Equiv.sum_comp (itmEquiv (N := N) (L := L) (n := n)).symm, Fintype.sum_prod_type]
  rfl

lemma c1_inr (m0 : Fin N → ℂ) (v : Fin N) : c1 (L := L) G S j a m0 (Sum.inr v) = 0 := by
  simp [c1, Wt]

lemma c1_inl (m0 : Fin N → ℂ) (i : It N L) : c1 G S j a m0 (Sum.inl i) = cf G S j m0 i := by
  simp [c1, Wt]

lemma card_image_links (g : Fin n × Fin 2 → Fin N) (h : ConnG g) (hn : 0 < n) :
    (univ.image g).card ≤ n + 1 := by
  set V := univ.image g with hV
  set v := V.card with hv
  set e := V.equivFin with he
  set s : Fin n × Fin 2 → Fin v := fun p => e ⟨g p, mem_image_of_mem _ (mem_univ _)⟩ with hs
  have hg : ∀ p, ((e.symm (s p) : V) : Fin N) = g p := fun p => by simp [hs]
  have hsurj : Function.Surjective s := by
    intro u
    obtain ⟨p, -, hp⟩ := mem_image.1 (e.symm u).2
    refine ⟨p, e.symm.injective (Subtype.ext ?_)⟩
    rw [hg, hp]
  have hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)) := by
    intro P hP ⟨u1, hu1⟩ u
    set Q : Fin N → Prop := fun y => ∃ a : Fin v, ((e.symm a : V) : Fin N) = y ∧ P a with hQ
    have hQs : ∀ p, Q (g p) ↔ P (s p) := by
      intro p
      constructor
      · rintro ⟨a, ha, hPa⟩
        have : a = s p := e.symm.injective (Subtype.ext (by rw [ha, hg]))
        rwa [this] at hPa
      · exact fun hp => ⟨s p, hg p, hp⟩
    have := h Q (fun i => by rw [hQs, hQs]; exact hP i) (by
      obtain ⟨p, hp⟩ := hsurj u1
      exact ⟨p, (hQs p).2 (by rw [hp]; exact hu1)⟩)
    obtain ⟨p, hp⟩ := hsurj u
    have h2 := (hQs p).1 (this p)
    rwa [hp] at h2
  have hv0 : 0 < v := Fin.pos_iff_nonempty.2 ⟨s (⟨0, hn⟩, 0)⟩
  exact conn_le hc hv0

/-! ## Facts about the items -/

lemma ex_sum (i : It N L) : ∑ w, ex (Sum.inl i) w = ta i.1 + tb i.1 := by
  simp [ex, sum_add_distrib]

lemma ex_sum_le (i : It N L) : ∑ w, ex (Sum.inl i) w ≤ 2 * L := by
  rw [ex_sum, two_mul]
  exact Nat.add_le_add (Nat.lt_succ_iff.1 i.1.2.2.1.isLt) (Nat.lt_succ_iff.1 i.1.2.2.2.isLt)

lemma ex_link_ne (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) (i : Fin n) (w : Fin N)
    (h : ex (Sum.inl (itm τ g i)) w ≠ 0) : w = g (i, 0) ∨ w = g (i, 1) := by
  by_contra hc
  rw [not_or] at hc
  exact h (by simp [ex, itm, hc.1, hc.2])

lemma ex_link_zero (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) (i : Fin n) (w : Fin N)
    (h0 : w ≠ g (i, 0)) (h1 : w ≠ g (i, 1)) : ex (Sum.inl (itm τ g i)) w = 0 := by
  by_contra h
  rcases ex_link_ne τ g i w h with h' | h'
  exacts [h0 h', h1 h']

/-- Good placements: every coefficient can be nonzero. -/
def Good (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (τ : Fin n → TT L)
    (g : Fin n × Fin 2 → Fin N) : Prop := ∀ i, bs G S j (itm τ g i) ≠ 0

lemma good_okk {τ : Fin n → TT L} {g : Fin n × Fin 2 → Fin N} (h : Good G S j τ g) (i : Fin n) :
    okk (τ i) := by
  have := h i
  unfold bs at this
  split_ifs at this with h1 h2 h3
  all_goals first | exact h1.2.2 | exact absurd rfl this

lemma okk_tk {t : TT L} (h : okk t) : 1 ≤ tk t ∧ (tk t = 1 → ta t = 1 ∧ tb t = 1) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨-, h2, -, -⟩
  · exact ⟨by omega, fun _ => ⟨h2, h3⟩⟩
  · exact ⟨by omega, fun h => by omega⟩

lemma prod_bt_le (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) (h : ∀ i, 1 ≤ tk (τ i))
    {q : ℕ} (hq : ∑ i, tk (τ i) = q) :
    ∏ i, bt G S j (itm τ g i) ≤ lw G j (fun i => (τ i).1) g * (1 / (j : ℝ)) ^ (q - n) := by
  have e : ∑ i, (tk (τ i) - 1) = q - n := by
    have : ∑ i, (tk (τ i) - 1) + ∑ _i : Fin n, 1 = ∑ i, tk (τ i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hq] at this
    omega
  unfold bt
  rw [prod_mul_distrib]
  have e2 : ∏ i, (1 / (j : ℝ)) ^ (tk (itm τ g i).1 - 1) = (1 / (j : ℝ)) ^ (q - n) := by
    rw [prod_pow_eq_pow_sum, ← e]
    rfl
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold lw
  refine prod_le_prod₀ (fun i _ => bs_nn _) fun i _ => ?_
  unfold bs itm
  dsimp only
  split_ifs <;> first | exact le_rfl | positivity

/-- The final counting, with a vertex `w`. -/
def Cd (j : ℕ) (g : Fin n × Fin 2 → Fin N) (V : ℕ) (w : Fin N) : Prop :=
  ConnG g ∧ (univ.image g).card ≤ V ∧ w ∈ univ.image g

lemma count_step (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N) (τ : Fin n → Bool) (w : Fin N)
    (q : ℕ) (hq : n ≤ q) (hq0 : 0 < q) :
    (∑ g : Fin n × Fin 2 → Fin N,
        if Cd j g (if q = n then n else n + 1) w then lw G j τ g else 0)
      * (1 / (j : ℝ)) ^ (q - n) ≤ Pn n / j := by
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have P0 : 0 ≤ Pn n := by unfold Pn; positivity
  set V := if q = n then n else n + 1 with hV
  have hVn : V ≤ n + 1 := by rw [hV]; split_ifs <;> omega
  have h1 := count_links G j hG hj hjN τ w V hVn
  have h2 : (∑ g : Fin n × Fin 2 → Fin N, if Cd j g V w then lw G j τ g else 0)
      ≤ Pn n / (j : ℝ) ^ (n + 1 - V) := by
    refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h1
    unfold Cd
    congr
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [one_div_pow, div_mul_div_comm, mul_one, ← pow_add]
  refine div_le_div_of_nonneg_left P0 (by positivity) ?_
  refine (pow_one (j : ℝ)).symm.le.trans (pow_le_pow_right₀ j1 ?_)
  rw [hV]; split_ifs <;> omega

section Cum
variable (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

local notation "s" => sys G S j a b x1 hx hd L

lemma sum_e_le {m : ℕ} (f : Fin m → Al N L) (B : Finset (Fin m)) :
    ∑ w, ∑ i ∈ B, (s).e (f i) w ≤ ∑ i, ∑ w, ex (f i) w := by
  rw [sum_comm]
  exact sum_le_sum_of_subset (subset_univ B)

lemma Mf_eq {m : ℕ} (f : Fin m → Al N L) (B : Finset (Fin m)) :
    Cum.Mf (s).Mm f B = ∏ w, (s).mu w (∑ i ∈ B, (s).e (f i) w) := by
  unfold Cum.Mf Sys.Mm
  refine prod_congr rfl fun w _ => ?_
  rw [Multiset.map_map]
  rfl

lemma prod_Ab {m : ℕ} (f : Fin m → Al N L) (B : Finset (Fin m))
    (he : ∑ i, ∑ w, ex (f i) w ≤ Qd L) :
    ∏ w, Ab Δ ^ (∑ i ∈ B, (s).e (f i) w) ≤ AQ L Δ := by
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (Ab_one Δ) ((sum_e_le b x1 hx hd f B).trans he)

lemma norm_Mf {m : ℕ} (f : Fin m → Al N L) (B : Finset (Fin m))
    (he : ∑ i, ∑ w, ex (f i) w ≤ Qd L) : ‖Cum.Mf (s).Mm f B‖ ≤ AQ L Δ := by
  rw [Mf_eq b x1 hx hd, norm_prod]
  refine le_trans ?_ (prod_Ab b x1 hx hd f B he)
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => norm_mu b x1 hx hd _ _

lemma norm_cum_f {m : ℕ} (f : Fin m → Al N L) (hm : m ≤ L + 2)
    (he : ∑ i, ∑ w, ex (f i) w ≤ Qd L) : ‖cum (Cum.Mf (s).Mm f) univ‖ ≤ cB (AQ L Δ) (L + 2) :=
  norm_cum_le _ (le_trans zero_le_one (AQ_one L Δ)) _ univ (by simpa using hm)
    fun B _ => norm_Mf b x1 hx hd f B he

/-- Connectivity, from a nonzero cumulant, for links and possibly other items at one vertex. -/
lemma conn_of_cum {m : ℕ} (f : Fin m → Al N L) (g : Fin n × Fin 2 → Fin N)
    (ι : Fin n → Fin m) (inj : Function.Injective ι)
    (hlink : ∀ i w, w ≠ g (i, 0) → w ≠ g (i, 1) → ex (f (ι i)) w = 0)
    (hR : ∀ k, (∃ i, ι i = k) ∨ ∀ w w', ex (f k) w ≠ 0 → ex (f k) w' ≠ 0 → w = w')
    (hk : cum (Cum.Mf (s).Mm f) univ ≠ 0) : ConnG g := by
  intro P hP ⟨q0, hq0⟩ q
  by_contra hq
  have hPi : ∀ (i : Fin n) (c : Fin 2), P (g (i, c)) ↔ P (g (i, 0)) := by
    intro i c
    fin_cases c
    · exact Iff.rfl
    · exact (hP i).symm
  set Q : Fin m → Prop := fun k => (∃ i, ι i = k ∧ P (g (i, 0)))
    ∨ ((∀ i, ι i ≠ k) ∧ ∃ w, ex (f k) w ≠ 0 ∧ P w) with hQ
  have Ql : ∀ i, Q (ι i) ↔ P (g (i, 0)) := by
    intro i
    constructor
    · rintro (⟨i', h1, h2⟩ | ⟨h1, -⟩)
      · rwa [inj h1] at h2
      · exact absurd rfl (h1 i)
    · exact fun h => Or.inl ⟨i, rfl, h⟩
  have side : ∀ k w, ex (f k) w ≠ 0 → (P w ↔ Q k) := by
    intro k w hw
    by_cases h : ∃ i, ι i = k
    · obtain ⟨i, rfl⟩ := h
      rw [Ql]
      by_cases h0 : w = g (i, 0)
      · rw [h0]
      by_cases h1 : w = g (i, 1)
      · rw [h1]; exact hPi i 1
      exact absurd (hlink i w h0 h1) hw
    · have h1 := (hR k).resolve_left h
      push Not at h
      constructor
      · exact fun hP => Or.inr ⟨h, w, hw, hP⟩
      · rintro (⟨i, h2, -⟩ | ⟨-, w', hw', hP'⟩)
        · exact absurd h2 (h i)
        · rwa [h1 w w' hw hw']
  apply hk
  refine (s).cum_split f Q ?_ ?_ fun w => ?_
  · exact ⟨ι q0.1, (Ql _).2 ((hPi q0.1 q0.2).1 hq0)⟩
  · exact ⟨ι q.1, fun h => hq ((hPi q.1 q.2).2 ((Ql _).1 h))⟩
  · by_cases hw : P w
    · right
      intro k hk'
      by_contra h
      exact hk' ((side k w h).1 hw)
    · left
      intro k hk'
      by_contra h
      exact hw ((side k w h).2 hk')

end Cum

end

end BoundedDegree.Local.Core.Coef
