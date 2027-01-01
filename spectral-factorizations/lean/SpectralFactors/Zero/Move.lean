module

public import SpectralFactors.Zero.Bounds

@[expose] public section

/-! Obtaining the exact prescribed size on either side of the starting cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits

namespace Zero

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {b : V → Bool}
variable {d R r r₀ k a : ℕ} {c N X Y : ℝ} {C : Bool → Edges V}

lemma move (p : Plan R d r r₀ c) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (h : Chosen G C R d c N) (hh : |(G.card:ℝ)-N/2| ≤ Scale.error R*N)
    (hk : |(k:ℝ)-c*N| ≤ Scale.error R*N) (hn : 0 < N) :
    ∃ H, H ⊆ G ∧ H.card = k ∧ ∀ x, |(deg H x:ℝ) - deg (C true) x| ≤ tiny R 102*d := by
  let m := tiny R 116*N
  let K := tiny R 102*d
  have z := p.scale
  have hs : Supply G C (fun _ => G) m K d :=
    ⟨hg,h.valid,fun i x => real_card ((deg_mono (h.valid.sub i) x).trans (hd x)),
      (mul_pos (z.tiny_pos _) hn).le,scale_fit z (by decide),z.dpos.le⟩
  have ht (i j : Bool) (hne : i ≠ j) : Rich C (fun _ => G) m K d i j := by
    refine ⟨hne,?_⟩
    have he : C i ∩ G = C i := by
      ext e
      exact mem_inter.trans ⟨And.left,fun h' => ⟨h',h.valid.sub i h'⟩⟩
    rw [he]
    exact (price_zero z hn).trans_le (resources p h hh hn i)
  obtain ⟨Q,hq,hn',hc⟩ :=
    direct_quota hs ht (demand_sum G k) (demand_close p h hh hk hn)
  have he : ((Q true).card:ℤ) = k := hn' true
  exact ⟨Q true,hq.sub _,by exact_mod_cast he,degree_diff hc true⟩

lemma degree_error (z : Large R d) : 2*Scale.error R ≤ tiny R 102 :=
  z.absorb (by norm_num) (by decide)

/-- The designated part of one internal graph. -/
structure Selected (G : Edges V) (b : V → Bool) (R d k : ℕ) (c : ℝ) (H : Edges V) : Prop where
  eligible : H ⊆ apart G b
  size : H.card = k
  degree : ∀ x, |(deg H x:ℝ) - c*deg G x| ≤ 2*tiny R 102*d

lemma Selected.sub (h : Selected G b R d k c H) : H ⊆ G :=
  h.eligible.trans (apart_sub _ _)

lemma select_big (p : Plan R d r r₀ c) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hs : Half.Split G b R d) (hc : Half.EvenSize G b R)
    (hk : Quota R c G.card k) (hn : small R ≤ G.card) :
    ∃ H, Selected G b R d k c H := by
  have z := p.scale
  have ht := z.small_pos.trans_le hn
  have hpos : (apart G b).Nonempty :=
    card_pos.mp (by exact_mod_cast half_pos p (hc hn) ht)
  have hsub := apart_sub G b
  have hd' := fun x => (deg_mono hsub x).trans (hd x)
  obtain ⟨C,h⟩ := choose p (hg.sub hsub) hpos hd' hn (real_card (card_le_card hsub))
  obtain ⟨H,he,hk',hx⟩ := move p (hg.sub hsub) hd' h (hc hn) (hk.big hn) ht
  refine ⟨H,he,hk',?_⟩
  intro x
  apply (merge (hx x) (doubled p (h.degrees x) (hs x))).trans
  linarith only [mul_le_mul_of_nonneg_right (degree_error z) z.dpos.le]

theorem select (p : Plan R d r r₀ c) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hs : Half.Split G b R d) (hc : Half.EvenSize G b R)
    (hk : Quota R c G.card k) : ∃ H, Selected G b R d k c H := by
  rcases le_or_gt (small R) (G.card:ℝ) with hn|hn
  · exact select_big p hg hd hs hc hk hn
  have z := p.scale
  refine ⟨∅,empty_subset _,(hk.little hn).symm,?_⟩
  intro x
  have hh : deg (∅ : Edges V) x = 0 := by simp [deg,starAt]
  rw [hh,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg
    (mul_nonneg p.pos.le (Nat.cast_nonneg _))]
  apply (mul_le_of_le_one_left (Nat.cast_nonneg _) p.one).trans
  apply (real_card (deg_le_card G x)).trans
  apply hn.le.trans
  apply (small_error z).trans
  have he : 0 < Scale.error R := z.tiny_pos _
  exact mul_le_mul_of_nonneg_right (by linarith only [degree_error z,he]) z.dpos.le

end Zero

end

end SpectralFactors
