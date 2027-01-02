module

public import Duplex.Exchange.Valid
public import Duplex.Exchange.Excluded

@[expose] public section

/-!
# The demands of almost all centres can be exchanged

`few_excluded` : all the centres but `n ^ (2 - u)` are good. Then `Grid.Good.valid` gives the hypotheses of `Patch.exists_patch`,
for every choice of the initial demands which are kept.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] (g : Grid S G) {η Q : ℝ}

/-- **Almost all centres are good.** -/
theorem Grid.few_excluded (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q) :
    ∃ Bad : Finset Cell, (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ S.F, f ∉ Bad → g.Good f := by
  have h12 := Mostly.and h hη hQ (few_central h hη hQ S) (few_double_mark h hη hQ S) (c' := 1.9) (by norm_num)
  have h34 := Mostly.and h hη hQ (few_count h hη hQ S) (g.few_partner h hη hQ) (c' := 1.9) (by norm_num)
  have h56 := Mostly.and h hη hQ (g.few_defect_free h hη hQ) (g.few_defect_role h hη hQ) (c' := 1.9) (by norm_num)
  have h78 := Mostly.and h hη hQ (few_meeting h hη hQ S) (few_dup h hη hQ S) (c' := 1.9) (by norm_num)
  have h90 := Mostly.and h hη hQ (g.few_double h hη hQ) (g.few_charge h hη hQ) (c' := 1.7) (by norm_num)
  have h1 := Mostly.and h hη hQ h12 h34 (c' := 1.8) (by norm_num)
  have h2 := Mostly.and h hη hQ h56 h78 (c' := 1.8) (by norm_num)
  have h3 := Mostly.and h hη hQ (Mostly.and h hη hQ h1 h2 (c' := 1.7) (by norm_num)) h90 (c' := 1) (by norm_num)
  obtain ⟨Z, hZ, h4⟩ := h3
  refine ⟨Z, by simpa using hZ, fun f hf hfZ => ?_⟩
  obtain ⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩, a9, a10⟩ := h4 f hfZ
  exact ⟨hf, a1, a2, a3, fun v hv i hi i' hi' e he e' he' => a4 i hi v hv i' hi' e he e' he', a5, a6, a7, a8, a9, a10⟩

/-- **Main result.** Off a small set of centres fixed in advance, the demands of a centre satisfy `Patch.Request.Valid`, for every
choice of `kept`. -/
theorem exists_requests (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q) :
    ∃ Bad : Finset Cell, (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ S.F, f ∉ Bad → ∀ kept,
      (g.request f kept).Valid g.site E n S.m := by
  obtain ⟨Bad, h1, h2⟩ := g.few_excluded h hη hQ
  exact ⟨Bad, h1, fun f hf hb kept => (h2 f hf hb).valid kept h hη⟩

end

end Duplex.Exchange
