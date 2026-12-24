module

public import GrayFine.Gluing.Close

/-!
# The order of the layers

`Q b` has a Hamilton path whose last four vertices form a square. The ordinary layers are the other vertices, in the order of the path.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

/-- Translation of the cube. -/
def trans {b : ℕ} (w x : V b) : V b := fun i => xor (x i) (w i)

lemma trans_inj {b : ℕ} (w : V b) : Function.Injective (trans w) := by
  intro x y h
  funext i
  have := congrFun h i
  simpa [trans] using this

lemma trans_adj {b : ℕ} (w x y : V b) (h : (Gray3.Q b).Adj x y) : (Gray3.Q b).Adj (trans w x) (trans w y) := by
  change hammingDist _ _ = 1
  have h1 : hammingDist (trans w x) (trans w y) = hammingDist x y := by
    unfold hammingDist
    congr 1
    ext i
    simp [trans]
  rw [h1]
  exact h

/-- A Hamilton path with a given last vertex. -/
lemma path_to {b : ℕ} (z : V b) : ∃ u : List (V b), u.Nodup ∧ u.IsChain (Gray3.Q b).Adj ∧ (∀ x, x ∈ u) ∧ u.getLast? = some z := by
  obtain ⟨t, hne, hnd, hch, hcov⟩ := Gray3.Q_hamPath b
  set y := t.getLast hne
  let w : V b := fun i => xor (y i) (z i)
  refine ⟨t.map (trans w), hnd.map (trans_inj w), ?_, fun x => ?_, ?_⟩
  · rw [List.isChain_map]
    exact hch.imp fun a c h => trans_adj w a c h
  · refine List.mem_map.mpr ⟨trans w x, hcov _, ?_⟩
    funext i
    simp [trans]
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]
    simp only [Option.map_some, Option.some.injEq]
    funext i
    change xor (y i) (xor (y i) (z i)) = z i
    simp

/-- The path of the ordinary layers, and the final square. -/
structure Path (b : ℕ) (t : List (V b)) (g : V 2 → V b) (a₀ : V 2) : Prop where
  nodup : t.Nodup
  chain : (t ++ [g a₀]).IsChain (Gray3.Q b).Adj
  inj : Function.Injective g
  hom : ∀ s s', (Gray3.Q 2).Adj s s' → (Gray3.Q b).Adj (g s) (g s')
  cov : ∀ x, x ∈ t ↔ ∀ s, g s ≠ x

lemma exists_path : ∀ k, ∃ t g a₀, Path (k + 2) t g a₀
  | 0 => ⟨[], id, fun _ => false, List.nodup_nil, by simp, Function.injective_id, fun _ _ h => h,
      fun x => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd rfl (h x)⟩⟩
  | k + 1 => by
    obtain ⟨t, g, a₀, h⟩ := exists_path k
    obtain ⟨z, r, hz⟩ : ∃ z r, t ++ [g a₀] = z :: r := List.exists_cons_of_ne_nil (by simp)
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := path_to z
    refine ⟨u.map (Gray3.cb false) ++ t.map (Gray3.cb true), fun s => Gray3.cb true (g s), a₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hu1.map (Gray3.cb_injective _), h.nodup.map (Gray3.cb_injective _), ?_⟩
      intro a ha c hc hac
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
      have := congrFun hac 0
      simp [Gray3.cb] at this
    · have h1 : u.map (Gray3.cb false) ++ t.map (Gray3.cb true) ++ [Gray3.cb true (g a₀)] =
          u.map (Gray3.cb false) ++ (z :: r).map (Gray3.cb true) := by
        rw [← hz, List.map_append, List.append_assoc]
        rfl
      rw [h1, List.isChain_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_map]
        exact hu2.imp fun a c h => by rw [Gray3.Q_adj_cb]; simpa using (show hammingDist a c = 1 from h)
      · rw [List.isChain_map, ← hz]
        exact h.chain.imp fun a c h => by rw [Gray3.Q_adj_cb]; simpa using (show hammingDist a c = 1 from h)
      · intro x hx y hy
        rw [List.getLast?_map, hu4] at hx
        simp only [Option.map_some, Option.mem_def, Option.some.injEq, List.map_cons, List.head?_cons] at hx hy
        rw [← hx, ← hy, Gray3.Q_adj_cb]
        simp
    · exact (Gray3.cb_injective true).comp h.inj
    · intro s s' hs
      rw [Gray3.Q_adj_cb]
      simpa using (show hammingDist (g s) (g s') = 1 from h.hom s s' hs)
    · intro x
      have hx : x = Gray3.cb (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩) s hs
        · have := congrFun hs 0
          simp [Gray3.cb] at this
        · exact (h.cov y).mp hy s (Gray3.cb_injective _ hs)
      · intro hs
        cases h0 : x 0 with
        | false => exact Or.inl ⟨_, hu3 _, by rw [hx, h0]⟩
        | true =>
          refine Or.inr ⟨Fin.tail x, (h.cov _).mpr fun s hs' => hs s ?_, by rw [hx, h0]; rfl⟩
          rw [hx, h0, hs']

/-- The numbering of the layers. -/
structure Numb (b : ℕ) (φ : (Fin (2 ^ b - 4) ⊕ V 2) ≃ V b) (a₀ : V 2) : Prop where
  step : ∀ a a' : Fin (2 ^ b - 4), a'.val = a.val + 1 → (Q b).Adj (φ (.inl a)) (φ (.inl a'))
  last : ∀ a : Fin (2 ^ b - 4), a.val + 1 = 2 ^ b - 4 → (Q b).Adj (φ (.inl a)) (φ (.inr a₀))
  sq : ∀ s s', (Q 2).Adj s s' → (Q b).Adj (φ (.inr s)) (φ (.inr s'))

theorem exists_numb {b : ℕ} (hb : 2 ≤ b) : ∃ φ a₀, Numb b φ a₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  obtain ⟨t, g, a₀, h⟩ := exists_path k
  have hlen : t.length = 2 ^ (k + 2) - 4 := by
    have h1 : (univ : Finset (V (k + 2))) = t.toFinset ∪ univ.image g := by
      ext x
      simp only [mem_univ, true_iff, mem_union, List.mem_toFinset, mem_image, true_and]
      by_cases hx : ∃ s, g s = x
      · exact Or.inr hx
      · exact Or.inl ((h.cov x).mpr fun s hs => hx ⟨s, hs⟩)
    have h2 : Disjoint t.toFinset (univ.image g) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨s, _, hs⟩ := mem_image.mp hx'
      exact (h.cov x).mp (List.mem_toFinset.mp hx) s hs
    have h3 := congrArg Finset.card h1
    rw [card_union_of_disjoint h2, List.toFinset_card_of_nodup h.nodup, card_image_of_injective _ h.inj, card_univ,
      card_univ] at h3
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h3
    omega
  let f : Fin (2 ^ (k + 2) - 4) ⊕ V 2 → V (k + 2) := Sum.elim (fun a => t[a.val]'(by rw [hlen]; exact a.isLt)) g
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | s) (a' | s') hh
      · have h1 : t[a.val]'(by rw [hlen]; exact a.isLt) = t[a'.val]'(by rw [hlen]; exact a'.isLt) := hh
        exact congrArg Sum.inl (Fin.ext ((h.nodup.getElem_inj_iff).mp h1))
      · have h1 : t[a.val]'(by rw [hlen]; exact a.isLt) = g s' := hh
        exact absurd h1.symm ((h.cov _).mp (List.getElem_mem _) s')
      · have h1 : g s = t[a'.val]'(by rw [hlen]; exact a'.isLt) := hh
        exact absurd h1 ((h.cov _).mp (List.getElem_mem _) s)
      · exact congrArg Sum.inr (h.inj hh)
    · intro x
      by_cases hx : ∃ s, g s = x
      · obtain ⟨s, hs⟩ := hx
        exact ⟨.inr s, hs⟩
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((h.cov x).mpr fun s hs => hx ⟨s, hs⟩)
        exact ⟨.inl ⟨i, by rw [← hlen]; exact hi⟩, he⟩
  have hch := List.isChain_iff_getElem.mp h.chain
  refine ⟨Equiv.ofBijective f hf, a₀, ?_, ?_, h.hom⟩
  · intro a a' haa
    have ha : a.val < t.length := by rw [hlen]; exact a.isLt
    have ha' : a.val + 1 < t.length := by rw [hlen, ← haa]; exact a'.isLt
    have h1 := hch a.val (by simp; omega)
    rw [List.getElem_append_left ha, List.getElem_append_left ha'] at h1
    change (Gray3.Q (k + 2)).Adj (t[a.val]'ha) (t[a'.val]'(by rw [haa]; exact ha'))
    simp only [haa]
    exact h1
  · intro a haa
    have ha : a.val < t.length := by rw [hlen]; exact a.isLt
    have hal : a.val + 1 = t.length := by rw [hlen]; exact haa
    have h1 := hch a.val (by simp; omega)
    rw [List.getElem_append_left ha, List.getElem_append_right (by omega)] at h1
    change (Gray3.Q (k + 2)).Adj (t[a.val]'ha) (g a₀)
    simpa [hal] using h1

end GrayFine.Glue
