module

public import Resolutions.Coded

/-!
# Exact values for the smallest geometries

`PG(3, 2)`: 35 lines, 56 parallel classes, 240 resolutions. `AG(2, 3)`: one resolution. The data were computed by a program;
everything is evaluated in the kernel.
-/

@[expose] public section

namespace Resolutions

open Finset

/-! ## `PG(3, 2)` -/

/-- The point number `j` has the binary digits of `j + 1`. -/
def pgPt (j : ℕ) : Fin (2 * 2) → ZMod 2 := fun i => if (j + 1).testBit i then 1 else 0

def pgLm : List ℕ :=
  [7, 25, 97, 385, 1537, 6145, 24577, 42, 82, 642, 1282, 10242, 20482, 76, 52, 1156, 772, 18436, 12292, 2184, 4360, 8712,
   17416, 4240, 2320, 16912, 9232, 8352, 16672, 2592, 5152, 16576, 8512, 4672, 3136]

def pgSm : List ℕ :=
  [5402787841, 8926003201, 17348689921, 2752512001, 17458790401, 3240099841, 4844421121, 8745123841, 5368840706, 17448567298,
   8724284418, 2684617730, 8858404866, 3221293058, 4831875074, 17314156546, 68289028, 21234180, 10617860, 34341892, 34637828,
   12650500, 18911236, 67702788, 8657174664, 17213685896, 1075970312, 541327624, 1107306504, 8594147336, 603992072,
   17181986824, 4303487120, 2164523152, 135397648, 269222160, 276834320, 2148550672, 151007248, 4295512080, 4328554656,
   2214658208, 270565664, 138477856, 335553056, 4299178528, 167781408, 2149598240, 8606744768, 17188323520, 537952576,
   1074331968, 1090527808, 17180934720, 545268800, 8590476352]

theorem pg_coded : Coded (pgPoints (2 * 2)) (pgLines (2 * 2)) 15 35 pgPt (fun i => pgLm.getD i 0) pgSm where
  pts := by decide +kernel
  inj := by decide +kernel
  lines := by decide +kernel
  lm_ok := by decide +kernel
  lm_inj := by decide +kernel
  nd := by decide +kernel
  Sm_ok := by decide +kernel
  cov := by decide +kernel

theorem pg_ec : ec (fun i j => bit (pgLm.getD i 0) j) (fun i i' => dis (pgLm.getD i 0) (pgLm.getD i' 0)) (15 + 1) (List.range 15)
    (List.range 35) = pgSm.length := by decide +kernel

/-- `PG(3, 2)` has `35` lines and `56` partitions of the points into lines. -/
theorem numClasses_pg : (pgLines (2 * 2)).card = 35 ∧
    Nat.card {C : Finset (Finset (Fin (2 * 2) → ZMod 2)) // C ⊆ pgLines (2 * 2) ∧ ∀ v ∈ pgPoints (2 * 2), ∃! t, t ∈ C ∧ v ∈ t} = 56 :=
  ⟨by decide +kernel, pg_coded.numClasses_eq pg_ec⟩

/-- `PG(3, 2)` has `240` resolutions. -/
theorem numResolutions_pg : numResolutions (pgPoints (2 * 2)) (pgLines (2 * 2)) = 240 :=
  pg_coded.numResolutions_eq pg_ec (by decide +kernel)

/-! ## `AG(2, 3)` -/

def agPt (j : ℕ) : Fin 2 → ZMod 3 := ![(j : ZMod 3), ((j / 3 : ℕ) : ZMod 3)]

def agLm : List ℕ :=
  [7, 73, 273, 161, 266, 146, 98, 140, 84, 292, 56, 448]

def agSm : List ℕ :=
  [3073, 546, 196, 280]

theorem ag_coded : Coded univ (agLines 2) 9 12 agPt (fun i => agLm.getD i 0) agSm where
  pts := by decide +kernel
  inj := by decide +kernel
  lines := by decide +kernel
  lm_ok := by decide +kernel
  lm_inj := by decide +kernel
  nd := by decide +kernel
  Sm_ok := by decide +kernel
  cov := by decide +kernel

/-- `AG(2, 3)` has one resolution. -/
theorem numResolutions_ag : numResolutions univ (agLines 2) = 1 :=
  ag_coded.numResolutions_eq (by decide +kernel) (by decide +kernel)

end Resolutions
