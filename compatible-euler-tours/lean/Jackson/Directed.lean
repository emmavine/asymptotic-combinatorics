module

public import Jackson.BipMain
public import Jackson.Tours

/-! # The theorems on digraphs -/

@[expose] public section

namespace Jackson
open CompatibleTours

theorem directedOnline : DirectedOnline := directedOnline_of_game bipartiteGame
theorem directedTheorem : DirectedTheorem := directed_of_online directedOnline

end Jackson
