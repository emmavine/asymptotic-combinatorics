module

public import Jackson.OrdMain
public import Jackson.Tours

/-! # The theorems on undirected graphs -/

@[expose] public section

namespace Jackson
open CompatibleTours

theorem undirectedOnline : UndirectedOnline := undirectedOnline_of_game ordinaryGame
theorem undirectedTheorem : UndirectedTheorem := undirected_of_online undirectedOnline

end Jackson
