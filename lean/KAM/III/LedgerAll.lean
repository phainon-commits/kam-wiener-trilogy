import KAM.III.Ledger1
import KAM.III.Ledger2
import KAM.III.Ledger3
import KAM.III.Ledger4
import KAM.III.Ledger5
import KAM.III.Ledger6
import KAM.III.Ledger7
import KAM.III.Ledger8

/-! All five lower bounds and the auxiliary ranges on the union of
the eight real domains, in the units specified in Ledger.lean. -/

namespace KAM.III.Ledger

theorem all_bounds {x : Point} (h : Domain x) : Bounds x := by
  apply Certificate.bounds
  rcases h with h | h | h | h | h | h | h | h
  · exact box1 h
  · exact box2 h
  · exact box3 h
  · exact box4 h
  · exact box5 h
  · exact box6 h
  · exact box7 h
  · exact box8 h

end KAM.III.Ledger
