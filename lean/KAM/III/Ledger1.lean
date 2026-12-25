import KAM.III.Ledger

/-! A linear certificate on the entire real domain for class 1. -/
namespace KAM.III.Ledger

set_option maxHeartbeats 12000000 in
theorem box1 {x : Point} (h : Box (-2500) (-1600) 14600 x) : Certificate x := by
  rcases h with ⟨hw,hw',hg,hg',hs,hs',hc,hb,hb',he,he'⟩
  constructor
  all_goals try apply Point.vp_upper
  all_goals try apply Point.v_upper
  all_goals
    simp only [Point.v₁, Point.v₂, Point.v₃, Point.beta, Point.chi, Point.mu,
      Point.lo, Point.hi, Point.lam, Point.grid, Point.shift, Point.m]
    linarith

end KAM.III.Ledger
