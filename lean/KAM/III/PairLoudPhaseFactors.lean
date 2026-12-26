import KAM.III.PairLoudExpTails
import KAM.III.PairLoudExactPhase

noncomputable section
namespace KAM.III.History.LoudPhase

theorem cubic_offset_factor (ratio X X₀ v : ℝ) :
    (X₀+v)^3-(X+v)^3-(1-ratio)*(X₀^3-X^3) =
      (X₀-X)*(3*v*(X₀+X)+3*v^2+ratio*(X₀^2+X₀*X+X^2)) := by ring

theorem phaseTaylor_factored {b : ℝ} (hb : b ≠ 0) (ratio X X₀ v : ℝ) :
    phaseTaylorError ratio b X X₀ v =
      -(b^3/6)*(
        v*((X+v)^3+(X+v)^2*X+(X+v)*X^2+X^3)*expTailMoment 3 0 (b*(X+v))+
        X^4*(expTailMoment 3 0 (b*(X+v))-expTailMoment 3 0 (b*X))+
        ratio*X^4*expTailMoment 3 0 (b*X))+
      b^2/6*((X₀-X)*(3*v*(X₀+X)+3*v^2+ratio*(X₀^2+X₀*X+X^2))) := by
  unfold phaseTaylorError
  rw [cubic_offset_factor,taylor3_factor hb,taylor3_factor hb]
  ring

theorem correction_cubic_factored {b : ℝ} (hb : b ≠ 0) (X₀ w v : ℝ) :
    (X₀+v)^3-X₀^3-3*(X₀+v-w)^2*((1-Real.exp (-b*v))/b) =
      -3*X₀*v^2-2*v^3+3*(2*(X₀+v)-w)*w*v+
      3*(X₀+v-w)^2*b*v^2*expTailMoment 1 0 (-b*v) := by
  rw [exp_neg_linear_factor hb]
  ring

end KAM.III.History.LoudPhase
