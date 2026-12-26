import KAM.III.PairLoudCenterData

noncomputable section
namespace KAM.III.History
open KAM.I

def signedReturn {ω : ℝ} (hw : Irrational ω) (n : ℕ) : ℝ :=
  (CF.den hw n:ℝ)*ω-CF.num hw n

theorem signedReturn_bounds {ω : ℝ} (hw : Irrational ω) (n : ℕ) :
    1/(2*(CF.den hw (n+1):ℝ)) ≤ |signedReturn hw n| ∧
      |signedReturn hw n| < 1/(CF.den hw (n+1):ℝ) :=
  ⟨PairError_left_lower (CF.pair hw n),PairError_left (CF.pair hw n)⟩

theorem Realization.loud_returns {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud=true) :
    let b := blocks j
    let i := (words j).length+b.wait
    b.B.curr=CF.den hw i ∧ b.D.curr=CF.den hw (i+1) ∧ b.E.curr=CF.den hw (i+2) ∧
      Int.gcd (b.B.curr:ℤ) b.D.curr=1 ∧
      (1/(2*(b.D.curr:ℝ)) ≤ |signedReturn hw i| ∧ |signedReturn hw i| < 1/(b.D.curr:ℝ)) ∧
      (1/(2*(b.E.curr:ℝ)) ≤ |signedReturn hw (i+1)| ∧ |signedReturn hw (i+1)| < 1/(b.E.curr:ℝ)) ∧
      |signedReturn hw (i+2)| < 1/(b.E.curr:ℝ) ∧
      (1/(2*(b.P.curr:ℝ)) ≤ |signedReturn hw (uIndex j)| ∧ |signedReturn hw (uIndex j)| < 1/(b.P.curr:ℝ)) := by
  dsimp only
  let i := (words j).length+(blocks j).wait
  have hB : (blocks j).B.curr = CF.den hw i := h.loud_B_index j hq
  have hD : (blocks j).D.curr = CF.den hw (i+1) := by
    rw [loud_D_realized hw h.recurrence h.before j hq]
    simp [pastIndex,hq,i]
  have hE : (blocks j).E.curr = CF.den hw (i+2) := h.loud_E_index j hq
  rw [hB,hD,hE,h.P j]
  refine ⟨rfl,rfl,rfl,?_,signedReturn_bounds hw i,signedReturn_bounds hw (i+1),?_,
    signedReturn_bounds hw (uIndex j)⟩
  · let q := CF.pair hw i
    have he := pair_integer_det q
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine ⟨q.ε*q.P,-q.ε*q.p,?_⟩
    change q.ε*q.P*(q.q:ℤ)+(-q.ε)*q.p*(q.Q:ℤ)=1
    linear_combination he
  · exact PairError_right (CF.pair hw (i+1))

end KAM.III.History
