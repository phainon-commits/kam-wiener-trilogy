import KAM.III.PairCubicComplete
import KAM.III.PairCubicGeometry

/-! One rotation carrying both the quiet and the amplified subsequences. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.II Filter Topology

/-- Geometry, common final digits, true linear scale and nonlinear laws with the same witness. -/
theorem thm_cubic :
    ∃ ω : ℝ, ∃ hw : Irrational ω, Assumptions ω 2 1 r 0 ∧
      CF.den hw 1=1 ∧
      (∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i) ∧
      (∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩) ∧
      (∀ j, let b := blocks j
        CF.den hw (uIndex j-1)=b.U.prev ∧ CF.den hw (uIndex j)=b.U.curr ∧
        CF.den hw (uIndex j+1)=b.P.curr ∧ CF.den hw (uIndex j+2)=b.Q.curr ∧
        b.P.curr=b.U.curr^2+b.U.prev ∧
        b.Q.curr=⌊(b.P.curr:ℝ)^(18/25:ℝ)⌋₊*b.P.curr+b.U.curr ∧
        ∀ i, uIndex j-b.onesLength ≤ i → i < uIndex j → historyDigit i=1) ∧
      (∀ n, (blocks (2*n)).loud=false ∧ (blocks (2*n+1)).loud=true) ∧
      (∀ᶠ j in atTop, (mu/2)*Real.log (CF.den hw (uIndex j)) ≤ ((blocks j).onesLength:ℝ)) ∧
      (Tendsto (fun j => (CF.den hw (uIndex j-1):ℝ)/CF.den hw (uIndex j)) atTop (𝓝 golden)) ∧
      Tendsto (fun j => ((blocks j).U.curr:ℝ)) atTop atTop ∧
      (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let p := (b.P.curr:ℝ)
      let z := b.t*rho ω r b.cutoff
      A*p^(-(5.1812:ℝ)) ≤ z ∧ z ≤ B*p^(-(5.1812:ℝ)) ∧
        A*p^(-(36300657/7010000):ℝ) ≤ z*p^delta ∧ z*p^delta ≤ B*p^(-(36300657/7010000):ℝ)) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k
      z ≤ A*actualJ ω r 0 k (Sparse 1) b.t ∧
        actualJ ω r 0 k (Sparse 1) b.t ≤ actualB ω r 0 k (Sparse 1) b.t ∧
        actualB ω r 0 k (Sparse 1) b.t ≤ B*z) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k*(if b.loud then (b.P.curr:ℝ)^delta else 1)
      z ≤ A*actualJ ω r 0 k (fun _ => True) b.t ∧
        actualJ ω r 0 k (fun _ => True) b.t ≤ actualB ω r 0 k (fun _ => True) b.t ∧
        actualB ω r 0 k (fun _ => True) b.t ≤ B*z) := by
  obtain ⟨ω,hw,ha,h₁,hR,hB,hG,hS,hL,hV⟩ := cubic_geometry
  have h : Realization hw := ⟨h₁,hR,hB⟩
  exact ⟨ω,hw,ha,h₁,hR,hB,hG,hS,hL,hV,blocks_U_tendsto,
    radius_tail_scales hw h₁ hR hB,h.two_histories⟩

end KAM.III.History
