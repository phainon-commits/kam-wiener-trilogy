import KAM.III.PairCubicComplete
import KAM.III.PairCubicGeometry

/-! One rotation carrying both the quiet and the amplified subsequences. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.II Filter Topology

/-- The denominator recurrence identifies the actual partial quotients after the first. -/
theorem history_digit_eq {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2) =
      historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i) (i : ℕ) :
    ⌊(CF.pair hw i).tail⌋₊ = historyDigit (i+1) := by
  have hmul := add_right_cancel (((CF.regular_recurrence hw).2.2 i).2.1.symm.trans (hR i))
  exact mul_right_cancel₀ (Nat.ne_of_gt (SparsePairs.den_pos hw (i+1))) hmul

/-- The first partial quotient is identified by the initial denominator. -/
theorem history_first_digit_eq {ω : ℝ} (hw : Irrational ω) (h₁ : CF.den hw 1 = 1) :
    ⌊CF.firstTail ω⌋₊ = historyDigit 0 := by
  have hzero : historyDigit 0 = 1 := historyDigit_get 0 0 (by decide)
  exact (CF.regular_recurrence hw).1.symm.trans (h₁.trans hzero.symm)

/-- Geometry, common final digits, true linear scale and nonlinear laws with the same witness. -/
theorem thm_cubic :
    ∃ ω : ℝ, ∃ hw : Irrational ω, Assumptions ω 2 1 r 0 ∧
      CF.den hw 1=1 ∧
      (∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i) ∧
      ⌊CF.firstTail ω⌋₊ = historyDigit 0 ∧
      (∀ i, ⌊(CF.pair hw i).tail⌋₊ = historyDigit (i+1)) ∧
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
  exact ⟨ω,hw,ha,h₁,hR,history_first_digit_eq hw h₁,history_digit_eq hw hR,
    hB,hG,hS,hL,hV,blocks_U_tendsto,
    radius_tail_scales hw h₁ hR hB,h.two_histories⟩

end KAM.III.History
