import KAM.III.FlowJetData

/-! Differentiation of the mean-inclusive chart and sharp-prefix slope. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice


variable {u : Strip.Seq} {ρ : ℝ}

theorem slope_jet_succ (u : Strip.Seq) (n : ℕ) :
    slopeJet u (n+1) = evalJet (D u) (n+1) := by
  funext x
  rw [slopeJet,liftJet,evalJet,fourierJet_succ_comm]
  rfl

theorem slope_jet_one (u : Strip.Seq) : slopeJet u 1 = slopeDerivative u := by
  funext x
  simp [slopeJet,liftJet,evalJet,fourierJet_succ,slopeDerivative]

theorem slope_jet_zero (u : Strip.Seq) : slopeJet u 0 = physicalSlope u := rfl

theorem slope_jet_diff (hr : 0 < ρ) (hu : Mem ρ (D u)) (n : ℕ) (x : ℝ) :
    HasDerivAt (slopeJet u n) (slopeJet u (n+1) x) x := by
  rw [slope_jet_succ]
  cases n with
  | zero =>
    simpa only [slope_jet_zero,physicalSlope,evalJet,fourierJet_zero] using!
      (evalJet_hasDeriv hr hu 0 x).const_add 1
  | succ n =>
    rw [slope_jet_succ]
    exact evalJet_hasDeriv hr hu (n+1) x

theorem lift_jet_diff (hr : 0 < ρ) (hu : Mem ρ u) (n : ℕ) (x : ℝ) :
    HasDerivAt (liftJet u n) (liftJet u (n+1) x) x := by
  cases n with
  | zero =>
    have he := (hasDerivAt_id' x).add (evalJet_hasDeriv hr hu 0 x)
    change HasDerivAt (fun y => y + evalJet u 0 y) (1+evalJet u 1 x) x at he
    simpa only [liftJet,physicalSlope,value,evalJet,fourierJet_succ,fourierJet_zero] using! he
  | succ n =>
    have he := (fourierJet_mem hr hu 1)
    rw [fourierJet_succ, fourierJet_zero] at he
    exact slope_jet_diff (half_pos hr) he n x

theorem slow_scaled_jet {p V : ℝ} (hK : 0 < K) (hk : (K:ℝ) ≤ V)
    (hp : 0 < p)
    (h₀ : Bound (weight (Slow.width K)) (D (D (D u))) (secondRate p))
    (hn : n ≤ 4) (x : ℝ) :
    |slopeJet u (n+2) x| ≤ (4096^4*Slow.constant 3)*V^n*p^(0.14:ℝ) := by
  have hV : 0 < V := (Nat.cast_pos.mpr hK).trans_le hk
  have hc := Slow.constant_pos 3
  have hτ := radius_pos hK
  have hN : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hσ : (n:ℝ)*radius K ≤ Slow.width K := by
    have he : Slow.width K = 8*radius K := by unfold radius; ring
    nlinarith
  have hh := unstrip h₀
  have h := fourierJet_strip hτ hh.1 n
  have he := (strip h.1 (h.2.trans (mul_le_mul_of_nonneg_left hh.2 (by positivity)))).value_le
    (sub_nonneg.mpr hσ) x
  rw [slopeJet,liftJet,evalJet,fourierJet_succ_comm,fourierJet_succ_comm,fourierJet_succ_comm]
  refine he.trans ?_
  have hl : (radius K)⁻¹ ≤ 4096*V := by
    rw [radius,Slow.width,inv_div]
    field_simp
    linarith
  have hL := (pow_le_pow_left₀ (inv_nonneg.mpr hτ.le) hl n)
  rw [mul_pow] at hL
  have hi := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4096) hn
  unfold secondRate
  refine (mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_right hi
    (by positivity))) (by positivity)).trans_eq ?_
  ring

end KAM.III.Flow
