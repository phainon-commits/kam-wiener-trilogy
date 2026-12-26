import KAM.III.RationalFirstStage
import KAM.III.RationalPartTransmission

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip

def rationalKernelWeight {U ν : ℕ} (I : Cells.Arc U) (a : ℝ → ℝ) (u v : Seq)
    (n : ℤ) (s η z : ℝ) : ℂ :=
  if z/(U:ℝ) ∈ I.overlap s then
    rationalSlopeMask u v U ν n s η rationalCutoff z *
      (((U:ℝ):ℂ)⁻¹*((a (z+(U:ℝ)*s):ℂ)*a z))
  else 0

theorem rationalKernelWeight_norm {U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ} {u v : Seq}
    (hU : 0 < (U:ℝ)) (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1)
    (n : ℤ) (s η z : ℝ) :
    ‖rationalKernelWeight (ν:=ν) I a u v n s η z‖ ≤ 1/(U:ℝ) := by
  unfold rationalKernelWeight
  split
  · simp only [rationalSlopeMask,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU]
    have hB := mul_le_one₀ (ha (z+(U:ℝ)*s)) (abs_nonneg _) (ha z)
    exact (mul_le_of_le_one_left (by positivity) (hχ _)).trans
      ((mul_le_of_le_one_right (by positivity) hB).trans_eq (one_div _).symm)
  · rw [norm_zero]
    positivity

theorem rational_kernel_weighted_wave {U ν : ℕ} (I : Cells.Arc U) (a : ℝ → ℝ)
    (u v Jt Jd : Seq) (n : ℤ) (s η L z : ℝ) :
    let φ := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U ((ν:ℝ)/U) ((n:ℝ)/U) s z
    let g := physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n
    let t := physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n
    rationalSlopeMask u v U ν n s η rationalCutoff z *
      rationalNearKernel I a (Flow.liftJet u 0) v Jt Jd L ν n s z =
      rationalKernelWeight (ν:=ν) I a u v n s η z * signedWave ((φ+g)+t) := by
  dsimp only
  by_cases h : z/(U:ℝ)∈I.overlap s
  · simp only [rationalNearKernel,rationalKernelWeight,if_pos h]
    rw [show fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U ((ν:ℝ)/U) ((n:ℝ)/U) s z+
        physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n+physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n =
      fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U ((ν:ℝ)/U) ((n:ℝ)/U) s z+
        physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n+physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n by ring]
    ring
  · simp [rationalNearKernel,rationalKernelWeight,h]

theorem rational_transport_zero {U : ℕ} (L z s : ℝ) (ν : ℕ) (n : ℤ) :
    physicalCorrection (0:Seq) L U (z/U) ((ν:ℝ)/U) s n=0 := by
  simp [physicalCorrection,value,eval]

end KAM.III
