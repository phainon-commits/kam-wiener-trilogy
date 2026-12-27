import KAM.Supplement.NumSineApprox
import KAM.Supplement.NumDualData

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.III.Profile.Certificate KAM.I.Strip MeasureTheory

def modeDualApprox (x : ℝ) : ℂ :=
  modeSineApprox (modeDualRatRow modeDualTableA) 1 x *
    modeSineApprox (modeDualRatRow modeDualTableB) 2 x

theorem modeDualApprox_continuous : Continuous modeDualApprox :=
  (modeSineApprox_continuous _ _).mul (modeSineApprox_continuous _ _)

theorem modeSineRows_image :
    modeSineRows = (Finset.range 25).image modeDualInner := by
  ext j
  rw [Finset.mem_image]
  unfold modeSineRows
  rw [Finset.mem_Icc]
  constructor
  · intro hj
    exact ⟨(j+12).toNat,Finset.mem_range.mpr (by omega),by unfold modeDualInner; omega⟩
  · rintro ⟨i,hi,rfl⟩
    have hh := Finset.mem_range.mp hi
    unfold modeDualInner
    omega

theorem modeCoeff_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i)) (j : ℤ) :
    unitCoeff (fun x => ∑ i ∈ S, F i x) j = ∑ i ∈ S, unitCoeff (F i) j := by
  unfold unitCoeff
  simp only [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum (fun i hi =>
    ((hF i hi).mul (wave_continuous (-j))).intervalIntegrable _ _)

theorem modeCoeff_single (a : ℂ) (k j : ℤ) :
    unitCoeff (fun x => a*wave k x) j = if k=j then a else 0 := by
  unfold unitCoeff
  simp_rw [mul_assoc,← wave_add]
  rw [intervalIntegral.integral_const_mul,integral_wave]
  by_cases he : k=j
  · subst j
    simp
  · have hn : k+(-j) ≠ 0 := by omega
    simp [he,hn]

theorem modeCoeff_sineApprox_one (F : ℕ → ℚ) (j : ℤ) :
    unitCoeff (modeSineApprox F 1) j =
      if j ∈ modeSineRows then (modeSineRatSigned F j:ℂ) else 0 := by
  unfold modeSineApprox
  simp only [Nat.cast_one,one_mul]
  rw [modeCoeff_finset_sum modeSineRows (fun i x => (modeSineRatSigned F i:ℂ)*wave i x)
    (fun i _ => continuous_const.mul (wave_continuous i))]
  simp_rw [modeCoeff_single]
  rw [Finset.sum_ite_eq' _ j]

theorem modeDualIntSigned_cast (T : Array ℤ) (j : ℤ) :
    (modeSineRatSigned (modeDualRatRow T) j:ℂ) = (modeDualIntSigned T j:ℂ)/grid := by
  unfold modeSineRatSigned modeDualRatRow modeDualIntSigned
  split_ifs <;> push_cast <;> ring

theorem modeDualApprox_coeff (j : ℤ) :
    unitCoeff modeDualApprox j = (modeDualConvolution j:ℂ)/(grid:ℂ)^2 := by
  let A := modeSineApprox (modeDualRatRow modeDualTableA) 1
  let B := modeDualRatRow modeDualTableB
  have hfun : modeDualApprox =
      fun x => ∑ k ∈ modeSineRows, (modeSineRatSigned B k:ℂ)*(A x*wave (2*k) x) := by
    funext x
    unfold modeDualApprox
    change A x * modeSineApprox B 2 x = _
    unfold modeSineApprox
    rw [Finset.mul_sum]
    simp only [Nat.cast_ofNat]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hfun,modeCoeff_finset_sum modeSineRows
    (fun i x => (modeSineRatSigned B i:ℂ)*(A x*wave (2*i) x))
    (fun i _ => ((modeSineApprox_continuous _ _).mul (wave_continuous (2*i))).const_mul _)]
  simp_rw [varCoeff_scale,varCoeff_wave,show A = modeSineApprox (modeDualRatRow modeDualTableA) 1 from rfl,
    modeCoeff_sineApprox_one]
  unfold modeDualConvolution
  rw [modeDualSumInt_eq,Int.cast_sum,Finset.sum_div,modeSineRows_image,
    Finset.sum_image (fun a _ b _ h => by unfold modeDualInner at h; omega)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← modeSineRows_image]
  dsimp only
  by_cases hi : (j-2*modeDualInner i).natAbs ≤ 12
  · have hm := (modeSineRows_mem _).2 hi
    rw [if_pos hm,if_pos hi]
    simp only [B,modeDualIntSigned_cast,Int.cast_mul]
    rw [div_mul_div_comm,← pow_two,mul_comm]
  · have hm : j-2*modeDualInner i ∉ modeSineRows := fun hn => hi ((modeSineRows_mem _).1 hn)
    rw [if_neg hm,if_neg hi,Int.cast_zero,zero_div,mul_zero]

theorem modeDualApprox_coeff_abs (j : ℤ) : ‖unitCoeff modeDualApprox j‖ = (modeDualAbsRat j:ℝ) := by
  rw [modeDualApprox_coeff,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_intCast]
  unfold modeDualAbsRat
  push_cast
  have he := congrArg (fun a : ℤ => (a:ℝ)) (Int.abs_eq_natAbs (modeDualConvolution j))
  rw [Int.cast_abs,Int.cast_natCast] at he
  rw [he]

theorem modeDualApprox_coeff_zero {j : ℤ} (hj : 36 < j.natAbs) :
    unitCoeff modeDualApprox j = 0 := by
  rw [modeDualApprox_coeff]
  have h : modeDualConvolution j = 0 := by
    unfold modeDualConvolution
    rw [modeDualSumInt_eq]
    apply Finset.sum_eq_zero
    intro i hi
    have hI := Finset.mem_range.mp hi
    have hm : ¬ (j-2*modeDualInner i).natAbs ≤ 12 := by
      unfold modeDualInner
      omega
    exact if_neg hm
  rw [h,Int.cast_zero,zero_div]

end KAM.Supplement
