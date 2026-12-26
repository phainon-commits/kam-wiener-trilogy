import KAM.III.PairLoudTrace
import KAM.III.PairQuietInverse

/-! The finite-difference proof of the smooth profile Fourier estimate. -/
noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip UnitAddTorus MeasureTheory Finset Set

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

theorem torus_char_norm (n : d → ℤ) (x : UnitAddTorus d) : ‖mFourier n x‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]

theorem torus_char_add (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x+y)=mFourier n x*mFourier n y := by
  have hh (k : ℤ) (a b : AddCircle (1:ℝ)) : fourier k (a+b)=fourier k a*fourier k b := by
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,hh,Finset.prod_mul_distrib]

def torusDifference (y : UnitAddTorus d) (F : UnitAddTorus d → ℂ) (x : UnitAddTorus d) :=
  F (x+y)-F x

theorem mCoeff_translation (F : UnitAddTorus d → ℂ) (y : UnitAddTorus d) (n : d → ℤ) :
    mFourierCoeff (fun x => F (x+y)) n = mFourier n y*mFourierCoeff F n := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  have hw : mFourier n y*mFourier (-n) y=1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
  let G := fun x : UnitAddTorus d => mFourier n y*(mFourier (-n) x*F x)
  have he (x : UnitAddTorus d) : mFourier (-n) x • F (x+y) = G (x+y) := by
    unfold G
    rw [smul_eq_mul,torus_char_add,show mFourier n y*(mFourier (-n) x*mFourier (-n) y*F (x+y)) =
      (mFourier n y*mFourier (-n) y)*(mFourier (-n) x*F (x+y)) by ring,hw,one_mul]
  simp_rw [he]
  rw [integral_add_right_eq_self]
  simp only [G,smul_eq_mul]

theorem mCoeff_difference {F : UnitAddTorus d → ℂ} (hF : Continuous F) (y : UnitAddTorus d)
    (n : d → ℤ) :
    mFourierCoeff (torusDifference y F) n = (mFourier n y-1)*mFourierCoeff F n := by
  let A := fun x : UnitAddTorus d => mFourier (-n) x*F (x+y)
  let B := fun x : UnitAddTorus d => mFourier (-n) x*F x
  have hA : Continuous A := (mFourier (-n)).continuous.mul (hF.comp (continuous_id.add continuous_const))
  have hB : Continuous B := (mFourier (-n)).continuous.mul hF
  have hEq : mFourierCoeff (torusDifference y F) n = (∫ x, A x-B x) := by
    unfold mFourierCoeff torusDifference
    simp only [smul_eq_mul,mul_sub,A,B]
  rw [hEq,integral_sub (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),sub_mul,one_mul]
  exact congrArg (· - mFourierCoeff F n) (mCoeff_translation F y n)

def diffList : List (UnitAddTorus d) → (UnitAddTorus d → ℂ) → UnitAddTorus d → ℂ
  | [], F => F
  | y::ys, F => torusDifference y (diffList ys F)

omit [Fintype d] in
theorem diffList_continuous {F : UnitAddTorus d → ℂ} (hF : Continuous F)
    (ys : List (UnitAddTorus d)) : Continuous (diffList ys F) := by
  induction ys with
  | nil => exact hF
  | cons y ys ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

theorem mCoeff_diffList {F : UnitAddTorus d → ℂ} (hF : Continuous F)
    (ys : List (UnitAddTorus d)) (n : d → ℤ) :
    mFourierCoeff (diffList ys F) n = (ys.map fun y => mFourier n y-1).prod*mFourierCoeff F n := by
  induction ys with
  | nil => simp [diffList]
  | cons y ys ih =>
    simp only [diffList,List.map_cons,List.prod_cons]
    rw [mCoeff_difference (diffList_continuous hF ys),ih,mul_assoc]

theorem mCoeff_sup {F : UnitAddTorus d → ℂ} (hF : Continuous F) {A : ℝ} (hA : ∀ x, ‖F x‖ ≤ A)
    (n : d → ℤ) : ‖mFourierCoeff F n‖ ≤ A := by
  unfold mFourierCoeff
  refine (norm_integral_le_integral_norm _).trans ?_
  have hfun : Continuous (fun x : UnitAddTorus d => mFourier (-n) x • F x) :=
    (mFourier (-n)).continuous.smul hF
  have hc : Integrable (fun _ : UnitAddTorus d => A) := integrable_const _
  exact (integral_mono (hfun.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm hc
    (fun x => by rw [norm_smul,torus_char_norm,one_mul]; exact hA x)).trans_eq (by simp)

end KAM.III.History.Loud

namespace KAM.III.History.Loud
open UnitAddTorus Finset
variable {d : Type*} [Fintype d]

def coordinateSteps [DecidableEq d] (m : ℕ) (n : d → ℤ) (a : List d) :
    List (UnitAddTorus d) :=
  (a.filter fun i => n i ≠ 0).flatMap (fun i =>
    List.replicate m (Pi.single i (((1/2:ℝ)/(n i:ℝ):ℝ):AddCircle (1:ℝ))))

theorem coord_half [DecidableEq d] (n : d → ℤ) {i : d} (hi : n i ≠ 0) :
    mFourier n (Pi.single i (((1/2:ℝ)/(n i:ℝ):ℝ):AddCircle (1:ℝ))) = -1 := by
  let y : UnitAddTorus d := Pi.single i (((1/2:ℝ)/(n i:ℝ):ℝ):AddCircle (1:ℝ))
  change mFourier n y = -1
  unfold mFourier
  rw [ContinuousMap.coe_mk,← Finset.prod_mul_prod_compl {i}]
  have hzero (j : d) (hj : j ∈ ({i}:Finset d)ᶜ) : fourier (n j) (y j) = 1 := by
    unfold y
    rw [Pi.single_eq_of_ne (by simpa using hj),fourier_eval_zero]
  rw [Finset.prod_congr rfl hzero,Finset.prod_const_one,mul_one,Finset.prod_singleton]
  unfold y
  rw [Pi.single_eq_same]
  simpa using fourier_add_half_inv_index hi (zero_lt_one : (0:ℝ)<1) (0:AddCircle (1:ℝ))

theorem coord_multiplier [DecidableEq d] (m : ℕ) (n : d → ℤ) :
    ∀ a : List d,
    ((coordinateSteps m n a).map fun y => mFourier n y-1).prod =
      (-2:ℂ)^((a.filter fun i => n i ≠ 0).length*m) := by
  intro a
  induction a with
  | nil => simp [coordinateSteps]
  | cons i a ih =>
    by_cases hn : n i=0
    · simpa [coordinateSteps,hn] using ih
    · have h₀ := coord_half n hn
      simp only [coordinateSteps,List.filter_cons,List.flatMap_cons,List.map_append,List.prod_append,
        decide_not,hn,decide_false,Bool.not_false,if_true,List.length_cons,Nat.succ_mul,
        List.map_replicate,List.prod_replicate,h₀]
      rw [show (-1:ℂ)-1=-2 by norm_num]
      simp only [coordinateSteps,decide_not] at ih
      rw [ih,pow_add,mul_comm]

/-- A bound on eight differences in each moved coordinate yields one independent
factor of order eight per Fourier component. Coordinates with zero index stay fixed. -/
theorem decay_of_coordinate_differences [DecidableEq d] {F : UnitAddTorus d → ℂ}
    (hF : Continuous F) {B : ℝ} (_hB : 0 ≤ B) (a : List d) (_ha : a.Nodup) (_ha' : ∀ i, i ∈ a)
    (hD : ∀ n : d → ℤ, ∀ x, ‖diffList (coordinateSteps 8 n a) F x‖ ≤
      B*∏ i, ((max 1 |(n i:ℝ)|)^8)⁻¹) :
    ∀ n, ‖mFourierCoeff F n‖ ≤ B*∏ i, ((max 1 |(n i:ℝ)|)^8)⁻¹ := by
  intro n
  have he := mCoeff_sup (diffList_continuous hF _) (hD n) n
  rw [mCoeff_diffList hF,coord_multiplier,norm_mul,norm_pow] at he
  have h1 : (1:ℝ) ≤ ‖(-2:ℂ)‖^((a.filter fun i => n i ≠ 0).length*8) := by
    exact one_le_pow₀ (show (1:ℝ) ≤ ‖(-2:ℂ)‖ by norm_num)
  exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans he

end KAM.III.History.Loud
