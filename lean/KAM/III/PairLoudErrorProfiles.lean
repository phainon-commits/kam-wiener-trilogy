import KAM.III.PairLoudTaylorProfiles

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def localDpay (c : CellIndex hw A) (t : ℝ) :=
  c.p.tune.L*c.p.tune.C₃*((c.X₀+c.localV t)^3-c.X₀^3-
    3*(c.X₀+c.localV t-c.centerW)^2*((1-Real.exp (-c.p.tune.b*c.localV t))/c.p.tune.b))

theorem localDpay_power (hA : 1 ≤ A) :
    Jets (localDpay : CellIndex hw A → ℝ → ℝ) (-saving) := by
  have hX : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.X₀) (-dExponent) := X₀_power.const_profile
  have hV := localV_power (hw:=hw) hA
  have hV' := hV.weaken large (by norm_num [dExponent] : -(1:ℝ)≤ -dExponent)
  have hWcenter : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.centerW) (mu-1) := centerW_power.const_profile
  have hw' := hWcenter.weaken large (by norm_num [dExponent,mu] : mu-1≤ -dExponent)
  have hB : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.p.tune.b) (-a) :=
    (pull_scalar ProfileIndex.b_power).const_profile
  have h1 := (hX.rmul pos (hV.rpow_nat pos 2)).scale pos (-3)
  have h2 := (hV.rpow_nat pos 3).scale pos (-2)
  have h3 := ((((hX.add hV').scale pos 2).sub hw').rmul pos (hWcenter.rmul pos hV)).scale pos 3
  have hE := ((hB.rmul pos hV).neg).comp_fixed_scalar large
    (by norm_num [a,l₀,alpha,mu]) (expTailMoment_smooth 1 0)
  have h4 := (((((hX.add hV').sub hw').rpow_nat pos 2).rmul pos hB).rmul pos
    ((hV.rpow_nat pos 2).rmul pos hE)).scale pos 3
  have hc := (pull_scalar (ProfileIndex.L_power (hw:=hw) (A:=A))).mul pos
    (pull_scalar (ProfileIndex.scalar_C₃ (hw:=hw) hA))
  have charge {f : CellIndex hw A → ℝ → ℝ} {s : ℝ} (h : Jets f s)
      (hs : lengthPower+(dExponent-1-mu-χ-2*a)+s ≤ -saving) :=
    (h.const_smul pos hc).weaken large hs
  have H := (((charge h1 (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ])).add
    (charge h2 (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))).add
    (charge h3 (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))).add
    (charge h4 (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))
  apply H.eq_of_fun
  refine Eventually.of_forall fun c t => ?_
  rw [localDpay,correction_cubic_factored c.index.slope_pos.ne']
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,Function.comp_apply,neg_mul]
  ring

def localOuterPay (c : CellIndex hw A) (t : ℝ) :=
  c.p.tune.L*(c.p.outerProfile smoothShapes 0 (c.localW 0 t)-
    c.p.outerProfile smoothShapes 0 (c.localAngles t)+
    c.index.bendAdjust .B (c.localAngles t))

theorem localOuterPay_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (localOuterPay : CellIndex hw A → ℝ → ℝ) (-saving) := by
  have hL := pull_scalar (ProfileIndex.L_power (hw:=hw) (A:=A))
  have hW := (pull_jets (ProfileIndex.outer_profile_power (hw:=hw) hA 0)).paths_difference grow
    (pathOffset_power hA) (localDisplace_power h hA 0) le_rfl (by norm_num) initialAngles
  have hB := (pull_jets (ProfileIndex.bend_adjust_power h hA .B)).along_small_path large
    (pathOffset_power hA) le_rfl initialAngles
  have H₁ := (hW.const_smul pos hL).weaken large
    (show lengthPower+(fD.height+(-1.698))≤ -saving by norm_num [lengthPower,l₀,alpha,fD,dExponent,a,mu,saving])
  have H₂ := (hB.const_smul pos hL).weaken large
    (show lengthPower+correction fB ≤ -saving by norm_num [lengthPower,l₀,alpha,fB,dExponent,Loud.p,a,e,mu,saving,correction])
  apply (H₁.add H₂).eq_of_fun
  refine Eventually.of_forall fun c t => ?_
  simp only [localOuterPay,localAngles,localW,Pi.add_apply,smul_eq_mul]
  ring

def localRound (c : CellIndex hw A) :=
  (c.p.tune.K₃*(1+c.p.tune.κ)-1/c.p.tune.m)*((c.n-c.p.cells.center c.ell:ℤ):ℝ)^3

def phaseError (c : CellIndex hw A) (t : ℝ) :=
  c.localTaylor t+c.localOuterPay t+c.localDpay t+c.localRound

theorem phaseError_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (phaseError : CellIndex hw A → ℝ → ℝ) (-saving) := by
  have hR₀ := (round_power (hw:=hw) hA).weaken large
    (by norm_num [saving,dExponent,l₀,alpha,mu] : 2-3*dExponent-l₀-mu ≤ -saving)
  exact ((localTaylor_power hA).add (localOuterPay_power h hA)).add (localDpay_power hA)
    |>.add (hR₀.const_profile (E:=ℝ))

end CellIndex
end KAM.III.History.LoudPhase
