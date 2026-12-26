import KAM.III.PairLoudAnglePowers

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def innerSP (i : ProfileIndex hw A) (k : ℝ) : Angles → ℝ :=
  i.profileS+i.profileInnerMask k

theorem innerSP_power (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.innerSP k) innerMask.height := by
  have H := (inner_mask_power (hw:=hw) (A:=A) k).weaken large
    (show -lengthPower ≤ innerMask.height by norm_num [innerMask,mu])
  exact innerS_power.add H

theorem innerSP_ignore (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.innerSP k (slowDEU x)=i.innerSP k x := by
  simp [innerSP,profileS,profileInnerMask,shapedS,shapedY,slowDEU]

def innerCentered (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  i.innerSP k (i.p.shiftProfile (fun y => i.fastEdge 1 (y 3)) i.angleShift x) +
  i.innerSP k (i.p.shiftProfile (fun y => i.fastEdge (-1) (y 3)) (-i.angleShift) x)-2*i.innerSP k x

theorem inner_centered_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.innerCentered k) innerMask.second := by
  let f (i : ProfileIndex hw A) := i.innerSP k
  let w (i : ProfileIndex hw A) := i.shiftDEU
  let qp (i : ProfileIndex hw A) (x : Angles) := i.fastEdge 1 (x 3) • i.axesDEU
  let qm (i : ProfileIndex hw A) (x : Angles) := i.fastEdge (-1) (x 3) • i.axesDEU
  have hq (j : ℝ) : Jets (fun (i : ProfileIndex hw A) (x : Angles) => i.fastEdge j (x 3) • i.axesDEU)
      (-2.018) := by
    have H := ((fast_edge_power h hA j).coord (3:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.2
    simpa only [show (-3.018:ℝ)+1=(-2.018:ℝ) by norm_num] using H
  have hs : Jets (fun i => qp i+qm i) (-4.018) := by
    have H := ((fast_second_power h hA).coord (3:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.2
    change Jets (fun i x => qp i x+qm i x) (-4.018)
    simpa only [qp,qm,fastSecond,add_smul,show (-5.018:ℝ)+1=(-4.018:ℝ) by norm_num] using H
  have hF : Jets f innerMask.height := innerSP_power k
  have hShift := (shifts_power (A:=A) h).2
  have hN : -e < 0 := by norm_num [e,mu]
  have hV := hF.variable_even grow (hq 1) (hq (-1)) hs hShift (by norm_num) hN
    (show max (-4.018:ℝ) (max (-2.018-e) (2*(-2.018))) ≤ 2*(-e) by norm_num [max_def,e,mu])
  have hD := hF.fixed_even grow hShift hN
  have H := hD.add hV
  have he (i : ProfileIndex hw A) (x : Angles) (j : Fin 4) :
      slowDEU (i.p.shiftProfile (fun y => i.fastEdge 1 (y 3)) i.angleShift x) j =
        slowDEU (x+w i+qp i x) j := by
    fin_cases j <;> rfl
  have he' (i : ProfileIndex hw A) (x : Angles) (j : Fin 4) :
      slowDEU (i.p.shiftProfile (fun y => i.fastEdge (-1) (y 3)) (-i.angleShift) x) j =
        slowDEU (x-w i+qm i x) j := by
    fin_cases j <;> rfl
  have hE (i : ProfileIndex hw A) (x : Angles) :
      i.innerCentered k x = profileSecond (w i) (f i) x +
        ((f i (x+w i+qp i x)-f i (x+w i))+(f i (x-w i+qm i x)-f i (x-w i))) := by
    unfold innerCentered f profileSecond
    rw [← i.innerSP_ignore k (i.p.shiftProfile _ _ x),funext (he i x),i.innerSP_ignore,
      ← i.innerSP_ignore k (i.p.shiftProfile (fun y => i.fastEdge (-1) (y 3)) (-i.angleShift) x),
      funext (he' i x),i.innerSP_ignore]
    ring
  rw [show (fun (i : ProfileIndex hw A) x => i.innerCentered k x) = _ from funext (fun i => funext (hE i))]
  exact H.weaken large (by norm_num [innerMask,Row.second,e,mu])

end ProfileIndex
end KAM.III.History.LoudPhase
