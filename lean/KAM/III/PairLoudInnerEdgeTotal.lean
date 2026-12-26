import KAM.III.PairLoudProfilesCombined
import KAM.III.PairLoudFamilyOps

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def innerDisplacement (i : ProfileIndex hw A) (l : ℝ) : Angles → ℝ :=
  i.p.innerProfile smoothShapes (fun y => 1+i.qFast y) l

def innerShift (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  i.p.shiftProfile (fun y => i.fastEdge k (y 3)) (k • i.angleShift) x

def innerEdge (i : ProfileIndex hw A) (l k : ℝ) (x : Angles) :=
  i.fastEdge k (x 3)+i.innerDisplacement l (i.innerShift k x)-i.innerDisplacement l x

def innerEven (i : ProfileIndex hw A) (l : ℝ) (x : Angles) :=
  i.innerEdge l 1 x+i.innerEdge l (-1) x

theorem scaled_norm_power {k b : ℝ} {w : ProfileIndex hw A → Angles}
    (h : Scalar (fun i => ‖w i‖) b) :
    Scalar (fun i => ‖k • w i‖) b := by
  have H := (ScalarPower.constant (l:=scales hw A) (U:=u) |k|).mul pos h
  simpa only [norm_smul,Real.norm_eq_abs,zero_add] using H

theorem signed_inner_step_power (h : Realization hw) (hA : 1 ≤ A)
    (l k : ℝ) (hk : k=1 ∨ k= -1) :
    Jets (fun i : ProfileIndex hw A => fun x => i.innerDisplacement l (i.innerShift k x)-
      i.innerDisplacement l x) (-3.69) := by
  let v (i : ProfileIndex hw A) (x : Angles) := i.fastEdge k (x 3) • i.p.anglePath 1
  let v' (i : ProfileIndex hw A) (x : Angles) := i.fastEdge k (x 3) • i.axesDEU
  have hV : Jets v (-3.018+1) := ((fast_edge_power h hA k).coord (3:Fin 4)).scalar_vector pos
    (axes_power (hw:=hw) (A:=A)).1
  have hV' : Jets v' (-3.018+1) := ((fast_edge_power h hA k).coord (3:Fin 4)).scalar_vector pos
    (axes_power (hw:=hw) (A:=A)).2.2
  have hBend (j : BendIndex) : Jets (fun i : ProfileIndex hw A => fun x =>
      i.bendAdjust j (i.innerShift k x)-i.bendAdjust j x) (-3.69) := by
    have hW := scaled_norm_power (k:=k) (bendStep_power h (A:=A) j)
    have he₁ : -j.row.shift < 0 := by cases j <;> norm_num [BendIndex.row,fB,fD,dExponent,e,mu]
    have he₂ : max (-3.018+1:ℝ) (-j.row.shift) ≤ -j.row.shift := by
      cases j <;> norm_num [BendIndex.row,fB,fD,dExponent,e,mu]
    have he₃ : correction j.row + -j.row.shift ≤ -3.69 := by
      cases j <;> norm_num [BendIndex.row,correction,fB,fD,a,l₀,alpha,dExponent,Loud.p,e,mu]
    have hStep := ((bend_adjust_power h hA j).variable_step grow hV hW (by norm_num) he₁ he₂).weaken large he₃
    apply hStep.eq_of_fun
    refine Eventually.of_forall fun i x => ?_
    rw [i.bend_step_exact j x k k hk]
    rfl
  have hSP : Jets (fun i : ProfileIndex hw A => fun x => i.innerSP l (i.innerShift k x)-
      i.innerSP l x) (-3.69) := by
    have hW := scaled_norm_power (k:=k) (shifts_power (A:=A) h).2
    have hStep := ((innerSP_power (hw:=hw) (A:=A) l).variable_step grow hV' hW
      (by norm_num) (by norm_num [e,mu]) (show max (-3.018+1:ℝ) (-e) ≤ -e by norm_num [e,mu]))
    have hPow : innerMask.height + -e ≤ -3.69 := by
      norm_num [innerMask,lengthPower,l₀,alpha,e,mu]
    apply (hStep.weaken large hPow).eq_of_fun
    refine Eventually.of_forall fun i x => ?_
    have he : slowDEU (x+k • i.shiftDEU+v' i x) = slowDEU (i.innerShift k x) := by
      funext j
      fin_cases j <;> rfl
    rw [← i.innerSP_ignore l (x+k • i.shiftDEU+v' i x),he,i.innerSP_ignore]
  apply (((hBend .D).add (hBend .B)).add hSP).eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [innerDisplacement,inner_eq,Pi.add_apply]
  ring

theorem inner_edge_linear_error (h : Realization hw) (hA : 1 ≤ A) (l k : ℝ)
    (hk : k=1 ∨ k= -1) :
    Jets (fun (i : ProfileIndex hw A) x => i.innerEdge l k x-k*i.fastLinear (x 3)) (-3.69) := by
  have h₁ := ((fast_edge_remainder_power h hA k).coord (3:Fin 4)).weaken large
    (by norm_num : (-5.018:ℝ) ≤ -3.69)
  apply (h₁.add (signed_inner_step_power h hA l k hk)).eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [Pi.add_apply,innerEdge]
  ring

theorem inner_edge_power (h : Realization hw) (hA : 1 ≤ A) (l k : ℝ)
    (hk : k=1 ∨ k= -1) :
    Jets (fun i : ProfileIndex hw A => i.innerEdge l k) (-3.018) := by
  have h₁ := (fast_edge_power h hA k).coord (3:Fin 4)
  have h₂ := (signed_inner_step_power h hA l k hk).weaken large (by norm_num : (-3.69:ℝ) ≤ -3.018)
  apply (h₁.add h₂).eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [innerEdge,Pi.add_apply]
  ring

theorem bend_J_power (h : Realization hw) (hA : 1 ≤ A) (k : BendIndex) :
    Jets (fun i : ProfileIndex hw A => i.bendJ k) k.row.first := by
  obtain ⟨hF,hσ,_⟩ := bend_scalar_ranges h (A:=A) k
  have hC := ((ScalarPower.constant (l:=scales hw A) (U:=u) 2).mul pos hF).mul pos hσ
  have hD := ((bend_power (hw:=hw) hA k).derivative.derivative).coord k.coord
  have H := hD.const_smul pos hC
  convert H using 1
  · funext i x
    rfl
  · unfold Row.first
    ring

theorem inner_even_eq (_h : Realization hw) (i : ProfileIndex hw A) (l : ℝ) (x : Angles) :
    i.innerEven l x = i.fastSecond (x 3)-
      (i.bendJ .D x+i.bendJ .B x)*i.fastLinear (x 3)+
      (i.bendCentered .D x+i.bendJ .D x*i.fastLinear (x 3))+
      (i.bendCentered .B x+i.bendJ .B x*i.fastLinear (x 3))+i.innerCentered l x := by
  unfold innerEven innerEdge innerDisplacement bendCentered innerCentered fastSecond innerShift
  simp only [one_smul,neg_one_smul,inner_eq]
  ring

theorem inner_even_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.innerEven l) (-4.69) := by
  have hBd (k : BendIndex) : k.row.first ≤ -1.675 := by
    cases k <;> norm_num [BendIndex.row,Row.first,fB,fD,a,l₀,alpha,dExponent,e,mu,Loud.p]
  have hD := (bend_J_power h hA .D).weaken large (hBd .D)
  have hB := (bend_J_power h hA .B).weaken large (hBd .B)
  have hL := ((fast_linear_power h hA).coord (3:Fin 4))
  have hJ := ((hD.add hB).smul pos hL).weaken large (by norm_num : (-1.675:ℝ)+ -3.018 ≤ -4.69)
  have hFast := ((fast_second_power h hA).coord (3:Fin 4)).weaken large (by norm_num : (-5.018:ℝ) ≤ -4.69)
  have h₁ := (bend_centered_error h hA .D).weaken large (show (-5.05:ℝ) ≤ -4.69 by norm_num)
  have h₂ := (bend_centered_error h hA .B).weaken large (show (-5.05:ℝ) ≤ -4.69 by norm_num)
  have h₃ : Jets (fun i : ProfileIndex hw A => i.innerCentered l) (-4.69) :=
    (inner_centered_power h hA l).weaken large (inner_costs.1.le.trans (by norm_num [edge]))
  exact (((hFast.sub hJ).add h₁).add h₂).add h₃ |>.eq_of_fun
    (Eventually.of_forall fun i x => (inner_even_eq h i l x).symm)

end ProfileIndex
end KAM.III.History.LoudPhase
