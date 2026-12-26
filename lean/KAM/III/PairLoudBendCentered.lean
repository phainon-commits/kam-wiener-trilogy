import KAM.III.PairLoudFamilyOps

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def bendStep (i : ProfileIndex hw A) : BendIndex → Angles
  | .B => i.angleShift
  | .D => i.shiftDEU

theorem bendStep_power (h : Realization hw) (k : BendIndex) :
    Scalar (fun i : ProfileIndex hw A => ‖i.bendStep k‖) (-k.row.shift) := by
  cases k
  · apply finite_vector_power
    obtain ⟨hB,hD,hE,hU,_,_⟩ := timeShift_powers h (A:=A)
    have hD' := hD.weaken large (show -e ≤ -dExponent by norm_num [e,mu,dExponent])
    have hE' := hE.weaken large (show -e ≤ -dExponent by norm_num [e,mu,dExponent])
    have hU' := hU.weaken large (show -(2:ℝ) ≤ -dExponent by norm_num [dExponent])
    intro j
    fin_cases j <;> first | exact hB | exact hD' | exact hE' | exact hU'
  · exact (shifts_power (A:=A) h).2

theorem bendStep_coords (i : ProfileIndex hw A) (k : BendIndex) :
    i.bendStep k k.coord=i.bendShift k ∧ i.bendStep k 3=i.p.shiftU := by
  cases k <;> exact ⟨rfl,rfl⟩

def bendJ (i : ProfileIndex hw A) (k : BendIndex) (x : Angles) :=
  2*i.bendFreq k*i.bendShift k*deriv (deriv (i.bend k)) (x k.coord)

def bendCentered (i : ProfileIndex hw A) (k : BendIndex) (x : Angles) :=
  i.bendAdjust k (i.p.shiftProfile (fun y => i.fastEdge 1 (y 3)) i.angleShift x) +
  i.bendAdjust k (i.p.shiftProfile (fun y => i.fastEdge (-1) (y 3)) (-i.angleShift) x) -
  2*i.bendAdjust k x

theorem bend_step_exact (i : ProfileIndex hw A) (k : BendIndex) (x : Angles) (j s : ℝ)
    (hs : s=1 ∨ s= -1) :
    i.bendAdjust k (x+s • i.bendStep k+i.fastEdge j (x 3) • i.p.anglePath 1) =
    i.bendAdjust k (x+s • i.angleShift+i.fastEdge j (x 3) • i.p.anglePath 1) := by
  rcases hs with rfl|rfl <;> cases k <;> rfl

/-- The pure second-difference term of the mixed row cancels the corresponding slow derivative jump. -/
theorem bend_cancel_exact (h : Realization hw) (i : ProfileIndex hw A) (k : BendIndex) (x : Angles) :
    i.bendGain k*(i.bendShift k)^2*deriv (deriv (i.bend k)) (x k.coord)*i.qFast (x 3) =
      -i.bendJ k x*i.fastLinear (x 3) := by
  have hU : i.u ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2))
  have hs : i.bendShift k ≠ 0 := by
    have H := timeShift_bounds h i
    have h₀ : 0 < |i.bendShift k| := by
      cases k
      · exact (by positivity [i.p.cells.Dpos] : 0 < 1/(2*(i.p.cells.D:ℝ))).trans_le H.1.1
      · apply lt_of_lt_of_le _ H.2.1.1
        rw [i.lift.center]
        have hE : 0 < ((blocks i.j).E.curr:ℝ) := Nat.cast_pos.mpr
          ((blocks i.j).E_valid.1.trans_le (blocks i.j).E_valid.2)
        positivity
    exact abs_pos.mp h₀
  unfold bendGain bendJ qFast fastLinear
  field_simp [hs,hU]

private theorem bendShift_margin (k : BendIndex) :
    -k.row.shift < 0 ∧
    max (-4.018:ℝ) (max (-3.018+1-k.row.shift) (2*(-3.018+1))) ≤ -k.row.shift-2 ∧
    max (-3*k.row.shift) (max (-4) (-k.row.shift-2)) ≤
       max (-3*k.row.shift) (max (-k.row.shift-2) (k.row.freq-3.018)) := by
  cases k <;> norm_num [BendIndex.row,fB,fD,Loud.p,e,mu,dExponent,max_def]

theorem bend_centered_error (h : Realization hw) (hA : 1 ≤ A) (k : BendIndex) :
    Jets (fun (i : ProfileIndex hw A) x => i.bendCentered k x+i.bendJ k x*i.fastLinear (x 3)) (-5.05) := by
  let f (i : ProfileIndex hw A) := i.bendAdjust k
  let w (i : ProfileIndex hw A) := i.bendStep k
  let vp (i : ProfileIndex hw A) (x : Angles) := i.fastEdge 1 (x 3) • i.p.anglePath 1
  let vm (i : ProfileIndex hw A) (x : Angles) := i.fastEdge (-1) (x 3) • i.p.anglePath 1
  let d := max (-3*k.row.shift) (max (-k.row.shift-2) (k.row.freq-3.018))
  have hQ (s : ℝ) :
      Jets (fun (i : ProfileIndex hw A) (x : Angles) => i.fastEdge s (x 3) • i.p.anglePath 1) (-3.018+1) :=
    ((fast_edge_power h hA s).coord (3:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).1
  have hs : Jets (fun i => vp i+vm i) (-4.018) := by
    have H := ((fast_second_power h hA).coord (3:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).1
    change Jets (fun i x => vp i x+vm i x) (-4.018)
    simpa only [vp,vm,fastSecond,add_smul,show (-5.018:ℝ)+1=(-4.018:ℝ) by norm_num] using H
  have hev : -k.row.shift-2 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hV := (bend_adjust_power h hA k).variable_even grow (hQ 1) (hQ (-1)) hs
    (bendStep_power h k) (by norm_num) (bendShift_margin k).1 ((bendShift_margin k).2.1.trans hev)
  have hF := (bend_power hA k).centered_product k.coord (3:Fin 4) grow (qFast_power hA)
    (bend_scalar_ranges h (A:=A) k).2.1 (timeShift_powers h (A:=A)).2.2.2.1
    (bendShift_margin k).1 (by norm_num)
    (show max (3*(-k.row.shift)) (max (2*(-2:ℝ)) (-k.row.shift+ -2)) ≤ d by
      simpa only [d,mul_neg,show (2:ℝ)*(-2)= -4 by norm_num,← sub_eq_add_neg] using (bendShift_margin k).2.2)
  have hF' := hF.const_smul pos (bend_gain_power h (A:=A) k)
  have hE : -2+k.row.freq+k.row.shift-1+(k.row.height+(-0.018)+d)=correction k.row+d := by unfold correction; ring
  rw [hE] at hF'
  have H := hF'.add hV
  have hR : correction k.row+d ≤ -5.05 := by
    cases k
    · exact inner_costs.2.2.1.le.trans (by norm_num)
    · exact inner_costs.2.2.2.le.trans (by norm_num)
  apply (H.weaken large hR).eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  symm
  unfold bendCentered LiftParameters.shiftProfile
  have hp := i.bend_step_exact k x 1 1 (Or.inl rfl)
  have hm := i.bend_step_exact k x (-1) (-1) (Or.inr rfl)
  simp only [one_smul] at hp ⊢
  simp only [neg_one_smul] at hm
  rw [← hp, ← hm]
  simp only [Pi.add_apply,smul_eq_mul,← sub_eq_add_neg,one_smul,neg_one_smul,f,w,vp,vm]
  have hCoords := i.bendStep_coords k
  have hL := i.bend_cancel_exact h k x
  simp only [bendAdjust,Pi.add_apply,Pi.sub_apply,hCoords.1,hCoords.2]
  linear_combination -hL

end ProfileIndex
end KAM.III.History.LoudPhase
