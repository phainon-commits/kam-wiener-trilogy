import KAM.III.PairLoudCellIntegrand

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Finset Set
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem integer_div_fract {a d : ℤ} (hd : 0 < d) :
    Int.fract ((a:ℝ)/d) = ((a%d:ℤ):ℝ)/d := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have he := congrArg (fun n : ℤ => (n:ℝ)) (Int.emod_add_mul_ediv a d)
  push_cast at he
  have he' : (a:ℝ)/d=((a%d:ℤ):ℝ)/d+((a/d:ℤ):ℝ) := by
    field_simp
    linarith only [he]
  rw [he',Int.fract_add_intCast]
  apply Int.fract_eq_self.mpr
  refine ⟨div_nonneg ?_ hD.le,(div_lt_one hD).mpr ?_⟩
  · exact_mod_cast Int.emod_nonneg a hd.ne'
  · exact_mod_cast Int.emod_lt_of_pos a hd

theorem local_mask_ranges (c : CellIndex hw A) (t : ℝ) :
    c.leadingOuter t ∈ Icc (0:ℝ) δswitch ∧ c.leadingInner t ∈ Icc (0:ℝ) δswitch := by
  have hd : 0 ≤ δswitch := by norm_num [δswitch]
  have H {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      δswitch*(x*y) ∈ Icc (0:ℝ) δswitch :=
    ⟨mul_nonneg hd (mul_nonneg hx.1 hy.1),mul_le_of_le_one_right hd (mul_le_one₀ hx.2 hy.1 hy.2)⟩
  exact ⟨H (chartMask_bounds _) (chartMask_bounds _),H (chartMask_bounds _) (fastMask_bounds _)⟩

theorem cellPlateau (c : CellIndex hw A) (hC : c.index.CellSmall)
    (hs : |c.xShift| ≤ 0.01) {y : ℝ} (hy : y ∈ Icc (0.43:ℝ) 0.52)
    (hD₀ : c.Drow ∈ Icc (0.4:ℝ) 0.5)
    (hθ : c.θ ∈ Icc (0.4:ℝ) 0.5)
    (hY : Int.fract (((c.n-c.p.cells.mp*c.ell:ℤ):ℝ)/c.p.cells.m) ∈ Icc (0.4:ℝ) 0.5) :
    c.leadingOuter (y-c.xShift)=δswitch ∧ c.leadingInner (y-c.xShift)=δswitch := by
  let t := y-c.xShift
  have ht : t ∈ Icc (0.2:ℝ) 0.75 :=
    ⟨by dsimp [t]; linarith only [hy.1,(abs_le.mp hs).2],by dsimp [t]; linarith only [hy.2,(abs_le.mp hs).1]⟩
  have hp : 0 < c.u := by rw [← c.u_align]; exact_mod_cast c.p.cells.Upos
  let z := c.physicalFast t
  have hz : c.u*z=(c.n:ℝ)+t+c.index.fast t := c.physicalFast_scaled t
  have ht' : |t+c.index.fast t-y| ≤ 0.015 := by
    have hh := (abs_sub_le (t+c.index.fast t) t y)
    rw [add_sub_cancel_left,show t-y= -c.xShift by dsimp [t]; ring,abs_neg] at hh
    exact hh.trans (by linarith only [hC.fast t,hs])
  have hFast : fastMask ((c.p.cells.U:ℝ)*z)=1 := by
    have hj := frac_fast_plateau ht' (by rwa [Int.fract_eq_self.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩])
    have hEq : c.u*z=(t+c.index.fast t)+(c.n:ℝ) := hz.trans (by ring)
    simpa only [fastMask,periodize,c.u_align,hEq,Int.fract_add_intCast] using hj
  have hZ : z=c.p.cells.cellLift c.n (c.localV t) := by
    have hU : c.p.tune.U=c.u := c.p.alignU.trans c.u_align
    unfold z physicalFast physicalSample CenterData.cellLift
    have htune : c.p.tune.U*(t/c.p.tune.U) ∈ Icc (0.2:ℝ) 0.75 := by
      rwa [mul_div_cancel₀ _ c.p.tune.Upos.ne']
    rw [add_div,← hU,c.p.fastLift_cell c.n (t/c.p.tune.U) htune,c.u_align,← hU]
    have hLocal := c.localV_agrees ht
    rw [← hU] at hLocal
    rw [hLocal]
  have hF : |c.u*c.localV t| ≤ 1 := by
    have H := (abs_sub_le (t+c.index.fast t) y (0:ℝ))
    rw [sub_zero,sub_zero,abs_of_nonneg (by linarith only [hy.1] : 0≤y)] at H
    rw [localV,mul_div_cancel₀ _ hp.ne',fastCoordinate,boundedClock_on ⟨by linarith only [ht.1],by linarith only [ht.2]⟩]
    exact H.trans (by linarith only [hy.2,ht'])
  have hV : |c.localV t| ≤ 1/c.u := by
    rw [le_div_iff₀ hp]
    simpa only [abs_mul,abs_of_pos hp,mul_comm] using hF
  have hd : |(c.p.cells.D:ℝ)*c.localV t| ≤ 0.001 := by
    have hD : 0 ≤ (c.p.cells.D:ℝ) := by exact_mod_cast c.p.cells.Dpos.le
    rw [abs_mul,abs_of_nonneg hD]
    exact ((mul_le_mul_of_nonneg_left hV hD).trans_eq (by ring)).trans hC.D
  have hyD : c.p.cells.cellD c.ell c.n (c.localV t) ∈ Icc (0.39:ℝ) 0.51 := by
    have hD : c.p.cells.cellD c.ell c.n (c.localV t) =
        c.Drow+(c.p.cells.D:ℝ)*c.localV t := by
      rw [← c.zero_cell]
      unfold CenterData.cellD CenterData.cellLift
      ring
    rw [hD]
    exact ⟨by linarith only [hD₀.1,(abs_le.mp hd).1],by linarith only [hD₀.2,(abs_le.mp hd).2]⟩
  have hyD' : c.p.cells.cellD c.ell c.n (c.localV t) ∈ Icc (0.19:ℝ) 0.71 :=
    ⟨by linarith only [hyD.1],by linarith only [hyD.2]⟩
  have hD : chartMask ((c.p.cells.D:ℝ)*z)=1 := by
    apply chartMask_one
    rw [hZ,show (c.p.cells.D:ℝ)*c.p.cells.cellLift c.n (c.localV t) =
        c.p.cells.cellD c.ell c.n (c.localV t)+(c.ell:ℝ) by unfold CenterData.cellD; ring,
      Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith only [hyD.1],by linarith only [hyD.2]⟩]
    exact ⟨by linarith only [hyD.1],by linarith only [hyD.2]⟩
  have hBd : |(c.p.cells.B:ℝ)/c.p.cells.D*c.p.cells.cellD c.ell c.n (c.localV t)| ≤ 0.002 := by
    have hnonneg : 0 ≤ c.p.cells.cellD c.ell c.n (c.localV t) := by
      linarith only [hyD.1]
    rw [abs_mul,abs_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_right hC.BD hnonneg).trans
      (by nlinarith only [hyD.2])
  have hB : chartMask ((c.p.cells.B:ℝ)*z)=1 := by
    apply chartMask_one
    have hθ' : c.p.cells.θ c.ell = c.θ := rfl
    have hw : c.p.cells.θ c.ell+(c.p.cells.B:ℝ)/c.p.cells.D*
        c.p.cells.cellD c.ell c.n (c.localV t) ∈ Ico (0:ℝ) 1 := by
      rw [hθ']
      exact ⟨by linarith only [hθ.1,(abs_le.mp hBd).1],by linarith only [hθ.2,(abs_le.mp hBd).2]⟩
    rw [hZ,c.p.cells.cell_w_unwrapped c.ell c.n (c.localV t) hw,hθ']
    exact ⟨by linarith only [hθ.1,(abs_le.mp hBd).1],by linarith only [hθ.2,(abs_le.mp hBd).2]⟩
  have hY' : chartMask (c.p.innerY smoothShapes z)=1 := by
    have hEq := c.p.innerY_cell c.ell c.n (c.localV t) hyD'
    have hm : 0 < (c.p.cells.m:ℝ) := by exact_mod_cast c.p.cells.mpos
    have hSm : |(c.p.cells.U:ℝ)*c.localV t/c.p.cells.m| ≤ 0.02 := by
      rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,c.u_align]
      exact hF.trans (by linarith only [hC.m])
    apply frac_chart_plateau (x:=(((c.n-c.p.cells.mp*c.ell:ℤ):ℝ)/c.p.cells.m)) _ hY
    rw [hZ,← hEq,sub_sub_cancel]
    exact hSm
  constructor
  · rw [leadingOuter,c.localAngles_exact ht]
    change mOuter (c.p.anglePath z)=δswitch
    unfold mOuter LiftParameters.anglePath LiftParameters.axes
    simp [hB,hD]
  · rw [c.leading_inner_agrees ht,c.index.lift.switch]
    change (1/100:ℝ)*c.p.innerMask smoothShapes z=δswitch
    change (1/100:ℝ)*(chartMask (c.p.innerY smoothShapes z)*
      fastMask ((c.p.cells.U:ℝ)*z))=1/100
    rw [hY',hFast,mul_one,mul_one]

end CellIndex
end KAM.III.History.LoudPhase
