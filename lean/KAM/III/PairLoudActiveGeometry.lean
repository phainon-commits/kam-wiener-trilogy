import KAM.III.PairLoudArcSupport

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

namespace CenterData
theorem θ_range (d : CenterData) (ell : ℤ) : d.θ ell ∈ Ico (0:ℝ) 1 := by
  have hD : 0 < (d.D:ℝ) := by exact_mod_cast d.Dpos
  have hlo : 0 ≤ (d.residue ell:ℝ) := by
    exact_mod_cast Int.emod_nonneg (d.B*ell) d.Dpos.ne'
  have hhi : (d.residue ell:ℝ)<d.D := by
    exact_mod_cast Int.emod_lt_of_pos (d.B*ell) d.Dpos
  exact ⟨div_nonneg hlo hD.le,(div_lt_one hD).mpr hhi⟩

theorem θ_fract (d : CenterData) (ell : ℤ) :
    Int.fract ((d.B:ℝ)*ell/d.D)=d.θ ell := by
  have hD : (d.D:ℝ)≠0 := by exact_mod_cast d.Dpos.ne'
  have he := congrArg (fun k : ℤ => (k:ℝ)) (Int.emod_add_mul_ediv (d.B*ell) d.D)
  push_cast at he
  have hEq : (d.B:ℝ)*ell/d.D=d.θ ell+(((d.B*ell)/d.D:ℤ):ℝ) := by
    unfold θ residue
    field_simp
    linarith only [he]
  rw [hEq,Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr (d.θ_range ell)
end CenterData

/-- Nonzero switches force every unwrapped argument into its polynomial arc. -/
theorem active_cell_charts (p : LiftParameters) (n : ℤ) (v W : ℝ)
    (hDy : |(p.cells.D:ℝ)*(p.cells.cellLift n v)-(p.cells.D:ℝ)*n/p.cells.U| ≤ 0.002)
    (hDW : |(p.cells.D:ℝ)*W-(p.cells.D:ℝ)*(p.cells.cellLift n v)| ≤ 0.002)
    (hBW : |(p.cells.B:ℝ)*W-(p.cells.B:ℝ)*(p.cells.cellLift n v)| ≤ 0.002)
    (hBD : |(p.cells.B:ℝ)/p.cells.D| ≤ 0.002)
    (hU : (p.cells.U:ℝ)*v ∈ Ioo (0.3:ℝ) 0.65)
    (hm : |(p.cells.U:ℝ)*v/p.cells.m| ≤ 0.006)
    (hD : chartMask ((p.cells.D:ℝ)*W) ≠ 0) (hB : chartMask ((p.cells.B:ℝ)*W) ≠ 0)
    (hY : chartMask (p.innerY smoothShapes (p.cells.cellLift n v)) ≠ 0) :
    CellChartData p ⌊(p.cells.D:ℝ)*n/p.cells.U⌋ n v := by
  let z := p.cells.cellLift n v
  let ell := ⌊(p.cells.D:ℝ)*n/p.cells.U⌋
  have hWn : |(p.cells.D:ℝ)*n/p.cells.U-(p.cells.D:ℝ)*W| ≤ 0.006 := by
    have h := (abs_sub_le ((p.cells.D:ℝ)*n/p.cells.U) ((p.cells.D:ℝ)*z) ((p.cells.D:ℝ)*W))
    have hd₁ : |(p.cells.D:ℝ)*n/p.cells.U-(p.cells.D:ℝ)*z| ≤ 0.002 := by
      rw [abs_sub_comm]; exact hDy
    have hd₂ : |(p.cells.D:ℝ)*z-(p.cells.D:ℝ)*W| ≤ 0.002 := by
      rw [abs_sub_comm]; exact hDW
    exact h.trans ((add_le_add hd₁ hd₂).trans (by norm_num))
  obtain ⟨hFn,_⟩ := frac_chart_overlap hWn hD
  obtain ⟨hFz,hFz'⟩ := frac_chart_overlap (show |(p.cells.D:ℝ)*z-(p.cells.D:ℝ)*W| ≤ 0.006 by
    rw [abs_sub_comm]; exact hDW.trans (by norm_num)) hD
  have hZ : Int.fract ((p.cells.D:ℝ)*z)=p.cells.cellD ell n v := by
    unfold Int.fract CenterData.cellD
    rw [hFz,← hFn]
  rw [hZ] at hFz'
  have hy : p.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71 :=
    ⟨(by norm_num : (0.19:ℝ)≤0.194).trans hFz'.1,hFz'.2.trans (by norm_num)⟩
  have hDU : (p.cells.D:ℝ)≠0 := by exact_mod_cast p.cells.Dpos.ne'
  have hsep : (p.cells.B:ℝ)*z-(p.cells.B:ℝ)*ell/p.cells.D=
      ((p.cells.B:ℝ)/p.cells.D)*p.cells.cellD ell n v := by
    unfold CenterData.cellD
    field_simp [hDU]
    ring
  have hsep' : |(p.cells.B:ℝ)*z-(p.cells.B:ℝ)*ell/p.cells.D| ≤ 0.002 := by
    have hy₀ : 0 ≤ p.cells.cellD ell n v := (by norm_num : (0:ℝ) ≤ 0.19).trans hy.1
    rw [hsep,abs_mul,abs_of_nonneg hy₀]
    exact (mul_le_mul_of_nonneg_right hBD hy₀).trans
      (by linarith only [hy.2])
  have hBℓ : |(p.cells.B:ℝ)*ell/p.cells.D-(p.cells.B:ℝ)*W| ≤ 0.006 := by
    have h := abs_sub_le ((p.cells.B:ℝ)*ell/p.cells.D) ((p.cells.B:ℝ)*z) ((p.cells.B:ℝ)*W)
    have hb₁ : |(p.cells.B:ℝ)*ell/p.cells.D-(p.cells.B:ℝ)*z| ≤ 0.002 := by
      rw [abs_sub_comm]; exact hsep'
    have hb₂ : |(p.cells.B:ℝ)*z-(p.cells.B:ℝ)*W| ≤ 0.002 := by
      rw [abs_sub_comm]; exact hBW
    exact h.trans ((add_le_add hb₁ hb₂).trans (by norm_num))
  obtain ⟨_,hθ⟩ := frac_chart_overlap hBℓ hB
  rw [p.cells.θ_fract] at hθ
  have hp : |(p.cells.B:ℝ)/p.cells.D*p.cells.cellD ell n v| ≤ 0.002 := by rwa [← hsep]
  have hw : p.cells.θ ell+(p.cells.B:ℝ)/p.cells.D*p.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71 :=
    ⟨by linarith only [hθ.1,(abs_le.mp hp).1],by linarith only [hθ.2,(abs_le.mp hp).2]⟩
  have hYdiff : |(((n-p.cells.mp*ell:ℤ):ℝ)/p.cells.m)-p.innerY smoothShapes z| ≤ 0.006 := by
    rw [← p.innerY_cell ell n v hy,sub_sub_cancel_left,abs_neg]
    exact hm
  obtain ⟨_,hYf⟩ := frac_chart_overlap hYdiff hY
  exact ⟨hy,⟨(by norm_num : (0.19:ℝ)≤0.194).trans hθ.1,hθ.2.trans (by norm_num)⟩,hw,
    ⟨by linarith only [hU.1],by linarith only [hU.2]⟩,
    ⟨(by norm_num : (0.19:ℝ)≤0.194).trans hYf.1,hYf.2.trans (by norm_num)⟩⟩

end KAM.III.History.LoudPhase
