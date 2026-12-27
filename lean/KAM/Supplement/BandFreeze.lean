import KAM.Supplement.JetRates
import KAM.II.ColumnGap

/-! Freeze the Jacobi column at the true low lift along the actual segment
to the full observation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Recovery
open Wiener (X proj)

theorem band_frozen_response {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {S : ℕ} (hS : 0 < S) {g R : X}
    (hg : ‖g‖ ≤ Shell.small τ C r) (hfull : ‖g+R‖ ≤ Shell.small τ C r)
    (hpg : proj S g = g) (hpR : proj S R = R) {J : ℝ}
    (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J) :
    let E := axis ω r 0 (g+R)-axis ω r 0 g-Jet.unpack 0 (column ω r 0 g R)
    let M := size (2/S) (Jet.unpack r R)
    Mem ((1/256:ℝ)/S) E ∧ size ((1/256:ℝ)/S) E ≤ 76200000*J^4*M^2*S := by
  let f (y : ℝ) := g+y • R
  let V (y : ℝ) := Jet.unpack 0 (column ω r 0 (f y) R)
  let M := size (2/S) (Jet.unpack r R)
  have hpath (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : ‖f y‖ ≤ Shell.small τ C r := by
    have he : f y = (1-y) • g + y • (g+R) := by
      dsimp [f]
      rw [smul_add,sub_smul,one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hy.2),Real.norm_of_nonneg hy.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hy.2))
      (mul_le_mul_of_nonneg_left hfull hy.1)).trans_eq (by ring)
  have hproj (y : ℝ) : proj S (f y) = f y := by dsimp [f]; rw [map_add,map_smul,hpg,hpR]
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (i : ℤ) :
      HasDerivAt (fun z => axis ω r 0 (f z) i) (V y i) y := by
    exact (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative reg hw le_rfl hS (hpath y hy) (hproj y) hpR))
  have hc (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      Mem ((1/64:ℝ)/S) (V y) ∧ size ((1/64:ℝ)/S) (V y) ≤ 120*J^2*M :=
    column_each reg hw le_rfl hS (hpath y hy) (hproj y) hpR hc₁
  have hh (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      size ((1/64:ℝ)/S) (axis ω r 0 (f y)-axis ω r 0 g) ≤ 120*J^2*M := by
    have h := jet_forward_strip hy.1
      (fun z hz => hd z ⟨hz.1,hz.2.trans hy.2⟩) (fun z hz => hc z ⟨hz.1,hz.2.trans hy.2⟩)
    have hM : 0 ≤ 120*J^2*M := mul_nonneg (by positivity) (size_nonneg _ _)
    exact (by simpa only [f,zero_smul,add_zero] using (h.2.trans (mul_le_of_le_one_right hM hy.2)))
  have hGap (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      Mem ((1/256:ℝ)/S) (V y-V 0) ∧ size ((1/256:ℝ)/S) (V y-V 0) ≤ 76200000*J^4*M^2*S := by
    have h := column_gap reg hw le_rfl hS (hpath y hy) (hproj y) hg hpg hpR hc₂
    have hN : 0 ≤ 635000*J^2*M*(S:ℝ) := mul_nonneg (mul_nonneg (by positivity) (size_nonneg _ _)) (by positivity)
    have hB : size ((1/256:ℝ)/S) (Jet.unpack 0 (column ω r 0 (f y) R-column ω r 0 g R)) ≤
        76200000*J^4*M^2*S := h.2.trans ((mul_le_mul_of_nonneg_left (hh y hy) hN).trans_eq (by ring))
    simpa only [V,f,zero_smul,add_zero,map_sub] using And.intro h.1 hB
  let U (y : ℝ) := axis ω r 0 (f y) - (y:ℂ) • V 0
  have hSub (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (i : ℤ) :
      HasDerivAt (fun z => U z i) ((V y-V 0) i) y := by
    have hs := ((hasDerivAt_id y).ofReal_comp).mul_const (V 0 i)
    have h := (hd y hy i).sub hs
    change HasDerivAt (fun z => axis ω r 0 (f z) i - (z:ℂ)*V 0 i)
      (V y i-((1:ℝ):ℂ)*V 0 i) y at h
    simpa only [U,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_one,one_mul] using h
  have h := jet_forward_strip (show (0:ℝ) ≤ 1 by norm_num) hSub hGap
  have he : U 1-U 0 = axis ω r 0 (g+R)-axis ω r 0 g-Jet.unpack 0 (column ω r 0 g R) := by
    simp only [U,f,V,Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero,sub_zero]
    abel
  rwa [he,mul_one] at h

end KAM.Supplement
