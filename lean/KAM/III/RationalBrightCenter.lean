import KAM.III.RationalNearArgument
import KAM.III.CellChart

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_bright_actual_center {u v : Seq} {P C T M K₀ R N K a w μ z : ℝ}
    {U ν : ℕ} {j n : ℤ} {F : ℝ → ℝ}
    (J : Flow.EndpointJets u v U P C)
    (B : Bright.Layer P U T (Flow.liftJet v 2) F M K₀)
    {I : Cells.Arc U} (hI : I ∈ B.arcs)
    (hP : 1 ≤ P) (hU : 0 < (U:ℝ)) (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : (U:ℝ) ≤ P^(0.5:ℝ))
    (hT : T=P^(0.5-a+w)) (ha : a ≤ 0.01458) (hwa : w ≤ a)
    (hν : 0 < ν) (hν' : (ν:ℝ)=P^μ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156) (hw : 0 ≤ w)
    (hR : 0 ≤ R) (hRN : 2*R ≤ N) (hN : 7 ≤ N)
    (hN₀ : 2*C+4*C^2 ≤ N) (hN₁ : 2*C ≤ N) (hLarge : 4*R ≤ P^(0.437:ℝ))
    (hK₀ : 16*Real.exp 1 ≤ K) (hK₁ : 6*N^3 ≤ K) (hK₂ : (2*C+4*C^2)*N ≤ K) (hK₃ : 4 ≤ K)
    (hExt : 8*C+4*C*R ≤ P^(0.28:ℝ))
    (hz : z∈Icc (0:ℝ) 1) (hx : z/(U:ℝ) ∈ Bright.haloSet P I)
    (hChart : ∀ x ∈ Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*P^(-(0.5:ℝ)))
    {s : ℝ} (hs : (U:ℝ)*|s| ≤ R*P^(-0.437+μ-w))
    (hIndex : (j:ℝ)=P*(s+(ν:ℝ)/U))
    (hD : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z| ≤
      2*P^(-(0.27:ℝ))) :
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    |((rationalLabel ν j):ℝ)-rationalCenter P U k (logCurvature u ((n:ℝ)/U))| ≤
      3*K^2*P^(-(0.189:ℝ)) := by
  let τ := (ν:ℝ)/U
  let x := z/(U:ℝ)
  let k := Flow.liftJet v 2 x/Flow.liftJet v 1 x
  let δ := τ+Flow.liftJet v 0 (x+s)-Flow.liftJet v 0 x
  have hτ : 0 < τ := div_pos (Nat.cast_pos.mpr hν) hU
  have hgeom := J.near_fine_geometry hP hU hU₀ hU₁ (z:=z) hν' rfl hμ hμ' hw hR hLarge hs
  have hδN : 1/2 ≤ (U:ℝ)*δ/(ν:ℝ) := by rw [hν']; exact hgeom.1.dl
  have hδL : (ν:ℝ)/(2*U) ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(U:ℝ))).2
    have H := (le_div_iff₀ (Nat.cast_pos.mpr hν)).1 hδN
    nlinarith only [H]
  have hε : |δ-τ|/τ ≤ 2*R*P^(-0.437-w) := calc
    _ = |(δ-τ)/τ| := by rw [abs_div,abs_of_pos hτ]
    _ = |δ/τ-1| := by congr 1; field_simp [hτ.ne']
    _ ≤ _ := hgeom.2
  have hE := hε.trans (mul_le_mul_of_nonneg_right hRN (by positivity : 0 ≤ P^(-0.437-w)))
  have hS := hs.trans (mul_le_mul_of_nonneg_right (show R ≤ N by linarith) (by positivity))
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hSmall := rational_near_argument_small hP hU hU₀ hC hR hw hμ' hgeom.1.shift.2 hs hExt
  have hx₀ : x∈Icc 0 (Cells.step U) := by
    exact ⟨div_nonneg hz.1 hU.le,by simpa only [Cells.step,one_div] using div_le_div_of_nonneg_right hz.2 hU.le⟩
  have hDist : |Flow.liftJet v 0 x|+δ ≤ N*P^(μ-0.5) := by
    have H := (hChart x hx₀).trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith : -(0.5:ℝ)≤μ-0.5)) (by norm_num))
    nlinarith only [H,hgeom.1.shift.2,mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (zero_le_one.trans hP) (μ-0.5))]
  have hk := rational_bright_target_factors J B hP hU hU₀ hU₁ hT hwa hI hx
  have hScale := hk.2.1.trans (mul_le_mul_of_nonneg_right hK₃ (by positivity : 0 ≤ P^(a-w)))
  have H := J.rational_actual_center hP hU hU₀ (Nat.cast_pos.mpr hν) hν' rfl
    hgeom.1.shift_pos rfl hδL hδN (by linarith) hN₀ hN₁ hμ hμ' hw ha hS hE hSmall hD hDist
    hK₀ hK₁ hK₂ hIndex hk.1 hScale
  simpa only [rationalLabel,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using H

end KAM.III
