import KAM.Supplement.JetBudget

/-! The displacement and differentiated rotation difference of one
linear physical Fourier pair. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

theorem jet_edge_flat {ω : ℝ} (hw : Irrational ω) (F : Seq) :
    edgeDifference ω (flat ω F) = solveMinus ω F := by
  funext i
  rw [jet_edge_apply]
  change symbol ω i * solvePlus ω (solveMinus ω F) i = solveMinus ω F i
  by_cases hi : i = 0
  · subst i
    have hm : solveMinus ω F 0 = 0 := inverse_zero true ω F
    rw [hm]
    simp [symbol,wave,mode]
  · have hn := norm_pos_iff.mp (chord_pos hw hi)
    simp only [solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,if_neg hi]
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem jetStep_unpacked_zero (G : X) (n : ℕ) :
    Jet.unpack r (jetStep G n) 0 = 0 := (Jet.unpack_real r (jetStep G n)).1

theorem jetStep_flat_mem (ω ρ : ℝ) (G : X) (n : ℕ) :
    Mem ρ (flat ω (Jet.unpack r (jetStep G n))) := by
  unfold Mem
  apply summable_of_ne_finset_zero (s := {((n+1:ℕ):ℤ),-((n+1:ℕ):ℤ)})
  intro i hi
  have hne : i.natAbs ≠ n+1 := by
    intro he
    have hh : i = ((n+1:ℕ):ℤ) ∨ i = -((n+1:ℕ):ℤ) := by omega
    exact hi (by simpa using hh)
  simp [mass,flat_norm,jetStep_unpack,if_neg hne]

theorem jetStep_edgeLinear_mem (ω ρ : ℝ) (G : X) (n : ℕ) :
    Mem ρ (D (solveMinus ω (Jet.unpack r (jetStep G n)))) := by
  unfold Mem
  apply summable_of_ne_finset_zero (s := {((n+1:ℕ):ℤ),-((n+1:ℕ):ℤ)})
  intro i hi
  have hne : i.natAbs ≠ n+1 := by
    intro he
    have hh : i = ((n+1:ℕ):ℤ) ∨ i = -((n+1:ℕ):ℤ) := by omega
    exact hi (by simpa using hh)
  by_cases hz : i = 0
  · simp [hz,mass,D,mode]
  · simp only [mass,D,Coeff.diagonal_apply,norm_mul]
    change weight ρ i * (‖mode i‖ * ‖inverse true ω (Jet.unpack r (jetStep G n)) i‖) = _
    rw [inverse_norm _ _ _ hz,jetStep_unpack,if_neg hne,norm_zero,mul_zero,mul_zero,mul_zero]

theorem jetStep_flat_size (ω ρ : ℝ) (G : X) (n : ℕ) :
    size ρ (flat ω (Jet.unpack r (jetStep G n))) =
      weight ρ (n+1:ℕ) * (chord ω (n+1:ℕ))⁻¹ ^ 2 * jetMass G (n+1) := by
  let W (i : ℤ) := weight ρ i * (chord ω i)⁻¹ ^ 2
  have he : W (-((n+1:ℕ):ℤ)) = W (n+1:ℕ) := by
    have hn : chord ω (-((n+1:ℕ):ℤ)) = chord ω (n+1:ℕ) := by
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        (chord_abs ω (-((n+1:ℕ):ℤ))).symm
    simp only [W,hn,weight_neg]
  rw [← jetStep_sum G n W he]
  unfold size mass
  apply tsum_congr
  intro i
  rw [flat_norm]
  unfold W
  ring

theorem jetStep_edgeLinear_size (ω ρ : ℝ) (G : X) (n : ℕ) :
    size ρ (D (solveMinus ω (Jet.unpack r (jetStep G n)))) =
      weight ρ (n+1:ℕ) * (2 * Real.pi * (n+1:ℝ) * (chord ω (n+1:ℕ))⁻¹) *
        jetMass G (n+1) := by
  let W (i : ℤ) := weight ρ i * (2 * Real.pi * |(i:ℝ)| * (chord ω i)⁻¹)
  have he : W (-((n+1:ℕ):ℤ)) = W (n+1:ℕ) := by
    have hn : chord ω (-((n+1:ℕ):ℤ)) = chord ω (n+1:ℕ) := by
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        (chord_abs ω (-((n+1:ℕ):ℤ))).symm
    simp only [W,hn,weight_neg,Int.cast_neg,abs_neg]
  have hW : W (n+1:ℕ) =
      weight ρ (n+1:ℕ) * (2 * Real.pi * (n+1:ℝ) * (chord ω (n+1:ℕ))⁻¹) := by
    simp [W,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  rw [← hW,← jetStep_sum G n W he]
  unfold size mass
  apply tsum_congr
  intro i
  by_cases hi : i = 0
  · simp [hi,W,D,mode]
  · simp only [D,Coeff.diagonal_apply,norm_mul,norm_mode]
    change weight ρ i * ((2 * Real.pi * |(i:ℝ)|) *
      ‖inverse true ω (Jet.unpack r (jetStep G n)) i‖) = _
    rw [inverse_norm _ _ _ hi]
    unfold W
    ring

theorem jetStep_scale_weight (c : ℝ) (n : ℕ) :
    weight (c / ((n+1:ℕ):ℝ)) (n+1:ℕ) = Real.exp (2*Real.pi*c) := by
  unfold weight
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  congr 1
  field_simp

end KAM.Supplement
