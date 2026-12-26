import KAM.III.RotationSegment

/-! Uniform rotation bounds at all intermediate physical force cutoffs. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

def rotationGlobalConstant (C : ℝ) : ℝ :=
  1 + rotationSourceConstant*globalInverseConstant C +
    7*rotationVelocityConstant*(globalInverseConstant C)^2

theorem rotationGlobalConstant_pos {C : ℝ} (hC : 0 < C) :
    0 < rotationGlobalConstant C := by
  unfold rotationGlobalConstant rotationSourceConstant rotationEdgeConstant
    rotationVelocityConstant globalInverseConstant rotationCurvatureConstant scaledCurvatureBound
  positivity

def prefixMass (f : X) (j : ℕ) : ℝ := ‖proj (j+1) f‖-‖proj j f‖

theorem prefixMass_nn (f : X) (j : ℕ) : 0 ≤ prefixMass f j := by
  have ht := Wiener.proj_norm j (proj (j+1) f)
  rw [Fit.nested (Nat.le_succ _)] at ht
  exact sub_nonneg.mpr ht

private theorem rotationTrack_from_start {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    (hStart : ∀ k ≤ 2, ∀ x,
      |rotatedCurvatureJet ω (axisPrefix ω f j) k x / (((j+1:ℕ):ℝ)^k)| ≤
        4*rotationGlobalConstant C*‖proj j f‖) :
    ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω (proj j f) (prefixMass f j • cosine (j+1) z hz) (j+1) k t x| ≤
        4*rotationGlobalConstant C*‖proj (j+1) f‖ := by
  let S : ℝ := (j+1:ℕ)
  let G := globalInverseConstant C
  let K := rotationGlobalConstant C
  let m := prefixMass f j
  let J := G*S^2
  let T := 4*K*‖proj (j+1) f‖
  let D := 4*K*‖proj j f‖
  have hG : 0 < G := by have hC := h.positive; dsimp [G,globalInverseConstant]; positivity
  have hK : 0 < K := rotationGlobalConstant_pos h.positive
  have hS₁ : 1 ≤ S := Nat.one_le_cast.mpr (Nat.succ_pos j)
  have hS := zero_lt_one.trans_le hS₁
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hm : 0 ≤ m := prefixMass_nn f j
  have hF : ‖proj j f‖+m ≤ Shell.small 2 C r := by
    dsimp [m,prefixMass]; rw [add_sub_cancel]; exact (Wiener.proj_norm _ _).trans hf
  have hT : T ≤ 1 := (mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _) (by positivity)).trans hsmall
  have hT' : T = D+4*K*m := by dsimp [T,D,m,prefixMass]; ring
  have hmK : K*m ≤ 1/4 := by
    have hx : m ≤ ‖proj (j+1) f‖ := sub_le_self _ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hx hK.le]
  have hC₁ : 0 ≤ rotationSourceConstant*G := by
    dsimp [rotationSourceConstant,rotationEdgeConstant,rotationCurvatureConstant,scaledCurvatureBound]
    positivity
  have hC₂ : 0 ≤ 7*rotationVelocityConstant*G^2 := by dsimp [rotationVelocityConstant]; positivity
  have hsource : S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) ≤ K*m := by
    have he : S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) =
        (rotationSourceConstant*G)*m*S^(4-r) := by
      dsimp [rotationSourceConstant,J]
      rw [sub_eq_add_neg,Real.rpow_add hS,show S^(4:ℝ)=S^4 by norm_num [Real.rpow_natCast]]
      ring
    rw [he]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hS₁ (by norm_num [r]))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K,rotationGlobalConstant,G] at *; linarith) hm)
  have hcoupling : 7*S*(rotationVelocityConstant*m*S^(-r)*J^2) ≤ K*m := by
    have he : 7*S*(rotationVelocityConstant*m*S^(-r)*J^2) =
        (7*rotationVelocityConstant*G^2)*m*S^(5-r) := by
      dsimp [J]
      rw [sub_eq_add_neg,Real.rpow_add hS,show S^(5:ℝ)=S^5 by norm_num [Real.rpow_natCast]]
      ring
    rw [he]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hS₁ (by norm_num [r]))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K,rotationGlobalConstant,G] at *; linarith) hm)
  have hTarget : D+S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) ≤
      (1-7*S*(rotationVelocityConstant*m*S^(-r)*J^2))*T := by
    have hT0 : 0 ≤ T := by dsimp [T]; positivity
    have ht := mul_le_mul hcoupling hT (by positivity : 0 ≤ T) (by positivity : 0 ≤ K*m)
    simp only [mul_one] at ht
    rw [sub_mul,one_mul]
    linarith [hT',mul_nonneg hK.le hm]
  apply rotationSegment_transport hw h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hm hJ
    hF (globalInverse h (Nat.succ_pos j))
  · intro k hk x
    simpa [rotationPathValue,axisPrefix,D] using hStart k hk x
  · exact hcoupling.trans_lt (hmK.trans_lt (by norm_num))
  · exact hTarget

theorem rotationPrefix_global {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    |rotatedCurvatureJet ω (axisPrefix ω f j) k x / (((j+1:ℕ):ℝ)^k)| ≤
      4*rotationGlobalConstant C*‖proj j f‖ := by
  induction j generalizing x k with
  | zero =>
    have h0 : proj 0 f = 0 := by
      apply Subtype.ext
      apply lp.ext
      funext i
      have hzero : i.natAbs ≤ 0 → i = 0 := by omega
      by_cases hi : i.natAbs ≤ 0
      · have := hzero hi
        subst i
        simp [Wiener.proj_apply,f.property.1]
      · simp [Wiener.proj_apply,hi]
    have haxis : axisPrefix ω f 0 = 0 := by
      unfold axisPrefix axis
      rw [h0,Shell.actual_zero hw, map_zero]
    have hA (y : ℝ) (n : ℕ) : evalJet (Newton.slope (0:Strip.Seq)) n y = if n=0 then 1 else 0 := by
      unfold evalJet Newton.slope
      rw [show D (0:Strip.Seq)=0 from map_zero (Coeff.diagonal mode),add_zero]
      by_cases hn : n=0
      · subst n
        simp only [fourierJet_zero,eval_unit,Complex.one_re,ite_true]
      · have he : fourierJet n unit = 0 := by
          funext k
          by_cases hk' : k=0 <;> simp [hk',hn,fourierJet,Coeff.diagonal_apply,unit,spike,mode,zero_pow]
        rw [he,if_neg hn]
        simp [eval]
    have hp : physicalCurvatureJet (0:Strip.Seq) k (x+ω) =
        physicalCurvatureJet (0:Strip.Seq) k x := by
      unfold physicalCurvatureJet
      simp_rw [hA]
    simp [haxis,h0,rotatedCurvatureJet,hp]
  | succ j ih =>
    obtain ⟨z,hz,he⟩ := increment_formula j f
    have ht := rotationTrack_from_start hw h hf hsmall j hz (fun k hk x => ih hk x)
      k hk 1 (by simp) x
    rw [rotationPathValue,one_smul,← show proj (j+1) f =
      proj j f+prefixMass f j • cosine (j+1) z hz from he] at ht
    have hS₁ : (0:ℝ) < ((j+1:ℕ):ℝ)^k := by positivity
    have hS₂ : (((j+1:ℕ):ℝ)^k) ≤ (((j+1+1:ℕ):ℝ)^k) := by gcongr; omega
    simp only [abs_div,abs_of_pos hS₁] at ht
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (((j+1+1:ℕ):ℝ)^k))]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hS₁ hS₂).trans ht

theorem rotationPrefix_track {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω (proj j f) (prefixMass f j • cosine (j+1) z hz) (j+1) k t x| ≤ 1 := by
  intro k hk t ht x
  exact (rotationTrack_from_start hw h hf hsmall j hz
    (fun k hk x => rotationPrefix_global hw h hf hsmall j hk x) k hk t ht x).trans
    ((mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
      (by have hK := rotationGlobalConstant_pos h.positive; positivity)).trans hsmall)

end KAM.III





