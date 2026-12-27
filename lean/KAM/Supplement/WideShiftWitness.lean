import KAM.Supplement.WideShiftMatch
import KAM.Supplement.WideWitnessScore
import KAM.Supplement.ShiftWitness

/-! The shifted logarithmic observation and the corresponding real pair. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)
open Set

theorem wide_shift_band_witness {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ)
    (reg : Shell.Regime ω 2 h.γ C r) {S d s M m H : ℕ} (hS : 0 < S) (hSQ : S ≤ h.Q j)
    (hSN : S ≤ cut (h.P j)) (hSF : h.P j*d ≤ S) (hs : s < h.P j) (hs₀ : 0 < s)
    (hds : d*s < h.P j) (b : ℤ) (p : Phase) (hp : degree d p) (hH : 0 < H)
    {G : X} (hGM : proj M G=G) (hMS : M ≤ S) (hMP : M < h.P j)
    (hMm : M ≤ m) (hDm : (h.P j-s)*d ≤ m)
    {t κ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hFit : t ≤ Shell.small 2 C r) (hκ : κ ≤ 1)
    (hPaid : (‖G‖+2*Real.pi*(h.P j:ℝ)^r/((h.Q j:ℝ)/2)^3*p.cost)/t ≤ κ)
    {ε E ξ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) (hE : 0 ≤ E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hErr : err ω (h.P j:ℤ) ≤ (h.Q j:ℝ)⁻¹)
    (hδ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1)
    {target : ℝ}
    (hTarget : target ≤ B b p-(4/(H:ℝ)+12*wide_shiftPhaseFee h.H C (h.P j) (h.Q j) t E ε d p+
      12*(63*ξ+8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)))+
      wide_shiftSlopeConstant h.H C*t+wide_shiftTestConstant h.H*(h.Q j:ℝ)^(3-r)+12*κ)) :
    let P := h.P j
    let Q := h.Q j
    let J := shiftTarget P Q b
    let L := shiftCarrier P J s
    let ampl := shiftAmplitude P J s
    (cut P:ℝ) < (L:ℝ) → (Q:ℝ)/2 ≤ (L:ℝ) → (L:ℝ) ≤ 2*(Q:ℝ) →
    (L:ℝ) ≤ (Q:ℝ)*(1+ξ) → (H:ℝ)*(P:ℝ)+|(L:ℝ)-(Q:ℝ)| ≤ (L:ℝ)/2 →
    (∀ x : ℝ, Int.fract x ∈ Icc ε (1-ε) → |Shell.realLift (axis ω r 0 G) x-shiftAffine ampl x| ≤ E) →
    ∃ f g D : X, early P m D ∧ Sparse (M+d) D ∧ ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧
      proj (cut P) f=D ∧ proj (cut P) g=D ∧
      2*(t*(Q:ℝ)^(2-r)/(4*Real.pi^2))*target ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  dsimp only
  intro hNL hL hLQ hScale hBand hBg
  let P := h.P j
  let Q : ℝ := h.Q j
  let J := shiftTarget P (h.Q j) b
  let L := shiftCarrier P J s
  let D := P-s
  let N := cut P
  change S ≤ N at hSN
  change P*d ≤ S at hSF
  let L₀ := L.toNat
  have hP : 0 < P := ReadyPairs.den_pos hw _
  have hQ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hL₀ : 0 < (L:ℝ) := (half_pos hQ).trans_le hL
  have hLn : (L₀:ℤ)=L := Int.toNat_of_nonneg (by exact_mod_cast hL₀.le)
  have hLr : (L₀:ℝ)=(L:ℝ) := by exact_mod_cast hLn
  have hHigh : N < L₀ := Nat.cast_lt.mp (hNL.trans_eq hLr.symm)
  let i : Hidden N := ⟨L₀,hHigh,1,norm_one⟩
  have hGD : proj S G=G := by simpa only [hGM] using proj_embed hMS G
  have hD := Nat.sub_pos_of_lt hs
  have hDS : D*d ≤ S := (Nat.mul_le_mul_right d (Nat.sub_le _ _)).trans hSF
  obtain ⟨F,hF,hFp,hFavoid,hFmass⟩ := shiftedPhaseForce_pack hP hs hs₀ hds hQ hL hErr p hp
  change proj (D*d) F=F at hFp
  have hFP : proj S F=F := by simpa only [hFp] using proj_embed hDS F
  have hErr' : err ω (P:ℤ) ≤ (Q/2)⁻¹ := by
    rw [show (Q/2)⁻¹=2*Q⁻¹ by field_simp]
    linarith only [hErr,inv_nonneg.mpr hQ.le]
  obtain ⟨F₀,hF₀,hF₀p,_,_⟩ := phase_force_pack hP (half_pos hQ) hL hErr' p hp
  have hF₀P : proj S F₀=F₀ := by simpa only [hF₀p] using proj_embed hSF F₀
  have hTotal : (‖G‖+‖F‖)/t ≤ κ := (div_le_div_of_nonneg_right (add_le_add le_rfl hFmass) ht.le).trans hPaid
  have hMass : ‖G‖+‖F‖ ≤ t := (div_le_one₀ ht).mp (hTotal.trans hκ)
  have hMass' : ‖G+F‖ ≤ t := (norm_add_le _ _).trans hMass
  have hGP : proj N (G+F)=G+F := by
    have hGN : proj N G=G := by simpa only [hGD] using proj_embed hSN G
    have hFN : proj N F=F := by simpa only [hFP] using proj_embed hSN F
    rw [map_add,hGN,hFN]
  have hCF (n : ℤ) (_ : n ∈ Finset.Icc (-(H:ℤ)) (H:ℤ)) :
      ‖unitCoeff (phaseExp p) (n-b)‖-wide_shiftPhaseFee h.H C P Q t E ε d p ≤
        ‖carrier (i.L:ℤ) (axis ω r 0 (G+F)) ((h.Q j:ℤ)+n*(P:ℤ))‖ := by
    change _ ≤ ‖carrier (L₀:ℤ) _ _‖
    rw [hLn]
    exact wide_shift_phase_coeff_match h j reg hS hSQ hSF hs b p hp hGD hFP hF₀P hMass hFit hε hε' hE
      hL hLQ hErr hF hF₀ hBg n
  have hCmass : ‖G+F‖/t ≤ κ := (div_le_div_of_nonneg_right (norm_add_le _ _) ht.le).trans hTotal
  obtain ⟨f,g,hf,hg,hfp,hgp,hgap⟩ := wide_shift_score_physical h j reg i (hL.trans_eq hLr.symm)
    (hLr.trans_le hLQ) ht ht' hFit (G+F) hMass' hGP p b hH
    (wide_shiftPhaseFee_nonneg (zero_le_one.trans h.H_ge) reg (Nat.cast_nonneg _) hQ.le ht.le hE hε.le d p) hξ hξ'
    (hLr.trans_le hScale) (by change (H:ℝ)*(P:ℝ)+|(L₀:ℝ)-Q| ≤ (L₀:ℝ)/2; rwa [hLr])
    hCmass hCF hδ hTarget
  exact ⟨f,g,G+F,(shift_early_and_sparse hP hD hMP hMm hDm p hp hGM hFp hF hFavoid).1,
    (shift_early_and_sparse hP hD hMP hMm hDm p hp hGM hFp hF hFavoid).2,hf,hg,hfp,hgp,hgap⟩

end KAM.Supplement
