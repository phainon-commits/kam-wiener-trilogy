import KAM.Supplement.ShiftRate

/-! The moved source realizes the required phase above the genuine background. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Wiener (X proj)
open Set Filter

theorem shift_phase_residual {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    (reg : Shell.Regime ω 2 1 C r) {S d s : ℕ} (hS : 0 < S) (hSQ : S ≤ h.Q j)
    (hs : s < h.P j) (b : ℤ) (p : Phase) (hp : degree d p)
    {G H H₀ : X} (hG : proj S G=G) (hH : proj S H=H) (hH₀ : proj S H₀=H₀)
    (hFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r) {ε E M : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hL : (h.Q j:ℝ)/2 ≤ (shiftCarrier (h.P j) (shiftTarget (h.P j) (h.Q j) b) s:ℝ))
    (hStrip : size (2/S) (Jet.unpack r H) ≤ M) (hStrip₀ : size (2/S) (Jet.unpack r H₀) ≤ M) :
    let P := h.P j
    let Q : ℝ := h.Q j
    let J := shiftTarget P (h.Q j) b
    let L := shiftCarrier P J s
    let ampl := shiftAmplitude P J s
    let inv := testInverseConstant*Q
    let η := (P:ℝ)*(E+120*inv^2*M)+(P:ℝ)/(4*(L:ℝ))
    Jet.unpack r H=shiftedPhaseForce ω P (P-s) s L p →
    Jet.unpack r H₀=Jet.delta ω (phaseDisplacement P L p) →
    (∀ x : ℝ, Int.fract x ∈ Icc ε (1-ε) → |Shell.realLift (axis ω r 0 G) x-shiftAffine ampl x| ≤ E) →
    ∀ z ∈ Icc (0:ℝ) 1, ∀ i : ℤ,
      ‖(compose (Jet.unpack r H) (axis ω r 0 (G+z • H))-Jet.unpack r H₀) i‖ ≤
        M*(2*Real.pi*(d:ℝ)*η+4*ε) := by
  dsimp only
  intro hHF hH₀F hBg z hz i
  let P := h.P j
  let Q : ℝ := h.Q j
  let J := shiftTarget P (h.Q j) b
  let L := shiftCarrier P J s
  let ampl := shiftAmplitude P J s
  let inv := testInverseConstant*Q
  let η := (P:ℝ)*(E+120*inv^2*M)+(P:ℝ)/(4*(L:ℝ))
  have hP : 0 < P := SparsePairs.den_pos hw _
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hL₀ : 0 < (L:ℝ) := (half_pos hQ).trans_le hL
  have hD : 0 < P-s := Nat.sub_pos_of_lt hs
  have hη : 0 ≤ η := by unfold η; positivity
  have hStrip₀' : size 0 (Jet.delta ω (phaseDisplacement P L p)) ≤ M := by
    rw [← hH₀F]
    exact ((((force_of_proj r hH₀).1 (2/S)).restrict (by positivity)).2).trans hStrip₀
  have hSQ' : (S:ℝ) ≤ 2*Q := (Nat.cast_le.mpr hSQ).trans (by linarith [hQ.le])
  obtain ⟨hc,_⟩ := test_prefix_cost h j S hS hSQ'
  let f := G+z • H
  let u := axis ω r 0 f
  have hProj : proj S f=f := by unfold f; rw [map_add,map_smul,hG,hH]
  have hzAbs : |z| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hf : ‖f‖ ≤ Shell.small 2 C r := (norm_add_le _ _).trans (by
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add_right (mul_le_of_le_one_left (norm_nonneg H) hzAbs) _).trans hFit)
  have hSol := (finite_prefix reg hw le_rfl hS hf hProj).1
  have hu : Mem 0 u := (hSol.mem.restrict (by positivity)).1
  have huReal : RealSeq u := (Jet.unpack_real _ _).2
  have hCont : Continuous (Strip.lift u) := continuous_id.add (hu.value_cont le_rfl)
  have hPath := shift_path_bound reg hw hS hG hH hFit hc z hzAbs
  have hPath' : ‖Shell.actual ω r 0 f-Shell.actual ω r 0 G‖ ≤ 120*inv^2*M :=
    hPath.trans (mul_le_mul_of_nonneg_left hStrip (by positivity))
  have hArg (x : ℝ) (hx : Int.fract x ∈ Icc ε (1-ε)) :
      |((P-s:ℕ):ℝ)*Strip.lift u x+(s:ℝ)/2+(s:ℝ)*(⌊x⌋:ℤ)-(P:ℝ)*x| ≤ η := by
    have hd := (@displacement_sup_of_norm ω f G x).trans hPath'
    have hd' : |Strip.lift u x-shiftAffine ampl x| ≤ E+120*inv^2*M :=
      (abs_sub_le _ (Shell.realLift (axis ω r 0 G) x) _).trans
        ((add_le_add hd (hBg x hx)).trans_eq (add_comm _ _))
    exact shift_affine_arg_near hP hs.le hL₀ (by positivity) hd'
  change ‖(compose (Jet.unpack r H) u-Jet.unpack r H₀) i‖ ≤ _
  rw [shift_source_coeff le_rfl hu huReal hH hH₀ i,hHF,hH₀F]
  exact shift_source_window hP hD ω s p hp hM hη hCont hε hε' hStrip₀' hArg i

theorem shift_phase_difference {ω C L E A : ℝ} {P S d : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω) (hP : 0 < P) (hS : 0 < S) (hL : 0 < L)
    (p : Phase) (hp : degree d p) {G H H₀ : X} (hH₀ : proj S H₀=H₀)
    (hForce : Jet.unpack r H₀=Jet.delta ω (phaseDisplacement P L p))
    (hInc : ‖Shell.actual ω r 0 (G+H)-Shell.actual ω r 0 G-column ω r 0 0 H₀‖ ≤ A)
    {x : ℝ} {y : ℝ} (hBg : |Shell.realLift (axis ω r 0 G) x-y| ≤ E) :
    |2*Real.pi*L*(Shell.realLift (axis ω r 0 (G+H)) x-y)-p.val ((P:ℝ)*x)| ≤
      2*Real.pi*L*(E+A) := by
  have hFlat : Jet.unpack 0 (column ω r 0 0 H₀)=phaseDisplacement P L p := by
    rw [column_flat reg hw le_rfl hS hH₀,hForce]
    exact flat_delta_identity hw (phaseDisplacement_zero _ _ _)
  let R := Shell.actual ω r 0 (G+H)-Shell.actual ω r 0 G-column ω r 0 0 H₀
  have hAxis (F : X) : Mem 0 (axis ω r 0 F) := shift_unpack_zero_mem _
  have hV : (eval (Jet.unpack 0 R) x).re = Shell.realLift (axis ω r 0 (G+H)) x-
      Shell.realLift (axis ω r 0 G) x-p.val ((P:ℝ)*x)/(2*Real.pi*L) := by
    unfold R
    rw [map_sub,map_sub]
    change (eval (axis ω r 0 (G+H)-axis ω r 0 G-Jet.unpack 0 (column ω r 0 0 H₀)) x).re = _
    rw [Jet.eval_sub ((hAxis _).sub (hAxis _)).1 (shift_unpack_zero_mem _) le_rfl,
      Jet.eval_sub (hAxis _) (hAxis _) le_rfl,hFlat,Complex.sub_re,Complex.sub_re,eval_phase_displacement hP _ p hp]
    unfold Shell.realLift axis
    ring
  have hInc' := (shift_displacement_read_le R x).trans hInc
  rw [hV] at hInc'
  have hSum := (abs_add_le
    (Shell.realLift (axis ω r 0 (G+H)) x-Shell.realLift (axis ω r 0 G) x-p.val ((P:ℝ)*x)/(2*Real.pi*L))
    (Shell.realLift (axis ω r 0 G) x-y)).trans (add_le_add hInc' hBg)
  have hπ : 0 < 2*Real.pi*L := by positivity
  have hAlg : 2*Real.pi*L*(Shell.realLift (axis ω r 0 (G+H)) x-y)-p.val ((P:ℝ)*x) =
      (2*Real.pi*L)*((Shell.realLift (axis ω r 0 (G+H)) x-Shell.realLift (axis ω r 0 G) x-
        p.val ((P:ℝ)*x)/(2*Real.pi*L))+(Shell.realLift (axis ω r 0 G) x-y)) := by
    field_simp [hπ.ne']
    ring
  rw [hAlg,abs_mul,abs_of_pos hπ]
  exact (mul_le_mul_of_nonneg_left hSum hπ.le).trans_eq (by ring)

def shiftPhaseFee (C : ℝ) (P Q t E ε : ℝ) (d : ℕ) (p : Phase) : ℝ :=
  let U := testInverseConstant^2*shiftSourceConstant p
  let V := shiftDampConstant*shiftSourceConstant p
  let η := P*E+(120*U+1/2)*(P/Q)
  4*Real.pi*(Q*E+1960*U*(Shell.K 2 C r*t)+V*Real.sqrt (4*(2*Real.pi*(d:ℝ)*η+4*ε)))+4*ε

theorem shiftPhaseFee_nonneg {ω C : ℝ} (reg : Shell.Regime ω 2 1 C r) {P Q t E ε : ℝ}
    (_hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 ≤ t) (hE : 0 ≤ E) (hε : 0 ≤ ε) (d : ℕ) (p : Phase) :
    0 ≤ shiftPhaseFee C P Q t E ε d p := by
  unfold shiftPhaseFee shiftDampConstant Sharp.peakFactor
  positivity [shiftSourceConstant_nonneg p,spacingConstant_pos.le,Sharp.decayFactor_pos.le,(Shell.K_pos 2 reg.positive r).le]

set_option maxHeartbeats 550000 in
theorem shift_phase_coeff_match {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    (reg : Shell.Regime ω 2 1 C r) {S d s : ℕ} (hS : 0 < S) (hSQ : S ≤ h.Q j)
    (hSF : h.P j*d ≤ S) (hs : s < h.P j) (b : ℤ) (p : Phase) (hp : degree d p)
    {G H H₀ : X} (hG : proj S G=G) (hH : proj S H=H) (hH₀ : proj S H₀=H₀)
    {t : ℝ} (hMass : ‖G‖+‖H‖ ≤ t) (hFit : t ≤ Shell.small 2 C r)
    {ε E : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) (hE : 0 ≤ E)
    (hL : (h.Q j:ℝ)/2 ≤ (shiftCarrier (h.P j) (shiftTarget (h.P j) (h.Q j) b) s:ℝ))
    (hL' : (shiftCarrier (h.P j) (shiftTarget (h.P j) (h.Q j) b) s:ℝ) ≤ 2*(h.Q j:ℝ))
    (hErr : err ω (h.P j:ℤ) ≤ (h.Q j:ℝ)⁻¹) :
    let P := h.P j
    let Q := h.Q j
    let J := shiftTarget P Q b
    let L := shiftCarrier P J s
    let ampl := shiftAmplitude P J s
    Jet.unpack r H=shiftedPhaseForce ω P (P-s) s L p →
    Jet.unpack r H₀=Jet.delta ω (phaseDisplacement P L p) →
    (∀ x : ℝ, Int.fract x ∈ Icc ε (1-ε) → |Shell.realLift (axis ω r 0 G) x-shiftAffine ampl x| ≤ E) →
    ∀ n : ℤ, ‖unitCoeff (phaseExp p) (n-b)‖-shiftPhaseFee C P Q t E ε d p ≤
      ‖carrier L (axis ω r 0 (G+H)) ((Q:ℤ)+n*(P:ℤ))‖ := by
  dsimp only
  intro hHF hH₀F hBg n
  let P := h.P j
  let Q : ℝ := h.Q j
  let J := shiftTarget P (h.Q j) b
  let L := shiftCarrier P J s
  let ampl := shiftAmplitude P J s
  let inv := testInverseConstant*Q
  let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
  let η := (P:ℝ)*(E+120*inv^2*M)+(P:ℝ)/(4*(L:ℝ))
  let gap := M*(2*Real.pi*(d:ℝ)*η+4*ε)
  have hP : 0 < P := SparsePairs.den_pos hw _
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hL₀ : 0 < (L:ℝ) := (half_pos hQ).trans_le hL
  have hM : 0 ≤ M := by unfold M; positivity [p.cost_nonneg]
  have ht : 0 ≤ t := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hMass
  have hη : 0 ≤ η := by unfold η; positivity
  have hGap : 0 ≤ gap := by unfold gap; positivity
  have hStrip : size (2/S) (Jet.unpack r H) ≤ M := by
    rw [hHF]
    exact shiftSource_strip_cost hP (Nat.sub_pos_of_lt hs) (Nat.sub_le _ _) hS hSF hQ hL hErr s p hp
  have hStrip₀ : size (2/S) (Jet.unpack r H₀) ≤ M := by
    have hErr' : err ω (P:ℤ) ≤ (Q/2)⁻¹ := by
      rw [show (Q/2)⁻¹=2*Q⁻¹ by field_simp]
      linarith only [hErr,inv_nonneg.mpr hQ.le]
    rw [hH₀F]
    exact phase_force_strip_cost hP hS hSF (half_pos hQ) hL hErr' p hp
  have hSFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r := hMass.trans hFit
  have hErr' := shift_phase_residual h j reg hS hSQ hs b p hp hG hH hH₀ hSFit hε hε' hE hM hL
    hStrip hStrip₀ hHF hH₀F hBg
  have hSQ' : (S:ℝ) ≤ 2*Q := (Nat.cast_le.mpr hSQ).trans (by linarith [hQ.le])
  obtain ⟨_,hc⟩ := test_prefix_cost h j S hS hSQ'
  have hK : 0 ≤ Shell.K 2 C r := (Shell.K_pos 2 reg.positive r).le
  have hInt := shift_integrated_match h j reg hS hSQ hG hH hH₀ hSFit hc hStrip hStrip₀
    (mul_le_mul_of_nonneg_left hMass hK) hGap hErr'
  let f := Shell.realLift (axis ω r 0 (G+H))
  let errPhase := 2*Real.pi*(L:ℝ)*(E+(1960*inv^2*M*(Shell.K 2 C r*t)+shiftDampConstant*Q^2*Real.sqrt (4*M*gap)))
  have hPhase (x : ℝ) (hx : Int.fract x ∈ Icc ε (1-ε)) :
      |2*Real.pi*(L:ℝ)*(f x-shiftAffine ampl x)-p.val ((P:ℝ)*x)| ≤ errPhase :=
    shift_phase_difference reg hw hP hS hL₀ p hp hH₀ hH₀F hInt (hBg x hx)
  have hFfit : ‖G+H‖ ≤ Shell.small 2 C r := (norm_add_le _ _).trans hSFit
  have hAxis := History.Loud.full_axis h.data reg hFfit
  have hCont : Continuous f := continuous_id.add (Complex.continuous_re.comp (hAxis.mem.continuous_eval le_rfl))
  have hErrPos : 0 ≤ errPhase := by
    unfold errPhase shiftDampConstant Sharp.peakFactor
    positivity [Sharp.decayFactor_pos.le,spacingConstant_pos.le]
  have hPay := shift_good_phase_coefficient hP hε hε' hErrPos b n p hCont
    (ζ:=waveR (-(shiftTurns P J s:ℝ)/2)) (waveR_norm _) (fun x _ => shift_affine_phase hL₀.ne' x) hPhase
  change ‖unitCoeff (phaseExp p) (n-b)‖-shiftPhaseFee C P Q t E ε d p ≤
    ‖carrier L (axis ω r 0 (G+H)) ((h.Q j:ℤ)+n*(P:ℤ))‖
  rw [axis_carrier_coeff h.data reg hFfit]
  refine (sub_le_sub_left ?_ _).trans hPay
  have h := shift_error_envelope hQ hL hL' (Nat.cast_nonneg P) ht hE hε.le p d hK
  simpa only [errPhase,shiftPhaseFee,add_assoc] using add_le_add h (le_refl (4*ε))

end KAM.Supplement
