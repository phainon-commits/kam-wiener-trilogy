import KAM.Supplement.ShiftPair
import KAM.III.ProfileRealizationCarrier
import KAM.III.ProfileRetainedColumnScore
import KAM.III.ProfileShiftCoefficients

/-! Phase matching on a good interval and conversion to a real physical pair. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Wiener (X proj)

theorem shift_good_phase_coefficient {P Q : ℕ} (hP : 0 < P)
    {L : ℤ} {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) (hη : 0 ≤ η)
    (b j : ℤ) (p : Phase) {f f₀ : ℝ → ℝ} (hf : Continuous f)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hbase : ∀ x : ℝ, Int.fract x ∈ Set.Icc ε (1-ε) →
      wave L (f₀ x) = ζ*wave ((Q:ℤ)+b*(P:ℤ)) x)
    (hphase : ∀ x : ℝ, Int.fract x ∈ Set.Icc ε (1-ε) →
      |2*Real.pi*(L:ℝ)*(f x-f₀ x)-p.val ((P:ℝ)*x)| ≤ η) :
    ‖unitCoeff (phaseExp p) (j-b)‖-(η+4*ε) ≤
      ‖unitCoeff (fun x : ℝ => wave L (f x)) ((Q:ℤ)+j*(P:ℤ))‖ := by
  let F (x : ℝ) := wave L (f x)
  have hF : Continuous F := (wave_continuous L).comp hf
  apply coefficient_from_good_phase hP (D:=1) (by decide) hε hε' hη b j p hζ F hF
    (fun x => wave_real _ _)
  intro x hx
  simp only [Nat.cast_one, one_mul] at hx
  let t := 2*Real.pi*(L:ℝ)*(f x-f₀ x)
  let e := p.val ((P:ℝ)*x)
  have he : F x = wave L (f₀ x)*Complex.exp ((t:ℂ)*Complex.I) := by
    unfold F wave mode t
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hi : shiftedIdeal P Q b p ζ x = wave L (f₀ x)*Complex.exp ((e:ℂ)*Complex.I) := by
    unfold shiftedIdeal phaseExp e
    rw [hbase x hx]
  rw [he,hi,← mul_sub,norm_mul,wave_real,one_mul]
  exact (radians_lipschitz t e).trans (hphase x hx)

theorem shift_carrier_relative_power {Q L x δ : ℝ} (hQ : 0 < Q) (hL₀ : 0 < L)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hL : L ≤ Q*(1+x))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Q^(2-r)*(1-(63*x+δ)) ≤ Q^2*L^(-r)*(1-δ) := by
  have hQL : Q ≤ max Q L := le_max_left _ _
  have hUL : max Q L ≤ Q*(1+x) := max_le (by nlinarith [mul_nonneg hQ.le hx]) hL
  have hbase := carrier_relative_power hQ hQL hx hx₁ hUL hδ hδ₁
  have hpow := Real.rpow_le_rpow_of_nonpos hL₀ (le_max_right Q L) (by norm_num [r] : -r ≤ 0)
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (sq_nonneg Q)) (sub_nonneg.mpr hδ₁))

theorem shift_pair_of_score {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {N : ℕ} (reg : Shell.Regime ω 2 1 C r)
    (_ht : 0 < t) (ht' : t ≤ Shell.small 2 C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hG : ‖G‖ ≤ t) (hproj : proj N G=G)
    {S eCol eTest target : ℝ}
    (hScore : (h.Q j:ℝ)^(2-r)*(S-eCol) ≤ 4*Real.pi^2*‖Hidden.v ω r 0 G i‖)
    (hError : 4*Real.pi^2*realizationConstant*(h.Q j:ℝ)^4*(i.L:ℝ)^(1-2*r)*(t-‖G‖) ≤
      (h.Q j:ℝ)^(2-r)*eTest)
    (hTarget : t*target ≤ (t-‖G‖)*(S-eCol-eTest)) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=G ∧ proj N g=G ∧
      2*t*(h.Q j:ℝ)^(2-r)*target ≤ 4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨f,g,hf,hg,hfproj,hgproj,hpair⟩ := shift_physical_pair h j reg ht' i hLQ G hG hproj
  let Q : ℝ := h.Q j
  let R : ℝ := Q^(2-r)
  let A : ℝ := realizationConstant*Q^4*(i.L:ℝ)^(1-2*r)*(t-‖G‖)
  let K : ℝ := 4*Real.pi^2
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hR : 0 ≤ R := Real.rpow_nonneg hQ _
  have hK : 0 ≤ K := by unfold K; positivity
  have hbudget : 0 ≤ t-‖G‖ := sub_nonneg.mpr hG
  change R*(S-eCol) ≤ K*‖Hidden.v ω r 0 G i‖ at hScore
  have hError' : K*A ≤ R*eTest := by
    simpa only [K,A,R,Q,mul_assoc] using hError
  have hcol : R*(S-eCol-eTest) ≤ K*(‖Hidden.v ω r 0 G i‖-A) := by
    nlinarith only [hScore,hError']
  have h₁ := mul_le_mul_of_nonneg_left hTarget (mul_nonneg (by norm_num : 0≤(2:ℝ)) hR)
  have h₂ := mul_le_mul_of_nonneg_left hcol (mul_nonneg (by norm_num : 0≤(2:ℝ)) hbudget)
  have h₃ := mul_le_mul_of_nonneg_left hpair hK
  refine ⟨f,g,hf,hg,hfproj,hgproj,?_⟩
  change 2*t*R*target ≤ K*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖
  change K*(2*((t-‖G‖)*(‖Hidden.v ω r 0 G i‖-A))) ≤ _ at h₃
  nlinarith only [h₁,h₂,h₃]

def shiftSlopeConstant (C : ℝ) : ℝ :=
  4*Real.pi^2*1962*Shell.conversion 0*testInverseConstant^2*Real.exp (4*Real.pi)*
    2^r*Shell.K 2 C r

def shiftTestConstant : ℝ := 4*Real.pi^2*realizationConstant*2^(2*r-1)

theorem shiftSlopeConstant_nonneg {ω C : ℝ} (reg : Shell.Regime ω 2 1 C r) :
    0 ≤ shiftSlopeConstant C := by
  unfold shiftSlopeConstant
  positivity [(Shell.K_pos 2 reg.positive r).le,(Shell.conversion_pos (p:=0) le_rfl).le]

theorem shiftTestConstant_nonneg : 0 ≤ shiftTestConstant := by
  unfold shiftTestConstant
  positivity [realizationConstant_nonneg]

/-- A finite phase match yields an exact common observation on the original ball. -/
theorem shift_score_physical {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {N H : ℕ} (reg : Shell.Regime ω 2 1 C r) (i : Hidden N)
    (hL : (h.Q j:ℝ)/2 ≤ i.L) (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ))
    (ht : 0 < t) (ht₁ : t ≤ 1) (htS : t ≤ Shell.small 2 C r)
    (G : X) (hG : ‖G‖ ≤ t) (hGP : proj N G=G) (p : Phase) (b : ℤ) (hH : 0 < H)
    {η ξ κ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1)
    (hScale : (i.L:ℝ) ≤ (h.Q j:ℝ)*(1+ξ))
    (hBand : (H:ℝ)*(h.P j:ℝ)+|(i.L:ℝ)-(h.Q j:ℝ)| ≤ (i.L:ℝ)/2)
    (hCost : ‖G‖/t ≤ κ)
    (hCoeff : ∀ n ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), ‖unitCoeff (phaseExp p) (n-b)‖-η ≤
      ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖)
    (hδ₁ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1)
    {target : ℝ}
    (hTarget : target ≤ B b p-(4/(H:ℝ)+12*η+12*(63*ξ+
      8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)))+
      shiftSlopeConstant C*t+shiftTestConstant*(h.Q j:ℝ)^(3-r)+12*κ)) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=G ∧ proj N g=G ∧
      2*(t*(h.Q j:ℝ)^(2-r)/(4*Real.pi^2))*target ≤
        ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let Q : ℝ := h.Q j
  let L : ℝ := i.L
  let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let e₁ := 63*ξ+δ
  let e₂ := shiftSlopeConstant C*t
  let eTest := shiftTestConstant*Q^(3-r)
  let eCol := 4/(H:ℝ)+12*η+12*e₁+e₂
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hL₀ : 0 < L := Nat.cast_pos.mpr i.pos
  have hFit := hG.trans htS
  have hLP : proj i.L G=G := by simpa only [hGP] using proj_embed i.high.le G
  have hδ := (realization_theta_error h j).1
  have he₁ : 0 ≤ e₁ := add_nonneg (mul_nonneg (by norm_num) hξ) hδ
  have he₂ : 0 ≤ e₂ := mul_nonneg (shiftSlopeConstant_nonneg reg) ht.le
  have heTest : 0 ≤ eTest := mul_nonneg shiftTestConstant_nonneg (Real.rpow_nonneg hQ.le _)
  have heCol : 0 ≤ eCol := by unfold eCol; positivity
  have hSlope : size ((1/32:ℝ)/i.L) (D (axis ω r 0 G)) ≤ Shell.K 2 C r*t :=
    (finite_prefix reg hw le_rfl i.pos hFit hLP).2.trans
      (mul_le_mul_of_nonneg_left hG (Shell.K_pos 2 reg.positive r).le)
  have hInv (a : ℝ) (ha : a ≤ 0) : L^a ≤ 2^(-a)*Q^a := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hQ) hL ha).trans_eq ?_
    rw [Real.div_rpow hQ.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_comm]
  have hSlope' : 4*Real.pi^2*(1962*Shell.conversion 0*(testInverseConstant*Q)^2*
      Real.exp (4*Real.pi)*L^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) ≤ Q^(2-r)*e₂ := by
    let A := 4*Real.pi^2*1962*Shell.conversion 0*(testInverseConstant*Q)^2*Real.exp (4*Real.pi)
    have hA : 0 ≤ A := by unfold A; positivity [(Shell.conversion_pos (p:=0) le_rfl).le]
    have hi := hInv (-r) (by norm_num [r])
    rw [neg_neg] at hi
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul hi hSlope (size_nonneg _ _) (by positivity)) hA
    calc
      _ = A*(L^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) := by unfold A; ring
      _ ≤ A*(2^r*Q^(-r)*(Shell.K 2 C r*t)) := hh
      _ = _ := by
        unfold A e₂ shiftSlopeConstant
        rw [show Q^(2-r)=Q^2*Q^(-r) by rw [← Real.rpow_two Q,← Real.rpow_add hQ,sub_eq_add_neg]]
        ring
  have hColumn := retained_column_score h j reg i hLQ G hFit hLP p b hH hη he₁ he₂
    (retained_rows_central i.pos hBand) hCoeff hδ₁
    (shift_carrier_relative_power hQ hL₀ hξ hξ₁ hScale hδ hδ₁) hSlope'
  have hTest : 4*Real.pi^2*realizationConstant*Q^4*L^(1-2*r)*(t-‖G‖) ≤ Q^(2-r)*eTest := by
    have hi := hInv (1-2*r) (by norm_num [r])
    rw [show -(1-2*r)=2*r-1 by ring] at hi
    let A := 4*Real.pi^2*realizationConstant*Q^4
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul hi ((sub_le_self _ (norm_nonneg G)).trans ht₁) (sub_nonneg.mpr hG) (by positivity))
      (show 0 ≤ A by unfold A; positivity [realizationConstant_nonneg])
    calc
      _ = A*(L^(1-2*r)*(t-‖G‖)) := by unfold A; ring
      _ ≤ A*(2^(2*r-1)*Q^(1-2*r)*1) := hh
      _ = _ := by
        have hExp : Q^4*Q^(1-2*r)=Q^(2-r)*Q^(3-r) := by
          rw [← Real.rpow_natCast Q 4,← Real.rpow_add hQ,← Real.rpow_add hQ]
          congr 1
          push_cast
          ring
        unfold A eTest shiftTestConstant
        linear_combination (4*Real.pi^2*realizationConstant*2^(2*r-1))*hExp
  have hκ : 0 ≤ κ := (div_nonneg (norm_nonneg G) ht.le).trans hCost
  have hPrice := price_realization_score (p:=0) (ε:=κ)
    (div_nonneg (norm_nonneg G) ht.le) ((div_le_one₀ ht).mpr hG)
    (by simpa only [zero_add] using hCost) (B_nonneg b p)
    ((B_le_mass b p).trans mass_lt.le) hκ (add_nonneg heCol heTest)
    (show B b p-(eCol+eTest) ≤ B b p-eCol-eTest by linarith)
  have hSmall : target ≤ (1-‖G‖/t)*(B b p-eCol-eTest) := by
    have hh : target ≤ B b p-(eCol+eTest+12*κ) := by
      simpa only [eCol,e₁,e₂,eTest,Q,δ,add_assoc] using hTarget
    linarith only [hPrice,hh]
  have hPaid : t*target ≤ (t-‖G‖)*(B b p-eCol-eTest) := by
    have hh := mul_le_mul_of_nonneg_left hSmall ht.le
    have hPaidEq : t*(1-‖G‖/t)=t-‖G‖ := by field_simp
    rwa [← mul_assoc,hPaidEq] at hh
  obtain ⟨f,g,hf,hg,hfp,hgp,hh⟩ := shift_pair_of_score h j reg ht htS i hLQ G hG hGP
    hColumn hTest hPaid
  refine ⟨f,g,hf,hg,hfp,hgp,?_⟩
  have hh' := (div_le_iff₀ (show 0 < 4*Real.pi^2 by positivity)).mpr
    (by simpa only [mul_comm] using hh : 2*t*Q^(2-r)*target ≤
      ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖*(4*Real.pi^2))
  calc
    _ = (2*t*Q^(2-r)*target)/(4*Real.pi^2) := by ring
    _ ≤ _ := hh'

end KAM.Supplement
