import KAM.Supplement.WideWitnessPhysics
import KAM.Supplement.ShiftScore

/-! Real affine columns at a fixed rotation and a general Diophantine constant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Recovery KAM.II.Transfer
open KAM.III KAM.III.Profile Filter Finset
open Wiener (X proj)
open scoped Topology ComplexConjugate

theorem wide_retained_real_column_lower {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) {N : ℕ} (reg : Shell.Regime ω 2 h.γ C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hg : ‖G‖ ≤ Shell.small 2 C r)
    (hGp : proj i.L G=G) (S : Finset ℤ) {error : ℝ}
    (he : 0 ≤ error) (witness : ℤ → ℂ)
    (hband : ∀ n ∈ S, (h.Q j:ℤ)+n*(h.P j:ℤ) ∈ centralRows i.L)
    (hcoeff : ∀ n ∈ S, ‖witness n‖-error ≤
      ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖)
    (hθ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1) :
    let u := CF.pair hw (h.index j+1)
    let Q := (h.Q j:ℝ)
    let δ := 8*(|clusterTheta u-golden|/(1-golden))
    let J := (wideTestInverseConstant h.H)*Q
    Q^2*(i.L:ℝ)^(-r)*(1-δ)*
      ((∑ n ∈ S, w n*‖witness n‖)-Profile.mass*error) ≤
        4*Real.pi^2*(‖Hidden.v ω r 0 G i‖+
          1962*Shell.conversion 0*J^2*Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*
            size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) := by
  let u := CF.pair hw (h.index j+1)
  let Q := (h.Q j:ℝ)
  let δ := 8*(|clusterTheta u-golden|/(1-golden))
  let k (n : ℤ) := (h.Q j:ℤ)+n*(h.P j:ℤ)
  let F := carrier (i.L:ℤ) (axis ω r 0 G)
  let J := (wideTestInverseConstant h.H)*Q
  let A := 4*Real.pi^2
  have hQ := u.Qpos
  have hP := u.qpos
  have hA : 0 < A := by unfold A; positivity
  have hδ : 0 ≤ 1-δ := sub_nonneg.mpr hθ
  have hk₀ (n) (hn : n ∈ S) : k n ≠ 0 := by
    have H := hband n hn
    change k n ∈ centralRows i.L at H
    intro hzero
    rw [KAM.II.central_mem i.pos,hzero,Int.cast_zero,zero_sub,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)] at H
    linarith [(show 0 < (i.L:ℝ) from Nat.cast_pos.mpr i.pos)]
  have hInj : Set.InjOn k (↑S : Set ℤ) := by
    intro v hv w hw he
    unfold k at he
    have H := add_left_cancel he
    exact (mul_left_inj' (show (h.P j:ℤ) ≠ 0 by exact_mod_cast hP.ne')).mp H
  have hrow (n) (hn : n ∈ S) :
      Q^2*(1-δ)*(w n*‖F (k n)‖) ≤ A*portion ω 0 i.L F (k n) := by
    have hL := label_inverse_lower hw u (i:=k n) (by unfold k; rfl) (hk₀ n hn)
    change Q^2*w n*(1-δ) ≤ A*((chord ω (k n))⁻¹)^2 at hL
    have hp := mul_le_mul_of_nonneg_right hL (norm_nonneg (F (k n)))
    rw [portion,if_pos (hband n hn),Wiener.weight,Real.rpow_zero,one_mul,flat_norm]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hp
  have hs : (∑ n ∈ S, portion ω 0 i.L F (k n)) ≤ ∑' n, portion ω 0 i.L F n := by
    rw [← Finset.sum_image hInj]
    exact (summable_portion ω 0 i.L F).sum_le_tsum _ (fun n _ => by
      unfold portion; split <;> positivity [Wiener.weight_pos 0 n])
  have hf : (∑ n ∈ S, w n*‖F (k n)‖) ≥ (∑ n ∈ S, w n*‖witness n‖)-Profile.mass*error := by
    have HH := Finset.sum_le_sum (s:=S) (fun n hn =>
      mul_le_mul_of_nonneg_left (hcoeff n hn) (weight_nonneg n))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at HH
    have hm := mul_le_mul_of_nonneg_right (weight_summable.sum_le_tsum S
      (fun n _ => weight_nonneg n)) he
    change (∑ n ∈ S,w n*‖witness n‖)-(∑ n ∈ S,w n)*error ≤ ∑ n ∈ S,w n*‖F (k n)‖ at HH
    change (∑ n ∈ S,w n)*error ≤ Profile.mass*error at hm
    linarith only [HH,hm]
  have hS := Finset.sum_le_sum (s:=S) hrow
  simp only [← Finset.mul_sum] at hS
  have hlarge := (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ Q^2*(1-δ))).trans
    (hS.trans (mul_le_mul_of_nonneg_left hs hA.le))
  have hlarge' := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg
    (Nat.cast_nonneg (α:=ℝ) i.L) (-r))
  obtain ⟨hc,_⟩ := wide_test_prefix_cost h j i.L i.pos hLQ
  have hdiag := column_diagonal (N:=N) h.data reg i.pos hg hGp hc i.unit
  have hportion := sum_portion (N:=N) h.data i.pos F
  rw [sub_zero] at hportion
  have hD := (abs_le.mp hdiag).1
  have hMain : (i.L:ℝ)^(-r)*(∑' n, portion ω 0 i.L F n) ≤
      ‖Hidden.v ω r 0 G i‖+
      1962*Shell.conversion 0*J^2*Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*
            size ((1/32:ℝ)/i.L) (D (axis ω r 0 G)) := by
    rw [hportion]
    simp only [Real.rpow_zero,mul_one,sub_zero] at hD
    change -_ ≤ ‖Hidden.v ω r 0 G i‖-rho ω r N*centralValue ω r 0 N i.L F at hD
    linarith only [hD]
  have hB := mul_le_mul_of_nonneg_left hMain hA.le
  change Q^2*(i.L:ℝ)^(-r)*(1-δ)*_ ≤ A*_
  nlinarith only [hlarge',hB]

theorem wide_retained_column_score {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) {N : ℕ} (reg : Shell.Regime ω 2 h.γ C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hg : ‖G‖ ≤ Shell.small 2 C r)
    (hGp : proj i.L G=G) (p : Phase) (b : ℤ) {H : ℕ} (hH : 0 < H)
    {η e₁ e₂ : ℝ} (hη : 0 ≤ η) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hband : ∀ n ∈ Icc (-(H:ℤ)) (H:ℤ), (h.Q j:ℤ)+n*(h.P j:ℤ) ∈ centralRows i.L)
    (hcoeff : ∀ n ∈ Icc (-(H:ℤ)) (H:ℤ), ‖unitCoeff (phaseExp p) (n-b)‖-η ≤
      ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖)
    (hθ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1)
    (hRatio : (h.Q j:ℝ)^(2-r)*(1-e₁) ≤
      (h.Q j:ℝ)^2*(i.L:ℝ)^(-r)*(1-8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))))
    (hError : 4*Real.pi^2*(1962*Shell.conversion 0*((wideTestInverseConstant h.H)*(h.Q j:ℝ))^2*
        Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) ≤
      (h.Q j:ℝ)^(2-r)*e₂) :
    (h.Q j:ℝ)^(2-r)*(B b p-(4/(H:ℝ)+12*η+12*e₁+e₂)) ≤
      4*Real.pi^2*‖Hidden.v ω r 0 G i‖ := by
  let Q : ℝ := h.Q j
  let L : ℝ := i.L
  let R := Q^(2-r)
  let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let S := Icc (-(H:ℤ)) (H:ℤ)
  let c (n : ℤ) := unitCoeff (phaseExp p) (n-b)
  let E := 4/(H:ℝ)+12*η
  have hQ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hR : 0 < R := Real.rpow_pos_of_pos hQ _
  have hA : 0 ≤ Q^2*L^(-r)*(1-δ) := by
    have hδ : 0 ≤ 1-δ := sub_nonneg.mpr hθ
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hS : B b p-E ≤ (∑ n ∈ S,w n*‖c n‖)-Profile.mass*η := by
    have H₁ := retained_profile_score p b hH
    have H₂ := mul_le_mul_of_nonneg_right mass_lt.le hη
    unfold E
    linarith only [H₁,H₂]
  by_cases hh : B b p-E ≤ 0
  · have H : B b p-(E+12*e₁+e₂) ≤ 0 := by linarith only [hh,he₁,he₂]
    exact (mul_nonpos_of_nonneg_of_nonpos hR.le H).trans (by positivity)
  have hcol := wide_retained_real_column_lower h j reg i hLQ G hg hGp S hη c hband hcoeff hθ
  have hLow := (mul_le_mul_of_nonneg_right hRatio (le_of_not_ge hh)).trans
    ((mul_le_mul_of_nonneg_left hS hA).trans hcol)
  have hPay : B b p-(E+12*e₁) ≤ (1-e₁)*(B b p-E) := by
    have H := mul_le_mul_of_nonneg_right
      (show B b p-E ≤ 12 by linarith only [(B_le_mass b p).trans mass_lt.le,hE]) he₁
    nlinarith only [H]
  have hLow' := (mul_le_mul_of_nonneg_left hPay hR.le).trans (by
    simpa only [mul_assoc] using hLow)
  unfold R E at hLow'
  nlinarith only [hLow',hError]

theorem wide_shift_pair_of_score {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ)
    {N : ℕ} (reg : Shell.Regime ω 2 h.γ C r)
    (_ht : 0 < t) (ht' : t ≤ Shell.small 2 C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hG : ‖G‖ ≤ t) (hproj : proj N G=G)
    {S eCol eTest target : ℝ}
    (hScore : (h.Q j:ℝ)^(2-r)*(S-eCol) ≤ 4*Real.pi^2*‖Hidden.v ω r 0 G i‖)
    (hError : 4*Real.pi^2*(wideRealizationConstant h.H)*(h.Q j:ℝ)^4*(i.L:ℝ)^(1-2*r)*(t-‖G‖) ≤
      (h.Q j:ℝ)^(2-r)*eTest)
    (hTarget : t*target ≤ (t-‖G‖)*(S-eCol-eTest)) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=G ∧ proj N g=G ∧
      2*t*(h.Q j:ℝ)^(2-r)*target ≤ 4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨f,g,hf,hg,hfproj,hgproj,hpair⟩ := wide_shift_physical_pair h j reg ht' i hLQ G hG hproj
  let Q : ℝ := h.Q j
  let R : ℝ := Q^(2-r)
  let A : ℝ := (wideRealizationConstant h.H)*Q^4*(i.L:ℝ)^(1-2*r)*(t-‖G‖)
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

def wide_shiftSlopeConstant (H C : ℝ) : ℝ :=
  4*Real.pi^2*1962*Shell.conversion 0*(wideTestInverseConstant H)^2*Real.exp (4*Real.pi)*
    2^r*Shell.K 2 C r

def wide_shiftTestConstant (H : ℝ) : ℝ := 4*Real.pi^2*(wideRealizationConstant H)*2^(2*r-1)

theorem wide_shiftSlopeConstant_nonneg {ω γ H C : ℝ} (reg : Shell.Regime ω 2 γ C r) :
    0 ≤ wide_shiftSlopeConstant H C := by
  unfold wide_shiftSlopeConstant
  positivity [(Shell.K_pos 2 reg.positive r).le,(Shell.conversion_pos (p:=0) le_rfl).le]

theorem wide_shiftTestConstant_nonneg (H : ℝ) : 0 ≤ wide_shiftTestConstant H := by
  unfold wide_shiftTestConstant
  positivity [wideRealizationConstant_nonneg H]

theorem wide_shift_score_physical {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ)
    {N H : ℕ} (reg : Shell.Regime ω 2 h.γ C r) (i : Hidden N)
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
      wide_shiftSlopeConstant h.H C*t+wide_shiftTestConstant h.H*(h.Q j:ℝ)^(3-r)+12*κ)) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=G ∧ proj N g=G ∧
      2*(t*(h.Q j:ℝ)^(2-r)/(4*Real.pi^2))*target ≤
        ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let Q : ℝ := h.Q j
  let L : ℝ := i.L
  let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let e₁ := 63*ξ+δ
  let e₂ := wide_shiftSlopeConstant h.H C*t
  let eTest := wide_shiftTestConstant h.H*Q^(3-r)
  let eCol := 4/(H:ℝ)+12*η+12*e₁+e₂
  have hQ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hL₀ : 0 < L := Nat.cast_pos.mpr i.pos
  have hFit := hG.trans htS
  have hLP : proj i.L G=G := by simpa only [hGP] using proj_embed i.high.le G
  have hδ := (wide_realization_theta_error h j).1
  have he₁ : 0 ≤ e₁ := add_nonneg (mul_nonneg (by norm_num) hξ) hδ
  have he₂ : 0 ≤ e₂ := mul_nonneg (wide_shiftSlopeConstant_nonneg (H:=h.H) reg) ht.le
  have heTest : 0 ≤ eTest := mul_nonneg (wide_shiftTestConstant_nonneg h.H) (Real.rpow_nonneg hQ.le _)
  have heCol : 0 ≤ eCol := by unfold eCol; positivity
  have hSlope : size ((1/32:ℝ)/i.L) (D (axis ω r 0 G)) ≤ Shell.K 2 C r*t :=
    (finite_prefix reg hw le_rfl i.pos hFit hLP).2.trans
      (mul_le_mul_of_nonneg_left hG (Shell.K_pos 2 reg.positive r).le)
  have hInv (a : ℝ) (ha : a ≤ 0) : L^a ≤ 2^(-a)*Q^a := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hQ) hL ha).trans_eq ?_
    rw [Real.div_rpow hQ.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_comm]
  have hSlope' : 4*Real.pi^2*(1962*Shell.conversion 0*((wideTestInverseConstant h.H)*Q)^2*
      Real.exp (4*Real.pi)*L^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) ≤ Q^(2-r)*e₂ := by
    let A := 4*Real.pi^2*1962*Shell.conversion 0*((wideTestInverseConstant h.H)*Q)^2*Real.exp (4*Real.pi)
    have hA : 0 ≤ A := by unfold A; positivity [(Shell.conversion_pos (p:=0) le_rfl).le]
    have hi := hInv (-r) (by norm_num [r])
    rw [neg_neg] at hi
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul hi hSlope (size_nonneg _ _) (by positivity)) hA
    calc
      _ = A*(L^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) := by unfold A; ring
      _ ≤ A*(2^r*Q^(-r)*(Shell.K 2 C r*t)) := hh
      _ = _ := by
        unfold A e₂ wide_shiftSlopeConstant
        rw [show Q^(2-r)=Q^2*Q^(-r) by rw [← Real.rpow_two Q,← Real.rpow_add hQ,sub_eq_add_neg]]
        ring
  have hColumn := wide_retained_column_score h j reg i hLQ G hFit hLP p b hH hη he₁ he₂
    (retained_rows_central i.pos hBand) hCoeff hδ₁
    (shift_carrier_relative_power hQ hL₀ hξ hξ₁ hScale hδ hδ₁) hSlope'
  have hTest : 4*Real.pi^2*(wideRealizationConstant h.H)*Q^4*L^(1-2*r)*(t-‖G‖) ≤ Q^(2-r)*eTest := by
    have hi := hInv (1-2*r) (by norm_num [r])
    rw [show -(1-2*r)=2*r-1 by ring] at hi
    let A := 4*Real.pi^2*(wideRealizationConstant h.H)*Q^4
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul hi ((sub_le_self _ (norm_nonneg G)).trans ht₁) (sub_nonneg.mpr hG) (by positivity))
      (show 0 ≤ A by unfold A; positivity [wideRealizationConstant_nonneg h.H])
    calc
      _ = A*(L^(1-2*r)*(t-‖G‖)) := by unfold A; ring
      _ ≤ A*(2^(2*r-1)*Q^(1-2*r)*1) := hh
      _ = _ := by
        have hExp : Q^4*Q^(1-2*r)=Q^(2-r)*Q^(3-r) := by
          rw [← Real.rpow_natCast Q 4,← Real.rpow_add hQ,← Real.rpow_add hQ]
          congr 1
          push_cast
          ring
        unfold A eTest wide_shiftTestConstant
        linear_combination (4*Real.pi^2*(wideRealizationConstant h.H)*2^(2*r-1))*hExp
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
  obtain ⟨f,g,hf,hg,hfp,hgp,hh⟩ := wide_shift_pair_of_score h j reg ht htS i hLQ G hG hGP
    hColumn hTest hPaid
  refine ⟨f,g,hf,hg,hfp,hgp,?_⟩
  have hh' := (div_le_iff₀ (show 0 < 4*Real.pi^2 by positivity)).mpr
    (by simpa only [mul_comm] using hh : 2*t*Q^(2-r)*target ≤
      ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖*(4*Real.pi^2))
  calc
    _ = (2*t*Q^(2-r)*target)/(4*Real.pi^2) := by ring
    _ ≤ _ := hh'

end KAM.Supplement
