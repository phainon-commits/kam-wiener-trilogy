import KAM.Supplement.JetAlgebra
import KAM.II.LiftJacobi

/-! The two columns at a genuine physical prefix and at zero, on
any common inner strip. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

structure JetColumnData (ω ρ L : ℝ) (u F b : Seq) : Prop where
  slopePair : Pair ρ 2 (size ρ (D u)) (Newton.slope u) (Newton.slope 0)
  reciprocalPair : Pair ρ 2 (16 * size ρ (D u)) b unit
  reciprocalZero : (1:ℝ)/2 ≤ ‖b 0‖
  reciprocalInverse : conv (jacobi ω u) b = unit
  sourcePair : SupPair ρ (size (2/L) F) (L * size (2/L) F * size ρ u)
    (compose F u) F

theorem jet_axis_zero (hw : Irrational ω) (r : ℝ) :
    axis ω r 0 (0:X) = 0 := by
  rw [axis,Shell.actual_zero hw,map_zero]

theorem jet_column_data {ω τ γ C r ρ : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) (hρ : 0 < ρ) (hr : ρ ≤ (1/32:ℝ)/L) :
    ∃ b : Seq, JetColumnData ω ρ L (axis ω r 0 f) (Jet.unpack r H) b ∧
      Jet.unpack 0 (column ω r 0 f H) =
        JacobiResponse ω (axis ω r 0 f) b (compose (Jet.unpack r H) (axis ω r 0 f)) := by
  let u := axis ω r 0 f
  let F := Jet.unpack r H
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have h₂ : 2*ρ ≤ 1/(L:ℝ) := by
    have h := (le_div_iff₀ hL0).mp hr
    exact (le_div_iff₀ hL0).mpr (by nlinarith only [h])
  have hsol := (finite_prefix reg hw le_rfl hL hf hp).1
  have hu := shrink_solution hsol hr
  have hf0 : ‖(0:X)‖ ≤ Shell.small τ C r := by
    rw [norm_zero]
    exact (Shell.small_pos τ reg.positive r).le
  have hsol0 := shrink_solution (finite_prefix reg hw le_rfl hL hf0 (map_zero _)).1 hr
  obtain ⟨b,hb,hb₂,hInv,hb₀,_⟩ :=
    slope_reciprocal_small ω (hρ.le.trans hr) hsol.deriv hsol.small
  have hbRes := hb.restrict hr
  have hb64 : Mem ((1/64:ℝ)/L) b :=
    (hb.restrict (div_le_div_of_nonneg_right (by norm_num) hL0.le)).1
  have hId := column_jacobi reg hw le_rfl hL hf hp hH hb64 hInv hb₀
  have hSource := source_pair hu hsol0 (Jet.unpack_real _ _).2 (Jet.unpack_real _ _).2
    hρ h₂ hL0 (force_of_proj r hH)
  rw [jet_axis_zero hw r, compose_zero hρ.le ((force_of_proj r hH).1 ρ), sub_zero] at hSource
  have hSlope0 : Newton.slope (0:Seq) = unit := by
    rw [Newton.slope,show D 0 = 0 from map_zero (Coeff.diagonal mode),add_zero]
  have hSlope : Pair ρ 2 (size ρ (D u)) (Newton.slope u) (Newton.slope 0) := by
    rw [hSlope0]
    refine ⟨mem_slope hu.deriv,unit_mem _,slope_size hu.deriv hu.small,?_,?_⟩
    · rw [unit_size]; norm_num
    · rw [Newton.slope,add_sub_cancel_left]
  have hRecip := (hSlope.jacobi ω hρ.le).reciprocal hρ.le hbRes.1 (unit_mem _)
    (hbRes.2.trans hb₂) (by rw [unit_size]; norm_num)
    hInv (by rw [flat_jacobi,unit,unit_conv])
  simpa only [u,F] using
    (show ∃ b : Seq, JetColumnData ω ρ L u F b ∧
        Jet.unpack 0 (column ω r 0 f H) = JacobiResponse ω u b (compose F u) from
      ⟨b,⟨hSlope,by simpa only [← mul_assoc,show (4:ℝ)*4=16 by norm_num] using hRecip,
        hb₀,hInv,hSource⟩,hId⟩)

theorem jet_column_difference {ω τ γ C r ρ σ J : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) (hσ : 0 < σ) (hρ : 2*σ < ρ) (hρ' : ρ ≤ (1/32:ℝ)/L)
    (hc : SingleCost ω σ J) :
    let u := axis ω r 0 f
    let F := Jet.unpack r H
    let Y := Jet.unpack 0 (column ω r 0 f H) - flat ω F
    Mem (ρ-σ-σ) Y ∧ size (ρ-σ-σ) Y ≤
      J^2 * size (2/L) F * (4960 * size ρ (D u) + 120*(L:ℝ)*size ρ u) := by
  have hρ0 : 0 < ρ := by linarith
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hρ1 : ρ ≤ 1 := hρ'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨b,data,hId⟩ := jet_column_data reg hw hL hf hp hH hρ0 hρ'
  have hh := response_pair data.slopePair data.reciprocalPair data.reciprocalZero
    (by rw [unit_at_zero,norm_one]; norm_num) data.sourcePair
    reg.dio reg.tau reg.gamma hσ hρ hρ1 hc
  rw [flat_response,← hId] at hh
  dsimp only
  refine ⟨(hh.left.sub hh.right).1,hh.gap.trans_eq ?_⟩
  ring

end KAM.Supplement
