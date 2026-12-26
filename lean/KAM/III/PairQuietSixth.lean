import KAM.III.PairQuietLatticeScale

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Slow Filter Topology
open Wiener (X proj)

def zFiveCost := (32768:ℝ)^5*(1+2*Flow.edgeCost quietMovement Flow.drive)
def sFiveCost := (65536:ℝ)^5*Flow.forcingCost quietMovement Flow.drive
def zSixCost := (2+Real.sqrt (40*Real.pi^4))*sFiveCost + (4+65536)*zFiveCost

theorem quiet_cost_positive : 0 < zFiveCost ∧ 0 < sFiveCost := by
  have := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
  have := Flow.drive_pos
  unfold zFiveCost sFiveCost Flow.forcingCost
  constructor <;> positivity

theorem Realization.quiet_sixth_current {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ, QuietLink ω t K L f ξ ∧
      ∀ x : ℝ, let z := Flow.current ω (Relative.prefixLift ω f K) ξ
        ‖eval (Lattice.keep (blocks j).U.curr (jet 6 z)) x‖ ≤
          zSixCost*((blocks j).U.curr:ℝ)*p*(High.H p)^5*High.gamma p ‖f‖ := by
  have hG := blocks_P_tendsto.eventually (high_cut_guard (A:=4) (c:=1/65536) (by norm_num))
  have hJ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.289)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (max 2 (2*Real.pi)))
  filter_upwards [h.quiet_field_jets reg,hG,hJ] with j hA hG hJ
  intro hq
  dsimp only
  intro L hKL hl f hf hft hs
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let Γ := High.gamma p ‖f‖
  let K := ⌊High.H p⌋₊
  let ρ := flowWidth L/2
  let A := sFiveCost*(High.H p)^5*Γ
  let B := zFiveCost*(High.H p)^5*Γ
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hU₁ : 1 ≤ (U:ℝ) := Nat.one_le_cast.mpr hU
  have hΓ : 0 ≤ Γ := Flow.gamma_nn hp' (norm_nonneg f)
  have hK : 0 < K := (High.natural_split hp).1
  have hL : 0 < L := hK.trans_le hKL
  have hρ : 0 < ρ := half_pos (flowWidth_pos hL)
  have hW : flowWidth L = ρ+ρ := by unfold ρ; ring
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
  obtain ⟨hC₀,hC₁⟩ := quiet_cost_positive
  have hAn : 0 ≤ A := by unfold A; positivity
  have hBn : 0 ≤ B := by unfold B; positivity
  have hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^(4:ℝ) ≤ weight ρ i := by
    apply hG
    rw [show ρ=(1/65536:ℝ)/(L:ℝ) from by unfold ρ flowWidth Relative.narrow; push_cast; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
  let u := CF.pair hw (uIndex j)
  have hu : u.q=U := (h.U j).symm
  have hPn : u.Q=(blocks j).P.curr := (h.P j).symm
  have hP : (u.Q:ℝ)=p := by rw [hPn]
  have hU' : p^(1/2:ℝ) ≤ 2*(u.q:ℝ) := by rw [hu]; exact (blocks j).half_scale
  obtain ⟨hRows,hAngles,hRowSum⟩ := phase_rows_arithmetic u hp hP hU' hJ
  obtain ⟨ξ,hξ,_,hZ,hS⟩ := hA hq hKL hl hf hft hs
  refine ⟨ξ,hξ,?_⟩
  intro x
  let z := Flow.current ω (Relative.prefixLift ω f K) ξ
  let s := Flow.source ω (Relative.prefixLift ω f K) ξ
  let v := jet 5 z
  let f₅ := jet 5 s
  have hv₅ : Mem (flowWidth L) v := (hZ 5 (by norm_num)).1
  have hv₅' : size (flowWidth L) v ≤ p*B := ((hZ 5 (by norm_num)).2).trans_eq (by unfold B zFiveCost; ring)
  have hs₅ : Mem (flowWidth L) f₅ := (hS 5 (by norm_num)).1
  have hs₅' : ∀ w ∈ tube (flowWidth L), ‖eval f₅ w‖ ≤ A := (hS 5 (by norm_num)).2
  have hs₀ : f₅ 0=0 := by unfold f₅; rw [jet_apply]; simp [mode]
  have he : inverseEquation true ω v=f₅ := by rw [jet_inverseEquation]; rfl
  have hfE : Energy ρ f₅ A := energy_open hρ
    (fun _ _ ha => (hs₅.restrict (ha.le.trans (by linarith only [hW,hρ]))).1)
    (fun z hz => hs₅' z (hz.le.trans (by linarith only [hW,hρ])))
  have hE : Energy 0 f₅ A := ⟨hfE.1,fun S =>
    (Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ (mass_nonneg _ _ _)
      (mul_le_mul_of_nonneg_right (weight_mono hρ.le _) (norm_nonneg _)) 2)).trans (hfE.2 S)⟩
  have hv_d := hv₅.derivative hρ
  rw [hW,add_sub_cancel_right,← hW] at hv_d
  have hTd : size 0 ((latticeTail u.q ⌊p^(0.711:ℝ)⌋₊).indicator (D v)) ≤ 65536*B := by
    refine (size_lattice_tail hp u.q hg hv_d.1 (hv_d.2.trans
      (mul_le_mul_of_nonneg_left hv₅' (inv_nonneg.mpr hρ.le)))).trans ?_
    have hρ' : ρ⁻¹=65536*(L:ℝ) := by unfold ρ flowWidth Relative.narrow; push_cast; field_simp; norm_num
    rw [hρ']
    have hLp : (L:ℝ) ≤ p := hl.trans (by
      unfold High.M
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.71:ℝ) ≤ 1))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp (by norm_num : (0:ℝ) ≤ 65536))
      (mul_nonneg hp'.le hBn)
    have hh : p^(-(4:ℝ))*p*p ≤ 1 := by
      rw [show p^(-(4:ℝ))*p*p=p^(-(4:ℝ))*p^(1:ℝ)*p^(1:ℝ) by simp,
        ← Real.rpow_add hp',← Real.rpow_add hp']
      exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
      (by nlinarith only [mul_le_of_le_one_left (show 0 ≤ 65536*B by positivity) hh])
  have hTf : size 0 ((latticeTail u.q ⌊p^(0.711:ℝ)⌋₊).indicator f₅) ≤ 2*B := by
    have hq := (hv₅.sub (hv₅.translate_bound (-ω)).1).2
    rw [(hv₅.translate_bound (-ω)).2,show v-translate (-ω) v=f₅ from he] at hq
    have hf' := (hs₅.restrict (show ρ ≤ flowWidth L by linarith only [hW,hρ])).2
    refine (size_lattice_tail hp u.q hg (hs₅.restrict (show ρ ≤ flowWidth L by linarith only [hW,hρ])).1
      (hf'.trans (hq.trans (add_le_add hv₅' hv₅')))).trans ?_
    exact (le_of_eq (by ring : p^(-(4:ℝ))*(p*B+(p*B))=p^(-(4:ℝ))*p*(2*B))).trans
      (quiet_tail_unit hp (by positivity))
  have hf₀ := (hs₅.restrict (show 0 ≤ flowWidth L from (flowWidth_pos hL).le)).1
  have hv₀ := (hv_d.1.restrict hρ.le).1
  have hGain := lattice_gain_derivative hw u true he hE hf₀ hv₀ hs₀
    (fun x => hs₅' x (by simpa [tube] using (flowWidth_pos hL).le)) hTf hTd hRows hAngles x
  have htail : Real.sqrt ((Real.pi^2*(⌊p^(0.711:ℝ)⌋₊/u.q:ℕ))^2*
      ((2*(⌊p^(0.711:ℝ)⌋₊/u.q)+1:ℕ):ℝ)*(2*A^2)) ≤
      Real.sqrt (40*Real.pi^4)*p*A := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hRowSum (by positivity))).trans_eq ?_
    rw [show 20*Real.pi^4*p^2*(2*A^2)=(40*Real.pi^4)*(p^2*A^2) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg p),Real.sqrt_sq hp'.le,Real.sqrt_sq hAn]
    ring
  rw [hu] at htail
  rw [hu,show (u.Q:ℝ)=p from hP,norm_mul,norm_inv,norm_natCast] at hGain
  have hi : (U:ℝ)⁻¹*(65536*B) ≤ 65536*B := by
    apply mul_le_of_le_one_left
    · exact mul_nonneg (by norm_num) hBn
    · exact inv_le_one_of_one_le₀ hU₁
  have h' : (U:ℝ)⁻¹*‖eval (Lattice.keep U (D v)) x‖ ≤
      zSixCost*p*(High.H p)^5*Γ := by
    refine (hGain.trans (add_le_add (add_le_add le_rfl hi) htail)).trans ?_
    have hBn' := le_mul_of_one_le_left (show 0 ≤ 65536*B by positivity) hp
    unfold zSixCost A B at *
    linarith only [hBn']
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hU)] at h'
  exact h'.trans_eq (by ring)

end KAM.III.History
