import KAM.III.PairQuietOffTail

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Slow Filter Topology
open Wiener (X proj)

theorem jet_apply (n : ℕ) (f : Seq) (i : ℤ) : jet n f i=(mode i)^n*f i := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    change mode i*jet n f i=_
    rw [ih,pow_succ]
    ring

theorem jet_inverseEquation (d : ℕ) (b : Bool) (ω : ℝ) (f : Seq) :
    inverseEquation b ω (jet d f)=jet d (inverseEquation b ω f) := by
  funext i
  cases b
  · simp only [inverseEquation,Bool.false_eq_true,if_false,Lattice.edge_mul,jet_apply]
    ring
  · simp only [inverseEquation,if_true,Pi.sub_apply,translate,jet_apply]
    ring

def offJetCost (d : ℕ) : ℝ :=
  let B := Flow.forcingCost quietMovement Flow.drive
  let C := 1+2*Flow.edgeCost quietMovement Flow.drive
  (16*(2*Real.pi)*Real.sqrt bucketEnergy)*
    ((65536:ℝ)^d*B+2*(65536:ℝ)^(d+1)*B/(2*Real.pi))+(32768:ℝ)^d*C

theorem Realization.quiet_off_field {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ, QuietLink ω t K L f ξ ∧
        ∀ d ≤ 4, let Z := Flow.current ω (Relative.prefixLift ω f K) ξ
          let a := Lattice.drop (blocks j).U.curr (jet d Z)
          Mem (flowWidth L/2) a ∧ size (flowWidth L/2) a ≤
            offJetCost d*((blocks j).U.curr:ℝ)*(High.H p)^d*High.gamma p ‖f‖ := by
  have hG := blocks_P_tendsto.eventually (high_cut_guard (A:=1) (c:=1/65536) (by norm_num))
  have hJ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.289)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (2:ℝ))
  have hU := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [h.quiet_field_jets reg,hG,hJ,hU] with j hA hG hJ hU
  intro hq
  dsimp only
  intro L hKL hl f hf hft hs
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let U := (b.U.curr:ℝ)
  let Γ := High.gamma p ‖f‖
  let K := ⌊High.H p⌋₊
  let ρ := flowWidth L/2
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hUp : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hU₁ : 1 ≤ U := Nat.one_le_cast.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
  have hH' : High.H p ≤ 2*U :=
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.49999:ℝ)≤1/2)).trans b.half_scale
  have hU₂ : U ≤ p^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hUp.le hp'.le).mpr b.P_ge_square
  have hΓ : 0 ≤ Γ := Flow.gamma_nn hp' (norm_nonneg f)
  have hK : 0 < K := (High.natural_split hp).1
  have hL : 0 < L := hK.trans_le hKL
  have hρ : 0 < ρ := half_pos (flowWidth_pos hL)
  have hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^(1:ℝ) ≤ weight ρ i := by
    apply hG
    have hEq : ρ=(1/65536:ℝ)/(L:ℝ) := by
      unfold ρ flowWidth Relative.narrow
      push_cast
      ring
    rw [hEq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
  let a := CF.pair hw (uIndex j)
  have haU : a.q=b.U.curr := (h.U j).symm
  have haP : a.Q=b.P.curr := (h.P j).symm
  have hu2 : (a.q:ℝ) ≤ (a.Q:ℝ)/2 := by
    rw [haU,haP]
    have hU' : (2:ℝ) ≤ p^(1/2:ℝ) := hU
    have hx := mul_le_mul_of_nonneg_right hU' (Real.rpow_nonneg hp'.le (1/2:ℝ))
    rw [← Real.rpow_add hp',show ((1/2:ℝ)+(1/2))=1 by norm_num,Real.rpow_one] at hx
    change U ≤ p/2
    linarith only [hx,hU₂]
  have hJ2 : (⌊p^(0.711:ℝ)⌋₊:ℝ) ≤ (a.Q:ℝ)/2 := by
    rw [haP]
    have hj : (2:ℝ) ≤ p^(0.289:ℝ) := hJ
    have hx := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hp'.le 0.711)
    rw [← Real.rpow_add hp',show ((0.289:ℝ)+0.711)=1 by norm_num,Real.rpow_one] at hx
    change (⌊p^(0.711:ℝ)⌋₊:ℝ) ≤ p/2
    exact (Nat.floor_le (by positivity)).trans (by linarith only [hx])
  obtain ⟨ξ,hξ,_,hZ,hS⟩ := hA hq hKL hl hf hft hs
  refine ⟨ξ,hξ,?_⟩
  intro d hd
  let Z := Flow.current ω (Relative.prefixLift ω f K) ξ
  let S := Flow.source ω (Relative.prefixLift ω f K) ξ
  let A := 65536^d*Flow.forcingCost quietMovement Flow.drive*(High.H p)^d*Γ
  let B := 65536^(d+1)*Flow.forcingCost quietMovement Flow.drive*(High.H p)^(d+1)*Γ
  let X := 32768^d*(1+2*Flow.edgeCost quietMovement Flow.drive)*p*(High.H p)^d*Γ
  have hr : ρ+ρ=flowWidth L := by unfold ρ; ring
  have h (i : ℕ) (hi : i ≤ 5) :
      Energy ρ (jet i S) (65536^i*Flow.forcingCost quietMovement Flow.drive*(High.H p)^i*Γ) :=
    energy_open hρ (fun _ _ hr' => ((hS i hi).1.restrict
      (hr'.le.trans (show ρ ≤ flowWidth L by linarith only [hr,hρ]))).1)
      (fun z hz => (hS i hi).2 z (hz.le.trans (by linarith only [hr,hρ])))
  have hf₀ : Energy ρ (jet d S) A := h d (by omega)
  have hf₁ : Energy ρ (D (jet d S)) B := h (d+1) (by omega)
  have hf' : Mem (ρ+ρ) (jet d Z) := by rw [hr]; exact (hZ d (by omega)).1
  have hx' : size (ρ+ρ) (jet d Z) ≤ X := by rw [hr]; exact (hZ d (by omega)).2
  have hEq : inverseEquation true ω (jet d Z)=jet d S := by rw [jet_inverseEquation]; rfl
  have hInv := off_inverse_with_tail hw a hp hJ2 hu2 hg hf₀ hf₁ hf' hx' true hEq
  rw [haU,Real.rpow_neg hp'.le,Real.rpow_one] at hInv
  refine ⟨hInv.1,hInv.2.trans ?_⟩
  have hFast : B ≤ 2*U*((65536:ℝ)^(d+1)*Flow.forcingCost quietMovement Flow.drive*(High.H p)^d*Γ) := by
    let hF := Flow.forcingCost quietMovement Flow.drive
    have hf' : 0 ≤ hF := by unfold hF Flow.forcingCost; have := Flow.drive_pos; have := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le; positivity
    unfold B
    rw [pow_succ (High.H p)]
    have he := mul_le_mul_of_nonneg_left hH' (show 0 ≤ (65536:ℝ)^(d+1)*hF*(High.H p)^d*Γ by positivity)
    change (65536:ℝ)^(d+1)*hF*((High.H p)^d*High.H p)*Γ ≤ _
    change _ ≤ 2*U*((65536:ℝ)^(d+1)*hF*(High.H p)^d*Γ)
    linarith only [he]
  have hX' : p⁻¹*X ≤ U*((32768:ℝ)^d*(1+2*Flow.edgeCost quietMovement Flow.drive)*(High.H p)^d*Γ) := by
    have hE := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
    have hpp : p⁻¹*p=1 := inv_mul_cancel₀ hp'.ne'
    unfold X
    calc
      _ = (p⁻¹*p)*((32768:ℝ)^d*(1+2*Flow.edgeCost quietMovement Flow.drive)*(High.H p)^d*Γ) := by ring
      _ ≤ _ := by rw [hpp]; exact mul_le_mul_of_nonneg_right hU₁ (by positivity)
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hFast (by positivity))) (by positivity)) hX').trans_eq
  unfold offJetCost A U
  ring

end KAM.III.History
