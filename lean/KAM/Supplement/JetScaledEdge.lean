import KAM.Supplement.JetScaled

/-! The differentiated rotation difference loses only five powers of the
column frequency on the shrinking strips. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetEdgeConstant (d K γ : ℝ) : ℝ :=
  Real.exp (4*Real.pi)/d*(60*K^2+K*(1640*(2/d)*(2/d/(2*Real.pi*γ))+
    40*(2/d/(2*Real.pi*γ))))

theorem jet_scaled_edge {ω γ C : ℝ} (reg : Shell.Regime ω 2 γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small 2 C r)
    (n : ℕ) {a α β K B : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α ≤ jetWidth) (hK : 0 ≤ K)
    (hc : SingleCost ω (((α-β)/4)/((n+1:ℕ):ℝ)) (K*((n+1:ℕ):ℝ)^2))
    (hu : Mem (α/((n+1:ℕ):ℝ)) (D (edgeDifference ω (axis ω r 0 (jetPrefix G n a)))))
    (huB : size (α/((n+1:ℕ):ℝ)) (D (edgeDifference ω (axis ω r 0 (jetPrefix G n a)))) ≤ B) :
    let q := ((n+1:ℕ):ℝ)
    let F := Jet.unpack r (jetStep G n)
    let Y := edgeDifference ω (Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n))) -
      solveMinus ω F
    Mem (β/q) (D Y) ∧ size (β/q) (D Y) ≤
      jetEdgeConstant ((α-β)/4) K γ * jetMass G (n+1) * q^5 * B := by
  let q := ((n+1:ℕ):ℝ)
  let d := (α-β)/4
  let σ := d/q
  let ρ := α/q-σ
  let R := ρ-σ-σ
  let f := jetPrefix G n a
  let u := axis ω r 0 f
  let H := jetStep G n
  let F := Jet.unpack r H
  let V := D (edgeDifference ω u)
  let J := K*q^2
  let M := size (2/q) F
  let Y := edgeDifference ω (Jet.unpack 0 (column ω r 0 f H)) - solveMinus ω F
  let T := 2/d/(2*Real.pi*γ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hd : 0 < d := by dsimp [d]; linarith
  have hs : 0 < σ := div_pos hd hq
  have hρ : 2*σ < ρ := by
    dsimp [ρ,σ]
    rw [← mul_div_assoc,← sub_div]
    exact div_lt_div_of_pos_right (by dsimp [d]; linarith) hq
  have hρ' : ρ ≤ (1/32:ℝ)/q := (sub_le_self _ hs.le).trans
    (div_le_div_of_nonneg_right (hα.trans (by norm_num [jetWidth])) hq.le)
  have he : R-σ = β/q := by
    dsimp [R,ρ,σ,d]
    ring
  have hf : ‖f‖ ≤ Shell.small 2 C r := (jetPrefix_norm G n ha).trans hG
  have hu0 : u 0 = 0 := (Jet.unpack_real 0 (Shell.actual ω r 0 f)).1
  have hv := hu.restrict (sub_le_self _ hs.le)
  have hvB : size ρ V ≤ B := hv.2.trans huB
  have hY := jet_edge_column_difference reg hw (Nat.succ_pos n) hf
    (jetPrefix_proj G n a) (jetStep_proj G n) hs hρ hρ' hc hv.1
  have hs' : 0 < σ/2 := by positivity
  have hInv := jet_u_from_edge_derivative reg.gamma reg.dio hs' hu0 hu
  have hInvEq : rate 1 (σ/2)/(2*Real.pi*γ) = T*q := by
    simp only [rate,Real.rpow_one,one_div,inv_div]
    dsimp [T,σ]
    ring_nf
    rw [inv_inv]
    ring
  have hTq : 0 ≤ T*q := mul_nonneg
    (div_nonneg (div_nonneg (by norm_num) hd.le)
      (mul_nonneg (by positivity) reg.gamma.le)) hq.le
  rw [hInvEq] at hInv
  have hU' : size (α/q-σ/2) u ≤ T*q*B :=
    hInv.2.trans (mul_le_mul_of_nonneg_left huB hTq)
  have hU : size ρ u ≤ T*q*B := by
    have hh : ρ ≤ α/q-σ/2 := by dsimp [ρ]; linarith
    exact ((hInv.1.restrict hh).2).trans hU'
  have hDu : size ρ (D u) ≤ (2/d)*T*q^2*B := by
    have hD := hInv.1.derivative hs'
    rw [show α/q-σ/2-σ/2 = ρ by dsimp [ρ]; ring] at hD
    refine hD.2.trans ((mul_le_mul_of_nonneg_left hU' (inv_nonneg.mpr hs'.le)).trans_eq ?_)
    dsimp [σ]
    rw [inv_div]
    ring_nf
    rw [inv_inv]
    ring
  have hJ : 0 ≤ J := mul_nonneg hK (sq_nonneg _)
  have hM : 0 ≤ M := size_nonneg _ _
  have hYB : size R Y ≤
      Real.exp (4*Real.pi) * (60*K^2+K*(1640*(2/d)*T+40*T)) *
        jetMass G (n+1)*q^4*B := by
    have h₁ := mul_le_mul_of_nonneg_left hvB (show 0 ≤ 60*J^2*M by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hDu (by norm_num : (0:ℝ) ≤ 1640))
      (mul_le_mul_of_nonneg_left hU (show 0 ≤ 40*q by positivity))) (mul_nonneg hJ hM)
    refine (hY.2.trans (add_le_add h₁ h₂)).trans_eq ?_
    rw [show M = Real.exp (4*Real.pi)*jetMass G (n+1) from jetStep_source G n]
    dsimp [J]
    ring
  have hD := hY.1.derivative hs
  change Mem (R-σ) (D Y) ∧ size (R-σ) (D Y) ≤ σ⁻¹ * size R Y at hD
  rw [he] at hD
  refine ⟨hD.1,hD.2.trans ((mul_le_mul_of_nonneg_left hYB (inv_nonneg.mpr hs.le)).trans_eq ?_)⟩
  dsimp only [σ,jetEdgeConstant,T]
  rw [inv_div]
  ring

end KAM.Supplement
