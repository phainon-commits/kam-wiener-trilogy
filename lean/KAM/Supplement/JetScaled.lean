import KAM.Supplement.JetIntegrate

/-! Physical columns on strip widths divided by their own frequency. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetWidth : ℝ := 1/64

theorem jet_scaled_displacement {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) {a α β J B : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α ≤ jetWidth)
    (hc : SingleCost ω (((α-β)/4)/((n+1:ℕ):ℝ)) J)
    (hu : Mem (α/((n+1:ℕ):ℝ)) (axis ω r 0 (jetPrefix G n a)))
    (huB : size (α/((n+1:ℕ):ℝ)) (axis ω r 0 (jetPrefix G n a)) ≤ B) :
    let q := ((n+1:ℕ):ℝ)
    let F := Jet.unpack r (jetStep G n)
    let C₁ := Real.exp (4*Real.pi) * (4960/((α-β)/4)+120)
    let Y := Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n)) - flat ω F
    (Mem (β/q) Y ∧ size (β/q) Y ≤ C₁*J^2*jetMass G (n+1)*q*B) ∧
      (Mem (β/q) (D Y) ∧ size (β/q) (D Y) ≤
        (C₁/((α-β)/4))*J^2*jetMass G (n+1)*q^2*B) := by
  let q := ((n+1:ℕ):ℝ)
  let d := (α-β)/4
  let σ := d/q
  let ρ := α/q-σ
  let R := ρ-σ-σ
  let f := jetPrefix G n a
  let u := axis ω r 0 f
  let H := jetStep G n
  let F := Jet.unpack r H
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
  have hR : β/q ≤ R := le_trans (le_of_eq he.symm) (sub_le_self _ hs.le)
  have hf : ‖f‖ ≤ Shell.small τ C r := (jetPrefix_norm G n ha).trans hG
  have hY := jet_column_difference reg hw (Nat.succ_pos n) hf
    (jetPrefix_proj G n a) (jetStep_proj G n) hs hρ hρ' hc
  have hDu : size ρ (D u) ≤ σ⁻¹*B :=
    (hu.derivative hs).2.trans (mul_le_mul_of_nonneg_left huB (inv_nonneg.mpr hs.le))
  have hU : size ρ u ≤ B := ((hu.restrict (sub_le_self _ hs.le)).2).trans huB
  have hYB : size R (Jet.unpack 0 (column ω r 0 f H) - flat ω F) ≤
      (Real.exp (4*Real.pi)*(4960/d+120))*J^2*jetMass G (n+1)*q*B := by
    refine hY.2.trans ?_
    change J^2*size (2/q) F*(4960*size ρ (D u)+120*q*size ρ u) ≤ _
    rw [show size (2/q) F = Real.exp (4*Real.pi)*jetMass G (n+1) from jetStep_source G n]
    have hM : 0 ≤ J^2 * (Real.exp (4*Real.pi)*jetMass G (n+1)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (jetMass_nonneg _ _))
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hDu (by norm_num))
      (mul_le_mul_of_nonneg_left hU (by positivity))) hM).trans_eq ?_
    dsimp [σ]
    rw [inv_div]
    ring
  have hD := hY.1.derivative hs
  change Mem (R-σ) (D (Jet.unpack 0 (column ω r 0 f H) - flat ω F)) ∧
    size (R-σ) (D (Jet.unpack 0 (column ω r 0 f H) - flat ω F)) ≤
      σ⁻¹ * size R (Jet.unpack 0 (column ω r 0 f H) - flat ω F) at hD
  rw [he] at hD
  refine ⟨⟨(hY.1.restrict hR).1,(hY.1.restrict hR).2.trans hYB⟩, hD.1, ?_⟩
  refine hD.2.trans ((mul_le_mul_of_nonneg_left hYB (inv_nonneg.mpr hs.le)).trans_eq ?_)
  change (d/q)⁻¹*((Real.exp (4*Real.pi)*(4960/d+120))*J^2*jetMass G (n+1)*q*B) =
    (Real.exp (4*Real.pi)*(4960/d+120)/d)*J^2*jetMass G (n+1)*q^2*B
  rw [inv_div]
  ring

end KAM.Supplement
