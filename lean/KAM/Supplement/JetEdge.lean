import KAM.Supplement.JetColumn

/-! The one-inverse comparison for the first rotation difference. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

private theorem jet_edge_scalar (ω : ℝ) (c : ℂ) :
    edgeDifference ω (c • unit) = 0 := by
  funext i
  by_cases hi : i = 0
  · simp [hi, jet_edge_apply, symbol, wave, mode]
  · simp [jet_edge_apply, unit, spike, hi]

private theorem jet_edge_sub (ω : ℝ) (f g : Seq) :
    edgeDifference ω (f-g) = edgeDifference ω f - edgeDifference ω g := by
  funext i
  simp [jet_edge_apply, Pi.sub_apply, mul_sub]

private theorem jet_adjusted_zero {b z : Seq} (hb : b 0 ≠ 0) :
    adjusted b z 0 = 0 := by
  simp only [adjusted, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem jet_adjusted_unit {z : Seq} (hz : z 0 = 0) : adjusted unit z = z := by
  unfold adjusted
  rw [show conv unit z = z from unit_conv z, hz, neg_zero, zero_div, zero_smul, add_zero]

private theorem jet_tangential_edge {ω τ γ ρ σ : ℝ} {u b F : Seq}
    (hd : dioph ω τ γ) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hY : Mem ρ (adjusted b (solveMinus ω (conv (Newton.slope u) F))))
    (hb : b 0 ≠ 0) :
    edgeDifference ω (tangentialVelocity ω u b F) =
      adjusted b (solveMinus ω (conv (Newton.slope u) F)) := by
  let y := adjusted b (solveMinus ω (conv (Newton.slope u) F))
  let w := solvePlus ω y
  change edgeDifference ω (w - (conv (Newton.slope u) w 0) • unit) = y
  rw [jet_edge_sub, jet_edge_scalar, sub_zero]
  change translate ω w - w = y
  rw [(hY.solve_plus hσ hτ hγ hd).2.2.1]
  funext i
  by_cases hi : i = 0
  · simp [hi, Coeff.removeMean, y, jet_adjusted_zero hb]
  · change Coeff.removeMean y i = y i
    rw [Coeff.removeMean, if_neg hi]

theorem jet_edge_column_difference {ω τ γ C r ρ σ J : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) (hσ : 0 < σ) (hρ : 2*σ < ρ)
    (hρ' : ρ ≤ (1/32:ℝ)/L) (hc : SingleCost ω σ J)
    (hv : Mem ρ (D (edgeDifference ω (axis ω r 0 f)))) :
    let u := axis ω r 0 f
    let F := Jet.unpack r H
    let M := size (2/L) F
    let Y := edgeDifference ω (Jet.unpack 0 (column ω r 0 f H)) - solveMinus ω F
    Mem (ρ-σ-σ) Y ∧ size (ρ-σ-σ) Y ≤
      60*J^2*M*size ρ (D (edgeDifference ω u)) +
        J*M*(1640*size ρ (D u)+40*(L:ℝ)*size ρ u) := by
  let u := axis ω r 0 f
  let F := Jet.unpack r H
  let M := size (2/L) F
  let δ := size ρ (D u)
  let A := Newton.slope u
  let x := compose F u
  let z := solveMinus ω (conv A x)
  let Z := solveMinus ω F
  let R := ρ-σ-σ
  have hρ0 : 0 < ρ := by linarith
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hρ1 : ρ ≤ 1 := hρ'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hRS : R ≤ ρ-σ := by dsimp [R]; linarith
  have hSρ : ρ-σ ≤ ρ := by linarith
  obtain ⟨b,data,hId⟩ := jet_column_data reg hw hL hf hp hH hρ0 hρ'
  have hSlope0 : Newton.slope (0:Seq) = unit := by
    rw [Newton.slope,show D 0 = 0 from map_zero (Coeff.diagonal mode),add_zero]
  have hRaw := data.slopePair.toSup.product data.sourcePair hρ0
  have hZ : Pair (ρ-σ) (J*(2*M)) (J*(δ*M+(L:ℝ)*M*size ρ u*2)) z Z := by
    have ht := (hRaw.inverse reg.dio reg.tau reg.gamma hσ (by linarith) hρ1 hc).2
    simpa only [z,Z,A,x,δ,M,hSlope0,show ∀ g : Seq, conv unit g = g from unit_conv] using ht
  have hZ0 : Z 0 = 0 := inverse_zero true ω F
  have hAdj := (data.reciprocalPair.restrict hSρ).adjust hZ (by linarith)
    data.reciprocalZero (by rw [unit_at_zero,norm_one]; norm_num)
  rw [jet_adjusted_unit hZ0] at hAdj
  have hPair := (data.slopePair.restrict (hRS.trans hSρ)).product (hAdj.restrict hRS) hR
  rw [hSlope0,show conv unit Z = Z from unit_conv Z] at hPair
  have hJac : Mem ρ (jacobi ω u) :=
    (data.slopePair.left.product (data.slopePair.left.translate_bound ω).1 hρ0.le).1
  have hVel := tangentialVelocity_bounds reg.dio reg.tau reg.gamma hσ hρ hρ1 hc
    data.slopePair.left data.slopePair.fst data.reciprocalPair.left data.reciprocalPair.fst
    data.reciprocalZero data.reciprocalInverse hJac data.sourcePair.left data.sourcePair.fst
  have hVelEdge : edgeDifference ω (tangentialVelocity ω u b x) = adjusted b z :=
    jet_tangential_edge reg.dio reg.tau reg.gamma hσ hAdj.left
      (norm_pos_iff.mp (by linarith [data.reciprocalZero]))
  have hEdge :
      edgeDifference ω (Jet.unpack 0 (column ω r 0 f H)) =
        conv (D (edgeDifference ω u)) (translate ω (tangentialVelocity ω u b x)) +
          conv A (adjusted b z) := by
    rw [hId,hVel.2.2.2.2,jet_edge_conv hR (data.slopePair.left.restrict
      (hRS.trans hSρ)).1 hVel.1,jet_edge_slope,hVelEdge]
  have hV := hv.restrict (hRS.trans hSρ)
  have ht := hVel.1.translate_bound ω
  have hterm := hV.1.product ht.1 hR
  have hsum := (hterm.1.add (hPair.left.sub hPair.right).1)
  dsimp only
  rw [hEdge,add_sub_assoc]
  refine ⟨hsum.1,hsum.2.trans (add_le_add ?_ ?_)⟩
  · exact hterm.2.trans ((mul_le_mul hV.2 (ht.2.trans_le hVel.2.1)
      (size_nonneg _ _) (size_nonneg _ _)).trans_eq (by ring))
  · exact hPair.gap.trans_eq (by ring)

end KAM.Supplement
