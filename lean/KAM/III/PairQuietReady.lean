import KAM.III.PairQuietCellActual
import KAM.III.PairQuietScaledScore
import KAM.III.CellUniform

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Lattice Filter

theorem quiet_scale {j L : ℕ} (hp : Cells.Large (blocks j).P.curr)
    (hp₁ : 1 < ((blocks j).P.curr:ℝ))
    (hL : ((blocks j).P.curr:ℝ)^(1.505-b₀) ≤ L)
    (ht : (L:ℝ) ≤ lStar (blocks j).P.curr) :
    ∃ l, Cells.Scale (blocks j).P.curr (blocks j).U.curr L l 0 := by
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let l := Real.log L / Real.log p
  have h₁ := Real.log_pos hp₁
  have hl := (Real.rpow_pos_of_pos hp.pos _).trans_le hL
  have he : (L:ℝ) = p^l := by
    rw [Real.rpow_def_of_pos hp.pos,show Real.log p*l = Real.log L from mul_div_cancel₀ _ h₁.ne',
      Real.exp_log hl]
  have ho {x y : ℝ} (H : p^x ≤ p^y) : x ≤ y :=
    le_of_not_gt fun h => H.not_gt (Real.rpow_lt_rpow_of_exponent_lt hp₁ h)
  have h₂ : p^l ≤ p^(alpha+0.0008) := by rw [← he,Real.rpow_add hp.pos]; exact ht
  have hMesh : p^(0.5:ℝ) ≤ 2*(b.U.curr:ℝ) := by
    simpa only [show (0.5:ℝ)=1/2 by norm_num] using b.half_scale
  exact ⟨l,hp,b.U_valid.1.trans_le b.U_valid.2,(blocks_under j).le,hMesh,he,
    ho (hL.trans he.le),ho h₂,le_rfl,by norm_num⟩

theorem quiet_layer_readiness :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ p : ℝ in atTop, Cells.Large p ∧ 1 < p ∧
      Under p quietEndpointCost Cells.fee ∧ Under p R Cells.fee ∧
      ∀ {U : ℕ} {u v f g : Seq}, p^(0.5:ℝ) ≤ 2*U →
        Cells.PhysicalData U p quietEndpointCost u v f g → Cells.Layers p U R v ∧ Cells.Stack p v := by
  obtain ⟨K,hK,h⟩ := Bright.physical_layers_eventually
  let R := max 44 (29*K)
  have hr : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 44).trans (le_max_left _ _)
  have hp : 0 < Cells.fee := by norm_num [Cells.fee]
  have hu := Under.late (zero_le_one.trans quiet_endpoint_ge) hp
  have hc := Under.late (zero_le_one.trans hr) hp
  refine ⟨R,hr,?_⟩
  filter_upwards [Cells.large_late,eventually_gt_atTop (1:ℝ),hu,hc,h quietEndpointCost,
    Bright.dyadic_layers_eventually quietEndpointCost] with p hL h₁ h₂ h₃ h₄ h₅
  refine ⟨hL,h₁,h₂,h₃,?_⟩
  intro U u v f g hU d
  constructor
  · intro w hw _
    exact ⟨_,h₄ hw (by linarith) d.jets (d.fast_upper hL h₂)⟩
  · obtain ⟨m,w,hm,hw,he⟩ := h₅
    exact ⟨m,w,hm,hw,he _ d.jets.sharp⟩

end KAM.III.History
