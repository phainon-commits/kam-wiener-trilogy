import KAM.III.CellHigh
import KAM.III.CentralTruncate

/-! Combining the projected high bound with the original lift and the low carrier range. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

open Wiener (X proj)
open Filter
variable {hw : Irrational ω} {d : SparsePairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}


def lowConstant := 1536+90*unitSlope*Bands.D 2
def totalConstant (B : ℝ) := lowConstant+(B+2)+Central.truncConstant

theorem low_pos : 0 < lowConstant := by
  have h₁ := Bands.D_pos 2
  have h₂ : 0 ≤ unitSlope := norm_nonneg _
  unfold lowConstant
  positivity

theorem total_pos {B : ℝ} (hB : 0 < B) : 0 < totalConstant B :=
  add_pos (add_pos low_pos (by positivity)) Central.trunc_pos

theorem uniform {R B : ℝ} (ht : Admissible C t) (s : Stage d C t j K ⌊High.M (d.P (j+1))⌋₊)
    (b : Threshold (d.P (j+1))) (hprep : Prepared (d.P (j+1)) R)
    (hnear : NearAt d C R j) (hB : 0 < B) (hwnd : LowEstimate B)
    (hL : d.P (j+1) ≤ L) (hmax : (L:ℝ) ≤ lStar (d.P (j+1)))
    (ha : ‖a‖ ≤ t) (hf : proj L a = a) :
    centralMass (d.P (j+1)) L (carrier (L:ℤ) (axis ω r 0 a)) ≤
      1+totalConstant B*(1+(L:ℝ)/kStar (d.P (j+1)))*(d.P (j+1):ℝ)^(-c₀) := by
  let p := d.P (j+1)
  have hp := hprep.toLarge
  have hq := size_below d (j+1) hp hmax
  have hres : 0 ≤ Positive.residualScale p := Real.rpow_nonneg hp.pos.le _
  have hm := base_margin hp L
  have hm₀ := hres.trans hm
  have h₁ := s.force_small ha
  have h₂ := ha.trans s.one
  change _ ≤ 1+totalConstant B*(1+(L:ℝ)/kStar p)*Positive.residualScale p
  rw [mul_assoc (totalConstant B)]
  change _ ≤ 1+totalConstant B*margin p L
  rcases le_total (L:ℝ) ((p:ℝ)^(1.505-b₀)) with hl|hl
  · refine (low_central d s.reg (j+1) hL hq hl h₁ h₂ hf).trans ?_
    have hc : lowConstant ≤ totalConstant B := by unfold totalConstant; linarith [Central.trunc_pos]
    exact add_le_add le_rfl (mul_le_mul hc hm hres (total_pos hB).le)
  have hc := Central.truncate d s.reg (j+1) hL hq hmax h₁ h₂ hf
  let N := ⌊High.M p⌋₊
  have h₃ := high_truncated ht s b hprep hnear hwnd hl hmax ((Wiener.proj_norm N a).trans ha)
    (Wiener.proj_idem N a)
  have h₄ := (hp.raise (by norm_num [c₀] : (-(0.0365:ℝ)) ≤ -c₀)).trans hm
  refine hc.trans ((add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ Central.trunc_pos.le)).trans ?_)
  rw [mul_assoc (B+2)]
  change 1+(B+2)*margin p L+Central.truncConstant*margin p L ≤ _
  unfold totalConstant
  linarith only [mul_nonneg low_pos.le hm₀]

end KAM.III.Cells
