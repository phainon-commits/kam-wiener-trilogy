import KAM.III.FlowForce
import KAM.III.FlowLarge

/-! Finite input segments with a common lower spectral bound. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C p t S : ℝ} {hw : Irrational ω} {f g d : X} {K L : ℕ}

def unitStep (S : ℝ) (f g : X) := S^(-r) * ‖f-g‖
def movement := 2 * High.costD 0
def drive := forceCost + slopeCost * movement

theorem movement_pos : 0 < movement := mul_pos (by norm_num) (High.costD_pos _)
theorem drive_pos : 0 < drive := add_pos forceCost_pos (mul_pos slopeCost_pos movement_pos)
theorem force_le_drive : forceCost ≤ drive :=
  le_add_of_nonneg_right (mul_nonneg slopeCost_pos.le movement_pos.le)

theorem step_nn (hs : 1 ≤ S) (f g : X) : 0 ≤ unitStep S f g :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) (norm_nonneg _)

theorem axis_displacement (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M (h.P j)) (hf : proj L f = f) (hg : proj L g = g)
    (ht : ‖g‖+‖f-g‖ ≤ Shell.small 2 C r) (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let v := axis ω r 0 f-axis ω r 0 g
    Mem (Slow.width L) v ∧ size (Slow.width L) v ≤
      High.costD 0*(h.P j:ℝ)^2*unitStep S f g := by
  let H := f-g
  have hH : proj L H = H := by dsimp [H]; rw [map_sub,hf,hg]
  have hn (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) :
      ‖g+y • H‖ ≤ Shell.small 2 C r := by
    refine (norm_add_le _ _).trans ((add_le_add_right ?_ _).trans ht)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_le.mpr hy).trans_eq (by norm_num))
  have he (y : ℝ) : proj L (g+y • H) = g+y • H := by rw [map_add,map_smul,hg,hH]
  let u := fun y : ℝ => axis ω r 0 (g+y • H)
  let v := fun y : ℝ => Jet.unpack 0 (column ω r 0 (g+y • H) H)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) (i : ℤ) :
      HasDerivAt (fun a => u a i) (v y i) y :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative reg hw le_rfl hl (hn y hy) (he y) hH))
  obtain ⟨b,hb,hcost,hbe⟩ := High.high_prefix h j (Nat.cast_pos.mpr hl) hm
  have hc : SingleCost ω _ _ := hcost.singleCost hw (Nat.one_le_cast.mpr hl) hb
    (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 1/128)
  have hu := strip_path (ρ := (1/64:ℝ)/L) (B := Slow.cost 8 * b^2 * unitStep S f g)
    hd (by
      intro y hy
      obtain ⟨hv,hv'⟩ := column_each reg hw le_rfl hl (hn y hy) (he y) hH hc
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (force_bound hl hH hs ha)
        (by positivity))).trans_eq ?_⟩
      unfold Slow.cost unitStep forceCost
      dsimp [H]
      ring)
  simp only [u,H,zero_smul,add_zero,one_smul,add_sub_cancel,abs_one,mul_one] at hu
  have he' : Slow.width L ≤ (1/64:ℝ)/L :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ha,h₁⟩ := hu.1.restrict he'
  exact ⟨ha,(h₁.trans hu.2).trans_eq (by rw [hbe,High.costD]; ring)⟩

end KAM.III.Flow
