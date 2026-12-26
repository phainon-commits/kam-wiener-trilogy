import KAM.II.TransferFar
import KAM.II.TransferData

/-! Absolute estimates on the differentiated source. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

variable {n : ℕ}

def source (n : ℕ) (u : Strip.Seq) :=
  conv (Newton.slope u) (carrier (n:ℤ) u)

def sourceCost : ℝ := 1200 * Real.exp (4*Real.pi)

theorem sourceCost_pos : 0 < sourceCost := by unfold sourceCost; positivity

theorem source_tail (hr : 0 ≤ ρ) (hs : ρ < σ) (hu : Mem σ u) (hd : Mem σ (D u))
    (hreal : RealSeq u) (hn : 0 < n) (hw : ρ*n ≤ 1)
    (hm : Total ρ P M (D u)) (hc : M ≤ 1/40) (hp : 0 < P) (i : ℤ) :
    mass ρ (source n u) i ≤ sourceCost ∧
    ((n:ℝ)/10 < |(i:ℝ)-n| → mass ρ (source n u) i ≤ sourceCost * (P/n)^2) := by
  have hx := ((total_unit ρ P).add hm).mono (by linarith : 2+M ≤ 3)
  have he := Real.exp_pos (4*Real.pi)
  have hv := halo_conv hr hx (mem_carrier (hu.restrict hs.le).1 hr (n:ℤ)) he.le
    (carrier_halo hr hs hu hd hreal hn hw hm hc) i
  have hy := mass_nonneg ρ (source n u) i
  change halo n P i * mass ρ (source n u) i ≤ _ at hv
  constructor
  · exact (le_mul_of_one_le_left hy (halo_ge _ _ _)).trans
      (hv.trans (by unfold sourceCost; linarith))
  intro hi
  apply (le_mul_of_one_le_left hy (halo_tail (by positivity) hp hi)).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  unfold sourceCost
  ring

theorem source_center (hs : 0 < σ) (hu : Mem σ u) (hd : Mem σ (D u))
    (hn : 0 < n) {i : ℤ} (hi : |(i:ℝ)-n| ≤ (n:ℝ)/10) :
    ‖carrier (n:ℤ) u i‖ ≤ 2*‖source n u i‖ ∧
    ‖source n u i‖ ≤ 2*‖carrier (n:ℤ) u i‖ := by
  have he := congrArg norm (carrier_identity hs hu hd (n:ℤ) i)
  rw [norm_mul,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Int.cast_natCast,
    abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] at he
  change n * ‖source n u i‖ = _ at he
  rw [abs_le] at hi
  have hp : (0:ℝ) < n := by positivity
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ i)] at he
  have hx := norm_nonneg (carrier (n:ℤ) u i)
  have h₀ := mul_nonneg hp.le hx
  constructor <;> apply le_of_mul_le_mul_left _ hp
  · linarith [mul_le_mul_of_nonneg_right hi.1 hx]
  · linarith [mul_le_mul_of_nonneg_right hi.2 hx]

end KAM.II.Transfer
