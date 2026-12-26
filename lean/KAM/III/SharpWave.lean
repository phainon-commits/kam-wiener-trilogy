import KAM.III.SharpPolar
import KAM.II.ColumnWeighted

/-! Coefficient damping from the actual complex lift at width one over 128 L. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def ceiling := 2*Real.exp (4*Real.pi)

theorem ceiling_pos : 0 < ceiling := mul_pos (by norm_num) (Real.exp_pos _)

theorem carrier_sup (hu : Solution ω ρ F u) (hr : RealSeq u)
    (hl : 0 < L) (hρ : 2*ρ ≤ 1/L) :
    SupBound ρ (Real.exp (4*Real.pi)) (carrier (L:ℤ) u) := by
  intro z hz
  rw [eval_carrier hu.mem _ hz.le]
  have hh : |(Newton.lift u z).im| ≤ 2/L :=
    (Shell.real_height hu hr hz).trans
      ((by linarith : 2*|z.im| ≤ 1/L).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  refine (wave_norm hh _).trans_eq ?_
  rw [weight,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  congr 1
  field_simp
  norm_num

theorem carrier_mass (hu : Solution ω ρ F u) (hr : RealSeq u)
    (h₀ : 0 < ρ) (hl : 0 < L) (hρ : 2*ρ ≤ 1/L) (i : ℤ) :
    mass ρ (carrier (L:ℤ) u) i ≤ ceiling := by
  have hd := parseval h₀ (mem_carrier hu.mem h₀.le (L:ℤ)) (carrier_sup hu hr hl hρ)
  have hh := (hd.1.le_tsum i (fun _ _ => sq_nonneg _)).trans hd.2
  exact le_of_sq_le_sq (hh.trans (by unfold ceiling; nlinarith [sq_nonneg (Real.exp (4*Real.pi))]))
    ceiling_pos.le

theorem wide_height (L : ℕ) : 2*wide L ≤ 1/L := by
  unfold wide
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem actual_wave (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hl : 0 < L) (i : ℤ) :
    mass (wide L) (carrier (L:ℤ) (axis ω r 0 f)) i ≤ ceiling := by
  have hu := shrink_solution (finite_prefix reg hw h.data.out hl hf he).1
    (show wide L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact carrier_mass hu (Jet.unpack_real _ _).2 (by unfold wide; positivity) hl (wide_height L) i

end KAM.III.Sharp
