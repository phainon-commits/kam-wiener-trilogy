import KAM.III.HighBand
import KAM.III.RelativeBand
import KAM.I.NewtonTube

/-! Physical high-frequency force and its first derivative on the lift strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C p t S : ℝ} {hw : Irrational ω} {f g d : X} {K L : ℕ}

theorem proj_nested (h : K ≤ L) (f : X) : proj K (proj L f) = proj K f := by
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [Wiener.proj_apply]
  split
  · rename_i hi
    rw [if_pos (hi.trans h)]
  rfl

theorem high_norm (K : ℕ) (f : X) : ‖f - proj K f‖ ≤ ‖f‖ := by
  linarith [Wiener.proj_sum K f,norm_nonneg (proj K f)]

def Away (S : ℝ) (f : X) := ∀ i, Jet.unpack r f i ≠ 0 → S ≤ |(i:ℝ)|

theorem away_sub (h : proj K f = proj K g) (hS : S ≤ (K:ℝ)+1) : Away S (f-g) := by
  have hh : proj K (f-g) = 0 := by rw [map_sub,h,sub_self]
  intro i hi
  have hl : K < i.natAbs := by
    by_contra! hb
    have hk : Jet.unpack r (proj K (f-g)) i = Jet.unpack r (f-g) i := by
      exact (Wiener.coeff_proj K (f-g) r i).trans (if_pos hb)
    rw [hh,map_zero] at hk
    exact hi hk.symm
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact hS.trans (by exact_mod_cast hl)

def forceCost := Real.exp (4*Real.pi)
def slopeCost := forceCost * (2*Real.pi)

theorem forceCost_pos : 0 < forceCost := Real.exp_pos _
theorem slopeCost_pos : 0 < slopeCost := by
  unfold slopeCost; have := forceCost_pos; positivity

theorem mode_budget {i : ℤ} (hr : 1 ≤ S) (hi : S ≤ |(i:ℝ)|) :
    1 ≤ S^(-r) * Wiener.weight r i ∧ |(i:ℝ)| ≤ S^(1-r) * Wiener.weight r i := by
  have hp := zero_lt_one.trans_le hr
  have hq := hp.trans_le hi
  rw [Wiener.weight,max_eq_right (hr.trans hi)]
  have h₁ := Real.rpow_le_rpow_of_nonpos hp hi (by norm_num [r] : -r ≤ 0)
  have h₂ := Real.rpow_le_rpow_of_nonpos hp hi (by norm_num [r] : 1-r ≤ 0)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
    rw [← Real.rpow_add hq,neg_add_cancel,Real.rpow_zero]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
    rw [← Real.rpow_add hq,sub_add_cancel,Real.rpow_one]

theorem force_bound (hL : 0 < L) (hp : proj L f = f)
    (hS : 1 ≤ S) (ha : Away S f) :
    size (2/L) (Jet.unpack r f) ≤ forceCost * S^(-r) * ‖f‖ :=
  finite_source hL hp (fun i hi => (mode_budget hS (ha i hi)).1)

theorem slope_bound (hL : 0 < L) (hp : proj L f = f)
    (hS : 1 ≤ S) (ha : Away S f) :
    Mem (2/L) (D (Jet.unpack r f)) ∧
      size (2/L) (D (Jet.unpack r f)) ≤ slopeCost * S^(1-r) * ‖f‖ := by
  have he := Jet.proj_support r L f
  rw [hp] at he
  have hm := (((force_of_proj r hp).1 (2/L+2/L)).derivative
    (by positivity : (0:ℝ) < 2/L)).1
  rw [add_sub_cancel_right] at hm
  refine ⟨hm,?_⟩
  have hu : Summable (fun i => Wiener.weight r i * ‖Jet.unpack r f i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos r) f.val
  rw [Jet.unpack_norm r,Wiener.size,← tsum_mul_left]
  apply hm.summable.tsum_le_tsum _ (hu.mul_left _)
  intro i
  rw [mass,Coeff.diagonal_apply,norm_mul,norm_mode]
  by_cases hi : Jet.unpack r f i = 0
  · simp [hi]
  have hj := (Wiener.mem_indices L i).mp (by by_contra hn; exact hi (he i hn))
  have hv : |(i:ℝ)| ≤ L := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hj
  have hw : weight (2/L) i ≤ forceCost := by
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.pi*(2/(L:ℝ)))).trans
    apply le_of_eq
    field_simp
    norm_num
  have h₀ := (mode_budget hS (ha i hi)).2
  have ht := mul_le_mul hw (mul_le_mul_of_nonneg_left h₀
    (by positivity : (0:ℝ) ≤ 2*Real.pi)) (by positivity) forceCost_pos.le
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (by unfold slopeCost; ring)

end KAM.III.Flow
