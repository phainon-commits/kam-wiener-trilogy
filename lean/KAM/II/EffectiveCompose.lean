import KAM.II.EffectiveSeries

/-! A finite polynomial in the coefficients and a strip error bound on a finite input band. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip
open Wiener (indices)
variable {ρ : ℝ} {v F : Strip.Seq} {W : ℕ}

def term (n : ℕ) (F v : Strip.Seq) (k : ℤ) :=
  conv (spike k (F k)) (short (mode k • v) n)

def finiteCompose (W n : ℕ) (F v : Strip.Seq) :=
  ∑ k ∈ indices W, term n F v k

theorem term_mem (hp : 0 ≤ ρ) (hv : Mem ρ v) (n : ℕ) (F : Strip.Seq) (k : ℤ) :
    Mem ρ (term n F v k) :=
  ((mem_spike ρ k (F k)).product (short_mem hp (hv.scale (mode k)).1 n) hp).1

theorem finiteCompose_mem (hp : 0 ≤ ρ) (hv : Mem ρ v) (W n : ℕ) (F : Strip.Seq) :
    Mem ρ (finiteCompose W n F v) := (finite_sum _ _ (term_mem hp hv n F)).1

def expCost (W n : ℕ) := (1/2:ℝ)^n * Real.exp (4*Real.pi*W)

theorem term_error (hp : 0 ≤ ρ) (hv : Mem ρ v) (hs : size ρ v ≤ 1)
    (n : ℕ) (F : Strip.Seq) (k : ℤ) (hk : k ∈ indices W) :
    size ρ (term n F v k - compTerm F v k) ≤ mass ρ F k * expCost W n := by
  have hs' := (hv.scale (mode k)).1
  have hu := mem_spike ρ k (F k)
  have ha := short_mem hp hs' n
  have hb := (hs'.exp_bound hp).1
  rw [term,compTerm,conv_comm,conv_comm (spike k (F k)),← ha.sub_conv hb hu hp]
  refine ((ha.sub hb).1.product hu hp).2.trans ?_
  rw [size_spike,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ _)
  refine (short_error hp hs' n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [(hv.scale _).2,norm_mode]
  have hk' : |(k:ℝ)| ≤ W := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr ((Wiener.mem_indices _ _).mp hk)
  have hh := mul_le_mul hk' hs (size_nonneg _ _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

theorem finiteCompose_error (hp : 0 ≤ ρ) (hv : Mem ρ v) (hs : size ρ v ≤ 1)
    (hF : Jet.Supported (indices W) F) (n : ℕ) :
    size ρ (finiteCompose W n F v - compose F v) ≤ size ρ F * expCost W n := by
  rw [finiteCompose,Jet.compose_sum hF,← Finset.sum_sub_distrib]
  have hm (k) := ((term_mem hp hv n F k).sub (hv.comp_term hp F k).1).1
  refine (finite_sum _ _ hm).2.trans ((Finset.sum_le_sum (term_error hp hv hs n F)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((hF.mem ρ).summable.sum_le_tsum _ (fun k _ => mass_nonneg _ _ _))
    (by unfold expCost;positivity)

end KAM.II.Effective
