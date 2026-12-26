import KAM.III.PairLoudGenuine
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Restrict a torus series to an integral curve while charging all aliases by the triangle inequality. -/
noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip KAM.III.Profile Set MeasureTheory Finset

def latticeFrequency {d : Type*} [Fintype d] (ν n : d → ℤ) : ℤ :=
  ∑ i, ν i*n i

theorem trace_wave {d : Type*} [Fintype d] (ν n : d → ℤ) (x : ℝ) :
    UnitAddTorus.mFourier n (fun i => (((ν i:ℝ)*x:ℝ):AddCircle (1:ℝ))) =
      wave (latticeFrequency ν n) x := by
  unfold latticeFrequency
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  unfold mode
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def collapse {ι : Type*} (ν : ι → ℤ) (a : ι → ℂ) (k : ℤ) : ℂ :=
  ∑' i : {i : ι // ν i=k}, a i

theorem collapse_mem {ι : Type*} {ν : ι → ℤ} {a : ι → ℂ} {W : ℤ → ℝ}
    (hW : ∀ k, 0 ≤ W k) (ha₀ : Summable fun i => ‖a i‖) (ha : Summable fun i => W (ν i)*‖a i‖) :
    Wiener.Mem W (collapse ν a) ∧
      Wiener.size W (collapse ν a) ≤ ∑' i, W (ν i)*‖a i‖ := by
  let b := fun k : ℤ => ∑' i : {i : ι // ν i=k}, W (ν i)*‖a i‖
  have hb : HasSum b (∑' i, W (ν i)*‖a i‖) := ha.hasSum.tsum_fiberwise ν
  have hle (k : ℤ) : W k*‖collapse ν a k‖ ≤ b k := by
    unfold b collapse
    have hEq : (fun i : {i : ι // ν i=k} => W (ν i)*‖a i‖) =
        fun i : {i : ι // ν i=k} => W k*‖a i‖ :=
      funext fun i => by rw [i.property]
    rw [hEq,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (ha₀.subtype (fun i => ν i=k))) (hW k)
  have hs := hb.summable.of_nonneg_of_le (fun k => mul_nonneg (hW k) (norm_nonneg _)) hle
  exact ⟨hs,(hs.tsum_le_tsum hle hb.summable).trans_eq hb.tsum_eq⟩

theorem collapse_eval {ι : Type*} {ν : ι → ℤ} {a : ι → ℂ}
    (ha : Summable fun i => ‖a i‖) (x : ℝ) :
    eval (collapse ν a) x = ∑' i, a i*wave (ν i) x := by
  have hs : Summable (fun i => ‖a i*wave (ν i) x‖) := by simpa [norm_mul,wave_real] using ha
  have hh := hs.of_norm.hasSum.tsum_fiberwise ν
  unfold eval collapse
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro k
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [i.property]

theorem collapse_wiener {d : Type*} [Fintype d] {ν : d → ℤ} {a : (d → ℤ) → ℂ} {R J : ℝ}
    (hJ : 1 ≤ J) (hR : 0 ≤ R) (hν : ∀ i, |(ν i:ℝ)| ≤ J)
    (ha : Summable fun n => (1+∑ i, |(n i:ℝ)|)^R*‖a n‖) :
    Wiener.Mem (Wiener.weight R) (collapse (latticeFrequency ν) a) ∧
      Wiener.size (Wiener.weight R) (collapse (latticeFrequency ν) a) ≤
        J^R*(∑' n, (1+∑ i, |(n i:ℝ)|)^R*‖a n‖) := by
  have hbase (n : d → ℤ) : |(latticeFrequency ν n:ℝ)| ≤ J*(∑ i, |(n i:ℝ)|) := by
    unfold latticeFrequency
    push_cast
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hν i) (abs_nonneg _)
  have hW (n : d → ℤ) :
      Wiener.weight R (latticeFrequency ν n)*‖a n‖ ≤ J^R*((1+∑ i, |(n i:ℝ)|)^R*‖a n‖) := by
    unfold Wiener.weight
    rw [← mul_assoc,← Real.mul_rpow (zero_le_one.trans hJ) (by positivity)]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (max_le ?_ ?_) hR) (norm_nonneg _)
    · have h : 0 ≤ ∑ i : d, |(n i:ℝ)| := by positivity
      nlinarith only [hJ,h,mul_nonneg (sub_nonneg.mpr hJ) h]
    · have h := hbase n
      nlinarith only [h,hJ]
  have hb := ha.mul_left (J^R)
  have hS := hb.of_nonneg_of_le
    (fun n => mul_nonneg (Wiener.weight_pos _ _).le (norm_nonneg _)) hW
  have ha₀ := ha.of_nonneg_of_le (fun n => norm_nonneg (a n)) (fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hR))
  have hc := collapse_mem (fun k => (Wiener.weight_pos R k).le) ha₀ hS
  exact ⟨hc.1,hc.2.trans ((hS.tsum_le_tsum hW hb).trans_eq tsum_mul_left)⟩

end KAM.III.History.Loud
