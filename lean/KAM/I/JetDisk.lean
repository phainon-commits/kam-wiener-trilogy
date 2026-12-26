import KAM.I.FitCauchy
import KAM.I.JetCompose

/-! The Banach Cauchy coefficients give Fourier-coordinate Horner jets
in the unweighted strip, with bounded remainders on 0 < t ≤ 1. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Jet
open Fit (diskCoeff disk_bound disk_row row_remainder)
open Wiener (L1)
open Grid Strip

def residual (F : ℂ → L1) (n : ℕ) (t : ℝ) : L1 :=
  (t^n)⁻¹ • (F t - row n (diskCoeff F) t)

theorem residual_step (F : ℂ → L1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    residual F n t = diskCoeff F n + t • residual F (n+1) t := by
  rw [residual,residual,row,row,Finset.sum_range_succ]
  have h : t * (t^(n+1))⁻¹ = (t^n)⁻¹ := by rw [pow_succ]; field_simp
  rw [smul_smul t,h,← sub_sub,smul_sub _ _ (t^n • _),inv_smul_smul₀ (by positivity),
    add_sub_cancel]

variable {F : ℂ → L1} {B : ℝ} {s : ℝ}

theorem residual_norm (hd : DiffContOnCl ℂ F (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ B) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ‖residual F n t‖ ≤ max (2*B) ((2:ℝ)^n * (B+n*B)) := by
  have hf := disk_bound (fun z hz => hb z hz.le)
  rw [residual,norm_smul,norm_inv,Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt t (1/2) with h|h
  · apply le_max_of_le_left
    rw [inv_mul_le_iff₀ (by positivity)]
    have he := row_remainder (t := 1) (u := t)
      (show |t| ≤ 1/2 by rwa [abs_of_pos ht]) hf
      (by simp only [one_smul]; exact disk_row hd (x := t) (by rw [abs_of_pos ht]; linarith) :
        Tendsto (fun j => (1:ℝ) • row j (diskCoeff F) t) atTop (𝓝 (F t))) n
    simpa [abs_of_pos ht] using he
  · apply le_max_of_le_right
    have hF := hb t (by simpa [abs_of_pos ht])
    have hr : ‖row n (diskCoeff F) t‖ ≤ n*B := by
      apply (norm_sum_le _ _).trans
      have e (i : ℕ) (_ : i ∈ Finset.range n) : ‖t^i • diskCoeff F i‖ ≤ B := by
        rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht')).trans (hf i)
      simpa using Finset.sum_le_sum e
    apply mul_le_mul _ ((norm_sub_le _ _).trans (add_le_add hF hr)) (norm_nonneg _) (by positivity)
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ ht).mpr (by linarith)) n

def read (s : ℝ) := Wiener.coeff (Wiener.weight s)

theorem read_mem (hs : 0 ≤ s) (a : L1) : Mem 0 (read s a) ∧ size 0 (read s a) ≤ ‖a‖ := by
  have h (i : ℤ) : mass 0 (read s a) i ≤ ‖a i‖ := by
    rw [mass,weight_real,one_mul]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one hs i)).trans_eq
      (Wiener.mul_norm_coeff (Wiener.weight_pos s) a i)
  have hm := Summable.of_nonneg_of_le (mass_nonneg _ _) h (Wiener.summable a)
  exact ⟨hm,(hm.tsum_le_tsum h (Wiener.summable a)).trans_eq (Wiener.norm_eq a).symm⟩

theorem disk_expansion (hs : 0 ≤ s) (hd : DiffContOnCl ℂ F (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ B) (m n : ℕ) :
    Expansion 0 n (fun t => read s (residual F m t))
      (fun i => read s (diskCoeff F (m+i))) := by
  induction n generalizing m with
  | zero =>
    refine .zero ⟨max (2*B) ((2:ℝ)^m * (B+m*B)),?_⟩
    intro t ht ht'
    exact ⟨(read_mem hs _).1,(read_mem hs _).2.trans (residual_norm hd hb m ht ht')⟩
  | succ n ih =>
    have h := ih (m+1)
    have he : (fun i => read s (diskCoeff F (m+1+i))) =
        shift (fun i => read s (diskCoeff F (m+i))) := by
      funext i
      rw [shift,show m+1+i = m+(i+1) by omega]
    rw [he] at h
    refine .step (read_mem hs (diskCoeff F m)).1 h ?_
    intro t ht _
    rw [residual_step F m ht]
    funext k
    change (diskCoeff F m k + t • residual F (m+1) t k) / (Wiener.weight s k:ℂ) =
      diskCoeff F m k / (Wiener.weight s k:ℂ) + (t:ℂ) * (residual F (m+1) t k / (Wiener.weight s k:ℂ))
    rw [Complex.real_smul,add_div,mul_div_assoc]

theorem analytic_expansion (hs : 0 ≤ s) (hd : DiffContOnCl ℂ F (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ B) (n : ℕ) :
    Expansion 0 n (fun t => read s (F t)) (fun j => read s (diskCoeff F j)) := by
  simpa [residual,row] using disk_expansion hs hd hb 0 n

end KAM.I.Jet
