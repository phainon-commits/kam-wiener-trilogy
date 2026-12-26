import KAM.I.StripOrthogonal

/-! The two horizontal-line estimate for a bounded analytic Fourier series. -/
noncomputable section
namespace KAM.I.Strip

open Filter Topology

def line (f : Seq) (y : ℝ) (k : ℤ) := f k * wave k (y * Complex.I)

theorem line_energy {f : Seq} {y M : ℝ} (hf : Mem |y| f)
    (hb : ∀ x : ℝ, ‖eval f (x + y * Complex.I)‖ ≤ M) (s : Finset ℤ) :
    ∑ k ∈ s, ‖line f y k‖^2 ≤ M^2 := by
  have hg (k : ℤ) (x : ℝ) :
      line f y k * wave k x = f k * wave k (x + y * Complex.I) := by
    rw [line, wave_translate]
    ring
  have ht : TendstoUniformly (fun t : Finset ℤ => poly t (line f y))
      (fun x : ℝ => eval f (x + y * Complex.I)) atTop := by
    have hs := tendstoUniformly_tsum
      (f := fun k (x : ℝ) => line f y k * wave k x) hf.summable (fun k x => by
        rw [hg]
        exact term_bound f (by simp) k)
    simp_rw [hg] at hs
    unfold poly eval
    simp_rw [hg]
    exact hs
  have hlim : Tendsto (fun ε : ℝ => (M+ε)^2) (𝓝[>] 0) (𝓝 (M^2)) := by
    have hc : Continuous (fun ε : ℝ => (M+ε)^2) := by fun_prop
    have ht' : Tendsto (fun ε : ℝ => (M+ε)^2) (𝓝[>] 0) (𝓝 ((M+0)^2)) :=
      hc.continuousWithinAt
    rw [add_zero] at ht'
    exact ht'
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t, hst, h⟩ := ((eventually_ge_atTop s).and
    (Metric.tendstoUniformly_iff.mp ht ε hε)).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _)).trans
    (poly_energy_bound t _ ?_)
  intro x
  have hx := h x
  rw [dist_comm, dist_eq_norm] at hx
  linarith [norm_sub_norm_le (poly t (line f y) x) (eval f (x + y * Complex.I)), hb x]

theorem line_norm (f : Seq) (y : ℝ) (k : ℤ) :
    ‖line f y k‖ = Real.exp (-(2 * Real.pi * k * y)) * ‖f k‖ := by
  rw [line, norm_mul, mul_comm, wave, Complex.norm_exp]
  congr 2
  simp only [mode, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_sub, add_zero]

theorem mass_line (f : Seq) (y : ℝ) (k : ℤ) :
    (mass y f k)^2 ≤ ‖line f y k‖^2 + ‖line f (-y) k‖^2 := by
  rcases le_total 0 (k:ℝ) with h|h
  · refine le_add_of_nonneg_of_le (sq_nonneg _) (le_of_eq ?_)
    rw [mass, weight, line_norm, abs_of_nonneg h, mul_neg, neg_neg, mul_right_comm]
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) (sq_nonneg _)
    rw [mass, weight, line_norm, abs_of_nonpos h, mul_neg, mul_right_comm]

theorem parseval_open {ρ M : ℝ} {f : Seq} (hρ : 0 < ρ)
    (hf : ∀ r : ℝ, 0 ≤ r → r < ρ → Mem r f)
    (hb : ∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) :
    Summable (fun k => (mass ρ f k)^2) ∧ (∑' k, (mass ρ f k)^2) ≤ 2 * M^2 := by
  have he (y : ℝ) (hy : |y| < ρ) (s : Finset ℤ) :
      ∑ k ∈ s, ‖line f y k‖^2 ≤ M^2 :=
    line_energy (hf _ (abs_nonneg _) hy) (fun x => hb _ (by simpa using hy)) s
  have hfin (s : Finset ℤ) : (∑ k ∈ s, (mass ρ f k)^2) ≤ 2 * M^2 := by
    have hc : Continuous (fun y => ∑ k ∈ s, (mass y f k)^2) := by
      unfold mass weight
      fun_prop
    apply le_of_tendsto (hc.continuousWithinAt (x := ρ) (s := Set.Iio ρ))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hρ)] with y hy hy'
    have h : |y| < ρ := by rw [abs_of_pos hy']; exact hy
    refine (Finset.sum_le_sum (s := s) (fun k _ => mass_line f y k)).trans ?_
    rw [Finset.sum_add_distrib, two_mul]
    exact add_le_add (he y h s) (he (-y) (by simpa using h) s)
  have hs := summable_of_sum_le (fun k => sq_nonneg (mass ρ f k)) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

theorem parseval {ρ M : ℝ} {f : Seq} (hρ : 0 < ρ) (hf : Mem ρ f)
    (hb : ∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) :
    Summable (fun k => (mass ρ f k)^2) ∧ (∑' k, (mass ρ f k)^2) ≤ 2 * M^2 :=
  parseval_open hρ (fun _ _ hr => (hf.restrict hr.le).1) hb

end KAM.I.Strip
