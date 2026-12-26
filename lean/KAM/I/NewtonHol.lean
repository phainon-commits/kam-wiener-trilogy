import KAM.I.NewtonData
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Parameter holomorphy and uniform strip bounds. -/
noncomputable section
namespace KAM.I.Newton
open Strip

def Hol (S : Set ℂ) (f : ℂ → Strip.Seq) : Prop :=
  ∀ k, DifferentiableOn ℂ (fun z => f z k) S

def Bound (S : Set ℂ) (r M : ℝ) (f : ℂ → Strip.Seq) : Prop :=
  ∀ z ∈ S, Mem r (f z) ∧ size r (f z) ≤ M

variable {S : Set ℂ} {r s M N : ℝ} {f g : ℂ → Strip.Seq}

theorem inverse_weight_sum (hr : 0 < r) : Summable (fun i : ℤ => (weight r i)⁻¹) := by
  let a := 2 * Real.pi * r
  have ha : 0 < a := by unfold a; positivity
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hh : Summable (fun n : ℕ => (weight r n)⁻¹) := by
    refine hs.congr fun n => ?_
    rw [← Real.exp_nat_mul,weight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      ← Real.exp_neg]
    unfold a
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hh,by simpa using hh⟩

theorem Bound.narrow (h : Bound S r M f) (hs : s ≤ r) : Bound S s M f := by
  intro z hz
  have hh := (h z hz).1.restrict hs
  exact ⟨hh.1,hh.2.trans (h z hz).2⟩

theorem Bound.coeff (h : Bound S r M f) (z : ℂ) (hz : z ∈ S) (i : ℤ) :
    ‖f z i‖ ≤ (weight r i)⁻¹ * M := by
  rw [← div_eq_inv_mul, le_div_iff₀' (weight_pos _ _)]
  exact ((h z hz).1.coeff i).trans (h z hz).2

theorem Bound.uniform (h : Bound S r M f) (hr : 0 ≤ r) (z : ℂ) (hz : z ∈ S) (i : ℤ) :
    ‖f z i‖ ≤ M := by simpa using (h.narrow hr).coeff z hz i

theorem Bound.convolve (hf : Bound S r M f) (hg : Bound S r N g) (hr : 0 ≤ r) :
    Bound S r (M*N) (fun z => conv (f z) (g z)) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := hf z hz
  obtain ⟨h₃,h₄⟩ := hg z hz
  have h := h₁.product h₃ hr
  exact ⟨h.1,h.2.trans (mul_le_mul h₂ h₄ (size_nonneg _ _) ((size_nonneg _ _).trans h₂))⟩

theorem Bound.conv_term (hf : Bound S r M f) (hg : Bound S r N g) (hr : 0 ≤ r)
    (k i : ℤ) (z : ℂ) (hz : z ∈ S) :
    ‖f z i * g z (k-i)‖ ≤ (weight r i)⁻¹ * M * N := by
  rw [norm_mul]
  have he := hf.coeff z hz i
  exact mul_le_mul he (hg.uniform hr z hz (k-i)) (norm_nonneg _) ((norm_nonneg _).trans he)

theorem Hol.convolve (hf : Hol S f) (hg : Hol S g) (ho : IsOpen S) (hr : 0 < r)
    (h₁ : Bound S r M f) (h₂ : Bound S r N g) : Hol S (fun z => conv (f z) (g z)) := by
  intro k
  exact Complex.differentiableOn_tsum_of_summable_norm
    (((inverse_weight_sum hr).mul_right M).mul_right N) (fun i => (hf i).mul (hg (k-i)))
    ho (h₁.conv_term h₂ hr.le k)

theorem Hol.conv_deriv (hf : Hol S f) (hg : Hol S g) (ho : IsOpen S) (hr : 0 < r)
    (h₁ : Bound S r M f) (h₂ : Bound S r N g) {z : ℂ} (hz : z ∈ S) (k : ℤ) :
    HasSum (fun i => deriv (fun w => f w i) z * g z (k-i) + f z i *
      deriv (fun w => g w (k-i)) z) (deriv (fun w => conv (f w) (g w) k) z) := by
  have h := Complex.hasSum_deriv_of_summable_norm
    (((inverse_weight_sum hr).mul_right M).mul_right N) (fun i => (hf i).mul (hg (k-i)))
    ho (h₁.conv_term h₂ hr.le k) hz
  exact h.congr_fun (fun i => (deriv_mul ((hf i).differentiableAt (ho.mem_nhds hz))
    ((hg (k-i)).differentiableAt (ho.mem_nhds hz))).symm)

theorem Hol.eval_deriv (hf : Hol S f) (ho : IsOpen S) (hr : 0 < r)
    (h₁ : Bound S r M f) {z : ℂ} (hz : z ∈ S) (x : ℝ) :
    HasSum (fun i => deriv (fun w => f w i) z * wave i x)
      (deriv (fun w => eval (f w) x) z) := by
  have h := Complex.hasSum_deriv_of_summable_norm
    ((inverse_weight_sum hr).mul_right M) (fun i => (hf i).mul_const (wave i x)) ho
    (fun i w hw => by simpa [wave_real] using h₁.coeff w hw i) hz
  exact h.congr_fun (fun i => (deriv_mul_const ((hf i).differentiableAt (ho.mem_nhds hz)) (wave i x)).symm)

end KAM.I.Newton
