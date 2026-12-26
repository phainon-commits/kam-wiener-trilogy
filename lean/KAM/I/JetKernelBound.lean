import KAM.I.FormalKernelReal
import KAM.I.JetCriteria

/-! A common upper bound for the two ways of cutting off the
real, normalized diagonal. The parameter n is the order minus one. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid Coeff.Laurent
open Wiener (X proj)

variable {ω r s τ γ : ℝ} {n : ℕ}

def kernelDiagonal (n : ℕ) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hγ : 0 < γ) (hd : dioph ω τ γ) (x : X) : X :=
  realKernelForm (n := n+1) hτ hs hγ hd (fun _ => x)

theorem kernel_polynomial (n : ℕ) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hγ : 0 < γ) (hd : dioph ω τ γ) :
    PolynomialRow (n+1) (kernelDiagonal n hτ hs hγ hd) :=
  form_polynomial (realKernelForm hτ hs hγ hd)

theorem kernel_uniform (n : ℕ) (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : dioph ω τ γ),
      polyNorm (kernelDiagonal n hτ hs hγ hd) ≤ C*(γ⁻¹)^(2*(n+1)) := by
  obtain ⟨C,hC,h⟩ := realKernelForm_bound (n := n+1) hτ hs
  refine ⟨C+1,by linarith,?_⟩
  intro ω γ hγ hd
  exact (unit_polyNorm (realKernelForm (n := n+1) hτ hs hγ hd)).trans
    ((h hγ hd).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

theorem kernel_tail (hw : Irrational ω) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hγ : 0 < γ) (hd : dioph ω τ γ) (hr : r = 2*τ+n+s) :
    TailBound ω r s n (kernelDiagonal n hτ hs hγ hd) := by
  obtain ⟨C,hC,h⟩ := realKernelForm_cutoff_bounds hτ hs hγ hd (n+1)
  have hb : BddAbove (Set.range (K ω (2*τ))) := by
    refine ⟨(γ⁻¹)^2,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hd.K_bound hγ q
  refine ⟨C+1,by linarith,fun N x hx => ?_⟩
  rw [beyond_eq_phi,show r-s-n=2*τ by linarith]
  have hi := h N (fun _ => x)
  have hp := (phi_pos hw hb ((N:ℝ)+1)).le
  have hu : C*phi ω (2*τ) (N+1)*(∏ _i : Fin (n+1), ‖x‖) ≤
      (C+1)*phi ω (2*τ) (N+1) := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (mul_nonneg hC hp)
      (pow_le_one₀ (norm_nonneg _) hx)).trans (mul_le_mul_of_nonneg_right (by linarith) hp)
  exact ⟨hi.1.trans hu,hi.2.trans hu⟩

theorem kernel_result (hw : Irrational ω) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hγ : 0 < γ) (hd : dioph ω τ γ) (hr : r = 2*τ+n+s)
    (he : Extends ω r s (n+1) (kernelDiagonal n hτ hs hγ hd)) :
    RowResult ω r s n (kernelDiagonal n hτ hs hγ hd) :=
  polynomial_result hw (by rw [hr]; positivity) hs
    (kernel_polynomial n hτ hs hγ hd) he (kernel_tail hw hτ hs hγ hd hr)

end KAM.I.Jet
