import KAM.I.FormalCoeffUpper
import KAM.I.ShellRowsJetIterate

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- The coefficient of the product of independent labels is the
factorial-normalized scalar Taylor derivative at the same Fourier row. -/
theorem physical_tagged_diagonal (ω : ℝ) (F : Finset ℤ) (f : Modes ℂ) (n : ℕ) (j : ℤ) :
    (taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n (fun _ => f)).coeff j =
      (n.factorial : ℂ)*Jet.formal ω F f.coeff n n j := by
  rw [taggedResponse_diag]
  exact KAM.I.Shell.Temporal.diagonal_time ω (rotationUnit_pow ω) F f.coeff n j

theorem realKernelForm_extends {ω τ s γ : ℝ} {n : ℕ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) :
    Jet.Extends ω (labelExponent τ n+s) s n
      (fun x => realKernelForm (n := n) hτ hs hγ hd (fun _ => x)) :=
  realKernelForm_extends_of_diagonal hτ hs hγ hd (fun F f j => physical_tagged_diagonal ω F f n j)

end KAM.I.Coeff.Laurent
