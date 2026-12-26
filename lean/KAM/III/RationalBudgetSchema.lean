import KAM.III.RationalEndpointAtoms

noncomputable section
namespace KAM.III

structure RationalCenterBudget (P C R : ℝ) where
  N : ℝ
  K : ℝ
  Nlarge : 7 ≤ N
  Nnorm : 2*C+4*C^2 ≤ N
  Nsize : 2*C ≤ N
  near : 4*R ≤ P^(0.437:ℝ)
  cover : 2*R ≤ N
  Kexp : 16*Real.exp 1 ≤ K
  Kshift : 6*N^3 ≤ K
  Kcurv : (2*C+4*C^2)*N ≤ K
  Kscale : 4 ≤ K
  small : 8*C+4*C*R ≤ P^(0.28:ℝ)

structure RationalFineBudget (P C R : ℝ) where
  N : ℝ
  M : ℝ
  Nnear : 2*R ≤ N
  Nheight : 8*max C 10 ≤ N
  Mpos : 1 ≤ M
  jet : 2*(N+8*Real.exp 1+8*(2*C+4*C^2)) ≤ C*M
  near : 4*N ≤ P^(0.437:ℝ)
  argument : 8*C+4*C*N ≤ P^(0.28:ℝ)
  spread : 2+rationalJetCost C*(2+N) ≤ P^(0.007:ℝ)
  collar : R ≤ P^(0.19:ℝ)
  separation : 16*C < P^(0.00059:ℝ)

def RationalFineBudget.jetConstant {P C R : ℝ} (B : RationalFineBudget P C R) : ℝ :=
  rationalJetCost C*(2*B.M+B.N^2)

end KAM.III
