import KAM.III.FlowFastSeven

/-! The two real derivative hierarchies used at the endpoints of a cell. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice


def liftJet (u : Strip.Seq) : ℕ → ℝ → ℝ
  | 0 => fun x => x + value u x
  | 1 => physicalSlope u
  | n+2 => evalJet u (n+2)

def slopeJet (u : Strip.Seq) (n : ℕ) : ℝ → ℝ := liftJet u (n+1)

structure EndpointJets (u v : Strip.Seq) (U P C : ℝ) : Prop where
  positive : 1 ≤ C
  dψ : ∀ k : ℕ, ∀ x : ℝ, HasDerivAt (liftJet v k) (liftJet v (k+1) x) x
  dA : ∀ k : ℕ, ∀ x : ℝ, HasDerivAt (slopeJet u k) (slopeJet u (k+1) x) x
  psi : ∀ x, 1/2 ≤ liftJet v 1 x ∧ liftJet v 1 x ≤ 2
  chart : ∀ k : ℕ, k ≤ 5 → ∀ x, |liftJet v (k+2) x| ≤ C*U^k*P^(0.4950501:ℝ)
  slope : ∀ x, 1/2 ≤ slopeJet u 0 x ∧ slopeJet u 0 x ≤ 2
  first : ∀ x, |slopeJet u 1 x| ≤ C*P^(0.0484:ℝ)
  rest : ∀ k : ℕ, k ≤ 4 → ∀ x, |slopeJet u (k+2) x| ≤ C*U^k*P^(0.14:ℝ)
  sharp : ∀ x, |liftJet v 2 x| ≤ C*P^(0.495:ℝ)
  third : ∀ x, |liftJet v 3 x| ≤ C*P^(0.995:ℝ)

end KAM.III.Flow
