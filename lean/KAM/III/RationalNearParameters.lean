import KAM.III.RationalNearCosts
import KAM.III.FlowPowers

noncomputable section
namespace KAM.III
open Classical Filter KAM.I.Strip

def rationalFixedBound (S : Finset ℝ) : ℝ :=
  (insert 0 S).max' (Finset.insert_nonempty _ _)

theorem rational_fixed_le {S : Finset ℝ} {x : ℝ} (h : x∈S) : x ≤ rationalFixedBound S :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem h)

theorem rational_fixed_nonneg (S : Finset ℝ) : 0 ≤ rationalFixedBound S :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

attribute [irreducible] rationalFixedBound

structure RationalNearParameters where
  R : ℝ
  N : ℝ
  G : ℝ
  H : ℝ
  B : ℝ
  M : ℝ
  E₀ : ℝ
  E₁ : ℝ

def rationalNearGroupCount : ℝ :=
  (0.0097/Real.log 2+2)*(0.075/Real.log 2+2)

def rational_near_parameters (C K Kχ : ℝ) : RationalNearParameters :=
  let R := max 1 (32*C)
  let N := rationalFixedBound {7,2*C+4*C^2,2*C,4*R,8*max C 10}
  let G := rationalFixedBound {16*Real.exp 1,6*N^3,(2*C+4*C^2)*N,4}
  let H := max 20 (3*G^2)
  let B := (41:ℝ)
  let M := rationalFixedBound {512,8*max C 10,6*N^3,3*(2*C+4*C^2),
    2*(N+8*Real.exp 1+8*(2*C+4*C^2)),Real.exp 1,curvatureCost₀,curvatureCost₁,
    8*rotatedTaylorCost₀,8*rotatedTaylorCost₁,3*fineProductVariationConstant Kχ 0.00001}
  let E₀ := rationalFixedBound {rationalEarlyCost C R K Kχ+rationalFineCost C K Kχ rationalNearGroupCount N M}
  let E₁ := rationalFixedBound {rationalNearGroupCount,(rationalGroupCost M)^3+12*820000,6+16*H^2}
  ⟨R,N,G,H,B,M,E₀,E₁⟩

def RationalNearParameters.total (a : RationalNearParameters) : ℝ :=
  a.E₀+a.E₁+a.E₁^2*(1+4/(0.00020:ℝ))^2

structure RationalNearReady (P C K Kχ : ℝ) (a : RationalNearParameters) where
  center : RationalCenterBudget P C (2*a.R)
  fine : RationalFineBudget P C a.R
  center_N : center.N=a.N
  center_K : center.K=a.G
  fine_N : fine.N=a.N
  fine_M : fine.M=a.M
  radius : 1 ≤ a.R
  radius_lo : 32*C ≤ a.R
  large : 32*C < P^(0.0194:ℝ)
  mesh : 2 ≤ P^(0.0049499:ℝ)
  dominance : 16*C^2 ≤ P^(0.4:ℝ)
  jet : Flow.jetCost ≤ P^(0.2049:ℝ)
  H_lo : 20 ≤ a.H
  H_cover : 3*center.K^2 ≤ a.H
  H_late : a.H^2+1 ≤ P^(0.0005:ℝ)
  B_lo : 41 ≤ a.B
  B_late : a.B ≤ P^(0.00005:ℝ)
  B_prof : a.B*(2*C+1) ≤ P^(0.00015:ℝ)
  M_lo : 512 ≤ a.M
  M_h : 8*max C 10 ≤ a.M
  M_N : 6*center.N^3 ≤ a.M
  M_C : 3*(2*C+4*C^2) ≤ a.M
  M_late : 8*a.M^2 ≤ P^(0.00053:ℝ)
  late₀ : 16 ≤ P^(0.0006:ℝ)
  late₁ : 128 ≤ P^(0.00001:ℝ)
  late₂ : 4 ≤ P^(0.00053:ℝ)
  late₃ : 2*a.R ≤ P^(0.0016:ℝ)
  labels : 16 ≤ P^(0.30:ℝ)
  interval_e : Real.exp 1 ≤ a.M
  interval_c₀ : curvatureCost₀ ≤ a.M
  interval_c₁ : curvatureCost₁ ≤ a.M
  interval_t₀ : rotatedTaylorCost₀ ≤ a.M/8
  interval_t₁ : rotatedTaylorCost₁ ≤ a.M/8
  interval_var : 3*fineProductVariationConstant Kχ 0.00001 ≤ a.M
  interval_late : 128*a.M^10 ≤ P^(0.0001:ℝ)
  interval_late₁ : 640 ≤ P^(0.25:ℝ)
  interval_ret : 64 ≤ P^(0.12:ℝ)
  cost₀_nonneg : 0 ≤ a.E₀
  cost₁_nonneg : 0 ≤ a.E₁
  cost₀ : rationalEarlyCost C a.R K Kχ+
    rationalFineCost C K Kχ rationalNearGroupCount a.N a.M ≤ a.E₀
  costG : rationalNearGroupCount ≤ a.E₁
  costRegular : (rationalGroupCost a.M)^3+12*820000 ≤ a.E₁
  costDiscard : 6+16*a.H^2 ≤ a.E₁
  total_late : Flow.Under P a.total 0.000005

end KAM.III