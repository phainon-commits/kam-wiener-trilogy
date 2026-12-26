import KAM.III.RationalNearParameters

noncomputable section
namespace KAM.III
open Classical

structure RationalNearAbsolute (C K Kχ : ℝ) (a : RationalNearParameters) : Prop where
  radius : 1 ≤ a.R
  radius_lo : 32*C ≤ a.R
  H_lo : 20 ≤ a.H
  H_cover : 3*a.G^2 ≤ a.H
  B_lo : 41 ≤ a.B
  cost₀_nonneg : 0 ≤ a.E₀
  cost₁_nonneg : 0 ≤ a.E₁
  N_lo : 7 ≤ a.N
  N_norm : 2*C+4*C^2 ≤ a.N
  N_size : 2*C ≤ a.N
  N_near : 4*a.R ≤ a.N
  N_height : 8*max C 10 ≤ a.N
  G_exp : 16*Real.exp 1 ≤ a.G
  G_shift : 6*a.N^3 ≤ a.G
  G_curv : (2*C+4*C^2)*a.N ≤ a.G
  G_lo : 4 ≤ a.G
  M_lo : 512 ≤ a.M
  M_h : 8*max C 10 ≤ a.M
  M_N : 6*a.N^3 ≤ a.M
  M_C : 3*(2*C+4*C^2) ≤ a.M
  M_jet : 2*(a.N+8*Real.exp 1+8*(2*C+4*C^2)) ≤ a.M
  interval_e : Real.exp 1 ≤ a.M
  interval_c₀ : curvatureCost₀ ≤ a.M
  interval_c₁ : curvatureCost₁ ≤ a.M
  interval_t₀ : 8*rotatedTaylorCost₀ ≤ a.M
  interval_t₁ : 8*rotatedTaylorCost₁ ≤ a.M
  interval_var : 3*fineProductVariationConstant Kχ 0.00001 ≤ a.M
  cost₀ : rationalEarlyCost C a.R K Kχ+rationalFineCost C K Kχ rationalNearGroupCount a.N a.M ≤ a.E₀
  costG : rationalNearGroupCount ≤ a.E₁
  costRegular : (rationalGroupCost a.M)^3+12*820000 ≤ a.E₁
  costDiscard : 6+16*a.H^2 ≤ a.E₁

set_option maxHeartbeats 1200000 in
theorem rational_near_absolute (C K Kχ : ℝ) :
    RationalNearAbsolute C K Kχ (rational_near_parameters C K Kχ) := by
  let a := rational_near_parameters C K Kχ
  let Ns : Finset ℝ := {7,2*C+4*C^2,2*C,4*a.R,8*max C 10}
  have hN {x : ℝ} (hx : x∈Ns) : x ≤ a.N := rational_fixed_le hx
  let Gs : Finset ℝ := {16*Real.exp 1,6*a.N^3,(2*C+4*C^2)*a.N,4}
  have hG {x : ℝ} (hx : x∈Gs) : x ≤ a.G := rational_fixed_le hx
  let Ms : Finset ℝ := {512,8*max C 10,6*a.N^3,3*(2*C+4*C^2),2*(a.N+8*Real.exp 1+8*(2*C+4*C^2)),Real.exp 1,curvatureCost₀,curvatureCost₁,8*rotatedTaylorCost₀,8*rotatedTaylorCost₁,3*fineProductVariationConstant Kχ 0.00001}
  have hM {x : ℝ} (hx : x∈Ms) : x ≤ a.M := rational_fixed_le hx
  let E₀s : Finset ℝ := {rationalEarlyCost C a.R K Kχ+rationalFineCost C K Kχ rationalNearGroupCount a.N a.M}
  have hE₀ {x : ℝ} (hx : x∈E₀s) : x ≤ a.E₀ := rational_fixed_le hx
  let E₁s : Finset ℝ := {rationalNearGroupCount,(rationalGroupCost a.M)^3+12*820000,6+16*a.H^2}
  have hE₁ {x : ℝ} (hx : x∈E₁s) : x ≤ a.E₁ := rational_fixed_le hx
  change RationalNearAbsolute C K Kχ a
  exact {
    radius := le_max_left _ _
    radius_lo := le_max_right _ _
    H_lo := le_max_left _ _
    H_cover := le_max_right _ _
    B_lo := le_rfl
    cost₀_nonneg := rational_fixed_nonneg E₀s
    cost₁_nonneg := rational_fixed_nonneg E₁s
    N_lo := hN (show (7:ℝ)∈Ns from Finset.mem_insert_self _ _)
    N_norm := hN (show (2*C+4*C^2:ℝ)∈Ns from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    N_size := hN (show (2*C:ℝ)∈Ns from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    N_near := hN (show (4*a.R:ℝ)∈Ns from by
      iterate 3 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    N_height := hN (show (8*max C 10:ℝ)∈Ns from by
      iterate 4 apply Finset.mem_insert_of_mem
      exact Finset.mem_singleton_self _)
    G_exp := hG (show (16*Real.exp 1:ℝ)∈Gs from Finset.mem_insert_self _ _)
    G_shift := hG (show (6*a.N^3:ℝ)∈Gs from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    G_curv := hG (show ((2*C+4*C^2)*a.N:ℝ)∈Gs from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    G_lo := hG (show (4:ℝ)∈Gs from by
      iterate 3 apply Finset.mem_insert_of_mem
      exact Finset.mem_singleton_self _)
    M_lo := hM (show (512:ℝ)∈Ms from Finset.mem_insert_self _ _)
    M_h := hM (show (8*max C 10:ℝ)∈Ms from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    M_N := hM (show (6*a.N^3:ℝ)∈Ms from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    M_C := hM (show (3*(2*C+4*C^2):ℝ)∈Ms from by
      iterate 3 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    M_jet := hM (show (2*(a.N+8*Real.exp 1+8*(2*C+4*C^2)):ℝ)∈Ms from by
      iterate 4 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_e := hM (show (Real.exp 1:ℝ)∈Ms from by
      iterate 5 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_c₀ := hM (show (curvatureCost₀:ℝ)∈Ms from by
      iterate 6 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_c₁ := hM (show (curvatureCost₁:ℝ)∈Ms from by
      iterate 7 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_t₀ := hM (show (8*rotatedTaylorCost₀:ℝ)∈Ms from by
      iterate 8 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_t₁ := hM (show (8*rotatedTaylorCost₁:ℝ)∈Ms from by
      iterate 9 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _)
    interval_var := hM (show (3*fineProductVariationConstant Kχ 0.00001:ℝ)∈Ms from by
      iterate 10 apply Finset.mem_insert_of_mem
      exact Finset.mem_singleton_self _)
    cost₀ := hE₀ (show (rationalEarlyCost C a.R K Kχ+rationalFineCost C K Kχ rationalNearGroupCount a.N a.M:ℝ)∈E₀s from Finset.mem_singleton_self _)
    costG := hE₁ (show (rationalNearGroupCount:ℝ)∈E₁s from Finset.mem_insert_self _ _)
    costRegular := hE₁ (show ((rationalGroupCost a.M)^3+12*820000:ℝ)∈E₁s from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    costDiscard := hE₁ (show (6+16*a.H^2:ℝ)∈E₁s from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  }

end KAM.III

