import KAM.III.RationalFineMeshPatchActual
import KAM.III.RationalFineIntegrated

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip MeasureTheory

theorem rational_bright_fine_group_error {P U L ν : ℕ} {ell w C R T K M Kχ t : ℝ}
    {u v Jd : Seq} {A gd : ℝ → ℝ}
    (s : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (B : RationalFineBudget P C R) (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    {i : Fin 8} (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958) (g : ℤ×ℤ) (cls : ℤ → Fin 8)
    (hKχ : 0 ≤ Kχ) (hχB : ∀ x, |rationalCutoff x| ≤ 1)
    (hχD : ∀ x, |deriv rationalCutoff x| ≤ Kχ)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hv : Continuous (value v)) (hd : ∀ x, HasDerivAt (value Jd) (gd x) x)
    (hdc : Continuous gd) (hdB : ∀ x, |gd x| ≤ Flow.jetCost*U^3*High.gamma P t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let V := 2*K+2*Flow.jetCost*‖mode 1‖
    (∑ j ∈ Cells.layout P U bright.arcs, ‖∫ z in (0:ℝ)..1,
      rationalFineErrorGroup (P:=P) (ν:=ν) (Cells.plan P id cls i j)
        (Bright.normalizedWeight U A) u v Jd L R w T ell i g z‖) ≤
      K*((2+B.jetConstant)*(8*(rationalIBPCost 1 Kχ+V)))*(P:ℝ)^(-w-0.00027) := by
  let k := rationalPlanLedger P w ell g ν
  let Q := rationalGroupShifts P U ν R w T ell i g
  let C₅ := B.jetConstant
  let F := (1+C₅)*(P:ℝ)^(k.grid/100000)
  let a := Bright.normalizedWeight U A
  let V := 2*K+2*Flow.jetCost*‖mode 1‖
  have hV : 0 ≤ V := by dsimp [V]; have hJ := Flow.jetCost_pos.le; positivity
  have hCost₀ : 0 ≤ rationalIBPCost 1 Kχ := by unfold rationalIBPCost; positivity
  have hM₀ : 0 ≤ C₅ := by
    have hM := B.Mpos
    exact mul_nonneg (rationalJetCost_nonneg (zero_le_one.trans J.positive)) (by positivity)
  by_cases hQ : Q.Nonempty
  · obtain ⟨j,hj⟩ := hQ
    have hkey := (mem_filter.mp hj).2
    have hc : Ledger.Domain k := by
      simpa only [k,hkey] using ((mem_filter.mp (mem_filter.mp hj).1).2).2.2.2
    have hGrid : 0.091 ≤ k.grid/100000 := by
      have H := (Ledger.all_bounds hc).grid.1
      linarith only [H]
    have hF : 0 < F := by dsimp [F]; positivity
    have hOne : 1 ≤ (P:ℝ)^(k.grid/100000) := Real.one_le_rpow hP.le (by linarith)
    have hCount : (rationalMeshCount F:ℝ) ≤ (2+C₅)*(P:ℝ)^(k.grid/100000) := by
      rw [rationalMeshCount,Nat.cast_add,Nat.cast_one]
      nlinarith only [Nat.floor_le hF.le,hOne,show F=(1+C₅)*(P:ℝ)^(k.grid/100000) from rfl]
    have ha : Continuous a := bright.regular.cont.comp (continuous_id.div_const _)
    have haB : ∀ z, |a z| ≤ 1 := fun z => bright.regular.bound (z/U)
    have hF₀ : Continuous (Flow.liftJet u 0) := continuous_iff_continuousAt.mpr fun x => (hslow x).continuousAt
    have hd₀ : Continuous (value Jd) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    refine rational_fine_integrated_charge (B:=8*(rationalIBPCost 1 Kχ+V)) (M:=2+C₅) (S:=F)
      J bright.arcs id i cls g k hc rfl s.mesh hP.le hK
      (by positivity) (by positivity) bright.count hCount ha haB hF₀ hv hd₀ hχB ?_ ?_
    · intro I hI j hj n m _hm
      have h₀ := (Finset.mem_filter.mp hj).1
      have hnear := (Finset.mem_filter.mp h₀).1
      have hchoice := (Finset.mem_filter.mp h₀).2
      have hKey := (Finset.mem_filter.mp hj).2
      have H := rational_fine_mesh_patch_actual s J B bright hU' hR hK hT hP hν hε hnear hchoice hI n m
        hKχ hχB hχD hslow hd hdc hdB ht ht'
      simpa only [hKey,F,k,V,a,id_eq] using H
    · intro I hI n m j hj l hl hj₀ hl₀
      have h₀j := (Finset.mem_filter.mp hj).1
      have h₀l := (Finset.mem_filter.mp hl).1
      have hnearj := (Finset.mem_filter.mp h₀j).1
      have hnearl := (Finset.mem_filter.mp h₀l).1
      have hchoicej := (Finset.mem_filter.mp h₀j).2
      have hchoicel := (Finset.mem_filter.mp h₀l).2
      let η := (P:ℝ)^(-k.betaExp)
      have hη : 0 < η := by dsimp [η]; positivity
      have hη' : η ≤ (P:ℝ)^(-(0.27:ℝ)) := by
        have H := (Ledger.all_bounds hc).beta.1
        unfold η Ledger.Point.betaExp
        exact pow_order hP.le (by linarith only [H])
      have hm₀ : rationalMeshNode F m ≤ rationalMeshNode F (m+1) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) (by positivity)
      have hWidth : rationalMeshNode F (m+1)-rationalMeshNode F m ≤ (P:ℝ)^(-(k.grid/100000)) := by
        refine (rational_mesh_length hF m).trans ?_
        rw [Real.rpow_neg (zero_le_one.trans hP.le),← one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith))
      apply rational_fine_patch_actual_unique s J B bright hU' hR hT hDom hP hν hε hI hGrid
        hm₀ hWidth n hnearj hnearl hchoicej hchoicel
      intro m' hm'
      rcases Finset.mem_insert.mp hm' with H|H
      · subst m'
        exact rational_fine_patch_hit I hη hη' hm₀ hj₀
      · rw [Finset.mem_singleton] at H
        subst m'
        exact rational_fine_patch_hit I hη hη' hm₀ hl₀
  · have hQ₀ : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp only [rationalFineErrorGroup,show rationalGroupShifts P U ν R w T ell i g=∅ from hQ₀,
      sum_empty,intervalIntegral.integral_zero,norm_zero,sum_const_zero]
    positivity

end KAM.III
