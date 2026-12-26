import KAM.III.RationalFineGroupExact
import KAM.III.RationalFineAverage

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip MeasureTheory

theorem rational_fine_integrated_charge {ι : Type*} {P U ν : ℕ} {ell w T R C L B M H S : ℝ}
    {u v Jd : Seq} {a : ℝ → ℝ}
    (J : Flow.EndpointJets u v U P C)
    (arcs : Finset ι) (I : ι → Cells.Arc U) (c : Fin 8) (cls : ℤ → Fin 8) (g : ℤ×ℤ)
    (k : Ledger.Point) (hk : Ledger.Domain k) (hLedger : k=rationalPlanLedger P w ell g ν)
    (hU : 0 < U) (hP : 1 ≤ (P:ℝ)) (hH : 0 ≤ H) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hArc : (arcs.card:ℝ) ≤ H*(P:ℝ)^(0.00193:ℝ))
    (hCount : (rationalMeshCount S:ℝ) ≤ M*(P:ℝ)^(k.grid/100000))
    (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v)) (hd : Continuous (value Jd))
    (hχ : ∀ t, |rationalCutoff t| ≤ 1) :
    let J₀ := rationalGroupShifts P U ν R w T ell c g
    let K₀ := range (rationalMeshCount S)
    let f (i : ι) (j n : ℤ) := rationalFineDifference (I i) a u v Jd L ν n (Cells.shift P U ν j)
      ((P:ℝ)^(-(0.27:ℝ))) ((P:ℝ)^(-k.betaExp))
    let e (i : ι) (j n : ℤ) (b : ℕ) := ∫ x in rationalMeshNode S b..rationalMeshNode S (b+1), f i j n x
    (∀ i∈arcs, ∀ j∈J₀, ∀ n, ∀ b∈K₀, ‖e i j n b‖ ≤ B*(P:ℝ)^(k.betaExp-k.loExp)/(U:ℝ)) →
    (∀ i∈arcs, ∀ n b, ∀ j∈J₀, ∀ l∈J₀, e i j n b ≠ 0 → e i l n b ≠ 0 → j=l) →
    (∑ b ∈ Cells.layout P U arcs, ‖∫ z in (0:ℝ)..1,
      rationalFineErrorGroup (P:=P) (ν:=ν) (Cells.plan P I cls c b) a u v Jd L R w T ell c g z‖) ≤
      H*(M*B)*(P:ℝ)^(-w-0.00027) := by
  dsimp only
  intro hCost hOne
  let J₀ := rationalGroupShifts P U ν R w T ell c g
  let K₀ := range (rationalMeshCount S)
  let N b := Cells.pairs ((Cells.plan P I cls c) b).members ν
  let f (i : ι) (j n : ℤ) := rationalFineDifference (I i) a u v Jd L ν n (Cells.shift P U ν j)
    ((P:ℝ)^(-(0.27:ℝ))) ((P:ℝ)^(-k.betaExp))
  have hF₀ i j n : Cells.Field (f i j n) :=
    rational_fine_difference_field J (I i) hU ha haB hF hv hd hχ L (Cells.shift P U ν j) _ _ n
  have hEq (b : ι×ℕ) :
      (∫ z in (0:ℝ)..1, rationalFineErrorGroup (P:=P) (ν:=ν) (Cells.plan P I cls c b) a u v Jd L R w T ell c g z) =
        ∑ j ∈ J₀, ∑ n ∈ N b, ∑ m ∈ K₀,
          ∫ x in rationalMeshNode S m..rationalMeshNode S (m+1), f b.1 j n x := by
    unfold rationalFineErrorGroup
    rw [← congrArg Ledger.Point.betaExp hLedger]
    change (∫ z in (0:ℝ)..1, ∑ j ∈ J₀, ∑ n ∈ N b, f b.1 j n z)=_ 
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (Cells.Field.total fun n _ => hF₀ b.1 j n).integrate _ _)]
    exact sum_congr rfl (fun j _ => by
      rw [intervalIntegral.integral_finsetSum (fun n _ => (hF₀ b.1 j n).integrate _ _)]
      exact sum_congr rfl (fun n _ => rational_integral_mesh _ (hF₀ b.1 j n)))
  simp_rw [hEq]
  have hw := (rationalPlanLedger_coords P w ell g ν).1
  refine (rational_fine_group_patch_charge arcs I cls c J₀ K₀ k hk hP hU hH hB hM hArc (by simpa only [K₀,card_range] using hCount)
    (fun i _ j n b => ∫ x in rationalMeshNode S b..rationalMeshNode S (b+1), f i j n x)
    (fun i hi _ n j hj b hb => hCost i hi j hj n b hb) (fun i hi _ => hOne i hi)).trans_eq ?_
  rw [hLedger,hw]

end KAM.III
