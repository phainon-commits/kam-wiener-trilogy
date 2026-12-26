import KAM.III.RationalNearCosts
import KAM.III.RationalIntervalSource
import KAM.III.RationalBrightGroupData

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

theorem rational_bright_group_regular {P U L : ℕ} {ell w C T K M R H N₀ : ℝ}
    {u v Jd : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hU₂ : (P:ℝ) ≤ 2*(U:ℝ)^2)
    (hRlate : R ≤ (P:ℝ)^(0.19:ℝ)) (hSep : 8 < (P:ℝ)^(0.00059:ℝ))
    (i : Fin 8) (hε : max 0 (alpha-ell) ≤ 0.00958)
    {I : Cells.Arc U} (hI : I∈bright.arcs)
    {z : ℝ} (hz : z/(U:ℝ)∈Ioc I.left I.right)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p)
    (hM : 512 ≤ N₀) (hM₀ : 8*max C 10 ≤ N₀) (hM₁ : 6*budget.N^3 ≤ N₀)
    (hM₂ : 3*(2*C+4*C^2) ≤ N₀) (hMlate : 8*N₀^2 ≤ (P:ℝ)^(0.00053:ℝ))
    (hH₀ : 20 ≤ H) (hH₁ : 3*budget.K^2 ≤ H) (hLate : H^2+1 ≤ (P:ℝ)^(0.0005:ℝ))
    (law : RationalIntervalLaw u v Jd P U L N₀ rationalCutoff)
    {a : ℝ → ℝ} (ha : ∀ x, |a x| ≤ 1) (g : ℤ×ℤ) :
    let D := slowLag P ell i
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    let B (q : ℚ) := rationalTarget P U k q
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U,
      ‖rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B ((P:ℝ)^(-(0.025:ℝ)))‖)/(D:ℝ) ≤
      (rationalGroupCost N₀)^3*(P:ℝ)^(-w-0.0002) := by
  let D := slowLag P ell i
  let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
  let B (q : ℚ) := rationalTarget P U k q
  let t := (P:ℝ)^(-(0.025:ℝ))
  let Q := rationalGroupLabels P U D T R w g
  let C₁ := rationalGroupCost N₀
  let n₀ := max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hD : 0 < D := (slowLag_spec hP.le i).1
  obtain ⟨hQbound,hSep₀⟩ := rational_bright_group_data (R:=R) scale J bright hP hT hSep i hI hz g
  let grid := fun n : ℤ => (n:ℝ)/U
  have hGrid : StrictMono grid := fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU
  let r := (U:ℤ)-1
  let part := rationalBandPartition p B t Q (rationalPlanCuts P U p) grid 0 r hGrid hSep₀
  have hC₁ : 1 ≤ C₁ := by dsimp [C₁,rationalGroupCost]; exact (by norm_num : (1:ℝ)≤820000*(820000+3)+1).trans (le_max_right _ _)
  have hConst : rationalIntervalConstant N₀ ≤ C₁ := le_max_left _ _
  have hCN : (820000:ℝ)*(820000+3) ≤ C₁-1 := by
    have H := le_max_right (rationalIntervalConstant N₀) ((820000:ℝ)*(820000+3)+1)
    change (820000:ℝ)*(820000+3) ≤ max (rationalIntervalConstant N₀) (820000*(820000+3)+1)-1
    linarith only [H]
  have hHBound := rational_plan_cuts_count scale p hApprox.1
  have hBoundary : ((rationalPlanCuts P U p).card:ℝ) ≤ 820000*(P:ℝ)^(0.120:ℝ) :=
    hHBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hZ : z∈Icc (0:ℝ) 1 := by
    have H : z/(U:ℝ) ∈ Icc (0:ℝ) (1/(U:ℝ)) :=
      ⟨I.start.trans hz.1.le,hz.2.trans (by simpa only [Cells.step,one_div] using I.last)⟩
    exact ⟨(by
      have h := (le_div_iff₀ hU).1 H.1
      linarith only [h]),(div_le_div_iff_of_pos_right hU).1 H.2⟩
  have hBand (ν : ℕ) (hν : ν∈Finset.Ico 1 D) (j : ℤ)
      (hj : j∈rationalGroupShifts P U ν R w T ell i g) (b : ℕ) (_hb : b∈Cells.blocks P U)
      (n : ℤ) (hn : n∈Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν)
      (hAtom : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n≠0) :
      |p.eval ((n:ℝ)/U)-B (rationalLabel ν j)| ≤ t := by
    have hNear := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hCell := Cells.portion_subset P U b (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    exact rational_cell_atom_band scale J bright budget hR hP hT hν hε hI hZ hChart hNear hCell
      hApprox hH₀ hH₁ hLate hAtom
  let S := rationalGroupLags P U D R w T ell i g (part.parts.image Prod.fst)
  let sh (q : ℕ×ℚ) := Cells.shift P U q.1 (rationalLabelIndex q.1 q.2)
  let le (_q : ℕ×ℚ) (v : ℚ×ℕ) := (part.lo v:ℝ)/U
  let ri (q : ℕ×ℚ) (v : ℚ×ℕ) := ((max (part.lo v) (rationalPieceLast part q.1 v):ℤ):ℝ)/U
  have hGeom (q : ℕ×ℚ) (hq : q∈S) (piece : ℚ×ℕ) (hv : piece∈part.parts) (hLabel : piece.1=q.2) :
      Nonempty {d : RationalSignedIntervalData u v P U q.1 z (sh q) L N₀ w
        (rationalBinExp P g.1) n₀ (le q piece) (ri q piece) // d.ledger=rationalPlanLedger P w ell g q.1} := by
    obtain ⟨hν,hq₀,hqd,hj⟩ := rational_groupLags_mem.mp hq
    let j := rationalLabelIndex q.1 q.2
    have hqEq := rationalLabel_rationalLabelIndex (Finset.mem_Ico.mp hν).1 q.2 hqd
    have hKey : rationalLabelGroup P U T (rationalLabel q.1 j)=g :=
      (Finset.mem_filter.mp hj).2
    have hChoice := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hNear := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hEnds := part.ends piece hv
    have hab : le q piece ≤ ri q piece := div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left ..)) hU.le
    have ha₀ : 0 ≤ le q piece := div_nonneg (Int.cast_nonneg hEnds.1) hU.le
    have hb₀ : ri q piece ≤ 1 := by
      apply (div_le_iff₀ hU).2
      have H := max_le hEnds.2.1 (rational_pieceLast_bound part q.1 piece)
      have hr : r ≤ (U:ℤ) := by
        dsimp [r]
        omega
      rw [one_mul]
      exact_mod_cast H.trans (hEnds.2.2.trans hr)
    have hBand₀ : ∀ y∈Icc (le q piece) (ri q piece),
        |p.eval y-rationalTarget P U k ((rationalLabel q.1 j):ℝ)| ≤ t := by
      intro y hy
      rw [hqEq,← hLabel]
      have H := max_le hEnds.2.1 (rational_pieceLast_bound part q.1 piece)
      exact (part.band piece hv y ⟨hy.1,hy.2.trans
        (div_le_div_of_nonneg_right (Int.cast_le.mpr H) hU.le)⟩).1
    have H := rational_interval_source scale J bright budget hR hP hT hU₂ hRlate
      hν hε hI ⟨hz.1.le,hz.2⟩ hChart hNear hChoice hApprox hab ha₀ hb₀
      hM hM₀ hM₁ hM₂ hMlate hBand₀
    let Source (key : ℤ×ℤ) : Prop :=
      Nonempty {d : RationalSignedIntervalData u v P U q.1 z (sh q) L N₀ w
        (rationalBinExp P key.1)
        (max 0 (rationalBinExp P key.2+0.01458-w+2*rationalBinExp P key.1))
        (le q piece) (ri q piece) // d.ledger=rationalPlanLedger P w ell key q.1}
    have hSource : Source (rationalLabelGroup P U T (rationalLabel q.1 j)) := H
    exact Eq.mp (congrArg Source hKey) hSource
  exact rational_regular_group_average hP hU hD I ha i z g part rfl law
    (by norm_num) hC₁ hConst hCN hQbound hApprox.1 hBoundary
    (fun _ hν _ hj => rational_groupLabels_mem hν hj) hBand
    (fun q hq k hk e => (Classical.choice (hGeom q hq k hk e)).1)
    (fun q hq k hk e => (Classical.choice (hGeom q hq k hk e)).2)

end KAM.III
