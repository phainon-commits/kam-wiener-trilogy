import KAM.III.RationalCellCenter

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset Polynomial

theorem rational_halo_of_arc_mem {P : ℝ} {U : ℕ} (hP : 0 < P) {I : Cells.Arc U} {x : ℝ}
    (hx : x∈Ioc I.left I.right) : x∈Bright.haloSet P I := by
  have h := show 0 ≤ Bright.arcHalo P U by unfold Bright.arcHalo Cells.step; positivity
  exact ⟨(sub_le_self _ h).trans hx.1.le,hx.2.trans (le_add_of_nonneg_right h)⟩

theorem rational_cell_atom_band {P U L ν : ℕ} {ell w C T K M R H : ℝ}
    {u v Jd : Seq} {A : ℝ → ℝ} (scale : Cells.Scale P U L ell w)
    (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    {i : Fin 8} (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958)
    {I : Cells.Arc U} (hI : I∈bright.arcs)
    {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {j : ℤ} (hj : j∈Cells.nearby P U ν R w) {n : ℤ} (hn : n∈Cells.cells U)
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p)
    (hH₀ : 20 ≤ H) (hH₁ : 3*budget.K^2 ≤ H) (hLate : H^2+1 ≤ (P:ℝ)^(0.0005:ℝ))
    {a : ℝ → ℝ} (hAtom : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n≠0) :
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    |p.eval ((n:ℝ)/U)-rationalTarget P U k ((rationalLabel ν j):ℝ)| ≤ (P:ℝ)^(-(0.025:ℝ)) := by
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hAtom' := rational_final_atom_support I i z j n hP.le hAtom
  have hHalo := rational_halo_of_arc_mem hp hAtom'.1.1
  have hK := rational_bright_target_factors J bright hP.le hU scale.mesh_lo scale.mesh_hi hT
    (scale.top.trans (by linarith only [rationalA_range.1])) hI hHalo
  have H := rational_cell_label_center scale J bright budget hR hP hT hν hε hI hz hHalo hChart hj n hAtom'.2
  have hN := Finset.mem_Ico.mp hn
  have hnx : |(n:ℝ)/U| ≤ 3 := by
    have hN₀ : 0 ≤ (n:ℝ) := by exact_mod_cast hN.1
    have hN₁ : (n:ℝ) ≤ U := by exact_mod_cast hN.2.le
    rw [abs_of_nonneg (div_nonneg hN₀ hU.le)]
    exact (div_le_iff₀ hU).2 (by linarith only [hN₁,hU])
  exact rational_band_hit_from_coarse hP.le hU hK.1 (by linarith)
    (hK.2.2.1.trans hH₀) (H.trans (mul_le_mul_of_nonneg_right hH₁ (by positivity))) (hApprox.2 _ hnx) hLate

end KAM.III
