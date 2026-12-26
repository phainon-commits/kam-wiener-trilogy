import KAM.III.RationalFinalAtom
import KAM.III.RationalPlanGeometry
import KAM.III.BrightLayer
import KAM.III.LedgerRationalGap

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip

theorem rational_bright_atom_single {P U L ν : ℕ} {ell w C T M K : ℝ}
    {u v Jd : Seq} {A a : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hLarge : 32*C < (P:ℝ)^(0.0194:ℝ))
    (i : Fin 8) (hε : max 0 (alpha-ell) ≤ 0.00958)
    (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    {I : Cells.Arc U} (hI : I∈bright.arcs) (z : ℝ) (n j l : ℤ)
    (hj : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n≠0)
    (hl : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z l n≠0) : j=l := by
  have hC := zero_lt_one.trans_le J.positive
  have hp := zero_lt_one.trans hP
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hv := (Finset.mem_Ico.mp hν).1
  have hμ := rationalLagExp_in_slowLag hP i hε hν
  have hGap := rational_first_gap hP.le hU scale.mesh_lo hC (rationalLagExp_eq hP hv)
    hT rationalA_range.2 scale.start hμ.2 hLarge
  have hArc :
      (∀ x ∈ Icc I.left I.right, T/C ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc I.left I.right, Flow.liftJet v 2 x ≤ -(T/C)) := by
    have h₁ : T/C ≤ T := div_le_self hT₀.le J.positive
    have hH {x : ℝ} (hx : x∈Icc I.left I.right) : x∈Bright.haloSet P I := by
      have h₀ : 0 ≤ Bright.arcHalo P U := by unfold Bright.arcHalo Cells.step; positivity
      exact ⟨(sub_le_self _ h₀).trans hx.1,hx.2.trans (le_add_of_nonneg_right h₀)⟩
    obtain ⟨s,hs,hcol⟩ := bright.collar I hI
    rcases hs with rfl|rfl
    · exact .inl (fun x hx => h₁.trans (by simpa only [one_mul] using (hcol x (hH hx)).1))
    · exact .inr (fun x hx => by have H := (hcol x (hH hx)).1; rw [neg_one_mul] at H; linarith)
  exact rational_final_atom_unique I J i z n hP.le hU hv hT₀ hDom hGap hArc hj hl

end KAM.III