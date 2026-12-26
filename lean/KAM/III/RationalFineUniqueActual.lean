import KAM.III.RationalFineBudget
import KAM.III.RationalFinePatchUnique
import KAM.III.RationalLabelSizeRange

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip

theorem rational_fine_patch_actual_unique {P U L ν : ℕ} {ell w C R T K M gridExp l r : ℝ}
    {u v : Seq} {A : ℝ → ℝ} (s : Cells.Scale P U L ell w)
    (J : Flow.EndpointJets u v U P C) (B : RationalFineBudget P C R)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hR : 0 ≤ R)
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    {i : Fin 8} (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958) {I : Cells.Arc U} (hI : I∈bright.arcs)
    (hGrid : 0.091 ≤ gridExp) (hlr : l ≤ r) (hWidth : r-l ≤ (P:ℝ)^(-gridExp))
    (n : ℤ) {j k : ℤ} (hj : j∈Cells.nearby P U ν R w) (hk : k∈Cells.nearby P U ν R w)
    (hChoicej : rationalFinalChoice P U T ell w i ν j) (hChoicek : rationalFinalChoice P U T ell w i ν k)
    (hHit : ∀ m∈({j,k}:Finset ℤ),
      ∃ z∈Icc l r, z/(U:ℝ)∈I.overlap (Cells.shift P U ν m) ∧
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
        (Cells.shift P U ν m) 0 z| ≤ 2*(P:ℝ)^(-(0.27:ℝ))) :
    j=k := by
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr s.mesh
  have hν₀ := Finset.mem_Ico.mp hν |>.1
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have hQ : 0 ≤ rationalJetCost C*(2+B.N) := by
    exact mul_nonneg (rationalJetCost_nonneg hC.le) (by linarith only [B.Nnear,hR])
  let Ls := min (rationalShift P U ν j) (rationalShift P U ν k)
  let Rs := max (rationalShift P U ν j) (rationalShift P U ν k)
  have hScale : (P:ℝ)^(-rationalA+w)/(8*C) ≤ (U:ℝ)*T/(4*C*P) := by
    have H := (rational_labelScale_bounds hp hU s.mesh_lo s.mesh_hi hT).1
    have H' := div_le_div_of_nonneg_right H (by positivity : 0 ≤ 4*C)
    calc
      _ = ((P:ℝ)^(-rationalA+w)/2)/(4*C) := by ring
      _ ≤ ((U:ℝ)*T/P)/(4*C) := H'
      _ = _ := by ring
  have hRef (m : ℤ) (hm : m∈({j,k}:Finset ℤ)) : l/(U:ℝ)+rationalShift P U ν m∈Bright.haloSet P I := by
    obtain ⟨z,hz,hs₀,_⟩ := hHit m hm
    have hd : z-l ≤ 2*(P:ℝ)^(-(0.091:ℝ)) :=
      (sub_le_sub_right hz.2 l).trans (hWidth.trans
        ((pow_order hP.le (by linarith : -gridExp≤ -(0.091:ℝ))).trans (by nlinarith [Real.rpow_nonneg hp.le (-(0.091:ℝ))])))
    have h₀ : 0 ≤ z-l := sub_nonneg.mpr hz.1
    have hm₀ : l/(U:ℝ)+Cells.shift P U ν m =
        (z/(U:ℝ)+Cells.shift P U ν m)-(z-l)/(U:ℝ) := by ring
    have hE : Bright.arcHalo P U = 2*(P:ℝ)^(-(0.091:ℝ))/(U:ℝ) := by
      simp only [Bright.arcHalo,Cells.step,div_eq_mul_inv]
    rw [← rationalShift_cells,hm₀]
    change I.left-Bright.arcHalo P U ≤ _ ∧ _ ≤ I.right+Bright.arcHalo P U
    rw [hE]
    have hi₁ := hs₀.2.1
    have hi₂ := hs₀.2.2
    have hδ := div_le_div_of_nonneg_right hd hU.le
    have hPos := div_nonneg h₀ hU.le
    have hHalo₀ : 0 ≤ 2*(P:ℝ)^(-(0.091:ℝ))/(U:ℝ) := by positivity
    exact ⟨by linarith only [hi₁,hδ],by linarith only [hi₂,hPos,hHalo₀]⟩
  have hRefj := hRef j (by simp)
  have hRefk := hRef k (by simp)
  have hSeg (t : ℝ) (ht : t∈Icc Ls Rs) : l/(U:ℝ)+t ∈ Bright.haloSet P I := by
    have h₁ : I.left-Bright.arcHalo P U-l/(U:ℝ) ≤ Ls :=
      le_min (by linarith only [hRefj.1]) (by linarith only [hRefk.1])
    have h₂ : Rs ≤ I.right+Bright.arcHalo P U-l/(U:ℝ) :=
      max_le (by linarith only [hRefj.2]) (by linarith only [hRefk.2])
    exact ⟨by linarith only [h₁,ht.1],by linarith only [h₂,ht.2]⟩
  obtain ⟨σ,hσ,hCol⟩ := bright.collar I hI
  have hArc : (∀ t ∈ Icc Ls Rs, T/C ≤ Flow.liftJet v 2 (l/U+t)) ∨
      (∀ t ∈ Icc Ls Rs, Flow.liftJet v 2 (l/U+t) ≤ -(T/C)) := by
    have H : T/C ≤ T := div_le_self hT₀.le J.positive
    rcases hσ with rfl|rfl
    · exact .inl (fun t ht => H.trans (by simpa only [one_mul] using (hCol _ (hSeg t ht)).1))
    · exact .inr (fun t ht => by
        have h := (hCol _ (hSeg t ht)).1
        rw [neg_one_mul] at h
        linarith only [h,H])
  refine rational_fine_shared_patch_unique (X:=(n:ℝ)/U) J hP.le hU hν₀ hT₀ hDom
    (by positivity : 0 < 8*C) hScale rationalA_range.2 s.top (by linarith only [B.separation]) hQ B.spread hGrid hWidth
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
    hChoicej.2.1 hChoicek.2.1 ⟨le_rfl,hlr⟩ hArc ?_
  intro m hm
  have hM : m∈Cells.nearby P U ν R w := by
    rcases (Finset.mem_insert.mp hm) with h|h
    · exact h ▸ hj
    · rw [Finset.mem_singleton] at h
      exact h ▸ hk
  exact ⟨fun z _ => by
      rw [← rationalShift_cells]
      exact rational_fine_global_deriv s J hU' B hR hP hν hε hM n z,
    by
      obtain ⟨z,hz,_,h⟩ := hHit m hm
      exact ⟨z,hz,by simpa only [← rationalShift_cells] using h⟩⟩

end KAM.III
