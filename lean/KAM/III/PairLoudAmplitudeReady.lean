import KAM.III.PairLoudAlignedExact

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set Finset KAM.II.Packet

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def plateauMass : ℝ := Real.sin (Real.pi*CellIndex.δswitch)^2/8000

theorem plateauMass_pos : 0 < plateauMass := by
  have H := Real.sin_pos_of_pos_of_lt_pi (show 0<Real.pi*CellIndex.δswitch by
    positivity [Real.pi_pos,show 0<CellIndex.δswitch by norm_num [CellIndex.δswitch]])
    (show Real.pi*CellIndex.δswitch<Real.pi by
      nlinarith only [Real.pi_pos,show CellIndex.δswitch=(1/100:ℝ) from rfl])
  unfold plateauMass
  positivity

theorem plateau_subset (h : Realization hw) (i : ProfileIndex hw A) (hC : i.CellSmall) :
    ∃ S : Finset ℕ, S ⊆ range i.U ∧ (i.U:ℝ)/8000 ≤ S.card ∧
      ∀ n ∈ S, let c : CellIndex hw A := ⟨i,(n:ℤ)⟩
        c.Drow ∈ Icc (0.4:ℝ) 0.5 ∧ c.θ ∈ Icc (0.4:ℝ) 0.5 ∧
          Int.fract (((c.n-c.p.cells.mp*c.ell:ℤ):ℝ)/c.p.cells.m) ∈ Icc (0.4:ℝ) 0.5 := by
  classical
  have hg : Int.gcd i.p.cells.B i.p.cells.D=1 := by
    rw [i.lift.center]
    exact (h.loud_returns i.j i.loud).2.2.2.1
  have hUs : (i.p.cells.U:ℝ)=i.u := by rw [i.lift.center]; rfl
  obtain ⟨T,hT,hF⟩ := plateau_cells (B:=i.p.cells.B) (D:=i.p.cells.D) (U:=i.p.cells.U)
    (m:=i.p.cells.m) (mp:=i.p.cells.mp)
    (by exact_mod_cast hC.largeD) (by exact_mod_cast (show (100:ℝ) ≤ i.p.cells.m from by linarith only [hC.m]))
    (by simpa only [hUs] using hC.wide) hg
  let S := T.image Int.toNat
  have hS : S ⊆ range i.U := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    apply Finset.mem_range.mpr
    have hUeq : i.p.cells.U=(i.U:ℤ) := by rw [i.lift.center]; rfl
    have hJ := (hF j hj).2.1
    rw [hUeq] at hJ
    have hUpos : (0:ℤ) < (i.U:ℤ) := (hF j hj).1.trans_lt hJ
    simpa only [Int.toNat_natCast] using (Int.toNat_lt_toNat hUpos).mpr hJ
  have hCard : S.card=T.card := card_image_of_injOn fun j hj k hk H => by
    have hJ := (hF j hj).1
    have hK := (hF k hk).1
    exact (Int.toNat_of_nonneg hJ).symm.trans ((congrArg Int.ofNat H).trans (Int.toNat_of_nonneg hK))
  refine ⟨S,hS,?_,?_⟩
  · change i.u/8000 ≤ (S.card:ℝ)
    rw [hCard,← hUs]
    exact hT
  · intro n hn
    let c : CellIndex hw A := ⟨i,(n:ℤ)⟩
    change c.Drow ∈ Icc (0.4:ℝ) 0.5 ∧ c.θ ∈ Icc (0.4:ℝ) 0.5 ∧
      Int.fract (((c.n-c.p.cells.mp*c.ell:ℤ):ℝ)/c.p.cells.m) ∈ Icc (0.4:ℝ) 0.5
    obtain ⟨j,hj,hjn⟩ := mem_image.mp hn
    have hN : c.n=j := by change (n:ℤ)=j; rw [← hjn,Int.toNat_of_nonneg (hF j hj).1]
    obtain ⟨hj₀,hj₁,ell,hEll₀,hEll₁,hCN,hDN,hMN⟩ := hF j hj
    have hForce : c.ell=ell := by
      unfold CellIndex.ell
      rw [hN]
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨by linarith only [hDN.1],by linarith only [hDN.2]⟩
    have hD : 0 < (c.p.cells.D:ℝ) := by exact_mod_cast c.p.cells.Dpos
    have hm : 0 < (c.p.cells.m:ℝ) := by exact_mod_cast c.p.cells.mpos
    refine ⟨?_,?_,?_⟩
    · unfold CellIndex.Drow Int.fract
      rw [show ⌊(c.p.cells.D:ℝ)*c.n/c.p.cells.U⌋=ell from hForce,hN]
      exact hDN
    · unfold CellIndex.θ CenterData.θ CenterData.residue
      rw [hForce]
      have h := intervalRows_mem.mp hCN
      exact ⟨(le_div_iff₀ hD).mpr (by linarith only [h.1]),(div_le_iff₀ hD).mpr (by linarith only [h.2])⟩
    · rw [CellIndex.integer_div_fract c.p.cells.mpos,hN,hForce]
      have h := intervalRows_mem.mp hMN
      exact ⟨(le_div_iff₀ hm).mpr (by linarith only [h.1]),(div_le_iff₀ hm).mpr (by linarith only [h.2])⟩

theorem alignedAmplitude_eventually (h : Realization hw) (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      IteratedBudget 2 M i.alignedAmplitude ∧
      (∀ y, i.alignedAmplitude y≠0 → y ∈ Icc (0:ℝ) 1) ∧
      (∀ y ∈ Icc (0.43:ℝ) 0.52, plateauMass ≤ ‖i.alignedAmplitude y‖) ∧
      ∀ l : ℤ, i.rowCoeffs 0 l-i.rowCoeffs 1 l-i.rowCoeffs 2 l+i.rowCoeffs 3 l=
        ∫ y, i.alignedAmplitude y*waveR (phase i.p.tune.U i.p.tune.L i.p.eta i.p.cells.P l y) := by
  obtain ⟨M,hM,hF⟩ := CellIndex.cellAmp_power h hA 2
  have hF' := CellIndex.eventual_by_cell (hF.mono fun c hc => by
    simpa only [Real.rpow_zero,mul_one] using hc)
  have hs := CellIndex.eventual_by_cell ((CellIndex.xShift_power (hw:=hw) hA).eventually_small
    CellIndex.grow (sub_neg.mpr parameter_margins.2.1) (by norm_num : 0 < (0.01:ℝ)))
  have hCh := CellIndex.eventual_by_cell (CellIndex.plateau_compare h hA plateauMass_pos)
  have hD (i : ProfileIndex hw A) : i.p.shiftD ≠ 0 := by
    have h₀ := (timeShift_bounds h i).2.1.1
    have h₁ : 0 < 1/(2*(i.p.cells.E:ℝ)) := by
      have hE := (blocks i.j).E_valid.1.trans_le (blocks i.j).E_valid.2
      rw [i.lift.center]
      change 0 < 1/(2*((blocks i.j).E.curr:ℝ))
      positivity
    exact abs_pos.mp (h₁.trans_le h₀)
  refine ⟨M,hM,?_⟩
  filter_upwards [hF',hs,hCh,cellSmall_eventually h hA,fast_inv_genuine (hw:=hw) hA,
    H_continuous_eventually h hA] with i hF hs hCh hC hInv hCont
  have hU : 0 < i.U := (blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2
  refine ⟨averaged_budget hU (fun n _ => hF n),?_,?_,fun l => ?_⟩
  · intro x hx
    by_contra hN
    apply hx
    unfold alignedAmplitude averagedCell
    rw [sum_eq_zero (fun n hn => by
      by_contra hC
      exact hN (CellIndex.cellAmp_common_support (hs n) hC)),smul_zero]
  · intro y hy
    obtain ⟨S,hS,hCard,hSat⟩ := i.plateau_subset h hC
    let c (n : ℕ) : CellIndex hw A := ⟨i,(n:ℤ)⟩
    let v (n : ℕ) := (c n).leadingOuter (y-(c n).xShift)
    let w (n : ℕ) := (c n).leadingInner (y-(c n).xShift)
    have h := averaged_lower (C:=i.cellFamily) (x:=y) (ε:=plateauMass) hU (show CellIndex.δswitch ∈ Icc (0:ℝ) (1/40) by norm_num [CellIndex.δswitch,Set.mem_Icc])
      S hS hCard v w (fun n _ => ((c n).local_mask_ranges _).1) (fun n _ => ((c n).local_mask_ranges _).2)
      (fun n hn => (c n).cellPlateau hC (hs n) hy (hSat n hn).1 (hSat n hn).2.1 (hSat n hn).2.2)
      (fun n _ => hCh n y hy)
    change plateauMass ≤ ‖averagedCell (U:=i.U) i.cellFamily y‖
    calc
      plateauMass = 2*Real.sin (Real.pi*CellIndex.δswitch)^2/8000-plateauMass := by
        unfold plateauMass
        ring
      _ ≤ _ := h
  · exact i.aligned_exact hC hInv.1 hInv.2.2.2 (hD i) hCont (fun n _ => (hF n).1.continuous) l

end ProfileIndex
end KAM.III.History.LoudPhase
