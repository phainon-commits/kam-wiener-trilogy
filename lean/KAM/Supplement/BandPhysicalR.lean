import KAM.Supplement.BandPhysical
import KAM.Supplement.BandInverseR
import KAM.Supplement.WideJetLow

/-! Physical extraction on ReadyPairs. Only the single-inverse cost
uses the fixed constant of the initial prefix and bounded delay. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)

theorem band_physicalR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) (d : ℕ) :
    ∃ Cmargin K : ℝ, 0<Cmargin ∧ 0<K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ)≤((d:ℝ)+1)*sp.P j-Cmargin*rad (sp.P j)*sp.P j →
      ∀ (G : X) (L : ℕ), 0<L → (L:ℝ)≤2*(sp.Q j:ℝ) →
        ‖G‖≤rad (sp.P j) → band m G →
        let P := sp.P j
        let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
        let u := axis ω r 0 G
        let v := axis ω r 0 (proj H G)
        let F := Jet.unpack r (G-proj H G)
        ∃ b : Strip.Seq, Mem ((1/64:ℝ)/H) b ∧ conv (jacobi ω v) b=unit ∧
          ∃ p : Profile.Phase, degree d p ∧
            Profile.phaseDisplacement P L p=bandPhysicalDisplacement ω P d v b F ∧
            (∀ i : ℤ, ‖p.seq i‖≤K*(P:ℝ)^(0.2462:ℝ)) ∧
            (let E := u-(v+conv (Newton.slope v) (bandPhysicalDisplacement ω P d v b F))
             Mem 0 E ∧ (sp.Q j:ℝ)*size 0 E≤K*(P:ℝ)^(-0.2276:ℝ)) := by
  have hPos : ∀ j, 0<sp.P j := fun _ => ReadyPairs.den_pos hw _
  have hSizes := band_eventual_sizes_of sp.P sp.Q sp.p_top hPos (fun j => (sp.Q_bounds j).1) d
  have hInv : ∀ᶠ j in atTop, ∀ {a σ c B : ℝ} {X : Strip.Seq},
      0<c → c/(sp.P j:ℝ)≤σ → Energy a X B → ∀ back : Bool,
        let Z := Lattice.drop (sp.P j) (inverse back ω X)
        Mem (a-σ) Z ∧ size (a-σ) Z ≤ (2*Lattice.offCost c)*(sp.P j:ℝ)*B := by
    filter_upwards [slope_q_wideR sp,hSizes] with j hWide hSize
    intro a σ c B X hc hσ hX back
    exact band_inverse_offR sp j hWide.1 hSize.2 hc hσ hX back
  have hC : 0<wideTestInverseConstant sp.H := by
    have h₀ : 0<sp.H := zero_lt_one.trans_le sp.H_ge
    have hr : 0≤r := by norm_num [r]
    unfold wideTestInverseConstant
    refine mul_pos (add_pos (prefixSingleFactor_pos hr (by norm_num))
      (prefixSingleFactor_pos hr (by norm_num))) (Real.sqrt_pos_of_pos
        (mul_pos spacingConstant_pos ?_))
    unfold widePrefixFactor
    positivity
  exact band_physical_exact_of hw reg sp.P sp.Q d sp.p_top hPos (fun j => (sp.Q_bounds j).2)
    (hSizes.mono fun _ h => h.1) hInv (wideTestInverseConstant sp.H) hC
    (wide_test_prefix_cost sp) (band_low_jetR sp reg)

end KAM.Supplement
