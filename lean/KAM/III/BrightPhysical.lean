import KAM.III.BrightGrid
import KAM.III.FlowJetData
import KAM.III.LedgerRationalA

/-! Physical curvature layers from the endpoint jets. -/
noncomputable section
namespace KAM.III.Bright
open Set KAM.II.Packet

theorem layerThreshold_lower {P w : ℝ} (hP : 1 ≤ P) (hw : 0 ≤ w) :
    P^(0.48542:ℝ) ≤ layerThreshold P w := by
  unfold layerThreshold
  apply Real.rpow_le_rpow_of_exponent_le hP
  linarith [rationalA_range.2]

theorem physical_layers : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {u v : KAM.I.Strip.Seq} {P C w : ℝ} {U : ℕ},
      1 ≤ P → 0 ≤ w → P^(0.5:ℝ)/2 ≤ (U:ℝ) →
      Flow.EndpointJets u v (U:ℝ) P C →
      (∀ x, |Flow.liftJet v 3 x| ≤ P^(0.996:ℝ)) →
      4*C ≤ P^(0.0000199:ℝ) → 16 ≤ P^(0.08042:ℝ) → 2*K ≤ P^(0.00842:ℝ) →
      Nonempty (Layer P U (layerThreshold P w) (Flow.liftJet v 2)
        (weight (Flow.liftJet v 2) (layerThreshold P w))
        ((2*K/layerThreshold P w)*P^(0.996:ℝ)) (max 44 (29*K))) := by
  obtain ⟨K,hK,hχ⟩ := cutoff_deriv_bound
  refine ⟨K,hK,?_⟩
  intro u v P C w U hP hw hU hjet hthird hlate₁ hlate₂ hlate₃
  let T := layerThreshold P w
  let B := P^(0.00193:ℝ)
  let N := ⌈B⌉₊
  let D := C*(U:ℝ)^5*P^(0.4950501:ℝ)
  let f (i : ℕ) := Flow.liftJet v (i+2)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hU₀ : 0 < (U:ℝ) := (by positivity : 0 < P^(0.5:ℝ)/2).trans_le hU
  have hB : 1 ≤ B := Real.one_le_rpow hP (by norm_num)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hc : B ≤ (N:ℝ) := Nat.le_ceil B
  have hNc : 0 < (N:ℝ) := hB₀.trans_le hc
  have hN : 0 < N := Nat.cast_pos.mp hNc
  have hcount : (N:ℝ) ≤ 2*P^(0.00193:ℝ) := by
    have H := Nat.ceil_lt_add_one hB₀.le
    change (N:ℝ) < B+1 at H
    change (N:ℝ) ≤ 2*B
    linarith
  have hT : 0 < T := by unfold T layerThreshold; positivity
  have hTlo : P^(0.48542:ℝ) ≤ T := layerThreshold_lower hP hw
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hjet.positive
  have hD : 0 ≤ D := by unfold D; positivity
  have hwidth : Cells.step U/(N:ℝ) ≤ P^(-0.00193:ℝ)*Cells.step U := by
    rw [Real.rpow_neg hP₀.le]
    change Cells.step U/(N:ℝ) ≤ B⁻¹*Cells.step U
    rw [mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (step_nonneg U) hB₀ hc
  have jet (i : ℕ) (x : ℝ) : HasDerivAt (f i) (f (i+1) x) x := by
    simpa only [f,show i+1+2=i+2+1 by omega] using hjet.dψ (i+2) x
  have hrem : D*(Cells.step U/(N:ℝ))^5 ≤ T/4 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (step_nonneg U) hNc.le) hwidth 5) hD).trans ?_
    have hpow : (P^(-0.00193:ℝ))^5=P^(-0.00965:ℝ) := by
      rw [← Real.rpow_natCast (P^(-0.00193:ℝ)) 5, ← Real.rpow_mul hP₀.le]
      norm_num
    calc
      D*(P^(-0.00193:ℝ)*Cells.step U)^5 = C*P^(0.4854001:ℝ) := by
        have he : (U:ℝ)^5*(((U:ℝ)⁻¹)^5) = 1 := by field_simp [hU₀.ne']
        unfold D Cells.step
        rw [mul_pow,hpow]
        calc
          _ = C*((U:ℝ)^5*(((U:ℝ)⁻¹)^5))*(P^(0.4950501:ℝ)*P^(-0.00965:ℝ)) := by ring
          _ = _ := by rw [he,mul_one,← Real.rpow_add hP₀]; norm_num
      _ ≤ P^(0.48542:ℝ)/4 := by
        have ht := mul_le_mul_of_nonneg_right hlate₁ (Real.rpow_nonneg hP₀.le _ : 0 ≤ P^(0.4854001:ℝ))
        rw [mul_assoc,← Real.rpow_add hP₀,show (0.0000199:ℝ)+0.4854001=0.48542 by norm_num] at ht
        linarith
      _ ≤ T/4 := by linarith
  have hHalo : 0 ≤ arcHalo P U := by unfold arcHalo Cells.step; positivity
  have hclose (x y : ℝ) (hxy : |x-y| ≤ arcHalo P U) : |f 0 x-f 0 y| ≤ T/4 := by
    have hV := derivative_variation (f 0) (f 1) (jet 0) (P^(0.996:ℝ)) hthird y (x-y)
    rw [show y+(x-y)=x by ring] at hV
    have hs : Cells.step U ≤ 2*P^(-0.5:ℝ) := by
      rw [Cells.step,Real.rpow_neg hP₀.le]
      calc
        (U:ℝ)⁻¹ ≤ (P^(0.5:ℝ)/2)⁻¹ := inv_anti₀ (by positivity) hU
        _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hP₀ (0.5:ℝ))]
    have hh : arcHalo P U*P^(0.996:ℝ) ≤ 4*P^(0.405:ℝ) := by
      unfold arcHalo
      calc
        _ ≤ (2*P^(-0.091:ℝ)*(2*P^(-0.5:ℝ)))*P^(0.996:ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        _ = _ := by
          calc
            _ = 4*(P^(-0.091:ℝ)*P^(-0.5:ℝ)*P^(0.996:ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_add hP₀,← Real.rpow_add hP₀]; norm_num
    have hl := mul_le_mul_of_nonneg_right hlate₂ (Real.rpow_nonneg hP₀.le _ : 0 ≤ P^(0.405:ℝ))
    rw [← Real.rpow_add hP₀,show (0.08042:ℝ)+0.405=0.48542 by norm_num] at hl
    have hb := mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hP₀.le _ : 0 ≤ P^(0.996:ℝ))
    rw [mul_comm _ (arcHalo P U)] at hb
    nlinarith only [hV,hh,hl,hb,hTlo]
  have hd : Continuous (f 1) :=
    continuous_iff_continuousAt.mpr fun x => (jet 1 x).continuousAt
  have hreg := weight_regular hK₀ hT (Real.rpow_nonneg hP₀.le (0.996:ℝ)) hχ (jet 0) hd hthird
  have hM : (2*K/T)*P^(0.996:ℝ) ≤ P^(0.519:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hT]
    calc
      _ ≤ P^(0.00842:ℝ)*P^(0.996:ℝ) := mul_le_mul_of_nonneg_right hlate₃ (by positivity)
      _ = P^(0.519:ℝ)*P^(0.48542:ℝ) := by
        rw [← Real.rpow_add hP₀,← Real.rpow_add hP₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hTlo (by positivity)
  exact grid_patches f hN hT hK₀ hD hχ (fun i _ => jet i) (hjet.chart 5 le_rfl)
    hwidth hcount hrem hHalo hclose hreg hM hB₀.le

end KAM.III.Bright
