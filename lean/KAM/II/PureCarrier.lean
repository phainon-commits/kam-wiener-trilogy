import KAM.II.PureRows
import KAM.II.ColumnCarrier

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton MeasureTheory

def displacementPhase (u : Seq) (ν : ℝ) (x : ℝ) : ℝ := ν*(eval u x).re

theorem displacement_periodic (u : Seq) (ν : ℝ) :
    Function.Periodic (displacementPhase u ν) 1 := by
  intro x
  change ν*(eval u ((x+1:ℝ):ℂ)).re = ν*(eval u x).re
  rw [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]

theorem phase_data {u : Seq} (hu : Mem (1/2) u) (ν : ℝ) :
    ∃ d dd : ℝ → ℝ, (∀ x, HasDerivAt (displacementPhase u ν) (d x) x) ∧
      (∀ x, HasDerivAt d (dd x) x) ∧ Continuous dd ∧
      (∀ x, |dd x| ≤ 16*|ν| * size (1/2) u) := by
  obtain ⟨hD,hDb⟩ := derivative_cost hu (show 0 < (1/4:ℝ) by norm_num)
  have he : (1/2:ℝ)-1/4 = 1/4 := by norm_num
  rw [he] at hD hDb
  obtain ⟨hDD,hDDb⟩ := derivative_cost hD (show 0 < (1/4:ℝ) by norm_num)
  rw [sub_self] at hDD hDDb
  have h₀ := (hu.restrict (by norm_num : (0:ℝ) ≤ 1/2)).1
  have h₁ := (hD.restrict (by norm_num : (0:ℝ) ≤ 1/4)).1
  let d : ℝ → ℝ := fun x => ν*(eval (D u) x).re
  let dd : ℝ → ℝ := fun x => ν*(eval (D (D u)) x).re
  refine ⟨d,dd,?_,?_,continuous_const.mul
    (Complex.continuous_re.comp (hDD.continuous_eval le_rfl)),?_⟩
  · intro x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis h₀ h₁ x)).const_mul ν
  · intro x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis h₁ hDD x)).const_mul ν
  · intro x
    unfold dd
    rw [abs_mul]
    calc
      _ ≤ |ν| * ‖eval (D (D u)) x‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ ≤ |ν| * size 0 (D (D u)) := by gcongr; exact hDD.eval_bound (by simp)
      _ ≤ _ := by
        have hh := hDDb.trans (mul_le_mul_of_nonneg_left hDb
          (by norm_num : 0 ≤ (1/4:ℝ)⁻¹))
        calc
          _ ≤ |ν| * ((1/4:ℝ)⁻¹*((1/4:ℝ)⁻¹*size (1/2) u)) :=
            mul_le_mul_of_nonneg_left hh (abs_nonneg _)
          _ = _ := by ring

theorem scaled_carrier_eval {q : ℕ} (hq : 0 < q) {U u : Seq} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hU : Mem ρ U) (hr : RealSeq U)
    (he : Shell.realLift U = scaledLift q u) (L : ℕ) (x : ℝ) :
    eval (carrier (L:ℤ) U) x =
      Packet.waveR (displacementPhase u ((L:ℝ)/q) ((q:ℝ)*x)) * wave (L:ℤ) x := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [eval_carrier hU _ (by simpa using hρ), ← Shell.axis_embedding hr, he,
    ← Packet.waveR_cast_mul, displacementPhase, ← Packet.waveR_cast_mul, ← Packet.waveR_add]
  congr 1
  unfold scaledLift Shell.realLift
  push_cast
  field_simp [hq'.ne']
  ring

theorem scaled_carrier_row {q : ℕ} (hq : 0 < q) {U u : Seq} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hU : Mem ρ U) (hr : RealSeq U)
    (he : Shell.realLift U = scaledLift q u) (hu : Mem (1/2) u)
    (L : ℕ) (i : ℤ) :
    carrier (L:ℤ) U i =
      if (q:ℤ) ∣ i-(L:ℤ) then Packet.packetFourier
        (displacementPhase u ((L:ℝ)/q)) ((i-(L:ℤ))/(q:ℤ)) else 0 := by
  have hFc : Continuous (displacementPhase u ((L:ℝ)/q)) :=
    continuous_const.mul (Complex.continuous_re.comp (hu.continuous_eval (by norm_num)))
  have hF : Continuous (fun x => Packet.waveR (displacementPhase u ((L:ℝ)/q) x)) :=
    (wave_continuous 1).comp hFc
  rw [← (mem_carrier hU hρ (L:ℤ)).fourier hρ]
  simp_rw [← wave_flip i (Complex.conj_ofReal _),scaled_carrier_eval hq hρ hU hr he,
    mul_assoc,← wave_add,← sub_eq_add_neg]
  rw [show (L:ℤ)-i = -(i-(L:ℤ)) by ring]
  exact compressed_row q hq _ hF (fun x => congrArg Packet.waveR (displacement_periodic u ((L:ℝ)/q) x)) _

end KAM.II.Pure

