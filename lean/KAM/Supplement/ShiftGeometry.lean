import KAM.Supplement.ShiftSourceEval
import KAM.Supplement.ShiftDirectLower

/-! Uniform carrier geometry for all offsets bounded by a fixed fraction of tP. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Set Filter
open scoped Topology

def shiftAffine (ampl x : ℝ) : ℝ := x+ampl*(Int.fract x-1/2)

theorem shift_fract_center (x : ℝ) : |Int.fract x-1/2| ≤ 1/2 :=
  abs_le.mpr ⟨by linarith [Int.fract_nonneg x],by linarith [Int.fract_lt_one x]⟩

theorem shift_affine_arg {P s : ℕ} (hs : s ≤ P) (ampl x : ℝ) :
    ((P-s:ℕ):ℝ)*shiftAffine ampl x+(s:ℝ)/2+(s:ℝ)*(⌊x⌋:ℤ)-(P:ℝ)*x =
      (((P-s:ℕ):ℝ)*ampl-(s:ℝ))*(Int.fract x-1/2) := by
  rw [Nat.cast_sub hs]
  unfold shiftAffine Int.fract
  ring

theorem shift_affine_phase {P s : ℕ} {J : ℤ} (hL : (shiftCarrier P J s:ℝ) ≠ 0)
    (x : ℝ) : wave (shiftCarrier P J s) (shiftAffine (shiftAmplitude P J s) x) =
      waveR (-(shiftTurns P J s:ℝ)/2)*wave J x := by
  let L := shiftCarrier P J s
  let ampl := shiftAmplitude P J s
  let n := shiftTurns P J s
  have hA : (L:ℝ)*shiftAffine ampl x = (L:ℝ)*(x+ampl*(x-1/2)) + ((-(n*⌊x⌋):ℤ):ℝ) := by
    unfold shiftAffine Int.fract
    push_cast
    have hCancel : (L:ℝ)*ampl=(n:ℝ) := shift_amplitude_cancel hL
    linear_combination -(⌊x⌋:ℝ)*hCancel
  change wave L (shiftAffine ampl x) = _
  rw [← waveR_cast_mul,hA,waveR_add,waveR_cast_mul]
  have hi : waveR ((-(n*⌊x⌋):ℤ):ℝ)=1 := by
    simpa only [waveR,zero_add] using (shift_wave_add_int 1 (-(n*⌊x⌋)) 0).trans (wave_zero _)
  rw [hi,mul_one]
  push_cast
  exact shift_wave_affine hL x

theorem shift_target_offset (P Q : ℕ) (b : ℤ) :
    |(shiftTarget P Q b:ℝ)-(Q:ℝ)| = |(b:ℝ)| *(P:ℝ) := by
  unfold shiftTarget
  push_cast
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (show (0:ℝ)≤P from Nat.cast_nonneg P)]

theorem shift_carrier_window {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (b : ℤ) (s : ℕ)
    (hξb : |(b:ℝ)| *(P:ℝ)/(Q:ℝ) ≤ 1)
    {e : ℝ} (he : |(b:ℝ)| *(P:ℝ)/(Q:ℝ)+2*((s:ℝ)/P)+1/(2*(Q:ℝ)) ≤ e)
    (he' : e ≤ 1/2) :
    let J := shiftTarget P Q b
    let L := shiftCarrier P J s
    |(L:ℝ)-(Q:ℝ)| ≤ (Q:ℝ)*e ∧ (Q:ℝ)/2 ≤ (L:ℝ) ∧ (L:ℝ) ≤ 2*(Q:ℝ) ∧
      |shiftAmplitude P J s| ≤ 4*((s:ℝ)/P)+(Q:ℝ)⁻¹ := by
  let J := shiftTarget P Q b
  let L := shiftCarrier P J s
  let n := shiftTurns P J s
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hBase := shift_target_offset P Q b
  have hj : |(J:ℝ)| ≤ 2*(Q:ℝ) := by
    have hh := (div_le_iff₀ hq).mp hξb
    have hJ : |(J:ℝ)| ≤ |(J:ℝ)-(Q:ℝ)|+|(Q:ℝ)| := by
      calc
        _ = |((J:ℝ)-(Q:ℝ))+(Q:ℝ)| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos hq] at hJ
    change |(J:ℝ)-(Q:ℝ)|= _ at hBase
    rw [hBase] at hJ
    linarith only [hJ,hh]
  have hn : |(n:ℝ)| ≤ 2*(Q:ℝ)*((s:ℝ)/P)+1/2 := (shift_turns_bound hP J s).trans (by
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hj (by positivity)) le_rfl)
  have hClose : |(L:ℝ)-(Q:ℝ)| ≤ (Q:ℝ)*e := by
    have heL : (L:ℝ)-(Q:ℝ)=(J:ℝ)-(Q:ℝ)-(n:ℝ) := by unfold L n shiftCarrier; push_cast; ring
    rw [heL]
    have hSum := (abs_sub _ _).trans (add_le_add hBase.le hn)
    refine hSum.trans ?_
    have hh := mul_le_mul_of_nonneg_left he hq.le
    rw [mul_add,mul_add,show (Q:ℝ)*(|(b:ℝ)| *(P:ℝ)/(Q:ℝ)) = |(b:ℝ)| *(P:ℝ) by field_simp,
      show (Q:ℝ)*(1/(2*(Q:ℝ)))=1/2 by field_simp] at hh
    nlinarith only [hh]
  have hBound := abs_le.mp (hClose.trans (mul_le_mul_of_nonneg_left he' hq.le))
  have hLow : (Q:ℝ)/2 ≤ (L:ℝ) := by linarith only [hBound.1]
  have hHigh : (L:ℝ) ≤ 2*(Q:ℝ) := by linarith only [hBound.2,hq.le]
  refine ⟨hClose,hLow,hHigh,?_⟩
  change |(n:ℝ)/(L:ℝ)| ≤ _
  have hL₀ := (half_pos hq).trans_le hLow
  rw [abs_div,abs_of_pos hL₀]
  calc
    _ ≤ (2*(Q:ℝ)*((s:ℝ)/P)+1/2)/((Q:ℝ)/2) := (div_le_div_of_nonneg_right hn hL₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hq) hLow)
    _ = _ := by field_simp [hq.ne']; ring

theorem shift_affine_arg_near {P s : ℕ} {J : ℤ} (hP : 0 < P) (hs : s ≤ P)
    (hL : 0 < (shiftCarrier P J s:ℝ)) {x y E : ℝ} (_hE : 0 ≤ E)
    (hNear : |y-shiftAffine (shiftAmplitude P J s) x| ≤ E) :
    |((P-s:ℕ):ℝ)*y+(s:ℝ)/2+(s:ℝ)*(⌊x⌋:ℤ)-(P:ℝ)*x| ≤
      (P:ℝ)*E+(P:ℝ)/(4*(shiftCarrier P J s:ℝ)) := by
  let ampl := shiftAmplitude P J s
  let L := shiftCarrier P J s
  have he : ((P-s:ℕ):ℝ)*y+(s:ℝ)/2+(s:ℝ)*(⌊x⌋:ℤ)-(P:ℝ)*x =
      ((P-s:ℕ):ℝ)*(y-shiftAffine ampl x)+(((P-s:ℕ):ℝ)*ampl-(s:ℝ))*(Int.fract x-1/2) := by
    rw [← shift_affine_arg hs ampl x]
    ring
  have ha := shift_match_error hP hs hL.ne'
  rw [abs_of_pos hL] at ha
  have hf : |(((P-s:ℕ):ℝ)*ampl-(s:ℝ))*(Int.fract x-1/2)| ≤ (P:ℝ)/(4*(L:ℝ)) := by
    rw [abs_mul]
    exact (mul_le_mul ha (shift_fract_center x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ hf)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (P-s))]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le P s)) hNear (abs_nonneg _) (Nat.cast_nonneg P)

end KAM.Supplement
