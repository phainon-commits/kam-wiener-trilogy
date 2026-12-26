import KAM.III.PairLoudShapes
import KAM.II.PacketCenter

/-! The smooth preliminary displacement used for a negative profile shift. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet
open KAM.III.History.LoudPhase Set

def smoothSaw (ε : ℝ) : ℝ → ℝ :=
  extendChart (fun x => x-1/2) (ε/2) ε (1-ε) (1-ε/2)

theorem smoothSaw_periodic (ε : ℝ) : Function.Periodic (smoothSaw ε) 1 := by
  unfold smoothSaw extendChart
  exact periodize_periodic _

theorem smoothSaw_exact {ε x : ℝ} (hε : 0 < ε)
    (hx : Int.fract x ∈ Icc ε (1-ε)) :
    smoothSaw ε x = Int.fract x-1/2 :=
  extendChart_eq (by linarith) (by linarith) hx

theorem smoothSaw_smooth {ε : ℝ} (hε : 0 < ε) (m : ℕ∞) :
    ContDiff ℝ m (smoothSaw ε) :=
  extendChart_contDiff (contDiff_id.sub contDiff_const) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem smoothSaw_bound (ε x : ℝ) : |smoothSaw ε x| ≤ 1/2 := by
  unfold smoothSaw extendChart periodize
  rw [abs_mul]
  have h₁ := interior_bounds (ε/2) ε (1-ε) (1-ε/2) (Int.fract x)
  have h₂ : |Int.fract x-1/2| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [Int.fract_nonneg x],by linarith [Int.fract_lt_one x]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg h₁.1]; exact h₁.2)).trans h₂

def testShift (P D : ℕ) (b : ℤ) : ℤ :=
  if 0 ≤ b then 0 else ⌈(-(b:ℝ)*(P:ℝ))/(D:ℝ)⌉

def shiftedCarrier (P Q D : ℕ) (b : ℤ) : ℤ :=
  (Q:ℤ)+b*(P:ℤ)+testShift P D b*(D:ℤ)

theorem shiftedCarrier_positiveBranch {P Q D : ℕ} {b : ℤ} (hb : 0 ≤ b) :
    shiftedCarrier P Q D b = (Q:ℤ)+b*(P:ℤ) := by
  simp [shiftedCarrier,testShift,hb]

theorem shiftedCarrier_negativeBranch {P Q D : ℕ} (hD : 0 < D) {b : ℤ} (hb : b < 0) :
    (Q:ℤ) ≤ shiftedCarrier P Q D b ∧ shiftedCarrier P Q D b < (Q:ℤ)+(D:ℤ) := by
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hC := Int.le_ceil (-(b:ℝ)*(P:ℝ)/(D:ℝ))
  have hC' := Int.ceil_lt_add_one (-(b:ℝ)*(P:ℝ)/(D:ℝ))
  have hL := (div_le_iff₀ hD₀).mp hC
  have hU := mul_lt_mul_of_pos_right hC' hD₀
  rw [add_mul,div_mul_cancel₀ _ hD₀.ne',one_mul] at hU
  have h₁ : (Q:ℝ) ≤ (shiftedCarrier P Q D b:ℝ) := by
    simp only [shiftedCarrier,testShift,if_neg (not_le_of_gt hb),Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith
  have h₂ : (shiftedCarrier P Q D b:ℝ)<(Q:ℝ)+(D:ℝ) := by
    simp only [shiftedCarrier,testShift,if_neg (not_le_of_gt hb),Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

def testDisplacement (ε : ℝ) (P Q D : ℕ) (b : ℤ) (x : ℝ) : ℝ :=
  -(testShift P D b:ℝ)/(shiftedCarrier P Q D b:ℝ)*smoothSaw ε ((D:ℝ)*x)

theorem testDisplacement_phase {ε : ℝ} (hε : 0 < ε) (P Q D : ℕ) (b : ℤ) (x : ℝ)
    (hL : shiftedCarrier P Q D b ≠ 0)
    (hx : Int.fract ((D:ℝ)*x) ∈ Icc ε (1-ε)) :
    wave (shiftedCarrier P Q D b) (x+testDisplacement ε P Q D b x) =
      waveR ((testShift P D b:ℝ)/2)*wave ((Q:ℤ)+b*(P:ℤ)) x := by
  let n := testShift P D b
  let L := shiftedCarrier P Q D b
  let L₀ : ℤ := (Q:ℤ)+b*(P:ℤ)
  have hLr : (L:ℝ) ≠ 0 := by exact_mod_cast hL
  have hLe : (L:ℝ)=(L₀:ℝ)+(n:ℝ)*(D:ℝ) := by unfold L L₀ n shiftedCarrier; push_cast; rfl
  have h := smoothSaw_exact hε hx
  have he : (L:ℝ)*(x+testDisplacement ε P Q D b x) =
      (L₀:ℝ)*x+(n:ℝ)/2+((n*⌊(D:ℝ)*x⌋:ℤ):ℝ) := by
    rw [testDisplacement,h]
    change (L:ℝ)*(x+(-(n:ℝ)/(L:ℝ))*(Int.fract ((D:ℝ)*x)-1/2))=_
    unfold Int.fract
    push_cast
    rw [mul_add,show (L:ℝ)*((-(n:ℝ)/(L:ℝ))*((D:ℝ)*x-(⌊(D:ℝ)*x⌋:ℤ)-1/2)) =
      -(n:ℝ)*((D:ℝ)*x-(⌊(D:ℝ)*x⌋:ℤ)-1/2) by field_simp [hLr]]
    rw [hLe]
    ring
  rw [← Complex.ofReal_add]
  change wave L ((x+testDisplacement ε P Q D b x:ℝ):ℂ) = waveR ((n:ℝ)/2)*wave L₀ x
  rw [← waveR_cast_mul,he,waveR_add,waveR_add]
  have hW : waveR ((n*⌊(D:ℝ)*x⌋:ℤ):ℝ)=1 := by
    rw [show ((n*⌊(D:ℝ)*x⌋:ℤ):ℝ)=((n*⌊(D:ℝ)*x⌋:ℤ):ℝ)*1 by ring,waveR_cast_mul]
    exact wave_one _
  rw [hW,mul_one,waveR_cast_mul,mul_comm]

end KAM.III.Profile
