import KAM.III.PairLoudCenters
import KAM.III.PairHistoryScales

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I

def Block.centers (b : History.Block) (h : b.loud=true) (H : ℕ) : CenterData := by
  have hU := b.U_valid.1.trans_le b.U_valid.2
  have hD := b.D_valid.1.trans_le b.D_valid.2
  have hV := b.U_valid.1
  refine
    { B := b.B.curr
      D := b.D.curr
      E := b.E.curr
      U := b.U.curr
      V := b.U.prev
      m := (coeff b.slow).curr
      mp := (coeff' b.slow).curr
      h := (coeff b.slow).prev
      hp := (coeff' b.slow).prev
      H := H
      e := floorDigit b.D.curr (preExponent-1)
      sigma := (-1:ℤ)^b.slow
      Dpos := by exact_mod_cast hD
      Upos := by exact_mod_cast hU
      mpos := by
        have hh := (slowLength_spec b.D.curr).2
        rw [show b.slow=slowLength b.D.curr by simp [History.Block.slow,h]]
        exact_mod_cast (Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hD) _).trans_le hh))
      Vpos := by exact_mod_cast hV
      Hnn := by positivity
      predecessor := by change ((floorDigit b.D.curr (preExponent-1)*b.D.curr+b.B.curr:ℕ):ℤ)=_; push_cast; rfl
      current := by exact_mod_cast (b.loud_scale h).1
      previous := by exact_mod_cast (b.loud_scale h).2.1
      determinant := coeff_det _
      unit := by rw [← pow_mul]; simp }

theorem Block.centers_P (b : History.Block) (h : b.loud=true) (H : ℕ) :
    (Block.centers b h H).P=b.P.curr := by
  change ((b.U.curr:ℤ)^2+b.U.prev)=((b.U.curr*b.U.curr+b.U.prev:ℕ):ℤ)
  push_cast
  ring

theorem Block.centers_E (b : History.Block) (h : b.loud=true) (H : ℕ) :
    (Block.centers b h H).E=b.E.curr := rfl

theorem Block.centers_U (b : History.Block) (h : b.loud=true) (H : ℕ) :
    (Block.centers b h H).U=b.U.curr := rfl

structure Tuning where
  U : ℝ
  m : ℝ
  L : ℝ
  ratio : ℝ
  κ : ℝ
  K₂ : ℝ
  Upos : 0 < U
  mpos : 0 < m
  Lpos : 0 < L
  Ratiopos : 0 < ratio
  Ratiosmall : ratio < 1
  κsmall : 0 < 1+κ

def Tuning.b (s : Tuning) : ℝ := 2*s.U^2*s.K₂/(s.L*(1-s.ratio))
def Tuning.Lstar (s : Tuning) : ℝ := 2*s.U*s.m*s.K₂^2*(1+s.κ)/(3*(1-s.ratio))
def Tuning.K₃ (s : Tuning) : ℝ := s.L*(1-s.ratio)*s.b^2/(6*s.U^3)
def Tuning.C₃ (s : Tuning) : ℝ := s.κ*(1-s.ratio)*s.b^2/6

theorem Tuning.cubic_mass (s : Tuning) : s.K₃*(1+s.κ)=s.Lstar/(s.m*s.L) := by
  have hU := s.Upos.ne'
  have hm := s.mpos.ne'
  have hL := s.Lpos.ne'
  have hRatio : 1-s.ratio ≠ 0 := (sub_pos.mpr s.Ratiosmall).ne'
  unfold Tuning.K₃ Tuning.Lstar Tuning.b
  field_simp
  try ring

theorem Tuning.quadratic_mass (s : Tuning) : s.L*(1-s.ratio)*s.b/(2*s.U^2)=s.K₂ := by
  have hU := s.Upos.ne'
  have hL := s.Lpos.ne'
  have hRatio : 1-s.ratio ≠ 0 := (sub_pos.mpr s.Ratiosmall).ne'
  unfold Tuning.b
  field_simp
  try ring

theorem Tuning.cubic_round (s : Tuning) {P : ℝ} (h : |s.Lstar-s.L| ≤ P) :
    |s.K₃*(1+s.κ)-1/s.m| ≤ P/(s.m*s.L) := by
  rw [s.cubic_mass,show s.Lstar/(s.m*s.L)-1/s.m=(s.Lstar-s.L)/(s.m*s.L) by
    field_simp [s.mpos.ne',s.Lpos.ne'],abs_div,abs_of_pos (mul_pos s.mpos s.Lpos)]
  exact div_le_div_of_nonneg_right h (mul_pos s.mpos s.Lpos).le

theorem Tuning.correction_cubic (s : Tuning) (x : ℝ) :
    s.L*((1-s.ratio)*s.b^2/6+s.C₃)*(x/s.U)^3 = s.K₃*(1+s.κ)*x^3 := by
  unfold Tuning.C₃ Tuning.K₃
  have hU := s.Upos.ne'
  field_simp
  try ring

end KAM.III.History.LoudPhase
