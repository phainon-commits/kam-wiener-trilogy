import KAM.II.LagConvergence
import KAM.I.WaveResponse

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

def lagrangeCenter (u w : Strip.Seq) : ℂ := conv (slope u) w 0

def normalizeWave (u w : Strip.Seq) : Strip.Seq :=
  w-spike 0 (lagrangeCenter u w)

theorem lagrangeCenter_bound {R : ℝ} {u w : Strip.Seq}
    (hR : 0 ≤ R) (hu : Mem R (D u)) (hw : Mem R w) :
    ‖lagrangeCenter u w‖ ≤ size R (slope u)*size R w :=
  (((mem_slope hu).product hw hR).1.mean_bound).trans ((mem_slope hu).product hw hR).2

theorem normalizeWave_mem {R : ℝ} {u w : Strip.Seq}
    (hR : 0 ≤ R) (hu : Mem R (D u)) (hw : Mem R w) :
    Mem R (normalizeWave u w) ∧
      size R (normalizeWave u w) ≤ (1+size R (slope u))*size R w := by
  have h := hw.sub (mem_spike R 0 (lagrangeCenter u w))
  refine ⟨h.1,h.2.trans ?_⟩
  rw [size_spike,weight_zero,one_mul,add_mul,one_mul]
  exact add_le_add_right (lagrangeCenter_bound hR hu hw) _

theorem D_normalizeWave (u w : Strip.Seq) : D (normalizeWave u w)=D w := by
  unfold normalizeWave
  change (Coeff.diagonal mode) (_-_) = _
  rw [map_sub]
  have h (c : ℂ) : D (spike 0 c)=0 := by
    funext j
    simp only [Coeff.diagonal_apply]
    by_cases h : j=0
    · subst j
      simp [mode]
    · simp [spike,h]
  change D w-D (spike 0 (lagrangeCenter u w))=D w
  rw [h,sub_zero]

theorem normalizeWave_mean {R : ℝ} {u w : Strip.Seq}
    (hR : 0 ≤ R) (hu : Mem R (D u)) (hw : Mem R w) :
    conv (slope u) (normalizeWave u w) 0=0 := by
  rw [normalizeWave,conv_comm,hw.sub_conv (mem_spike _ _ _) (mem_slope hu) hR,conv_comm w]
  have he (c : ℂ) : spike 0 c = c • unit := by
    funext j
    simp only [spike,unit,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  rw [he,scale_conv,unit,unit_conv,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Strip.slope_zero,
    mul_one,lagrangeCenter,sub_self]

theorem translate_normalizeWave_diff (ω : ℝ) (u w : Strip.Seq) :
    translate ω (normalizeWave u w) - normalizeWave u w = translate ω w - w := by
  funext j
  have h (c : ℂ) : translate ω (spike 0 c) = spike 0 c := by
    funext k
    by_cases hk : k=0
    · subst k
      simp [translate]
    · simp [translate,spike,hk]
  simp only [normalizeWave,Pi.sub_apply,translate,mul_sub]
  rw [show wave j ω * spike 0 (lagrangeCenter u w) j = spike 0 (lagrangeCenter u w) j from
    congrFun (h _) j]
  ring

end KAM.II
