import KAM.I.GridBox

/-! The preceding one-frequency solution at the initial width for the high restart. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip
open Wiener (X)
open scoped ComplexConjugate
variable {ω τ γ C r q ν A : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

def baseForce (_ : Box ω τ γ C r q ν A a b) (z : ℂ) :=
  shift A q z • Jet.unpack r a

def load (h : Box ω τ γ C r q ν A a b) (z w : ℂ) :=
  h.baseForce z + shift A ν w • Jet.unpack r b

def initial (_ : Box ω τ γ C r q ν A a b) (z : ℂ) :=
  branch ω τ C r (Jet.unpack r a) (shift A q z) 1

theorem base_force (z : ℂ) : Force (h.baseForce z) := by
  have he := (from_unit r a h.unit).cut_force 1
  change Force (cut 1 (Jet.unpack r a)) at he
  rw [h.base] at he
  exact force_scale _ he

theorem total_force (z w : ℂ) : Force (h.load z w) :=
  force_add_scaled (h.base_force z) h.band.1 _

theorem base_estimate {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Solution ω (2*radius q) (h.baseForce z) (h.initial z) ∧
    size (2*radius q) (D (h.initial z)) ≤ K τ C r * amount A ν ∧
    size (2*radius q) (h.initial z) ≤ 1/q ∧
    (conj (shift A q z) = shift A q z → RealSeq (h.initial z)) := by
  have d : Data r (Jet.unpack r a) := from_unit r a h.unit
  obtain ⟨hu,hreal⟩ := h.reg.at_level d (h.low_allowed hz)
  have hl := hu.solution
  rw [h.base] at hl
  have hq := h.qpos
  have hw : 2*radius q ≤ radius (level 1 / 2) := by
    simp only [level,pow_one,radius]
    field_simp
    linarith [h.hq]
  have hD := hl.deriv.restrict hw
  have hk := K_pos τ h.reg.positive r
  have h1 := hD.2.trans (hu.slope.trans (mul_le_of_le_one_right
    (mul_nonneg hk.le (norm_nonneg _)) (d.cut_mem _).2))
  refine ⟨⟨hl.normalized,(hl.mem.restrict hw).1,hD.1,hD.2.trans hl.small,
    fun w hw' => hl.exact_eq w (hw'.trans hw)⟩,
    h1.trans (mul_le_mul_of_nonneg_left (h.low_budget hz).1 hk.le),?_,hreal⟩
  apply ((norm_by_derivative hD.1 hl.normalized).trans h1).trans
  rw [le_div_iff₀ hq,mul_assoc]
  exact (small_product h.reg.tau h.reg.positive (h.low_budget hz).2).2.trans (by norm_num)

theorem approx {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 4) :
    Approx ω (2*radius q) (err r q (amount A ν) 1) (h.load z w) (h.initial z) := by
  obtain ⟨hsol,_,hh,_⟩ := h.base_estimate hz
  exact seed h.qpos (by linarith [h.reg.smooth,h.reg.tau]) h.positive.le
    ((h.high_budget hw).trans (by linarith [h.positive]))
    (h.base_force z) h.band (Wiener.mem_coeff (Wiener.weight_pos r) b)
    hsol (.inr hh)

end KAM.I.Shell.Box
