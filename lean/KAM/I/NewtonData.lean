import KAM.I.StripRotation
import KAM.I.StripReciprocal
import KAM.I.StripDerivative
import KAM.I.Flux

/-! The lift, slope, defect, and flux source as actual Fourier series. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ : ℝ} {f g : Seq} {z : ℂ}

theorem Mem.eval_add (hf : Mem ρ f) (hg : Mem ρ g) (hz : |z.im| ≤ ρ) :
    eval (f+g) z = eval f z + eval g z := by
  simp only [eval, Pi.add_apply, add_mul]
  exact (hf.terms hz).of_norm.tsum_add (hg.terms hz).of_norm

theorem Mem.eval_sub (hf : Mem ρ f) (hg : Mem ρ g) (hz : |z.im| ≤ ρ) :
    eval (f-g) z = eval f z - eval g z := by
  simp only [eval, Pi.sub_apply, sub_mul]
  exact (hf.terms hz).of_norm.tsum_sub (hg.terms hz).of_norm

@[simp] theorem eval_neg (f : Seq) (z : ℂ) : eval (-f) z = -eval f z := by
  simp only [eval, Pi.neg_apply, neg_mul, tsum_neg]

theorem Mem.neg (hf : Mem ρ f) : Mem ρ (-f) := by simpa using (hf.scale (-1)).1

theorem mem_zero (ρ : ℝ) : Mem ρ 0 := by
  change Summable fun k => weight ρ k * ‖(0 : Strip.Seq) k‖
  simp

@[simp] theorem eval_unit (z : ℂ) : eval unit z = 1 := by
  simp [unit, eval_spike, wave, mode]

theorem eval_const (c z : ℂ) : eval (spike 0 c) z = c := by
  simp [eval_spike, wave, mode]

theorem eval_periodic (f : Seq) (z : ℂ) : eval f (z+1) = eval f z := by
  apply tsum_congr
  intro k
  have h : wave k 1 = 1 := by
    rw [wave, mul_one, show mode k = (k:ℂ)*(2 * (Real.pi:ℂ) * Complex.I) by
      simp only [mode, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [wave_translate, h, mul_one]

abbrev D (f : Seq) : Seq := Coeff.diagonal mode f

theorem D_translate (ω : ℝ) (f : Seq) : D (translate ω f) = translate ω (D f) := by
  funext k
  simp only [translate, D, Coeff.diagonal_apply, mul_left_comm]

theorem derivative_cost {σ : ℝ} (hf : Mem ρ f) (hs : 0 < σ) :
    Mem (ρ-σ) (D f) ∧ size (ρ-σ) (D f) ≤ σ⁻¹ * size ρ f := hf.derivative hs

end KAM.I.Strip

namespace KAM.I.Newton
open Strip

def Force (F : Strip.Seq) : Prop := (∀ ρ : ℝ, Mem ρ F) ∧ F 0 = 0

theorem finite_force {F : Strip.Seq} {s : Finset ℤ} (h : ∀ k ∉ s, F k = 0) (h₀ : F 0 = 0) :
    Force F := by
  refine ⟨fun ρ => summable_of_ne_finset_zero (s := s) ?_,h₀⟩
  intro k hk
  simp [mass, h k hk]

def lift (u : Strip.Seq) (z : ℂ) := z + eval u z
def slope (u : Strip.Seq) : Strip.Seq := unit + D u

def secondDiff (ω : ℝ) (u : Strip.Seq) : Strip.Seq :=
  (translate ω u - u) + (translate (-ω) u - u)

def residual (ω : ℝ) (F u : Strip.Seq) : Strip.Seq := secondDiff ω u - compose F u
def source (ω : ℝ) (F u : Strip.Seq) : Strip.Seq := -conv (slope u) (residual ω F u)

variable {ρ : ℝ} {F u : Strip.Seq} {z : ℂ}

theorem degree (u : Strip.Seq) (z : ℂ) : lift u (z+1) = lift u z + 1 := by
  rw [lift, lift, eval_periodic]
  ring

theorem eval_slope (hd : Mem ρ (D u)) (hz : |z.im| ≤ ρ) :
    eval (slope u) z = 1 + eval (D u) z := by
  rw [slope, (unit_mem ρ).eval_add hd hz, eval_unit]

theorem deriv_lift (hu : Mem ρ u) (hd : Mem ρ (D u)) (hz : |z.im| < ρ) :
    HasDerivAt (lift u) (eval (slope u) z) z := by
  rw [eval_slope hd hz.le]
  exact (hasDerivAt_id' z).add (hu.hasDeriv hz)

theorem mem_slope (hd : Mem ρ (D u)) : Mem ρ (slope u) := ((unit_mem ρ).add hd).1

theorem mem_diff (hu : Mem ρ u) (ω : ℝ) : Mem ρ (secondDiff ω u) :=
  (((hu.translate_bound ω).1.sub hu).1.add ((hu.translate_bound (-ω)).1.sub hu).1).1

theorem mem_residual (hp : 0 ≤ ρ) (hu : Mem ρ u) (hF : Force F) (ω : ℝ) :
    Mem ρ (residual ω F u) :=
  ((mem_diff hu ω).sub (compose_bound hu hp (hF.1 _)).1).1

theorem mem_source (hp : 0 ≤ ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hF : Force F) (ω : ℝ) : Mem ρ (source ω F u) :=
  ((mem_slope hd).product (mem_residual hp hu hF ω) hp).1.neg

theorem eval_residual (hu : Mem ρ u) (hF : Force F) (ω : ℝ) (hz : |z.im| ≤ ρ) :
    eval (residual ω F u) z = Flux.defect (ω:ℂ) (eval F) (lift u) z := by
  have hp := (abs_nonneg _).trans hz
  have h₁ := (hu.translate_bound ω).1
  have h₂ := (hu.translate_bound (-ω)).1
  rw [residual, (mem_diff hu ω).eval_sub (compose_bound hu hp (hF.1 _)).1 hz,
    eval_compose hu (hF.1 _) hz, secondDiff,
    (h₁.sub hu).1.eval_add (h₂.sub hu).1 hz, h₁.eval_sub hu hz, h₂.eval_sub hu hz,
    eval_translate, eval_translate, Complex.ofReal_neg, ← sub_eq_add_neg]
  unfold Flux.defect lift
  ring

theorem eval_source (hu : Mem ρ u) (hd : Mem ρ (D u)) (hF : Force F)
    (ω : ℝ) (hz : |z.im| ≤ ρ) :
    eval (source ω F u) z =
      -(eval (slope u) z * Flux.defect (ω:ℂ) (eval F) (lift u) z) := by
  have hp := (abs_nonneg _).trans hz
  rw [source, eval_neg, (mem_slope hd).eval_conv (mem_residual hp hu hF ω) hz,
    eval_residual hu hF ω hz]

end KAM.I.Newton
