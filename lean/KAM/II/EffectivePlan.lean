import KAM.II.EffectiveProjection
import KAM.II.EffectiveSmooth
import KAM.II.EffectiveLipschitz
import KAM.II.EffectivePowers

/-! A list of scalar inequalities sufficient for the numerical continuation. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton
open Wiener (X proj)

def width (W : ℕ) := (1/32:ℝ)/W
def cutLoss (K : ℕ) := (1/128:ℝ)/K
def bandCost (W : ℕ) := (2*W:ℝ)^2 * Real.exp (4*Real.pi)
def inputError (δ : ℝ) := (1 + 2 * Real.exp (2*Real.pi))*δ
def slopeError (K : ℕ) (δ : ℝ) := (32*K:ℝ)*inputError δ
def outError (τ C : ℝ) (W K n : ℕ) (δ : ℝ) :=
  stepError (scale τ C (cutLoss K)) (slopeError K δ) (bandCost W) (inputError δ) (δ*δ) n

structure Plan (τ C r s : ℝ) (W K n H : ℕ) (δ : ℝ) : Prop where
  window : 0 < W
  cutoff : 0 < K
  steps : 0 < H
  pos : 0 < δ
  width_le : Shell.radius K ≤ width W
  tail : Real.exp (-((width W-Shell.radius K)*K)) ≤ δ/2
  near : inputError δ ≤ 1/2
  height : 2*width K + inputError δ ≤ 1/W
  slope : slopeError K δ ≤ 1/16
  mean : meanError (slopeError K δ) n ≤ 1/8
  source : Real.exp (4*Real.pi) * expCost W n ≤ δ*δ
  output : outError τ C W K n δ ≤ δ/2 / Real.exp (2*Real.pi)
  step : factor τ C s * (W:ℝ)^(s+τ+τ) * (H:ℝ)⁻¹ ≤ δ
  finish : Shell.conversion s * (K:ℝ)^s * inputError δ ≤ ((W:ℝ)^prec r s)⁻¹

variable {ω τ γ C r s t δ : ℝ} {W K n H : ℕ}

def advance (ω : ℝ) (W K n : ℕ) (F v : Strip.Seq) :=
  project K (v + correction ω W n F v)

theorem Plan.restart_error (p : Plan τ C r s W K n H δ)
    {F u v : Strip.Seq} (hu : Solution ω (width W) F u)
    (hv : Jet.Supported (Wiener.indices K) v) (hz : v 0 = 0)
    (he : size 0 (v-u) ≤ 2*δ) :
    size (Shell.radius K) (u-v) ≤ inputError δ := by
  have hk := p.cutoff
  have hw := p.window
  have hd := p.pos
  have h₁ := (norm_by_derivative hu.deriv hu.normalized).trans hu.small
  have h₂ : Shell.radius K * K ≤ 1 := by
    unfold Shell.radius; rw [div_mul_cancel₀ _ (by positivity)];norm_num
  have h₃ := ((hv.mem 0).sub (hu.mem.restrict (by unfold width;positivity : 0 ≤ width W)).1).1
  have h₄ := restart_bound hu.mem hu.normalized (h₁.trans (by norm_num))
    (by unfold Shell.radius;positivity) p.width_le h₂ le_rfl h₃
  rw [project_id hv hz] at h₄
  exact h₄.trans ((add_le_add p.tail (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans
    (by unfold inputError;linarith))

theorem Plan.step_error (p : Plan τ C r s W K n H δ)
    (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    {f : X} (hf : ‖f‖ ≤ 1) (hp : proj W f = f)
    {u v : Strip.Seq} (hu : Solution ω (width W) (Jet.unpack r f) u) (hr : RealSeq u)
    (hv : Jet.Supported (Wiener.indices K) v) (hz : v 0 = 0)
    (he : size 0 (v-u) ≤ 2*δ) :
    size 0 (advance ω W K n (Jet.unpack r f) v - u) ≤ δ ∧
    Mem 0 (advance ω W K n (Jet.unpack r f) v - u) := by
  have hw := p.window
  have hk := p.cutoff
  have hw' : 1 ≤ (W:ℝ) := Nat.one_le_cast.mpr hw
  have hk' : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr hk
  have h₀ : 0 < width K := by unfold width;positivity
  have h₁ : width K ≤ Shell.radius K := by
    unfold width Shell.radius;exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : 2 * cutLoss K < width K := by
    unfold width cutLoss;rw [← mul_div_assoc];exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have h₃ : width K ≤ 1 := by
    unfold width;rw [div_le_iff₀ (by positivity)];linarith
  have h₄ : width K ≤ width W := h₁.trans p.width_le
  have h₅ : width K ≤ 2/W := h₄.trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hF := force_of_proj r hp
  have hW := Jet.proj_support r W f
  rw [hp] at hW
  have hB : size (2/W) (Jet.unpack r f) ≤ Real.exp (4*Real.pi) := by
    exact (finite_source (r:=r) (D:=1) hw hp (fun i _ => by
      rw [one_mul];exact Wiener.weight_ge_one a.reg i)).trans
      (by rw [mul_one];exact mul_le_of_le_one_right (by positivity) hf)
  have hη := (mul_le_mul_of_nonneg_right
    (((hF.1 _).restrict h₅).2.trans hB) (by unfold expCost;positivity : 0 ≤ expCost W n)).trans p.source
  have he₀ := p.restart_error hu hv hz he
  have hh := ((hu.mem.restrict p.width_le).1.sub (hv.mem _)).1.derivative h₀
  rw [show Shell.radius K - width K = width K by unfold Shell.radius width;ring] at hh
  have hde : size (width K) (D (v-u)) ≤ slopeError K δ := by
    rw [← neg_sub,show D (-(u-v)) = -D (u-v) from map_neg (Coeff.diagonal mode) _,
      size_neg,slopeError,show (32*K:ℝ) = (width K)⁻¹ by unfold width;rw [inv_div];ring]
    exact hh.2.trans (mul_le_mul_of_nonneg_left he₀ (by positivity))
  have he₁ := (((hu.mem.restrict p.width_le).1.sub
    (hv.mem _)).1.restrict h₁).2.trans he₀
  have hu₁ := shrink_solution hu h₄
  have hv' : size (width K) v ≤ 1 := by
    have ha := (hu₁.mem.sub (hu₁.mem.sub (hv.mem _)).1).2
    rw [sub_sub_cancel] at ha
    linarith [p.near,(norm_by_derivative hu₁.deriv hu₁.normalized).trans hu₁.small]
  have hdv := ((hv.mem (Shell.radius K)).derivative h₀).1
  rw [show Shell.radius K - width K = width K by unfold Shell.radius width;ring] at hdv
  have hσ : 0 < cutLoss K := by unfold cutLoss;positivity
  have hc := correction_bound a.irr h.dio h.tau h.gamma hσ h₂ h₃ (h.bounds _ hσ)
    hF hW (smooth_force hw' hF hB) hu₁ hr (hv.mem _) hz hdv hv' he₁ p.height hη hde p.slope p.mean
  have hc₀ := hc.1.restrict (by linarith : 0 ≤ width K - cutLoss K - cutLoss K)
  have ht : (width W-Shell.radius K)*K ≤ (width W-0)*K := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb := (norm_by_derivative hu.deriv hu.normalized).trans hu.small
  have hx := restart_bound hu.mem hu.normalized (hb.trans (by norm_num))
    le_rfl (h₀.le.trans h₄) (by simp) ht hc₀.1
  let y := advance ω W K n (Jet.unpack r f) v
  have hy : Mem 0 (y-u) :=
    (((project_support _ _).mem 0).sub (hu.mem.restrict (h₀.le.trans h₄)).1).1
  refine ⟨?_,hy⟩
  change size 0 (y-u) ≤ δ
  rw [← neg_sub,size_neg]
  have hl := hc₀.2.trans (hc.2.trans p.output)
  have hl' := (le_div_iff₀' (Real.exp_pos _)).mp hl
  exact hx.trans ((add_le_add p.tail hl').trans_eq (add_halves δ))

end KAM.II.Effective
