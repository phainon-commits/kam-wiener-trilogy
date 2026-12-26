import KAM.II.PacketWindow
import Mathlib.Tactic.GCongr

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory

def waveR (p : ℝ) : ℂ := wave 1 p

def unitSlope : ℝ := ‖mode 1‖

theorem waveR_norm (y : ℝ) : ‖waveR y‖ = 1 := by
  exact wave_real y 1

theorem ofReal_deriv {f : ℝ → ℝ} {d y : ℝ} (h : HasDerivAt f d y) :
    HasDerivAt (fun x => (f x : ℂ)) (d : ℂ) y := by
  exact h.ofReal_comp

theorem waveR_deriv {f : ℝ → ℝ} {d y : ℝ} (h : HasDerivAt f d y) :
    HasDerivAt (fun x => waveR (f x)) (mode 1 * (d : ℂ) * waveR (f y)) y := by
  change HasDerivAt (wave 1 ∘ fun x => (f x : ℂ)) _ y
  convert (wave_deriv_lag 1 (f y : ℂ)).scomp y (ofReal_deriv h) using 1
  all_goals try simp only [smul_eq_mul, waveR]
  all_goals try rfl
  all_goals ring

def localWave (l : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℂ := window l y * waveR (p y)

def localDF (l : ℝ) (d : ℝ → ℝ) (y : ℝ) : ℂ :=
  windowD l y + window l y * mode 1 * (d y : ℂ)

def localD (l : ℝ) (p d : ℝ → ℝ) (y : ℝ) : ℂ :=
  localDF l d y * waveR (p y)

def localDD (l : ℝ) (p d dd : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((windowDD l y : ℂ) + 2 * (windowD l y : ℂ) * mode 1 * (d y : ℂ) +
    (window l y : ℂ) * mode 1 * (dd y : ℂ) +
    (window l y : ℂ) * (mode 1)^2 * (d y : ℂ)^2) * waveR (p y)

theorem local_deriv (l : ℝ) {p d : ℝ → ℝ} {y : ℝ}
    (hp : HasDerivAt p (d y) y) :
    HasDerivAt (localWave l p) (localD l p d y) y := by
  unfold localWave localD localDF
  convert (ofReal_deriv (window_deriv l y)).mul (waveR_deriv hp) using 1
  all_goals try rfl
  all_goals ring

theorem localDF_deriv (l : ℝ) {d dd : ℝ → ℝ} {y : ℝ}
    (hd : HasDerivAt d (dd y) y) :
    HasDerivAt (localDF l d)
      ((windowDD l y : ℂ) + (windowD l y : ℂ) * mode 1 * (d y : ℂ) +
        (window l y : ℂ) * mode 1 * (dd y : ℂ)) y := by
  unfold localDF
  convert (ofReal_deriv (windowD_deriv l y)).add
    (((ofReal_deriv (window_deriv l y)).mul_const (mode 1)).mul (ofReal_deriv hd)) using 1
  all_goals try rfl
  all_goals ring

theorem localD_deriv (l : ℝ) {p d dd : ℝ → ℝ} {y : ℝ}
    (hp : HasDerivAt p (d y) y) (hd : HasDerivAt d (dd y) y) :
    HasDerivAt (localD l p d) (localDD l p d dd y) y := by
  unfold localD localDD
  convert (localDF_deriv l hd).mul (waveR_deriv hp) using 1
  all_goals try rfl
  all_goals unfold localDF
  all_goals ring

theorem local_endpoints (l : ℝ) (hl : 0 < l) (p d : ℝ → ℝ) :
    localWave l p (-l) = 0 ∧ localWave l p l = 0 ∧
      localD l p d (-l) = 0 ∧ localD l p d l = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := window_endpoints l hl
  simp [localWave, localD, localDF, h₁,h₂,h₃,h₄]

def localConst : ℝ := 16 + 17*unitSlope + 4*unitSlope^2

theorem localConst_pos : 0 < localConst := by unfold localConst unitSlope; positivity

theorem local_norm (l y : ℝ) (hl : 0 < l) (hy : |y| ≤ l) (p : ℝ → ℝ) :
    ‖localWave l p y‖ ≤ 1 := by
  simpa [localWave, norm_mul, waveR_norm, Complex.norm_real, Real.norm_eq_abs] using
    (window_bounds l y hl hy).1

theorem localDD_norm (l y : ℝ) (hl : 0 < l) (hy : |y| ≤ l) (p d dd : ℝ → ℝ)
    (hd : |d y| ≤ 2/l) (hdd : |dd y| ≤ 1/l^2) :
    ‖localDD l p d dd y‖ ≤ localConst/l^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := window_bounds l y hl hy
  have hS : 0 ≤ unitSlope := norm_nonneg _
  unfold localDD
  rw [norm_mul, waveR_norm, mul_one]
  calc
    _ ≤ |windowDD l y| + 2 * |windowD l y| * unitSlope * |d y| +
        |window l y| * unitSlope * |dd y| +
        |window l y| * unitSlope^2 * |d y|^2 := by
      simp only [← Real.norm_eq_abs, ← Complex.norm_real, unitSlope, ← norm_pow]
      have htwo : (2:ℝ) = ‖(2:ℂ)‖ := by norm_num
      rw [htwo]
      simp only [← norm_mul]
      exact (norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ 16/l^2 + 2*(4/l)*unitSlope*(2/l) + 1*unitSlope*(1/l^2) +
        1*unitSlope^2*(2/l)^2 := by
      gcongr

    _ = localConst/l^2 := by unfold localConst; ring

end KAM.II.Packet




