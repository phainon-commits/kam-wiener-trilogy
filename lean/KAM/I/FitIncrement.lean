import KAM.I.FitBall
import KAM.I.FitShift
import KAM.I.FitDirections

/-! An analytic shell gives the normalized coefficient rows on real radii. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Wiener (L1 X)
open Grid

/-- For an increment W and a radius R the normalized function is W(R z)/R.
Its shifted coefficient is [λ^(j+1)] W times R^j. -/
structure Increment (g : ℂ → L1) (B : ℝ) : Prop where
  hd : DiffContOnCl ℂ g (ball 0 1)
  bound : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ B
  zero : g 0 = 0
  real : ∀ x : ℝ, 0 < x → x < 1/2 → g x ∈ X

variable {g : ℂ → L1} {B : ℝ}

def Increment.co (h : Increment g B) (j : ℕ) : X :=
  ⟨_,disk_real h.hd h.bound h.real (j+1)⟩

theorem Increment.co_bound (h : Increment g B) (j : ℕ) : ‖h.co j‖ ≤ B :=
  disk_bound h.bound (j+1)

theorem Increment.convergence (h : Increment g B) {x t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1/2) {y : X} (he : t • g x = x • y.val) :
    Tendsto (fun n => t • row n h.co x) atTop (𝓝 y) := by
  have hs := (disk_shift h.hd h.zero hx (by linarith)).const_smul t
  have hh : t • x⁻¹ • g x = y.val := by
    rw [smul_smul,mul_comm,← smul_smul,he,inv_smul_smul₀ hx.ne']
  apply tendsto_subtype_rng.mpr
  have heq (n : ℕ) : (t • row n h.co x).val =
      t • row n (fun i => diskCoeff g (i+1)) x := by
    change t • (row n h.co x).val = _
    rw [row_val]
    rfl
  simp only [heq,← hh]
  exact hs

theorem Increment.partial (h : Increment g B) {m : ℕ} {x t : ℝ} {z : X}
    (he : z.val = t • row m (fun i => diskCoeff g (i+1)) x) :
    z = t • row m h.co x := by
  apply Subtype.ext
  change z.val = t • (row m h.co x).val
  rw [row_val]
  exact he

end KAM.I.Fit
