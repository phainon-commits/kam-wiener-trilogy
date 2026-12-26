import KAM.I.FitDelta
import KAM.I.JetTheorem

/-! Reading a finite-band polynomial on a disk of any real radius. -/
namespace KAM.I.Fit
open Wiener (X L1 indices proj)
open Grid
open Jet (SolutionDisk unpack formal Forms)

def band (i : ℕ) := if i = 0 then 0 else size (i-1)

theorem pref_eq (i : ℕ) (x : X) : pref i x = proj (band i) x := by
  cases i with
  | zero =>
    apply Subtype.ext
    apply lp.ext
    funext k
    change 0 = (proj 0 x).val k
    rw [Wiener.proj_apply]
    split
    · rename_i h
      rw [show k = 0 by omega,x.property.1]
    · rfl
  | succ i =>
    rw [show band (i+1) = size i by simp [band]]
    rfl

/-- A finite section is characterized by its homogeneous rows and the
degree-zero normalization, even if no full-space Taylor map exists. -/
structure Section (m : ℕ) (ω r s : ℝ) (P : ℕ → X → X) : Prop where
  vanish : ∀ x, P 0 x = 0
  rows : ∀ i (x : X), ∃ a : ℕ → X,
    (∀ z : ℝ, P i (z • x) = z • row m a z) ∧
    ∀ j, j < m → unpack s (a j) =
      formal ω (indices (band i)) (unpack r (pref i x)) (j+1) (j+1)

variable {ω r s R : ℝ} {m : ℕ} {P : ℕ → X → X}

theorem Section.on_disk (h : Section m ω r s P) (hω : Irrational ω) (hs : 0 ≤ s)
    (i : ℕ) (x : X) {U : ℂ → L1}
    (hU : SolutionDisk ω s ((R:ℂ) • unpack r (pref i x)) U) (z : ℝ) :
    (P i ((R*z) • x)).val = z • row m (fun j => diskCoeff U (j+1)) z := by
  obtain ⟨a,ha,hf⟩ := h.rows i (R • x)
  have he : unpack r (pref i (R • x)) = (R:ℂ) • unpack r (pref i x) := by
    rw [map_smul,map_smul]
    funext k
    rw [Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  have hm : Jet.Supported (indices (band i)) ((R:ℂ) • unpack r (pref i x)) := by
    rw [← he,pref_eq]
    exact Jet.proj_support _ _ _
  rw [mul_comm,mul_smul,ha]
  change z • (row m a z).val = _
  rw [row_val]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  suffices h : (a j).val = diskCoeff U (j+1) by simp only [h]
  apply Wiener.coeff_ext (Wiener.weight_pos s)
  change unpack s (a j) = Jet.read s (diskCoeff U (j+1))
  rw [hf j (Finset.mem_range.mp hj),he,hU.identify hω hs hm]

theorem forms_row (A : Forms) (m : ℕ) (h : ∀ x, diag A x 0 = 0)
    (x : X) (z : ℝ) :
    (∑ j ∈ Finset.range (m+1), diag A (z • x) j) =
      z • row m (fun j => diag A x (j+1)) z := by
  rw [show (∑ j ∈ Finset.range (m+1), diag A (z • x) j) = row (m+1) (diag A x) z from
    ray_eval m A x z,row_step,h,zero_add]

end KAM.I.Fit
