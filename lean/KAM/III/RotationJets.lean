import Mathlib.Analysis.Calculus.Deriv.Inv
import KAM.III.RotationEvolution
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The four ordinary derivatives of the logarithmic slope, expressed
through physical slope derivatives. The directional formula is evaluated
at one point of a physical parameter path. -/
noncomputable section
namespace KAM.III
open Finset

def slopeRatio (a : ℕ → ℝ) (n : ℕ) : ℝ := a n/a 0

def curvatureJet (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => slopeRatio a 1
  | 1 => slopeRatio a 2 - (slopeRatio a 1)^2
  | 2 => slopeRatio a 3 - 3*slopeRatio a 1*slopeRatio a 2 + 2*(slopeRatio a 1)^3
  | _ => slopeRatio a 4 - 4*slopeRatio a 1*slopeRatio a 3 - 3*(slopeRatio a 2)^2 +
    12*(slopeRatio a 1)^2*slopeRatio a 2 - 6*(slopeRatio a 1)^4

def slopeMotion (a w : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  c*a (n+1) + ∑ k ∈ range (n+2), ((n+1).choose k:ℝ)*a k*w (n+1-k)

def curvatureMotion (a w : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  (w 0+c)*curvatureJet a (n+1) + w (n+2) +
    ∑ k ∈ range (n+1), ((n+1).choose k:ℝ)*curvatureJet a k*w (n+1-k)

theorem curvatureJet_hasDeriv {A : ℝ → ℕ → ℝ} {a w : ℕ → ℝ} {t c : ℝ}
    (he : A t = a) (ha : a 0 ≠ 0)
    (hA : ∀ n ≤ 3, HasDerivAt (fun s => A s n) (slopeMotion a w c n) t)
    {j : ℕ} (hj : j ≤ 2) :
    HasDerivAt (fun s => curvatureJet (A s) j) (curvatureMotion a w c j) t := by
  have hratio (n : ℕ) (hn : n ≤ 3) :
      HasDerivAt (fun s => slopeRatio (A s) n)
        ((slopeMotion a w c n*a 0-a n*slopeMotion a w c 0)/(a 0)^2) t := by
    have hd := (hA n hn).div (hA 0 (by norm_num)) (by rw [he]; exact ha)
    simpa only [he,slopeRatio,Pi.div_apply] using! hd
  have h1 := hratio 1 (by norm_num)
  have h2 := hratio 2 (by norm_num)
  have h3 := hratio 3 (by norm_num)
  interval_cases j
  · have hd := h1
    change HasDerivAt (fun s => slopeRatio (A s) 1) _ t
    refine hd.congr_deriv ?_
    norm_num [slopeMotion,curvatureMotion,curvatureJet,slopeRatio,Finset.sum_range_succ,Nat.choose]
    field_simp
    ring
  · have hd := h2.sub (h1.pow 2)
    change HasDerivAt (fun s => slopeRatio (A s) 2-(slopeRatio (A s) 1)^2) _ t
    refine hd.congr_deriv ?_
    rw [he]
    norm_num [slopeMotion,curvatureMotion,curvatureJet,slopeRatio,Finset.sum_range_succ,Nat.choose]
    field_simp
    ring
  · have hd := (h3.sub ((h1.const_mul 3).mul h2)).add ((h1.pow 3).const_mul 2)
    change HasDerivAt (fun s => slopeRatio (A s) 3 - 3*slopeRatio (A s) 1*slopeRatio (A s) 2 +
      2*(slopeRatio (A s) 1)^3) _ t
    refine hd.congr_deriv ?_
    rw [he]
    norm_num [slopeMotion,curvatureMotion,curvatureJet,slopeRatio,Finset.sum_range_succ,Nat.choose]
    field_simp
    ring


def rotationScaledJet (S : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := a n/S^n

def scaledCurvatureJet (S : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  curvatureJet a n/S^(n+1)

/-- The difference of the two moving jets, keeping the one-inverse edge
and the transport term separate. -/
theorem curvatureMotion_rotate {S c : ℝ} (hS : S ≠ 0) {a aShift w wShift : ℕ → ℝ}
    {j : ℕ} (hj : j ≤ 2) :
    let z := rotationScaledJet S (fun n => curvatureJet aShift n-curvatureJet a n)
    let e := rotationScaledJet S (fun n => wShift n-w n)
    (curvatureMotion aShift wShift c j-curvatureMotion a w c j)/S^j =
      (w 0+c)*S*z (j+1) + S^2*scaledRotationSource (scaledCurvatureJet S aShift) e j +
      S*scaledRotationCoupling (rotationScaledJet S w) z j := by
  interval_cases j <;>
    norm_num [curvatureMotion,rotationScaledJet,scaledCurvatureJet,scaledRotationSource,
      scaledRotationCoupling,Nat.choose,Finset.sum_range_succ] <;>
    field_simp <;> ring

theorem curvatureJet_rotate_hasDeriv {S c t : ℝ} (hS : S ≠ 0)
    {A AShift : ℝ → ℕ → ℝ} {a aShift w wShift : ℕ → ℝ}
    (ha : A t = a) (haShift : AShift t = aShift) (hA0 : a 0 ≠ 0) (hAShift0 : aShift 0 ≠ 0)
    (hA : ∀ n ≤ 3, HasDerivAt (fun s => A s n) (slopeMotion a w c n) t)
    (hAShift : ∀ n ≤ 3, HasDerivAt (fun s => AShift s n) (slopeMotion aShift wShift c n) t)
    {j : ℕ} (hj : j ≤ 2) :
    let z := rotationScaledJet S (fun n => curvatureJet aShift n-curvatureJet a n)
    let e := rotationScaledJet S (fun n => wShift n-w n)
    HasDerivAt (fun t' => (curvatureJet (AShift t') j-curvatureJet (A t') j)/S^j)
      ((w 0+c)*S*z (j+1) + S^2*scaledRotationSource (scaledCurvatureJet S aShift) e j +
        S*scaledRotationCoupling (rotationScaledJet S w) z j) t := by
  exact (((curvatureJet_hasDeriv haShift hAShift0 hAShift hj).sub
    (curvatureJet_hasDeriv ha hA0 hA hj)).div_const (S^j)).congr_deriv
      (curvatureMotion_rotate hS hj)

end KAM.III


