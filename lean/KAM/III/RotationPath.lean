import KAM.III.RotationLocalData

/-! Transport of the physical logarithmic curvature along a single
Fourier-pair path. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

def physicalCurvatureJet (u : Strip.Seq) (k : ℕ) (x : ℝ) : ℝ :=
  curvatureJet (fun j => evalJet (slope u) j x) k

def rotatedCurvatureJet (ω : ℝ) (u : Strip.Seq) (k : ℕ) (x : ℝ) : ℝ :=
  physicalCurvatureJet u k (x+ω)-physicalCurvatureJet u k x

theorem physicalCurvatureJet_zero {ρ : ℝ} {u : Strip.Seq} (hu : Mem ρ (D u))
    (hρ : 0 ≤ ρ) (x : ℝ) :
    physicalCurvatureJet u 0 x = logCurvature u x := by
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hρ
  have hD : D unit = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [hi,Coeff.diagonal_apply,unit,spike,mode]
  unfold physicalCurvatureJet curvatureJet slopeRatio logCurvature physicalSlope slopeDerivative
  simp only [evalJet,fourierJet_succ,fourierJet_zero]
  rw [eval_slope hu hx,Complex.add_re,Complex.one_re]
  change (eval (D (unit+D u)) x).re / _ = _
  rw [show D (unit+D u) = D unit + D (D u) from map_add (Coeff.diagonal mode) _ _,hD,zero_add]
theorem curvature_axis_continuous {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hp : proj L f = f) (hH : proj L H = H)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ‖f+t • H‖ ≤ Shell.small 2 C r)
    (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => physicalCurvatureJet (axis ω r 0 (f+p.1 • H)) k p.2)
      (Icc (0:ℝ) 1 ×ˢ Set.univ) := by
  let Y := Icc (0:ℝ) 1 ×ˢ (Set.univ : Set ℝ)
  let A := fun n (p : ℝ × ℝ) => evalJet (slope (axis ω r 0 (f+p.1 • H))) n p.2
  have hc (n : ℕ) : ContinuousOn (A n) Y := axis_slope_joint hw h hL hp hH hf n
  have hne (p : ℝ × ℝ) (hy : p ∈ Y) : A 0 p ≠ 0 := by
    have hP : proj L (f+p.1 • H) = f+p.1 • H := by rw [map_add,map_smul,hp,hH]
    have hu := (finite_prefix h hw le_rfl hL (hf p.1 hy.1) hP).1
    have hA : 1/2 ≤ A 0 p := by
      dsimp [A,evalJet]
      have hρ : (0:ℝ) ≤ (1/32:ℝ)/L := by positivity
      rw [fourierJet_zero,eval_slope hu.deriv (by simpa using hρ),Complex.add_re,Complex.one_re]
      exact physicalSlope_ge hu (by positivity) p.2
    linarith
  have hr (n : ℕ) : ContinuousOn (fun p => A n p/A 0 p) Y := (hc n).div (hc 0) hne
  have hconst (c : ℝ) : ContinuousOn (fun _ : ℝ × ℝ => c) Y := continuousOn_const
  match k with
  | 0 => exact hr 1
  | 1 => exact (hr 2).sub ((hr 1).pow 2)
  | 2 =>
    exact ((hr 3).sub (((hconst 3).mul (hr 1)).mul (hr 2))).add
      ((hconst 2).mul ((hr 1).pow 3))
  | _+3 =>
    exact ((((hr 4).sub (((hconst 4).mul (hr 1)).mul (hr 3))).sub
      ((hconst 3).mul ((hr 2).pow 2))).add (((hconst 12).mul ((hr 1).pow 2)).mul (hr 2))).sub
      ((hconst 6).mul ((hr 1).pow 4))
theorem physicalCurvatureJet_periodic (u : Strip.Seq) (k : ℕ) :
    Function.Periodic (physicalCurvatureJet u k) 1 := by
  intro x
  have he : (fun n => evalJet (slope u) n (x+1)) = fun n => evalJet (slope u) n x :=
    funext (fun n => evalJet_periodic _ _ x)
  simp only [physicalCurvatureJet,he]

theorem rotatedCurvatureJet_periodic (ω : ℝ) (u : Strip.Seq) (k : ℕ) :
    Function.Periodic (rotatedCurvatureJet ω u k) 1 := by
  intro x
  unfold rotatedCurvatureJet
  rw [show x+1+ω=x+ω+1 by ring,physicalCurvatureJet_periodic u k,
    physicalCurvatureJet_periodic u k]

theorem physical_rotation_line {ω C : ℝ} (hw : Irrational ω) (h : Shell.Regime ω 2 1 C r)
    {L : ℕ} (hL : 0 < L) {f H : X} (hp : proj L f = f) (hH : proj L H = H)
    (s : ℝ) (hf : ‖f+s • H‖ ≤ Shell.small 2 C r)
    {w : Strip.Seq} (hwM : Mem ((1/64:ℝ)/L) w)
    (hcolumn : Jet.unpack 0 (column ω r 0 (f+s • H) H) =
      conv (slope (axis ω r 0 (f+s • H))) w)
    (x c : ℝ) {k : ℕ} (hk : k ≤ 2) :
    let W := fun n => evalJet w n x
    let U := axis ω r 0 (f+s • H)
    let bShift := scaledCurvatureJet (L:ℝ) (fun n => evalJet (slope U) n (x+ω))
    let E := rotationScaledJet (L:ℝ) (fun n => evalJet w n (x+ω)-W n)
    let Z := rotationScaledJet (L:ℝ) (fun n => rotatedCurvatureJet ω U n x)
    HasDerivAt (fun t => rotatedCurvatureJet ω (axis ω r 0 (f+t • H)) k (x+c*(t-s))/(L:ℝ)^k)
      ((W 0+c)*L*Z (k+1) + (L:ℝ)^2*scaledRotationSource bShift E k +
        L*scaledRotationCoupling (rotationScaledJet (L:ℝ) W) Z k) s := by
  let U := axis ω r 0 (f+s • H)
  have hp' : proj L (f+s • H) = f+s • H := by rw [map_add,map_smul,hp,hH]
  have hu := (finite_prefix h hw le_rfl hL hf hp').1
  have hρ : 0 < (1/64:ℝ)/L := by positivity
  have hρ' : 0 ≤ (1/32:ℝ)/L := by positivity
  have hmem : Mem ((1/64:ℝ)/L) (slope U) :=
    ((mem_slope hu.deriv).restrict (by gcongr; norm_num)).1
  have hline (y : ℝ) (n : ℕ) :
      HasDerivAt (fun t => evalJet (slope (axis ω r 0 (f+t • H))) n (y+c*(t-s)))
        (slopeMotion (fun j => evalJet (slope U) j y) (fun j => evalJet w j y) c n) s := by
    have ht := axis_slope_motion_jacobi hw h hL hf hp' hH hρ hwM hmem hcolumn y c n
    have hinner : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
    have hs := ht.comp_of_eq s hinner (by simp)
    simp only [mul_one] at hs
    apply hs.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change _ = evalJet (slope (axis ω r 0 (f+s • H+(t-s) • H))) n (y+c*(t-s))
    rw [show f+s • H+(t-s) • H = f+t • H by rw [sub_smul]; abel]
  have ha (y : ℝ) : evalJet (slope U) 0 y ≠ 0 := by
    rw [evalJet,fourierJet_zero,eval_slope hu.deriv (by simpa using hρ'),Complex.add_re,
      Complex.one_re]
    exact ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hu hρ' y)).ne'
  have hbase (y : ℝ) : (fun n => evalJet (slope (axis ω r 0 (f+s • H))) n (y+c*(s-s))) =
      fun n => evalJet (slope U) n y := by simp [U]
  have ht := curvatureJet_rotate_hasDeriv (show (L:ℝ) ≠ 0 by positivity) (hbase x) (hbase (x+ω))
    (ha x) (ha (x+ω)) (fun n _ => hline x n) (fun n _ => hline (x+ω) n) hk
  have he (t : ℝ) : x+c*(t-s)+ω = x+ω+c*(t-s) := by ring
  simpa only [rotatedCurvatureJet,physicalCurvatureJet,he] using! ht


theorem physicalCurvatureJet_hasDeriv {ρ : ℝ} {u : Strip.Seq} {x : ℝ}
    (hρ : 0 < ρ) (hu : Mem ρ (D u)) (hpos : 0 < physicalSlope u x)
    {k : ℕ} (hk : k ≤ 2) :
    HasDerivAt (physicalCurvatureJet u k) (physicalCurvatureJet u (k+1) x) x := by
  let A := fun y n => evalJet (slope u) n y
  have hA0 : A x 0 ≠ 0 := by
    change evalJet (slope u) 0 x ≠ 0
    rw [evalJet,fourierJet_zero,eval_slope hu (by simpa using hρ.le),Complex.add_re,
      Complex.one_re]
    exact hpos.ne'
  have hder (n : ℕ) (_ : n ≤ 3) :
      HasDerivAt (fun y => A y n) (slopeMotion (A x) (fun _ => 0) 1 n) x := by
    simpa [slopeMotion,A] using evalJet_hasDeriv hρ (mem_slope hu) n x
  change HasDerivAt (fun y : ℝ => curvatureJet (A y) k) (curvatureJet (A x) (k+1)) x
  simpa [curvatureMotion] using!
    curvatureJet_hasDeriv rfl hA0 hder hk

end KAM.III

