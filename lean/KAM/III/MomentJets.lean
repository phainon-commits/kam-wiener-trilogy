import KAM.III.MomentScale
import KAM.III.RotationFourierJets
import KAM.I.JetReal

/-! Real jets of a scaled Wiener series on the physical circle. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

theorem jets_eq (f : Strip.Seq) (n : ℕ) : Slow.jet n f = fourierJet n f := by
  induction n with
  | zero => rw [fourierJet_zero]; rfl
  | succ n ih =>
    rw [fourierJet_succ]
    exact congrArg D ih

theorem Bound.to_strip (h : Control d U ρ f a) (hu : 0 < U) : Bound (weight ρ) f a :=
  strip (h.plain hu).1 (h.plain hu).2

theorem Bound.value_le (h : Bound (weight ρ) f a) (hr : 0 ≤ ρ) (x : ℝ) :
    |value f x| ≤ a :=
  (Complex.abs_re_le_norm _).trans (((unstrip h).1.eval_bound (by simpa : |(x:ℂ).im| ≤ ρ)).trans
    (unstrip h).2)

theorem Bound.fourier (h : Control d U ρ f a) (hu : 0 < U) {n : ℕ} (hn : n ≤ d) :
    Bound (weight ρ) (fourierJet n f) ((2*Real.pi*U)^n*a) := by
  rw [← jets_eq]
  have hh : Control (0+n) U ρ f a := h.lower hu (by omega) le_rfl
  exact (hh.jet (m:=n) (d:=0) hu).to_strip hu

theorem Bound.physical (h : Control d U ρ f a) (hu : 0 < U) (hr : 0 ≤ ρ) {n : ℕ}
    (hn : n ≤ d) (x : ℝ) : |evalJet f n x| ≤ (2*Real.pi*U)^n*a :=
  (h.fourier hu hn).value_le hr x

theorem Bound.physical_iter (h : Control d U ρ f a) (hu : 0 < U) (hr : 0 < ρ) {n : ℕ}
    (hn : n ≤ d) (x : ℝ) : |iteratedDeriv n (value f) x| ≤ (2*Real.pi*U)^n*a := by
  unfold value
  rw [iteratedDeriv_evalJet hr (h.plain hu).1]
  exact h.physical hu hr.le hn x

theorem Bound.lip (h : Control (d+1) U ρ f a) (hu : 0 < U) (hr : 0 < ρ) (x y : ℝ) :
    |value f y - value f x| ≤ 2*Real.pi*U*a*|y-x| := by
  have hm := (h.plain hu).1
  have H := (h.first hu).to_strip hu
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=value f) (C:=2*Real.pi*U*a) (f':=value (D f)) (fun z _ => (hm.value_deriv hr z).hasDerivWithinAt)
    (fun z _ => by simpa using H.value_le hr.le z) convex_univ (Set.mem_univ x) (Set.mem_univ y)

end KAM.III.Moment
