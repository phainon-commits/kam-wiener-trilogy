import KAM.III.PairLoudExactProfiles

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud

namespace LiftParameters
variable (a : LiftParameters)

def edgeProfile (f e : ℝ → ℝ) (σ : ℝ) (X : Angles) : ℝ :=
  (f (e (X 3)+σ)-f (e (X 3)))/a.tune.U

def shiftProfile (d : Angles → ℝ) (σ : Angles) (X : Angles) : Angles :=
  X+σ+d X • a.anglePath 1

theorem fast_edge_profile {ω : ℝ} (q : ℤ) {z f e : ℝ → ℝ}
    (hz : ∀ x, z x = x+f (a.tune.U*x)/a.tune.U)
    (he : ∀ x, e (a.tune.U*z x)=a.tune.U*x)
    (hf : Function.Periodic f 1) (x : ℝ) :
    z (x+ω) = z x+ω +
      a.edgeProfile f e (a.tune.U*ω-q) (a.anglePath (z x)) := by
  have hq := hf.int_mul q (a.tune.U*x+(a.tune.U*ω-q))
  simp only [mul_one] at hq
  have h1 : a.tune.U*(x+ω)=a.tune.U*x+(a.tune.U*ω-q)+(q:ℝ) := by ring
  have h2 : a.anglePath (z x) 3=a.tune.U*z x := by
    simp [anglePath,axes,a.alignU]
  rw [hz (x+ω),h1,hq,edgeProfile,h2,he x,hz x]
  ring

theorem shift_angles {ω : ℝ} (σ : Angles) (k : Fin 4 → ℤ)
    (hσ : ∀ i, σ i=(a.axes i:ℝ)*ω-k i) (d : Angles → ℝ) (x : ℝ) :
    a.anglePath (x+ω+d (a.anglePath x)) =
      a.shiftProfile d σ (a.anglePath x)+(fun i => (k i:ℝ)) := by
  funext i
  change (a.axes i:ℝ)*(x+ω+d (a.anglePath x)) =
    (a.axes i:ℝ)*x+σ i+d (a.anglePath x)*((a.axes i:ℝ)*1)+k i
  rw [hσ]
  ring

def forceProfile (f dPlus dMinus : Angles → ℝ) (σ : Angles) (X : Angles) : ℝ :=
  dPlus X+dMinus X + f (a.shiftProfile dPlus σ X)+f (a.shiftProfile dMinus (-σ) X)-2*f X

/-- The centered difference of the actual four-stage lift before physical inversion. -/
theorem force_profile_exact {ω : ℝ} (σ : Angles) (k : Fin 4 → ℤ)
    (hσ : ∀ i, σ i = (a.axes i:ℝ)*ω-k i)
    {f dPlus dMinus : Angles → ℝ} (hper : ∀ X (i : Fin 4 → ℤ),
      f (X+(fun j => (i j:ℝ)))=f X)
    {z h : ℝ → ℝ} (hh : ∀ x, h x=z x+f (a.anglePath (z x)))
    (hPlus : ∀ x, z (x+ω)=z x+ω+dPlus (a.anglePath (z x)))
    (hMinus : ∀ x, z (x-ω)=z x-ω+dMinus (a.anglePath (z x))) (x : ℝ) :
    h (x+ω)+h (x-ω)-2*h x=a.forceProfile f dPlus dMinus σ (a.anglePath (z x)) := by
  have hneg (i : Fin 4) : (-σ) i=(a.axes i:ℝ)*(-ω)-(-k i:ℤ) := by
    rw [Pi.neg_apply,hσ]
    push_cast
    ring
  rw [hh (x+ω),hh (x-ω),hh x,hPlus x,hMinus x,
    a.shift_angles σ k hσ dPlus (z x),show z x-ω=z x+(-ω) by ring,
    a.shift_angles (-σ) (fun i => -k i) hneg dMinus (z x),hper,hper]
  unfold forceProfile
  ring

end LiftParameters
end KAM.III.History.LoudPhase
