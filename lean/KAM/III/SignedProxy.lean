import KAM.III.FineActual
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KAM.III
open Set

def chordExp (δ b : ℝ) := (Real.exp (δ*b)-1)/δ

def signedDifference (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+θ)-f x

def signedProxy (Λ δ B θ : ℝ) (A b : ℝ → ℝ) (x : ℝ) :=
  Λ*(chordExp δ B*signedDifference θ A x+
    A (x+θ)*signedDifference θ (fun y => chordExp δ (b y)) x)

def signedPhase (L δ : ℝ) (F₀ F₁ : ℝ → ℝ) (x : ℝ) :=
  L*(F₁ (x+δ)-F₀ x)

theorem hasDerivAt_chordExp {δ b : ℝ} (hδ : δ ≠ 0) :
    HasDerivAt (chordExp δ) (Real.exp (δ*b)) b := by
  unfold chordExp
  have h := ((((hasDerivAt_id b).const_mul δ).exp).sub_const 1).div_const δ
  simpa only [id_eq,mul_one,mul_comm δ (Real.exp _),mul_div_cancel_right₀ _ hδ] using h

theorem signed_chord_exact {A₀ A₁ δ : ℝ} (h₀ : 0 < A₀) (h₁ : 0 < A₁) (hδ : δ ≠ 0) :
    A₁-A₀=δ*A₀*chordExp δ ((Real.log A₁-Real.log A₀)/δ) := by
  unfold chordExp
  rw [mul_div_cancel₀ _ hδ,Real.exp_sub,Real.exp_log h₁,Real.exp_log h₀]
  field_simp [hδ,h₀.ne']

theorem signed_phase_proxy {F₀ F₁ A₀ A₁ : ℝ → ℝ} {U L δ B θ x₀ n : ℝ}
    (hU : U ≠ 0) (hδ : δ ≠ 0)
    (h₀ : ∀ x, HasDerivAt F₀ (A₀ x) x) (h₁ : ∀ x, HasDerivAt F₁ (A₁ x) x)
    (hA₀ : ∀ x, 0 < A₀ x) (hA₁ : ∀ x, 0 < A₁ x) :
    let X := n/U+x₀
    let b := fun x => (Real.log (A₁ (x+δ))-Real.log (A₀ x))/δ
    let Λ := L*δ/U
    HasDerivAt (fun y => signedDifference θ (signedPhase L δ F₀ F₁) (y/U+x₀))
      (signedProxy Λ δ B θ A₀ b X +
        Λ*signedDifference θ A₀ X*(chordExp δ (b X)-chordExp δ B)) n := by
  let X := n/U+x₀
  let b := fun x => (Real.log (A₁ (x+δ))-Real.log (A₀ x))/δ
  have hder (x : ℝ) : HasDerivAt (signedPhase L δ F₀ F₁)
      (L*(A₁ (x+δ)-A₀ x)) x := by
    have H := ((h₁ (x+δ)).comp x ((hasDerivAt_id x).add_const δ)).sub (h₀ x)
    have H' := H.const_mul L
    change HasDerivAt (signedPhase L δ F₀ F₁) (L*(A₁ (x+δ)*1-A₀ x)) x at H'
    simpa only [mul_one] using H'
  have hc (x : ℝ) : A₁ (x+δ)-A₀ x = δ*A₀ x*chordExp δ (b x) :=
    signed_chord_exact (hA₀ _) (hA₁ _) hδ
  have hd (x : ℝ) : HasDerivAt (signedDifference θ (signedPhase L δ F₀ F₁))
      (L*(A₁ (x+θ+δ)-A₀ (x+θ))-L*(A₁ (x+δ)-A₀ x)) x := by
    have H := ((hder (x+θ)).comp x ((hasDerivAt_id x).add_const θ)).sub (hder x)
    change HasDerivAt (signedDifference θ (signedPhase L δ F₀ F₁))
      (L*(A₁ (x+θ+δ)-A₀ (x+θ))*1-L*(A₁ (x+δ)-A₀ x)) x at H
    simpa only [mul_one] using H
  have H := (hd X).comp n (((hasDerivAt_id n).div_const U).add_const x₀)
  dsimp only
  change HasDerivAt (fun y => signedDifference θ (signedPhase L δ F₀ F₁) (y/U+x₀)) _ n
  have hEq : (L*(A₁ (X+θ+δ)-A₀ (X+θ))-L*(A₁ (X+δ)-A₀ X))*(1/U) =
      signedProxy (L*δ/U) δ B θ A₀ b X +
        (L*δ/U)*signedDifference θ A₀ X*(chordExp δ (b X)-chordExp δ B) := by
    rw [hc (X+θ),hc X]
    unfold signedProxy signedDifference
    field_simp [hU]
    ring
  rw [hEq] at H
  exact H

theorem hasDerivAt_signedProxy {A b b' c : ℝ → ℝ} {Λ δ B θ x : ℝ} (hδ : δ ≠ 0)
    (hA : ∀ y, HasDerivAt A (A y*c y) y) (hb : ∀ y, HasDerivAt b (b' y) y) :
    HasDerivAt (signedProxy Λ δ B θ A b)
      (Λ*(chordExp δ B*(c x*signedDifference θ A x+A (x+θ)*signedDifference θ c x)+
        A (x+θ)*c (x+θ)*signedDifference θ (fun y => chordExp δ (b y)) x+
        A (x+θ)*(Real.exp (δ*b (x+θ))*signedDifference θ b' x+
          (Real.exp (δ*b (x+θ))-Real.exp (δ*b x))*b' x))) x := by
  let E := fun y => chordExp δ (b y)
  let e := fun y => Real.exp (δ*b y)*b' y
  have hE (y : ℝ) : HasDerivAt E (e y) y := (hasDerivAt_chordExp hδ).comp y (hb y)
  have shift (f d : ℝ → ℝ) (h : ∀ y, HasDerivAt f (d y) y) :
      HasDerivAt (fun y => f (y+θ)) (d (x+θ)) x := by
    have H := (h (x+θ)).comp x ((hasDerivAt_id x).add_const θ)
    change HasDerivAt (fun y => f (y+θ)) (d (x+θ)*1) x at H
    simpa only [mul_one] using H
  have hAθ := shift _ _ hA
  have hΔA := hAθ.sub (hA x)
  have hΔE := (shift _ _ hE).sub (hE x)
  have H := ((hΔA.const_mul (chordExp δ B)).add (hAθ.mul hΔE)).const_mul Λ
  change HasDerivAt (signedProxy Λ δ B θ A b)
    (Λ*(chordExp δ B*(A (x+θ)*c (x+θ)-A x*c x)+
      (A (x+θ)*c (x+θ)*(E (x+θ)-E x)+A (x+θ)*(e (x+θ)-e x)))) x at H
  have hEq : Λ*(chordExp δ B*(A (x+θ)*c (x+θ)-A x*c x)+
      (A (x+θ)*c (x+θ)*(E (x+θ)-E x)+A (x+θ)*(e (x+θ)-e x))) =
      Λ*(chordExp δ B*(c x*signedDifference θ A x+A (x+θ)*signedDifference θ c x)+
        A (x+θ)*c (x+θ)*signedDifference θ (fun y => chordExp δ (b y)) x+
        A (x+θ)*(Real.exp (δ*b (x+θ))*signedDifference θ b' x+
          (Real.exp (δ*b (x+θ))-Real.exp (δ*b x))*b' x)) := by
    unfold signedDifference e E
    ring
  rwa [hEq] at H

end KAM.III
