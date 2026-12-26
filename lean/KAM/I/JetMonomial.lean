import KAM.I.JetTest
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Homogeneous finite Fourier polynomials. Each product has complex
coordinates, with real multilinearity in the input. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open Wiener (X)

inductive HomModes (d : ℕ) : (X → Seq) → Prop
  | zero : HomModes d (fun _ => 0)
  | add {F G : X → Seq} : HomModes d F → HomModes d G → HomModes d (fun x => F x + G x)
  | term (a : Fin d → X →L[ℝ] ℂ) {f : Seq} : FiniteModes f →
      HomModes d (fun x => (∏ i, a i x) • f)

namespace HomModes

variable {m n : ℕ} {F G : X → Seq}

theorem finite (h : HomModes m F) (x : X) : FiniteModes (F x) := by
  induction h with
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | term _ h => exact h.scale _

theorem sum {ι : Type*} (s : Finset ι) (a : ι → X → Seq)
    (h : ∀ i ∈ s, HomModes m (a i)) : HomModes m (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem scale (h : HomModes m F) (z : ℂ) : HomModes m (fun x => z • F x) := by
  induction h with
  | zero => simp only [smul_zero]; exact .zero
  | add _ _ h₁ h₂ => simp only [smul_add]; exact h₁.add h₂
  | term a hf =>
    simp_rw [smul_comm z]
    exact term a (hf.scale z)

theorem inverse (h : HomModes m F) (B : Seq) :
    HomModes m (fun x => Coeff.invertOffZero B (F x)) := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | term a hf => simp only [map_smul]; exact term a (hf.inverse B)

theorem distrib {f g h : Seq} (hf : FiniteModes f) (hg : FiniteModes g)
    (hh : FiniteModes h) : conv (f+g) h = conv f h + conv g h :=
  add_conv (weight_pos 0) (weight_add le_rfl) (hf.mem 0).summable
    (hg.mem 0).summable (hh.mem 0).summable

theorem mul_term (h : HomModes m F) (b : Fin n → X →L[ℝ] ℂ) {g : Seq} (hg : FiniteModes g) :
    HomModes (m+n) (fun x => conv (F x) ((∏ j, b j x) • g)) := by
  induction h with
  | zero =>
    have he (s : Seq) : conv 0 s = 0 := by funext i; simp [conv]
    simp_rw [he]
    exact .zero
  | add hf hk ih₁ ih₂ =>
    simp_rw [fun x => distrib (hf.finite x) (hk.finite x) (hg.scale (∏ j, b j x))]
    exact ih₁.add ih₂
  | @term a f hf =>
    convert term (Fin.append a b) (hf.mul hg) using 1
    funext x
    rw [scale_conv,conv_comm,scale_conv,conv_comm,smul_smul,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem mul (hf : HomModes m F) (hg : HomModes n G) :
    HomModes (m+n) (fun x => conv (F x) (G x)) := by
  induction hg with
  | zero =>
    have he (s : Seq) : conv s 0 = 0 := by funext i; simp [conv]
    simp_rw [he]
    exact .zero
  | @add G H h₁ h₂ ih₁ ih₂ =>
    have he (x : X) : conv (F x) (G x+H x) = conv (F x) (G x) + conv (F x) (H x) := by
      rw [conv_comm,distrib (h₁.finite x) (h₂.finite x) (hf.finite x),
        conv_comm (G x),conv_comm (H x)]
    simp_rw [he]
    exact ih₁.add ih₂
  | term b h => exact hf.mul_term b h

end HomModes
end KAM.I.Jet
