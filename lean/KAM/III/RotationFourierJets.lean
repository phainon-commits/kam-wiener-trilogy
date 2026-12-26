import KAM.III.RotationAxis
import KAM.III.RotationJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Repeated strip differentiation and its interpretation as ordinary
real jets. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Finset

def fourierJet (n : ℕ) : Strip.Seq →ₗ[ℂ] Strip.Seq :=
  Coeff.diagonal (fun k => mode k^n)

def evalJet (f : Strip.Seq) (n : ℕ) (x : ℝ) : ℝ :=
  (eval (fourierJet n f) x).re

@[simp] theorem fourierJet_zero (f : Strip.Seq) : fourierJet 0 f = f := by
  funext k
  simp [fourierJet,Coeff.diagonal_apply]

theorem fourierJet_succ (n : ℕ) (f : Strip.Seq) :
    fourierJet (n+1) f = D (fourierJet n f) := by
  funext k
  simp only [fourierJet,Coeff.diagonal_apply,pow_succ]
  ring

theorem fourierJet_succ_comm (n : ℕ) (f : Strip.Seq) :
    fourierJet (n+1) f = fourierJet n (D f) := by
  funext k
  simp only [fourierJet,Coeff.diagonal_apply,pow_succ,mul_assoc]

theorem fourierJet_strip {ρ σ : ℝ} {f : Strip.Seq} (hσ : 0 < σ) (hf : Mem ρ f) (n : ℕ) :
    Mem (ρ-(n:ℝ)*σ) (fourierJet n f) ∧
      size (ρ-(n:ℝ)*σ) (fourierJet n f) ≤ σ⁻¹^n*size ρ f := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have hd := ih.1.derivative hσ
    rw [show ρ-(n:ℝ)*σ-σ = ρ-((n+1:ℕ):ℝ)*σ by push_cast; ring] at hd
    rw [fourierJet_succ]
    refine ⟨hd.1,hd.2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq ?_)⟩
    rw [pow_succ]
    ring

theorem fourierJet_mem {ρ : ℝ} {f : Strip.Seq} (hρ : 0 < ρ) (hf : Mem ρ f) (n : ℕ) :
    Mem (ρ/2) (fourierJet n f) := by
  let σ := ρ/(2*((n:ℝ)+1))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have he : ρ/2 ≤ ρ-(n:ℝ)*σ := by
    dsimp [σ]
    have hb : (n:ℝ)*(ρ/(2*((n:ℝ)+1))) ≤ ((n:ℝ)+1)*(ρ/(2*((n:ℝ)+1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have heq : ((n:ℝ)+1)*(ρ/(2*((n:ℝ)+1))) = ρ/2 := by field_simp
    exact (le_sub_comm).mpr (hb.trans_eq (by rw [heq]; ring))
  exact ((fourierJet_strip hσ hf n).1.restrict he).1

theorem evalJet_hasDeriv {ρ : ℝ} {f : Strip.Seq} (hρ : 0 < ρ) (hf : Mem ρ f) (n : ℕ) (x : ℝ) :
    HasDerivAt (evalJet f n) (evalJet f (n+1) x) x := by
  have hg := fourierJet_mem hρ hf n
  have hd := (hg.hasDeriv (z := (x:ℂ)) (by simpa using half_pos hρ)).comp_ofReal
  change HasDerivAt (fun y : ℝ => eval (fourierJet n f) y) (eval (D (fourierJet n f)) x) x at hd
  rw [← fourierJet_succ] at hd
  simpa only [evalJet, Function.comp_apply, Complex.reCLM_apply] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

theorem iteratedDeriv_evalJet {ρ : ℝ} {f : Strip.Seq} (hρ : 0 < ρ) (hf : Mem ρ f) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => (eval f x).re) = evalJet f n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; funext x; simp only [evalJet,fourierJet_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun x => (evalJet_hasDeriv hρ hf n x).deriv)

theorem evalJet_smooth {ρ : ℝ} {f : Strip.Seq} (hρ : 0 < ρ) (hf : Mem ρ f) (n : ℕ) :
    ContDiff ℝ (n:ℕ∞) (fun x : ℝ => (eval f x).re) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [iteratedDeriv_evalJet hρ hf]
  exact fun x => (evalJet_hasDeriv hρ hf j x).differentiableAt

theorem evalJet_conv {ρ : ℝ} {f g : Strip.Seq} (hρ : 0 < ρ) (hf : Mem ρ f)
    (hg : Mem ρ g) (hreal : RealSeq f) (n : ℕ) (x : ℝ) :
    evalJet (conv f g) n x =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*evalJet f k x*evalJet g (n-k) x := by
  have he (z : ℝ) : (eval (conv f g) z).re = (eval f z).re*(eval g z).re := by
    rw [hf.eval_conv hg (by simpa using hρ.le),← hreal.eval_real z]
    simp [Complex.mul_re]
  have ht := iteratedDeriv_fun_mul (x := x) (evalJet_smooth hρ hf n).contDiffAt
    (evalJet_smooth hρ hg n).contDiffAt
  rw [← (funext he),iteratedDeriv_evalJet hρ (hf.product hg hρ.le).1] at ht
  simpa only [iteratedDeriv_evalJet hρ hf,iteratedDeriv_evalJet hρ hg] using ht

theorem evalJet_periodic (f : Strip.Seq) (n : ℕ) : Function.Periodic (evalJet f n) 1 := by
  intro x
  simp only [evalJet,Complex.ofReal_add,Complex.ofReal_one,eval_periodic]

theorem evalJet_edge {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f) (hρ : 0 < ρ)
    (n : ℕ) (ω x : ℝ) :
    evalJet (edgeDifference ω f) n x = evalJet f n (x+ω)-evalJet f n x := by
  have hm := fourierJet_mem hρ hf n
  have he : fourierJet n (translate ω f) = translate ω (fourierJet n f) := by
    funext k
    simp [fourierJet,Coeff.diagonal_apply,translate,mul_left_comm]
  unfold edgeDifference evalJet
  rw [map_sub,he,(hm.translate_bound ω).1.eval_sub hm (by simpa using (half_pos hρ).le),
    eval_translate,Complex.ofReal_add,Complex.sub_re]

end KAM.III

