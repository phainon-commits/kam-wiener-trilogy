import KAM.I.ShellRowsJetHorner
import KAM.I.FormalExp
import Mathlib.Tactic.LinearCombination
/-! Substitution of the common nilpotent scalar into time coefficients. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff.Laurent
open Strip (spike conv mode)
open KAM.I.Jet

variable {n : ℕ} {a b : Coeffs}

def scalar (n : ℕ) : ℂ →+* RingAt n :=
  (algebraMap (Coeff.Jet ℂ n) (RingAt n)).comp (embedScalar n)

theorem atom_spike (n : ℕ) (c : ℂ) : atom n (spike 0 c) = scalar n c := by
  rw [atom,encode_spike,scalarMap_single]
  rfl

@[simp] theorem atom_zero (n : ℕ) : atom n 0 = 0 := by rw [atom,encode_zero,map_zero]

theorem sub_scale (T : RingAt n) (d : ℕ) (c : ℂ) (ha : finite a) :
    sub T d (c • a) = scalar n c * sub T d a := by
  have he : c • a = (fun j => conv (spike 0 c) (a j)) := by
    funext j k
    simp [Strip.spike_conv]
  rw [he,sub_left T d (FiniteModes.spike_finite _ _) ha,atom_spike]

def expo (d N : ℕ) (U : RingAt n) : RingAt n :=
  ∑ i ∈ Finset.range N, scalar n ((↑(d+i).factorial:ℂ)⁻¹) * U^i

theorem expo_succ (d N : ℕ) (U : RingAt n) :
    expo d (N+1) U = scalar n ((d.factorial:ℂ)⁻¹) + U * expo (d+1) N U := by
  rw [expo,Finset.sum_range_succ',add_comm,pow_zero,mul_one,add_zero,expo,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show d+(i+1) = d+1+i by omega,pow_succ]
  ring

theorem sub_exp (T x U : RingAt n) (d N : ℕ) (hx : x * T^N = 0)
    (ha : finite a) (h₀ : a 0 = 0) (hu : x * sub T N a = x * U) :
    x * sub T N (expCoeff a d N) = x * expo d N U := by
  induction N generalizing x d with
  | zero => simp [expo,sub]
  | succ N ih =>
    have hx' : x*T*T^N = 0 := by rwa [mul_assoc,← pow_succ']
    have hu' : x*T*sub T N a = x*T*U := by
      rw [← sub_trunc T (x*T) N hx' a]
      linear_combination T*hu
    have h₁ := ih (x*T) (d+1) hx' hu'
    have h₂ := sub_product T (x*T) N hx' ha.tail
      (b := expCoeff a (d+1) N) (FiniteModes.exp ha _ _)
    rw [sub_step,expo_succ]
    change x * (atom n (spike 0 ((d.factorial:ℂ)⁻¹)) +
      T * sub T N (mulCoeff (shift a) (expCoeff a (d+1) N))) = _
    rw [atom_spike]
    rw [sub_step,h₀,atom_zero,zero_add,← mul_assoc] at hu
    have h₃ : x*U*expo (d+1) N U =
        x*T*sub T N (shift a)*sub T N (expCoeff a (d+1) N) := by
      rw [← hu]
      linear_combination -sub T N (shift a)*h₁
    linear_combination h₂ - h₃

theorem expo_eq (μ : ℂ) (U : RingAt n) (N : ℕ) :
    expo 0 N (scalar n μ * U) =
      Coeff.jetExp (expCoefficients (embedScalar n) μ) N U := by
  unfold expo Coeff.jetExp
  apply Finset.sum_congr rfl
  intro i _
  change _ = scalar n (μ^i / (i.factorial:ℂ)) * U^i
  rw [div_eq_mul_inv,map_mul,map_pow,zero_add,mul_pow]
  ring

theorem sub_wave (T x U : RingAt n) (N : ℕ) (hx : x*T^N = 0) (ha : finite a)
    (h₀ : a 0 = 0) (hu : x * sub T N a = x * U) (f : Strip.Seq) (q : ℤ) :
    x * sub T N (waveCoeff f a N q) =
      x * (AddMonoidAlgebra.single q (embedScalar n (f q)) *
        Coeff.jetExp (expCoefficients (embedScalar n) (mode q)) N U) := by
  have h₁ : finite (mode q • a) := fun i => (ha i).scale _
  have h₂ : (mode q • a) 0 = 0 := by simp [h₀]
  have h₃ : x * sub T N (mode q • a) = x * (scalar n (mode q) * U) := by
    rw [sub_scale T N _ ha]
    linear_combination scalar n (mode q) * hu
  have he := sub_exp T x _ 0 N hx h₁ h₂ h₃
  rw [expo_eq] at he
  unfold waveCoeff
  rw [sub_left T N (FiniteModes.spike_finite q _) (FiniteModes.exp h₁ _ _),atom,
    encode_spike,scalarMap_single]
  linear_combination (AddMonoidAlgebra.single q (embedScalar n (f q)) : RingAt n) * he

end KAM.I.Shell.Temporal
