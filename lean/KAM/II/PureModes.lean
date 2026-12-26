import KAM.II.RealCosine
import KAM.II.LiftPrefix
import KAM.II.PacketResidue
import KAM.I.JetSignInverse

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton
open scoped ComplexConjugate

def harmonic (q : ℕ) (z : ℂ) : Seq :=
  spike (q:ℤ) (z/2) + spike (-(q:ℤ)) (conj z/2)

theorem harmonic_mem (q : ℕ) (z : ℂ) (R : ℝ) : Mem R (harmonic q z) :=
  ((mem_spike R _ _).add (mem_spike R _ _)).1

theorem harmonic_D (q : ℕ) (z : ℂ) :
    D (harmonic q z) =
      spike (q:ℤ) (mode q*(z/2)) + spike (-(q:ℤ)) (mode (-(q:ℤ))*(conj z/2)) := by
  funext j
  simp only [D, Coeff.diagonal_apply, harmonic, Pi.add_apply, mul_add]
  congr 1 <;> unfold spike <;> split_ifs <;> simp_all

theorem harmonic_mem_D (q : ℕ) (z : ℂ) (R : ℝ) : Mem R (D (harmonic q z)) := by
  rw [harmonic_D]
  exact ((mem_spike R _ _).add (mem_spike R _ _)).1

theorem harmonic_eval (q : ℕ) (z x : ℂ) :
    eval (harmonic q z) x = z/2 * wave q x + conj z/2 * wave (-(q:ℤ)) x := by
  have h := (mem_spike |x.im| (q:ℤ) (z/2)).eval_add
    (mem_spike |x.im| (-(q:ℤ)) (conj z/2)) (le_refl _)
  simpa only [eval_spike, harmonic] using h

theorem harmonic_zero (q : ℕ) (hq : 0 < q) (z : ℂ) : harmonic q z 0 = 0 := by
  unfold harmonic
  simp [spike, show (0:ℤ) ≠ (q:ℤ) by omega,
    show (0:ℤ) ≠ -(q:ℤ) by omega]

theorem harmonic_real (q : ℕ) (z : ℂ) : RealSeq (harmonic q z) := by
  intro j
  unfold harmonic
  change spike (q:ℤ) (z/2) (-j) + spike (-(q:ℤ)) (conj z/2) (-j) =
    conj (spike (q:ℤ) (z/2) j + spike (-(q:ℤ)) (conj z/2) j)
  have he : (-j=(q:ℤ)) ↔ j=-(q:ℤ) := by omega
  have hf : (-j=-(q:ℤ)) ↔ j=(q:ℤ) := by omega
  simp only [spike, he, hf, map_add, apply_ite, map_zero]
  have htwo : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  split_ifs <;> simp [htwo, add_comm]

theorem harmonic_size_le (q : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (R : ℝ) :
    size R (harmonic q z) ≤ Real.exp (2*Real.pi*R*q) := by
  have hb := ((mem_spike R (q:ℤ) (z/2)).add (mem_spike R (-(q:ℤ)) (conj z/2))).2
  unfold harmonic
  apply hb.trans_eq
  rw [size_spike,size_spike]
  simp only [weight,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ q from Nat.cast_nonneg q),
    norm_div, Complex.norm_conj, hz, Complex.norm_ofNat]
  ring

theorem harmonic_D_size_le (q : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (R : ℝ) :
    size R (D (harmonic q z)) ≤ (2*Real.pi*q) * Real.exp (2*Real.pi*R*q) := by
  rw [harmonic_D]
  apply (((mem_spike R _ _).add (mem_spike R _ _)).2).trans_eq
  rw [size_spike, size_spike]
  simp only [weight,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ q from Nat.cast_nonneg q),
    norm_mul, norm_mode, norm_div, Complex.norm_conj, hz, Complex.norm_ofNat]
  ring

theorem harmonic_scale_eval (q : ℕ) (z x : ℂ) :
    eval (harmonic q z) x = eval (harmonic 1 z) ((q:ℂ)*x) := by
  rw [harmonic_eval, harmonic_eval]
  have hw (j : ℤ) : wave (j*(q:ℤ)) x = wave j ((q:ℂ)*x) := by
    unfold wave mode
    congr 1
    push_cast
    ring
  simp only [Nat.cast_one]
  rw [← hw 1, ← hw (-1)]
  simp

theorem unpack_cosine (r : ℝ) (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ = 1) :
    Jet.unpack r (cosine q z hz) = ((q:ℝ)^(-r) : ℝ) • harmonic q z := by
  funext j
  rw [cosine_unpack r hq z hz]
  unfold harmonic
  by_cases hpos : j = (q:ℤ)
  · have hneg : j ≠ -(q:ℤ) := by omega
    rw [if_pos hpos]
    simp [Pi.smul_apply,Pi.add_apply,spike,hpos,hq.ne',Complex.real_smul]
    ring
  · by_cases hneg : j = -(q:ℤ)
    · rw [if_neg hpos, if_pos hneg]
      simp [Pi.smul_apply,Pi.add_apply,spike,hneg,hq.ne',Complex.real_smul]
      ring
    · simp [Pi.smul_apply,Pi.add_apply,spike,hpos,hneg]

theorem harmonic_laplace (ω : ℝ) (q : ℕ) (z x : ℂ) :
    eval (harmonic q z) (x+ω) + eval (harmonic q z) (x-ω) -
      2*eval (harmonic q z) x =
      -(chord ω (q:ℤ)^2 : ℝ) • eval (harmonic q z) x := by
  simp only [harmonic_eval, sub_eq_add_neg, wave_translate, Complex.real_smul, Complex.ofReal_neg]
  have h₁ := Jet.divisor_real ω (q:ℤ)
  have h₂ := Jet.divisor_real ω (-(q:ℤ))
  unfold Jet.divisor at h₁ h₂
  rw [chord_neg] at h₂
  push_cast at h₁ h₂ ⊢
  linear_combination z/2*wave (q:ℤ) x*h₁ + conj z/2*wave (-(q:ℤ)) x*h₂

end KAM.II.Pure



