import KAM.III.ProfileMultiplier
import KAM.III.ProfileDual
import KAM.III.ProfileNormalize

/-! Fourier coefficients of the positive trigonometric multiplier. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip
open scoped ComplexConjugate

theorem p_zero : p 0 = 1 := by decide +kernel

theorem p_outside {n : ℕ} (hn : 13 ≤ n) : p n = 0 := by
  unfold p
  have h : coefficients[n]? = none := Array.getElem?_eq_none (by simpa [coefficients] using hn)
  simp [h]

def multiplierSeq (j : ℤ) : ℂ := (p j.natAbs:ℂ)

theorem multiplierSeq_mem : Mem 0 multiplierSeq := by
  apply summable_of_ne_finset_zero (s:=Finset.Icc (-12:ℤ) 12)
  intro j hj
  have h : 13 ≤ j.natAbs := by
    simp only [Finset.mem_Icc] at hj
    omega
  simp [KAM.I.Strip.mass,multiplierSeq,p_outside h]

theorem wave_cos_pair (n : ℤ) (x : ℝ) :
    wave n x+wave (-n) x = (2*Real.cos (2*Real.pi*(n:ℝ)*x):ℝ) := by
  have hm : wave n x = Complex.exp ((2*Real.pi*(n:ℝ)*x:ℝ)*Complex.I) := by
    unfold wave mode
    push_cast
    ring_nf
  let t : ℝ := 2*Real.pi*(n:ℝ)*x
  have hw : wave n x = Complex.exp ((t:ℂ)*Complex.I) := hm
  change wave n x+wave (-n) x = ((2*Real.cos t:ℝ):ℂ)
  rw [← wave_conjugate,hw,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring
theorem multiplier_seq_eval (x : ℝ) : eval multiplierSeq x = (multiplier x:ℂ) := by
  let f := fun j : ℤ => multiplierSeq j*wave j x
  have hf := (multiplierSeq_mem.terms (z:=x) (by simp)).of_norm
  have hfp : Summable (fun n : ℕ => f (n:ℤ)) := hf.comp_injective Nat.cast_injective
  have hfn : Summable (fun n : ℕ => f (-((n:ℤ)+1))) :=
    hf.comp_injective (fun (i j : ℕ) (h : -((i:ℤ)+1)=-((j:ℤ)+1)) => by omega)
  change (∑' j, f j) = _
  rw [tsum_of_nat_of_neg_add_one hfp hfn,hfp.tsum_eq_zero_add]
  have hz : f 0 = 1 := by simp [f,multiplierSeq,p_zero]
  rw [Nat.cast_zero,hz,add_assoc,← Summable.tsum_add _ hfn]
  · unfold multiplier
    push_cast
    rw [tsum_eq_sum (s:=Finset.range 12) (fun n hn => ?_)]
    · rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      have he : Int.natAbs ((n:ℤ)+1) = n+1 := by omega
      simp only [f,multiplierSeq,Int.natAbs_neg,he,← mul_add]
      rw [wave_cos_pair]
      push_cast
      ring
    · have hn' : 13 ≤ n+1 := by simpa using hn
      have he : Int.natAbs ((n:ℤ)+1) = n+1 := by omega
      simp only [f,multiplierSeq,Int.natAbs_neg,he,
        p_outside hn',Rat.cast_zero,zero_mul,add_zero]
  · exact (summable_nat_add_iff 1).2 hfp

end KAM.III.Profile.Certificate


