import KAM.Supplement.NumScalar
import KAM.III.LatticeAngles

/-! Sine phases expressed with the same Fourier coefficients as the cosine phase. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.I.Strip
open scoped ComplexConjugate

def modeSine (q : ℕ) (hq : 0 < q) (z : ℝ) : Phase :=
  varArray (⟨fun _ : Fin 1 => q,fun _ => hq,fun _ _ _ => Subsingleton.elim _ _⟩ : VarFreq 1)
    (fun _ => -Complex.I*((z/2:ℝ):ℂ))

theorem modeSine_degree (q : ℕ) (hq : 0 < q) (z : ℝ) : degree q (modeSine q hq z) :=
  varArray_degree _ _ (fun _ _ => le_rfl)

theorem modeQuarterWave : wave 1 ((-(1/4):ℝ):ℂ) = -Complex.I := by
  unfold wave mode
  have h : ((2*Real.pi*(1:ℤ):ℝ):ℂ)*Complex.I*((-(1/4):ℝ):ℂ) =
      -(Real.pi:ℂ)/2*Complex.I := by push_cast; ring
  rw [h]
  exact Complex.exp_neg_pi_div_two_mul_I

theorem modeQuarterWave_neg : wave (-1) ((-(1/4):ℝ):ℂ) = Complex.I := by
  rw [← wave_conjugate,modeQuarterWave]
  simp

theorem modeWave_mul_nat (k : ℤ) (n : ℕ) (z : ℂ) :
    wave ((n:ℤ)*k) z = (wave k z)^n := by
  induction n with
  | zero => simp [wave_zero_mode]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

theorem modeSine_eval (q : ℕ) (hq : 0 < q) (z x : ℝ) :
    (modeSine q hq z).val x = (cosinePhase z).val ((q:ℝ)*x-1/4) := by
  apply Complex.ofReal_injective
  change ((eval (modeSine q hq z).seq x).re:ℂ) = _
  rw [(modeSine q hq z).real.eval_real x,cosinePhase_val,Complex.ofReal_mul,modeHarmonic_pair]
  unfold modeSine
  rw [varArray_eval,Fin.sum_univ_one]
  change -Complex.I*((z/2:ℝ):ℂ)*wave q x +
    conj (-Complex.I*((z/2:ℝ):ℂ))*wave (-(q:ℤ)) x = _
  have hf (j : ℤ) : wave j (((q:ℝ)*x-1/4:ℝ):ℂ) =
      wave ((q:ℤ)*j) x*wave j ((-(1/4):ℝ):ℂ) := by
    rw [sub_eq_add_neg,Complex.ofReal_add,wave_translate,Complex.ofReal_mul,KAM.III.Lattice.wave_dilate]
  rw [hf,hf,modeQuarterWave,modeQuarterWave_neg]
  rw [map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
  simp only [mul_one,mul_neg,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

def modeSign (j : ℤ) : ℝ := if j<0 then (-1:ℝ)^j.natAbs else 1

theorem modeSign_abs (j : ℤ) : |modeSign j|=1 := by
  by_cases h : j<0 <;> simp [modeSign,h,abs_pow]

theorem modeSine_rotation (z : ℝ) (j : ℤ) :
    cosineExpSeq z j*wave j ((-(1/4):ℝ):ℂ) =
      ((modeSign j*besselJ j.natAbs z:ℝ):ℂ) := by
  have he := modeHarmonic_zero j z
  rw [harmonicDerivative_zero,cosineExp_fourier] at he
  rw [he]
  rcases le_or_gt 0 j with hj|hj
  · have eqj : (j.natAbs:ℤ)*1=j := by omega
    have hw : wave j ((-(1/4):ℝ):ℂ) = (-Complex.I)^j.natAbs := by
      calc
        _ = wave ((j.natAbs:ℤ)*1) ((-(1/4):ℝ):ℂ) := congrArg (fun k => wave k _) eqj.symm
        _ = _ := by rw [modeWave_mul_nat,modeQuarterWave]
    rw [hw]
    simp only [modeSign,if_neg (not_lt.mpr hj),one_mul]
    calc
      (_:ℂ) = (Complex.I*(-Complex.I))^j.natAbs*(besselJ j.natAbs z:ℂ) := by rw [mul_pow]; ring
      _ = _ := by simp [Complex.I_sq,← pow_two]
  · have eqj : (j.natAbs:ℤ)*(-1)=j := by omega
    have hw : wave j ((-(1/4):ℝ):ℂ) = Complex.I^j.natAbs := by
      calc
        _ = wave ((j.natAbs:ℤ)*(-1)) ((-(1/4):ℝ):ℂ) := congrArg (fun k => wave k _) eqj.symm
        _ = _ := by rw [modeWave_mul_nat,modeQuarterWave_neg]
    rw [hw]
    simp only [modeSign,if_pos hj,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
    calc
      (_:ℂ) = (Complex.I*Complex.I)^j.natAbs*(besselJ j.natAbs z:ℂ) := by rw [mul_pow]; ring
      _ = _ := by rw [← pow_two,Complex.I_sq]

theorem modeSine_series (q : ℕ) (hq : 0 < q) (z x : ℝ) :
    phaseExp (modeSine q hq z) x =
      ∑' j : ℤ, ((modeSign j*besselJ j.natAbs z:ℝ):ℂ)*wave ((q:ℤ)*j) x := by
  rw [phaseExp,modeSine_eval,← phaseExp,← cosineExpSeq_eval]
  unfold eval
  apply tsum_congr
  intro j
  rw [sub_eq_add_neg,Complex.ofReal_add,wave_translate,Complex.ofReal_mul,KAM.III.Lattice.wave_dilate]
  rw [show cosineExpSeq z j*(wave ((q:ℤ)*j) x*wave j ((-(1/4):ℝ):ℂ)) =
    (cosineExpSeq z j*wave j ((-(1/4):ℝ):ℂ))*wave ((q:ℤ)*j) x by ring,modeSine_rotation]

theorem modeSine_coeff_summable (q : ℕ) (z x : ℝ) :
    Summable (fun j : ℤ => ((modeSign j*besselJ j.natAbs z:ℝ):ℂ)*wave ((q:ℤ)*j) x) := by
  simp_rw [← modeSine_rotation]
  apply Summable.of_norm
  simp_rw [norm_mul,wave_real, mul_one]
  exact (cosineExpSeq_mem z).abs_summable le_rfl

end KAM.Supplement
