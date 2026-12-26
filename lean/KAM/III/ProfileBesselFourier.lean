import KAM.III.ProfileBesselSeries

/-! The integer-order Bessel series for the retained one-harmonic phase. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip
open scoped ComplexConjugate

def besselTerm (n j : ℕ) (z : ℝ) : ℝ :=
  (z/2)^(n+2*j)/((j.factorial*(n+j).factorial:ℕ):ℝ)

def besselJ (n : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, (-1:ℝ)^j*besselTerm n j z

theorem cosineSeq_split (z : ℝ) :
    cosineSeq z = spike 1 ((z/2:ℝ):ℂ)+spike (-1) ((z/2:ℝ):ℂ) := by
  funext j
  by_cases h : j=1
  · subst j
    simp [cosineSeq,spike]
  by_cases h' : j= -1
  · subst j
    simp [cosineSeq,spike]
  simp [cosineSeq,spike,h,h']

def cosineExpSeq (z : ℝ) : Seq :=
  let a := ((z/2:ℝ):ℂ)*Complex.I
  conv (expSeq (spike 1 a)) (expSeq (spike (-1) a))

theorem cosineExpSeq_mem (z : ℝ) : Mem 0 (cosineExpSeq z) := by
  let a := ((z/2:ℝ):ℂ)*Complex.I
  have hf : Mem 0 (spike 1 a) := summable_spike _ _ _
  have hg : Mem 0 (spike (-1) a) := summable_spike _ _ _
  exact ((hf.exp_bound le_rfl).1.product (hg.exp_bound le_rfl).1 le_rfl).1

theorem cosineExpSeq_eval (z x : ℝ) :
    eval (cosineExpSeq z) x = phaseExp (cosinePhase z) x := by
  let a := ((z/2:ℝ):ℂ)*Complex.I
  let c := ((z/2:ℝ):ℂ)
  have hf : Mem 0 (spike 1 a) := summable_spike _ _ _
  have hg : Mem 0 (spike (-1) a) := summable_spike _ _ _
  have hf' : Mem 0 (spike 1 c) := summable_spike _ _ _
  have hg' : Mem 0 (spike (-1) c) := summable_spike _ _ _
  have h := (cosinePhase z).real.eval_real x
  change (((cosinePhase z).val x:ℝ):ℂ) = eval (cosineSeq z) x at h
  rw [cosineSeq_split,hf'.eval_add hg' (by simp),eval_spike,eval_spike] at h
  change eval (conv (expSeq (spike 1 a)) (expSeq (spike (-1) a))) x = _
  rw [(hf.exp_bound le_rfl).1.eval_conv (hg.exp_bound le_rfl).1 (by simp),
    hf.eval_exp (by simp),hg.eval_exp (by simp),eval_spike,eval_spike,← Complex.exp_add,
    phaseExp,h]
  congr 1
  dsimp only [a,c]
  ring

theorem cosineExp_fourier (z : ℝ) (j : ℤ) :
    unitCoeff (phaseExp (cosinePhase z)) j = cosineExpSeq z j := by
  simpa only [cosineExpSeq_eval,wave_conjugate,unitCoeff] using
    (cosineExpSeq_mem z).fourier le_rfl j

private def cosineSummand (z : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  let a := ((z/2:ℝ):ℂ)*Complex.I
  expSeq (spike 1 a) (j+(n:ℤ)) * expSeq (spike (-1) a) ((n:ℤ)-(j+(n:ℤ)))

private theorem cosineSummand_summable (z : ℝ) (n : ℕ) : Summable (cosineSummand z n) := by
  let a := ((z/2:ℝ):ℂ)*Complex.I
  have h₁ : Mem 0 (spike 1 a) := summable_spike _ _ _
  have h₂ : Mem 0 (spike (-1) a) := summable_spike _ _ _
  have h := ((weighted_conv (weight_pos 0) (weight_add le_rfl)
    (h₁.exp_bound le_rfl).1.summable (h₂.exp_bound le_rfl).1.summable).1 (n:ℤ)).of_norm
  exact h.comp_injective (Equiv.addRight (n:ℤ)).injective

private theorem cosineSummand_negative (z : ℝ) (n j : ℕ) :
    cosineSummand z n (-((j:ℤ)+1)) = 0 := by
  dsimp only [cosineSummand]
  rw [exponential_negative_mode,if_neg (by omega),mul_zero]

private theorem cosineSummand_positive (z : ℝ) (n j : ℕ) :
    cosineSummand z n j = Complex.I^n*(((-1:ℝ)^j*besselTerm n j z:ℝ):ℂ) := by
  let a := ((z/2:ℝ):ℂ)*Complex.I
  change expSeq (spike 1 a) ((j:ℤ)+(n:ℤ)) *
    expSeq (spike (-1) a) ((n:ℤ)-((j:ℤ)+(n:ℤ))) = _
  rw [exponential_positive_mode,exponential_negative_mode,if_pos (by omega),if_pos (by omega)]
  rw [show ((j:ℤ)+(n:ℤ)).toNat = n+j by omega,
    show (-((n:ℤ)-((j:ℤ)+(n:ℤ)))).toNat = j by omega]
  have hA : a^(n+j)*a^j =
      Complex.I^n*(((-1:ℝ)^j*(z/2)^(n+2*j):ℝ):ℂ) := by
    rw [← pow_add,show n+j+j=n+2*j by omega]
    unfold a
    rw [mul_pow,pow_add Complex.I,pow_mul Complex.I,Complex.I_sq]
    push_cast
    ring
  rw [div_mul_div_comm,hA,besselTerm]
  push_cast
  ring

theorem cosine_bessel_positive (z : ℝ) (n : ℕ) :
    unitCoeff (phaseExp (cosinePhase z)) n = Complex.I^n*(besselJ n z:ℂ) := by
  rw [cosineExp_fourier]
  let a := ((z/2:ℝ):ℂ)*Complex.I
  let S := fun i : ℤ => expSeq (spike 1 a) i * expSeq (spike (-1) a) ((n:ℤ)-i)
  change (∑' i, S i) = _
  let E : ℤ ≃ ℤ := Equiv.addRight (n:ℤ)
  have hu : Summable (fun j : ℕ => cosineSummand z n j) :=
    (cosineSummand_summable z n).comp_injective Nat.cast_injective
  have hv : Summable (fun j : ℕ => cosineSummand z n (-((j:ℤ)+1))) := by
    simp_rw [cosineSummand_negative]
    exact summable_zero
  have hzero : (∑' j : ℕ, cosineSummand z n (-((j:ℤ)+1))) = 0 := by
    simp_rw [cosineSummand_negative,tsum_zero]
  calc
    _ = ∑' j : ℤ, cosineSummand z n j := (E.tsum_eq S).symm
    _ = (∑' j : ℕ, cosineSummand z n j) + ∑' j : ℕ, cosineSummand z n (-((j:ℤ)+1)) :=
      tsum_of_nat_of_neg_add_one hu hv
    _ = ∑' j : ℕ, cosineSummand z n j := by rw [hzero,add_zero]
    _ = ∑' j : ℕ, Complex.I^n*(((-1:ℝ)^j*besselTerm n j z:ℝ):ℂ) :=
      tsum_congr (cosineSummand_positive z n)
    _ = _ := by rw [tsum_mul_left,← Complex.ofReal_tsum,besselJ]

theorem cosineExp_fourier_even (z : ℝ) (j : ℤ) :
    unitCoeff (phaseExp (cosinePhase z)) (-j) = unitCoeff (phaseExp (cosinePhase z)) j := by
  rw [cosineExp_fourier,cosineExp_fourier]
  let a := ((z/2:ℝ):ℂ)*Complex.I
  let U := expSeq (spike 1 a)
  let V := expSeq (spike (-1) a)
  have h (k : ℤ) : V (-k) = U k := by
    dsimp only [U,V]
    rw [exponential_negative_mode,exponential_positive_mode,neg_neg]
    simp
  have h' (k : ℤ) : U (-k) = V k := by simpa using (h (-k)).symm
  change conv U V (-j) = conv U V j
  conv_lhs => rw [conv_comm U V]
  unfold conv
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => V k*U (-j-k))]
  apply tsum_congr
  intro k
  change V (-k)*U (-j- -k) = U k*V (j-k)
  rw [h,show -j- -k = -(j-k) by omega,h']

end KAM.III.Profile
