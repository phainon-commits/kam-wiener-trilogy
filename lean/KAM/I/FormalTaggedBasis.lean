import KAM.I.FormalTaggedResponse

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem picard_finite_source {n : ℕ} (z : ℂˣ) (a : ℂ) (F : Finset ℤ) (k : Fin n → ℤ)
    (hk : ∀ i, k i ∈ F) (u : Modes (Jet ℂ n)) :
    finitePicard z a F (taggedForce (fun i => AddMonoidAlgebra.single (k i) 1)) u =
      picard z a k u := by
  classical
  unfold finitePicard picard forceCompose compose taggedForce
  have hS (j : ℤ) :
      forwardSymbol z j*backwardSymbol z j =
        if j=0 then 0 else (((z^j : ℂˣ) : ℂ)-1)⁻¹*(1-((z^(-j) : ℂˣ) : ℂ))⁻¹ := by
    unfold forwardSymbol backwardSymbol
    split_ifs <;> simp only [zero_mul]
  simp only [hS]
  congr 1
  have he (q : ℤ) :
      AddMonoidAlgebra.single q (∑ i : Fin n, label n i *
          embedScalar n ((AddMonoidAlgebra.single (k i) (1 : ℂ)).coeff q)) =
        ∑ i : Fin n, AddMonoidAlgebra.single q (label n i *
          embedScalar n ((AddMonoidAlgebra.single (k i) (1 : ℂ)).coeff q)) :=
    map_sum (AddMonoidAlgebra.lsingle (R := Jet ℂ n) q) _ _
  simp only [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (k i)]
  · rw [wave,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,map_one,mul_one]
  · intro q _ hq
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hq,map_zero,mul_zero,
      AddMonoidAlgebra.single_zero,zero_mul]
  · exact fun h => (h (hk i)).elim

theorem actual_top_modes {n : ℕ} {ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (F : Finset ℤ) (k : Fin n → ℤ) (hkF : ∀ i, k i ∈ F) (hk : ∀ i, k i ≠ 0) :
    taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n
      (fun i => AddMonoidAlgebra.single (k i) 1) =
        AddMonoidAlgebra.single ((Mask.all n).momentum k) (physicalTop ω hr k) := by
  have hA : (2*↑Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  let U := Classical.choice (formal_solution_exists (rotationUnit ω)
    (2*↑Real.pi*Complex.I) hr hA n k hk)
  have hF : finitePicard (rotationUnit ω) (2*↑Real.pi*Complex.I) F
      (taggedForce (fun i => AddMonoidAlgebra.single (k i) 1)) =
        picard (rotationUnit ω) (2*↑Real.pi*Complex.I) k := funext (picard_finite_source _ _ F k hkF)
  change modeMask (Mask.all n) (((finitePicard (rotationUnit ω) (2*↑Real.pi*Complex.I) F
    (taggedForce (fun i => AddMonoidAlgebra.single (k i) 1)))^[n+1]) 0) = _
  rw [hF,← U.eq_picard_iterate hr]
  apply AddMonoidAlgebra.coeff_injective
  ext j
  rw [modeMask_coeff,AddMonoidAlgebra.coeff_single]
  by_cases hj : j=(Mask.all n).momentum k
  · subst j
    rw [Finsupp.single_eq_same,physicalTop,dif_pos hk]
  · rw [Finsupp.single_eq_of_ne hj]
    exact U.hasMomentum hr (Mask.all n) j hj

theorem weightedKernelTerm_entry {n : ℕ} {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (F : Finset ℤ) (f : Fin n → Wiener.L1) (k : Fin n → ℤ) (hkF : ∀ i, k i ∈ F)
    (hf0 : ∀ i, f i 0 = 0) (j : ℤ) :
    weightedKernelTerm τ s ω hr f k j =
      (Wiener.weight s j : ℂ) * ((∏ i, Wiener.coeff (Wiener.weight (labelExponent τ n+s)) (f i) (k i)) •
        taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n
          (fun i => AddMonoidAlgebra.single (k i) 1)).coeff j := by
  let j₀ := (Mask.all n).momentum k
  let W := Wiener.weight (labelExponent τ n+s)
  let P := ∏ i, Wiener.coeff W (f i) (k i)
  let T := taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n
  let b := fun i : Fin n => AddMonoidAlgebra.single (k i) (1 : ℂ)
  change lp.single (E := fun _ : ℤ => ℂ) 1 j₀ ((Wiener.weight s j₀ : ℂ)*physicalTop ω hr k*P) j = (Wiener.weight s j : ℂ)*(P • T b).coeff j
  by_cases hk : ∀ i, k i ≠ 0
  · rw [show T b = _ from actual_top_modes hr F k hkF hk]
    by_cases h : j=j₀
    · subst j
      rw [lp.single_apply_self,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,smul_eq_mul]
      ring
    · rw [lp.single_apply_ne _ _ _ h,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne h,smul_zero,mul_zero]
  · push Not at hk
    obtain ⟨i,hi⟩ := hk
    have hz : Wiener.coeff W (f i) (k i)=0 := by rw [hi,Wiener.coeff,hf0 i,zero_div]
    have hp : P=0 := Finset.prod_eq_zero (f := fun l => Wiener.coeff W (f l) (k l)) (Finset.mem_univ i) hz
    rw [hp,mul_zero,lp.single_zero,zero_smul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_zero,
      lp.coeFn_zero,Pi.zero_apply]

end KAM.I.Coeff.Laurent
