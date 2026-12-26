import KAM.I.FormalTaggedBasis

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

noncomputable def encodeForce (F : Finset ℤ) (f : ℤ → ℂ) : Modes ℂ :=
  ∑ q ∈ F, AddMonoidAlgebra.single q (f q)

theorem encodeForce_coeff (F : Finset ℤ) (f : ℤ → ℂ) (q : ℤ) :
    (encodeForce F f).coeff q = if q∈F then f q else 0 := by
  classical
  simp only [encodeForce,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single]
  by_cases h : q∈F
  · rw [if_pos h,Finset.sum_eq_single_of_mem q h]
    · rw [Finsupp.single_eq_same]
    · intro i _ hi
      rw [Finsupp.single_eq_of_ne hi.symm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : q ≠ i := fun e => h (e.symm ▸ hi)
    rw [Finsupp.single_eq_of_ne hn]

theorem encodeForce_coeff_supported (F : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ q ∉ F, f q=0) : (encodeForce F f).coeff = f := by
  funext q
  rw [encodeForce_coeff]
  split_ifs with h
  · rfl
  · exact (hf q h).symm

theorem taggedResponse_expand {n : ℕ} (z : ℂˣ) (a : ℂ) (F : Finset ℤ)
    (f : Fin n → ℤ → ℂ) :
    taggedResponse z a F n (fun i => encodeForce F (f i)) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n => F),
        (∏ i, f i (k i)) • taggedResponse z a F n (fun i => AddMonoidAlgebra.single (k i) 1) := by
  classical
  let T := taggedResponse z a F n
  have h (i : Fin n) : encodeForce F (f i) =
      ∑ q ∈ F, f i q • AddMonoidAlgebra.single q (1 : ℂ) := by
    unfold encodeForce
    apply Finset.sum_congr rfl
    intro q _
    rw [AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  simp only [h]
  change T (fun i => ∑ q ∈ F, f i q • AddMonoidAlgebra.single q 1) = _
  rw [T.map_sum_finset]
  apply Finset.sum_congr rfl
  intro k _
  exact T.map_smul_univ (fun i => f i (k i)) (fun i => AddMonoidAlgebra.single (k i) 1)

/-- The absolutely convergent Wiener definition reduces to the actual
multilinear tagged Picard response on arbitrary finite force families. -/
theorem weightedKernelSum_finite {n : ℕ} {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (F : Finset ℤ) (f : Fin n → Wiener.L1)
    (hf : ∀ i q, q ∉ F → f i q=0) (hf0 : ∀ i, f i 0=0) (j : ℤ) :
    weightedKernelSum τ s ω hr f j =
      (Wiener.weight s j : ℂ) *
        (taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n
          (fun i => encodeForce F (Wiener.coeff (Wiener.weight (labelExponent τ n+s)) (f i)))).coeff j := by
  classical
  let K := Fintype.piFinset (fun _ : Fin n => F)
  let T := taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n
  let W := Wiener.weight (labelExponent τ n+s)
  have hz (k : Fin n → ℤ) (hk : k ∉ K) : weightedKernelTerm τ s ω hr f k=0 := by
    have hh : ¬∀ i, k i∈F := by
      intro h
      exact hk (Fintype.mem_piFinset.mpr h)
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have he : Wiener.coeff W (f i) (k i)=0 := by rw [Wiener.coeff,hf i _ hi,zero_div]
    have hp : (∏ i, Wiener.coeff W (f i) (k i))=0 := Finset.prod_eq_zero (f := fun l => Wiener.coeff W (f l) (k l)) (Finset.mem_univ i) he
    unfold weightedKernelTerm
    rw [hp]
    simp only [mul_zero,lp.single_zero]
  unfold weightedKernelSum
  rw [tsum_eq_sum (s := K) hz,lp.coeFn_sum,Finset.sum_apply,taggedResponse_expand,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact weightedKernelTerm_entry hr F f k (Fintype.mem_piFinset.mp hk) hf0 j

end KAM.I.Coeff.Laurent
