import KAM.I.FormalPhysicalKernel
import KAM.I.Wiener
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open scoped BigOperators ENNReal
namespace KAM.I.Coeff.Laurent

theorem independent_abs_sum {n : ℕ} (f : Fin n → ℤ → ℝ)
    (hf : ∀ i, Summable (f i)) (h0 : ∀ i x, 0 ≤ f i x) :
    Summable (fun k : Fin n → ℤ => ∏ i, f i (k i)) ∧
      (∑' k : Fin n → ℤ, ∏ i, f i (k i)) = ∏ i, ∑' x, f i x := by
  induction n with
  | zero =>
    let k₀ : Fin 0 → ℤ := Fin.elim0
    have he (k : Fin 0 → ℤ) : k=k₀ := funext (fun i => Fin.elim0 i)
    let : Unique (Fin 0 → ℤ) := ⟨⟨k₀⟩,he⟩
    constructor
    · exact Summable.of_finite
    · rw [tsum_fintype]
      simp only [Fin.prod_univ_zero, Finset.sum_const, Finset.card_univ,Fintype.card_unique,one_smul]
  | succ n ih =>
    let f₀ : Fin n → ℤ → ℝ := fun i => f i.castSucc
    obtain ⟨hs,he⟩ := ih f₀ (fun i => hf _) (fun i => h0 _)
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => ℤ)
    let A := fun k : Fin n → ℤ => ∏ i, f₀ i (k i)
    let B := f (Fin.last n)
    have hEq : (fun p => ∏ i : Fin (n+1), f i (e p i)) = fun p => A p.2 * B p.1 := by
      funext p
      rw [Fin.prod_univ_castSucc]
      simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,Fin.snoc_last]
      rfl
    have hProd := (hf (Fin.last n)).mul_of_nonneg hs (h0 (Fin.last n))
      (fun k => Finset.prod_nonneg (fun i _ => h0 _ _))
    have heSum : Summable (fun p => ∏ i : Fin (n+1), f i (e p i)) := by
      rw [hEq]
      simp only [mul_comm (A _)] 
      exact hProd
    refine ⟨e.summable_iff.mp heSum,?_⟩
    rw [← e.tsum_eq, hEq, Fin.prod_univ_castSucc, ← he]
    have heProd := (hf (Fin.last n)).tsum_mul_tsum hs hProd
    rw [mul_comm (∑' k : Fin n → ℤ, ∏ i, f₀ i (k i))]
    simpa only [mul_comm (A _)] using heProd.symm

noncomputable def physicalTop {n : ℕ} (ω : ℝ)
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (k : Fin n → ℤ) : ℂ :=
  if hk : ∀ i, k i ≠ 0 then
    let u := Classical.choice (formal_solution_exists (rotationUnit ω)
      (2*↑Real.pi*Complex.I) hr
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero) n k hk)
    (Mask.all n).coefficient (u.u.coeff ((Mask.all n).momentum k))
  else 0

theorem physicalTop_bound {τ : ℝ} {n : ℕ} (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) (k : Fin n → ℤ),
      ‖physicalTop ω (rotationUnit_nonresonant hd hγ) k‖ ≤
        C*(γ⁻¹)^(2*n) * ∏ i : Fin n, Wiener.weight (labelExponent τ n) (k i) := by
  obtain ⟨C,hC,h⟩ := physical_uniform_kernel hτ n
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd k
  unfold physicalTop
  split_ifs with hk
  · simpa only [Wiener.weight, max_eq_right (mode_abs_one (hk _))] using h hγ hd k _ hk _
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (inv_nonneg.mpr hγ.le) _))
      (Finset.prod_nonneg (fun i _ => (Wiener.weight_pos _ _).le))

theorem top_output_weight {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (k : Fin n → ℤ)
    (hk : ∀ i, k i ≠ 0) :
    Wiener.weight s ((Mask.all n).momentum k) ≤
      ((n : ℝ)+1)^s * ∏ i : Fin n, Wiener.weight s (k i) := by
  let S := Mask.all n
  let A := (S.inputProduct k : ℝ)
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact_mod_cast (show (1 : ℤ) ≤ S.inputProduct k by have := S.inputProduct_pos k hk; omega)
  have hp : |(S.momentum k : ℝ)| ≤ (n : ℝ)*A := by
    have hm := S.momentum_le_inputProduct k hk
    rw [show S.weight=n from Mask.weight_all n] at hm
    dsimp only [A]
    exact_mod_cast hm
  have hq : max 1 |(S.momentum k : ℝ)| ≤ ((n : ℝ)+1)*A := by
    apply max_le
    · have hn : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_le_mul_of_one_le_of_one_le hn hA
    · exact hp.trans (by linarith)
  unfold Wiener.weight
  apply (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hq hs).trans_eq
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hA)]
  congr 1
  dsimp only [A,S]
  rw [Mask.inputProduct_labelset,Mask.labelset_all,← Real.finsetProd_rpow _ _ (fun i _ => abs_nonneg _) s]
  apply Finset.prod_congr rfl
  exact fun i _ => congrArg (fun x : ℝ => x^s) (max_eq_right (mode_abs_one (hk i))).symm

noncomputable def weightedKernelTerm {n : ℕ} (τ s ω : ℝ)
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (inputs : Fin n → Wiener.L1) (k : Fin n → ℤ) : Wiener.L1 :=
  let j := (Mask.all n).momentum k
  lp.single (E := fun _ : ℤ => ℂ) 1 j
    ((Wiener.weight s j : ℂ) * physicalTop ω hr k *
      ∏ i : Fin n, Wiener.coeff (Wiener.weight (labelExponent τ n+s)) (inputs i) (k i))

theorem weightedKernelTerm_of_bound {τ s ω : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (f : Fin n → Wiener.L1) (k : Fin n → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hkern : ‖physicalTop ω hr k‖ ≤ B * ∏ i : Fin n, Wiener.weight (labelExponent τ n) (k i)) :
    ‖weightedKernelTerm τ s ω hr f k‖ ≤
      (((n : ℝ)+1)^s * B) * ∏ i : Fin n, ‖f i (k i)‖ := by
  let N := ((n : ℝ)+1)^s
  have hN : 0 ≤ N := Real.rpow_nonneg (by positivity) _
  let j := (Mask.all n).momentum k
  let W := Wiener.weight (labelExponent τ n+s)
  let V := Wiener.weight (labelExponent τ n)
  let S := Wiener.weight s
  let t := physicalTop ω hr k
  have hj : Wiener.weight s j ≥ 0 := (Wiener.weight_pos _ _).le
  have hcoef (i : Fin n) : W (k i)*‖Wiener.coeff W (f i) (k i)‖=‖f i (k i)‖ :=
    Wiener.mul_norm_coeff (Wiener.weight_pos _) _ _
  have hweights (i : Fin n) : V (k i)*S (k i)=W (k i) := by
    unfold V S W Wiener.weight
    exact (Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _ _).symm
  unfold weightedKernelTerm
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hj,norm_prod]
  change S j*‖t‖*(∏ i, ‖Wiener.coeff W (f i) (k i)‖) ≤ _
  by_cases hk : ∀ i, k i ≠ 0
  · have hout := top_output_weight s hs k hk
    calc
      _ ≤ (N * ∏ i, S (k i)) * (B*∏ i, V (k i)) *
          ∏ i, ‖Wiener.coeff W (f i) (k i)‖ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        exact mul_le_mul hout hkern (norm_nonneg _) (mul_nonneg hN (Finset.prod_nonneg
          (fun i _ => (Wiener.weight_pos _ _).le)))
      _ = (N*B)*(∏ i, V (k i)*S (k i)*‖Wiener.coeff W (f i) (k i)‖) := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
        ring
      _ = _ := by simp only [N,hweights,hcoef]
  · have ht : t=0 := dif_neg hk
    rw [ht,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg hN hB) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

theorem weightedKernelTerm_bound {τ s : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
      (inputs : Fin n → Wiener.L1) (k : Fin n → ℤ),
      ‖weightedKernelTerm τ s ω (rotationUnit_nonresonant hd hγ) inputs k‖ ≤
        C*(γ⁻¹)^(2*n) * ∏ i : Fin n, ‖inputs i (k i)‖ := by
  obtain ⟨B,hB,hKernel⟩ := physicalTop_bound (n := n) hτ
  let N := ((n : ℝ)+1)^s
  have hN : 0 ≤ N := Real.rpow_nonneg (by positivity) _
  refine ⟨N*B,mul_nonneg hN hB,?_⟩
  intro ω γ hγ hd f k
  have hγ' : 0 ≤ (γ⁻¹)^(2*n) := pow_nonneg (inv_nonneg.mpr hγ.le) _
  have h := weightedKernelTerm_of_bound hs (rotationUnit_nonresonant hd hγ) f k
    (B*(γ⁻¹)^(2*n)) (mul_nonneg hB hγ') (hKernel hγ hd k)
  simpa only [mul_assoc] using h

noncomputable def weightedKernelSum {n : ℕ} (τ s ω : ℝ)
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (inputs : Fin n → Wiener.L1) : Wiener.L1 :=
  ∑' k : Fin n → ℤ, weightedKernelTerm τ s ω hr inputs k

/-- The actual top-monomial kernel sums absolutely from weighted Wiener
data. The order-j multilinear bound applies to arbitrary L¹ coefficients
in the weighted Fourier chart, including infinite input support. -/
theorem weightedKernelSum_bound {τ s : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
      (inputs : Fin n → Wiener.L1),
      (Summable fun k : Fin n → ℤ =>
        ‖weightedKernelTerm τ s ω (rotationUnit_nonresonant hd hγ) inputs k‖) ∧
      ‖weightedKernelSum τ s ω (rotationUnit_nonresonant hd hγ) inputs‖ ≤
        C*(γ⁻¹)^(2*n) * ∏ i : Fin n, ‖inputs i‖ := by
  obtain ⟨C,hC,h⟩ := weightedKernelTerm_bound (n := n) hτ hs
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd f
  let g := fun k : Fin n → ℤ => ∏ i : Fin n, ‖f i (k i)‖
  let B := C*(γ⁻¹)^(2*n)
  obtain ⟨hg,he⟩ := independent_abs_sum (fun i x => ‖f i x‖)
    (fun i => Wiener.summable (f i)) (fun _ _ => norm_nonneg _)
  have hsum := hg.mul_left B
  have hsN := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (h hγ hd f) hsum
  refine ⟨hsN,(norm_tsum_le_tsum_norm hsN).trans ?_⟩
  have hb := hsN.tsum_le_tsum (h hγ hd f) hsum
  change _ ≤ ∑' k : Fin n → ℤ, B * g k at hb
  rw [hg.tsum_mul_left,he] at hb
  simpa only [Wiener.norm_eq] using hb

end KAM.I.Coeff.Laurent
