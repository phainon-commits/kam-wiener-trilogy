import KAM.III.SignedAverage

noncomputable section
namespace KAM.III.History
open Finset
open scoped ComplexConjugate

def rowCorrelation (b : ℤ → ℤ → ℂ) (J R : Finset ℤ) (d : ℤ) : ℂ :=
  ∑ n ∈ J, ∑ m ∈ R, b (n+d) m * conj (b n m)

theorem squared_sum_bound (S : Finset ℤ) (a : ℤ → ℂ) :
    ‖∑ n ∈ S, a n‖^2 ≤ (S.card:ℝ)*(∑ n ∈ S, ‖a n‖^2) := by
  have hn := norm_sum_le S a
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)

theorem shifted_rows_cauchy {ι : Type*} {b : ℤ → ℤ → ℂ} {J R T : Finset ℤ}
    (D : ι → ℤ) (I : Finset ι) (hb : ∀ n ∉ J, ∀ m, b n m=0)
    (hT : ∀ d ∈ I, J.map (shiftEmbedding (D d)) ⊆ T) :
    (I.card:ℝ)^2*(∑ m ∈ R, ‖∑ n ∈ J, b n m‖^2) ≤
      (T.card:ℝ)*(∑ d ∈ I, ∑ e ∈ I, ‖rowCorrelation b J R (D d-D e)‖) := by
  let B := fun n m => ∑ d ∈ I, b (n+D d) m
  have hsum (m : ℤ) : ∑ n ∈ T, B n m = (I.card:ℂ)*(∑ n ∈ J, b n m) := by
    unfold B
    rw [sum_comm]
    rw [show (∑ d ∈ I, ∑ n ∈ T, b (n+D d) m)=∑ _ ∈ I, ∑ n ∈ J, b n m from
      sum_congr rfl (fun d hd => sum_shifted_cells (D d) (fun n hn => hb n hn m) (hT d hd))]
    simp [nsmul_eq_mul]
  have hp (m : ℤ) : (I.card:ℝ)^2*‖∑ n ∈ J, b n m‖^2 ≤
      (T.card:ℝ)*(∑ n ∈ T, ‖B n m‖^2) := by
    have hh := squared_sum_bound T (fun n => B n m)
    rwa [hsum,norm_mul,norm_natCast,mul_pow] at hh
  have hsq (n m : ℤ) : ‖B n m‖^2 =
      ∑ d ∈ I, ∑ e ∈ I, (b (n+D d) m*conj (b (n+D e) m)).re := by
    have he : (B n m*conj (B n m)).re=‖B n m‖^2 := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [← he]
    unfold B
    simp only [map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  have hex (d e : ι) (he : e ∈ I) :
      (∑ m ∈ R, ∑ n ∈ T, (b (n+D d) m*conj (b (n+D e) m)).re) =
        (rowCorrelation b J R (D d-D e)).re := by
    simp_rw [← Complex.re_sum]
    congr 1
    simp_rw [fun m => sum_shifted_correlation (a := fun n => b n m) (D d) (D e)
      (fun n hn => hb n hn m) (hT e he)]
    unfold rowCorrelation cellCorrelation
    rw [sum_comm]
  have htotal := sum_le_sum (fun m (_ : m ∈ R) => hp m)
  rw [← mul_sum,← mul_sum] at htotal
  refine htotal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [hsq]
  rw [show (∑ m ∈ R, ∑ n ∈ T, ∑ d ∈ I, ∑ e ∈ I, (b (n+D d) m*conj (b (n+D e) m)).re) =
      ∑ d ∈ I, ∑ e ∈ I, ∑ m ∈ R, ∑ n ∈ T, (b (n+D d) m*conj (b (n+D e) m)).re by
    rw [sum_comm]
    conv_lhs =>
      arg 2
      intro n
      rw [sum_comm]
      arg 2
      intro d
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_comm]]
  exact sum_le_sum fun d _ => sum_le_sum fun e he => (hex d e he).le.trans (Complex.re_le_norm _)

theorem reachable_rows_cs {ι : Type*} (A : Finset ι) (rows : ι → Finset ℤ)
    (W : ι → ℝ) (a : ι → ℤ → ℂ) (hW : ∀ j ∈ A, 0 < W j) :
    (∑ j ∈ A, ∑ m ∈ rows j, ‖a j m‖)^2 ≤
      (∑ j ∈ A, W j*(rows j).card)*(∑ j ∈ A, (∑ m ∈ rows j, ‖a j m‖^2)/W j) := by
  have hh (j : ι) : (∑ m ∈ rows j, ‖a j m‖)^2 ≤
      ((rows j).card:ℝ)*(∑ m ∈ rows j, ‖a j m‖^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (rows j) (fun _ => (1:ℝ)) (fun m => ‖a j m‖)
  let v := fun j => Real.sqrt (W j*(rows j).card)
  let z := fun j => Real.sqrt ((∑ m ∈ rows j, ‖a j m‖^2)/W j)
  have hv (j : ι) (hj : j ∈ A) : v j^2=W j*(rows j).card := Real.sq_sqrt
    (mul_nonneg (hW j hj).le (Nat.cast_nonneg _))
  have hz (j : ι) (hj : j ∈ A) : z j^2=(∑ m ∈ rows j, ‖a j m‖^2)/W j := Real.sq_sqrt
    (div_nonneg (Finset.sum_nonneg (fun m _ => sq_nonneg _)) (hW j hj).le)
  have ha (j : ι) (hj : j ∈ A) : (∑ m ∈ rows j, ‖a j m‖) ≤ v j*z j := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,hv _ hj,hz _ hj]
    refine (hh j).trans_eq ?_
    field_simp [(hW j hj).ne']
  refine (pow_le_pow_left₀ (sum_nonneg (fun j _ => sum_nonneg (fun m _ => norm_nonneg _)))
    (sum_le_sum ha) 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq A v z).trans_eq (by rw [sum_congr rfl hv,sum_congr rfl hz])

end KAM.III.History
