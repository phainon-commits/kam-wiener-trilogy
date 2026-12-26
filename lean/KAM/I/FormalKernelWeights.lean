import KAM.I.FormalMarkedActual
import KAM.I.FormalRestrictSolution
import KAM.I.FormalBasis
import KAM.I.CoeffKernel

open scoped BigOperators
namespace KAM.I.Coeff

theorem Mask.weight_all (n : ℕ) : (Mask.all n).weight=n := by
  induction n with
  | zero => rfl
  | succ n ih => change (Mask.all n).weight+1=n+1; omega

theorem Mask.productWeight_labelset {n : ℕ} (S : Mask n) (w : Fin n → ℝ) :
    S.productWeight w = ∏ i ∈ S.labelset, w i := by
  induction S with
  | empty => simp [Mask.productWeight,Mask.labelset]
  | snoc S b ih =>
    cases b
    · simp only [Mask.labelset,Mask.productWeight,Bool.false_eq_true,if_false,mul_one,Finset.prod_map]
      change S.productWeight (fun i => w i.castSucc) = ∏ i ∈ S.labelset, w i.castSucc
      exact ih (fun i => w i.castSucc)
    · simp only [Mask.productWeight,Mask.labelset,if_true,Finset.prod_insert (Mask.last_not_mem_map _),
        Finset.prod_map]
      rw [ih,mul_comm]
      rfl

theorem Mask.inputProduct_labelset {n : ℕ} (S : Mask n) (k : Fin n → ℤ) :
    (S.inputProduct k : ℝ) = ∏ i ∈ S.labelset, |(k i : ℝ)| := by
  induction S with
  | empty => simp [Mask.inputProduct,Mask.labelset]
  | snoc S b ih =>
    cases b
    · simp only [Mask.labelset,Mask.inputProduct,Bool.false_eq_true,if_false,mul_one,Finset.prod_map]
      change (S.inputProduct (fun i => k i.castSucc) : ℝ) = ∏ i ∈ S.labelset, |(k i.castSucc : ℝ)|
      exact ih (fun i => k i.castSucc)
    · simp only [Mask.inputProduct,Mask.labelset,if_true,Finset.prod_insert (Mask.last_not_mem_map _),
        Finset.prod_map,Int.cast_mul,Int.cast_abs]
      rw [ih,mul_comm]
      rfl

theorem Mask.productWeight_select {n : ℕ} (S : Mask n) (w : Fin n → ℝ) :
    S.productWeight w = ∏ i : Fin S.weight, w (S.select i) := by
  induction S with
  | empty =>
    change 1 = ∏ i : Fin 0, _
    simp only [Fin.prod_univ_zero]
  | snoc S b ih =>
    cases b
    · change S.productWeight (fun i => w i.castSucc)*1 =
        ∏ i : Fin S.weight, w (S.select i).castSucc
      rw [mul_one,ih]
    · change S.productWeight (fun i => w i.castSucc)*w (Fin.last _) =
        ∏ i : Fin (S.weight+1), w ((S.snoc true).select i)
      rw [Fin.prod_univ_castSucc,ih]
      have hm (i : Fin S.weight) : (S.snoc true).select i.castSucc = (S.select i).castSucc :=
        Fin.lastCases_castSucc _
      have hl : (S.snoc true).select (Fin.last S.weight) = Fin.last _ := Fin.lastCases_last
      simp only [hm,hl]

theorem Mask.abs_momentum_bound {n : ℕ} (S : Mask n) (k : Fin n → ℤ)
    (M : ℝ) (hk : ∀ i, |(k i : ℝ)| ≤ M) :
    |(S.momentum k : ℝ)| ≤ (S.weight : ℝ)*M := by
  induction S with
  | empty => simp [Mask.momentum,Mask.weight]
  | snoc S b ih =>
    cases b
    · simpa [Mask.momentum_snoc,Mask.weight] using ih (fun i => k i.castSucc) (fun i => hk _)
    · simp only [Mask.momentum_snoc,if_true,Mask.weight,Int.cast_add,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ |(S.momentum (fun i => k i.castSucc) : ℝ)|+|(k (Fin.last _) : ℝ)| := abs_add_le _ _
        _ ≤ (S.weight : ℝ)*M + M := add_le_add (ih _ (fun i => hk _)) (hk _)
        _ = _ := by ring

namespace Laurent

theorem mode_abs_one {q : ℤ} (h : q ≠ 0) : (1 : ℝ) ≤ |(q : ℝ)| := by
  exact_mod_cast (show (1 : ℤ) ≤ |q| by have := abs_pos.mpr h; omega)

theorem abs_momentum_add_bound {n : ℕ} (S : Mask n) (k : Fin n → ℤ)
    (m : ℤ) (M : ℝ) (hm : |(m : ℝ)| ≤ M) (hk : ∀ i, |(k i : ℝ)| ≤ M) :
    |((m+S.momentum k : ℤ) : ℝ)| ≤ ((n : ℝ)+1)*M := by
  have hM := le_trans (abs_nonneg (m : ℝ)) hm
  rw [Int.cast_add]
  calc
    _ ≤ |(m : ℝ)| + |(S.momentum k : ℝ)| := abs_add_le _ _
    _ ≤ M + (S.weight : ℝ)*M := add_le_add hm (S.abs_momentum_bound k M hk)
    _ ≤ ((n : ℝ)+1)*M := by
      have hw : (S.weight : ℝ) ≤ n := by exact_mod_cast S.weight_le
      nlinarith [mul_le_mul_of_nonneg_right hw hM]

end Laurent
end KAM.I.Coeff
