import KAM.III.ProfileCertificateLowerPackedValue
import KAM.III.ProfileCertificateLowerPackedStats
import KAM.III.ProfileCertificateLowerInputRow
import KAM.III.ProfileCertificatePacking

/-! Polynomial equality from the packed integer residual certificate. -/
namespace KAM.III.Profile.Certificate

def lowerRootStart : ℤ := -1789

def lowerTargetRow : List ℤ :=
  (List.replicate lowerOffset 0 ++ lowerInputRow.map (fun x => (grid:ℤ)*x))

theorem coefficient_abs_of_mem {v : List ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ x ∈ v, |x| ≤ B) (n : ℕ) : |coefficient v n| ≤ B := by
  unfold coefficient
  by_cases hn : n < v.length
  · rw [List.getElem?_eq_getElem hn,Option.getD_some]
    exact h _ (List.getElem_mem hn)
  · rw [List.getElem?_eq_none (le_of_not_gt hn),Option.getD_none,abs_zero]
    exact hB

theorem block_abs_of_check {vs : List (List ℤ)} {B : ℕ}
    (h : vs.all (fun v => v.all (fun x => decide (x.natAbs ≤ B))) = true) {x : ℤ}
    (hx : x ∈ vs.flatten) : |x| ≤ (B:ℤ) := by
  obtain ⟨u,hu,hxu⟩ := List.mem_flatten.mp hx
  have h' : x.natAbs ≤ B :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h u hu) x hxu)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h'

theorem gridIndex_abs_of_mem {v : List ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ x ∈ v, |x| ≤ B) (a j : ℤ) : |gridIndex a v j| ≤ B := by
  unfold gridIndex
  by_cases hj : a ≤ j
  · rw [if_pos hj]
    exact coefficient_abs_of_mem hB h _
  · rw [if_neg hj,abs_zero]
    exact hB

theorem root_squared_coefficient (n : ℕ) :
    2*|coefficient (polynomialMul lowerRootRow lowerRootRow) n| < lowerPackBase := by
  have hG : 0 ≤ (grid:ℤ) := by positivity
  have hmem : ∀ x ∈ lowerRootRow, |x| ≤ 2*(grid:ℤ) :=
    fun _ hx => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using block_abs_of_check root_magnitude_check hx
  have hgrid : coefficient (polynomialMul lowerRootRow lowerRootRow) n =
      gridIndex (0+0) (polynomialMul lowerRootRow lowerRootRow) n := by
    simp [gridIndex,coefficient]
  rw [hgrid,gridIndex_polynomialMul,convolutionInteger_range]
  have h1 (i : ℕ) : |coefficient lowerRootRow i*gridIndex 0 lowerRootRow (n-(0+i))| ≤ (2*(grid:ℤ))^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (coefficient_abs_of_mem (by positivity) hmem i)
      (gridIndex_abs_of_mem (by positivity) hmem _ _) (abs_nonneg _) (by positivity)
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.range lowerRootRow.length) (fun i _ => h1 i))
  rw [root_length]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,root_length] at h2
  norm_num [grid,lowerPackBase] at h2 ⊢
  omega

theorem lowerTarget_bound (x : ℤ) (hx : x ∈ lowerTargetRow) :
    |x| ≤ (grid:ℤ)^2 := by
  unfold lowerTargetRow at hx
  rcases List.mem_append.mp hx with h|h
  · have he : x=0 := (List.mem_replicate.mp h).2
    simp [he]
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have he : |y| ≤ (grid:ℤ) := block_abs_of_check input_magnitude_check hy
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (grid:ℤ) by positivity),pow_two]
    exact mul_le_mul_of_nonneg_left he (by positivity)

theorem target_residual_coefficient (n : ℕ) :
    2*|coefficient (polynomialAdd lowerTargetRow lowerResidualRow) n| < lowerPackBase := by
  rw [coefficient_add,lowerResidualRow]
  have h1 := coefficient_abs_of_mem (sq_nonneg (grid:ℤ)) lowerTarget_bound n
  have h2 := coefficient_abs_of_mem (sq_nonneg (grid:ℤ))
    (fun x hx => by simpa only [Nat.cast_pow] using block_abs_of_check residual_magnitude_check hx) n
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  norm_num [grid,lowerPackBase] at h3 ⊢
  omega

theorem pack_replicate_zero (B : ℤ) (n : ℕ) : packInt B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,packInt,ih,mul_zero,zero_add]

theorem lowerTarget_pack :
    packInt lowerPackBase lowerTargetRow =
      lowerPackBase^lowerOffset*((grid:ℤ)*packBlocks lowerPackBase lowerInputBlocks) := by
  rw [lowerTargetRow,pack_append,pack_replicate_zero,zero_add,List.length_replicate,
    pack_map_mul,lowerInputRow,pack_flatten]

theorem lower_coefficients_check (n : ℕ) :
    coefficient (polynomialMul lowerRootRow lowerRootRow) n =
      coefficient (polynomialAdd lowerTargetRow lowerResidualRow) n := by
  apply packed_coefficients_equal (by norm_num [lowerPackBase]) root_squared_coefficient
    target_residual_coefficient _ n
  rw [pack_mul,← pow_two,pack_add,lowerRootRow,pack_flatten,lowerTarget_pack,
    lowerResidualRow,pack_flatten]
  exact lower_packed_check

end KAM.III.Profile.Certificate



