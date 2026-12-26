import KAM.III.ProfileCertificateAnchor

/-! Positive edges outside the finite certificate require no elimination. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def legalEdge (v : ℤ × ℤ) : Prop := v.1 < v.2 ∧ v.2-v.1 ≤ 12

instance (v : ℤ × ℤ) : Decidable (legalEdge v) := inferInstanceAs (Decidable (_ ∧ _))

def fullEdge (u : ℤ → ℂ) (v : ℤ × ℤ) : ℝ :=
  if legalEdge v then actualEdge v.1 v.2*‖u v.1-u v.2‖^2 else 0

theorem pairs_legal {v : ℤ × ℤ} (hv : v ∈ pairs) : legalEdge v := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  have h := (Finset.mem_filter.mp hi).2
  unfold legalEdge
  dsimp
  omega

theorem pairs_of_negative {v : ℤ × ℤ} (hv : legalEdge v)
    (hc : v.1 ≤ 0 ∧ 0 < v.2) (ha : v ≠ (0,1)) : v ∈ pairs := by
  have hl : -15 ≤ v.1 := by unfold legalEdge at hv; omega
  have hu : v.2 ≤ 16 := by unfold legalEdge at hv; omega
  let i := ((v.1+15).toNat,(v.2+15).toNat)
  have hj : (i.1:ℤ) = v.1+15 := by unfold i; simp [Int.toNat_of_nonneg (by omega : 0 ≤ v.1+15)]
  have hk : (i.2:ℤ) = v.2+15 := by
    unfold i
    simp [Int.toNat_of_nonneg (by omega : 0 ≤ v.2+15)]
  refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_range.mpr <;> (unfold legalEdge at hv; omega)
  · unfold legalEdge at hv
    refine ⟨by omega,by omega,?_⟩
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply ha
    exact Prod.ext (by dsimp at h1; omega) (by dsimp at h2; omega)
  · exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem all_edges_nonneg (hp : ∀ x, 0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x)
    (u : ℤ → ℂ) (h₀ : u 0 = 0) (h₁ : u 1 = 0) (hs : Summable (fullEdge u)) :
    0 ≤ ∑' v, fullEdge u v := by
  have hsum : 0 ≤ ∑ v ∈ pairs, fullEdge u v := by
    apply (anchored_finite_edges hp u h₀ h₁).trans_eq
    exact Finset.sum_congr rfl fun v hv => (if_pos (pairs_legal hv)).symm
  refine hsum.trans (hs.sum_le_tsum pairs (fun v hv => ?_))
  unfold fullEdge
  by_cases hlegal : legalEdge v
  · rw [if_pos hlegal]
    by_cases hc : v.1 ≤ 0 ∧ 0 < v.2
    · have ha : v = (0,1) := by
        by_contra hn
        exact hv (pairs_of_negative hlegal hc hn)
      subst v
      simp [h₀,h₁]
    · rw [actualEdge,if_neg hc]
      have h : 0 ≤ (p (v.2-v.1).natAbs:ℝ) := by exact_mod_cast p_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg h (weight_nonneg _)) (weight_nonneg _)) (sq_nonneg _)
  · rw [if_neg hlegal]

theorem full_edges_summable (u : ℤ → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    Summable (fullEdge u) := by
  let A : ℝ := ∑ n ∈ Finset.range 13, (p n:ℝ)
  have hp₀ (n : ℕ) : 0 ≤ (p n:ℝ) := by exact_mod_cast p_nonneg n
  have hA : 0 ≤ A := Finset.sum_nonneg (fun n _ => hp₀ n)
  have hsum : Summable fun v : ℤ × ℤ => (4*A)*(w v.1*w v.2) :=
    (weight_summable.mul_of_nonneg weight_summable weight_nonneg weight_nonneg).mul_left _
  apply Summable.of_norm_bounded hsum
  intro v
  have hv (h : legalEdge v) : (p (v.2-v.1).natAbs:ℝ) ≤ A := by
    have ht : (v.2-v.1).natAbs < 13 := by unfold legalEdge at h; omega
    exact Finset.single_le_sum (fun n _ => hp₀ n) (Finset.mem_range.mpr ht)
  have hSq : ‖u v.1-u v.2‖^2 ≤ 4 := by
    have hh := (norm_sub_le (u v.1) (u v.2)).trans (add_le_add (hu _) (hu _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by norm_num)
  unfold fullEdge
  split_ifs with he
  · have hEdge : |actualEdge v.1 v.2| = (p (v.2-v.1).natAbs:ℝ)*w v.1*w v.2 := by
      unfold actualEdge
      split_ifs <;> simp [abs_mul,abs_of_nonneg (hp₀ _),abs_of_nonneg (weight_nonneg _)]
    rw [Real.norm_eq_abs,abs_mul,hEdge,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (A*w v.1*w v.2)*4 := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv he)
          (weight_nonneg _)) (weight_nonneg _)) hSq (sq_nonneg _)
        (mul_nonneg (mul_nonneg hA (weight_nonneg _)) (weight_nonneg _))
      _ = _ := by ring
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg (weight_nonneg _) (weight_nonneg _))

end KAM.III.Profile.Certificate


