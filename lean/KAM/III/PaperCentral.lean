import KAM.III.CellConclusion
import KAM.III.RationalNearLaw
import KAM.III.PairMain
import KAM.II.ColumnCarrier
import KAM.II.PhaseEnergy

/-! Analytic central estimate and all-cutoff theorem for actual sparse pairs. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.II
open scoped BigOperators

variable {ω : ℝ} {hw : Irrational ω}

/-- Quarter-band bound, with uniformity over the full ball of admissible forces. -/
theorem lem_paper_central (h : SparsePairs hw) : CentralLaw h :=
  Cells.central_of_near h (fun reg hR => rational_near_law h reg Flow.endpointCost_ge hR)

/-- All-cutoff recovery for the prescribed rotation, including the single-pair lower class. -/
theorem th_paper_main (h : SparsePairs hw) :
    (∀ N : ℕ, rho ω r N ≤ 2^r*envelope hw ((N:ℝ)+1) 0 ∧
      envelope hw ((N:ℝ)+1) 0 ≤ CF.tailCost r*rho ω r N) ∧
    (∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∀ N : ℕ, ∀ t : ℝ, 0 < t → t ≤ η →
      t*envelope hw ((N:ℝ)+1) t ≤ A*actualJ ω r 0 N (Sparse 1) t ∧
      actualJ ω r 0 N (Sparse 1) t ≤ actualJ ω r 0 N (fun _ => True) t ∧
      actualJ ω r 0 N (fun _ => True) t ≤ actualB ω r 0 N (fun _ => True) t ∧
      actualB ω r 0 N (fun _ => True) t ≤ A*(t*envelope hw ((N:ℝ)+1) t)) :=
  th_paper_main_of_central h (lem_paper_central h).thin


/-- The quarter-band estimate for every pair, including the finite initial segment. -/
theorem lem_paper_central_all (h : SparsePairs hw) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ j L : ℕ,
      h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) → ∀ G : Wiener.X,
      Wiener.proj L G = G → ‖G‖ ≤ t₀ →
      centralMass (h.P j) L (Strip.carrier (L:ℤ) (axis ω r 0 G)) ≤
        1+C*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀) := by
  obtain ⟨t₀,C,ht₀,hC,hLate⟩ := lem_paper_central h
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp hLate
  let cost (j : ℕ) := (2*lStar (h.P j)+1)*(h.P j:ℝ)^c₀
  let E := C+∑ j ∈ Finset.range J, cost j
  have hCost (j : ℕ) : 0 ≤ cost j := by
    have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
    have hL := lStar_pos hp
    dsimp only [cost]
    positivity
  have hCE : C ≤ E := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hCost j))
  refine ⟨t₀,E,ht₀,hC.trans_le hCE,?_⟩
  intro j L hPL hL G hproj hG
  let p := (h.P j:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hWindow : 1 ≤ 1+(L:ℝ)/kStar p :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (kStar_pos hp).le)
  have hPower : 0 ≤ p^(-c₀) := Real.rpow_nonneg hp.le _
  by_cases hj : J ≤ j
  · exact (hJ j hj L hPL hL G hproj hG).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCE (zero_le_one.trans hWindow)) hPower) 1)
  · let u := axis ω r 0 G
    have hu : Strip.Mem 0 u :=
      (Shell.real_cost (le_refl (0:ℝ))
        (Wiener.mem_coeff (Wiener.weight_pos 0) (Shell.actual ω r 0 G).val)).1
    have huR : Strip.RealSeq u := (Jet.unpack_real 0 _).2
    have hPhase : Phase (Strip.carrier (L:ℤ) u) := by
      obtain ⟨hm,hunit⟩ := carrier_axis hu huR le_rfl L
      exact ⟨hm,hunit⟩
    have hMass : centralMass (h.P j) L (Strip.carrier (L:ℤ) u) ≤ 2*(L:ℝ)+1 := by
      have hRows : central (h.P j) L ⊆ Finset.Icc (0:ℤ) (2*(L:ℤ)) :=
        Finset.filter_subset _ _
      have hCard : (central (h.P j) L).card ≤ 2*L+1 := by
        refine (Finset.card_le_card hRows).trans ?_
        rw [Int.card_Icc]
        omega
      unfold centralMass
      calc
        _ ≤ ∑ i ∈ central (h.P j) L, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi₀ := (Finset.mem_Icc.mp (hRows hi)).1
          simpa only [Int.toNat_of_nonneg hi₀] using hPhase.coeff i.toNat
        _ = ((central (h.P j) L).card:ℝ) := by simp
        _ ≤ _ := by exact_mod_cast hCard
    have hSum : cost j ≤ E := (Finset.single_le_sum (f:=cost)
      (fun i _ => hCost i) (Finset.mem_range.mpr (lt_of_not_ge hj))).trans
        (le_add_of_nonneg_left hC.le)
    have hCostScale : 2*lStar p+1 ≤ E*p^(-c₀) := by
      calc
        _ = cost j * p^(-c₀) := by
          change 2*lStar p+1 = ((2*lStar p+1)*p^c₀)*p^(-c₀)
          rw [mul_assoc,← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero,mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hSum hPower
    have hWide : E*p^(-c₀) ≤ E*(1+(L:ℝ)/kStar p)*p^(-c₀) := by
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWindow (hC.trans_le hCE).le) hPower
      simpa only [mul_one] using H
    exact hMass.trans ((by linarith only [hL] : 2*(L:ℝ)+1 ≤ 2*lStar p+1).trans
      (hCostScale.trans (hWide.trans (le_add_of_nonneg_left zero_le_one))))
end KAM.III
