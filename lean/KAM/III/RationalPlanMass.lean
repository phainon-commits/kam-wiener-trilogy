import KAM.III.RationalFinalSupport
import KAM.III.RationalTransportPlan

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip

theorem rational_plan_pointwise_mass {ι : Type*} {P U ν : ℕ}
    (T : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    (f : ι → ℕ → ℤ → ℤ → ℂ) {C w z : ℝ} (hU : 0 < U)
    (hDisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Ioc (I i).left (I i).right) (Ioc (I j).left (I j).right))
    (hBound : ∀ i b j n, ‖f i b j n‖ ≤ 1/(U:ℝ))
    (hArc : ∀ i ∈ T, z/(U:ℝ) ∉ Ioc (I i).left (I i).right → ∀ b j n, f i b j n=0)
    (hSingle : ∀ i b n, ∀ j ∈ Cells.nearby P U ν C w, ∀ k ∈ Cells.nearby P U ν C w,
      f i b j n ≠ 0 → f i b k n ≠ 0 → j=k) :
    (∑ k ∈ Cells.layout P U T, ‖∑ j ∈ Cells.nearby P U ν C w,
      ∑ n ∈ Cells.pairs ((Cells.plan P I cls c) k).members ν, f k.1 k.2 j n‖) ≤ 1 := by
  let J := Cells.nearby P U ν C w
  let N i b := Cells.pairs ((Cells.plan P I cls c) (i,b)).members ν
  let G i b := ‖∑ j ∈ J, ∑ n ∈ N i b, f i b j n‖
  have hPt i b : G i b ≤ ((N i b).card:ℝ)/(U:ℝ) := by
    unfold G
    rw [sum_comm]
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => 1/(U:ℝ)) (fun n _ => ?_)).trans_eq ?_)
    · exact rational_mask_unique_sum J (fun j => f i b j n) _ (by positivity)
        (fun j _ => hBound i b j n) (hSingle i b n)
    · simp only [sum_const,nsmul_eq_mul,mul_one_div]
  rw [Cells.layout,sum_product]
  change (∑ i ∈ T, ∑ b ∈ Cells.blocks P U, G i b) ≤ 1
  refine rational_sum_disjoint_arcs T I (z/U) (fun i => ∑ b ∈ Cells.blocks P U, G i b) zero_le_one
    (fun i _ => ?_) (fun i hi hn => ?_) hDisj
  · refine (sum_le_sum (fun b (_ : b ∈ Cells.blocks P U) => hPt i b)).trans ?_
    rw [← sum_div,div_le_iff₀ (Nat.cast_pos.mpr hU),one_mul]
    exact_mod_cast rational_plan_pairs_total (ν:=ν) I cls c i
  · simp [G,hArc i hi hn]

theorem rational_short_total {D : ℕ} {P ell w : ℝ} {i : Fin 8}
    (hP : 1 ≤ P) (F : ℕ → ℝ)
    (hF : ∀ ν ∈ Finset.Ico 1 D, rationalShortLag P ell w i ν → F ν ≤ 1)
    (hD : 0 < D) (hD' : P^((paperClassBounds i).2.2+max 0 (alpha-ell))/2 ≤ (D:ℝ)) :
    (∑ ν ∈ (Finset.Ico 1 D).filter (rationalShortLag P ell w i), F ν)/(D:ℝ) ≤
      2*P^(-w-0.00020) := by
  let S := (Finset.Ico 1 D).filter (rationalShortLag P ell w i)
  have hS (ν : ℕ) (hν : ν∈S) :
      1 ≤ ν ∧ (ν:ℝ) ≤ P^((paperClassBounds i).2.2+max 0 (alpha-ell)-w-0.00020) :=
    ⟨(mem_Ico.mp (mem_filter.mp hν).1).1,(mem_filter.mp hν).2⟩
  refine le_trans ?_ (rational_short_lag_count hP hD hD' hS)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (sum_le_sum (s:=S) (g:=fun _ => (1:ℝ)) (fun ν hν =>
    hF ν (mem_filter.mp hν).1 (mem_filter.mp hν).2)).trans_eq (by simp)

end KAM.III
