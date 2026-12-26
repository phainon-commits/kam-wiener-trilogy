import KAM.III.RationalLargeWitness
import KAM.III.RationalRemainderSplit

noncomputable section
namespace KAM.III
open Classical Finset KAM.I.Strip Set

theorem rational_remainder_average {U P D : ℕ} {ell w T R C : ℝ}
    {u v Jd : Seq} {L : ℝ} (i : Fin 8)
    (cls : ℤ → Fin 8) (I : Cells.Arc U) (a : ℝ → ℝ) (z : ℝ) (center : ℤ → ℝ)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U) (hD : 0 < D)
    (hw : 0 ≤ w) (hw' : w ≤ 0.00958) (hC : 1 ≤ C)
    (hD' : (D:ℝ) ≤ C*(P:ℝ)^(0.156:ℝ))
    (hDlo : (P:ℝ)^((paperClassBounds i).2.2+max 0 (alpha-ell))/2 ≤ (D:ℝ))
    (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1) :
    let f ν := rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z
    (∀ ν∈Finset.Ico 1 D, ∀ j∈Cells.nearby P U ν R w, ∀ n∈Cells.cells U,
      f ν j n≠0 → |((rationalLabel ν j):ℝ)-center n| ≤ C*(P:ℝ)^(-(0.189:ℝ))) →
    (∀ ν∈Finset.Ico 1 D, ∀ n j k, f ν j n≠0 → f ν k n≠0 → j=k) →
    (∀ ν∈Finset.Ico 1 D, ∀ b∈Cells.blocks P U,
      ∀ j∈Cells.nearby P U ν R w, ∀ n∈Cells.pairs (Cells.mask P U b cls i) ν,
        ¬rationalShortLag P ell w i ν → ((rationalLabel ν j).den:ℝ) ≤ (P:ℝ)^(w+0.00012) →
        f ν j n≠0 → rationalFinalChoice P U T ell w i ν j) →
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U,
      ‖rationalFinalRemainder (Cells.plan P id cls i (I,b)) a u v Jd P ν L R w T ell i z‖)/(D:ℝ) ≤
        (6+16*C^2)*(P:ℝ)^(-w-0.00012) := by
  let S := Finset.Ico 1 D
  let J ν := Cells.nearby P U ν R w
  let V := Cells.blocks P U
  let N ν b := Cells.pairs (Cells.mask P U b cls i) ν
  let f ν := rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z
  let F ν := ∑ b ∈ V, ‖∑ j ∈ J ν, ∑ n ∈ N ν b, f ν j n‖
  let G ν := ∑ b ∈ V, ‖∑ j ∈ J ν, ∑ n ∈ N ν b,
    if (P:ℝ)^(w+0.00012) < ((rationalLabel ν j).den:ℝ) then f ν j n else 0‖
  let sh := rationalShortLag P ell w i
  dsimp only
  intro hNear hSingle hValid
  have hBound (ν : ℕ) (j n : ℤ) : ‖f ν j n‖ ≤ 1/(U:ℝ) :=
    rational_final_atom_norm I i z j n (Nat.cast_pos.mpr hU) ha hχ
  have hF ν (hν : ν∈S) : F ν ≤ 1 := by
    have H := rational_plan_pointwise_mass ({I} : Finset (Cells.Arc U)) id cls i
      (fun _ _ j n => f ν j n) (P:=P) (ν:=ν) (C:=R) (w:=w) (z:=z) hU
      (by simp) (fun _ _ => hBound ν) (fun I' hI hOut _ j n => by
        have e : I'=I := mem_singleton.mp hI
        subst I'
        by_contra hf
        exact hOut (rational_final_atom_support I i z j n hP hf).1.1)
      (fun _ _ n j _ k _ => hSingle ν hν n j k)
    simpa only [Cells.layout,sum_product,sum_singleton,Cells.plan,F,J,N,V,id_eq] using H
  have hG := rational_large_witness_average cls i center f hP hU hD hw hw' hC hD' hNear hBound hSingle
  have hShort := rational_short_total (w:=w) (ell:=ell) (i:=i) hP F (fun ν hν _ => hF ν hν) hD hDlo
  have hEq (ν : ℕ) (hν : ν∈S) :
      (∑ b∈V, ‖rationalFinalRemainder (Cells.plan P id cls i (I,b)) a u v Jd P ν L R w T ell i z‖) =
      if sh ν then F ν else G ν := by
    by_cases h : sh ν
    · rw [if_pos h]
      exact sum_congr rfl (fun b hb => congrArg norm
        ((rational_final_remainder_split (Cells.plan P id cls i (I,b)) i z (hValid ν hν b hb)).trans (if_pos h)))
    · rw [if_neg h]
      exact sum_congr rfl (fun b hb => congrArg norm
        ((rational_final_remainder_split (Cells.plan P id cls i (I,b)) i z (hValid ν hν b hb)).trans (if_neg h)))
  change (∑ ν∈S, ∑ b∈V, ‖rationalFinalRemainder (Cells.plan P id cls i (I,b)) a u v Jd P ν L R w T ell i z‖)/(D:ℝ) ≤ _
  rw [sum_congr rfl hEq]
  have hh : (∑ ν∈S, if sh ν then F ν else G ν) =
      (∑ ν∈S.filter sh,F ν)+(∑ ν∈S.filter (fun ν => ¬sh ν),G ν) := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    exact sum_congr rfl (fun ν _ => by
      by_cases h : rationalShortLag P ell w i ν <;> simp [sh,h])
  rw [hh,add_div]
  refine (add_le_add hShort ((div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sum_nonneg (fun _ _ => norm_nonneg _)))
    (Nat.cast_nonneg D)).trans hG)).trans ?_
  have h₀ := pow_order hP (show -w-0.00020 ≤ -w-0.00012 by linarith)
  linarith only [h₀]

end KAM.III
