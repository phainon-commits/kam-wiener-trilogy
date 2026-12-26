import KAM.III.RationalFineUnique
import KAM.III.RationalFineWindow

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_fine_shared_patch_unique {u v : Seq} {P U C G W X lo hi x a w M g : ℝ} {ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (hP : 1 ≤ P) (hU : 0 < U) (hν : 0 < ν)
    (hW : 0 < W) (hDom : 16*C^2*P^(0.0484:ℝ) ≤ W)
    (hG : 0 < G) (hScale : P^(-a+w)/G ≤ U*W/(4*C*P))
    (ha : a ≤ 0.01458) (hw : w ≤ 0.00958) (hLate : 2*G < P^(0.00059:ℝ))
    (hM : 0 ≤ M) (hLarge : 2+M ≤ P^(0.007:ℝ)) (hg : 0.091 ≤ g)
    (hWidth : hi-lo ≤ P^(-g))
    {j k : ℤ} {l r : ℝ}
    (hj : rationalShift P U ν j∈Icc l r) (hk : rationalShift P U ν k∈Icc l r)
    (hDj : ((rationalLabel ν j).den:ℝ) ≤ P^(w+0.00012))
    (hDk : ((rationalLabel ν k).den:ℝ) ≤ P^(w+0.00012))
    (hx : x∈Icc lo hi)
    (hArc : (∀ t ∈ Icc l r, W/C ≤ Flow.liftJet v 2 (x/U+t)) ∨
      (∀ t ∈ Icc l r, Flow.liftJet v 2 (x/U+t) ≤ -(W/C)))
    (hHit : ∀ j' ∈ ({j,k}:Finset ℤ),
      let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) X (rationalShift P U ν j')
      (∀ z∈Icc lo hi, |D 1 z| ≤ M*P^(0.059:ℝ)) ∧
      ∃ z∈Icc lo hi, |D 0 z| ≤ 2*P^(-(0.27:ℝ))) :
    j=k := by
  classical
  have hSmall (i : ℤ) (hi : i∈({j,k}:Finset ℤ)) :
      |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
        U ν ((ν:ℝ)/U) X (x/U) (rationalShift P U ν i)| ≤ P^(-(0.025:ℝ)) := by
    let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) X (rationalShift P U ν i)
    obtain ⟨hD,z,hz,hzD⟩ := hHit i hi
    have H := rational_patch_spread hP hM hg hWidth
      (fun y => fastSlopeJet_hasDeriv hU.ne' J.dA J.dψ (ν:=(ν:ℝ)) (τ:=(ν:ℝ)/U)
        (X:=X) (s:=rationalShift P U ν i) 0 y) hD hz hx hzD
    rw [fastSlopeJet_zero] at H
    refine H.trans ((mul_le_mul_of_nonneg_right hLarge (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add (zero_lt_one.trans_le hP)]
    norm_num
  exact rational_fine_patch_unique J hP hU hν hW hDom hG hScale ha hw hLate
    hj hk hDj hDk hArc (hSmall j (by simp)) (hSmall k (by simp))

end KAM.III
