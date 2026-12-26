import KAM.I.FormalMarkedWeights

namespace KAM.I.Coeff.Laurent

noncomputable def finiteReciprocalBudget (n : ℕ) (B : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (n+1), (2^(2*n)*(1+B))^p

theorem finiteReciprocalBudget_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ finiteReciprocalBudget n B := by
  unfold finiteReciprocalBudget
  exact Finset.sum_nonneg (fun _ _ => by positivity)

noncomputable def forwardSymbol (z : ℂˣ) (j : ℤ) : ℂ :=
  if j=0 then 0 else (((z^j : ℂˣ) : ℂ)-1)⁻¹

noncomputable def backwardSymbol (z : ℂˣ) (j : ℤ) : ℂ :=
  if j=0 then 0 else (1-((z^(-j) : ℂˣ) : ℂ))⁻¹

theorem offZero_forward (z : ℂˣ) :
    offZeroInverse (fun j : ℤ => embedScalar n ((((z^j : ℂˣ) : ℂ)-1)⁻¹)) =
      multiplier (fun j => embedScalar n (forwardSymbol z j)) := by
  unfold offZeroInverse forwardSymbol
  congr 1
  funext j
  split_ifs <;> simp only [map_zero]

theorem offZero_backward (z : ℂˣ) :
    offZeroInverse (fun j : ℤ => embedScalar n ((1-((z^(-j) : ℂˣ) : ℂ))⁻¹)) =
      multiplier (fun j => embedScalar n (backwardSymbol z j)) := by
  unfold offZeroInverse backwardSymbol
  congr 1
  funext j
  split_ifs <;> simp only [map_zero]

theorem body_product_shift (z : ℂˣ) {h : Modes (Jet ℂ n)} (hb : body n h=1) :
    body n (h*(scalarCharacter z n).shift h)=1 := by
  rw [map_mul,scalarMap_shift,hb,Character.shift_one,mul_one]

theorem body_inverse_shift (z : ℂˣ) {h AI : Modes (Jet ℂ n)} (hb : body n h=1)
    (hI : (h*(scalarCharacter z n).shift h)*AI=1) : body n AI=1 := by
  have hp := congrArg (body n) hI
  simpa only [map_mul,body_product_shift z hb,one_mul,map_one] using hp

theorem mean_inverse_as_modes (AI : Modes (Jet ℂ n)) (mAI : Jet ℂ n)
    (hb : body n AI=1) (hm : mAI*mean AI=1) :
    let M := algebraMap (Jet ℂ n) (Modes (Jet ℂ n))
    body n (M (mean AI))=1 ∧ M (mean AI)*M mAI=1 := by
  have hbody : bodyScalar n (mean AI)=1 := by
    rw [body_mean,hb,mean_one_value]
  constructor
  · rw [scalar_single,scalarMap_single,hbody]
    exact (scalar_single (1 : ℂ)).symm.trans (map_one _)
  · rw [← map_mul,mul_comm,hm,map_one]

/-- Bounds the concrete marked response for any weighted old jet. Neither
reciprocal is assumed to have a pre-existing quantitative bound. -/
theorem markedSolution_weight
    (z : ℂˣ) (hz : ‖(z : ℂ)‖=1) (k : Fin n → ℤ) (m : ℤ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h g AI : Modes (Jet ℂ n)) (mAI : Jet ℂ n)
    (H G D E : ℝ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : HasMomentum k h) (hgs : HasOffset k m g) (hb : body n h=1)
    (hHf : WeightedRows w H h) (hGf : WeightedRows w G g)
    (hI : (h*(scalarCharacter z n).shift h)*AI=1) (hm : mAI*mean AI=1)
    (hDM : ∀ S : Mask n, ‖backwardSymbol z (m+S.momentum k)‖ ≤ D)
    (hEP : ∀ S : Mask n, ‖forwardSymbol z (m+S.momentum k)‖ ≤ E) :
    let A := finiteReciprocalBudget n (2^(2*n)*H*H)
    let C := finiteReciprocalBudget n A
    WeightedRows w (markedBudgetConstant n H A C*G*D*E)
      (markedSolution AI mAI
        (fun j : ℤ => embedScalar n ((((z^j : ℂˣ) : ℂ)-1)⁻¹))
        (fun j : ℤ => embedScalar n ((1-((z^(-j) : ℂˣ) : ℂ))⁻¹)) h g) := by
  let A := finiteReciprocalBudget n (2^(2*n)*H*H)
  let C := finiteReciprocalBudget n A
  have hB : (0 : ℝ) ≤ 2^(2*n)*H*H := by positivity
  have hA : 0 ≤ A := finiteReciprocalBudget_nonneg n hB
  have hC : 0 ≤ C := finiteReciprocalBudget_nonneg n hA
  have hAB := hs.mul (hs.shift z)
  have hAs := hAB.inv_of_body_one (body_product_shift z hb) hI
  have hAb : WeightedRows w A AI :=
    (hHf.mul hs hw hH hH (hHf.shift hs z hz)).reciprocal hAB hw hB
      (body_product_shift z hb) hI
  obtain ⟨hbodyMean,hprodMean⟩ := mean_inverse_as_modes AI mAI (body_inverse_shift z hb hI) hm
  have hCs := hAs.mean_mode.inv_of_body_one hbodyMean hprodMean
  have hCb : WeightedRows w C (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) mAI) :=
    hAb.mean_mode.reciprocal hAs.mean_mode hw hA hbodyMean hprodMean
  unfold markedSolution
  rw [offZero_forward,offZero_backward]
  exact markedWeightedVector k m w hw h g AI mAI H A C G D E hH hA hC hG hD hE
    hs hAs hCs hgs hHf hAb hCb hGf _ _ hDM hEP

end KAM.I.Coeff.Laurent
