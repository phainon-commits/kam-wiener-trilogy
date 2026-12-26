import KAM.III.RationalJetDifference

noncomputable section
namespace KAM.III
open FastExpr

def normalizedSlowJet (A ψ : ℕ → ℝ → ℝ) (U X s : ℝ) (k : ℕ) (z : ℝ) :=
  A k (X+ψ 0 (z/U+s))/U^k

def normalizedFastJet (ψ : ℕ → ℝ → ℝ) (U s : ℝ) (k : ℕ) (z : ℝ) :=
  ψ (k+1) (z/U+s)/U^k

theorem normalizedSlowJet_hasDeriv {A ψ : ℕ → ℝ → ℝ} {U X s : ℝ} (hU : U ≠ 0)
    (hA : ∀ k x, HasDerivAt (A k) (A (k+1) x) x)
    (hψ : ∀ k x, HasDerivAt (ψ k) (ψ (k+1) x) x) (k : ℕ) (z : ℝ) :
    HasDerivAt (normalizedSlowJet A ψ U X s k)
      (normalizedSlowJet A ψ U X s (k+1) z*normalizedFastJet ψ U s 0 z) z := by
  have hu := ((hasDerivAt_id z).div_const U).add_const s
  have hv := ((hψ 0 (z/U+s)).comp z hu).const_add X
  have H := ((hA k (X+ψ 0 (z/U+s))).comp z hv).div_const (U^k)
  have he : normalizedSlowJet A ψ U X s (k+1) z*normalizedFastJet ψ U s 0 z =
      (A (k+1) (X+ψ 0 (z/U+s))*(ψ 1 (z/U+s)*(1/U)))/U^k := by
    simp only [normalizedSlowJet,normalizedFastJet,pow_zero,div_one,pow_succ]
    field_simp [hU]
  rw [he]
  exact H
theorem normalizedFastJet_hasDeriv {ψ : ℕ → ℝ → ℝ} {U s : ℝ} (hU : U ≠ 0)
    (hψ : ∀ k x, HasDerivAt (ψ k) (ψ (k+1) x) x) (k : ℕ) (z : ℝ) :
    HasDerivAt (normalizedFastJet ψ U s k) (normalizedFastJet ψ U s (k+1) z) z := by
  have hu := ((hasDerivAt_id z).div_const U).add_const s
  have H := ((hψ (k+1) (z/U+s)).comp z hu).div_const (U^k)
  have he : normalizedFastJet ψ U s (k+1) z =
      (ψ (k+2) (z/U+s)*(1/U))/U^k := by
    simp only [normalizedFastJet,pow_succ]
    field_simp [hU]
  rw [he]
  exact H
def fastSlopeJet (A ψ : ℕ → ℝ → ℝ) (U ν τ X s : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (U/ν)*((derivativeProduct k).eval
      (fun n => normalizedSlowJet A ψ U (X+τ) s n z) (fun n => normalizedFastJet ψ U s n z) -
    (derivativeProduct k).eval
      (fun n => normalizedSlowJet A ψ U X 0 n z) (fun n => normalizedFastJet ψ U 0 n z))

theorem fastSlopeJet_zero (A ψ : ℕ → ℝ → ℝ) (U ν τ X s z : ℝ) :
    fastSlopeJet A ψ U ν τ X s 0 z = fastSlope (A 0) (ψ 0) (ψ 1) U ν τ X (z/U) s := by
  simp [fastSlopeJet,fastSlope,derivativeProduct,eval,normalizedSlowJet,normalizedFastJet]

theorem fastSlopeJet_hasDeriv {A ψ : ℕ → ℝ → ℝ} {U ν τ X s : ℝ} (hU : U ≠ 0)
    (hA : ∀ k x, HasDerivAt (A k) (A (k+1) x) x)
    (hψ : ∀ k x, HasDerivAt (ψ k) (ψ (k+1) x) x) (k : ℕ) (z : ℝ) :
    HasDerivAt (fastSlopeJet A ψ U ν τ X s k) (fastSlopeJet A ψ U ν τ X s (k+1) z) z := by
  have auxiliary (Y t : ℝ) :=
    (derivativeProduct k).eval_hasDerivAt
      (fun n _ => normalizedSlowJet_hasDeriv (X := Y) (s := t) hU hA hψ n z)
      (fun n _ => normalizedFastJet_hasDeriv (s := t) hU hψ n z)
  exact ((auxiliary (X+τ) s).sub (auxiliary X 0)).const_mul (U/ν)

end KAM.III
