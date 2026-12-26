import KAM.III.ProfileCertificateEnergy
import KAM.III.ProfileCertificateSignedGraph

/-! The anchored signed reference maximizes the weighted quadratic form. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip
open scoped ComplexConjugate

def signedWeight (j : ℤ) : ℝ := if j ≤ 0 then w j else -w j

def anchoredSeq (u : ℤ → ℂ) : Seq := fun j => (signedWeight j:ℂ)*u j

def referenceSeq : Seq := anchoredSeq (fun _ => 1)

theorem signedWeight_abs (j : ℤ) : |signedWeight j| = w j := by
  unfold signedWeight
  split_ifs <;> simp only [abs_neg,abs_of_nonneg (weight_nonneg j)]

theorem anchoredSeq_norm {u : ℤ → ℂ} (hu : ∀ j, ‖u j‖ = 1) (j : ℤ) :
    ‖anchoredSeq u j‖ = w j := by
  rw [anchoredSeq,norm_mul,Complex.norm_real,Real.norm_eq_abs,signedWeight_abs,hu,mul_one]

def pairValue (u : Seq) (v : ℤ × ℤ) : ℝ :=
  (p (v.1-v.2).natAbs:ℝ)*(u v.1*conj (u v.2)).re

theorem pairValue_symm (u : Seq) (j k : ℤ) : pairValue u (j,k) = pairValue u (k,j) := by
  have h : (j-k).natAbs = (k-j).natAbs := by
    rw [show j-k = -(k-j) by ring,Int.natAbs_neg]
  simp only [pairValue,h,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem signed_edge_eq {j k : ℤ} (h : j < k) :
    actualEdge j k = (p (j-k).natAbs:ℝ)*signedWeight j*signedWeight k := by
  have he : (j-k).natAbs = (k-j).natAbs := by rw [show j-k = -(k-j) by ring,Int.natAbs_neg]
  rw [he]
  unfold actualEdge signedWeight
  by_cases hj : j ≤ 0 <;> by_cases hk : k ≤ 0
  · rw [if_neg (by omega),if_pos hj,if_pos hk]
  · rw [if_pos ⟨hj,by omega⟩,if_pos hj,if_neg hk]
    ring
  · omega
  · rw [if_neg (by omega),if_neg hj,if_neg hk]
    ring

theorem norm_pair_formula {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    ‖z-y‖^2 = 2-2*(z*conj y).re := by
  have hz' : z.re^2+z.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz,Complex.normSq_apply] at h
    nlinarith only [h]
  have hy' : y.re^2+y.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq y
    rw [hy,Complex.normSq_apply] at h
    nlinarith only [h]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [hz',hy']

theorem pair_difference_eq (u : ℤ → ℂ) (hu : ∀ j, ‖u j‖ = 1) (j k : ℤ) :
    2*(pairValue referenceSeq (j,k)-pairValue (anchoredSeq u) (j,k)) =
      (p (j-k).natAbs:ℝ)*signedWeight j*signedWeight k*‖u j-u k‖^2 := by
  unfold pairValue referenceSeq anchoredSeq
  rw [norm_pair_formula (hu j) (hu k)]
  simp only [map_mul,Complex.conj_ofReal,mul_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem full_edge_pair_eq (u : ℤ → ℂ) (hu : ∀ j, ‖u j‖ = 1) (j k : ℤ) :
    2*(pairValue referenceSeq (j,k)-pairValue (anchoredSeq u) (j,k)) =
      fullEdge u (j,k)+fullEdge u (k,j) := by
  rcases lt_trichotomy j k with hjk|rfl|hkj
  · rw [pair_difference_eq u hu]
    unfold fullEdge
    rw [if_neg (show ¬ legalEdge (k,j) from fun h => (not_lt_of_ge hjk.le) h.1),add_zero]
    by_cases h : legalEdge (j,k)
    · rw [if_pos h,signed_edge_eq hjk]
    · rw [if_neg h]
      have hp : 13 ≤ (j-k).natAbs := by unfold legalEdge at h; dsimp at h; omega
      rw [p_outside hp]
      push_cast
      ring
  · rw [pair_difference_eq u hu]
    norm_num [fullEdge,legalEdge]
  · rw [pairValue_symm referenceSeq,pairValue_symm (anchoredSeq u),add_comm]
    rw [pair_difference_eq u hu]
    unfold fullEdge
    rw [if_neg (show ¬ legalEdge (j,k) from fun h => (not_lt_of_ge hkj.le) h.1),add_zero]
    by_cases h : legalEdge (k,j)
    · rw [if_pos h,signed_edge_eq hkj]
    · rw [if_neg h]
      have hp : 13 ≤ (k-j).natAbs := by unfold legalEdge at h; dsimp at h; omega
      rw [p_outside hp]
      push_cast
      ring

theorem anchored_weighted_max (u : ℤ → ℂ) (h₀ : u 0 = 1) (h₁ : u 1 = 1)
    (hu : ∀ j, ‖u j‖ = 1) : weightedEnergy (anchoredSeq u) ≤ weightedEnergy referenceSeq := by
  have hE := anchored_signed_graph u h₀ h₁ (fun j => (hu j).le)
  have hs := full_edges_summable u (fun j => (hu j).le)
  have hr : HasSum (pairValue referenceSeq) (weightedEnergy referenceSeq) :=
    weighted_pair_sum (fun j => (anchoredSeq_norm (u:=fun _ => 1) (fun _ => norm_one) j).le)
  have hu' : HasSum (pairValue (anchoredSeq u)) (weightedEnergy (anchoredSeq u)) :=
    weighted_pair_sum (fun j => (anchoredSeq_norm hu j).le)
  have hh := (hr.sub hu').mul_left 2
  have hh' (v : ℤ × ℤ) : 2*(pairValue referenceSeq v-pairValue (anchoredSeq u) v) =
      fullEdge u v+fullEdge u v.swap := full_edge_pair_eq u hu v.1 v.2
  simp_rw [hh'] at hh
  have he := (Equiv.prodComm ℤ ℤ).tsum_eq (fullEdge u)
  change (∑' v : ℤ × ℤ, fullEdge u v.swap) = ∑' v, fullEdge u v at he
  have he' := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs
  change Summable (fun v : ℤ × ℤ => fullEdge u v.swap) at he'
  have h := hh.tsum_eq
  rw [Summable.tsum_add hs he',he] at h
  linarith only [h,hE]

end KAM.III.Profile.Certificate


