import KAM.III.ProfileDual
import KAM.III.SharpFold
import KAM.II.ColumnCarrier

/-! The folded a=1 band has variational score at most K. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile MeasureTheory

theorem score_le {g : ℝ → ℂ} (h : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (b : Finset ℤ) :
    ∑ k ∈ b, w k*‖unitCoeff g k‖ ≤ Profile.K := by
  have he : ∀ᵐ x ∂MeasureTheory.volume, ‖g x‖ ≤ 1 := Filter.Eventually.of_forall hg
  have ht : weightedScore g ≤ Profile.K :=
    le_csSup weightedScore_bdd ⟨g,⟨h,he⟩,rfl⟩
  have hu (k : ℤ) : 0 ≤ w k*‖unitCoeff g k‖ :=
    mul_nonneg (weight_nonneg _) (norm_nonneg _)
  have hv := weight_summable.of_nonneg_of_le hu (fun k =>
    mul_le_of_le_one_right (weight_nonneg _) (coeff_bound_ae he _))
  exact (hv.sum_le_tsum b (fun k _ => hu k)).trans ht

theorem carrier_K (hu : Mem ρ u) (hr : RealSeq u) (hρ : 0 ≤ ρ) (hp : 0 < P)
    (L Q : ℕ) (b : Finset ℤ) :
    ∑ k ∈ b, w k*‖carrier (L:ℤ) u ((Q:ℤ)+k*(P:ℤ))‖ ≤ Profile.K := by
  obtain ⟨hf,hg⟩ := carrier_axis hu hr hρ L
  obtain ⟨g,hm,hb,he⟩ := cluster_fold hp (hf.continuous_eval le_rfl).measurable
    (fun x => (hg x).le) Q
  have he' (k : ℤ) : unitCoeff g k = carrier (L:ℤ) u ((Q:ℤ)+k*(P:ℤ)) := by
    rw [he]
    have hh := hf.fourier le_rfl ((Q:ℤ)+k*(P:ℤ))
    simp_rw [wave_conjugate] at hh
    exact hh
  have hh := score_le hm hb b
  simp_rw [he'] at hh
  exact hh

end KAM.III.Sharp
