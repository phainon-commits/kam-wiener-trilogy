import KAM.Supplement.Sample
import KAM.III.PairLoudClip
import KAM.III.ProfileTransitionTransfer

/-! Score comparison from coefficient errors and from the mass of the
background rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile

theorem band_sample_row_unit {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (L : ℕ) (i : ℤ) : ‖carrier (L:ℤ) u i‖ ≤ 1 := by
  have hc := mem_carrier hu le_rfl (L:ℤ)
  have h := coeff_bound (fun x => ((carrier_axis hu hr le_rfl L).2 x).le) i
  simpa only [unitCoeff,← wave_conjugate,← hc.fourier le_rfl i] using h

theorem band_sample_summable {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u) (P Q L : ℕ) :
    Summable (fun j : ℤ => w j*‖carrier (L:ℤ) u ((Q:ℤ)+j*(P:ℤ))‖) := by
  refine weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg _) (norm_nonneg _)) ?_
  intro j
  exact mul_le_of_le_one_right (weight_nonneg j) (band_sample_row_unit hu hr L _)

theorem band_sample_perturb {u v : Strip.Seq} (hu : Mem 0 u) (hv : Mem 0 v)
    (hur : RealSeq u) (hvr : RealSeq v) (P Q L : ℕ) :
    sampleScore P Q L u ≤ sampleScore P Q L v + Profile.mass*(2*Real.pi*L*size 0 (u-v)) := by
  let E : ℝ := 2*Real.pi*L*size 0 (u-v)
  let a j := w j*‖carrier (L:ℤ) u ((Q:ℤ)+j*(P:ℤ))‖
  let b j := w j*‖carrier (L:ℤ) v ((Q:ℤ)+j*(P:ℤ))‖
  have ha : Summable a := band_sample_summable hu hur P Q L
  have hb : Summable b := band_sample_summable hv hvr P Q L
  have he (j : ℤ) : a j ≤ b j + w j*E := by
    have h := KAM.III.History.Loud.carrier_row_distance hu hv hur hvr L ((Q:ℤ)+j*(P:ℤ))
    have h' : ‖carrier (L:ℤ) u ((Q:ℤ)+j*(P:ℤ))‖ ≤
        ‖carrier (L:ℤ) v ((Q:ℤ)+j*(P:ℤ))‖+E := by linarith only [(le_abs_self _).trans h]
    simpa only [a,b,mul_add] using mul_le_mul_of_nonneg_left h' (weight_nonneg j)
  have h := ha.tsum_le_tsum he (hb.add (weight_summable.mul_right E))
  rw [hb.tsum_add (weight_summable.mul_right E),tsum_mul_right] at h
  exact h

theorem band_transfer_head (p : Phase) (a f : ℤ → ℂ) (I J V : Finset ℤ)
    (hs : ∀ l ∈ I, ∀ n ∈ J, l-n ∈ V) {Z δ E : ℝ}
    (hZ : 0 ≤ Z) (hBp : ∀ b : ℤ, B b p ≤ Z) (ha : ∑ j ∈ V, ‖a j‖ ≤ 1+δ)
    (hE : ∀ l ∈ I, ‖f l-(∑ n ∈ J, unitCoeff (phaseExp p) n*a (l-n))‖ ≤ E)
    (hE0 : 0 ≤ E) : (∑ l ∈ I, w l*‖f l‖) ≤ (1+δ)*Z+Profile.mass*E := by
  let c l := ∑ n ∈ J, unitCoeff (phaseExp p) n*a (l-n)
  have hr (l : ℤ) (hl : l ∈ I) : w l*‖f l‖ ≤ w l*‖c l‖+w l*E := by
    rw [← mul_add]
    have hh := norm_add_le (c l) (f l-c l)
    rw [add_comm (c l),sub_add_cancel] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl (hE l hl))) (weight_nonneg l)
  have hSum := Finset.sum_le_sum hr
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hSum
  refine hSum.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right
    (weight_summable.sum_le_tsum I (fun j _ => weight_nonneg j)) hE0))
  refine (band_convolution p a I J V hs).trans ?_
  calc
    _ ≤ ∑ j ∈ V, ‖a j‖*Z := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hBp j) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hZ

end KAM.Supplement
