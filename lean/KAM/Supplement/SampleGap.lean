import KAM.Supplement.Sample
import KAM.Supplement.SlopeCorrelation
import KAM.Supplement.VarScoreEnergy

/-! A quantitative gap in the sampled score from a cap at the principal row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open KAM.III.Profile

variable {u : Strip.Seq} {P Q L : ℕ}

theorem sampled_energy (hu : Mem 0 u) (hr : RealSeq u) (hP : 0 < P) (Q L : ℕ)
    (T : Finset ℤ) :
    ∑ j ∈ T, ‖carrier (L:ℤ) u ((Q:ℤ) + j * P)‖^2 ≤ 1 := by
  have he := carrier_parseval hu hr L
  have hin : Function.Injective (fun j : ℤ => (Q:ℤ) + j * P) := by
    intro a b hab
    exact mul_right_cancel₀ (by exact_mod_cast hP.ne' : (P:ℤ) ≠ 0) (add_left_cancel hab)
  have h := he.summable.sum_le_tsum (T.image (fun j : ℤ => (Q:ℤ) + j * P))
    (fun j _ => sq_nonneg _)
  rwa [Finset.sum_image hin.injOn, he.tsum_eq] at h

theorem sampled_summable (hu : Mem 0 u) (hr : RealSeq u) (hP : 0 < P) (Q L : ℕ) :
    Summable (fun j : ℤ => w j * ‖carrier (L:ℤ) u ((Q:ℤ) + j * P)‖) :=
  coeffScore_summable _ (sampled_energy hu hr hP Q L)

lemma head_cap_gap {x : ℝ} (hx : x ^ 2 ≤ 0.505) :
    W * x + 2.75 * Real.sqrt (1 - x^2) < W := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - x^2)
  have hsq := sq_nonneg (x - Real.sqrt (1 - x^2))
  have hsum : x + Real.sqrt (1 - x^2) ≤ 1.415 := by
    nlinarith only [hs,hsq,sq_nonneg (x + Real.sqrt (1 - x^2) - 1.415)]
  have hu : x ≤ 0.711 := by nlinarith only [hx,sq_nonneg (x - 0.711)]
  have hw := peak_interval.1
  linarith only [hsum, hw, mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ W - 2.75)]

theorem sampled_gap (hu : Mem 0 u) (hr : RealSeq u) (hP : 0 < P)
    (hcap : ‖carrier (L:ℤ) u ((Q:ℤ) + P)‖^2 ≤ 0.505) :
    sampleScore P Q L u < W := by
  have h := coeffScore_head (fun j => carrier (L:ℤ) u ((Q:ℤ) + j * P))
    (sampled_energy hu hr hP Q L)
  simp only [one_mul] at h
  exact h.trans_lt (head_cap_gap hcap)

theorem sampled_dichotomy (hu : Mem 0 u) (hr : RealSeq u) (hP : 0 < P) (Q : ℕ)
    (ω : ℝ) (h : (∀ i : ℤ, ‖carrier (L:ℤ) u i‖ < 0.003) ∨
      ‖carrier (L:ℤ) (edgeDifference ω u) L‖ < 0.003) :
    sampleScore P Q L u < W := by
  apply sampled_gap hu hr hP
  rcases h with h|h
  · have b := h ((Q:ℤ) + P)
    nlinarith only [b,norm_nonneg (carrier (L:ℤ) u ((Q:ℤ) + P))]
  · linarith only [carrier_row_edge hu hr ω L ((Q:ℤ) + P),h]

end KAM.Supplement
