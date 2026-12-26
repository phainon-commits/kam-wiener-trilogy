import KAM.I.NewtonReal
import KAM.III.SignedAverage
import KAM.III.SignedSlab

noncomputable section
namespace KAM.III
open Finset KAM.I KAM.I.Strip
open scoped ComplexConjugate

theorem signedWave_sub (x y : ℝ) : signedWave (x-y)=signedWave x*conj (signedWave y) := by
  rw [sub_eq_add_neg,signedWave_add]
  congr 1
  change wave 1 ((-y:ℝ):ℂ)=conj (wave 1 (y:ℂ))
  have h : wave 1 ((-y:ℝ):ℂ)=wave (-1) (y:ℂ) := by
    rw [wave,wave,Complex.ofReal_neg]
    congr 1
    have hm : mode (-1) = -mode 1 := by unfold mode; push_cast; ring
    rw [hm,neg_mul,mul_neg]
  exact h.trans (wave_flip 1 (Complex.conj_ofReal y))
def weightedCell (s : Finset ℤ) (a f : ℤ → ℝ) (n : ℤ) : ℂ :=
  if n ∈ s then (a n:ℂ)*signedWave (f n) else 0

theorem weightedCell_correlation (s : Finset ℤ) (a f : ℤ → ℝ) (d : ℤ) :
    cellCorrelation (weightedCell s a f) s d =
      ∑ i ∈ s.filter (fun i => i+d ∈ s), ((a (i+d)*a i:ℝ):ℂ)*signedWave (f (i+d)-f i) := by
  classical
  rw [cellCorrelation,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hd : i+d ∈ s
  · rw [if_pos hd,weightedCell,if_pos hd,weightedCell,if_pos hi,map_mul,Complex.conj_ofReal,signedWave_sub]
    push_cast
    ring
  · rw [if_neg hd,weightedCell,if_neg hd,zero_mul]

theorem weightedCell_remove_increment (s : Finset ℤ) (a f e : ℤ → ℝ) (d : ℤ)
    {E : ℝ} (ha : ∀ i ∈ s, |a i| ≤ 1)
    (he : ∀ i ∈ s, i+d ∈ s → |e (i+d)-e i| ≤ E) :
    ‖cellCorrelation (weightedCell s a (fun i => f i+e i)) s d -
      cellCorrelation (weightedCell s a f) s d‖ ≤
      ((s.filter fun i => i+d ∈ s).card:ℝ)*KAM.II.Packet.unitSlope*E := by
  rw [weightedCell_correlation,weightedCell_correlation,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hstep (i : ℤ) (hi : i ∈ s.filter (fun i => i+d ∈ s)) :
      ‖((a (i+d)*a i:ℝ):ℂ)*signedWave (f (i+d)+e (i+d)-(f i+e i))-
        ((a (i+d)*a i:ℝ):ℂ)*signedWave (f (i+d)-f i)‖ ≤ KAM.II.Packet.unitSlope*E := by
    have h := mem_filter.mp hi
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have H := Positive.waveR_lipschitz (f (i+d)-f i) (f (i+d)+e (i+d)-(f i+e i))
    change ‖signedWave (f (i+d)+e (i+d)-(f i+e i))-signedWave (f (i+d)-f i)‖ ≤ _ at H
    rw [show f (i+d)+e (i+d)-(f i+e i)-(f (i+d)-f i)=e (i+d)-e i by ring] at H
    have hS : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    have hAmp : |a (i+d)| *|a i| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (ha (i+d) h.2) (ha i h.1) (abs_nonneg _) (by norm_num)
    exact (mul_le_of_le_one_left (norm_nonneg _) hAmp).trans
      (H.trans (mul_le_mul_of_nonneg_left (he i h.1 h.2) hS))
  exact (sum_le_sum hstep).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

end KAM.III
