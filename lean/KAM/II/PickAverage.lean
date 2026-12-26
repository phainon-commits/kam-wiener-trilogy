import KAM.II.PickCounts
import KAM.II.TransferCore

/-! Averaging over admissible carriers only. The gcd gain comes
from the exact integer count, without an independence assumption. -/
noncomputable section
namespace KAM.II.Pick
open I I.Strip Transfer

variable {k g P L : ℕ} {F : ℕ → Strip.Seq} {D R : ℝ}

theorem rows_le (P k L : ℕ) (hf : Mem 0 (F L)) :
    (∑ i ∈ rows P k, pick P L (F L) i) ≤ projectedMass P L (F L) := by
  let S := (rows P k).image (fun i : ℕ => (i:ℤ))
  have he : ∑ i ∈ S, pick P L (F L) i = ∑ i ∈ rows P k, pick P L (F L) i :=
    Finset.sum_image (by intro i _ j _ h; exact Int.ofNat_inj.mp h)
  rw [← he]
  exact (pick_mem P L hf).sum_le_tsum S (fun i _ => pick_nn ..)

theorem average (hp : 0 < P) (hpk : P ≤ k) (hg : 0 < g) (hgp : g ≤ P)
    (hf : ∀ L ∈ carriers g k, Mem 0 (F L)) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (h : ∀ i : ℕ, 2*k ≤ i → i ≤ 3*k → P ∣ i →
      R ≤ D * ∑ L ∈ carriers g k, pick P L (F L) i) :
    ∃ L : ℕ, k ≤ L ∧ L ≤ 4*k ∧ g ∣ L ∧
      (g:ℝ)/P * R ≤ 10*D * projectedMass P L (F L) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (hp.trans_le hpk)
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image (carriers g k)
    (fun j => projectedMass P j (F j)) (carrier_exists hg (hgp.trans hpk))
  obtain ⟨hl,hu,hh⟩ := mem_carriers.mp hL
  have he : ((rows P k).card:ℝ)*R ≤ D * ((carriers g k).card:ℝ)*projectedMass P L (F L) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply (Finset.sum_le_sum (s := rows P k) (fun i hi => by
      obtain ⟨hi₁,hi₂,hi₃⟩ := mem_rows hp hi
      exact h i hi₁ hi₂ hi₃)).trans
    rw [← Finset.mul_sum,Finset.sum_comm,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
      (rows_le P k j (hf j hj)).trans (hmax j hj)) hd
  have ha : (k:ℝ) ≤ 2*((rows P k).card:ℝ)*P := by exact_mod_cast many hp hpk
  have hb : ((carriers g k).card:ℝ)*g ≤ 5*k := by exact_mod_cast few hg (hgp.trans hpk)
  have hn := proj_nn P L (F L)
  refine ⟨L,hl,hu,hh,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (g:ℝ)*R by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(P:ℝ)*g by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(P:ℝ)*D*projectedMass P L (F L) by positivity)]

end KAM.II.Pick
