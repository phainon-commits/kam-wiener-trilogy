import KAM.III.SharpStageRates
import KAM.III.SharpDamp
import KAM.I.StripLoss

/-! Removing every output above the last observed harmonic at once. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {I : ℕ}

def spareFactor := rate r (1/1024)*ceiling

theorem spareFactor_pos : 0 < spareFactor := by
  have hr : 0 < r := by norm_num [r]
  exact mul_pos (by unfold rate; positivity) ceiling_pos

theorem scaled_rate (hl : 0 < L) : rate r (tiny L) = rate r (1/1024)*(L:ℝ)^r := by
  rw [tiny,rate,rate,Real.div_rpow (by norm_num) (by positivity)]
  have hr : 0 < r := by norm_num [r]
  field_simp

theorem spare_loss (hl : 0 < L) (hi : 0 < I) (i : ℤ) (ht : (I:ℝ) ≤ |(i:ℝ)|)
    (hm : mass (wide L) F i ≤ ceiling) :
    mass (2*tiny L) F i ≤ spareFactor*(L:ℝ)^r*(I:ℝ)^(-r) := by
  have hσ : 0 < tiny L := by unfold tiny; positivity
  have hz : tiny L + 2*tiny L ≤ wide L := by
    unfold tiny wide
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hr : 0 ≤ r := by norm_num [r]
  have hc : 0 ≤ rate r (1/1024) := by unfold rate; positivity
  have hu := (Real.rpow_le_rpow (by positivity) ht hr).trans (power_loss hr hσ i)
  rw [scaled_rate hl] at hu
  rw [Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right hu (mass_nonneg (2*tiny L) F i)).trans
  rw [mul_assoc,mass,← mul_assoc (weight _ _),← weight_split]
  have hw' := (mul_le_mul_of_nonneg_right (weight_mono hz i) (norm_nonneg (F i))).trans hm
  exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans_eq (by unfold spareFactor; ring)

def tailCharge := peakFactor*decayFactor*spareFactor*2^r

theorem tailCharge_pos : 0 < tailCharge :=
  mul_pos (mul_pos (mul_pos peakFactor_pos decayFactor_pos) spareFactor_pos) (by positivity)

theorem big_rows (hp : 0 < P) (hl : 0 < L)
    (hm : PrefixMajorant ω L M r) (hm' : M^2 ≤ peakFactor*(Q:ℝ)^2)
    (hb : ∀ i, mass (wide L) F i ≤ ceiling)
    (s : Finset ℤ) (hs : ∀ i ∈ s, (stop P:ℝ) ≤ |(i:ℝ)|) :
    (L:ℝ)^(-r)*∑ i ∈ s, ‖flat ω F i‖ ≤ tailCharge*unitScale P Q*decay P := by
  have hc := spareFactor_pos
  have hd := decayFactor_pos
  have he := peakFactor_pos
  have ha := damped_mass hl hm s (by positivity)
    (fun i hi => spare_loss hl (stop_pos hp) i (hs i hi) (hb i))
  apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
  have hu := mul_le_mul_of_nonneg_right hm' hd.le
  have hv := mul_le_mul_of_nonneg_left (stop_decay hp)
    (by positivity : 0 ≤ spareFactor*(L:ℝ)^r)
  have hd' := decay_pos hp
  have hh := mul_le_mul hu hv (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (L:ℝ)^(-r))).trans_eq
  rw [Real.rpow_neg (Nat.cast_nonneg L)]
  unfold tailCharge unitScale
  field_simp

end KAM.III.Sharp
