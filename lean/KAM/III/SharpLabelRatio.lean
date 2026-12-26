import KAM.III.SharpLabelInverse

/-! Comparison of normalization at the carrier and at a cluster coordinate. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {δ : ℝ} {i : ℤ} {a : ℕ}

theorem cluster_stretch (hl : 0 < L) (hq : 0 < Q) (ha : 0 < a)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : Q ≤ 8*L)
    (hi : InBand L δ i) (hb : |(i:ℝ)-(a:ℝ)*Q| ≤ δ*Q) :
    (L:ℝ)^(-r)*(Q:ℝ)^2 ≤ (Q:ℝ)^(2-r)*(a:ℝ)^(-r)*(1+576*δ) := by
  have hQ : (0:ℝ) < Q := by positivity
  have hL : (0:ℝ) < L := by positivity
  have ha' : (0:ℝ) < a := by positivity
  have hv : (Q:ℝ) ≤ 8*L := by exact_mod_cast hs
  have h₁ : (a:ℝ)*Q ≤ (1+9*δ)*L := by
    linarith only [(abs_le.mp hb).1,hi.bounds.2,mul_le_mul_of_nonneg_left hv hd.le]
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by norm_num [r] : 0 ≤ r)
  rw [Real.mul_rpow ha'.le hQ.le,Real.mul_rpow (by positivity) hL.le] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (stretch (by positivity : 0 ≤ 9*δ) (by linarith)) (by positivity))
  rw [Real.rpow_sub hQ,Real.rpow_two,Real.rpow_neg ha'.le,Real.rpow_neg hL.le]
  field_simp
  linarith only [h₃]

theorem normalization {x : ℝ} (hd : 0 < δ) (he : δ ≤ 1/16) (hx : x ≤ δ) :
    (1+576*δ)*(1+32*x) ≤ 1+2000*δ := by
  have ht := mul_le_mul_of_nonneg_left hx hd.le
  have hu := mul_le_mul_of_nonneg_left he hd.le
  linarith

theorem cluster_ticket (hl : 0 < L) (hq : 0 < Q) (ha : 0 < a)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : Q ≤ 8*L) {x : ℝ} (hx : 0 < x) (hx' : x ≤ δ)
    (hi : InBand L δ i) (hb : |(i:ℝ)-(a:ℝ)*Q| ≤ x*Q) {l : ℤ}
    (hc : 4*Real.pi^2 * (chord ω i)⁻¹^2 ≤ (Q:ℝ)^2*higherWeight a l*(1+32*x)) (F : Strip.Seq) :
    ticket ω L F i ≤ (Q:ℝ)^(2-r)*(1+2000*δ)*
      ((a:ℝ)^(-r)*higherWeight a l*‖F i‖) := by
  have hw' : 0 ≤ higherWeight a l := by unfold higherWeight; positivity
  have hu := cluster_stretch hl hq ha hd he hs hi
    (hb.trans (mul_le_mul_of_nonneg_right hx' (by positivity)))
  rw [ticket,flat_norm]
  apply le_trans (b := (L:ℝ)^(-r)*((Q:ℝ)^2*higherWeight a l*(1+32*x))*‖F i‖)
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity)) (norm_nonneg _))
  apply le_trans (b := ((Q:ℝ)^(2-r)*(a:ℝ)^(-r)*(1+576*δ))*
    (higherWeight a l*(1+32*x)*‖F i‖))
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu (by positivity))
  have h := mul_le_mul_of_nonneg_left (normalization hd he hx')
    (by positivity : 0 ≤ (Q:ℝ)^(2-r)*((a:ℝ)^(-r)*higherWeight a l*‖F i‖))
  linarith only [h]

end KAM.III.Sharp
