import KAM.Supplement.LargeSecond

/-! Quantitative relative errors in the two derivative tests. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


def slopeLoss (e : Bool) (P : ℕ) (a c : ℝ) : ℝ :=
  if e then rad P * c else (P:ℝ)^(0.491:ℝ) * a

structure SlopeReady (ω : ℝ) (P N : ℕ) (G : X) (e : Bool) (a : ℝ) : Prop where
  mass : a = if e then jetC ω G N else jetB ω G N
  floor : (P:ℝ)^(if e then (-1.232:ℝ) else (-0.654:ℝ)) ≤ 4*a
  delta : slopeLoss e P (jetA ω G N) (jetC ω G N) ≤ (P:ℝ)^(-0.002:ℝ)*a
  tail : dropped e ω G N (retainSlope P e) ≤ 8*(P:ℝ)^(-0.002:ℝ)*a

lemma flat_ready (h : SlopeWindow ω P Q N) (hg : ‖G‖ ≤ rad P)
    (ha : (P:ℝ)^(-1.147:ℝ) ≤ jetA ω G N)
    (hb : (P:ℝ)^(0.493:ℝ) * jetA ω G N ≤ jetB ω G N) :
    SlopeReady ω P N G false (jetB ω G N) := by
  have hp := zero_lt_one.trans_le h.large
  have hf : (P:ℝ)^(-0.654:ℝ) ≤ jetB ω G N := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ (P:ℝ)^(0.493:ℝ) by positivity)
    rw [← Real.rpow_add hp, show (0.493:ℝ) + -1.147 = -0.654 by norm_num] at hh
    exact hh.trans hb
  refine ⟨rfl,by simpa using hf.trans (le_mul_of_one_le_left (jetB_nonneg _ _ _)
    (by norm_num : (1:ℝ) ≤ 4)),?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ (P:ℝ)^(-0.002:ℝ) by positivity)
    rw [← mul_assoc, ← Real.rpow_add hp, show (-0.002:ℝ) + 0.493 = 0.491 by norm_num] at hh
    exact hh
  · refine (drop_flat_sum h hg).trans ?_
    have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ 8*(P:ℝ)^(-0.002:ℝ) by positivity)
    rw [mul_assoc, ← Real.rpow_add hp] at hh
    exact le_trans (mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le h.large
      (by norm_num)) (by positivity) (by positivity)) hh

lemma edge_ready (h : SlopeWindow ω P Q N) (hg : ‖G‖ ≤ rad P)
    (ha : (P:ℝ)^(-1.147:ℝ) ≤ jetA ω G N)
    (he : (P:ℝ)^(-0.002:ℝ) ≤ 1/2)
    (hb : jetB ω G N ≤ (P:ℝ)^(0.493:ℝ) * jetA ω G N) :
    SlopeReady ω P N G true (jetC ω G N) := by
  have hp := zero_lt_one.trans_le h.large
  have hc := compare_edge h he hb
  have hn := jetC_nonneg ω G N
  have hf : (P:ℝ)^(-1.232:ℝ) ≤ 4*jetC ω G N := by
    have hh := mul_le_mul_of_nonneg_left (ha.trans hc)
      (show 0 ≤ (P:ℝ)^(-0.085:ℝ) by positivity)
    rw [← Real.rpow_add hp, show (-0.085:ℝ) + -1.147 = -1.232 by norm_num] at hh
    refine hh.trans_eq ?_
    rw [Real.rpow_neg hp.le]
    field_simp
  refine ⟨rfl,hf,mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h.large (by norm_num : (-0.004:ℝ) ≤ -0.002)) hn,?_⟩
  refine (drop_edge_sum h hg).trans ?_
  have h₁ : (P:ℝ)^(-0.6:ℝ) * jetB ω G N ≤ 4*(P:ℝ)^(-0.002:ℝ)*jetC ω G N := by
    calc
      _ ≤ (P:ℝ)^(-0.6:ℝ) * ((P:ℝ)^(0.493:ℝ) *
          (4 * (P:ℝ)^(0.085:ℝ) * jetC ω G N)) := by
        apply mul_le_mul_of_nonneg_left (hb.trans _) (by positivity)
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 4*(P:ℝ)^(-0.6+0.493+0.085:ℝ)*jetC ω G N := by
        rw [Real.rpow_add hp, Real.rpow_add hp]; ring
      _ ≤ _ := by gcongr <;> first | exact h.large | norm_num
  have h₂ := mul_le_mul_of_nonneg_left hf (show 0 ≤ (P:ℝ)^(-0.002:ℝ) by positivity)
  rw [← Real.rpow_add hp] at h₂
  have h₃ := Real.rpow_le_rpow_of_exponent_le h.large
    (by norm_num : (-1.3288:ℝ) ≤ -0.002 + -1.232)
  linarith only [h₁,h₂,h₃]

end KAM.Supplement
