import KAM.Supplement.LargeRates

/-! Simultaneous degree and derivative errors after normalization. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


variable {a K : ℝ} {e : Bool} {L : ℕ}

lemma SlopeReady.pos (h : SlopeWindow ω P Q N) (hs : SlopeReady ω P N G e a) : 0 < a := by
  have hf := hs.floor
  have hp := zero_lt_one.trans_le h.large
  linarith only [show 0 < 4 * a from lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hf]

lemma slope_test_radius (h : SlopeWindow ω P Q N)
    (hl : (Q:ℝ)/2 ≤ (L:ℝ)) : (P:ℝ)^(1.72:ℝ) ≤ 2*π*L*(2*π) := by
  have hπ : 2 ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc
    (P:ℝ)^(1.72:ℝ) ≤ 2 * (L:ℝ) * 2 := by linarith [h.lower]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg _)) hπ
      (by norm_num) (by positivity)

lemma SlopeReady.degree (h : SlopeWindow ω P Q N)
    (hs : SlopeReady ω P N G e a) (hl : (Q:ℝ)/2 ≤ (L:ℝ)) (hk : 0 ≤ K) :
    (slopeDegree P e:ℝ) / (2 * π * L * (2 * π * a)) ≤ (K+8) * (P:ℝ)^(-0.002:ℝ) := by
  have hp := zero_lt_one.trans_le h.large
  have ha := hs.pos h
  have hr := slope_test_radius h hl
  have hr' := (Real.rpow_pos_of_pos hp _).trans_le hr
  rw [← mul_assoc (2*π*L), div_le_iff₀ (mul_pos hr' ha)]
  calc
    _ ≤ (P:ℝ)^((-0.002:ℝ)+1.72+(if e then (-1.232:ℝ) else (-0.654:ℝ))) :=
      (retain_degree P e).trans (Real.rpow_le_rpow_of_exponent_le h.large (by cases e <;> norm_num))
    _ ≤ (P:ℝ)^(-0.002:ℝ) * (2*π*L*(2*π)) * (4*a) := by
      rw [Real.rpow_add hp, Real.rpow_add hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hs.floor
        (by positivity) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ K+8 by linarith)
        (show 0 ≤ (P:ℝ)^(-0.002:ℝ) * (2*π*L*(2*π)) * a by positivity)]

lemma SlopeReady.error (h : SlopeWindow ω P Q N)
    (hs : SlopeReady ω P N G e a) (hk : 0 ≤ K) (hg : proj N G = G)
    {u : Strip.Seq} (he : Mem 0 (D u - modelSlope e ω G))
    (hu : size 0 (D u - modelSlope e ω G) ≤ K*slopeLoss e P (jetA ω G N) (jetC ω G N))
    (x : ℝ) :
    ‖eval (D u) x - eval (clipSlope (retainSlope P e) (modelSlope e ω G)) x‖ ≤
      2*π*a*((K+8)*(P:ℝ)^(-0.002:ℝ)) := by
  have hp := zero_lt_one.trans_le h.large
  have ha := hs.pos h
  refine (clipped_error e ω hg _ he x).trans ?_
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left hs.delta hk)
  have h₂ := mul_le_mul_of_nonneg_left hs.tail (show 0 ≤ 2*π by positivity)
  have h₃ := le_mul_of_one_le_left (show 0 ≤ K*((P:ℝ)^(-0.002:ℝ)*a) by positivity)
    (show 1 ≤ 2*π by linarith [Real.pi_gt_three])
  linarith only [h₁,h₂,h₃]

lemma SlopeReady.half (h : SlopeWindow ω P Q N)
    (hs : SlopeReady ω P N G e a) (ht : 8*(P:ℝ)^(-0.002:ℝ) ≤ 1/2) :
    dropped e ω G N (retainSlope P e) ≤ a/2 := by
  linarith only [hs.tail,mul_le_mul_of_nonneg_right ht (hs.pos h).le]

end KAM.Supplement
