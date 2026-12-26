import KAM.III.SharpOffPath

/-! A relative Jacobi comparison on the whole intermediate path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {h : SparsePairs hw}

def pathLoss := 8*flattenCost*peakFactor*Bands.D 1

theorem pathLoss_pos : 0 < pathLoss := by
  have := flattenCost_pos
  have := peakFactor_pos
  have := Bands.D_pos 1
  unfold pathLoss
  positivity

theorem slope_simple (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t) :
    size (wide L) (D (axis ω r 0 f)) ≤ Bands.D 1*t := by
  have ht := (wide_rough h reg hf he (by decide : 1 ≤ 4) (le_refl (0:ℝ)) (by norm_num)).2
  rw [Real.rpow_zero,mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hft (Bands.D_pos _).le)

theorem path_error (hp : 0 < P) (hl : start P < L)
    (ht : t ≤ 8*(P:ℝ)^(-0.1499:ℝ)) (hm : M^2 ≤ peakFactor*(Q:ℝ)^2)
    {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ Bands.D 1*t) :
    (L:ℝ)^(-r)*((P:ℝ)^(0.00701:ℝ)*(flattenCost*M^2*x)) ≤
      pathLoss*unitScale P Q*decay P := by
  have hc := flattenCost_pos
  have ha := peakFactor_pos
  have hd := Bands.D_pos 1
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hm hc.le) hs hx (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (P:ℝ)^(0.00701:ℝ))) (by positivity)).trans
  have hv := mul_le_mul_of_nonneg_left (jacobi_decay hp hl ht)
    (by positivity : 0 ≤ flattenCost*peakFactor*(Q:ℝ)^2*Bands.D 1)
  unfold pathLoss unitScale
  linarith only [hv]

theorem path_approx (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t)
    (hl : start (h.P j) < L) (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ))
    (hm : 0 < M) (hu : PrefixMajorant ω L M r) (hm' : M^2 ≤ peakFactor*(h.Q j:ℝ)^2)
    (ha : ∀ i, 0 ≤ d i) (ha' : ∀ i, d (-i) = d i)
    (hb : ∀ i, d i ≤ (h.P j:ℝ)^(0.00701:ℝ)) {G : ℝ}
    (hg : Bound d (flat ω (carrier (L:ℤ) (axis ω r 0 f))) (G/(L:ℝ)^(-r)))
    (z : ℂ) (hz : ‖z‖ = 1) :
    Bound d (Jet.unpack 0 (column ω r 0 f (cosine L z hz)))
      (G+pathLoss*unitScale (h.P j) (h.Q j)*decay (h.P j)) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl' := Nat.zero_lt_of_lt hl
  apply (test_column h reg hf he hl' hm hu ha ha' (by positivity) hb hg z hz).mono
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (L:ℝ)^(-r) ≠ 0)]
  exact add_le_add le_rfl (path_error hp hl ht hm' (size_nonneg _ _)
    (slope_simple h reg hf he hft))

theorem Stages.off_column (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t)
    (hl : start (h.P j) < L) (hl' : L ≤ stop (h.P j))
    (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) (z : ℂ) (hz : ‖z‖ = 1) :
    Bound (away (h.P j)) (Jet.unpack 0 (column ω r 0 f (cosine L z hz)))
      ((offCharge+pathLoss)*unitScale (h.P j) (h.Q j)*decay (h.P j)) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl₀ := Nat.zero_lt_of_lt hl
  obtain ⟨M,hm,hp',hm'⟩ := early_prefix h j hl₀ (hl'.trans a.stop_le)
  have hv := (finite_prefix reg hw h.data.out hl₀ hf he).1
  have hF := carrier_energy hv.mem (Jet.unpack_real _ _).2 (by positivity) L
  have hh := a.away_bound hl hp' hm' hF (actual_wave h reg hf he hl₀)
  apply (path_approx h reg hf he hft hl ht hm hp' hm' (away_nn _) (away_neg _)
    (fun i => (away_le _ i).trans (Real.one_le_rpow (Nat.one_le_cast.mpr hp) (by norm_num)))
    hh z hz).mono
  exact le_of_eq (by ring)

end KAM.III.Sharp
