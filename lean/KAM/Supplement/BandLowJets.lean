import KAM.Supplement.BandLowRates
import KAM.Supplement.JetAggregate

/-! Strip bounds for the higher derivatives of the true low-frequency lift. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def bandDerivative (m : ℕ) (u : Seq) : Seq := Coeff.diagonal (fun i => mode i^m) u

theorem bandDerivative_strip {u : Seq} {ρ σ : ℝ} (hu : Mem ρ u) (hσ : 0 < σ) (m : ℕ) :
    Mem (ρ-(m:ℝ)*σ) (bandDerivative m u) ∧ size (ρ-(m:ℝ)*σ) (bandDerivative m u) ≤
      σ⁻¹^m * size ρ u := by
  apply hu.multiplier
  intro i
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (mode_loss hσ i) m).trans_eq ?_
  rw [mul_pow]
  congr 1
  unfold weight
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem band_low_column {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) {a J : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hc : SingleCost ω ((1/512:ℝ)/((n+1:ℕ):ℝ)) J) {m : ℕ} (hm : m ≤ 3) :
    let q := ((n+1:ℕ):ℝ)
    let Y := bandDerivative m (Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n)))
    Mem ((1/64:ℝ)/q) Y ∧ size ((1/64:ℝ)/q) Y ≤
      (120*512^m*Real.exp (4*Real.pi))*J^2*q^m*jetMass G (n+1) := by
  let q := ((n+1:ℕ):ℝ)
  let ρ := (1/32:ℝ)/q
  let σ := (1/512:ℝ)/q
  let f := jetPrefix G n a
  let H := jetStep G n
  let F := Jet.unpack r H
  let Y := Jet.unpack 0 (column ω r 0 f H)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : 1 ≤ q := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hs : 0 < σ := by positivity
  have hp : 0 < ρ := by positivity
  have hρ : 2*σ < ρ := by
    dsimp [σ,ρ]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hq
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_iff₀ hq).mpr
    rw [one_mul]
    exact (show (1/32:ℝ) ≤ 1 by norm_num).trans hq₁
  have hf : ‖f‖ ≤ Shell.small τ C r := (jetPrefix_norm G n ha).trans hG
  obtain ⟨b,hb,hId⟩ := jet_column_data reg hw (Nat.succ_pos n) hf
    (jetPrefix_proj G n a) (jetStep_proj G n) hp le_rfl
  have hpair := response_pair hb.slopePair hb.reciprocalPair hb.reciprocalZero
    (by rw [unit_at_zero,norm_one]; norm_num) hb.sourcePair reg.dio reg.tau reg.gamma hs hρ hρ1 hc
  rw [← hId] at hpair
  have hR : (1/64:ℝ)/q ≤ ρ-σ-σ-(m:ℝ)*σ := by
    dsimp [ρ,σ]
    rw [← mul_div_assoc,← sub_div,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by
      have h : (m:ℝ) ≤ 3 := by exact_mod_cast hm
      linarith) hq.le
  have hY : size (ρ-σ-σ) Y ≤ 120*J^2*size (2/q) F := hpair.fst
  have hD := bandDerivative_strip hpair.left hs m
  have hDS : size ((1/64:ℝ)/q) (bandDerivative m Y) ≤ σ⁻¹^m*(120*J^2*size (2/q) F) :=
    ((hD.1.restrict hR).2.trans hD.2).trans
      (mul_le_mul_of_nonneg_left hY (pow_nonneg (inv_nonneg.mpr hs.le) _))
  refine ⟨(hD.1.restrict hR).1,hDS.trans_eq ?_⟩
  rw [show size (2/q) F = Real.exp (4*Real.pi)*jetMass G (n+1) from jetStep_source G n]
  dsimp [σ]
  rw [inv_div,div_pow]
  have he : (1/512:ℝ)^m = (512^m)⁻¹ := by rw [one_div,inv_pow]
  rw [he,div_inv_eq_mul]
  ring

theorem band_low_jet {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) : ∃ K : ℝ, 0 < K ∧
    ∀ (j H : ℕ) (G : X), ‖G‖ ≤ Shell.small 2 C r → (H:ℝ) ≤ (sp.P j:ℝ)^(0.9999:ℝ) →
    ∀ m : ℕ, 2 ≤ m → m ≤ 3 →
      let Y := bandDerivative m (axis ω r 0 (proj H G))
      let ρ := (1/64:ℝ)/H
      Mem ρ Y ∧ size ρ Y ≤ K*(sp.P j:ℝ)^(((m:ℝ)+4-r)/2)*‖G‖ := by
  obtain ⟨K₀,hK₀,hcost⟩ := jet_refined_single sp
  let K := 120*512^3*Real.exp (4*Real.pi)*K₀^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro j H G hG hH m hm₂ hm₃
  let p : ℝ := sp.P j
  have hp : 0 < p := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hHQ : (H:ℝ) ≤ 2*(sp.Q j:ℝ) := hH.trans
    ((Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (0.9999:ℝ) ≤ 1.72)).trans
      (by linarith only [(sp.Q_bounds j).1]))
  let B n := K*p^(((m:ℝ)+4-r)/2)*(((n+1:ℕ):ℝ)^r*jetMass G (n+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB (n : ℕ) : 0 ≤ B n := by
    have hm := jetMass_nonneg G (n+1)
    dsimp [B]
    positivity
  have hAgg := jet_aggregate reg hw hG (N := H) (fun i => mode i^m) (fun _ => 0)
    (c := 1/64) (by norm_num) (b := B) (fun n _ => hB n) rfl (by intro _ _; simp)
    (fun n hn a ha => ?_)
  · cases H with
    | zero =>
      simp only [jet_proj_zero,jet_axis_zero hw r,bandDerivative,map_zero,mem_zero,size_zero,true_and]
      positivity
    | succ n =>
      have h := hAgg n 1 (Nat.lt_succ_self n) ⟨by norm_num,le_rfl⟩
      simp only [jetFamily,jetPrefix_one,sub_zero] at h
      change Mem ((1/64:ℝ)/((n+1:ℕ):ℝ)) (bandDerivative m (axis ω r 0 (proj (n+1) G))) ∧
        size ((1/64:ℝ)/((n+1:ℕ):ℝ)) (bandDerivative m (axis ω r 0 (proj (n+1) G))) ≤ _
      refine ⟨h.1,h.2.trans ?_⟩
      simp only [B,← Finset.mul_sum,jetMass_sum]
      exact mul_le_mul_of_nonneg_left (Wiener.proj_norm _ G) (by positivity)
  · let q := ((n+1:ℕ):ℝ)
    have hqH : q ≤ H := Nat.cast_le.mpr (Nat.succ_le_of_lt hn)
    have hqP := hqH.trans hH
    have hq : 0 < q := by dsimp [q]; positivity
    have hCol := band_low_column reg hw hG n ha (hcost j (n+1) (Nat.succ_pos n) (hqH.trans hHQ)) hm₃
    simp only [sub_zero]
    refine ⟨hCol.1,hCol.2.trans ?_⟩
    have hm₂' : (2:ℝ) ≤ m := Nat.cast_le.mpr hm₂
    have hm₃' : (m:ℝ) ≤ 3 := Nat.cast_le.mpr hm₃
    have hPow := band_low_power (m := (m:ℝ)) hp hq (by linarith [show r=5.01 by norm_num [r]])
      (by linarith [show r=5.01 by norm_num [r]])
    rw [Real.rpow_natCast] at hPow
    have hBase : (512:ℝ)^m ≤ 512^3 := pow_le_pow_right₀ (by norm_num) hm₃
    have hNorm := mul_le_mul_of_nonneg_left hPow
      (show 0 ≤ K*jetMass G (n+1) from mul_nonneg hK (jetMass_nonneg _ _))
    have hmass := jetMass_nonneg G (n+1)
    have hMono := mul_le_mul_of_nonneg_right hBase
      (show 0 ≤ 120*Real.exp (4*Real.pi)*(K₀*min (q^2) p)^2*q^m*jetMass G (n+1) by positivity)
    rw [jetScale,if_pos hqP]
    dsimp [B,K,q,p] at hNorm hMono ⊢
    nlinarith only [hNorm,hMono]

end KAM.Supplement
