import KAM.III.SharpStartPrefix
import KAM.III.SharpType
import KAM.III.FlowJetEndpoints

/-! The initial third derivative at the extended cutoff. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem initial_point (h : SparsePairs hw) (j : ℕ)
    {i : ℕ} (hi : 0 < i) (hi' : i ≤ start (h.P j)) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 100 ∧
      m^2*(i:ℝ)^(((3:ℕ):ℝ)-r) ≤ spacingConstant*(h.P j:ℝ)^(0.995:ℝ) := by
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hc := spacingConstant_pos
  have hs : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  rcases le_total (i:ℝ) ((h.P j:ℝ)^(0.5:ℝ)) with hl|hh
  · have hM : ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 100 ∧
        m^2 = spacingConstant*(i:ℝ)^(4:ℝ) := by
      apply Slow.prefix_of_point hw hs (by positivity) (by norm_num)
      intro k hk
      exact (Slow.global_point h k hk).trans
        (profile_power hs (by norm_num) (by norm_num) le_rfl)
    obtain ⟨m,hm,hu,he⟩ := hM
    refine ⟨m,hm,hu,?_⟩
    rw [four_factor hs he,show ((3:ℕ):ℝ)-1.01 = 1.99 by norm_num]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (Real.rpow_le_rpow hs.le hl (by norm_num : (0:ℝ) ≤ 1.99)).trans_eq
    rw [← Real.rpow_mul hp.le]
    norm_num
  · have hg : (i:ℝ) ≤ (h.P j:ℝ)^(0.98:ℝ) :=
      (Nat.cast_le.mpr hi').trans (Nat.floor_le (by positivity))
    obtain ⟨m,hm,hu,he⟩ := start_prefix h j hs hg
    refine ⟨m,hm,hu,?_⟩
    rw [he,mul_assoc,show ((3:ℕ):ℝ)-r = -2.01 by norm_num [r]]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hv := Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num : (-2.01:ℝ) ≤ 0)
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg (h.P j:ℝ))).trans_eq
    rw [← Real.rpow_mul hp.le,← Real.rpow_two,← Real.rpow_add hp]
    norm_num

def initialCost := 8*512^3*Slow.cost 100*spacingConstant

theorem initialCost_pos : 0 < initialCost := by
  have h₁ := prefixSingleFactor_pos (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (0:ℝ) < 1/128)
  have hc := spacingConstant_pos
  unfold initialCost Slow.cost
  positivity

theorem initial_jet (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hft : ‖f‖ ≤ t)
    (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) (x : ℝ) :
    |Flow.liftJet (axis ω r 0 (proj (start (h.P j)) f)) 3 x| ≤
      initialCost*(h.P j:ℝ)^(0.8451:ℝ) := by
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hh := wide_prefix h.data reg le_rfl hf (by decide : 3 ≤ 4)
    (by norm_num : (0:ℝ) ≤ 100) (fun _ hi hi' => initial_point h j hi hi')
  have he := hh.1.eval_bound (z:=(x:ℂ)) (by simp [wide]; positivity)
  have hv := (Complex.abs_re_le_norm _).trans (he.trans hh.2)
  rw [Flow.liftJet,evalJet,fourierJet_succ,fourierJet_succ,fourierJet_succ,fourierJet_zero]
  refine hv.trans ?_
  have h₁ := prefixSingleFactor_pos (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (0:ℝ) < 1/128)
  have hc := spacingConstant_pos
  have hm := ((Wiener.proj_norm (start (h.P j)) f).trans hft).trans ht
  have ht' : (h.P j:ℝ)^(0.8451:ℝ) =
      (h.P j:ℝ)^(0.995:ℝ)*(h.P j:ℝ)^(-0.1499:ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  apply (mul_le_mul_of_nonneg_left hm (by unfold Slow.cost; positivity)).trans_eq
  rw [ht',initialCost]
  ring

end KAM.III.Sharp
