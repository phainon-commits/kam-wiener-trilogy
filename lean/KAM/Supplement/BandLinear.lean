import KAM.Supplement.BandOff
import KAM.Supplement.JetSlice

/-! At the small-displacement cutoff the off-lattice linear response is
uniformly negligible. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open Wiener (X proj)

theorem band_tail_coeff (G : X) (H N : ℕ) (i : ℤ) :
    Jet.unpack r (proj N G-proj H G) i =
      (if i.natAbs ≤ N then Jet.unpack r G i else 0) -
        (if i.natAbs ≤ H then Jet.unpack r G i else 0) := by
  rw [map_sub,Pi.sub_apply]
  change Wiener.coeff (Wiener.weight r) (proj N G) i -
    Wiener.coeff (Wiener.weight r) (proj H G) i = _
  rw [Wiener.coeff_proj,Wiener.coeff_proj]
  rfl

theorem band_linear_off {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (j : ℕ)
    (hPQ : 8*sp.P j < sp.Q j) (hNQ : 8*cut (sp.P j) ≤ sp.Q j)
    (G : X) (hG : ‖G‖ ≤ rad (sp.P j))
    (hHN : ⌊(sp.P j:ℝ)^(0.8:ℝ)⌋₊ ≤ cut (sp.P j)) :
    let P := sp.P j
    let Q := sp.Q j
    let N := cut P
    let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
    let F := Jet.unpack r (proj N G-proj H G)
    let U := Lattice.drop P (flat ω F)
    Mem 0 U ∧ (Q:ℝ)*size 0 U ≤ 4*(P:ℝ)^(-0.292:ℝ) := by
  let P := sp.P j
  let Q := sp.Q j
  let p : ℝ := P
  let N := cut P
  let H := ⌊p^(0.8:ℝ)⌋₊
  let f := proj N G-proj H G
  let F := Jet.unpack r f
  let U := Lattice.drop P (flat ω F)
  let c := p^(-2.008:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpt (i : ℤ) : weight 0 i*‖U i‖ ≤ c*(Wiener.weight r i*‖F i‖) := by
    rw [weight_real,one_mul]
    by_cases hi : i ∈ Lattice.off P
    · have hval : U i = flat ω F i := Set.indicator_of_mem hi _
      rw [hval,flat_norm]
      by_cases hib : i.natAbs ≤ H
      · have hiN : i.natAbs ≤ N := hib.trans hHN
        have hh : F i = 0 := by rw [show F i = Jet.unpack r (proj N G-proj H G) i from rfl,
          band_tail_coeff,if_pos hib,if_pos hiN,sub_self]
        simp only [hh,norm_zero,mul_zero,le_refl]
      by_cases hiN : i.natAbs ≤ N
      · have hiAbs : |(i:ℝ)| ≤ N := by
          rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
          exact Nat.cast_le.mpr hiN
        have hNQ' : 8*(N:ℝ) ≤ Q := by
          have hₙ : 8*N ≤ Q := hNQ
          exact_mod_cast hₙ
        have hiQ := (mul_le_mul_of_nonneg_left hiAbs (by norm_num : (0:ℝ) ≤ 8)).trans hNQ'
        have hInv := band_off_divisor sp j hPQ hiQ hi
        have hInv₂ := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hInv 2
        have hiA : p^(0.8:ℝ) ≤ (i.natAbs:ℝ) := (Nat.lt_floor_add_one _).le.trans (by
          change (H:ℝ)+1 ≤ (i.natAbs:ℝ)
          rw [← Nat.cast_succ]
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge hib)))
        have hi0 : 0 < i.natAbs := Int.natAbs_pos.mpr (Lattice.off_ne hi)
        have he := Real.rpow_le_rpow (by positivity) hiA (by norm_num [r] : 0 ≤ r)
        rw [← Real.rpow_mul hp.le,show (0.8:ℝ)*r=4.008 by norm_num [r]] at he
        have hW : Wiener.weight r i = (i.natAbs:ℝ)^r := by
          unfold Wiener.weight
          rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
            max_eq_right (Nat.one_le_cast.mpr hi0)]
        have hPow : p^2 ≤ c*Wiener.weight r i := by
          rw [hW]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left he hc)
          rw [show c*p^(4.008:ℝ)=p^2 by
            dsimp [c]; rw [← Real.rpow_add hp,show (-2.008:ℝ)+4.008=2 by norm_num,Real.rpow_two]]
        rw [← mul_assoc]
        change ‖symbol ω i‖⁻¹ ^ 2 * ‖F i‖ ≤ _
        exact mul_le_mul_of_nonneg_right (hInv₂.trans hPow) (norm_nonneg (F i))
      · have hh : F i = 0 := by rw [show F i = Jet.unpack r (proj N G-proj H G) i from rfl,
          band_tail_coeff,if_neg hib,if_neg hiN,sub_zero]
        simp only [hh,norm_zero,mul_zero,le_refl]
    · have hh : U i = 0 := Set.indicator_of_notMem hi _
      rw [hh,norm_zero]
      exact mul_nonneg hc (mul_nonneg (Wiener.weight_pos _ _).le (norm_nonneg _))
  have hFmem : Wiener.Mem (Wiener.weight r) F := Wiener.mem_coeff (Wiener.weight_pos r) f.val
  have hM : Summable (fun i => c*(Wiener.weight r i*‖F i‖)) := hFmem.mul_left c
  have hU : Mem 0 U := Summable.of_nonneg_of_le (fun i => mass_nonneg _ _ _) hpt hM
  have hB := hU.tsum_le_tsum hpt hM
  rw [tsum_mul_left,← show ‖f‖ = ∑' i, Wiener.weight r i * ‖F i‖ from Jet.unpack_norm r f] at hB
  have hF : ‖f‖ ≤ 2*rad P := by
    have hN := (Wiener.proj_norm N G).trans hG
    have hH₀ := (Wiener.proj_norm H G).trans hG
    exact (norm_sub_le _ _).trans (by linarith only [hN,hH₀])
  have hQ := (sp.Q_bounds j).2
  have hE : (2*p^(1.72:ℝ))*(c*(2*rad P)) = 4*p^(-0.292:ℝ) := by
    change (2*p^(1.72:ℝ))*(p^(-2.008:ℝ)*(2*p^(-0.004:ℝ))) = _
    calc
      _ = 4*(p^(1.72:ℝ)*p^(-2.008:ℝ)*p^(-0.004:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; norm_num
  have ht := mul_le_mul hQ (mul_le_mul_of_nonneg_left hF hc) (mul_nonneg hc (norm_nonneg _))
    (show 0 ≤ 2*p^(1.72:ℝ) by positivity)
  exact ⟨hU,(mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg Q)).trans (ht.trans_eq hE)⟩

end KAM.Supplement
