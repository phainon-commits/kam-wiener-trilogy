import KAM.Supplement.PastSlowMain
import KAM.III.HighPrefix
import KAM.III.HighBand
import KAM.III.RelativeBand
import KAM.III.FlowSegment

/-! High-frequency solutions with a rotation-dependent Diophantine constant. -/
noncomputable section
namespace KAM.III.High
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow

variable {ω : ℝ} {hw : Irrational ω} {p S x : ℝ}

theorem high_prefixR (h : ReadyPairs hw) (j : ℕ) (hs : 0 < S)
    (hS : S ≤ (h.P j:ℝ)^(0.71:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 8 ∧ M^2 = spacingConstant * (h.P j:ℝ)^2 := by
  have hp : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  refine prefix_of_point hw hs (by positivity) (by norm_num) ?_
  intro i hi
  by_cases he : i < h.P j
  · refine (before_den (k := h.index j+1) hw hi he).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · exact (late_global_pointR h j i hi ((den_mono hw (Nat.le_succ (h.index j))).trans (le_of_not_gt he))).trans (high_cross hp hs hS (Nat.cast_le.mpr (le_of_not_gt he)))

end KAM.III.High

namespace KAM.III.High
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω}

theorem high_momentR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {K N : ℕ} (hK : H (h.P j) ≤ (K:ℝ)+1)
    (hKN : K ≤ N) (hN : (N:ℝ) ≤ M (h.P j)) {d : ℕ} (hd : d ≤ 5) :
    Mem (width N) (jet d (band ω r 0 f K N)) ∧
    size (width N) (jet d (band ω r 0 f K N)) ≤
      costD d * (h.P j:ℝ)^2 * (H (h.P j))^d * gamma (h.P j) ‖f‖ := by
  let p : ℝ := h.P j
  have hp : 0 < p := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hH : 0 < H p := Real.rpow_pos_of_pos hp _
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have hb (i : ℕ) (hi : K < i) (hi' : i ≤ N) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 8 ∧
      m^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant * p^2 * (H p)^((d:ℝ)-r) := by
    have hi₀ : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
    obtain ⟨m,hm,hm',he⟩ := high_prefixR h j hi₀ ((Nat.cast_le.mpr hi').trans hN)
    have hl : H p ≤ i := hK.trans (by exact_mod_cast hi)
    refine ⟨m,hm,hm',?_⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH hl
      (by unfold r; linarith)) (mul_nonneg spacingConstant_pos.le (sq_nonneg _))
  obtain ⟨hu,hv⟩ := band_moment h.data reg hKN le_rfl hf (show d ≤ 7 by omega)
    (by norm_num : (0:ℝ) ≤ 8) hb
  have hk : ‖proj N f‖ - ‖proj K f‖ ≤ ‖f‖ := (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  refine ⟨hu,hv.trans ((mul_le_mul_of_nonneg_left hk ?_).trans_eq ?_)⟩
  · have ht := spacingConstant_pos
    unfold cost
    positivity
  · change _ = costD d * p^2 * (H p)^d * gamma p ‖f‖
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast]
    unfold costD gamma
    ring

end KAM.III.High

namespace KAM.III.Relative
open KAM.I KAM.I.Strip KAM.II KAM.III.High KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {K N : ℕ}

theorem prefix_solutionR {η : ℝ} (reg : Shell.Regime ω 2 η C r) (hw : Irrational ω)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hn : 0 < N) :
    Newton.Solution ω ((1/32:ℝ)/N) (Jet.unpack r (proj N f)) (prefixLift ω f N) :=
  (finite_prefix reg hw le_rfl hn ((Wiener.proj_norm N f).trans hf) (Wiener.proj_idem N f)).1

theorem good_prefixR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2 * costD 0 * ‖f‖ ≤ 1/512)
    (hK : K = ⌊H (h.P j)⌋₊) (hKN : K ≤ N) (hN : (N:ℝ) ≤ M (h.P j)) :
    ∃ ξ, Good ω f K N ξ ∧ size (width N) ξ ≤
      2 * (costD 0 * (h.P j:ℝ)^2 * High.gamma (h.P j) ‖f‖) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have h₀ := zero_lt_one.trans_le hp
  have hk : 0 < K := hK.symm ▸ (natural_split hp).1
  have hn := hk.trans_le hKN
  have hl : H p ≤ (K:ℝ)+1 := by rw [hK]; exact (Nat.lt_floor_add_one _).le
  have hu : (K:ℝ) ≤ H p := by rw [hK]; exact Nat.floor_le (Real.rpow_nonneg h₀.le _)
  have he := (high_momentR h reg j hf hl hKN hN (by decide : (0:ℕ) ≤ 5)).2
  rw [pow_zero,mul_one] at he
  have hb : 2*size (width N) (prefixLift ω f N - prefixLift ω f K) ≤
      2 * (costD 0 * p^2 * High.gamma p ‖f‖) := mul_le_mul_of_nonneg_left he (by norm_num)
  have hs₀ := prefix_solutionR reg hw hf hk
  have hx := prefix_solutionR reg hw hf hn
  have hw₁ := width_spare hk hKN
  have hw₂ : width N ≤ (1/32:ℝ)/N := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hd,hd'⟩ := hs₀.deriv.restrict hw₁
  obtain ⟨ξ,hξ,hξ',hr,ht⟩ := chart (width_pos hn).le (hs₀.mem.restrict hw₁).1 hd
    (hd'.trans (hs₀.small.trans (by norm_num))) (hx.mem.restrict hw₂).1
    (hb.trans (spare hp (norm_nonneg _) hs hk hu)) (prefix_real ω f K) (prefix_real ω f N)
  exact ⟨ξ,⟨hξ,(hξ'.trans hb).trans (spare hp (norm_nonneg _) hs hk hu),hr,ht⟩,hξ'.trans hb⟩

end KAM.III.Relative

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C p t S : ℝ} {hw : Irrational ω} {f g d : X} {K L : ℕ}

theorem axis_displacementR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M (h.P j)) (hf : proj L f = f) (hg : proj L g = g)
    (ht : ‖g‖+‖f-g‖ ≤ Shell.small 2 C r) (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let v := axis ω r 0 f-axis ω r 0 g
    Mem (Slow.width L) v ∧ size (Slow.width L) v ≤
      High.costD 0*(h.P j:ℝ)^2*unitStep S f g := by
  let H := f-g
  have hH : proj L H = H := by dsimp [H]; rw [map_sub,hf,hg]
  have hn (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) :
      ‖g+y • H‖ ≤ Shell.small 2 C r := by
    refine (norm_add_le _ _).trans ((add_le_add_right ?_ _).trans ht)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_le.mpr hy).trans_eq (by norm_num))
  have he (y : ℝ) : proj L (g+y • H) = g+y • H := by rw [map_add,map_smul,hg,hH]
  let u := fun y : ℝ => axis ω r 0 (g+y • H)
  let v := fun y : ℝ => Jet.unpack 0 (column ω r 0 (g+y • H) H)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) (i : ℤ) :
      HasDerivAt (fun a => u a i) (v y i) y :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative reg hw le_rfl hl (hn y hy) (he y) hH))
  obtain ⟨b,hb,hcost,hbe⟩ := High.high_prefixR h j (Nat.cast_pos.mpr hl) hm
  have hc : SingleCost ω _ _ := hcost.singleCost hw (Nat.one_le_cast.mpr hl) hb
    (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 1/128)
  have hu := strip_path (ρ := (1/64:ℝ)/L) (B := Slow.cost 8 * b^2 * unitStep S f g)
    hd (by
      intro y hy
      obtain ⟨hv,hv'⟩ := column_each reg hw le_rfl hl (hn y hy) (he y) hH hc
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (force_bound hl hH hs ha)
        (by positivity))).trans_eq ?_⟩
      unfold Slow.cost unitStep forceCost
      dsimp [H]
      ring)
  simp only [u,H,zero_smul,add_zero,one_smul,add_sub_cancel,abs_one,mul_one] at hu
  have he' : Slow.width L ≤ (1/64:ℝ)/L :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ha,h₁⟩ := hu.1.restrict he'
  exact ⟨ha,(h₁.trans hu.2).trans_eq (by rw [hbe,High.costD]; ring)⟩

end KAM.III.Flow
