import KAM.III.SharpMid
import KAM.III.SharpFoldScore

/-! Normalized middle estimate for an arbitrary bound on the focused progression. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem middle_column (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hm : Middle (h.P j) (h.Q j) L)
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : widthCost (h.P j) ‖proj N f‖ ≤ 1/16) (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L (widthCost (h.P j) ‖proj N f‖) →
      ProfileBound (h.P j) (h.Q j) (carrier (L:ℤ) (axis ω r 0 f)) A)
    (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      (h.Q j:ℝ)^(2-r)*A*(1+2000*widthCost (h.P j) ‖proj N f‖)+
      middleCost*(h.Q j:ℝ)^(2-r)*(‖proj N f‖+error (h.P j)) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl := Nat.zero_lt_of_lt hN
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hw' := carrier_energy hu.mem (Jet.unpack_real _ _).2 (by positivity) L
  have hh := middle_band h j hw' hs (width_lower hp (norm_nonneg _)) hδ hm hA hg
  apply (high_column h reg hf ht he hP hN hm.1 hh z hz).trans
  have hd : (h.P j:ℝ)^(-0.04:ℝ) ≤ ‖proj N f‖+error (h.P j) :=
    (save hp (by norm_num [c₀])).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hd' := mul_le_mul_of_nonneg_left hd
    (mul_nonneg discardCost_pos.le (by positivity : 0 ≤ (h.Q j:ℝ)^(2-r)))
  unfold middleCost
  linarith only [hd']

theorem axis_K (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hl : 0 < L) (hp : 0 < P)
    (Q : ℕ) : ProfileBound P Q (carrier (L:ℤ) (axis ω r 0 f)) Profile.K := by
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  exact carrier_K hu.mem (Jet.unpack_real _ _).2 (by positivity) hp L Q

end KAM.III.Sharp
