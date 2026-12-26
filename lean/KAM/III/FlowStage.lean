import KAM.III.FlowSegment
import KAM.III.SlowMain

/-! Choosing the slow strip and the common flux estimates. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)
open Filter

def slowFactor := 1 + Slow.constant 2 + Slow.constant 3
def rate (p : ℝ) := cap slowFactor p
def radius (n : ℕ) := Slow.width n / 8
def limit (p t : ℝ) := edgeCost movement drive * p * High.gamma p t

theorem slowFactor_one : 1 ≤ slowFactor := by
  unfold slowFactor; linarith [Slow.constant_pos 2,Slow.constant_pos 3]

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n :=
  div_pos (Relative.width_pos hn) (by norm_num)

theorem radius_anti {k n : ℕ} (hk : 0 < k) (h : k ≤ n) : radius n ≤ radius k :=
  div_le_div_of_nonneg_right (Relative.width_anti hk h) (by norm_num)

theorem radius_le {n : ℕ} (hn : 0 < n) : radius n+radius n ≤ Slow.width n := by
  unfold radius
  linarith [Relative.width_pos hn]

theorem window_eq (p t : ℝ) : window movement drive p t = 2*limit p t := by
  unfold window limit; ring

structure Stage {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (C t : ℝ) (j K L : ℕ) : Prop where
  reg : Shell.Regime ω 2 1 C r
  ht : 0 < t
  small : 3*t ≤ Shell.small 2 C r
  one : t ≤ 1
  spare : 2*High.costD 0*(8*t) ≤ 1/512
  split : K = ⌊High.H (h.P (j+1))⌋₊
  lo : K ≤ L
  hi : (L:ℝ) ≤ High.M (h.P (j+1))
  guard : Guard (h.P (j+1)) (radius L)
  valid : Budget (h.P (j+1)) (High.gamma (h.P (j+1)) t) (rate (h.P (j+1)))
    (window movement drive (h.P (j+1)) t) movement drive

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

namespace Stage

theorem big (s : Stage h C t j K L) : 1 ≤ (h.P (j+1):ℝ) :=
  by have := s.ht; exact Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)

theorem Kpos (s : Stage h C t j K L) : 0 < K := s.split.symm ▸ (High.natural_split s.big).1
theorem Lpos (s : Stage h C t j K L) : 0 < L := s.Kpos.trans_le s.lo
theorem Hpos (s : Stage h C t j K L) : 1 ≤ High.H (h.P (j+1)) :=
  Real.one_le_rpow s.big (by norm_num)
theorem Kl (s : Stage h C t j K L) : High.H (h.P (j+1)) ≤ (K:ℝ)+1 := by
  rw [s.split]; exact (Nat.lt_floor_add_one _).le
theorem Ku (s : Stage h C t j K L) : (K:ℝ) ≤ High.H (h.P (j+1)) := by
  rw [s.split]; exact Nat.floor_le (zero_le_one.trans s.Hpos)
theorem force_small (s : Stage h C t j K L) (hf : ‖f‖ ≤ t) : ‖f‖ ≤ Shell.small 2 C r := by
  linarith [s.small,s.ht]

theorem anchor (s : Stage h C t j K L) (hf : ‖f‖ ≤ t) :
    Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (radius K)
      (rate (h.P (j+1))) (rate (h.P (j+1))) := by
  have hu := Relative.prefix_solution s.reg hw (s.force_small hf) s.Kpos
  have hR : 8*radius K = Slow.width K := by unfold radius; ring
  have hl : 8*radius K ≤ (1/32:ℝ)/K := by
    rw [hR]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have he (i : ℕ) (hi : i = 2 ∨ i = 3) {δ : ℝ} (hd : Slow.budget i δ) (hδ : δ ≤ 0.14) :
      Mem (8*radius K) (Slow.jet i (Relative.prefixLift ω f K)) ∧
      size (8*radius K) (Slow.jet i (Relative.prefixLift ω f K)) ≤ rate (h.P (j+1)) := by
    rw [hR]
    have hi' : Slow.constant i ≤ slowFactor := by
      unfold slowFactor
      rcases hi with rfl|rfl <;> linarith [Slow.constant_pos 2,Slow.constant_pos 3]
    obtain ⟨hm,hb⟩ := Slow.slow_moment h s.reg j (s.force_small hf) s.Ku hd
    have hc := Slow.constant_pos i
    refine ⟨hm,(hb.trans (mul_le_of_le_one_right (by positivity) (hf.trans s.one))).trans ?_⟩
    exact mul_le_mul hi' (Real.rpow_le_rpow_of_exponent_le s.big hδ) (by positivity)
      (zero_le_one.trans slowFactor_one)
  have h₂ := he 2 (.inl rfl) (δ := 0.0484) (by simpa using Slow.budget_two) (by norm_num)
  have h₃ := he 3 (.inr rfl) (δ := 0.14) (by simpa using Slow.budget_three) le_rfl
  refine ⟨radius_pos s.Kpos,(hu.mem.restrict hl).1,(hu.deriv.restrict hl).1,
    (hu.deriv.restrict hl).2.trans hu.small,h₂.1,h₂.2,h₃.1,h₃.2,?_⟩
  intro z hz
  exact hu.exact_eq z (le_trans hz (by linarith [radius_pos s.Kpos]))

end Stage
end KAM.III.Flow
