import KAM.III.LatticeSlope
import KAM.III.MomentJets
import KAM.III.FlowEnvelope

/-! Sharp second and third derivative bounds using only the lattice spectral gap. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

def oscillationCost := loss 5 r c₁ * movement

theorem oscillationCost_pos : 0 < oscillationCost :=
  mul_pos (loss_pos 5 (by norm_num [r]) c₁_pos) movement_pos

theorem Stage.oscillation (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    let V := (h.U (j+1):ℝ)
    Control 5 V (reach L) (Lattice.oscillation (h.U (j+1)) ξ)
      (oscillationCost*(h.P (j+1):ℝ)^2*V^(-r)*t) := by
  intro V
  let U := h.U (j+1)
  have hu : 0 < U := SparsePairs.den_pos hw _
  have hv : 0 < V := Nat.cast_pos.mpr hu
  have hc := oscillationCost_pos
  refine s.telescope x (F := Lattice.oscillation U) (by positivity)
    (by simpa [Lattice.oscillation] using Bound.zero (scaled 5 V (reach L)))
    (fun _ _ _ hb hle => hb.weaken hle) (bound_step (scaled_pos hv)) ?_
  intro n hn hl η δ hη hδ
  rw [oscillation_diff]
  have H := (s.earlier (hn.trans (Nat.le_succ _)) hl).charts hη hδ (nested f hn)
    (Nat.one_le_cast.mpr (Nat.succ_pos _)) (prefix_away f n)
  have ht : 0 < ((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hr : reach L + c₁/((n+1:ℕ):ℝ) ≤ Slow.width (n+1) := by
    change reach L + reach (n+1) ≤ _
    have hh := reach_anti (Nat.succ_pos _) hl
    have h₁ := radius_eq (n+1)
    have h₂ := radius_le (Nat.succ_pos n)
    linarith only [hh,h₁,h₂,reach_pos (Nat.succ_pos n)]
  have hg := high_price hu ht c₁_pos (by norm_num [r] : ((5:ℕ):ℝ) ≤ r)
    hr (hη.mem.sub hδ.mem).1 H
  refine hg.weaken (le_of_eq ?_)
  change loss 5 r c₁ * (_/V)^r * (movement * _ * (_^(-r)*bill f n)) = _
  unfold oscillationCost
  rw [← ratio_cancel hv ht]
  ring

theorem Stage.osc_jet (s : Stage h C t j K L) (x : Link ω t K L f ξ) (hn : 0 < n)
    (hn' : n ≤ 5) :
    let V := (h.U (j+1):ℝ)
    Bound (weight (reach L)) (fourierJet n (keep (h.U (j+1)) ξ))
      ((2*Real.pi*V)^n*(oscillationCost*(h.P (j+1):ℝ)^2*V^(-r)*t)) := by
  have hv : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  rw [← jets_eq,← ordinary_jet _ _ hn,jets_eq]
  exact (s.oscillation x).fourier hv hn'

theorem sharp_jet_power {V p : ℝ} (hv : 0 < V) (hp : 0 < p)
    (hl : V^2 ≤ p) (hh : p ≤ 2*V^2) (hn : 2 ≤ n)
    (ht : 0 ≤ t) :
    (2*Real.pi*V)^n*(oscillationCost*p^2*V^(-r)*t) ≤
      (4*(2*Real.pi)^n*oscillationCost)*t*p^(((n:ℝ)-r+4)/2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ ((n:ℝ)-r+4)/2 := by unfold r; linarith
  have he : V^n * (V:ℝ)^(-r) * V^4 ≤ p^(((n:ℝ)-r+4)/2) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (sq_nonneg _) hl hx)
    rw [← Real.rpow_natCast,← Real.rpow_add hv,
      ← Real.rpow_natCast V 4,← Real.rpow_add hv,← Real.rpow_two,← Real.rpow_mul hv.le]
    congr 1
    push_cast
    ring
  have hc := oscillationCost_pos
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh 2)
    (show 0 ≤ (2*Real.pi*V)^n*oscillationCost*V^(-r)*t by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4*(2*Real.pi)^n*oscillationCost*t by positivity)
  rw [mul_pow] at h₁ ⊢
  linarith only [h₁,h₂]

end KAM.III.Flow
