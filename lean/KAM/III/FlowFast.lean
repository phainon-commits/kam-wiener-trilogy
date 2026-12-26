import KAM.III.FlowReal
import KAM.III.PairDivisors
import KAM.II.PrefixTheorem

/-! Uniform fast reduction for every sufficiently late pair and every force in the prescribed ball. -/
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

open Filter

def fastRadius (C : ℝ) :=
  min 1 (min (Shell.small 2 C r / 3) ((1/512:ℝ)/(2*High.costD 0*8)))

theorem fastRadius_pos (reg : Shell.Regime ω 2 1 C r) : 0 < fastRadius C := by
  have hs := Shell.small_pos 2 reg.positive r
  have hd := High.costD_pos 0
  unfold fastRadius
  positivity

theorem late_stages (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j : ℕ in atTop,
      let p := (h.P (j+1):ℝ)
      Threshold p ∧ ∀ t, 0 < t → t ≤ fastRadius C →
        Stage h C t j ⌊High.H p⌋₊ ⌊High.M p⌋₊ := by
  filter_upwards [stage_late h reg,(next_top h).eventually threshold_late] with j hs hb
  refine ⟨hb,?_⟩
  intro t ht ha
  obtain ⟨hu,ht₁,ht₂⟩ := (show t ≤ 1 ∧ t ≤ Shell.small 2 C r/3 ∧
    t ≤ (1/512:ℝ)/(2*High.costD 0*8) by simpa [fastRadius] using ha)
  have hd := High.costD_pos 0
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2*High.costD 0*8)).mp ht₂
  have hp := hb.pos
  exact hs t ht (by linarith only [ht₁]) hu (by linarith only [h₂]) _ _ rfl
    (High.natural_split hb.one).2.1 (Nat.floor_le (by unfold High.M; positivity))

theorem fast_reduction (h : SparsePairs hw) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᶠ j : ℕ in atTop,
      let p := (h.P (j+1):ℝ)
      let K := ⌊High.H p⌋₊
      let L := ⌊High.M p⌋₊
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ f : X, ‖f‖ ≤ t → proj L f = f →
        ∃ ξ J B, Reduction ω t (h.U (j+1)) p K L f ξ J B := by
  obtain ⟨C,_,_,hc⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have reg := hc h.data
  refine ⟨fastRadius C,fastRadius_pos reg,?_⟩
  filter_upwards [late_stages h reg] with j h₀
  intro p K L t ht ha f hf hL
  have s := h₀.2 t ht ha
  obtain ⟨ξ,g⟩ := s.new hf hL
  exact ⟨ξ,_,_,s.reduction h₀.1 g⟩

end KAM.III.Flow
