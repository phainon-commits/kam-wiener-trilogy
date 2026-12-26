import KAM.III.SharpFocus
import KAM.III.SharpHighColumn

/-! The whole middle band with the leading profile left available for the budget argument. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def Middle (P Q L : ℕ) := Q ≤ 8*L ∧ (L:ℝ) ≤ (Q:ℝ)*(P:ℝ)^(0.01:ℝ)

def ProfileBound (P Q : ℕ) (F : Strip.Seq) (A : ℝ) : Prop :=
  ∀ s : Finset ℤ, ∑ k ∈ s, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖ ≤ A

theorem middle_band (h : SparsePairs hw) (j : ℕ) (hF : Energy F) {δ : ℝ}
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hm : Middle (h.P j) (h.Q j) L) (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L δ → ProfileBound (h.P j) (h.Q j) F A) :
    Retain ω L F δ ((h.Q j:ℝ)^(2-r)*(1+2000*δ)*A+
      discardCost*(h.Q j:ℝ)^(2-r)*(h.P j:ℝ)^(-0.04:ℝ)) := by
  classical
  intro s hb
  let p := fun i : ℤ => h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  exact add_le_add
    (cluster_band h j _ hF hs hδ he hm.1 hm.2 (fun i hi => hb i (Finset.mem_filter.mp hi).1)
      (fun _ hi => (Finset.mem_filter.mp hi).2) hA hg)
    (discard_sum h j (SparsePairs.den_pos hw _) he hm.1 _
      (fun i hi => hb i (Finset.mem_filter.mp hi).1) hF
      (fun _ hi => le_of_not_ge (Finset.mem_filter.mp hi).2))

theorem width_lower {m : ℝ} (hp : 0 < P) (hm : 0 ≤ m) :
    (P:ℝ)^(-0.01:ℝ) ≤ widthCost P m :=
  (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num :
    (-0.01:ℝ) ≤ -0.0005)).trans (width_ge hm)

def middleCost := discardCost+omitCost

theorem middleCost_pos : 0 < middleCost := add_pos discardCost_pos omitCost_pos

end KAM.III.Sharp
