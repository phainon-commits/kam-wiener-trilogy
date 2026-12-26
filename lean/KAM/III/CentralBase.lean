import KAM.III.PairBase
import KAM.II.EnvelopeProjection

/-! The full quarter-band in Paper III and its tenth-band consequence
for the one-residue projection of Paper II. -/
noncomputable section
namespace KAM.III
open I I.Strip II Filter
open Wiener (X proj)

def central (P L : ℕ) : Finset ℤ :=
  (Finset.Icc 0 (2*(L:ℤ))).filter (fun i =>
    |(i:ℝ)-L| ≤ (L:ℝ)/4 ∧ (P:ℤ) ∣ i)

theorem central_mem {i : ℤ} {L P : ℕ} :
    i ∈ central P L ↔ |(i:ℝ)-L| ≤ (L:ℝ)/4 ∧ (P:ℤ) ∣ i := by
  rw [central,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨And.right,fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · exact_mod_cast (show (0:ℝ) ≤ i by linarith [(abs_le.mp h.1).1,Nat.cast_nonneg (α := ℝ) L])
  · exact_mod_cast (show (i:ℝ) ≤ 2*(L:ℝ) by linarith [(abs_le.mp h.1).2,Nat.cast_nonneg (α := ℝ) L])

def centralMass (P L : ℕ) (F : Strip.Seq) := ∑ i ∈ central P L, ‖F i‖

theorem projected_le_central (P L : ℕ) (F : Strip.Seq) :
    projectedMass P L F ≤ centralMass P L F := by
  unfold projectedMass centralMass
  rw [tsum_eq_sum (s := central P L)]
  · apply Finset.sum_le_sum
    intro i _
    split
    · exact le_rfl
    exact norm_nonneg _
  intro i hi
  refine if_neg fun h => hi (central_mem.mpr ⟨?_,h.2⟩)
  linarith [h.1,Nat.cast_nonneg (α := ℝ) L]

variable {ω : ℝ} {hw : Irrational ω}

def CentralLaw (h : SparsePairs hw) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ L : ℕ,
    h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) → ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 G)) ≤
        1+C*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)

def CentralThin (h : SparsePairs hw) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ L : ℕ,
    h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) → ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 G)) ≤
        1+C*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)

theorem CentralLaw.thin {h : SparsePairs hw} (a : CentralLaw h) : CentralThin h := by
  obtain ⟨t,C,ht,hC,ha⟩ := a
  refine ⟨t,C,ht,hC,?_⟩
  filter_upwards [ha] with j hj
  intro L hL hu G hp hg
  exact (projected_le_central ..).trans (hj L hL hu G hp hg)

end KAM.III
