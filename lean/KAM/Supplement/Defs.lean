import KAM.III.Profile
import KAM.II.EffectiveBase
import KAM.II.ActualRecovery
import KAM.III.ProfileClusterAsymptotic

/-! The physical observation restrictions and the two different phase optimizations. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.III KAM.III.Profile
open Wiener (X)

def degree (d : ℕ) (p : Phase) : Prop := ∀ j : ℤ, d < j.natAbs → p.seq j = 0

def sparse (s : ℕ) (p : Phase) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ s ∧ ∀ q : ℕ, 0 < q → p.seq (q : ℤ) ≠ 0 → q ∈ S

def Zd (d : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ (b : ℤ) (p : Phase), degree d p ∧ B b p = z}

def Zsharp (s : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = z}

def band (m : ℕ) (g : X) : Prop := ∀ j : ℤ, m < j.natAbs → g.val j = 0

def avoid (P : ℕ) (g : X) : Prop :=
  ∀ j : ℤ, j ≠ 0 → g.val (j * (P : ℤ)) = 0

def early (P m : ℕ) (g : X) : Prop := band m g ∧ avoid P g

def lattice (P s : ℕ) (g : X) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ s ∧
    ∀ j : ℕ, 0 < j → g.val ((j : ℤ) * (P : ℤ)) ≠ 0 → j ∈ S

def low (P n : ℕ) (g : X) : Prop :=
  KAM.II.Sparse n (Wiener.proj ⌊(P : ℝ) ^ (0.8 : ℝ)⌋₊ g)

def few (P s : ℕ) (g : X) : Prop :=
  lattice P s g ∧ low P ⌊(10⁻¹ : ℝ)^6 * Real.log P⌋₊ g

def cut (P : ℕ) : ℕ := crossoverK P - 1

def rad (P : ℕ) : ℝ := crossoverT P

def scale (P Q : ℕ) : ℝ := rad P * (Q : ℝ) ^ (2 - r) / (4 * Real.pi ^ 2)

def riskJ (ω : ℝ) (P Q : ℕ) (ok : X → Prop) : ℝ :=
  KAM.II.actualJ ω r 0 (cut P) ok (rad P) / scale P Q

def riskB (ω : ℝ) (P Q : ℕ) (ok : X → Prop) : ℝ :=
  KAM.II.actualB ω r 0 (cut P) ok (rad P) / scale P Q


open Filter
open scoped Topology

def phaseRate (p : Phase) : ℝ := ∑' j : ℤ, |(j:ℝ)| * ‖p.seq j‖

def SparseOsc : Prop :=
  ∀ (s : ℕ) (p : ℕ → Phase) (D : ℕ → ℕ),
  (∀ n, sparse s (p n)) → (∀ n, degree (D n) (p n)) →
  (∀ n, 0 < phaseRate (p n)) →
  Tendsto (fun n => (D n:ℝ) / phaseRate (p n)) atTop (𝓝 0) →
  Tendsto (fun n => ⨆ b : ℤ, ‖unitCoeff (phaseExp (p n)) b‖) atTop (𝓝 0)

end KAM.Supplement
