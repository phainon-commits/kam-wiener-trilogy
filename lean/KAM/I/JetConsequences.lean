import KAM.I.JetUniform

/-! Extracting the coefficient threshold at arbitrary nonnegative weights
from a bound with the sharp arithmetic exponent. -/
noncomputable section
namespace KAM.I.Jet
open Strip Filter Topology
open Wiener (X)

def BoundedCoefficient (ω r s : ℝ) (j : ℕ) : Prop :=
  ∃ P : X → X, PolynomialRow j P ∧ Extends ω r s j P

def Criterion (ω r s : ℝ) (n : ℕ) : Prop :=
  BddAbove (Set.range (Envelope.H n (K ω (r-s))))

variable {ω r s τ : ℝ} {n j : ℕ} {P : X → X}

theorem BoundedCoefficient.necessary (h : BoundedCoefficient ω r s (n+1))
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) : Criterion ω r s n := by
  obtain ⟨_,hp,he⟩ := h
  obtain ⟨_,hb⟩ := hp.bounded
  exact he.bounded_kernel hw hr hs hb

theorem RowResult.coefficient (h : RowResult ω r s n P) : BoundedCoefficient ω r s (n+1) :=
  ⟨P,h.1,h.2.1⟩

theorem Criterion.row (h : Criterion ω r s n) (hw : Irrational ω)
    (u : ∀ τ : ℝ, 1 ≤ τ → UniformRows τ s n) :
    ∃ Q : X → X, RowResult ω r s n Q := by
  obtain ⟨ht,hg,_,he⟩ := arithmetic_index hw h
  obtain ⟨_,_,hh⟩ := u _ ht
  obtain ⟨Q,hQ,_⟩ := hh ω hw hg
  exact ⟨Q,by rwa [← he] at hQ⟩

theorem UniformRows.index_bound (h : UniformRows τ s n) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω r : ℝ, Irrational ω → τ = (r-s-n)/2 →
      Criterion ω r s n → 1 ≤ τ ∧ 0 < gamma ω τ ∧
      ∃ Q : X → X, RowResult ω r s n Q ∧
        polyNorm Q ≤ C*((gamma ω τ)⁻¹)^(2*(n+1)) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC,fun ω r hw he hb => ?_⟩
  subst τ
  obtain ⟨ht,hg,_,hr⟩ := arithmetic_index hw hb
  obtain ⟨Q,hQ,hu⟩ := hf ω hw hg
  exact ⟨ht,hg,Q,by rwa [← hr] at hQ,hu⟩

theorem Criterion.of_bounded_values (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ∃ F : X → X, Extends ω r s (n+1) F ∧ ∃ B : ℝ, ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ B) :
    Criterion ω r s n := by
  obtain ⟨_,he,_,hb⟩ := h
  exact he.bounded_kernel hw hr hs hb

end KAM.I.Jet
