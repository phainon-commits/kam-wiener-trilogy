import KAM.I.JetCompact
import KAM.I.JetSharp
import KAM.I.JetSymmetric

/-! The coefficient criterion in the paper's symmetric polynomial class.
All suprema are taken on the closed unit ball. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid Filter Topology
open Wiener (X)

def PolynomialRow (j : ℕ) (Q : X → X) : Prop :=
  ∃ A : Form X X j, Symmetric A ∧ ∀ x, Q x = A (fun _ => x)

def RowResult (ω r s : ℝ) (n : ℕ) (Q : X → X) : Prop :=
  PolynomialRow (n+1) Q ∧ Extends ω r s (n+1) Q ∧ Continuous Q ∧
    (∀ U, Continuous U → Extends ω r s (n+1) U → U = Q) ∧
    TailComparison ω r s n Q ∧
    (IsCompact (closure (Q '' {x | ‖x‖ ≤ 1})) ↔
      Tendsto (Envelope.H n (K ω (r-s))) atTop (𝓝 0))

variable {ω r s τ : ℝ} {n : ℕ} {Q : X → X}

theorem form_bound (A : Form X X n) (x : X) (hx : ‖x‖ ≤ 1) :
    ‖A (fun _ => x)‖ ≤ ‖A‖ := by
  refine (A.le_opNorm _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right A.opNorm_nonneg (pow_le_one₀ (norm_nonneg _) hx)

theorem PolynomialRow.bounded (h : PolynomialRow n Q) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ 1 → ‖Q x‖ ≤ C := by
  obtain ⟨A,_,he⟩ := h
  exact ⟨‖A‖,fun x hx => by rw [he]; exact form_bound A x hx⟩

theorem PolynomialRow.continuous (h : PolynomialRow n Q) : Continuous Q := by
  obtain ⟨A,_,he⟩ := h
  rw [funext he]
  exact A.cont.comp (continuous_pi fun _ => continuous_id)

theorem form_polynomial (A : Form X X n) :
    PolynomialRow n (fun x => A (fun _ => x)) :=
  ⟨sym A,symmetric_sym A,fun x => (sym_diagonal A x).symm⟩

theorem polynomial_result (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : PolynomialRow (n+1) Q) (he : Extends ω r s (n+1) Q)
    (ht : TailBound ω r s n Q) : RowResult ω r s n Q := by
  obtain ⟨_,hb⟩ := hp.bounded
  exact ⟨hp,he,hp.continuous,fun U hu he' => extension_unique hu hp.continuous he' he,
    he.tail_comparison hw hr hs ht,he.compact_iff hw hr hs hb ht⟩

theorem arithmetic_index (hw : Irrational ω)
    (hb : BddAbove (Set.range (Envelope.H n (K ω (r-s))))) :
    let τ := (r-s-(n:ℝ))/2
    1 ≤ τ ∧ 0 < gamma ω τ ∧ dioph ω τ (gamma ω τ) ∧ r = 2*τ + n + s := by
  intro τ
  have he : 2*τ = r-s-(n:ℝ) := by unfold τ; ring
  have hh : BddAbove (Set.range (K ω (2*τ))) := by rwa [he,← H_eq_K]
  have hγ := gamma_pos_of_bdd hw hh
  exact ⟨(dioph_gamma ω τ).exponent hγ,hγ,dioph_gamma _ _,by linarith⟩

theorem unit_polyNorm (A : Form X X n) : polyNorm (fun x => A (fun _ => x)) ≤ ‖A‖ :=
  polyNorm_le (form_bound A)

theorem sharp_polyNorm (τ r : ℝ) (hτ : 1 ≤ τ) (hr : 0 ≤ r) (n : ℕ) :
    Tendsto (fun m : ℕ => gamma (nearZero m) τ) atTop (𝓝 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m →
      Irrational (nearZero m) ∧ 0 < gamma (nearZero m) τ ∧
      ∀ s : ℝ, 0 ≤ s → ∀ P, PolynomialRow (n+1) P → Extends (nearZero m) r s (n+1) P →
        c * ((gamma (nearZero m) τ)⁻¹)^(2*(n+1)) ≤ polyNorm P := by
  obtain ⟨ht,c,hc,x,hx,h⟩ := sharp_real τ r hτ hr n
  refine ⟨ht,c,hc,fun m hm => ?_⟩
  obtain ⟨hw,hγ,hu⟩ := h m hm
  refine ⟨hw,hγ,fun s hs P hp he => ?_⟩
  obtain ⟨_,hb⟩ := hp.bounded
  exact (hu s hs P he).trans (le_polyNorm hb hx)

end KAM.I.Jet
