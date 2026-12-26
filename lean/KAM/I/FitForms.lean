import KAM.I.FitShellData
import KAM.I.JetHomogeneous

/-! Finite forms are enough for fitting. A global bounded homogeneous
extension is needed only for the Taylor statement. -/
open Filter Topology
namespace KAM.I.Fit
open Grid
open Wiener (X indices proj)
open Jet (Forms Extends unpack formal)

def FiniteForms (ω r s : ℝ) : Prop :=
  ∀ N j : ℕ, 0 < j → ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
    ∀ x, unpack s (A (fun _ => x)) = formal ω (indices N) (unpack r (proj N x)) j j

variable {ω r s : ℝ}

theorem sections (hs : 0 ≤ s) (m : ℕ) :
    ∃ P, Section m ω r s P ∧ ∀ n, DegreeLE m (P n) := by
  have ha (n : ℕ) : ∃ A : Forms, (∀ x, diag A x 0 = 0) ∧
      ∀ j, 0 < j → ∀ x, unpack s (diag A x j) =
        formal ω (indices (band n)) (unpack r (pref n x)) j j := by
    have hj (j : ℕ) : ∃ B : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
        (j = 0 → B = 0) ∧ (0 < j → ∀ x, unpack s (B (fun _ => x)) =
          formal ω (indices (band n)) (unpack r (pref n x)) j j) := by
      rcases Nat.eq_zero_or_pos j with rfl|hp
      · exact ⟨0,fun _ => rfl,fun e => False.elim (by omega)⟩
      · obtain ⟨B,hB⟩ := Jet.finite_homogeneous ω r s hs (band n) j hp
        exact ⟨B,fun e => False.elim (hp.ne' e),fun _ x => by rw [pref_eq,hB]⟩
    choose A hA hB using hj
    exact ⟨A,fun x => by rw [diag,hA 0 rfl];rfl,hB⟩
  choose A hz he using ha
  let P := fun n x => ∑ j ∈ Finset.range (m+1), diag (A n) x j
  refine ⟨P,⟨?_,?_⟩,fun n => ⟨A n,fun _ => rfl⟩⟩
  · intro x
    apply Finset.sum_eq_zero
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact hz _ _
    apply Jet.unpack_inj s
    have h0 : unpack r (pref 0 x) = 0 := by rw [show pref 0 x = 0 by rfl,map_zero]
    rw [he _ _ hj,h0,map_zero]
    exact Jet.iterate_zero_input _ _ _ _ _
  · intro i x
    exact ⟨fun j => diag (A i) x (j+1),forms_row _ m (hz i) x,
      fun j _ => he i _ (Nat.succ_pos j) x⟩

theorem global_section {A : Forms} {m : ℕ} (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ m → Extends ω r s j (fun x => diag A x j)) :
    Section m ω r s (fun n x => ∑ j ∈ Finset.range (m+1), diag A (pref n x) j) := by
  constructor
  · intro x
    apply Finset.sum_eq_zero
    intro j _
    rw [show pref 0 x = 0 by rfl]
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact hz 0
    · exact Jet.diag_zero A j hj
  · intro n x
    refine ⟨fun j => diag A (pref n x) (j+1),?_,?_⟩
    · intro z
      rw [map_smul]
      exact forms_row A m hz _ z
    · intro j hj
      rw [pref_eq]
      exact he (j+1) (by omega) hj (band n) _ (Jet.proj_support _ _ _)

end KAM.I.Fit
