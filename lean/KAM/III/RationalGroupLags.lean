import KAM.III.RationalLabelIndex
import KAM.III.RationalFinalPartition

noncomputable section
namespace KAM.III
open Classical Finset

def rationalGroupShifts (P U ν : ℕ) (R w T ell : ℝ) (i : Fin 8) (g : ℤ×ℤ) : Finset ℤ :=
  ((Cells.nearby P U ν R w).filter (rationalFinalChoice P U T ell w i ν)).filter
    (fun j => rationalLabelGroup P U T (rationalLabel ν j)=g)

def rationalGroupLags (P U D : ℕ) (R w T ell : ℝ) (i : Fin 8) (g : ℤ×ℤ)
    (Q : Finset ℚ) : Finset (ℕ×ℚ) :=
  (Finset.Ico 1 D).biUnion (fun ν =>
    ((rationalGroupShifts P U ν R w T ell i g).image (fun j => (ν,rationalLabel ν j))).filter
      (fun q => q.2∈Q))

theorem rational_groupLags_mem {P U D ν : ℕ} {R w T ell : ℝ} {i : Fin 8}
    {g : ℤ×ℤ} {Q : Finset ℚ} {q : ℚ} :
    (ν,q)∈rationalGroupLags P U D R w T ell i g Q ↔
      ν∈Finset.Ico 1 D ∧ q∈Q ∧ q.den ∣ ν ∧
        rationalLabelIndex ν q∈rationalGroupShifts P U ν R w T ell i g := by
  constructor
  · intro h
    obtain ⟨l,hl,hq⟩ := mem_biUnion.mp h
    obtain ⟨hq₀,hQ⟩ := mem_filter.mp hq
    obtain ⟨j,hj,h⟩ := mem_image.mp hq₀
    have hL : l=ν := congrArg Prod.fst h
    have hR₀ : rationalLabel l j=q := congrArg Prod.snd h
    subst l
    refine ⟨hl,hQ,hR₀ ▸ rationalLabel_den ν j,?_⟩
    rw [← hR₀,rationalLabelIndex_rationalLabel (mem_Ico.mp hl).1]
    exact hj
  · rintro ⟨hν,hQ,hden,hj⟩
    refine mem_biUnion.mpr ⟨ν,hν,mem_filter.mpr ⟨?_,hQ⟩⟩
    exact mem_image.mpr ⟨rationalLabelIndex ν q,hj,
      Prod.ext rfl (rationalLabel_rationalLabelIndex (mem_Ico.mp hν).1 q hden)⟩

theorem rational_group_shift_label_sum {P U D ν : ℕ} {R w T ell : ℝ} {i : Fin 8}
    {g : ℤ×ℤ} {Q : Finset ℚ} (hν : ν∈Finset.Ico 1 D) (F : ℤ → ℂ) :
    (∑ j ∈ (rationalGroupShifts P U ν R w T ell i g).filter (fun j => rationalLabel ν j∈Q), F j) =
      ∑ q ∈ (rationalGroupLags P U D R w T ell i g Q).filter (fun q => q.1=ν),
        F (rationalLabelIndex ν q.2) := by
  apply sum_bij (fun j _ => (ν,rationalLabel ν j))
  · intro j hj
    have hj' := mem_filter.mp hj
    exact mem_filter.mpr ⟨rational_groupLags_mem.mpr ⟨hν,hj'.2,rationalLabel_den ν j,by
      rw [rationalLabelIndex_rationalLabel (mem_Ico.mp hν).1]; exact hj'.1⟩,rfl⟩
  · intro j _ k _ h
    exact rationalLabel_inj_of_pos ν (mem_Ico.mp hν).1 (congrArg Prod.snd h)
  · rintro ⟨l,q⟩ h
    obtain ⟨hl,hEq⟩ := mem_filter.mp h
    change l=ν at hEq
    subst l
    obtain ⟨_,hQ,hden,hj⟩ := rational_groupLags_mem.mp hl
    have H := rationalLabel_rationalLabelIndex (mem_Ico.mp hν).1 q hden
    exact ⟨rationalLabelIndex ν q,mem_filter.mpr ⟨hj,H.symm ▸ hQ⟩,Prod.ext rfl H⟩
  · intro j _
    rw [rationalLabelIndex_rationalLabel (mem_Ico.mp hν).1]

end KAM.III
