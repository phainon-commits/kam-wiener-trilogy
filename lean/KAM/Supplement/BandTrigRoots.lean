import KAM.Supplement.BandStrip
import KAM.Supplement.SlopePolynomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! A finite bound on the zeros of a trigonometric polynomial on one
period, obtained by clearing negative powers. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip Set
open scoped Polynomial

def bandTrigPoly (D : ℕ) (u : Strip.Seq) : ℂ[X] :=
  ∑ i ∈ Wiener.indices D, Polynomial.monomial ((i+D).toNat) (u i)

theorem bandTrigPoly_degree (D : ℕ) (u : Strip.Seq) :
    (bandTrigPoly D u).natDegree ≤ 2*D := by
  unfold bandTrigPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have h := (Wiener.mem_indices D i).mp hi
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem bandTrigPoly_eval (D : ℕ) (u : Strip.Seq) (x : ℝ) :
    (bandTrigPoly D u).eval (circleMap 0 1 (2*Real.pi*x)) = eval (bandCut D u) x*wave D x := by
  have he : eval (bandCut D u) x = ∑ i ∈ Wiener.indices D, u i*wave i x := by
    unfold eval
    rw [tsum_eq_sum (s:=Wiener.indices D)]
    · exact Finset.sum_congr rfl (fun i hi => by rw [bandCut,if_pos ((Wiener.mem_indices D i).mp hi)])
    · intro i hi
      rw [bandCut,if_neg (fun h => hi ((Wiener.mem_indices D i).mpr h)),zero_mul]
  rw [bandTrigPoly,Polynomial.eval_finsetSum,he,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := (Wiener.mem_indices D i).mp hi
  rw [Polynomial.eval_monomial,SparseSlope.circle_nat,
    show (((i+D).toNat:ℕ):ℤ)=i+D by omega,wave_add,mul_assoc]

theorem bandTrigRoots (D : ℕ) (u : Strip.Seq) :
    (∀ x : ℝ, eval (bandCut D u) x = 0) ∨
      ∃ T : Finset ℝ, T.card ≤ 2*D ∧ ∀ x ∈ Ioo (0:ℝ) 1, eval (bandCut D u) x=0 → x ∈ T := by
  classical
  let p := bandTrigPoly D u
  by_cases hp : p = 0
  · left
    intro x
    have h := bandTrigPoly_eval D u x
    change p.eval _ = _ at h
    rw [hp,Polynomial.eval_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (by
      have hh := wave_real x (D:ℤ)
      exact norm_pos_iff.mp (by rw [hh]; norm_num))
  · right
    let S := {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ eval (bandCut D u) x=0}
    let g (x : ℝ) := circleMap 0 1 (2*Real.pi*x)
    have hgi : InjOn g S := by
      have h := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
        (a := 0) (b := 2*Real.pi) (by rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)])
      rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)] at h
      intro x hx y hy hxy
      have hx' : 2*Real.pi*x ∈ Ioc (0:ℝ) (2*Real.pi) := ⟨mul_pos (by positivity) hx.1.1,
        mul_le_of_le_one_right (by positivity) hx.1.2.le⟩
      have hy' : 2*Real.pi*y ∈ Ioc (0:ℝ) (2*Real.pi) := ⟨mul_pos (by positivity) hy.1.1,
        mul_le_of_le_one_right (by positivity) hy.1.2.le⟩
      exact mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) (h hx' hy' hxy)
    have hsub : g '' S ⊆ (p.roots.toFinset : Set ℂ) := by
      rintro z ⟨x,hx,rfl⟩
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hp).mpr
      change p.eval (circleMap 0 1 (2*Real.pi*x)) = 0
      rw [show p.eval (circleMap 0 1 (2*Real.pi*x)) = _ from bandTrigPoly_eval D u x,hx.2,zero_mul]
    have hSf : S.Finite := Set.Finite.of_finite_image
      ((p.roots.toFinset.finite_toSet).subset hsub) hgi
    let T := hSf.toFinset
    have hCard : T.card ≤ p.roots.toFinset.card := by
      have hMap : T.image g ⊆ p.roots.toFinset := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact hsub ⟨x,hSf.mem_toFinset.mp hx,rfl⟩
      rw [← Finset.card_image_of_injOn (s := T) (f := g)
        (fun x hx y hy hxy => hgi (hSf.mem_toFinset.mp hx) (hSf.mem_toFinset.mp hy) hxy)]
      exact Finset.card_le_card hMap
    exact ⟨T,hCard.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (bandTrigPoly_degree D u))),
      fun x hx hz => hSf.mem_toFinset.mpr ⟨hx,hz⟩⟩

end KAM.Supplement
