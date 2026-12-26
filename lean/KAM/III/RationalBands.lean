import KAM.III.SignedTaylorCuts
import KAM.III.RationalCenter

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def rationalBandCuts (p : ℝ[X]) (B t : ℝ) : Finset ℝ :=
  rootCuts (p-C (B-t)) ∪ rootCuts (p-C (B+t))

theorem rationalBandCuts_card (p : ℝ[X]) (B t : ℝ) :
    (rationalBandCuts p B t).card ≤ 2*p.natDegree := by
  have h₁ (r : ℝ) : (rootCuts (p-C r)).card ≤ p.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    exact (natDegree_sub_le_of_le (p := p) (q := C r) le_rfl
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le p.natDegree))
  exact (Finset.card_union_le _ _).trans (by linarith [h₁ (B-t),h₁ (B+t)])

theorem rationalBand_on_component {p : ℝ[X]} {B t a b : ℝ}
    (h : ∀ x ∈ Icc a b, x ∉ rationalBandCuts p B t) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |p.eval x-B| ≤ t ↔ |p.eval y-B| ≤ t := by
  have hThreshold (c : ℝ) (hr : rootCuts (p-C c) ⊆ rationalBandCuts p B t) :
      (p.eval x ≤ c ↔ p.eval y ≤ c) ∧ (c ≤ p.eval x ↔ c ≤ p.eval y) := by
    by_cases hc : p-C c=0
    · have H (v : ℝ) : p.eval v=c := by
        have e := congrArg (Polynomial.eval v) hc
        simpa [sub_eq_zero] using e
      simp [H]
    have hn (v : ℝ) (hv : v ∈ Icc a b) : p.eval v ≠ c := by
      intro H
      exact h v hv (hr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc).mpr
        (by simp [H]))))
    obtain H|H := poly_root_free_sign (p := p-C c) (fun v hv hv' => h v hv (hr hv'))
    · have Hx : p.eval x ≤ c := by simpa [sub_nonpos] using H x hx
      have Hy : p.eval y ≤ c := by simpa [sub_nonpos] using H y hy
      simp [Hx,Hy,(Hx.lt_of_ne (hn x hx)).not_ge,(Hy.lt_of_ne (hn y hy)).not_ge]
    · have Hx : c ≤ p.eval x := by simpa [sub_nonneg] using H x hx
      have Hy : c ≤ p.eval y := by simpa [sub_nonneg] using H y hy
      simp [Hx,Hy,(Hx.lt_of_ne (hn x hx).symm).not_ge,(Hy.lt_of_ne (hn y hy).symm).not_ge]
  have hlo := hThreshold (B-t) (by unfold rationalBandCuts; exact subset_union_left)
  have hhi := hThreshold (B+t) (by unfold rationalBandCuts; exact subset_union_right)
  rw [abs_le,abs_le]
  constructor <;> intro H
  · have H₁ := hlo.2.mp (show B-t ≤ p.eval x by linarith [H.1])
    have H₂ := hhi.1.mp (show p.eval x ≤ B+t by linarith [H.2])
    exact ⟨by linarith,by linarith⟩
  · have H₁ := hlo.2.mpr (show B-t ≤ p.eval y by linarith [H.1])
    have H₂ := hhi.1.mpr (show p.eval y ≤ B+t by linarith [H.2])
    exact ⟨by linarith,by linarith⟩

theorem rationalBands_disjoint {B Z t : ℝ} {f : ℝ → ℝ} (h : 2*t < |B-Z|) :
    Disjoint {x | |f x-B| ≤ t} {x | |f x-Z| ≤ t} := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have H := abs_sub_le B (f x) Z
  rw [abs_sub_comm B (f x)] at H
  linarith only [h,H,show |f x-B| ≤ t from hx,show |f x-Z| ≤ t from hy]

end KAM.III
