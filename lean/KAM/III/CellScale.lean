import KAM.III.CellIBP
import KAM.III.CellGrid
import KAM.III.FlowThreshold
import KAM.III.LedgerRationalA

/-! Power accounting for nonstationary integrals on a single physical arc. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}


def fee : ℝ := 0.00000005

structure Large (p : ℝ) : Prop where
  small : Under p 1000000 fee

theorem large_late : ∀ᶠ p : ℝ in Filter.atTop, Large p :=
  (Under.late (by norm_num : (0:ℝ) ≤ 1000000) (by norm_num [fee] : 0 < fee)).mono
    fun _ h => ⟨h⟩

namespace Large
theorem one (h : Large p) : 1 ≤ p := h.small.one
theorem pos (h : Large p) : 0 < p := h.small.pos
theorem two (h : Large p) : Under p 2 fee := h.small.lower (by norm_num) (by norm_num)
theorem unit (h : Large p) : Under p 1 0 := ⟨h.one,zero_le_one,by rw [Real.rpow_zero]⟩
theorem power (h : Large p) (a : ℝ) : Under p (p^a) a := Under.power h.one a
theorem raise (h : Large p) (hab : a ≤ b) : p^a ≤ p^b :=
  Real.rpow_le_rpow_of_exponent_le h.one hab

theorem sum {ι : Type*} {J : Finset ι} {f : ι → ℝ}
    (h : Large p) (hJ : (J.card:ℝ) ≤ p^a) (hf : ∀ i ∈ J, f i ≤ p^b) :
    (∑ i ∈ J, f i) ≤ p^(a+b) := by
  rw [Real.rpow_add h.pos]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ (Real.rpow_nonneg h.pos.le _)

theorem arc_cost (hp : Large p) (ha : Weight A M) (hab : a ≤ b)
    (hm : M ≤ p^(0.52:ℝ)) (hq : 0.52 ≤ q) (hr : p^z ≤ r)
    (hlen : b-a ≤ p^(-0.49:ℝ)) (hh : ∀ x, HasDerivAt H (G x) x)
    (hg : ∀ x, HasDerivAt G (B x) x) (hc : Continuous B)
    (h₁ : ∀ x ∈ Set.Icc a b, r ≤ |G x|) (h₂ : ∀ x ∈ Set.Icc a b, |B x| ≤ p^q*r) :
    ‖∫ x in a..b, (A x:ℂ)*waveR (H x)‖ ≤ p^(q-0.489-z) := by
  have hr₀ := (Real.rpow_pos_of_pos hp.pos _).trans_le hr
  refine (ibp ha hab hr₀ hh hg hc h₁ h₂).trans ?_
  rw [show p^q*r/r^2 = p^q/r by field_simp,← add_div,← mul_div_assoc,
    div_mul_eq_mul_div,← add_div,mul_one]
  have hM := (hp.power q).lower ha.nonneg (hm.trans (hp.raise hq))
  have hl := (hp.power (-0.49)).lower (sub_nonneg.mpr hab) hlen
  have hu := ((hM.plus (hp.power q) hp.two).mul hl)
  have hv := (hp.two.plus hu hp.two).relax (show _ ≤ q-0.489 by
    unfold fee
    rw [max_self]
    apply add_le_of_le_sub_left
    exact max_le (by linarith) (by linarith))
  rw [Real.rpow_sub hp.pos]
  exact div_le_div₀ (Real.rpow_nonneg hp.pos.le _) hv.le (Real.rpow_pos_of_pos hp.pos _) hr

end Large
end KAM.III.Cells
