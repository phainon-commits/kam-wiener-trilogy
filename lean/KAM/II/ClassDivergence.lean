import KAM.II.FixedClass
import KAM.II.ArithmeticBase
import KAM.II.JumpObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace KAM.II
open I Filter Topology

def ClassDiverges (ω r s : ℝ) : Prop :=
  ∃ N : ℕ → ℕ, ∃ t : ℕ → ℝ, (∀ j, 0 < t j) ∧
    Tendsto N atTop atTop ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun j => actualJ ω r s (N j) (fun _ => True) (t j) /
      (t j * rho ω (r-s) (N j))) atTop atTop

theorem class_fixed_of_uniform {τ γ r s : ℝ} (hu : UniformLinear τ γ r s)
    {ω : ℝ} (a : Assumptions ω τ γ r s) :
    LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t) := by
  obtain ⟨t₀,B,ht₀,hB,h⟩ := hu
  refine ⟨t₀,B,ht₀,hB,?_⟩
  intro N t ht hsmall
  obtain ⟨hl,hm,hr⟩ := h a N ht hsmall
  exact ⟨hl,hm.trans hr⟩

theorem class_sandwich_of_uniform {τ γ r s ω : ℝ} (hu : UniformEstimate τ γ r s)
    (a : Assumptions ω τ γ r s) :
    Fixed.Sandwich ω (r-s) r (fun N t => actualJ ω r s N (fun _ => True) t) := by
  obtain ⟨t₀,B,ht₀,hB,h⟩ := hu
  refine ⟨t₀,B,ht₀,hB,?_⟩
  intro N w t ht hsmall
  obtain ⟨hl,hm,hr⟩ := h a w ht hsmall
  exact ⟨hl,hm.trans hr⟩

theorem class_diverges_of_obstruction {ω τ γ r s : ℝ} (a : Assumptions ω τ γ r s)
    (hu : UniformEstimate τ γ r s) (ho : ¬ Fixed.test a.irr (r-s) r) :
    ClassDiverges ω r s := by
  obtain ⟨t₀,B,ht₀,hB,h⟩ := hu
  let e := min t₀ 1
  have he : 0 < e := lt_min ht₀ zero_lt_one
  let t : ℕ → ℝ := fun j => e * ((j:ℝ)+1)⁻¹
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have htE (j : ℕ) : t j ≤ e := by
    unfold t
    exact mul_le_of_le_one_right he.le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hex (j : ℕ) : ∃ N : ℕ, j ≤ N ∧ (j:ℝ) ≤
      actualJ ω r s N (fun _ => True) (t j)/(t j*rho ω (r-s) N) := by
    let L := ((j:ℝ)+1)*Fixed.growth γ
    have hL : 0 < L := mul_pos (by positivity) (Fixed.growth_pos γ)
    let C := max (max 1 (gainCost (r-s)*Real.sqrt L)) (B*(j:ℝ))
    have hC : 0 < C := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    have hviol : ∃ (N : ℕ) (w : Window ω N),
        C*rho ω (r-s) N < w.envelope (r-s) (t j) (w.baseWeight r) := by
      by_contra! hall
      exact ho (Fixed.necessary a.irr a (ht j) hC (fun {N} w => hall N w))
    obtain ⟨N,w,hw⟩ := hviol
    refine ⟨N,?_,?_⟩
    · by_contra! hn
      have hNj : (N:ℝ)+1 ≤ (j:ℝ)+1 := by
        have hh : (N:ℝ) ≤ j := Nat.cast_le.mpr hn.le
        linarith only [hh]
      have hbound : ((N:ℝ)+1)*w.baseWeight r ≤ L*(w.P:ℝ)^2 := by
        calc
          _ ≤ ((j:ℝ)+1)*(Fixed.growth γ*w.P) :=
            mul_le_mul hNj (w.base_growth a) (w.baseWeight_pos r).le (by positivity)
          _ = L*w.P := by unfold L; ring
          _ ≤ _ := by
            have hP : (1:ℝ) ≤ w.P := Nat.one_le_cast.mpr w.u.hq
            exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hP) w.Ppos.le]) hL.le
      have hz := w.cost_limit a ((htE j).trans (min_le_right _ _)) hL
        (w.baseWeight_pos r).le hbound
      exact (not_lt_of_ge (hz.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (a.rho_pos N).le))) hw
    · have hz := (h a w (ht j) ((htE j).trans (min_le_left _ _))).1
      have hden := mul_pos (ht j) (a.rho_pos N)
      apply (le_div_iff₀ hden).2
      apply le_of_mul_le_mul_left _ hB
      calc
        _ = t j * ((B*(j:ℝ))*rho ω (r-s) N) := by ring
        _ ≤ t j * (C*rho ω (r-s) N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (a.rho_pos N).le) (ht j).le
        _ ≤ _ := (mul_le_mul_of_nonneg_left hw.le (ht j).le).trans hz
  choose N hN hratio using hex
  refine ⟨N,t,ht,tendsto_atTop_mono hN tendsto_id,?_,?_⟩
  · have hnat : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j => by linarith) tendsto_natCast_atTop_atTop
    simpa only [t,mul_zero,Pi.inv_apply] using (hnat.inv_tendsto_atTop.const_mul e)
  · exact tendsto_atTop_mono hratio tendsto_natCast_atTop_atTop

theorem class_negative {τ r s : ℝ} (ht : 1 ≤ τ) (hr : 2*τ+1 ≤ r)
    (hs : 0 ≤ s) (ha : 2*τ ≤ r-s) (hf : ¬ClassTest.criterion τ r s)
    (hu : UniformEstimate τ 1 r s) :
    ∃ ω : ℝ, ∃ _a : Assumptions ω τ 1 r s,
      ¬ LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t) ∧
        ClassDiverges ω r s := by
  obtain ⟨ω,a,ho⟩ := Jump.class_obstruction ht hr hs ha hf
  exact ⟨ω,a,fun hl => ho (Fixed.necessary_law a.irr a (class_sandwich_of_uniform hu a) hl),
    class_diverges_of_obstruction a hu ho⟩

end KAM.II


