import KAM.I.JetFourier
import KAM.I.StripFixed

/-! Reflection preserves the analytic contraction that inverts a small lift. -/
namespace KAM.I.Strip
open scoped ComplexConjugate
variable {ρ R : ℝ} {f g w : Seq}

theorem Mem.reflect (hf : Mem ρ f) :
    Mem ρ (Strip.reflect f) ∧ size ρ (Strip.reflect f) = size ρ f := by
  have hm : mass ρ (Strip.reflect f) = fun i => mass ρ f ((Equiv.neg ℤ) i) := by
    funext i
    simp [mass,Strip.reflect]
  unfold Mem size
  rw [hm]
  exact ⟨(Equiv.neg ℤ).summable_iff.mpr hf.summable,(Equiv.neg ℤ).tsum_eq _⟩

theorem RealSeq.eval_conj (hf : RealSeq f) (z : ℂ) :
    eval f (conj z) = conj (eval f z) := by
  have h : reflect f = f := by funext i; simp [reflect,hf i]
  simpa only [h] using eval_reflect_complex f z

theorem Mem.size_eq_zero (hf : Mem ρ f) (h : size ρ f ≤ 0) : f = 0 := by
  funext i
  have he := (hf.coeff i).trans h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he (weight_pos _ _))

theorem inverse_real (hp : 0 ≤ ρ) (hw : Mem (ρ+R) w)
    (hw' : Mem (ρ+R) (Coeff.diagonal mode w)) (hb : size (ρ+R) w ≤ R)
    (hd : size (ρ+R) (Coeff.diagonal mode w) ≤ 1/2) (hr : RealSeq w) :
    ∃ v, Mem ρ v ∧ size ρ v ≤ R ∧ RealSeq v ∧
      ∀ x : ℝ, x + eval v x - eval w (x + eval v x) = (x:ℂ) := by
  obtain ⟨v,hv,hb',hfix,he⟩ := inverse_strip hp hw hw' hb hd
  have hvR := hb'.trans hb
  obtain ⟨hm,hsize⟩ := hv.reflect
  have hrR := hsize.le.trans hvR
  have hfix' : compose w (reflect v) = reflect v := by
    apply (compose_on_ball hp hw hm hrR).1.eval_ext hm hp hp
    intro x
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
    rw [eval_compose hm (hw.restrict (add_le_add_right hrR ρ)).1 hx,eval_reflect]
    have he' : eval w (x + eval v x) = eval v x := by
      rw [← eval_compose hv (hw.restrict (add_le_add_right hvR ρ)).1 hx,hfix]
    have hq := hr.eval_conj (x+eval v x)
    rw [map_add, Complex.conj_ofReal, he'] at hq
    exact hq
  have h := compose_diff hv hm hp hvR hrR hw hw'
  rw [hfix,hfix'] at h
  have h0 := h.trans (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))
  have href := sub_eq_zero.mp ((hv.sub hm).1.size_eq_zero (by linarith))
  refine ⟨v,hv,hvR,?_,fun x => (he x (by simpa using hp)).2⟩
  intro i
  simpa [reflect] using congrFun href (-i)

end KAM.I.Strip
