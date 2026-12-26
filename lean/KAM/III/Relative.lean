import KAM.I.JetInverse
import KAM.I.NewtonCenter
import KAM.I.StripReciprocal

/-! Relative coordinates, without discarding their constant mode. -/
noncomputable section
namespace KAM.III.Relative
open KAM.I KAM.I.Strip KAM.I.Newton
open scoped ComplexConjugate

variable {ρ R : ℝ} {u v ξ ζ : Strip.Seq}

def IsChart (u v ξ : Strip.Seq) : Prop := ξ + compose u ξ = v

theorem IsChart.dist {w : Strip.Seq} (hf : IsChart u v ξ) (hg : IsChart u w ζ)
    (hp : 0 ≤ ρ) (hu : Mem (ρ+R) u) (hu' : Mem (ρ+R) (Coeff.diagonal mode u))
    (hd : size (ρ+R) (Coeff.diagonal mode u) ≤ 1/2)
    (hx : Mem ρ ξ) (hz : Mem ρ ζ) (hb : size ρ ξ ≤ R) (hc : size ρ ζ ≤ R) :
    size ρ (ξ-ζ) ≤ 2 * size ρ (v-w) := by
  unfold IsChart at hf hg
  have h₁ := (compose_on_ball hp hu hx hb).1
  have h₂ := (compose_on_ball hp hu hz hc).1
  have hl := (compose_diff hx hz hp hb hc hu hu').trans
    (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))
  have hh := (((hx.add h₁).1.sub (hz.add h₂).1).1.sub (h₁.sub h₂).1).2
  rw [show ξ + compose u ξ - (ζ + compose u ζ) - (compose u ξ - compose u ζ) =
    ξ-ζ by abel,hf,hg] at hh
  linarith

theorem chart (hp : 0 ≤ ρ) (hu : Mem (ρ+R) u)
    (hu' : Mem (ρ+R) (Coeff.diagonal mode u))
    (hd : size (ρ+R) (Coeff.diagonal mode u) ≤ 1/2)
    (hv : Mem ρ v) (hb : 2 * size ρ (v-u) ≤ R)
    (ur : RealSeq u) (vr : RealSeq v) :
    ∃ ξ, Mem ρ ξ ∧ size ρ ξ ≤ 2 * size ρ (v-u) ∧ RealSeq ξ ∧ IsChart u v ξ := by
  have hr : 0 ≤ R := (mul_nonneg (by norm_num) (size_nonneg _ _)).trans hb
  have hu₀ := (hu.restrict (le_add_of_nonneg_right hr)).1
  let T := fun x => v - compose u x
  have hm (x) (hx : Mem ρ x) (ha : size ρ x ≤ R) : Mem ρ (T x) ∧ size ρ (T x) ≤ R := by
    have h₁ := (compose_on_ball hp hu hx ha).1
    have h₀ := (size_zero ρ).le.trans hr
    have hl := (compose_diff hx (mem_zero ρ) hp ha h₀ hu hu').trans
      (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))
    rw [compose_zero hp hu₀,sub_zero] at hl
    have hs := ((hv.sub hu₀).1.sub (h₁.sub hu₀).1).2
    rw [sub_sub_sub_cancel_right] at hs
    exact ⟨(hv.sub h₁).1,hs.trans (by linarith)⟩
  have hl (x y) (hx : Mem ρ x) (hy : Mem ρ y) (ha : size ρ x ≤ R) (hc : size ρ y ≤ R) :
      size ρ (T x - T y) ≤ 1/2 * size ρ (x-y) := by
    unfold T
    rw [sub_sub_sub_cancel_left,← neg_sub (compose u x)]
    rw [size_neg]
    exact (compose_diff hx hy hp ha hc hu hu').trans
      (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))
  obtain ⟨x,hx,ha,he⟩ := fixed_point hr T hm hl
  have hfix : IsChart u v x := (eq_sub_iff_add_eq.mp he.symm)
  have h₀ : IsChart u u 0 := by unfold IsChart; rw [compose_zero hp hu₀,zero_add]
  have hh := hfix.dist h₀ hp hu hu' hd hx (mem_zero ρ) ha ((size_zero ρ).le.trans hr)
  rw [sub_zero] at hh
  obtain ⟨hy,hs⟩ := hx.reflect
  have hc := hs.le.trans ha
  have hfix' : IsChart u v (reflect x) := by
    apply (hy.add (compose_on_ball hp hu hy hc).1).1.eval_ext hv hp hp
    intro t
    have ht : |(t:ℂ).im| ≤ ρ := by simpa using hp
    have hq := congrArg (fun y => eval y t) (show x + compose u x = v from hfix)
    change eval (x+compose u x) t = eval v t at hq
    rw [hx.eval_add (compose_on_ball hp hu hx ha).1 ht,
      eval_compose hx (hu.restrict (add_le_add_right ha ρ)).1 ht] at hq
    rw [hy.eval_add (compose_on_ball hp hu hy hc).1 ht,
      eval_compose hy (hu.restrict (add_le_add_right hc ρ)).1 ht,eval_reflect]
    have he' := congrArg (fun z : ℂ => conj z) hq
    simp only [map_add,← ur.eval_conj,← vr.eval_conj,Complex.conj_ofReal] at he'
    exact he'
  have ht := hfix.dist hfix' hp hu hu' hd hx hy ha hc
  rw [sub_self,size_zero,mul_zero] at ht
  have href := sub_eq_zero.mp ((hx.sub hy).1.size_eq_zero ht)
  refine ⟨x,hx,hh,?_,hfix⟩
  intro i
  simpa [reflect] using congrFun href (-i)

theorem IsChart.eval {z : ℂ} (hf : IsChart u v ξ) (hz : |z.im| ≤ ρ)
    (hu : Mem (ρ+R) u) (hx : Mem ρ ξ) (hb : size ρ ξ ≤ R) :
    z + Strip.eval v z = z + Strip.eval ξ z + Strip.eval u (z + Strip.eval ξ z) := by
  unfold IsChart at hf
  rw [← hf,hx.eval_add (compose_on_ball ((abs_nonneg _).trans hz) hu hx hb).1 hz,
    eval_compose hx (hu.restrict (add_le_add_right hb ρ)).1 hz,add_assoc]

end KAM.III.Relative
