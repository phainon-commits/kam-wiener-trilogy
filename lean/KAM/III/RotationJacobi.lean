import KAM.III.RotationTail

/-! The normalized response divided by the physical slope, together with
its exact one-inverse rotation difference. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

def edgeDifference (ω : ℝ) (g : Seq) : Seq := translate ω g - g

def tangentialVelocity (ω : ℝ) (u b G : Seq) : Seq :=
  let a := slope u
  let z := solveMinus ω (conv a G)
  let w := solvePlus ω (adjusted b z)
  w - (conv a w 0) • unit

theorem tangentialVelocity_column {ω : ℝ} {u b G : Seq} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ha : Mem ρ (slope u))
    (hw : Mem ρ (solvePlus ω (adjusted b (solveMinus ω (conv (slope u) G))))) :
    JacobiResponse ω u b G = conv (slope u) (tangentialVelocity ω u b G) := by
  unfold JacobiResponse tangentialVelocity centeredProduct
  let a := slope u
  let w := solvePlus ω (adjusted b (solveMinus ω (conv a G)))
  change conv a w - (conv a w 0) • a = conv a (w - (conv a w 0) • unit)
  have h : Mem ρ w := hw
  rw [conv_comm a (w - (conv a w 0) • unit), h.sub_conv ((unit_mem ρ).scale _).1 ha hρ,
    scale_conv, show conv unit (slope u) = slope u from unit_conv _]
  change _ = conv w a - conv a w 0 • a
  rw [conv_comm w a]

private theorem edgeDifference_const (ω : ℝ) (w : Seq) (c : ℂ) :
    edgeDifference ω (w-c • unit) = edgeDifference ω w := by
  funext i
  by_cases hi : i=0
  · simp [hi,edgeDifference,translate,wave,mode]
  · simp only [edgeDifference,Pi.sub_apply,translate,Pi.smul_apply,unit,spike,if_neg hi,
      smul_zero,sub_zero]

theorem tangentialVelocity_bounds {ω τ γ ρ σ J M : ℝ} {u b G : Seq}
    (hd : dioph ω τ γ) (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hρ : 2*σ < ρ) (hρ' : ρ ≤ 1)
    (hc : SingleCost ω σ J)
    (ha : Mem ρ (slope u)) (ha' : size ρ (slope u) ≤ 2)
    (hb : Mem ρ b) (hb' : size ρ b ≤ 2) (hb₀ : 1/2 ≤ ‖b 0‖)
    (hInv : conv (jacobi ω u) b = unit) (hJac : Mem ρ (jacobi ω u))
    (hG : Mem ρ G) (hG' : SupBound ρ M G) :
    Mem (ρ-σ-σ) (tangentialVelocity ω u b G) ∧
    size (ρ-σ-σ) (tangentialVelocity ω u b G) ≤ 60*J^2*M ∧
    Mem (ρ-σ) (edgeDifference ω (tangentialVelocity ω u b G)) ∧
    size (ρ-σ) (edgeDifference ω (tangentialVelocity ω u b G)) ≤ 20*J*M ∧
    JacobiResponse ω u b G = conv (slope u) (tangentialVelocity ω u b G) := by
  let a := slope u
  let z := solveMinus ω (conv a G)
  let w := solvePlus ω (adjusted b z)
  have hp : 0 ≤ ρ := by linarith
  have hps : 0 ≤ ρ-σ := by linarith
  have hpss : 0 ≤ ρ-σ-σ := by linarith
  have hh := (ha.product hG hp).1
  have hsource (x : ℂ) (hx : |x.im| < ρ) : ‖eval (conv a G) x‖ ≤ 2*M := by
    rw [ha.eval_conv hG hx.le,norm_mul]
    exact mul_le_mul ((ha.eval_bound hx.le).trans ha') (hG' x hx) (norm_nonneg _) (by norm_num)
  have hz := (hh.solve_minus hσ hτ hγ hd).1
  have hz' := (hc (by linarith) hρ' hh hsource).2
  obtain ⟨y,c,hy,hy',he,hy₀,_⟩ := obstruction hps (hJac.restrict (by linarith)).1
    (hb.restrict (by linarith)).1 hInv ((hb.restrict (by linarith)).2.trans hb') hb₀ hz
  rw [he] at hy hy' hy₀
  have hyb : size (ρ-σ) (adjusted b z) ≤ 20*J*M :=
    (hy'.trans (mul_le_mul_of_nonneg_left hz' (by norm_num))).trans_eq (by ring)
  have hys : SupBound (ρ-σ) (20*J*M) (adjusted b z) :=
    fun x hx => (hy.eval_bound hx.le).trans hyb
  obtain ⟨hw,_,hwe,_⟩ := hy.solve_plus hσ hτ hγ hd
  have hw' := (hc (by linarith) (by linarith) hy hys).1
  have hEdge : edgeDifference ω (tangentialVelocity ω u b G) = adjusted b z := by
    change edgeDifference ω (w-(conv a w 0) • unit) = _
    rw [edgeDifference_const]
    change translate ω w - w = _
    rw [hwe]
    funext i
    by_cases hi : i=0
    · simpa [Coeff.removeMean,hi] using hy₀.symm
    · simp [Coeff.removeMean,hi,z,a]
  have har : Mem (ρ-σ-σ) a := (ha.restrict (by linarith)).1
  have har' : size (ρ-σ-σ) a ≤ 2 := (ha.restrict (by linarith)).2.trans ha'
  have hwc := har.product hw hpss
  have hwm : ‖conv a w 0‖ ≤ 2*size (ρ-σ-σ) w :=
    hwc.1.mean_bound.trans (hwc.2.trans (mul_le_mul_of_nonneg_right har' (size_nonneg _ _)))
  have hunit := (unit_mem (ρ-σ-σ)).scale (conv a w 0)
  have hvel := hw.sub hunit.1
  refine ⟨hvel.1,hvel.2.trans ?_,hEdge ▸ hy,hEdge ▸ hyb,
    tangentialVelocity_column hpss har hw⟩
  rw [hunit.2,unit_size,mul_one]
  refine (add_le_add le_rfl hwm).trans ?_
  exact ((by ring : (size (ρ-σ-σ) w + 2*size (ρ-σ-σ) w) =
      3*size (ρ-σ-σ) w) ▸ (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 3))).trans_eq
    (by ring)

end KAM.III


