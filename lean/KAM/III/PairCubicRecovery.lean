import KAM.III.PairCubicExponents
import KAM.II.ArithmeticTheorem
import KAM.II.TransferSup

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II
open Wiener (X proj)

variable {ω C t U D : ℝ} {N : ℕ}
variable (a : ArithmeticRegime ω 2 1 C r 0 t U D) (w : Window ω N)

include a

theorem sparse_upto {M : ℝ} (hM : 0 < M)
    (hc : ((N:ℝ)+1)*singleMaximum ω r w.P N ≤ M*(w.P:ℝ)^2) :
    t*rho ω r N ≤ boundCost 2 1 r 0 U D*actualJ ω r 0 N (Sparse 1) t ∧
      actualJ ω r 0 N (Sparse 1) t ≤ actualB ω r 0 N (Sparse 1) t ∧
      actualB ω r 0 N (Sparse 1) t ≤
        (boundCost 2 1 r 0 U D*max 1 (gainCost r*Real.sqrt M))*(t*rho ω r N) := by
  have h := a.sparse w
  unfold ComparisonAt at h
  simp only [sub_zero] at h
  have he := w.cost_limit a.data a.one hM (GcdReduce.single_nonneg ω r w.P N) hc
  rw [sub_zero] at he
  refine ⟨?_,h.2.1,?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) a.pos.le).trans h.1
  · refine h.2.2.trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he a.pos.le)
      (boundCost_pos 2 1 r 0 U D).le).trans_eq (by ring)

theorem quiet_upto {M₁ M₂ : ℝ}
    (hp : w.projection r 0 (fun _ => True) t ≤ M₁*rho ω r N)
    (hb : w.envelope r t (w.baseWeight r) ≤ M₂*rho ω r N) :
    t*rho ω r N ≤ 2*actualJ ω r 0 N (fun _ => True) t ∧
      actualJ ω r 0 N (fun _ => True) t ≤ actualB ω r 0 N (fun _ => True) t ∧
      actualB ω r 0 N (fun _ => True) t ≤
        (2*Transfer.comparison 2 1 r 0*(M₁+M₂))*(t*rho ω r N) := by
  have h := a.costs w (ok := fun _ => True) trivial
  have hl := a.baseline w (ok := fun _ => True) trivial
  rw [sub_zero] at hl
  refine ⟨(mul_le_mul_of_nonneg_left hl a.pos.le).trans h.1,h.2.1,?_⟩
  have hc := w.lambda_projection a.data a.regime a.pos a.small a.threshold a.one
    (ok := fun _ => True) trivial
  rw [sub_zero] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_left (add_le_add hp hb) (Transfer.comparison_pos ..).le)
  exact (h.2.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu a.pos.le)
    (by norm_num))).trans_eq (by ring)

theorem curvature_upto {M H : ℝ} (hM : 0 < M) (hH : 1 ≤ H)
    (hc : t*((N:ℝ)+1)*w.curvature r ≤ M*(w.P:ℝ)^2*H^2) :
    actualB ω r 0 N (fun _ => True) t ≤
      (allCost 2 1 r 0*max 1 (gainCost r*Real.sqrt M))*(t*rho ω r N*H) := by
  have hρ : 0 < rho ω r N := by simpa only [sub_zero] using a.data.rho_pos N
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hp := w.Ppos
  have hu : Real.sqrt (t*((N:ℝ)+1)*w.curvature r)/w.P ≤ Real.sqrt M*H := by
    rw [div_le_iff₀ hp]
    have he := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_mul (mul_nonneg hM.le (sq_nonneg _)),Real.sqrt_mul hM.le,
      Real.sqrt_sq hp.le,Real.sqrt_sq hH₀] at he
    exact he.trans_eq (by ring)
  have hg : gain r w.P w.Q ((N:ℝ)+1) ≤ gainCost r*rho ω r N := by
    simpa only [sub_zero] using w.gain_rho a.data
  have henv : w.envelope r t (w.curvature r) ≤ max 1 (gainCost r*Real.sqrt M)*(rho ω r N*H) := by
    unfold Window.envelope
    apply max_le
    · exact (le_mul_of_one_le_right hρ.le hH).trans
        (le_mul_of_one_le_left (mul_nonneg hρ.le hH₀) (le_max_left _ _))
    · rw [mul_div_assoc]
      have hD := mul_le_mul hg hu (by positivity) (mul_nonneg (gainCost_pos r).le hρ.le)
      exact (hD.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hρ.le hH₀))
  have hb := a.largest_bound w (ok := fun _ => True) trivial
  rw [sub_zero] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henv a.pos.le)
    (allCost_pos ..).le)).trans_eq (by ring)
theorem witness_lower {p H : ℝ} (hp : 0 < p) (hH : 0 < H) {f : X} {L : ℕ}
    (hobs : proj N f = f) (ht : ‖f‖ ≤ t/2) (hL : N < L) (hQ : L ≤ w.Q)
    (hg : p*rho ω r N ≤ gain r w.P w.Q L)
    (hm : H ≤ projectedMass w.P L (Strip.carrier (L:ℤ) (axis ω r 0 f))) :
    (p/2)*(t*rho ω r N*H) ≤
      (Transfer.comparison 2 1 r 0*(2+projectionCost 1 r 0 D))*actualJ ω r 0 N (fun _ => True) t := by
  have hρ : 0 < rho ω r N := by simpa only [sub_zero] using a.data.rho_pos N
  have ht' : 1/2 ≤ 1-‖f‖/t := by
    have hh : ‖f‖/t ≤ 1/2 := (div_le_iff₀ a.pos).2 (by linarith only [ht])
    linarith only [hh]
  have hf : Recovery.observed (proj N) (fun _ => True) t f :=
    ⟨ht.trans (by linarith [a.pos]),trivial,hobs⟩
  have hs := w.le_projection a.data a.regime a.pos a.small hf hL hQ
  rw [sub_zero] at hs
  have hscore := (mul_le_mul (mul_le_mul ht' hg (mul_nonneg hp.le hρ.le)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans ht')) hm hH.le
    (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans ht') ((mul_pos hp hρ).le.trans hg))).trans hs
  have hpj := w.projection_lambda a.data a.regime a.pos a.small a.threshold a.one
    (ok := fun _ => True) trivial
  rw [sub_zero] at hpj
  have hb := (a.base w (ok := fun _ => True) (fun _ _ => trivial)).1
  rw [sub_zero] at hb
  have hc := (a.costs w (ok := fun _ => True) trivial).1
  calc
    _ = t*((1/2)*(p*rho ω r N)*H) := by ring
    _ ≤ t*w.projection r 0 (fun _ => True) t := mul_le_mul_of_nonneg_left hscore a.pos.le
    _ ≤ t*(Transfer.comparison 2 1 r 0*
        (actualLambda ω r 0 N (fun _ => True) t + w.envelope r t (w.baseWeight r))) :=
      mul_le_mul_of_nonneg_left hpj a.pos.le
    _ = Transfer.comparison 2 1 r 0*
        (t*actualLambda ω r 0 N (fun _ => True) t+t*w.envelope r t (w.baseWeight r)) := by ring
    _ ≤ Transfer.comparison 2 1 r 0*
        (2*actualJ ω r 0 N (fun _ => True) t+
          projectionCost 1 r 0 D*actualJ ω r 0 N (fun _ => True) t) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hb) (Transfer.comparison_pos ..).le
    _ = _ := by ring

end KAM.III.History
