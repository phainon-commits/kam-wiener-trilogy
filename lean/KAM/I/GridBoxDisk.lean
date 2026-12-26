import KAM.I.GridBoxWave

/-! The normalized bidisk for the physical solution. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip Metric
open Wiener (X L1)
variable {ω τ γ C r q ν A s : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

def difference (h : Box ω τ γ C r q ν A a b) (s : ℝ) (w z : ℂ) :=
  (A*ν) • (h.output s z w - h.output s z 0)

theorem scale_bound (hs : 0 ≤ s) {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    {B : ℝ} (hb : Wiener.size (Wiener.weight s) (h.liftSeq z w - h.liftSeq z 0) ≤
      B * ‖shift A ν w‖ * phi ω (r-s) ν) (hB : 0 < B) (hφ : 0 < phi ω (r-s) ν) :
    ‖h.difference s w z‖ ≤ (2*B)*phi ω (r-s) ν := by
  have he (y : ℂ) (hy : ‖y‖ ≤ 4) :
      Wiener.coeff (Wiener.weight s) (h.output s z y) = h.liftSeq z y :=
    chart_read (h.poly hs hz hy).1
  have hp := h.pos
  have hn := h.npos
  rw [difference,norm_smul,Real.norm_of_nonneg (by positivity),
    Wiener.norm_sub (Wiener.weight_pos s),he _ (hw.trans (by norm_num)),he _ (by simp)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A*ν)).trans ?_
  rw [shift,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  calc
    _ = (‖w‖*B)*phi ω (r-s) ν := by field_simp
    _ ≤ _ := by gcongr

theorem bidisk (hs : 0 ≤ s) (hω : Irrational ω)
    (hk : BddAbove (Set.range (Strip.K ω (r-s)))) (hwave : packet ω τ C r s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {q ν A : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b),
      Fit.Bidisk (h.difference s) (ball 0 2) (B*phi ω (r-s) ν) := by
  obtain ⟨B,hB,hh⟩ := integrate (τ := τ) (γ := γ) (C := C) hω hk hwave
  refine ⟨2*B,by positivity,?_⟩
  intro q ν A a b h
  have h0 := fun x (hx : x ∈ ball (0:ℂ) 2) => (show ‖x‖ ≤ 2 by simpa using (mem_ball.mp hx).le)
  have he : ∀ z w : ℂ, h.difference s w z =
      ((A*ν:ℝ):ℂ) • (h.output s z w - h.output s z 0) := by
    intro z w
    exact (Complex.coe_smul _ _).symm
  refine ⟨isOpen_ball,closedBall_subset_ball (by norm_num),?_,?_,?_,?_,?_⟩
  · intro w hw
    apply Fit.disk_of_open (closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
    rw [show h.difference s w = fun z => ((A*ν:ℝ):ℂ) • (h.output s z w - h.output s z 0) from funext fun z => he z w]
    exact ((h.output_hol hs isOpen_ball differentiableOn_id (differentiableOn_const w)
      h0 (fun _ _ => (h0 w hw).trans (by norm_num))).sub
      (h.output_hol hs isOpen_ball differentiableOn_id (differentiableOn_const 0)
        h0 (fun _ _ => by simp))).const_smul ((A*ν:ℝ):ℂ)
  · intro w hw z hz
    have hz' := hz.le.trans (show (1:ℝ) ≤ 2 by norm_num)
    exact h.scale_bound hs hz' (h0 w hw) (hh h z w hz' (h0 w hw)) hB (phi_pos hω hk _)
  · intro x hx hx'
    have hx2 : ‖(x:ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx];linarith
    simp only [he]
    exact ((h.output_hol hs isOpen_ball (differentiableOn_const (x:ℂ)) differentiableOn_id
      (fun _ _ => hx2) (fun w hw => (h0 w hw).trans (by norm_num))).sub
      (differentiableOn_const (h.output s x 0))).const_smul ((A*ν:ℝ):ℂ)
  · intro z; simp [difference]
  · intro y hy hy' x hx hx'
    have hhx : |x| ≤ 2 := by rw [abs_of_pos hx];linarith
    have hhy : |y| ≤ 4 := by rw [abs_of_pos hy];linarith
    rw [difference,h.agree hω hs hhx hhy,← Complex.ofReal_zero,
      h.agree hω hs hhx (by simp : |(0:ℝ)| ≤ 4)]
    exact X.smul_mem _ (X.sub_mem (Subtype.property _) (Subtype.property _))

end KAM.I.Shell.Box
