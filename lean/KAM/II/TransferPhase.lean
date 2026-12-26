import KAM.II.TransferSource
import KAM.II.PacketResidue
import KAM.I.ShellReal

/-! Applying the progression estimate to the genuine lift. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

theorem residue_of_solution {F : Strip.Seq} {n p : ℕ} (hp : 0 < p)
    (h : Solution ω 0 F u) (hr : RealSeq u)
    (hd : Mem 0 (second u)) (hk : size 0 (second u) ≤ M) :
    ResidueBound p (carrier (n:ℤ) u)
      (Packet.residueConst*(1+Real.sqrt (n*M)/(p:ℝ))) := by
  let ψ := fun x : ℝ => n * Shell.realLift u x
  let d := fun x : ℝ => n * (1 + (eval (D u) x).re)
  let dd := fun x : ℝ => n * (eval (second u) x).re
  have hc : 0 ≤ M := (size_nonneg _ _).trans hk
  refine Packet.residue_of_eval ψ d dd _ p hp (by positivity)
    (fun x => (Shell.axis_lift_deriv h x).const_mul _) ?_ ?_ ?_ _
    (mem_carrier h.mem le_rfl _) ?_
  · intro x
    have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis h.deriv hd x)
    exact (hx.const_add 1).const_mul _
  · exact continuous_const.mul (Complex.continuous_re.comp (hd.continuous_eval le_rfl))
  · intro x
    rw [show dd x = n * (eval (second u) x).re by rfl,abs_mul,
      abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((hd.eval_bound (by simp)).trans hk)) (by positivity)
  · intro x
    unfold ψ
    rw [eval_carrier h.mem _ (by simp),Complex.ofReal_mul,Complex.ofReal_natCast,
      Shell.axis_embedding hr]
    unfold wave mode
    congr 1
    push_cast
    ring

end KAM.II.Transfer
