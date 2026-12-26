import KAM.II.TransferBounds
import KAM.II.WindowGain

/-! Transfer for a physical prefix at every frequency in the arithmetic window. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

open Transfer
variable {N : ℕ}

theorem Window.transfer_full (w : Window ω N) (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) {t M : ℝ} (hr : w.InRange (r-s) L)
    (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (ht' : t ≤ threshold τ γ C r s)
    (hp : proj N f = f) (hm : ResidueBound w.P (carrier (L:ℤ) (axis ω r s f)) M) :
    let u := axis ω r s f
    ∃ b : Strip.Seq, Mem ((1/64:ℝ)/L) b ∧ conv (jacobi ω u) b = unit ∧
      1/2 ≤ ‖b 0‖ ∧
      Approximation ω r s w.P w.Q L u (response ω L u b) M
        (slopeCost τ γ C r s * t) (mainCost s) (errorCost γ r s)
        (lowerCost s Window.residueConstant) ∧
      Bounds ω r s f L (gain (r-s) w.P w.Q L)
        (projectedMass w.P L (carrier (L:ℤ) u)) M ((L:ℝ)/w.Q)
        (slopeCost τ γ C r s * t) (factor γ r s) := by
  have hl := Nat.zero_lt_of_lt hr.high
  have hl' : (0:ℝ) < L := by positivity
  have he : proj L f = f :=
    (congrArg (proj L) hp.symm).trans ((proj_embed hr.high.le f).trans hp)
  have hu := shrink_solution (finite_prefix h a.irr a.out hl (hf.trans ht) he).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) hl'.le)
  have hv : thin L < (1/64:ℝ)/L := div_lt_div_of_pos_right (by norm_num) hl'
  have hx : 0 ≤ thin L := by unfold thin; positivity
  have hw : thin L * L ≤ 1 := by unfold thin; rw [div_mul_cancel₀ _ hl'.ne']; norm_num
  have hs := factors h a.out ((norm_nonneg f).trans hf) ht'
  have hd := slope_total a h hr hf ht hp
  obtain ⟨b,hb,_,ha,hn,_⟩ := slope_reciprocal_small ω (hx.trans hv.le) hu.deriv hu.small
  have hpol := polar_actual a h hl (hf.trans ht) he hb ha hn
  obtain ⟨hb₁,hb₂⟩ := jacobi_reciprocal hx hd (by linarith [hs.small]) hv hb ha
  have hF := mem_carrier (hu.mem.restrict hv.le).1 hx (L:ℤ)
  have hg := ((mem_slope hd.strip.1).product hF hx).1
  obtain ⟨d,hcost⟩ := w.residueCost a hr
  have g : Frame ω w.P w.Q L (dampCost (r-s) γ) M Window.residueConstant
      (carrier (L:ℤ) (axis ω r s f)) (source L (axis ω r s f)) d :=
    ⟨w.u.hq,by exact_mod_cast w.Qpos,hl,dampCost_pos (by linarith [a.weight]) γ,
      Window.residueConstant_pos,(hF.restrict hx).1,hm,hcost,actual_damping a hr,
      fun _ hi => source_center (hx.trans_lt hv) hu.mem hu.deriv hl hi,
      source_tail hx hv hu.mem hu.deriv (Jet.unpack_real _ _).2 hl hw hd hs.small w.Ppos⟩
  have app := approximation a.out g hb₁ hn hb₂ hg hd hs.small
  refine ⟨b,hb,ha,hn,app,?_⟩
  exact app.bounds hs hpol
    (residue_positive g.realmem hm) (gain_pos w.Ppos w.Qpos hl' _).le

theorem Window.transfer (w : Window ω N) (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) : Transfer.Law ω τ γ C r s N w := by
  intro L f t M hr hf ht ht' hp hm
  obtain ⟨_,_,_,_,_,hh⟩ := w.transfer_full a h hr hf ht ht' hp hm
  exact hh

end KAM.II
