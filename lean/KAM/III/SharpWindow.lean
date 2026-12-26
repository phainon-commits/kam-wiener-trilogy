import KAM.III.SharpSource
import KAM.III.SharpRange

/-! Use the shifted arithmetic window with the physical lift at the actual carrier. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def transPrice := transferCost Window.residueConstant (dampCost (r-0) 1)

theorem transPrice_pos : 0 < transPrice :=
  transferCost_pos Window.residueConstant_pos (dampCost_pos (by norm_num [r]) _)

theorem at_window (w : Window ω N) (a : Assumptions ω 2 1 r 0)
    (h : Shell.Regime ω 2 1 C r) (hr : w.InRange (r-0) L)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f)
    (hm : ResidueBound w.P (carrier (L:ℤ) (axis ω r 0 f)) M)
    (hd : Total (thin L) w.P T (D (axis ω r 0 f))) (ht : T ≤ 1/40)
    (hs : SmallTail w.P L (source L (axis ω r 0 f)) T) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    ‖column ω r 0 f (cosine L z hz)‖ ≤ charge r 0 L (diagonal ω w.P L (source L u) true) +
      transPrice*(T+T*projectedMass w.P L (carrier (L:ℤ) u)+(L:ℝ)/w.Q*M)*gain r w.P w.Q L := by
  have hl := Nat.zero_lt_of_lt hr.high
  have hl' : (0:ℝ) < L := by positivity
  have hu := shrink_solution (finite_prefix h a.irr a.out hl hf he).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) hl'.le)
  have hv : thin L < (1/64:ℝ)/L := div_lt_div_of_pos_right (by norm_num) hl'
  have hx : 0 ≤ thin L := by unfold thin; positivity
  have hw : thin L * L ≤ 1 := by unfold thin; rw [div_mul_cancel₀ _ hl'.ne']; norm_num
  obtain ⟨b,hb,_,ha,hn,_⟩ := slope_reciprocal_small ω (hx.trans hv.le) hu.deriv hu.small
  have hpol := polar_actual a h hl hf he hb ha hn
  obtain ⟨hb₁,hb₂⟩ := jacobi_reciprocal hx hd (by linarith [ht]) hv hb ha
  have hF := mem_carrier (hu.mem.restrict hv.le).1 hx (L:ℤ)
  have hg := ((mem_slope hd.strip.1).product hF hx).1
  obtain ⟨d,hcost⟩ := w.residueCost a hr
  have g : Frame ω w.P w.Q L (dampCost (r-0) 1) M Window.residueConstant
      (carrier (L:ℤ) (axis ω r 0 f)) (source L (axis ω r 0 f)) d :=
    ⟨w.u.hq,by exact_mod_cast w.Qpos,hl,dampCost_pos (by linarith [a.weight]) 1,
      Window.residueConstant_pos,(hF.restrict hx).1,hm,hcost,actual_damping a hr,
      fun _ hi => source_center (hx.trans_lt hv) hu.mem hu.deriv hl hi,
      source_tail hx hv hu.mem hu.deriv (Jet.unpack_real _ _).2 hl hw hd ht w.Ppos⟩
  exact real_column g hpol hs hb₁ hn hb₂ hg hd ht z hz

end KAM.III.Sharp
