import KAM.Supplement.BroadJets
import KAM.Supplement.BroadRange
import KAM.III.SharpWindow
import KAM.III.SharpTransfer

/-! Apply the auxiliary damping estimate to the actual lift at exponent r. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def transPriceR (η : ℝ) := transferCost Window.residueConstant (dampCost (6-0) η)

theorem transPriceR_pos (η : ℝ) : 0 < transPriceR η :=
  transferCost_pos Window.residueConstant_pos (dampCost_pos (by norm_num) _)

theorem at_windowR {η : ℝ} (w : Window ω N) (a : Assumptions ω 2 η r 0)
    (h : Shell.Regime ω 2 η C r) (hr : w.InRange (6-0) L)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f)
    (hm : ResidueBound w.P (carrier (L:ℤ) (axis ω r 0 f)) M)
    (hd : Total (thin L) w.P T (D (axis ω r 0 f))) (ht : T ≤ 1/40)
    (hs : SmallTail w.P L (source L (axis ω r 0 f)) T) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    ‖column ω r 0 f (cosine L z hz)‖ ≤ charge r 0 L (diagonal ω w.P L (source L u) true) +
      transPriceR η*(T+T*projectedMass w.P L (carrier (L:ℤ) u)+(L:ℝ)/w.Q*M)*gain r w.P w.Q L := by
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
  have a₆ : Assumptions ω 2 η 6 0 :=
    ⟨a.irr,by norm_num,h.gamma,h.dio,by norm_num,le_rfl,by norm_num⟩
  obtain ⟨d,hcost⟩ := w.residueCost a₆ hr
  have g : Frame ω w.P w.Q L (dampCost (6-0) η) M Window.residueConstant
      (carrier (L:ℤ) (axis ω r 0 f)) (source L (axis ω r 0 f)) d :=
    ⟨w.u.hq,by exact_mod_cast w.Qpos,hl,dampCost_pos (by norm_num) η,
      Window.residueConstant_pos,(hF.restrict hx).1,hm,hcost,actual_damping a₆ hr,
      fun _ hi => source_center (hx.trans_lt hv) hu.mem hu.deriv hl hi,
      source_tail hx hv hu.mem hu.deriv (Jet.unpack_real _ _).2 hl hw hd ht w.Ppos⟩
  exact real_column g hpol hs hb₁ hn hb₂ hg hd ht z hz

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem sharp_transferR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hs : price (h.P j) (exposure h f) ≤ 1/40) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    let S := projectedMass (h.P j) L (carrier (L:ℤ) u)
    let a := price (h.P j) (exposure h f)
    ‖column ω r 0 f (cosine L z hz)‖ ≤
      charge r 0 L (diagonal ω (h.P j) L (source L u) true) +
      transPriceR h.γ*(a+a*S+(L:ℝ)/h.Q j*rowBudget (h.P j) L)*gain r (h.P j) (h.Q j) L := by
  have hl : 0 < L := Nat.zero_lt_of_lt hN
  have hL : L ≤ h.Q j := by omega
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  obtain ⟨w,hp',hq,hr⟩ := chosen_rangeR h j (hP.trans hN) hQ
  have hd := wide_small_totalR h reg hf ht he hP hN hL
    (Real.rpow_le_self_of_one_le hp (show (0.9:ℝ) ≤ 1 by norm_num))
  have hm := (exact_packetR h reg hf ht he hl hL).1
  have hu := sharp_sourceR h reg hf ht he hP hN hL hs
  have hr' : w.InRange (6-0) L := by simpa using hr
  have hv := at_windowR w h.data reg hr' hf he
    (M := rowBudget (h.P j) L) (T := price (h.P j) (exposure h f))
    (by rw [hp']; exact hm) (by rw [hp']; exact hd) hs
    (by rw [hp']; exact hu) z hz
  rw [hp',hq] at hv
  exact hv

end KAM.III.Sharp
