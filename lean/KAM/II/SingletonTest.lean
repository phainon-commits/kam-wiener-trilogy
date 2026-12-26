import KAM.II.ArithmeticRegime

/-! The selected carrier simultaneously tests the derivative
and the projected mass, on the half-radius observation. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

variable {ω τ γ C r s t U D : ℝ} {N L q : ℕ}
variable {ok : X → Prop}

namespace ArithmeticRegime
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem selected (ho : ok 0) (hq : 0 < q) (hn : q ≤ N) (hf : ok (halfInput t q))
    (hel : w.Eligible (r-s) q) :
    let E := gain (r-s) w.P w.Q ((N:ℝ)+1)*amplitude ω r t w.P q ((N:ℝ)+1)
    let H := pickFactor (r-s) D
    E ≤ (2*H*Transfer.factor γ r s*(4+gainCost (r-s))+gainCost (r-s))*
        actualLambda ω r s N ok t ∧
      E ≤ 2*H*w.projection r s ok t := by
  let f := halfInput t q
  let k := (N:ℝ)+1
  let R := amplitude ω r t w.P q k
  let E := gain (r-s) w.P w.Q k*R
  let H := pickFactor (r-s) D
  let Y := actualLambda ω r s N ok t
  let K₀ := gainCost (r-s)
  obtain ⟨L,hl,hu,_,hL⟩ := a.pure.lower hq hel.1 w.u.hq hel.2.1
  rw [Nat.cast_add,Nat.cast_one] at hL
  have hr := hel.range a.data hl hu
  have hx := hr.high
  have hu' : L ≤ w.Q := by have := hr.hi;omega
  have hp := half_proj t hq hn
  have hh := half_norm a.pos hq
  have ht := a.pos
  have hv : ‖halfInput t q‖ ≤ t := by linarith
  let G := gain (r-s) w.P w.Q L
  let S := projectedMass w.P L (transported ω r s L f)
  let M := U*(1+amplitude ω r t w.P q L)
  have he := gain_pos w.Ppos w.Qpos (first_pos N) (r-s)
  have hg : 0 < G := gain_pos w.Ppos w.Qpos (Nat.cast_pos.mpr (by omega)) _
  have hH : 0 < H := pickFactor_pos _ a.pick
  have hE : 0 ≤ E := mul_nonneg he.le (amplitude_nonneg ..)
  have ha : E ≤ H*(G*S) := by
    have hd := hel.decrease (by linarith [a.data.weight]) hl hu
    have hd' : R ≤ D*S := hL
    refine (mul_le_mul hd hd' (amplitude_nonneg ..) (mul_nonneg (by positivity) hg.le)).trans_eq ?_
    unfold H pickFactor
    ring
  have hpj := w.le_projection a.data a.regime a.pos a.small
    (show Recovery.observed (proj N) ok t f from ⟨hv,hf,hp⟩) hx hu'
  change (1-‖halfInput t q‖/t)*G*S ≤ w.projection r s ok t at hpj
  rw [hh,show t/2/t=1/2 by field_simp] at hpj
  refine ⟨?_,ha.trans (by linarith only [mul_le_mul_of_nonneg_left hpj hH.le])⟩
  have hbase : rho ω (r-s) N ≤ Y := a.baseline w ho
  have hY := (a.data.rho_pos N).trans_le hbase
  have hK : 0 < K₀ := gainCost_pos _
  have hG : G ≤ K₀*Y := (w.gain_any a.data (by exact_mod_cast hl)).trans
    (mul_le_mul_of_nonneg_left hbase hK.le)
  have hM : G*M ≤ U*(K₀*Y+E) := by
    have hb : G * amplitude ω r t w.P q L ≤ E := by
      unfold E R k
      rw [amplitude_eq,amplitude_eq,← mul_div_assoc,← mul_div_assoc]
      exact gain_sqrt_mono (first_pos N) (by exact_mod_cast hl)
        (by linarith [a.data.weight]) ht.le
        (mul_nonneg (sq_nonneg _) (K_pos a.data.irr r hq).le) w.Ppos _
    unfold M
    rw [mul_left_comm,mul_add G,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hG hb) a.up.le
  have hm : ResidueBound w.P (transported ω r s L f) M :=
    a.pure.upper hq w.u.hq (half_mode t hq) hv
  have hb := (w.transfer a.data a.regime hr hv a.small a.threshold hp hm).coarse_lower
  have h₁ := a.test_pair w ho hf hh hp hx 1 norm_one
  have h₂ := a.test_pair w ho hf hh hp hx Complex.I Complex.norm_I
  have h₃ : H*Transfer.factor γ r s*(Transfer.slopeCost τ γ C r s*t)*U ≤ 1/2 := by
    unfold H
    convert a.absorb using 1
    unfold absorption
    ring
  exact absorb_gain hH.le (Transfer.factor_positive ..).le
    (mul_pos (Transfer.slopeCost_pos a.regime s) ht).le a.up.le hK.le hY.le hE
    h₃ ha hb h₁ h₂ hG hM

end ArithmeticRegime
end KAM.II
