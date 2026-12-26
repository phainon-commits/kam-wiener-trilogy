import KAM.II.TransferSup

/-! The projection theorem with both base estimates explicitly isolated. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer

theorem squeeze {J V P E k B u lam δ : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (he : 0 ≤ E) (hj : u*E ≤ B*J) (hv : E ≤ B*P)
    (hl : lam ≤ k*(P+E)) (hl' : P ≤ k*(lam+E)) (hd : δ ≤ u*E)
    (hx : u*lam-δ ≤ J) (hy : V ≤ u*lam+δ) :
    u*P ≤ k*(1+2*B)*J ∧ V ≤ k*(1+2*B)*(u*P) := by
  have hk' := zero_le_one.trans hk
  constructor
  · have ha : u*lam+u*E ≤ (1+2*B)*J := by linarith only [hx,hd,hj]
    linarith only [mul_le_mul_of_nonneg_left ha hk',mul_le_mul_of_nonneg_left hl' hu.le]
  · have ha : u*lam ≤ k*(u*P+u*E) := by
      linarith only [mul_le_mul_of_nonneg_left hl hu.le]
    have hx' := le_mul_of_one_le_left (mul_nonneg hu.le he) hk
    linarith only [hy,ha,hd,hx',mul_le_mul_of_nonneg_left hv (mul_nonneg hk' hu.le)]

end Transfer

namespace Window
open Transfer
variable {N : ℕ} {ok : X → Prop} {t B : ℝ}

theorem projection_assembly (w : Window ω N) (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) (ht : 0 < t) (hs : t ≤ Shell.small τ C r)
    (ht' : t ≤ threshold τ γ C r s) (h1 : t ≤ 1) (ho : ok 0)
    (hd : uniformCost τ γ C r s * t ≤ 1)
    (hJ : t*w.envelope (r-s) t (w.baseWeight r) ≤ B*actualJ ω r s N ok t)
    (hP : w.envelope (r-s) t (w.baseWeight r) ≤ B*w.projection r s ok t) :
    let R := comparison τ γ r s * (1+2*B)
    t*w.projection r s ok t ≤ R*actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ R*(t*w.projection r s ok t) := by
  obtain ⟨hx,hy,hz⟩ := (w.columnBounds a h ht hs ok).recovery a h ht hs ho
  have he := w.rho_envelope (r-s) t (w.baseWeight r)
  have hh : uniformCost τ γ C r s*t^2*rho ω (r-s) N ≤
      t*w.envelope (r-s) t (w.baseWeight r) := by
    have hp := mul_nonneg ht.le (a.rho_pos N).le
    linarith only [mul_le_mul_of_nonneg_right hd hp,mul_le_mul_of_nonneg_left he ht.le]
  have hf := Transfer.squeeze (comparison_one τ γ r s) ht
    ((a.rho_pos N).le.trans he)
    hJ hP (w.lambda_projection a h ht hs ht' h1 ho)
    (w.projection_lambda a h ht hs ht' h1 ho) hh hx hz
  exact ⟨hf.1,hy,hf.2⟩

end Window
end KAM.II
