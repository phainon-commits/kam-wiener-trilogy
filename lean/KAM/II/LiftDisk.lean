import KAM.II.LiftPrefix
import KAM.I.NewtonHolLimit
import KAM.I.NewtonDescent

/-! Restart around the exact real prefix. The complex direction may be
arbitrarily large since only a local disk is required. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

open Shell (radius delta err)

theorem axis_disk (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) :
    ∃ R : ℝ, 0 < R ∧ ∃ U : ℂ → Strip.Seq, Hol (Metric.ball 0 R) U ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        Solution ω (radius (4*L)) (Jet.unpack r f + z • Jet.unpack r H) (U z)) ∧
      ∀ y : ℝ, (y:ℂ) ∈ Metric.ball (0 : ℂ) R → axis ω r s (f+y • H) = U y := by
  let S := (4:ℝ)*L
  let t := Shell.small τ C r
  let u := axis ω r s f
  let e := err r S t 1
  let G := Jet.unpack r H
  let F (z : ℂ) := Jet.unpack r f + z • G
  have hS : 1 ≤ S := by unfold S; linarith [show (1:ℝ) ≤ L from Nat.one_le_cast.mpr hL]
  have hl : 0 < S := by linarith
  have ht : 0 < t := Shell.small_pos τ h.positive r
  have he : 0 < e := by
    have hb := Shell.band_pos r
    unfold e Shell.err
    positivity
  let R := e/(1+size 2 G)
  have hg : 0 ≤ size 2 G := size_nonneg _ _
  have hR : 0 < R := by unfold R; positivity
  have hbound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖z‖ * size 2 G ≤ e := by
    rw [Metric.mem_ball,dist_zero_right] at hz
    have hb := (lt_div_iff₀ (by positivity : 0 < 1+size 2 G)).mp hz
    linarith [norm_nonneg z]
  have hF := force_of_proj r hp
  have hG := force_of_proj r hH
  have ht' (z : ℂ) : Setup ω τ γ C (radius S) (delta S) e (F z) :=
    h.setup hS ht.le le_rfl zero_le_one le_rfl (Shell.force_add_scaled hF hG z)
  obtain ⟨hu,hd⟩ := finite_prefix h hw hs hL hf hp
  rw [show (1/32:ℝ)/L = 2*radius S by unfold S radius; ring] at hu hd
  have hr : RealSeq u := (Jet.unpack_real _ _).2
  have happ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :
      Approx ω (2*radius S) e (F z) u := by
    refine ⟨hu.normalized,hu.mem,hu.deriv,hu.small,?_⟩
    intro w hw'
    have h₀ : |(Newton.lift u w).im| ≤ 2 :=
      (Shell.real_height hu hr hw').trans (by
        linarith [Shell.width_le hS,Shell.delta_pos hl,
          show radius S = 14 * delta S by unfold radius delta; ring])
    have hh := hu.exact_eq w hw'.le
    unfold u at h₀ ⊢
    unfold Flux.defect at hh ⊢
    unfold F
    rw [(hF.1 _).eval_add ((hG.1 _).scale z).1 h₀,eval_scale,← sub_sub,hh,zero_sub,
      norm_neg,norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hG.1 _).eval_bound h₀) (norm_nonneg _)).trans
      (hbound z hz)
  have hp' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :
      ∃ v, Solution ω (radius S) (F z) v ∧ Produced ω τ C (radius S) (delta S) e (F z) u v := by
    have hstate : State ω τ C (radius S) (delta S) e (F z) 0 u := by
      constructor
      · rw [Shell.width_init]
        exact happ z hz
      · rw [Shell.width_init,budget,loss_zero,show errors τ C (delta S) e 0 = err r S t 1 from rfl,
          Shell.bill τ C r t 1 hl]
        have h₁ := hd.trans (Shell.small_product h.tau h.positive hf).2
        have h₂ := Shell.outlay_le hS h.positive h.smooth ht.le zero_le_one
        have h₃ := (Shell.small_product h.tau h.positive (show t ≤ Shell.small τ C r from le_rfl)).2
        unfold u
        linarith
    obtain ⟨v,hv,hp'',_⟩ := (ht' z).solve hstate
    exact ⟨v,hv,hp''⟩
  obtain ⟨U,hU⟩ := select_on hp'
  have hb : Bound (Metric.ball 0 R) 2 (size 2 (Jet.unpack r f) + e) F := by
    intro z hz
    have ha := (hF.1 2).add ((hG.1 2).scale z).1
    rw [((hG.1 2).scale z).2] at ha
    exact ⟨ha.1,ha.2.trans (add_le_add_right (hbound z hz) _)⟩
  have ho : Hol (Metric.ball 0 R) F := fun i =>
    (differentiableOn_const (Jet.unpack r f i)).add (differentiableOn_id.mul (differentiableOn_const (G i)))
  refine ⟨R,hR,U,hol_produced Metric.isOpen_ball (u := fun _ => u)
    (fun i => differentiableOn_const (u i)) ho hb (e := fun _ => e)
    (fun z _ => ht' z) (fun z hz => (hU z hz).2),fun z hz => (hU z hz).1,?_⟩
  intro y hy
  have ha := hU y hy
  have hx : F y = Jet.unpack r (f+y • H) := by rw [map_add,Shell.real_scalar]
  have hv := ha.2.real (ht' y) (by rw [hx]; exact (Jet.unpack_real _ _).2) hr
  have hj := ha.1
  rw [hx] at hj
  exact Shell.actual_identify hw (Shell.radius_pos hl).le hj hv
    (Shell.poly_weight hs hl hj.mem hj.normalized).1

end KAM.II
