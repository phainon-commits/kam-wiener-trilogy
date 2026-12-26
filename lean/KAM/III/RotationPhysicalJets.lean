import KAM.III.RotationFourierJets

/-! Mixed parameter and spatial jets along the real finite-prefix
solution, using the same local chart that identifies the Jacobi column. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Filter
open scoped Topology

private theorem chart_tangent_column {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) (hH : proj L H = H)
    {S : Set ℂ} (ho : IsOpen S) (h0 : (0:ℂ) ∈ S) {U : ℂ → Strip.Seq} (hu : Hol S U)
    (he : ∀ y : ℝ, (y:ℂ) ∈ S → axis ω r 0 (f+y • H) = U y) :
    tangent U 0 = Jet.unpack 0 (column ω r 0 f H) := by
  funext k
  have hd := ((hu k).differentiableAt (ho.mem_nhds h0)).hasDerivAt.comp_ofReal
  have hd' := (readRow 0 k).hasFDerivAt.comp_hasDerivAt 0
    (column_derivative h hw le_rfl hL hf hp hH)
  apply hd.unique
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (ho.mem_nhds h0)] with y hy
  exact congrFun (he y hy).symm k

theorem axis_slope_motion {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) (hH : proj L H = H)
    (x c : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => evalJet (slope (axis ω r 0 (f+y • H))) n (x+c*y))
      (evalJet (Jet.unpack 0 (column ω r 0 f H)) (n+1) x +
        c*evalJet (slope (axis ω r 0 f)) (n+1) x) 0 := by
  obtain ⟨R,hR,U,hu,hsol,he⟩ := axis_disk h hw le_rfl hL hf hp hH
  let S := Metric.ball (0:ℂ) R
  have ho : IsOpen S := Metric.isOpen_ball
  have h0 : (0:ℂ) ∈ S := by simpa [S] using hR
  let ρ := Shell.radius (4*L)
  have hρ : 0 < ρ := Shell.radius_pos (by positivity)
  have hU : Bound S ρ 2 (fun z => slope (U z)) := by
    apply slope_bound
    intro z hz
    exact ⟨(hsol z hz).deriv,(hsol z hz).small⟩
  let A := fun z => fourierJet n (slope (U z))
  have ha : Hol S A := fun k => ((hu.slopes k).const_mul (mode k^n))
  let σ := ρ/(2*((n:ℝ)+1))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hρσ : ρ/2 ≤ ρ-(n:ℝ)*σ := by
    have hm : (n:ℝ)*σ ≤ ((n:ℝ)+1)*σ :=
      mul_le_mul_of_nonneg_right (by linarith) hσ.le
    have heq : ((n:ℝ)+1)*σ=ρ/2 := by dsimp [σ]; field_simp
    linarith [hm.trans_eq heq]
  have hA : Bound S (ρ/2) (σ⁻¹^n*2) A := by
    intro z hz
    have hd := fourierJet_strip hσ (hU z hz).1 n
    have hh := hd.1.restrict hρσ
    exact ⟨hh.1,hh.2.trans (hd.2.trans (mul_le_mul_of_nonneg_left (hU z hz).2 (by positivity)))⟩
  have ht := chart_eval_line ho h0 (half_pos hρ) ha hA x c
  have htan : tangent A 0 = fourierJet (n+1) (tangent U 0) := by
    funext k
    have hh := (((hu k).differentiableAt (ho.mem_nhds h0)).hasDerivAt.const_mul (mode k))
      |>.const_add (unit k) |>.const_mul (mode k^n)
    unfold tangent A
    simp only [fourierJet,Coeff.diagonal_apply,Newton.slope,Pi.add_apply]
    rw [hh.deriv,pow_succ,mul_assoc]
  have hfirst := chart_tangent_column hw h hL hf hp hH ho h0 hu he
  have hsecond : axis ω r 0 f = U 0 := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using he 0 h0
  rw [htan,hfirst,← fourierJet_succ,← hsecond] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (ho.mem_nhds h0)] with y hy
  change evalJet (slope (axis ω r 0 (f+y • H))) n (x+c*y) =
    evalJet (slope (U y)) n (x+c*y)
  rw [he y hy]

theorem axis_slope_motion_jacobi {ω C ρ : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) (hH : proj L H = H)
    {w : Strip.Seq} (hρ : 0 < ρ) (hwM : Mem ρ w)
    (haM : Mem ρ (slope (axis ω r 0 f)))
    (hcolumn : Jet.unpack 0 (column ω r 0 f H) = conv (slope (axis ω r 0 f)) w)
    (x c : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => evalJet (slope (axis ω r 0 (f+y • H))) n (x+c*y))
      (slopeMotion (fun k => evalJet (slope (axis ω r 0 f)) k x)
        (fun k => evalJet w k x) c n) 0 := by
  have ht := axis_slope_motion hw h hL hf hp hH x c n
  rw [hcolumn,evalJet_conv hρ haM hwM (unit_real.plus (Jet.unpack_real _ _).2.differentiated)] at ht
  exact ht.congr_deriv (by unfold slopeMotion; rw [add_comm])


private theorem chart_eval_continuousOn {S : Set ℂ} {U : ℂ → Strip.Seq} {ρ M : ℝ}
    (hρ : 0 < ρ) (hu : Hol S U) (hb : Bound S ρ M U) :
    ContinuousOn (fun p : ℂ × ℝ => (eval (U p.1) p.2).re) (S ×ˢ Set.univ) := by
  apply Complex.continuous_re.comp_continuousOn
  refine continuousOn_tsum (fun k => ?_) ((inverse_weight_sum hρ).mul_right M) ?_
  · apply ContinuousOn.mul
    · exact (hu k).continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn)
  · intro k x hx
    rw [norm_mul,wave_real,mul_one]
    exact hb.coeff x.1 hx.1 k

theorem axis_slope_joint {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hp : proj L f = f) (hH : proj L H = H)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖f+t • H‖ ≤ Shell.small 2 C r) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => evalJet (slope (axis ω r 0 (f+p.1 • H))) n p.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.univ) := by
  intro p hp'
  let f₀ := f+p.1 • H
  have hf₀ : proj L f₀ = f₀ := by dsimp [f₀]; rw [map_add,map_smul,hp,hH]
  obtain ⟨R,hR,U,hu,hsol,he⟩ := axis_disk h hw le_rfl hL (hf _ hp'.1) hf₀ hH
  let S := Metric.ball (0:ℂ) R
  let ρ := Shell.radius (4*L)
  have hρ : 0 < ρ := Shell.radius_pos (by positivity)
  have hUs : Bound S ρ 2 (fun z => slope (U z)) :=
    slope_bound (fun z hz => ⟨(hsol z hz).deriv,(hsol z hz).small⟩)
  let A := fun z => fourierJet n (slope (U z))
  have ha : Hol S A := fun k => ((hu.slopes k).const_mul (mode k^n))
  let σ := ρ/(2*((n:ℝ)+1))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hρσ : ρ/2 ≤ ρ-(n:ℝ)*σ := by
    have hm : (n:ℝ)*σ ≤ ((n:ℝ)+1)*σ :=
      mul_le_mul_of_nonneg_right (by linarith) hσ.le
    have heq : ((n:ℝ)+1)*σ=ρ/2 := by dsimp [σ]; field_simp
    linarith [hm.trans_eq heq]
  have hA : Bound S (ρ/2) (σ⁻¹^n*2) A := by
    intro z hz
    have hd := fourierJet_strip hσ (hUs z hz).1 n
    have hh := hd.1.restrict hρσ
    exact ⟨hh.1,hh.2.trans (hd.2.trans (mul_le_mul_of_nonneg_left (hUs z hz).2 (by positivity)))⟩
  let ψ := fun q : ℝ × ℝ => (((q.1-p.1:ℝ):ℂ),q.2)
  have hψ : Continuous ψ :=
    (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have hcont := chart_eval_continuousOn (half_pos hρ) ha hA
  have hS : IsOpen (S ×ˢ (Set.univ : Set ℝ)) := Metric.isOpen_ball.prod isOpen_univ
  have hpS : ψ p ∈ S ×ˢ (Set.univ : Set ℝ) := by simpa [ψ,S] using hR
  have hnear : ∀ᶠ q in 𝓝 p, ψ q ∈ S ×ˢ (Set.univ : Set ℝ) :=
    hψ.continuousAt.eventually (hS.mem_nhds hpS)
  apply ContinuousAt.continuousWithinAt
  apply ((hcont.continuousAt (hS.mem_nhds hpS)).comp hψ.continuousAt).congr
  filter_upwards [hnear] with q hq
  have eq := he (q.1-p.1) hq.1
  have eq' : f₀+(q.1-p.1) • H = f+q.1 • H := by dsimp [f₀]; rw [sub_smul]; abel
  rw [eq'] at eq
  change evalJet (slope (U (q.1-p.1:ℝ))) n q.2 =
    evalJet (slope (axis ω r 0 (f+q.1 • H))) n q.2
  rw [eq]

end KAM.III


