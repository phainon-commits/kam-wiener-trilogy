import KAM.Supplement.ExtendHigh
import KAM.Supplement.PastSlowMain
import KAM.III.RotationPhysicalJets
import KAM.III.RotationPath
import KAM.III.RotationLocalData
import KAM.III.RotationTail

/-! True rotation-prefix curves and their physical derivatives. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Filter
open scoped Topology

private theorem chart_tangent_columnR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f H : X}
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

theorem axis_slope_motionR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f H : X}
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
  have hfirst := chart_tangent_columnR hw h hL hf hp hH ho h0 hu he
  have hsecond : axis ω r 0 f = U 0 := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using he 0 h0
  rw [htan,hfirst,← fourierJet_succ,← hsecond] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (ho.mem_nhds h0)] with y hy
  change evalJet (slope (axis ω r 0 (f+y • H))) n (x+c*y) =
    evalJet (slope (U y)) n (x+c*y)
  rw [he y hy]

theorem axis_slope_motion_jacobiR {η : ℝ} {ω C ρ : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) (hH : proj L H = H)
    {w : Strip.Seq} (hρ : 0 < ρ) (hwM : Mem ρ w)
    (haM : Mem ρ (slope (axis ω r 0 f)))
    (hcolumn : Jet.unpack 0 (column ω r 0 f H) = conv (slope (axis ω r 0 f)) w)
    (x c : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => evalJet (slope (axis ω r 0 (f+y • H))) n (x+c*y))
      (slopeMotion (fun k => evalJet (slope (axis ω r 0 f)) k x)
        (fun k => evalJet w k x) c n) 0 := by
  have ht := axis_slope_motionR hw h hL hf hp hH x c n
  rw [hcolumn,evalJet_conv hρ haM hwM (unit_real.plus (Jet.unpack_real _ _).2.differentiated)] at ht
  exact ht.congr_deriv (by unfold slopeMotion; rw [add_comm])

private theorem chart_eval_continuousOnR {S : Set ℂ} {U : ℂ → Strip.Seq} {ρ M : ℝ}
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

theorem axis_slope_jointR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f H : X}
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
  have hcont := chart_eval_continuousOnR (half_pos hρ) ha hA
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

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

theorem curvature_axis_continuousR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f H : X}
    (hp : proj L f = f) (hH : proj L H = H)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ‖f+t • H‖ ≤ Shell.small 2 C r)
    (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => physicalCurvatureJet (axis ω r 0 (f+p.1 • H)) k p.2)
      (Icc (0:ℝ) 1 ×ˢ Set.univ) := by
  let Y := Icc (0:ℝ) 1 ×ˢ (Set.univ : Set ℝ)
  let A := fun n (p : ℝ × ℝ) => evalJet (slope (axis ω r 0 (f+p.1 • H))) n p.2
  have hc (n : ℕ) : ContinuousOn (A n) Y := axis_slope_jointR hw h hL hp hH hf n
  have hne (p : ℝ × ℝ) (hy : p ∈ Y) : A 0 p ≠ 0 := by
    have hP : proj L (f+p.1 • H) = f+p.1 • H := by rw [map_add,map_smul,hp,hH]
    have hu := (finite_prefix h hw le_rfl hL (hf p.1 hy.1) hP).1
    have hA : 1/2 ≤ A 0 p := by
      dsimp [A,evalJet]
      have hρ : (0:ℝ) ≤ (1/32:ℝ)/L := by positivity
      rw [fourierJet_zero,eval_slope hu.deriv (by simpa using hρ),Complex.add_re,Complex.one_re]
      exact physicalSlope_ge hu (by positivity) p.2
    linarith
  have hr (n : ℕ) : ContinuousOn (fun p => A n p/A 0 p) Y := (hc n).div (hc 0) hne
  have hconst (c : ℝ) : ContinuousOn (fun _ : ℝ × ℝ => c) Y := continuousOn_const
  match k with
  | 0 => exact hr 1
  | 1 => exact (hr 2).sub ((hr 1).pow 2)
  | 2 =>
    exact ((hr 3).sub (((hconst 3).mul (hr 1)).mul (hr 2))).add
      ((hconst 2).mul ((hr 1).pow 3))
  | _+3 =>
    exact ((((hr 4).sub (((hconst 4).mul (hr 1)).mul (hr 3))).sub
      ((hconst 3).mul ((hr 2).pow 2))).add (((hconst 12).mul ((hr 1).pow 2)).mul (hr 2))).sub
      ((hconst 6).mul ((hr 1).pow 4))

theorem physical_rotation_lineR {η : ℝ} {ω C : ℝ} (hw : Irrational ω) (h : Shell.Regime ω 2 η C r)
    {L : ℕ} (hL : 0 < L) {f H : X} (hp : proj L f = f) (hH : proj L H = H)
    (s : ℝ) (hf : ‖f+s • H‖ ≤ Shell.small 2 C r)
    {w : Strip.Seq} (hwM : Mem ((1/64:ℝ)/L) w)
    (hcolumn : Jet.unpack 0 (column ω r 0 (f+s • H) H) =
      conv (slope (axis ω r 0 (f+s • H))) w)
    (x c : ℝ) {k : ℕ} (hk : k ≤ 2) :
    let W := fun n => evalJet w n x
    let U := axis ω r 0 (f+s • H)
    let bShift := scaledCurvatureJet (L:ℝ) (fun n => evalJet (slope U) n (x+ω))
    let E := rotationScaledJet (L:ℝ) (fun n => evalJet w n (x+ω)-W n)
    let Z := rotationScaledJet (L:ℝ) (fun n => rotatedCurvatureJet ω U n x)
    HasDerivAt (fun t => rotatedCurvatureJet ω (axis ω r 0 (f+t • H)) k (x+c*(t-s))/(L:ℝ)^k)
      ((W 0+c)*L*Z (k+1) + (L:ℝ)^2*scaledRotationSource bShift E k +
        L*scaledRotationCoupling (rotationScaledJet (L:ℝ) W) Z k) s := by
  let U := axis ω r 0 (f+s • H)
  have hp' : proj L (f+s • H) = f+s • H := by rw [map_add,map_smul,hp,hH]
  have hu := (finite_prefix h hw le_rfl hL hf hp').1
  have hρ : 0 < (1/64:ℝ)/L := by positivity
  have hρ' : 0 ≤ (1/32:ℝ)/L := by positivity
  have hmem : Mem ((1/64:ℝ)/L) (slope U) :=
    ((mem_slope hu.deriv).restrict (by gcongr; norm_num)).1
  have hline (y : ℝ) (n : ℕ) :
      HasDerivAt (fun t => evalJet (slope (axis ω r 0 (f+t • H))) n (y+c*(t-s)))
        (slopeMotion (fun j => evalJet (slope U) j y) (fun j => evalJet w j y) c n) s := by
    have ht := axis_slope_motion_jacobiR hw h hL hf hp' hH hρ hwM hmem hcolumn y c n
    have hinner : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
    have hs := ht.comp_of_eq s hinner (by simp)
    simp only [mul_one] at hs
    apply hs.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change _ = evalJet (slope (axis ω r 0 (f+s • H+(t-s) • H))) n (y+c*(t-s))
    rw [show f+s • H+(t-s) • H = f+t • H by rw [sub_smul]; abel]
  have ha (y : ℝ) : evalJet (slope U) 0 y ≠ 0 := by
    rw [evalJet,fourierJet_zero,eval_slope hu.deriv (by simpa using hρ'),Complex.add_re,
      Complex.one_re]
    exact ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hu hρ' y)).ne'
  have hbase (y : ℝ) : (fun n => evalJet (slope (axis ω r 0 (f+s • H))) n (y+c*(s-s))) =
      fun n => evalJet (slope U) n y := by simp [U]
  have ht := curvatureJet_rotate_hasDeriv (show (L:ℝ) ≠ 0 by positivity) (hbase x) (hbase (x+ω))
    (ha x) (ha (x+ω)) (fun n _ => hline x n) (fun n _ => hline (x+ω) n) hk
  have he (t : ℝ) : x+c*(t-s)+ω = x+ω+c*(t-s) := by ring
  simpa only [rotatedCurvatureJet,physicalCurvatureJet,he] using! ht

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

theorem globalInverseR {η : ℝ} {ω C : ℝ} (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) :
    SingleCost ω ((1/128:ℝ)/L) (globalInverseConstant C*(L:ℝ)^2) := by
  have ht : SingleCost ω ((1/128:ℝ)/L) (scale 2 C ((1/128:ℝ)/L)) := h.bounds _ (by positivity)
  have he : scale 2 C ((1/128:ℝ)/L) = globalInverseConstant C*(L:ℝ)^2 := by
    unfold scale globalInverseConstant
    rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,inv_div]
    ring
  rw [he] at ht
  exact @ht

theorem physical_curvature_jet_boundR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f)
    (x : ℝ) {n : ℕ} (hn : n ≤ 3) :
    |scaledCurvatureJet (L:ℝ) (fun k => evalJet (slope (axis ω r 0 f)) k x) n| ≤
      rotationCurvatureConstant := by
  have hu := (finite_prefix h hw le_rfl hL hf hp).1
  have hs : 0 < (1/32:ℝ)/L := by positivity
  have ha := mem_slope hu.deriv
  have ha' := slope_size hu.deriv hu.small
  have hA : 1/2 ≤ evalJet (slope (axis ω r 0 f)) 0 x := by
    rw [evalJet,fourierJet_zero,eval_slope hu.deriv (by simpa using hs.le),Complex.add_re,
      Complex.one_re]
    exact physicalSlope_ge hu hs.le x
  refine scaledCurvatureJet_bound (by positivity) (by positivity) hA (fun k hk => ?_) hn
  have hk' : k ≤ 4 := (Finset.mem_Icc.mp hk).2
  have ht := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/32) (by norm_num)
    ha ha' hk' x
  norm_num [rotationScaledJet] at ht ⊢
  exact ht

theorem physical_velocity_dataR {η : ℝ} {ω C J m : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) {z : ℂ}
    (hz : ‖z‖ = 1) (hm : 0 ≤ m) (_hJ : 0 ≤ J)
    (hCost : SingleCost ω ((1/128:ℝ)/L) J) :
    ∃ w : Strip.Seq, Mem ((1/64:ℝ)/L) w ∧
      Jet.unpack 0 (column ω r 0 f (m • cosine L z hz)) =
        conv (slope (axis ω r 0 f)) w ∧
      (∀ x : ℝ, ∀ k ≤ 4, |rotationScaledJet (L:ℝ) (fun j => evalJet w j x) k| ≤
        rotationVelocityConstant * m * (L:ℝ)^(-r) * J^2) ∧
      ∀ x : ℝ, ∀ k ≤ 4, |rotationScaledJet (L:ℝ)
        (fun j => evalJet w j (x+ω)-evalJet w j x) k| ≤
        rotationEdgeConstant * m * (L:ℝ)^(-r) * J := by
  let u := axis ω r 0 f
  let H := m • cosine L z hz
  let ρ := (1/32:ℝ)/L
  let σ := (1/128:ℝ)/L
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hρ' : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ L from Nat.one_le_cast.mpr hL]
  have hrel : ρ-σ-σ = (1/64:ℝ)/L := by dsimp [ρ,σ]; ring
  have hsig : 2*σ < ρ := by linarith [show 0 < (1/64:ℝ)/L by positivity]
  have hfU := (finite_prefix h hw le_rfl hL hf hp).1
  have hH : proj L H = H := by rw [show H=m • cosine L z hz from rfl,map_smul,cosine_proj hL z hz]
  obtain ⟨b,hb,hb',hi,hb₀,_⟩ := slope_reciprocal_small ω hρ.le hfU.deriv hfU.small
  have ha := mem_slope hfU.deriv
  have ha' := slope_size hfU.deriv hfU.small
  have hJac : Mem ρ (jacobi ω u) := (ha.product (ha.translate_bound ω).1 hρ.le).1
  obtain ⟨hG,hG'⟩ := source_sup hfU (Jet.unpack_real _ _).2 hρ
    (by rw [← mul_div_assoc]; gcongr; norm_num) (by positivity : (0:ℝ) < L)
    (force_of_proj r hH)
  have hGsize : size (2/(L:ℝ)) (Jet.unpack r H) ≤ m*Real.exp (4*Real.pi)*(L:ℝ)^(-r) := by
    dsimp [H]
    rw [Shell.real_scalar, ((force_of_proj r (cosine_proj hL z hz)).1 (2/(L:ℝ))).scale m |>.2,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left (cosine_source r hL z hz) hm).trans_eq (by ring)
  have ht := tangentialVelocity_bounds h.dio h.tau h.gamma hσ hsig hρ'
    hCost ha ha' hb hb' hb₀ hi hJac hG hG'
  let w := tangentialVelocity ω u b (compose (Jet.unpack r H) u)
  have hmatch := column_jacobi h hw le_rfl hL hf hp hH
    (hb.restrict (by dsimp [ρ]; gcongr; norm_num)).1 hi hb₀
  have hwm : Mem ((1/64:ℝ)/L) w := hrel ▸ ht.1
  have hwb : size ((1/64:ℝ)/L) w ≤
      60*J^2*(m*Real.exp (4*Real.pi)*(L:ℝ)^(-r)) := by
    have hh := ht.2.1.trans (mul_le_mul_of_nonneg_left hGsize (by positivity))
    rwa [hrel] at hh
  have hEm := ht.2.2.1.restrict (show (1/64:ℝ)/L ≤ ρ-σ by linarith)
  have hEb := hEm.2.trans (ht.2.2.2.1.trans (mul_le_mul_of_nonneg_left hGsize (by positivity)))
  refine ⟨w,hwm,hmatch.trans ht.2.2.2.2,?_ ,?_⟩
  · intro x k hk
    have hh := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/64) (by norm_num) hwm hwb hk x
    refine hh.trans_eq ?_
    unfold rotationVelocityConstant
    norm_num [Nat.cast_ofNat]
    ring
  · intro x k hk
    have hh := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/64) (by norm_num) hEm.1 hEb hk x
    change |rotationScaledJet (L:ℝ) (fun j => evalJet (edgeDifference ω w) j x) k| ≤ _ at hh
    simp_rw [evalJet_edge hwm (by positivity : 0 < (1/64:ℝ)/L)] at hh
    refine hh.trans_eq ?_
    unfold rotationEdgeConstant
    norm_num [Nat.cast_ofNat]
    ring

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

private theorem segmentR {η : ℝ} {ω C : ℝ} (hw : Irrational ω) (h : Shell.Regime ω 2 η C r)
    {L : ℕ} (hL : 0 < L) {f : X} (hf : proj L f = f) {z : ℂ} (hz : ‖z‖ = 1)
    {m J : ℝ} (hm : ‖f‖ + |m| ≤ Shell.small 2 C r)
    (hc : SingleCost ω ((1/128:ℝ)/L) J) :
    let w := axis ω r 0 (f + m • cosine L z hz) - axis ω r 0 f
    Mem ((1/64:ℝ)/L) w ∧ size ((1/64:ℝ)/L) w ≤
      (120*J^2*Real.exp (4*Real.pi))*(L:ℝ)^(-r)*|m| := by
  let H := cosine L z hz
  let u := fun y : ℝ => axis ω r 0 (f+y • H)
  let v := fun y : ℝ => Jet.unpack 0 (column ω r 0 (f+y • H) H)
  have hH := cosine_proj hL z hz
  have hn (y : ℝ) (hy : y ∈ Set.Icc (-|m|) |m|) : ‖f+y • H‖ ≤ Shell.small 2 C r := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,show ‖H‖ = 1 from cosine_norm hL z hz,mul_one]
    exact (add_le_add_right (abs_le.mpr hy) _).trans hm
  have hp (y : ℝ) : proj L (f+y • H) = f+y • H := by rw [map_add,map_smul,hf,hH]
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|m|) |m|) (i : ℤ) :
      HasDerivAt (fun x => u x i) (v y i) y :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative h hw le_rfl hL (hn y hy) (hp y) hH))
  have hs := strip_path (ρ := (1/64:ℝ)/L)
    (B := (120*J^2*Real.exp (4*Real.pi))*(L:ℝ)^(-r)) hd (by
      intro y hy
      obtain ⟨hv,hv'⟩ := column_each h hw le_rfl hL (hn y hy) (hp y) hH hc
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
        (by positivity))).trans_eq (by ring)⟩)
  simpa only [u,zero_smul,add_zero,H] using hs

private theorem prefixLogStepR {η : ℝ} {ω C A : ℝ}
    (hw : Irrational ω) (h : Shell.Regime ω 2 η C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (j : ℕ)
    (hc : SingleCost ω ((1/128:ℝ)/(j+1:ℕ)) (A*(j+1:ℕ))) (x : ℝ) :
    let m := ‖proj (j+1) f‖ - ‖proj j f‖
    |logSlope (axisPrefix ω f (j+1)) x-logSlope (axisPrefix ω f j) x| ≤
      logTailConstant A * ((j+1:ℕ):ℝ)^(3-r) * m ∧
    |logCurvature (axisPrefix ω f (j+1)) x-logCurvature (axisPrefix ω f j) x| ≤
      logTailConstant A * ((j+1:ℕ):ℝ)^(4-r) * m := by
  dsimp only
  let L := j+1
  let m := ‖proj L f‖ - ‖proj j f‖
  have hL : 0 < L := Nat.succ_pos j
  have hm : 0 ≤ m := by
    have hh := Wiener.proj_norm j (proj L f)
    rw [Fit.nested (Nat.le_succ _)] at hh
    exact sub_nonneg.mpr hh
  obtain ⟨z,hz,he⟩ := increment_formula j f
  have hb : ‖proj j f‖ + |m| ≤ Shell.small 2 C r := by
    rw [abs_of_nonneg hm]
    dsimp [m]
    rw [add_sub_cancel]
    exact (Wiener.proj_norm _ _).trans hf
  have hs := segmentR hw h hL (proj_embed (Nat.le_succ j) f) hz hb hc
  dsimp only at hs
  rw [← he,abs_of_nonneg hm] at hs
  have h₁ := (finite_prefix h hw le_rfl hL ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl L) f)).1
  have h₂ := (finite_prefix h hw le_rfl hL ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (Nat.le_succ j) f)).1
  have ht := logSlope_increment hL h₁ h₂ hs.1 hs.2 x
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have he₃ : (L:ℝ)^(3-r) = (L:ℝ)^3*(L:ℝ)^(-r) := by
    rw [sub_eq_add_neg,Real.rpow_add hL0]
    norm_num [Real.rpow_natCast]
  have he₄ : (L:ℝ)^(4-r) = (L:ℝ)^4*(L:ℝ)^(-r) := by
    rw [sub_eq_add_neg,Real.rpow_add hL0]
    norm_num [Real.rpow_natCast]
  change _ ≤ logTailConstant A * (L:ℝ)^(3-r)*m ∧
    _ ≤ logTailConstant A * (L:ℝ)^(4-r)*m
  rw [he₃,he₄]
  unfold logTailConstant
  have he₁ : 512*(L:ℝ)*(120*(A*(L:ℝ))^2*Real.exp (4*Real.pi)* (L:ℝ)^(-r)*m) =
      512*(120*A^2*Real.exp (4*Real.pi))*((L:ℝ)^3*(L:ℝ)^(-r))*m := by ring
  have he₂ : (2*256^2+4*32*256)*(L:ℝ)^2*(120*(A*(L:ℝ))^2*Real.exp (4*Real.pi)* (L:ℝ)^(-r)*m) =
      (2*256^2+4*32*256)*(120*A^2*Real.exp (4*Real.pi))*((L:ℝ)^4*(L:ℝ)^(-r))*m := by ring
  exact ⟨ht.1.trans (he₁.trans_le (by gcongr; norm_num)),
    ht.2.trans (he₂.trans_le (by gcongr; norm_num))⟩

private theorem high_prefix_powerR {p u S x : ℝ} (hp : 1 ≤ p)
    (hu : p^(1/2:ℝ) ≤ 2*u) (hS : 0 < S)
    (hs : S ≤ 2*p^(0.49999:ℝ)) (hx : u ≤ x) :
    x^2 ≤ (2*4^(49999:ℝ))*S*(1+x/S)^(50001:ℝ) := by
  have hp0 := zero_lt_one.trans_le hp
  have ha : 0 < p^(0.00001:ℝ) := Real.rpow_pos_of_pos hp0 _
  have hc : p^(0.00001:ℝ)*p^(0.49999:ℝ) = p^(1/2:ℝ) := by
    rw [← Real.rpow_add hp0]
    norm_num
  have hpow : p^(0.00001:ℝ) ≤ 4*(x/S) := by
    have hmul := mul_le_mul_of_nonneg_left hs ha.le
    rw [← mul_assoc, mul_comm (p^(0.00001:ℝ)) (2:ℝ), mul_assoc, hc] at hmul
    have hle : p^(0.00001:ℝ)*S ≤ 4*x := by linarith
    have hh := (le_div_iff₀ hS).mpr hle
    simpa [mul_div_assoc] using hh
  have hpow' : p^(0.49999:ℝ) ≤ 4^(49999:ℝ)*(x/S)^(49999:ℝ) := by
    have h := Real.rpow_le_rpow ha.le hpow (by norm_num : (0:ℝ) ≤ 49999)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith), ← Real.rpow_mul hp0.le] at h
    convert h using 2; norm_num
  have hx0 : 0 ≤ x := by linarith [Real.rpow_pos_of_pos hp0 (1/2:ℝ)]
  have hy : 0 ≤ x/S := div_nonneg hx0 hS.le
  have hS' : S ≤ (2*4^(49999:ℝ))*(x/S)^(49999:ℝ) := by linarith
  have hf := mul_le_mul_of_nonneg_right hS' (show 0 ≤ S*(x/S)^2 by positivity)
  have he : S*(x/S)^2*S = x^2 := by field_simp
  have hm : (x/S)^(49999:ℝ) * (x/S)^2 = (x/S)^(50001:ℝ) := by
    have hy' : 0 < x/S := div_pos (by linarith [Real.rpow_pos_of_pos hp0 (1/2:ℝ)]) hS
    rw [← Real.rpow_two (x/S), ← Real.rpow_add hy']
    norm_num
  calc
    x^2 = S*(S*(x/S)^2) := by rw [mul_comm S (S*(x/S)^2),he]
    _ ≤ (2*4^(49999:ℝ))*(x/S)^(49999:ℝ)*(S*(x/S)^2) := hf
    _ = (2*4^(49999:ℝ))*S*(x/S)^(50001:ℝ) := by rw [← hm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy (by linarith) (by norm_num)) (by positivity)

private theorem slowPrefixMajorantR {ω p u q S C : ℝ} (hw : Irrational ω)
    (hp : 1 ≤ p) (hu : p^(1/2:ℝ) ≤ 2*u) (hS : 1 ≤ S)
    (hs : S ≤ 2*p^(0.49999:ℝ)) (hq : q ≤ S) (hC : 0 < C)
    (hlow : ∀ i : ℕ, 0 < i → (i:ℝ) < u → (chord ω i)⁻¹ ≤ C*(q+i))
    (hhigh : ∀ i : ℕ, 0 < i → u ≤ (i:ℝ) → (chord ω i)⁻¹ ≤ C*(i:ℝ)^2) :
    PrefixMajorant ω S (Real.sqrt spacingConstant * (C*(2*4^(49999:ℝ))*S)) 100002 := by
  intro B _
  have hS0 := zero_lt_one.trans_le hS
  have hK : 1 ≤ (2*4^(49999:ℝ) : ℝ) := by
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 49999)
    exact le_trans h (le_mul_of_one_le_left (by positivity) (by norm_num))
  let D := C*(2*4^(49999:ℝ))*S
  let y := 1+(B:ℝ)/S
  have hD : 0 < D := by dsimp [D]; positivity
  have hy : 1 ≤ y := by dsimp [y]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) B) hS0.le]
  have hy0 := zero_lt_one.trans_le hy
  refine (prefix_sum (ω := ω) (B := B) (D := (D*y^(50001:ℝ))^2) hw (by positivity) ?_).trans_eq ?_
  · intro i hi hiB
    have hiB' : (i:ℝ) ≤ B := by exact_mod_cast hiB
    have hiy : 1+(i:ℝ)/S ≤ y := by dsimp [y]; linarith [div_le_div_of_nonneg_right hiB' hS0.le]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ 2
    rcases lt_or_ge (i:ℝ) u with hiu|hiu
    · refine (hlow i hi hiu).trans ?_
      have hq' : q+(i:ℝ) ≤ S*y := by
        dsimp [y]
        have he : S*((B:ℝ)/S) = B := by field_simp
        rw [mul_add,mul_one,he]
        linarith
      have hy' : y ≤ y^(50001:ℝ) := by
        conv_lhs => rw [← Real.rpow_one y]
        exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
      have hle := mul_le_mul (mul_le_mul_of_nonneg_left hK hC.le)
        (mul_le_mul_of_nonneg_left hy' hS0.le) (by positivity) (by positivity)
      calc
        C*(q+i) ≤ C*(S*y) := mul_le_mul_of_nonneg_left hq' hC.le
        _ ≤ C*(2*4^(49999:ℝ))*(S*y^(50001:ℝ)) := by simpa only [mul_one] using hle
        _ = D*y^(50001:ℝ) := by dsimp [D]; simp only [mul_assoc]
    · refine (hhigh i hi hiu).trans ?_
      have hh := high_prefix_powerR hp hu hS0 hs hiu
      refine (mul_le_mul_of_nonneg_left hh hC.le).trans ?_
      have hh' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity : 0 ≤ 1+(i:ℝ)/S) hiy (by norm_num : (0:ℝ) ≤ 50001))
        hD.le
      exact (le_of_eq (by dsimp [D]; ring)).trans hh'

  · change spacingConstant * (D*y^(50001:ℝ))^2 =
      (Real.sqrt spacingConstant * D)^2*y^(100002:ℝ)
    have he : (y^(50001:ℝ))^2 = y^(100002:ℝ) := by
      rw [← Real.rpow_two (y^(50001:ℝ)), ← Real.rpow_mul hy0.le]
      norm_num
    rw [mul_pow D, mul_pow (Real.sqrt spacingConstant),Real.sq_sqrt spacingConstant_pos.le,he]
    ring

/-- Above the next first jump, the bracketing denominator belongs to the
quadratic-cap part of the continued fraction. -/
private theorem ready_upper_divisor {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j k : ℕ) (hk : 0 < k) (hu : h.U (j+1) ≤ k) :
    (chord ω k)⁻¹ ≤ (k:ℝ)^2 := by
  obtain ⟨i, hi, hi'⟩ := CF.bracket hw hk
  have hind : h.index (j+1) ≤ i := by
    by_contra! hn
    have hle := KAM.II.den_mono hw (show i+1 ≤ h.index (j+1) by omega)
    exact (not_le_of_gt hi') (hle.trans hu)
  have hstart : h.index 0 ≤ i := (h.index_mono (Nat.zero_le (j+1))).trans hind
  let p := CF.pair hw i
  have hpq : p.q < p.Q := hi.trans_lt hi'
  have hQ' : (p.Q:ℝ) ≤ 2*(k:ℝ)^2 := by
    refine (h.successor_sharp i hstart).trans ?_
    rw [Real.rpow_two]
    gcongr
  have hb := (p.chord_pair hpq).1.trans
    (mul_le_mul_of_nonneg_left (p.chord_best hpq hk hi') p.Qpos.le)
  change 2 ≤ (p.Q:ℝ)*chord ω k at hb
  have hc := chord_pos hw (by exact_mod_cast Nat.ne_of_gt hk : (k:ℤ) ≠ 0)
  apply (inv_le_iff_one_le_mul₀ hc).2
  nlinarith only [hb, mul_le_mul_of_nonneg_right hQ' hc.le]

theorem ReadyPairs.slowInverse {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) {L : ℕ} (hL : 0 < L)
    (hlow : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ L) (hhigh : (L:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    SingleCost ω ((1/128:ℝ)/L) (slowInverseConstant*L) := by
  let p : ℝ := h.P (j+1)
  let u : ℝ := h.U (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hu : p ≤ 2*u^2 := by dsimp [p,u]; exact_mod_cast (h.P_bounds (j+1)).2
  have he : p^(1/2:ℝ) ≤ 2*u := by
    have ht : p ≤ (2*u)^2 := by nlinarith [sq_nonneg u]
    have hh := Real.rpow_le_rpow (zero_le_one.trans hp) ht (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← Real.rpow_two (2*u),← Real.rpow_mul (by positivity : 0 ≤ 2*u)] at hh
    norm_num at hh
    exact hh
  have hq : (h.Q j:ℝ) ≤ L := (h.previous_Q j).trans
    ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.167775:ℝ) ≤ 0.27)).trans hlow)
  have hb : (L:ℝ) ≤ 2*p^(0.49999:ℝ) := hhigh.trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs := slowPrefixMajorantR (q := (h.Q j:ℝ)) (C := 1) hw hp he
    (Nat.one_le_cast.mpr hL) hb hq zero_lt_one (by
      intro i hi hiu
      rw [one_mul]
      exact h.below_U j i hi (Nat.cast_lt.mp hiu))
    (by
      intro i hi hiu
      rw [one_mul]
      exact ready_upper_divisor h j i hi (Nat.cast_le.mp hiu))
  have hM : 0 < Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * (L:ℝ)) :=
    mul_pos (Real.sqrt_pos_of_pos spacingConstant_pos) (by positivity)
  have ht : SingleCost ω ((1/128:ℝ)/L) (prefixSingleFactor 100002 (1/128) *
      (Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * L))) :=
    hs.singleCost hw (Nat.one_le_cast.mpr hL) hM
    (by norm_num) (by norm_num : (0:ℝ) < 1/128)
  have he' : prefixSingleFactor 100002 (1/128) *
        (Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * L)) = slowInverseConstant*L := by
    unfold slowInverseConstant
    ring
  rw [he'] at ht
  exact @ht

theorem paper_log_tailR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (x : ℝ) :
    |logSlope (axisPrefix ω f H) x-logSlope (axisPrefix ω f N) x| ≤
      logTailConstant slowInverseConstant * R^(3-r)*‖f‖ ∧
    |logCurvature (axisPrefix ω f H) x-logCurvature (axisPrefix ω f N) x| ≤
      logTailConstant slowInverseConstant * R^(4-r)*‖f‖ := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) _).trans_le hR
  let T := logTailConstant slowInverseConstant
  have hT : 0 ≤ T := by unfold T logTailConstant; positivity
  have ht (n : ℕ) (hn : N ≤ n) (hnH : n ≤ H) :
      |logSlope (axisPrefix ω f n) x-logSlope (axisPrefix ω f N) x| ≤
        T*R^(3-r)*(‖proj n f‖-‖proj N f‖) ∧
      |logCurvature (axisPrefix ω f n) x-logCurvature (axisPrefix ω f N) x| ≤
        T*R^(4-r)*(‖proj n f‖-‖proj N f‖) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have nlt : n ≤ H := (Nat.le_succ _).trans hnH
      obtain ⟨ih₀,ih₁⟩ := ih nlt
      have hl : R ≤ ((n+1:ℕ):ℝ) := by
        rw [Nat.cast_add,Nat.cast_one]
        linarith [show (N:ℝ) ≤ n from Nat.cast_le.mpr hn]
      have hu : ((n+1:ℕ):ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ) :=
        (Nat.cast_le.mpr hnH).trans hH
      have hc : SingleCost ω ((1/128:ℝ)/(n+1:ℕ)) (slowInverseConstant*(n+1:ℕ)) :=
        h.slowInverse j (Nat.succ_pos n) (hR.trans hl) hu
      obtain ⟨he₀,he₁⟩ := prefixLogStepR hw hReg hf n hc x
      have hn' : 0 ≤ ‖proj (n+1) f‖-‖proj n f‖ := by
        have hh := Wiener.proj_norm n (proj (n+1) f)
        rw [Fit.nested (Nat.le_succ _)] at hh
        exact sub_nonneg.mpr hh
      have hmono {s : ℝ} (hs : s ≤ 0) :
          T*((n+1:ℕ):ℝ)^s*(‖proj (n+1) f‖-‖proj n f‖) ≤
          T*R^s*(‖proj (n+1) f‖-‖proj n f‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hl hs) hT) hn'
      have hsum {g : ℕ → ℝ} {s : ℝ} (hs : s ≤ 0)
          (hstep : |g (n+1)-g n| ≤ T*((n+1:ℕ):ℝ)^s*(‖proj (n+1) f‖-‖proj n f‖))
          (hprior : |g n-g N| ≤ T*R^s*(‖proj n f‖-‖proj N f‖)) :
          |g (n+1)-g N| ≤ T*R^s*(‖proj (n+1) f‖-‖proj N f‖) :=
        (abs_sub_le _ _ _).trans ((add_le_add (hstep.trans (hmono hs)) hprior).trans_eq (by ring))
      exact ⟨hsum (g := fun n => logSlope (axisPrefix ω f n) x) (by norm_num [r]) he₀ ih₀,
        hsum (g := fun n => logCurvature (axisPrefix ω f n) x) (by norm_num [r]) he₁ ih₁⟩
  obtain ⟨ht₀,ht₁⟩ := ht H hNH le_rfl
  have hm : ‖proj H f‖-‖proj N f‖ ≤ ‖f‖ :=
    (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  exact ⟨ht₀.trans (mul_le_mul_of_nonneg_left hm (by positivity)),
    ht₁.trans (mul_le_mul_of_nonneg_left hm (by positivity))⟩

end KAM.III
