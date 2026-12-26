import KAM.III.ProfileForceFourier
import KAM.III.PairTail
import KAM.II.ColumnTrajectory

/-! Real-axis truncation at the preliminary-force cutoff. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter
open scoped Topology
open Wiener (X proj)

theorem displacement_norm_zero (x : X) : ‖x‖ = size 0 (Jet.unpack 0 x) := by
  rw [Jet.unpack_norm 0]
  simp [Wiener.size,Wiener.weight,size,Strip.mass,Strip.weight]

theorem window_actual_tail {ω C t : ℝ} (a : Assumptions ω 2 1 r 0)
    (reg : Shell.Regime ω 2 1 C r) {N : ℕ} (w : Window ω N)
    (ht : 0 < t) (hs : t ≤ Shell.small 2 C r) (f : X) (hf : ‖f‖ ≤ t) :
    ‖Shell.actual ω r 0 f-Shell.actual ω r 0 (proj N f)‖ ≤
      Window.stripFactor r 0 1 * w.eps r 0 * ‖f-proj N f‖ := by
  have hlim := ((actual_limit a reg ht hs hf).sub_const (Shell.actual ω r 0 (proj N f))).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with L hL
  have hNL : N ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := (le_max_right _ _).trans hL
  have hparam := w.partial_distance a reg (hf.trans hs) L hNL le_rfl
  have hP := (hparam.1.restrict (by positivity : 0 ≤ (1/64:ℝ)/(L:ℝ))).2.trans hparam.2
  have hcost : 0 ≤ Window.stripFactor r 0 1*w.eps r 0 :=
    mul_nonneg (Window.stripFactor_pos a).le (w.eps_pos a).le
  have hsum : ‖proj N f‖+‖f-proj N f‖=‖f‖ := Wiener.proj_sum N f
  have hM : ‖proj L f‖-‖proj N f‖ ≤ ‖f-proj N f‖ := by linarith [Wiener.proj_norm L f]
  rw [displacement_norm_zero,map_sub]
  exact hP.trans (mul_le_mul_of_nonneg_left hM hcost)

theorem preliminary_eps_uniform {ω : ℝ} (a : Assumptions ω 2 1 r 0)
    {N : ℕ} (w : Window ω N) :
    w.eps r 0 ≤ (128*Real.pi)^2+1 := by
  let K : ℝ := (N:ℝ)+1
  have hK : 1 ≤ K := first_ge N
  have hK₀ := zero_lt_one.trans_le hK
  have hQ := w.Q_upper a
  have hP : (w.P:ℝ)^2 ≤ (8*K)^2 :=
    pow_le_pow_left₀ w.Ppos.le (w.P_le) 2
  have H : (w.Q:ℝ) ≤ (128*Real.pi)*K^2 := by
    rw [Real.rpow_two] at hQ
    have HH := hQ.trans (mul_le_mul_of_nonneg_left hP (by positivity : 0≤2*Real.pi/1))
    exact HH.trans_eq (by ring)
  have hPow := pow_le_pow_left₀ w.Qpos.le H 2
  have hA : (w.Q:ℝ)^2*K^(-r) ≤ (128*Real.pi)^2 := by
    refine (mul_le_mul_of_nonneg_right hPow (by positivity)).trans ?_
    rw [mul_pow,mul_assoc,← pow_mul,← Real.rpow_natCast K,← Real.rpow_add hK₀]
    norm_num
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num [r]))
  have hB := a.rho_upper N
  rw [sub_zero] at hB
  have hB' : rho ω r N ≤ 1 := hB.trans (by
    norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num [r]))
  unfold Window.eps
  rw [sub_zero,neg_zero,Real.rpow_zero,mul_one]
  exact add_le_add hA hB'

theorem displacement_sup_of_norm {ω : ℝ} {f g : X} (x : ℝ) :
    |Shell.realLift (axis ω r 0 f) x-Shell.realLift (axis ω r 0 g) x| ≤
      ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let F := axis ω r 0 f
  let G := axis ω r 0 g
  have hMem (q : X) : Strip.Mem 0 (Jet.unpack 0 q) := by
    unfold Strip.Mem Strip.mass
    simp only [Strip.weight,zero_mul,mul_zero,Real.exp_zero,one_mul]
    change Summable (fun k => ‖Wiener.coeff (Wiener.weight 0) q.val k‖)
    simpa only [Wiener.Mem,Wiener.weight,Real.rpow_zero,one_mul] using
      Wiener.mem_coeff (Wiener.weight_pos 0) q.val
  have hF := hMem (Shell.actual ω r 0 f)
  have hG := hMem (Shell.actual ω r 0 g)
  change Mem 0 F at hF
  change Mem 0 G at hG
  rw [displacement_norm_zero,map_sub]
  change |Shell.realLift F x-Shell.realLift G x| ≤ size 0 (F-G)
  unfold Shell.realLift
  rw [add_sub_add_left_eq_sub,← Complex.sub_re,← Jet.eval_sub hF hG le_rfl]
  exact (Complex.abs_re_le_norm _).trans ((hF.sub hG).1.eval_bound (by simp))

end KAM.III.Profile
