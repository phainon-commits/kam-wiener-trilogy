import KAM.III.RationalNearAbsolute

noncomputable section
namespace KAM.III
open Classical Filter

set_option maxHeartbeats 900000 in
theorem rational_near_ready_of_absolute {C K Kχ : ℝ} (a : RationalNearParameters) (hC : 1 ≤ C)
    (absB : RationalNearAbsolute C K Kχ a) :
    ∀ᶠ P : ℝ in atTop, Nonempty (RationalNearReady P C K Kχ a) := by
  let constants : Finset ℝ := {32*C,16*C,16*C^2,8*a.R,4*a.N,
    8*C+4*C*(2*a.R),8*C+4*C*a.N,2+rationalJetCost C*(2+a.N),
    a.H^2+1,a.B,a.B*(2*C+1),8*a.M^2,128*a.M^10,Flow.jetCost,a.total,
    2,4,16,64,128,640}
  have htop : ∀ᶠ P : ℝ in atTop, rationalFixedBound constants+1 ≤ P^(0.000005:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.000005)).eventually
      (eventually_ge_atTop (rationalFixedBound constants+1))
  filter_upwards [eventually_ge_atTop (1:ℝ),htop] with P hp ht
  have strict {x : ℝ} (hx : x∈constants) {b : ℝ} (hb : 0.000005 ≤ b) : x < P^b :=
    (show x < rationalFixedBound constants+1 by linarith only [rational_fixed_le hx]).trans_le
      (ht.trans (pow_order hp hb))
  have upper {x : ℝ} (hx : x∈constants) {b : ℝ} (hb : 0.000005 ≤ b) : x ≤ P^b := (strict hx hb).le
  have hNR : 4*a.R ≤ a.N := absB.N_near
  have hNH : 8*max C 10 ≤ a.N := absB.N_height
  have hM : 512 ≤ a.M := absB.M_lo
  have hr₀ : 1 ≤ a.R := absB.radius
  have hr₁ : 32*C ≤ a.R := absB.radius_lo
  have hNear : 8*a.R ≤ P^(0.437:ℝ) := upper (by simp [constants]) (by norm_num)
  let base : RationalCenterBudget P C (2*a.R) :=
    ⟨a.N,a.G,absB.N_lo,absB.N_norm,absB.N_size,
      by linarith only [hNear],by linarith only [hNR],absB.G_exp,
      absB.G_shift,absB.G_curv,absB.G_lo,
      upper (by simp [constants]) (by norm_num)⟩
  have hMjet : 2*(a.N+8*Real.exp 1+8*(2*C+4*C^2)) ≤ a.M := absB.M_jet
  let fine : RationalFineBudget P C a.R :=
    ⟨a.N,a.M,by linarith only [hNR,hr₀],hNH,by linarith only [hM],
      hMjet.trans (le_mul_of_one_le_left (by linarith only [hM]) hC),
      upper (by simp [constants]) (by norm_num),upper (by simp [constants]) (by norm_num),
      upper (by simp [constants]) (by norm_num),
      by have H : 8*a.R ≤ P^(0.19:ℝ) := upper (by simp [constants]) (by norm_num)
         linarith only [H,hr₀],
      strict (by simp [constants]) (by norm_num)⟩
  have he₀ : 0 ≤ a.E₀ := absB.cost₀_nonneg
  have he₁ : 0 ≤ a.E₁ := absB.cost₁_nonneg
  have htotal : 0 ≤ a.total := by unfold RationalNearParameters.total; positivity
  have hT₀ : 8*rotatedTaylorCost₀ ≤ a.M := absB.interval_t₀
  have hT₁ : 8*rotatedTaylorCost₁ ≤ a.M := absB.interval_t₁
  refine ⟨{
    center := base
    fine := fine
    center_N := rfl
    center_K := rfl
    fine_N := rfl
    fine_M := rfl
    radius := hr₀
    radius_lo := hr₁
    large := strict (by simp [constants]) (by norm_num)
    mesh := upper (by simp [constants]) (by norm_num)
    dominance := upper (by simp [constants]) (by norm_num)
    jet := upper (by simp [constants]) (by norm_num)
    H_lo := absB.H_lo
    H_cover := absB.H_cover
    H_late := upper (by simp [constants]) (by norm_num)
    B_lo := absB.B_lo
    B_late := upper (by simp [constants]) (by norm_num)
    B_prof := upper (by simp [constants]) (by norm_num)
    M_lo := hM
    M_h := absB.M_h
    M_N := absB.M_N
    M_C := absB.M_C
    M_late := upper (by simp [constants]) (by norm_num)
    late₀ := upper (by simp [constants]) (by norm_num)
    late₁ := upper (by simp [constants]) (by norm_num)
    late₂ := upper (by simp [constants]) (by norm_num)
    late₃ := ?_
    labels := upper (by simp [constants]) (by norm_num)
    interval_e := absB.interval_e
    interval_c₀ := absB.interval_c₀
    interval_c₁ := absB.interval_c₁
    interval_t₀ := by linarith only [hT₀]
    interval_t₁ := by linarith only [hT₁]
    interval_var := absB.interval_var
    interval_late := upper (by simp [constants]) (by norm_num)
    interval_late₁ := upper (by simp [constants]) (by norm_num)
    interval_ret := upper (by simp [constants]) (by norm_num)
    cost₀_nonneg := he₀
    cost₁_nonneg := he₁
    cost₀ := absB.cost₀
    costG := absB.costG
    costRegular := absB.costRegular
    costDiscard := absB.costDiscard
    total_late := ⟨hp,htotal,upper (by simp [constants]) le_rfl⟩ }⟩
  have H : 8*a.R ≤ P^(0.0016:ℝ) := upper (by simp [constants]) (by norm_num)
  linarith only [H,hr₀]

theorem rational_near_ready_late (C K Kχ : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ P : ℝ in atTop, Nonempty (RationalNearReady P C K Kχ (rational_near_parameters C K Kχ)) :=
  rational_near_ready_of_absolute _ hC (rational_near_absolute C K Kχ)

end KAM.III