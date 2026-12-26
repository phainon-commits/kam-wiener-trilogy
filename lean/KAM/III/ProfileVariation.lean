import KAM.III.Profile

/-! The scalar comparison in the finite-optimizer argument. -/
noncomputable section
namespace KAM.III.Profile
open Filter Set Topology
open scoped Topology

theorem variation_slope {a b G R M ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, 0 < t → t < ε → (b+a*t)*(G-R*t-M*t^2) ≤ b*G) :
    a*G ≤ b*R := by
  let F : ℝ → ℝ := fun t => a*G-b*R-(a*R+b*M)*t-a*M*t^2
  have hc : Continuous F := by unfold F; fun_prop
  have hF : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with t ht ht'
    have ht₀ : 0 < t := ht
    apply nonpos_of_mul_nonpos_left ?_ ht₀
    dsimp [F]
    nlinarith only [h t ht₀ ht']
  have hh := le_of_tendsto hc.continuousWithinAt hF
  dsimp [F] at hh
  nlinarith

/-- The per-mode inequality after a perturbation whose Wiener cost is
lowered by one real Fourier pair. -/
theorem frequency_bound {T G R v w z M ε : ℝ} (hT : 0 < T) (hG : 0 < G)
    (hv : 0 < v) (hε : 0 < ε)
    (h : ∀ t, 0 < t → t < ε →
      (1-2*Real.pi*(z-t*(Real.sqrt 2*w*v))/T)*(G-R*v*t-M*t^2) ≤
      (1-2*Real.pi*z/T)*G) :
    w ≤ R*(T-2*Real.pi*z)/(2*Real.pi*Real.sqrt 2*G) := by
  let a := (2*Real.pi*Real.sqrt 2*w*v)/T
  let b := 1-2*Real.pi*z/T
  have hi (t : ℝ) (ht : 0 < t) (ht' : t < ε) :
      (b+a*t)*(G-(R*v)*t-M*t^2) ≤ b*G := by
    rw [show b+a*t = 1-2*Real.pi*(z-t*(Real.sqrt 2*w*v))/T by dsimp [a,b]; ring]
    exact h t ht ht'
  have hc := variation_slope hε hi
  let c := 2*Real.pi*Real.sqrt 2
  have hcc : 0 < c := by dsimp [c]; positivity
  have hj : w*(c*G) ≤ R*(T-2*Real.pi*z) := by
    apply (mul_le_mul_iff_right₀ hv).mp
    have d : (v*(w*(c*G)))/T ≤ (v*(R*(T-2*Real.pi*z)))/T := by
      convert hc using 1 <;> dsimp [a,b,c] <;> field_simp [hT.ne']
    exact (div_le_div_iff_of_pos_right hT).1 d
  exact (le_div_iff₀ (mul_pos hcc hG)).2 hj

end KAM.III.Profile
