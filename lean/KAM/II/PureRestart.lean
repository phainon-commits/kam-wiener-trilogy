import KAM.II.PureModes
import KAM.I.NewtonDescent

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

def expBound : ℝ := Real.exp (4*Real.pi)
def slopeBound : ℝ := (2*Real.pi)*expBound
def defectBound : ℝ := slopeBound*expBound

theorem expBound_pos : 0 < expBound := Real.exp_pos _
theorem slopeBound_pos : 0 < slopeBound := mul_pos (by positivity) expBound_pos
theorem defectBound_pos : 0 < defectBound := mul_pos slopeBound_pos expBound_pos

def unitWave (a : ℝ) (z : ℂ) : Seq := a • harmonic 1 z

theorem mem_unitWave (a : ℝ) (z : ℂ) (R : ℝ) : Mem R (unitWave a z) :=
  ((harmonic_mem 1 z R).scale (a:ℂ)).1

theorem D_unitWave (a : ℝ) (z : ℂ) :
    D (unitWave a z) = (a:ℂ) • D (harmonic 1 z) := by
  funext k
  simp only [D, Coeff.diagonal_apply, unitWave, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem mem_D_unitWave (a : ℝ) (z : ℂ) (R : ℝ) : Mem R (D (unitWave a z)) := by
  rw [D_unitWave]
  exact ((harmonic_mem_D 1 z R).scale (a:ℂ)).1

theorem norm_unitWave (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    size 2 (unitWave a z) ≤ |a| * expBound := by
  change size 2 ((a:ℂ) • harmonic 1 z) ≤ _
  rw [((harmonic_mem 1 z 2).scale (a:ℂ)).2, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Nat.cast_one, mul_one, expBound, show 2*Real.pi*2 = 4*Real.pi by ring] using
    harmonic_size_le 1 z hz 2

theorem norm_D_unitWave (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    size 2 (D (unitWave a z)) ≤ |a| * slopeBound := by
  rw [D_unitWave, ((harmonic_mem_D 1 z 2).scale (a:ℂ)).2, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Nat.cast_one, mul_one, expBound, slopeBound, show 2*Real.pi*2 = 4*Real.pi by ring]
    using harmonic_D_size_le 1 z hz 2

theorem eval_unitWave (a : ℝ) (z x : ℂ) :
    eval (unitWave a z) x = (a:ℂ) * eval (harmonic 1 z) x :=
  eval_scale (harmonic 1 z) a x

theorem unitWave_zero (a : ℝ) (z : ℂ) : unitWave a z 0 = 0 := by
  simp [unitWave, Pi.smul_apply, harmonic_zero 1 (by decide)]
  
theorem unitWave_real (a : ℝ) (z : ℂ) : RealSeq (unitWave a z) := by
  intro k
  simp only [unitWave, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [harmonic_real]

theorem linear_wave (ω a δ : ℝ) (z x : ℂ) (h : a * chord ω 1^2 = δ) :
    Newton.lift (unitWave (-a) z) (x+ω) + Newton.lift (unitWave (-a) z) (x-ω) -
      2 * Newton.lift (unitWave (-a) z) x = eval (unitWave δ z) x := by
  simp only [Newton.lift, eval_unitWave, Complex.ofReal_neg]
  have h₁ := harmonic_laplace ω 1 z x
  simp only [Nat.cast_one, Complex.real_smul, Complex.ofReal_neg] at h₁
  have h' : (a:ℂ) * ((chord ω 1^2 : ℝ):ℂ) = (δ:ℂ) := by exact_mod_cast h
  rw [← h']
  linear_combination -(a:ℂ)*h₁

theorem linear_defect (ω a δ : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (h : a * chord ω 1^2 = δ)
    (ha₁ : a*expBound ≤ 1/2) (x : ℂ) (hx : |x.im| ≤ 1) :
    ‖Flux.defect (ω:ℂ) (eval (unitWave δ z)) (Newton.lift (unitWave (-a) z)) x‖ ≤
      defectBound*δ*a := by
  let u := unitWave (-a) z
  let F := unitWave δ z
  have hmem := mem_unitWave (-a) z 2
  have hm : ‖eval u x‖ ≤ a*expBound := (hmem.eval_bound (hx.trans (by norm_num))).trans
    (by simpa [u, abs_of_nonneg ha] using norm_unitWave (-a) z hz)
  have h₁ : x ∈ tube (3/2) := hx.trans (by norm_num)
  have h₂ : Newton.lift u x ∈ tube (3/2) := by
    change |(x+eval u x).im| ≤ _
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm (eval u x)])
  have hF := mem_unitWave δ z 2
  have hDF := mem_D_unitWave δ z 2
  have hb (y : ℂ) (hy : y ∈ tube (3/2)) : ‖eval (D F) y‖ ≤ δ*slopeBound :=
    (hDF.eval_bound (hy.trans (by norm_num))).trans
      (by simpa [F,abs_of_nonneg hδ] using norm_D_unitWave δ z hz)
  have hg := increment (tube_convex (3/2)) (fun y hy => hF.hasDeriv (lt_of_le_of_lt hy (by norm_num)))
    hb h₁ h₂
  unfold Flux.defect
  rw [linear_wave ω a δ z x h, ← norm_sub_rev]
  change ‖eval F (Newton.lift u x)-eval F x‖ ≤ _
  refine hg.trans ?_
  rw [Newton.lift,add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hδ slopeBound_pos.le)).trans_eq
    (by unfold defectBound; ring)

/-- A fixed-width restart from the actual linear response at the observed
divisor. The correction bound here retains the factor a explicitly. -/
theorem scaled_restart (ω τ γ C a δ : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (h : a * chord ω 1^2 = δ)
    (ha₁ : a*expBound ≤ 1/2)
    (hs : a*slopeBound + cost τ C (1/28) * (defectBound*δ*a) ≤ 1/16)
    (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : dioph ω τ γ) (hC : 0 < C)
    (hcost : ∀ σ : ℝ, 0 < σ → SingleCost ω σ (scale τ C σ))
    (hi : cost τ C (1/28) * ratio τ * (defectBound*δ*a) ≤ 1/2) :
    ∃ u, Solution ω (1/2) (unitWave δ z) u ∧ RealSeq u ∧
      size (1/2) (u-unitWave (-a) z) ≤ (1/28) * (cost τ C (1/28) * (defectBound*δ*a)) := by
  let e := defectBound*δ*a
  let w := unitWave (-a) z
  let F := unitWave δ z
  have he : 0 ≤ e := by unfold e; have := defectBound_pos; positivity
  have hsetup : Setup ω τ γ C (1/2) (1/28) e F :=
    ⟨hτ,hγ,hd,hC,hcost,⟨mem_unitWave δ z,unitWave_zero δ z⟩,by norm_num,by norm_num,
      by norm_num,he,hi⟩
  have hwidth : width (1/2) (1/28) 0 = 1 := by norm_num [width,loss]
  have hw : size 1 (D w) ≤ a*slopeBound :=
    (((mem_D_unitWave (-a) z 2).restrict (by norm_num : (1:ℝ) ≤ 2)).2).trans
      (by simpa [w,abs_of_nonneg ha] using norm_D_unitWave (-a) z hz)
  have hb : 0 ≤ cost τ C (1/28)*e := mul_nonneg (cost_pos τ hC (by norm_num)).le he
  have hstate : State ω τ C (1/2) (1/28) e F 0 w := by
    constructor
    · rw [hwidth]
      exact ⟨unitWave_zero (-a) z,mem_unitWave (-a) z 1,mem_D_unitWave (-a) z 1,
        hw.trans (by linarith),fun x hx => linear_defect ω a δ z hz ha hδ h ha₁ x hx.le⟩
    · rw [hwidth,budget,loss_zero]
      exact (add_le_add_left hw _).trans hs
  obtain ⟨u,hu,hpr,hu',_⟩ := hsetup.solve hstate
  exact ⟨u,hu,hpr.real hsetup (unitWave_real δ z) (unitWave_real (-a) z),hu'⟩

end KAM.II.Pure

