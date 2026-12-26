import KAM.II.PureArithmetic

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

/-- For the rescaled rotation and force, the fixed-width solution differs
from its linear response by a constant times m times its actual amplitude. -/
theorem uniform_restart {τ γ r : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (hr : 2*τ+1 ≤ r) :
    ∃ η B : ℝ, 0 < η ∧ 0 < B ∧
    ∀ {ω : ℝ}, Irrational ω → dioph ω τ γ → ∀ (q : ℕ), 0 < q → ∀ (m : ℝ), 0 ≤ m → m ≤ η →
    ∀ (z : ℂ), ‖z‖ = 1 →
      ∃ u, Solution ((q:ℝ)*ω) (1/2) (unitWave (m*(q:ℝ)^(1-r)) z) u ∧
        RealSeq u ∧ size (1/2) (u-unitWave (-(m*(q:ℝ)*strength ω r q)) z) ≤
          B*m*(m*(q:ℝ)*strength ω r q) := by
  obtain ⟨C₀,hC₀,hstd⟩ := standard_bounds hτ
  let C := C₀/γ
  let A := γ⁻¹^2
  let B := cost τ C (1/28)*defectBound
  let R := ratio τ
  have hC : 0 < C := div_pos hC₀ hγ
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := mul_pos (cost_pos τ hC (by norm_num)) defectBound_pos
  have hR : 0 < R := (by norm_num : 0 < (1:ℝ)).trans_le (ratio_lower hτ)
  have hAE := mul_nonneg hA.le expBound_pos.le
  have hAS := mul_nonneg hA.le slopeBound_pos.le
  have hAB := mul_nonneg hA.le hB.le
  have hABR := mul_nonneg hAB hR.le
  let D₀ := 1 + A*expBound + A*slopeBound + A*B + A*B*R
  have hD₀ : 0 < D₀ := by
    unfold D₀
    have := expBound_pos
    have := slopeBound_pos
    positivity
  let η := min 1 (1/(64*D₀))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η, B, hη, hB, ?_⟩
  intro ω hω hd q hq m hm hmeta z hz
  have hm₁ : m ≤ 1 := hmeta.trans (min_le_left _ _)
  have hsmall : m*D₀ ≤ 1/64 := by
    have h := (le_div_iff₀ (show 0 < 64*D₀ by positivity)).1 (hmeta.trans (min_le_right _ _))
    linarith
  let a := m*(q:ℝ)*strength ω r q
  let δ := m*(q:ℝ)^(1-r)
  let c := C*(q:ℝ)^τ
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ha : 0 ≤ a := by unfold a; have := strength_nonneg ω r q; positivity
  have haA : a ≤ m*A := by
    unfold a A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (strength_bound hγ hd hr hq) hm
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hc : 0 < c := by unfold c; positivity
  have hγ₁ : 0 < γ/(q:ℝ)^τ := by positivity
  have hd₁ := dioph_rescale hd q hq
  have hc' : c = C₀/(γ/(q:ℝ)^τ) := by unfold c C; rw [div_div_eq_mul_div]; ring
  have hb := hstd hγ₁ hd₁
  rw [← hc'] at hb
  have hS : cost τ c (1/28) * (defectBound*δ*a) ≤ B * m * a := by
    unfold c
    rw [cost_rescale]
    calc
      _ = B*m*a * (((q:ℝ)^τ)^2 * (q:ℝ)^(1-r)) := by unfold B δ; ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_loss τ r hr hq) (by positivity : 0 ≤ B*m*a)
  have hE : a*expBound ≤ 1/2 := by
    have h₀ : A*expBound ≤ D₀ := by
      unfold D₀
      have := expBound_pos
      have := slopeBound_pos
      nlinarith
    calc
      _ ≤ m*A*expBound := mul_le_mul_of_nonneg_right haA expBound_pos.le
      _ = m*(A*expBound) := by ring
      _ ≤ m*D₀ := by gcongr
      _ ≤ _ := hsmall.trans (by norm_num)
  have hbnd : B*m*a ≤ m*(A*B) := by
    calc
      _ ≤ B*1*a := by gcongr
      _ ≤ B*1*(m*A) := by gcongr
      _ = _ := by ring
  have hBS : a*slopeBound + cost τ c (1/28)*(defectBound*δ*a) ≤ 1/16 := by
    have h₀ : A*slopeBound + A*B ≤ D₀ := by
      unfold D₀
      have := expBound_pos
      nlinarith
    calc
      _ ≤ (m*A)*slopeBound + m*(A*B) :=
        add_le_add (mul_le_mul_of_nonneg_right haA slopeBound_pos.le) (hS.trans hbnd)
      _ = m*(A*slopeBound+A*B) := by ring
      _ ≤ m*D₀ := by gcongr
      _ ≤ _ := hsmall.trans (by norm_num)
  have hI : cost τ c (1/28)*ratio τ*(defectBound*δ*a) ≤ 1/2 := by
    have h₀ : A*B*R ≤ D₀ := by
      unfold D₀
      have := expBound_pos
      have := slopeBound_pos
      nlinarith
    calc
      _ = (cost τ c (1/28)*(defectBound*δ*a))*R := by unfold R; ring
      _ ≤ (m*(A*B))*R := mul_le_mul_of_nonneg_right (hS.trans hbnd) hR.le
      _ = m*(A*B*R) := by ring
      _ ≤ m*D₀ := by gcongr
      _ ≤ _ := hsmall.trans (by norm_num)
  obtain ⟨u,hu,hur,hu'⟩ := scaled_restart ((q:ℝ)*ω) τ (γ/(q:ℝ)^τ) c a δ z hz ha hδ
    (q_amplitude ω r m q hq hω) hE hBS hτ hγ₁ hd₁ hc hb hI
  refine ⟨u,hu,hur,hu'.trans ?_⟩
  have nn : 0 ≤ cost τ c (1/28) * (defectBound*δ*a) := by
    have := defectBound_pos
    have := cost_pos τ hc (by norm_num : (0:ℝ)<1/28)
    positivity
  exact (mul_le_of_le_one_left nn (by norm_num : (1/28:ℝ) ≤ 1)).trans hS

end KAM.II.Pure



