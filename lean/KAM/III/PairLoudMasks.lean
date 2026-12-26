import KAM.III.PairLoudFastPhase
import KAM.III.SignedCorrelation

/-! Alternation and the cone estimate on the active physical cells. -/
noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I KAM.I.Strip KAM.II.Packet Finset

def mask (v : ℝ) : ℂ := 1-waveR v

theorem factor (s t a b : ℝ) :
    waveR s - waveR (s+a) - waveR (s+t) + waveR (s+t+b) =
      waveR s*(mask a-waveR t*mask b) := by
  simp only [mask,waveR,Complex.ofReal_add,wave_translate]
  ring

theorem mask_zero : mask 0=0 := by simp [mask,waveR,wave,mode]

theorem two_masks (v w : ℝ) :
    mask v*mask w =
      -4*(Real.sin (Real.pi*v)*Real.sin (Real.pi*w):ℝ)*waveR ((v+w)/2) := by
  have he (x : ℝ) : waveR x = Complex.exp ((2*Real.pi*x:ℝ)*Complex.I) := by
    unfold waveR wave mode
    push_cast
    ring_nf
  have hunit (x : ℝ) : mask x =
      -2*Complex.I*(Real.sin (Real.pi*x):ℂ)*waveR (x/2) := by
    rw [mask,he,he]
    have hh : ((2*Real.pi*(x/2):ℝ):ℂ) = ((Real.pi*x:ℝ):ℂ) := by
      congr 1
      ring
    rw [hh,show ((2*Real.pi*x:ℝ):ℂ)*Complex.I =
      ((Real.pi*x:ℝ):ℂ)*Complex.I+((Real.pi*x:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_add]
    generalize hT : (Real.pi*x:ℝ)=u
    have hA : Complex.exp ((u:ℂ)*Complex.I)*Complex.exp (-((u:ℂ)*Complex.I))=1 := by
      rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    have hS : Complex.exp ((u:ℂ)*Complex.I)-Complex.exp (-((u:ℂ)*Complex.I)) =
        2*Complex.I*(Real.sin u:ℂ) := by
      rw [show -((u:ℂ)*Complex.I) = ((-u:ℝ):ℂ)*Complex.I by push_cast; ring]
      simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_neg,Complex.sin_neg,Complex.cos_neg]
      ring
    rw [← hA,show (-2:ℂ)*Complex.I*(Real.sin u:ℂ)=-(2*Complex.I*(Real.sin u:ℂ)) by ring,← hS]
    ring
  rw [hunit v,hunit w]
  have hW : waveR (v/2)*waveR (w/2)=waveR ((v+w)/2) := by
    unfold waveR
    rw [show (v+w)/2=v/2+w/2 by ring,Complex.ofReal_add,wave_translate]
  calc
    _ = 4*Complex.I^2*(Real.sin (Real.pi*v)*Real.sin (Real.pi*w):ℝ)*
        (waveR (v/2)*waveR (w/2)) := by push_cast; ring
    _ = _ := by rw [Complex.I_sq,hW]; ring

theorem cone {v w : ℝ} (hv : v ∈ Set.Icc (0:ℝ) (1/40)) (hw : w ∈ Set.Icc (0:ℝ) (1/40)) :
    2*Real.sin (Real.pi*v)*Real.sin (Real.pi*w) ≤ -(mask v*mask w).re := by
  have hπ := Real.pi_pos
  have hS (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/40)) : 0 ≤ Real.sin (Real.pi*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le hx.1) (by nlinarith only [hx.2,hπ])
  have hC : (1/2:ℝ) ≤ Real.cos (Real.pi*(v+w)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hπ.le (add_nonneg hv.1 hw.1),by nlinarith only [hv.2,hw.2,hπ]⟩
      (by constructor <;> linarith only [hπ]) (by nlinarith only [hv.2,hw.2,hπ])
  have hW : (waveR ((v+w)/2)).re = Real.cos (Real.pi*(v+w)) := by
    have hEq : mode 1*(((v+w)/2:ℝ):ℂ)=((Real.pi*(v+w):ℝ):ℂ)*Complex.I := by
      unfold mode
      push_cast
      ring
    rw [waveR,wave,hEq,Complex.exp_mul_I]
    simp only [Complex.add_re,Complex.cos_ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sin_ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [two_masks]
  have he : (-4:ℂ)*(Real.sin (Real.pi*v)*Real.sin (Real.pi*w):ℝ) =
      ((-4*(Real.sin (Real.pi*v)*Real.sin (Real.pi*w)):ℝ):ℂ) := by push_cast; ring
  rw [he,Complex.re_ofReal_mul,hW]
  nlinarith only [mul_nonneg (hS v hv) (hS w hw),
    mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg (hS v hv) (hS w hw))]

theorem many_masks {ι : Type*} (S T : Finset ι) (hT : T ⊆ S)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) (1/40)) (v w : ι → ℝ)
    (hv : ∀ i ∈ S, v i ∈ Set.Icc (0:ℝ) δ) (hw : ∀ i ∈ S, w i ∈ Set.Icc (0:ℝ) δ)
    (ht : ∀ i ∈ T, v i=δ ∧ w i=δ) :
    T.card*(2*Real.sin (Real.pi*δ)^2) ≤ ‖∑ i ∈ S, mask (v i)*mask (w i)‖ := by
  have hθ := Real.pi_pos
  have hm (i : ι) (hi : i ∈ S) :
      0 ≤ -(mask (v i)*mask (w i)).re := by
    have hsin (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) δ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hθ.le hx.1)
        (by nlinarith only [hx.2,hδ.2,hθ])
    exact (mul_nonneg (mul_nonneg (by norm_num) (hsin _ (hv i hi))) (hsin _ (hw i hi))).trans
      (cone ⟨(hv i hi).1,(hv i hi).2.trans hδ.2⟩ ⟨(hw i hi).1,(hw i hi).2.trans hδ.2⟩)
  calc
    _ = ∑ i ∈ T, (2*Real.sin (Real.pi*δ)^2) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, -(mask (v i)*mask (w i)).re := by
      apply sum_le_sum
      intro i hi
      rw [(ht i hi).1,(ht i hi).2,pow_two,← mul_assoc]
      exact cone hδ hδ
    _ ≤ ∑ i ∈ S, -(mask (v i)*mask (w i)).re :=
      sum_le_sum_of_subset_of_nonneg hT (fun i hi _ => hm i hi)
    _ = -(∑ i ∈ S, mask (v i)*mask (w i)).re := by rw [sum_neg_distrib,Complex.re_sum]
    _ ≤ _ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)

theorem choose_one {ι : Type*} (S : Finset ι) (f : Fin 4 → ι → ℂ) {A : ℝ}
    (hA : A ≤ ∑ i ∈ S, ‖f 0 i-f 1 i-f 2 i+f 3 i‖) :
    ∃ v, A/4 ≤ ∑ i ∈ S, ‖f v i‖ := by
  by_contra! hc
  have hsum : (∑ i ∈ S, ‖f 0 i-f 1 i-f 2 i+f 3 i‖) ≤
      (∑ i ∈ S, ‖f 0 i‖)+(∑ i ∈ S, ‖f 1 i‖)+(∑ i ∈ S, ‖f 2 i‖)+(∑ i ∈ S, ‖f 3 i‖) := by
    simp only [← Finset.sum_add_distrib]
    exact sum_le_sum fun i _ => (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  linarith only [hA,hsum,hc 0,hc 1,hc 2,hc 3]

end KAM.III.History.LoudPhase
