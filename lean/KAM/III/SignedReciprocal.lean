import KAM.III.SignedAbel
import KAM.I.StripOrthogonal
import KAM.I.Chord

noncomputable section
namespace KAM.III
open KAM.I.Strip Finset

def signedWave (x : ℝ) : ℂ := wave 1 x

def waveReciprocal (x : ℝ) : ℂ := (1-signedWave x)⁻¹

theorem signedWave_add (x y : ℝ) : signedWave (x+y)=signedWave x*signedWave y := by
  simp [signedWave, wave_translate, Complex.ofReal_add]

theorem signedWave_int (m : ℤ) : signedWave (m:ℝ)=1 := by
  unfold signedWave wave mode
  push_cast
  rw [show (2 * ↑Real.pi * (1:ℂ) * Complex.I) * (m:ℂ) =
    (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem waveReciprocal_sub_int (x : ℝ) (m : ℤ) :
    waveReciprocal x=waveReciprocal (x-m) := by
  have h := signedWave_add (x-m) (m:ℝ)
  rw [sub_add_cancel,signedWave_int,mul_one] at h
  simp only [waveReciprocal,h]

theorem waveReciprocal_trig {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    waveReciprocal x = (1/2:ℂ) +
      ((Real.cos (Real.pi*x) / (2*Real.sin (Real.pi*x)):ℝ):ℂ)*Complex.I := by
  let t := Real.pi*x
  have ht : 0 < t := mul_pos Real.pi_pos hx
  have ht' : t < Real.pi := by dsimp [t]; nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hco : (Complex.exp (2*(t:ℂ)*Complex.I)).re = Real.cos (2*t) := by
    rw [Complex.exp_re]
    simp
  have hsi : (Complex.exp (2*(t:ℂ)*Complex.I)).im = Real.sin (2*t) := by
    rw [Complex.exp_im]
    simp
  have hw : signedWave x = Complex.exp (2*(t:ℂ)*Complex.I) := by
    unfold signedWave wave mode
    dsimp [t]
    push_cast
    congr 1
    ring
  have hre : (1-signedWave x).re = 2*(Real.sin t)^2 := by
    rw [Complex.sub_re,Complex.one_re,hw,hco,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have him : (1-signedWave x).im = -(2*Real.sin t*Real.cos t) := by
    rw [Complex.sub_im,Complex.one_im,hw,hsi,Real.sin_two_mul]
    ring
  let d : ℝ := Real.cos t/(2*Real.sin t)
  have hR : ((1/2:ℂ)+(d:ℂ)*Complex.I).re = 1/2 := by
    simp [Complex.mul_re]
  have hI : ((1/2:ℂ)+(d:ℂ)*Complex.I).im = d := by
    simp [Complex.mul_im]
  change (1-signedWave x)⁻¹=(1/2:ℂ)+(d:ℂ)*Complex.I
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · rw [Complex.mul_re,hre,him,hR,hI,Complex.one_re]
    dsimp [d]
    field_simp [hs.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [Complex.mul_im,hre,him,hR,hI,Complex.one_im]
    dsimp [d]
    field_simp [hs.ne']
    ring
def halfCot (x : ℝ) := Real.cos (Real.pi*x)/(2*Real.sin (Real.pi*x))

theorem halfCot_antitone : AntitoneOn halfCot (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  let s := Real.pi*x
  let t := Real.pi*y
  have hs : 0 < s := mul_pos Real.pi_pos hx.1
  have ht : 0 < t := mul_pos Real.pi_pos hy.1
  have hs' : s < Real.pi := by dsimp [s]; nlinarith [hx.2,Real.pi_pos]
  have ht' : t < Real.pi := by dsimp [t]; nlinarith [hy.2,Real.pi_pos]
  have hd : 0 ≤ t-s := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le)
  have hd' : t-s ≤ Real.pi := by linarith
  have H := Real.sin_nonneg_of_nonneg_of_le_pi hd hd'
  rw [Real.sin_sub] at H
  change Real.cos t/(2*Real.sin t) ≤ Real.cos s/(2*Real.sin s)
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht ht'))
    (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hs hs'))).2
  linarith only [H]

theorem waveReciprocal_nonzeroBound {ε x : ℝ} {m : ℤ} (hε : 0 < ε)
    (hx : (m:ℝ)+ε ≤ x) (hx' : x ≤ (m:ℝ)+1-ε) :
    signedWave x ≠ 1 ∧ ‖waveReciprocal x‖ ≤ 1/(4*ε) := by
  have he : ε ≤ err x 1 := by
    unfold err residue
    rw [Int.cast_one,one_mul]
    rcases le_or_gt (round x) m with H|H
    · have H' : ((round x:ℤ):ℝ) ≤ m := Int.cast_le.mpr H
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have H' : (m:ℝ)+1 ≤ (round x:ℤ) := by exact_mod_cast (show m+1 ≤ round x by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hch := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans (chord_lower x 1)
  have H : chord x 1=‖1-signedWave x‖ := by
    unfold chord symbol signedWave
    exact norm_sub_rev _ _
  rw [H] at hch
  constructor
  · intro h
    rw [h,sub_self,norm_zero] at hch
    linarith
  · rw [waveReciprocal,norm_inv,one_div]
    exact inv_anti₀ (by positivity) hch

theorem waveReciprocal_diff_norm {x y : ℝ} {m : ℤ}
    (hx : x-(m:ℝ) ∈ Set.Ioo 0 1) (hy : y-(m:ℝ) ∈ Set.Ioo 0 1) :
    ‖waveReciprocal y-waveReciprocal x‖ =
      |halfCot (y-m)-halfCot (x-m)| := by
  rw [waveReciprocal_sub_int y m,waveReciprocal_sub_int x m,
    waveReciprocal_trig hx.1 hx.2,waveReciprocal_trig hy.1 hy.2]
  change ‖((1/2:ℂ)+(halfCot (y-m):ℂ)*Complex.I)-
      ((1/2:ℂ)+(halfCot (x-m):ℂ)*Complex.I)‖ = _
  rw [show ((1/2:ℂ)+(halfCot (y-m):ℂ)*Complex.I)-
      ((1/2:ℂ)+(halfCot (x-m):ℂ)*Complex.I) =
      ((halfCot (y-m)-halfCot (x-m):ℝ):ℂ)*Complex.I by push_cast; ring]
  simp only [norm_mul,Complex.norm_I,mul_one]
  rw [Complex.norm_real,Real.norm_eq_abs]

theorem telescoping_abs_mono (b : ℕ → ℝ) (n : ℕ) (hb : ∀ i < n, b i ≤ b (i+1)) :
    (∑ i ∈ range n, |b (i+1)-b i|) = |b n-b 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun i hi => hb i (by omega))]
    have H (k : ℕ) (hk : k ≤ n+1) : b 0 ≤ b k := by
      induction k with
      | zero => rfl
      | succ k ih => exact (ih (by omega)).trans (hb k (by omega))
    rw [abs_of_nonneg (sub_nonneg.mpr (H n (by omega))),
      abs_of_nonneg (sub_nonneg.mpr (hb n (by omega))),
      abs_of_nonneg (sub_nonneg.mpr (H (n+1) le_rfl))]
    ring

theorem telescoping_abs (b : ℕ → ℝ) (n : ℕ)
    (hb : (∀ i < n, b i ≤ b (i+1)) ∨ (∀ i < n, b (i+1) ≤ b i)) :
    (∑ i ∈ range n, |b (i+1)-b i|) = |b n-b 0| := by
  rcases hb with h|h
  · exact telescoping_abs_mono b n h
  · have H := telescoping_abs_mono (fun i => -(b i)) n (fun i hi => neg_le_neg (h i hi))
    have he (x y : ℝ) : -x - -y = -(x-y) := by ring
    simpa only [he,abs_neg] using H
theorem waveReciprocal_grid_variation {ε : ℝ} {m : ℤ} (g : ℕ → ℝ) (n : ℕ)
    (hε : 0 < ε) (hlo : ∀ i ≤ n, (m:ℝ)+ε ≤ g i) (hhi : ∀ i ≤ n, g i ≤ m+1-ε)
    (hg : (∀ i < n, g i ≤ g (i+1)) ∨ (∀ i < n, g (i+1) ≤ g i)) :
    (∑ i ∈ range n, ‖waveReciprocal (g (i+1))-waveReciprocal (g i)‖) ≤ 2*(1/(4*ε)) := by
  have H (i : ℕ) (hi : i ≤ n) : g i-(m:ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by linarith [hlo i hi],by linarith [hhi i hi]⟩
  have hb (i : ℕ) (hi : i ≤ n) :=
    (waveReciprocal_nonzeroBound hε (hlo i hi) (hhi i hi)).2
  calc
    _ = ∑ i ∈ range n, |halfCot (g (i+1)-m)-halfCot (g i-m)| := by
      exact sum_congr rfl fun i hi =>
        waveReciprocal_diff_norm (H i (Nat.le_of_lt (mem_range.mp hi))) (H (i+1) (mem_range.mp hi))
    _ = |halfCot (g n-m)-halfCot (g 0-m)| := by
      apply telescoping_abs (fun i => halfCot (g i-m)) n
      rcases hg with hg|hg
      · right
        intro i hi
        exact halfCot_antitone (H i hi.le) (H (i+1) hi) (sub_le_sub_right (hg i hi) _)
      · left
        intro i hi
        exact halfCot_antitone (H (i+1) hi) (H i hi.le) (sub_le_sub_right (hg i hi) _)
    _ = ‖waveReciprocal (g n)-waveReciprocal (g 0)‖ := by
      rw [waveReciprocal_diff_norm (H 0 (Nat.zero_le _)) (H n le_rfl)]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hb n le_rfl) (hb 0 (Nat.zero_le _))).trans_eq (by ring))
end KAM.III
