import KAM.Supplement.ShiftLower
import KAM.Supplement.VarBounds

/-! Bandwidth and mode-count consequences of the physical shifted witnesses. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem shift_offset_littleo_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : 0 < d) (hp : degree d p) {z : ℝ} (hz : z < B b p)
    (s : ℕ → ℕ) (hs : ∀ᶠ j in atTop, 0 < s j)
    (hsmall : Tendsto (fun j => (s j:ℝ)/(rad (h.P j)*(h.P j:ℝ))) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) ((h.P j-s j)*d) D ∧
        Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧ ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_fixed_offset_lower h b p hd hp hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,hs,hsmall.eventually (eventually_lt_nhds hc)] with j hj hsj hsc
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := Real.rpow_pos_of_pos hp _
  have hb := (div_le_iff₀ (mul_pos ht hp)).mp hsc.le
  exact hj (s j) hsj (hb.trans_eq (by ring))

theorem shift_fixed_band_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : 0 < d) (hp : degree d p) {z : ℝ} (hz : z < B b p) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∃ f g D : X, early (h.P j) m D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_fixed_offset_lower h b p hd hp hz
  let cBand := (d:ℝ)*c/2
  have hBand : 0 < cBand := by unfold cBand; positivity
  refine ⟨cBand,K,hBand,hK,?_⟩
  have ht := shift_t_mul_p_top h
  have ht₀ := shift_rad_zero h
  filter_upwards [hLate,ht.eventually (eventually_ge_atTop (2/c)),
    ht₀.eventually (eventually_lt_nhds (inv_pos.mpr hc))] with j hj hScale hRad
  intro m hm
  let P : ℝ := h.P j
  let t := rad (h.P j)
  let s := shiftWidth d (h.P j) m
  have hp : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hp _
  have hU : 0 ≤ c*t*P/2 := by positivity
  have hU₁ : 1 ≤ c*t*P/2 := by
    have hh := (div_le_iff₀ hc).mp hScale
    change 2 ≤ (t*P)*c at hh
    nlinarith only [hh]
  have he : (d:ℝ)*P-m ≤ (d:ℝ)*(c*t*P/2) := by
    unfold cBand at hm
    convert hm using 1
    ring
  have hs : (s:ℝ) ≤ c*t*P := by
    have hh := shiftWidth_bound hd hU he
    change (s:ℝ) ≤ 1+c*t*P/2 at hh
    linarith only [hh,hU₁]
  have hsP : s ≤ h.P j := by
    have hct : c*t ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hRad.le hc.le
      change c*t ≤ c*c⁻¹ at hh
      rwa [mul_inv_cancel₀ hc.ne'] at hh
    exact Nat.cast_le.mp (hs.trans (mul_le_of_le_one_left hp.le hct))
  have hDegree := shiftWidth_degree hd hsP
  obtain ⟨f,g,D,hD,hSparse,hf,hg,hfp,hgp,hGap⟩ := hj s (shiftWidth_pos d (h.P j) m) hs
  exact ⟨f,g,D,⟨shift_band_mono (by simpa only [Nat.mul_comm] using hDegree) hD.1,hD.2⟩,
    hSparse,hf,hg,hfp,hgp,hGap⟩

theorem shift_Zd_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∃ f g D : X, early (h.P j) m D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zd_candidates_bdd d) (Zd_candidates_nonempty d)).mp hz
  exact shift_fixed_band_lower h b p hd hp hx

theorem shift_Zd_band_littleo_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) (m : ℕ → ℕ)
    (hsmall : Tendsto (fun j => max ((d:ℝ)*(h.P j:ℝ)-(m j:ℝ)) 0/(rad (h.P j)*(h.P j:ℝ))) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) (m j) D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_Zd_lower h hd hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,hsmall.eventually (eventually_lt_nhds hc)] with j hj hm
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := Real.rpow_pos_of_pos hp _
  have hb := (div_le_iff₀ (mul_pos ht hp)).mp hm.le
  exact hj (m j) ((le_max_left _ _).trans (hb.trans_eq (by ring)))

theorem shift_below_first_resonance {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {z : ℝ} (hz : z < Zd 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) (h.P j-1) D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_Zd_lower h Nat.zero_lt_one hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,(shift_t_mul_p_top h).eventually (eventually_ge_atTop c⁻¹)] with j hj hb
  have hP : 0 < h.P j := SparsePairs.den_pos hw _
  have hA := mul_le_mul_of_nonneg_left hb hc.le
  rw [mul_inv_cancel₀ hc.ne'] at hA
  apply hj (h.P j-1)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hP.ne')]
  simp only [Nat.cast_one,one_mul,sub_sub_cancel]
  exact hA.trans_eq (by ring)

end KAM.Supplement
