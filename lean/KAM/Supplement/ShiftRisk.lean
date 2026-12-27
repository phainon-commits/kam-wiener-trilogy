import KAM.Supplement.ShiftThreshold
import KAM.Supplement.RiskPair

/-! Translation of exact same-data witnesses into optimal and projection risks. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Recovery KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem shift_witness_risk {ω C z : ℝ} (a : Assumptions ω 2 1 r 0) (reg : Shell.Regime ω 2 1 C r)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hSmall : rad P ≤ Shell.small 2 C r)
    {ok : X → Prop} (hok₀ : ok 0) {f g D : X} (hD : ok D)
    (hf : ‖f‖ ≤ rad P) (hg : ‖g‖ ≤ rad P) (hfD : proj (cut P) f=D) (hgD : proj (cut P) g=D)
    (hGap : 2*scale P Q*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖) :
    z ≤ riskJ ω P Q ok ∧ z ≤ riskB ω P Q ok := by
  have h : pairGap ω P Q ok z := ⟨D,f,g,hD,hf,hg,hfD,hgD,hGap⟩
  exact h.risks a reg hP hQ hSmall hok₀

theorem shift_Zd_risks_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m s : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) → ⌈K*Real.log (h.P j)⌉₊ ≤ s →
      z ≤ riskJ ω (h.P j) (h.Q j) (fun D => early (h.P j) m D ∧ Sparse s D) ∧
      z ≤ riskB ω (h.P j) (h.Q j) (fun D => early (h.P j) m D ∧ Sparse s D) := by
  obtain ⟨C,_,hsmall,hreg⟩ := common_regime (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1) r
  let reg := hreg h.data
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_Zd_lower h hd hz
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [hLate,(shift_rad_zero h).eventually (eventually_lt_nhds hsmall)] with j hj hFit
  intro m s hm hs
  obtain ⟨f,g,D,hD,⟨I,hI,hModes⟩,hf,hg,hfD,hgD,hGap⟩ := hj m hm
  exact shift_witness_risk h.data reg (SparsePairs.den_pos hw _) (SparsePairs.den_pos hw _) hFit.le
    ⟨⟨by intro k hk; simp,by intro k hk; simp⟩,sparse_zero _⟩
    ⟨hD,⟨I,hI.trans hs,hModes⟩⟩ hf hg hfD hgD hGap

theorem shift_Zd_band_littleo_risks_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) (m : ℕ → ℕ)
    (hsmall : Tendsto (fun j => max ((d:ℝ)*(h.P j:ℝ)-(m j:ℝ)) 0/(rad (h.P j)*(h.P j:ℝ))) atTop (𝓝 0)) :
    ∀ᶠ j in atTop,
      z ≤ riskJ ω (h.P j) (h.Q j) (early (h.P j) (m j)) ∧
      z ≤ riskB ω (h.P j) (h.Q j) (early (h.P j) (m j)) := by
  obtain ⟨C,_,hsize,hreg⟩ := common_regime (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1) r
  let reg := hreg h.data
  obtain ⟨_,_,hLate⟩ := shift_Zd_band_littleo_lower h hd hz m hsmall
  filter_upwards [hLate,(shift_rad_zero h).eventually (eventually_lt_nhds hsize)] with j hj hFit
  obtain ⟨f,g,D,hD,_,hf,hg,hfD,hgD,hGap⟩ := hj
  exact shift_witness_risk h.data reg (SparsePairs.den_pos hw _) (SparsePairs.den_pos hw _) hFit.le
    ⟨by intro k hk; simp,by intro k hk; simp⟩ hD hf hg hfD hgD hGap

theorem shift_Zd_early_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∀ ok : X → Prop, (∀ G : X, early (h.P j) m G → Sparse ⌈K*Real.log (h.P j)⌉₊ G → ok G) →
      pairGap ω (h.P j) (h.Q j) ok z := by
  obtain ⟨c,K,hc,hK,hLate⟩ := shift_Zd_lower h hd hz
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [hLate] with j hj
  intro m hm ok hok
  obtain ⟨f,g,D,hD,hS,hf,hg,hfp,hgp,hGap⟩ := hj m hm
  exact ⟨D,f,g,hok D hD hS,hf,hg,hfp,hgp,hGap⟩

end KAM.Supplement
