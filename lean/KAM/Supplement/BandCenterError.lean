import KAM.Supplement.BandCenter
import KAM.I.WaveLinear

/-! Assemble high- and off-lattice errors through the genuine centered
Jacobi response. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_adjusted_bound {ρ : ℝ} {b z : Strip.Seq} (hρ : 0 ≤ ρ)
    (hb : Mem ρ b) (hb₂ : size ρ b ≤ 2) (hb₀ : 1/2 ≤ ‖b 0‖) (hz : Mem ρ z) :
    Mem ρ (adjusted b z) ∧ size ρ (adjusted b z) ≤ 10*size ρ z := by
  let x := conv b z
  let c := -(x 0)/b 0
  have hx := hb.product hz hρ
  have hX : size ρ x ≤ 2*size ρ z := hx.2.trans
    (mul_le_mul_of_nonneg_right hb₂ (size_nonneg _ _))
  have hC : ‖c‖ ≤ 2*size ρ x := by
    have h₀ : 0 < ‖b 0‖ := by linarith
    rw [show c = _ from rfl,norm_div,norm_neg,div_le_iff₀ h₀]
    have hh := mul_le_mul_of_nonneg_left hb₀ (show 0 ≤ 2*size ρ x from
      mul_nonneg (by norm_num) (size_nonneg _ _))
    linarith only [hx.1.mean_bound,hh]
  have hScale := hb.scale c
  have hab := hx.1.add hScale.1
  have hCs := mul_le_mul hC hb₂ (size_nonneg _ _) (mul_nonneg (by norm_num) (size_nonneg _ _))
  rw [hScale.2] at hab
  exact ⟨hab.1,hab.2.trans (by linarith only [hX,hCs])⟩

theorem band_centered_error {P : ℕ} (hP : 0 < P) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ')
    (hρ' : ρ' ≤ ρ) {a w v : Strip.Seq} (ha : Mem ρ a) (ha₂ : size ρ a ≤ 2)
    (hv : Mem ρ' v) (hv0 : v 0=0) (hvLat : ∀ i : ℤ, ¬(P:ℤ) ∣ i → v i=0)
    (hE : Mem ρ' (w-v)) :
    let Y := centeredProduct a w-conv a v
    Mem ρ' Y ∧ size ρ' Y ≤ 6*size ρ' (w-v)+
      2*(Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ a*size ρ' v) := by
  have ha' := ha.restrict hρ'
  have ha₂' := ha'.2.trans ha₂
  have hm := band_lattice_mean hP hρ hρ' ha hv hv0 hvLat
  have hw : Mem ρ' w := by simpa only [sub_add_cancel] using (hE.add hv).1
  have hT := centered_bound hρ ha'.1 ha₂' hE
  have hU := ha'.1.scale (conv a v 0)
  have he : centeredProduct a w-conv a v = centeredProduct a (w-v)-(conv a v 0) • a := by
    have hConv : conv a (w-v)=conv a w-conv a v := by
      rw [conv_comm a (w-v),hw.sub_conv hv ha'.1 hρ,conv_comm w a,conv_comm v a]
    rw [centeredProduct,centeredProduct,hConv,Pi.sub_apply,sub_smul]
    abel
  dsimp only
  rw [he]
  have hY := hT.1.sub hU.1
  rw [hU.2] at hY
  refine ⟨hY.1,hY.2.trans (add_le_add hT.2 ?_)⟩
  exact (mul_le_mul hm ha₂' (size_nonneg _ _) ((norm_nonneg _).trans hm)).trans_eq (by ring)

end KAM.Supplement
