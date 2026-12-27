import KAM.Supplement.WideShiftDirect
import KAM.Supplement.ShiftApplication
import KAM.Supplement.RiskMax

/-! Direct central witnesses via the reusable sparse and bandwidth predicates. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem wide_shift_direct_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : degree d p) {z : ℝ} (hz : z < B b p) (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  filter_upwards [wide_shift_direct_pair_eventually h b p hd hz,hOK] with j hj ho
  obtain ⟨G,f,g,hB,hLat,hf,hg,hfp,hgp,hGap⟩ := hj
  exact ⟨G,f,g,ho G hB hLat,hf,hg,hfp,hgp,hGap⟩

theorem wide_shift_sparse_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d s : ℕ} (hd : degree d p) (hs : sparse s p) {z : ℝ} (hz : z < B b p)
    (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G → Sparse s G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  filter_upwards [wide_shift_sparse_pair_eventually h b p hd hs hz,hOK] with j hj ho
  obtain ⟨G,f,g,hB,hSparse,hLat,hf,hg,hfp,hgp,hGap⟩ := hj
  exact ⟨G,f,g,ho G hB hSparse hLat,hf,hg,hfp,hgp,hGap⟩

theorem wide_shift_Zsharp_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {s : ℕ} {z : ℝ} (hz : z < Zsharp s) (ok : ℕ → X → Prop)
    (hOK : ∀ d : ℕ, ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G → Sparse s G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zsharp_candidates_bdd s) (Zsharp_candidates_nonempty s)).mp hz
  obtain ⟨d,hd⟩ := sparse_has_degree hp
  exact wide_shift_sparse_pairGap_eventually h b p hd hp hx ok (hOK d)

theorem wide_shift_Zd_lattice_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {d : ℕ} {z : ℝ} (hz : z < Zd d) (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zd_candidates_bdd d) (Zd_candidates_nonempty d)).mp hz
  exact wide_shift_direct_pairGap_eventually h b p hp hx ok hOK

theorem wide_shift_few_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {s : ℕ} {z : ℝ} (hz : z < Zsharp s) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (few (h.P j) s) z := by
  apply wide_shift_Zsharp_pairGap_eventually h hz
  intro d
  filter_upwards [h.p_top.eventually (eventually_gt_atTop (1:ℝ))] with j hj
  intro G _ hSparse hLat
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  refine ⟨shift_lattice_of_sparse hp hSparse,?_⟩
  have hRpow : (h.P j:ℝ)^(0.8:ℝ)<(h.P j:ℝ) := Real.rpow_lt_self_of_one_lt hj (by norm_num)
  have hLow : ⌊(h.P j:ℝ)^(0.8:ℝ)⌋₊ < h.P j := (Nat.floor_lt (by positivity)).mpr hRpow
  unfold low
  rw [shift_low_proj_zero hLow hLat]
  exact sparse_zero _

end KAM.Supplement
