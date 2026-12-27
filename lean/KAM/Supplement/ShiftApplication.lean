import KAM.Supplement.ShiftDirectLower
import KAM.Supplement.RiskPair
import KAM.Supplement.VarBounds

/-! Sending physical lattice witnesses through arbitrary admissibility predicates. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem shift_direct_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : degree d p) {z : ℝ} (hz : z < B b p) (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  filter_upwards [shift_direct_pair_eventually h b p hd hz,hOK] with j hj ho
  obtain ⟨G,f,g,hB,hLat,hf,hg,hfp,hgp,hGap⟩ := hj
  exact ⟨G,f,g,ho G hB hLat,hf,hg,hfp,hgp,hGap⟩

theorem shift_sparse_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (b : ℤ) (p : Phase) {d s : ℕ} (hd : degree d p) (hs : sparse s p) {z : ℝ} (hz : z < B b p)
    (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G → Sparse s G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  filter_upwards [shift_sparse_pair_eventually h b p hd hs hz,hOK] with j hj ho
  obtain ⟨G,f,g,hB,hSparse,hLat,hf,hg,hfp,hgp,hGap⟩ := hj
  exact ⟨G,f,g,ho G hB hSparse hLat,hf,hg,hfp,hgp,hGap⟩

theorem shift_Zsharp_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {s : ℕ} {z : ℝ} (hz : z < Zsharp s) (ok : ℕ → X → Prop)
    (hOK : ∀ d : ℕ, ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G → Sparse s G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zsharp_candidates_bdd s) (Zsharp_candidates_nonempty s)).mp hz
  obtain ⟨d,hd⟩ := sparse_has_degree hp
  exact shift_sparse_pairGap_eventually h b p hd hp hx ok (hOK d)

theorem shift_Zd_lattice_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {d : ℕ} {z : ℝ} (hz : z < Zd d) (ok : ℕ → X → Prop)
    (hOK : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) z := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zd_candidates_bdd d) (Zd_candidates_nonempty d)).mp hz
  exact shift_direct_pairGap_eventually h b p hp hx ok hOK

theorem shift_lattice_of_sparse {P s : ℕ} (hP : 0 < P) {G : X} (h : Sparse s G) : lattice P s G := by
  obtain ⟨A,hA,hModes⟩ := h
  refine ⟨A.image (fun k => k/P),Finset.card_image_le.trans hA,?_⟩
  intro k hk hn
  have hp : 0 < k*P := Nat.mul_pos hk hP
  have hrow : G.val ((k*P:ℕ):ℤ) ≠ 0 := by simpa only [Nat.cast_mul] using hn
  exact Finset.mem_image.mpr ⟨k*P,hModes (k*P) hp hrow,Nat.mul_div_cancel _ hP⟩

theorem shift_low_proj_zero {P M : ℕ} (hMP : M < P) {G : X}
    (hLat : ∀ k : ℤ, ¬(P:ℤ) ∣ k → G.val k=0) : proj M G=0 := by
  apply Subtype.ext
  apply lp.ext
  funext k
  rw [Wiener.proj_apply]
  change (if k.natAbs≤M then G.val k else 0)=0
  by_cases hk : k.natAbs≤M
  · rw [if_pos hk]
    by_cases hz : k=0
    · simpa only [hz] using G.property.1
    · have hn : ¬(P:ℤ) ∣ k := by
        intro hp
        have he : P ∣ k.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp)
        exact (not_le_of_gt (hk.trans_lt hMP)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) he)
      exact hLat k hn
  · rw [if_neg hk]

theorem shift_few_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {s : ℕ} {z : ℝ} (hz : z < Zsharp s) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (few (h.P j) s) z := by
  apply shift_Zsharp_pairGap_eventually h hz
  intro d
  filter_upwards [(Flow.p_top h).eventually (eventually_gt_atTop (1:ℝ))] with j hj
  intro G _ hSparse hLat
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  refine ⟨shift_lattice_of_sparse hp hSparse,?_⟩
  have hRpow : (h.P j:ℝ)^(0.8:ℝ)<(h.P j:ℝ) := Real.rpow_lt_self_of_one_lt hj (by norm_num)
  have hLow : ⌊(h.P j:ℝ)^(0.8:ℝ)⌋₊ < h.P j := (Nat.floor_lt (by positivity)).mpr hRpow
  unfold low
  rw [shift_low_proj_zero hLow hLat]
  exact sparse_zero _

end KAM.Supplement
