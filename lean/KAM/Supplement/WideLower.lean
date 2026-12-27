import KAM.Supplement.WideLowerDelay
import KAM.Supplement.WideWitnessApply
import KAM.Supplement.WideShiftLower
import KAM.Supplement.CountShift

/-! Lower tests on the original ball for the bounded-delay sequence. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

variable {ω : ℝ} {hw : Irrational ω}

theorem shift_lawR (h : ReadyPairs hw) : shiftLaw ω h.P h.Q :=
  fun _ hd _ hz => wide_shift_Zd_early_pairGap_eventually h hd hz

theorem sparse_testsR (h : ReadyPairs hw) (s : ℕ) :
    testsBelow ω h.P h.Q (fun _ => Sparse s) (Zsharp s) :=
  fun _ hz => wide_shift_Zsharp_pairGap_eventually h hz _
    (fun _ => Eventually.of_forall fun _ _ _ hSparse _ => hSparse)

theorem few_testsR (h : ReadyPairs hw) (s : ℕ) :
    testsBelow ω h.P h.Q (fun j => few (h.P j) s) (Zsharp s) :=
  fun _ hz => wide_shift_few_pairGap_eventually h hz

theorem zero_testsR (h : ReadyPairs hw) (ok : ℕ → X → Prop) (ho : ∀ j, ok j 0) :
    testsBelow ω h.P h.Q ok W := by
  intro x hx
  have hScore : x < B 1 Phase.zero := by rwa [B_zero]
  filter_upwards [wide_shift_direct_pair_profile_eventually h 1 Phase.zero
    (degree_zero_phase 0) hScore] with j hj
  obtain ⟨G,f,g,_,hLat,hMode,hf,hg,hfp,hgp,hGap⟩ := hj
  have hG : G = 0 := by
    apply Subtype.ext
    apply lp.ext
    funext k
    change G.val k = 0
    by_cases hk : (h.P j:ℤ) ∣ k
    · obtain ⟨a,ha⟩ := hk
      rw [ha,mul_comm]
      exact hMode a rfl
    · exact hLat k hk
  exact ⟨0,f,g,ho j,hf,hg,hfp.trans hG,hgp.trans hG,hGap⟩

theorem lattice_band_testsR (h : ReadyPairs hw) {d : ℕ} (ok : ℕ → X → Prop)
    (ho : ∀ᶠ j in atTop, ∀ G : X, band (d*h.P j) G →
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) → ok j G) :
    testsBelow ω h.P h.Q ok (Zd d) :=
  fun _ hz => wide_shift_Zd_lattice_pairGap_eventually h hz ok ho

end KAM.Supplement
