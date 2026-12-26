import KAM.I.GridRayDisk

/-! Uniform physical tests at every radius. -/
namespace KAM.I.Shell
open Wiener (X)
variable {ω τ γ C r s : ℝ}

theorem Regime.tests (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (hwave : packet ω τ C r s) (m : ℕ) (hm : 0 < m) :
    ∃ u v b B : ℝ, ∃ a : X, Fit.Tests m ω (r-s) u v b B 1 (actual ω r s) a := by
  have hr : 0 ≤ r := by linarith [h.tau,h.smooth]
  obtain ⟨a,ha,hl⟩ := low_exists hr
  obtain ⟨B,hB,hd⟩ := Box.bidisk (γ := γ) hs hw hk hwave
  have h0 := small_pos τ h.positive r
  let A := 8 / min 1 (small τ C r)
  have hp : 0 < A := by unfold A; positivity
  have he : 8 / A = min 1 (small τ C r) := by unfold A; field_simp
  have h1 : 4 / A ≤ small τ C r :=
    (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) hp.le).trans
      (he.le.trans (min_le_right _ _))
  have h2 := he.le.trans (min_le_left _ _)
  refine ⟨A,A,_,B,a,ha,⟨hp,hp,Jet.gridConstant_pos hw hp m,hB⟩,
    h.test_ray hw hs ha hl hp h1 h2 m,?_⟩
  intro t ht ht' q hq _
  let p := q-m
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hp' : 1 < p := by unfold p; omega
  have he' : q = p+m := by unfold p; omega
  obtain ⟨b,hb,hb'⟩ := Jet.cosine (p := p) (q := q) hr (by omega) (by omega)
  have hbox : Box ω τ γ C r q (min (q:ℝ) (1/t)) A a b :=
    ⟨h,hq',le_min (by linarith) ((le_div_iff₀ ht).mpr (by simpa using ht')),
      min_le_left _ _,hp,h1,h2,ha,low_cut hl,high_band hb hb' (by omega) (by omega)⟩
  exact hbox.test hl hb' hb hp' (by omega) he' hw hs (hd hbox)

end KAM.I.Shell
