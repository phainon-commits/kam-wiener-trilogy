import KAM.I.GridBuild
import KAM.I.FitAssembly

/-! A genuine low ray for the finitely many small-frequency tests. -/
noncomputable section
namespace KAM.I.Shell
open Wiener (X L1)
open Fit Grid
variable {ω τ γ C r s A : ℝ} {a : X}

theorem Regime.test_ray (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (ha : ‖a‖ ≤ 1) (hl : LowCosine r a)
    (hp : 0 < A) (h1 : 4/A ≤ small τ C r) (h2 : 8/A ≤ 1) (m : ℕ) :
    ∃ f : ℂ → L1, ∃ w R : ℝ, 0 < w ∧ 0 < R ∧
      DiffContOnCl ℂ f (Metric.ball 0 1) ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ R) ∧
      (∀ x : ℝ, 0 ≤ x → w*x ≤ 1/2 → f (↑(w*x)) = (actual ω r s (x • a)).val) ∧
      diskCoeff f (m+1) ≠ 0 := by
  have hr : 0 ≤ r := by linarith [h.tau,h.smooth]
  obtain ⟨b,hb,hb'⟩ := Jet.cosine (p := 2) (q := 2) hr (by decide) le_rfl
  have hB : Box ω τ γ C r (↑(2:ℕ)) 1 A a b :=
    ⟨h,by norm_num,le_rfl,by norm_num,hp,h1,h2,ha,low_cut hl,
      high_band hb hb' le_rfl (by decide)⟩
  have he := hB.slice_cosine hl hb' (by decide) hw hs (η := 0) le_rfl zero_le_one
  obtain ⟨M,hM⟩ := he.bounded
  refine ⟨_,A*↑(2:ℕ),max M 1,by positivity,one_pos.trans_le (le_max_right _ _),
    he.hol,fun z hz => (hM z hz.le).trans (le_max_left _ _),?_,?_⟩
  · intro x hx hx'
    have ht := hB.real_point hw hs hx (le_refl 0) hx' (by simp)
    simpa [Box.slice] using ht
  · have e : Jet.highForce 2 2 r A (A*1) 0 =
        Jet.pair 2 (1/(2*(A*↑(2:ℕ)))) 0 0 := by
      funext i
      simp [Jet.highForce,Jet.pair]
    rw [e] at he
    exact Jet.ray_star hw hs (by positivity) he m

end KAM.I.Shell
