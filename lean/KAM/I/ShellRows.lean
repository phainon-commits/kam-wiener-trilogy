import KAM.I.ShellTail

/-! Cauchy bounds for the actual homogeneous rows on a shell. -/
noncomputable section
namespace KAM.I.Fit
open Grid Envelope
open Strip (K phi)
open Wiener (X L1)
open Jet (Forms Extends unpack)

variable {ω r s c t R : ℝ} {j n : ℕ} {A : Forms}
  {B H : X → ℕ → ℝ} {F : X → X} {x : X}

theorem scaled_diag (A : Forms) (j : ℕ) (x : X) (R : ℝ) :
    diag A (R • x) j = R^j • diag A x j := by
  have h := (A j).toMultilinearMap.map_smul_univ (fun _ => R) (fun _ => x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem read_global (hw : Irrational ω) (hs : 0 ≤ s)
    (he : Extends ω r s j (fun x => diag A x j))
    (i : ℕ) {U : ℂ → L1}
    (hu : Jet.SolutionDisk ω s ((R:ℂ) • unpack r (pref i x)) U) :
    diskCoeff U j = R^j • (diag A (pref i x) j).val := by
  have h₁ : unpack r (R • pref i x) = (R:ℂ) • unpack r (pref i x) :=
    Shell.real_scalar _ _ _
  have h₂ : Jet.Supported (Wiener.indices (band i)) (unpack r (R • pref i x)) := by
    rw [← map_smul,pref_eq]
    exact Jet.proj_support _ _ _
  have h₃ := he _ _ h₂
  dsimp only at h₃
  rw [scaled_diag,h₁] at h₃
  rw [h₁] at h₂
  apply Wiener.coeff_ext (Wiener.weight_pos s)
  exact (hu.identify hw hs h₂ j).trans h₃.symm

theorem DiskData.co_increment (h : DiskData ω r s c t B H F)
    (hw : Irrational ω) (hs : 0 ≤ s) (hc : 0 < c)
    (he : Extends ω r s (j+1) (fun x => diag A x (j+1)))
    (hx : ‖x‖ ≤ 1) (i : ℕ) :
    ‖diag A (pref (i+1) x) (j+1) - diag A (pref i x) (j+1)‖ ≤
      ((size i : ℝ) / (2*c))^j * B x i := by
  obtain ⟨U,V,hU,hV,hu,hv,hb⟩ := h.disk x hx i
  let R := 2*c / (size i:ℝ)
  have hi := size_pos i
  have hR : 0 < R := by unfold R; positivity
  have hh := normalized hR hU hV hb (fun w hw hw' => by
    rw [hu w hw hw',hv w hw hw']
    exact ⟨Subtype.property _,Subtype.property _⟩)
  have hd := disk_bound hh.bound (j+1)
  rw [delta_shift hR hU hV hh,read_global hw hs he _ hU,read_global hw hs he _ hV,
      ← smul_sub,smul_smul,pow_succ',inv_mul_cancel_left₀ hR.ne',
      norm_smul,Real.norm_of_nonneg (by positivity)] at hd
  rw [show (size i:ℝ)/(2*c) = R⁻¹ by rw [show R = 2*c/(size i:ℝ) by rfl,inv_div],
    inv_pow,le_inv_mul_iff₀ (by positivity)]
  exact hd

end KAM.I.Fit
