import KAM.I.JacobiWaveData
import KAM.I.FitForms

/-! Real shell fitting and compact directions. -/
namespace KAM.I.Shell
open Wiener (X)
open Fit Grid Strip
variable {ω τ γ C r s : ℝ} {n : ℕ}

theorem pick_radii (τ r : ℝ) (hc : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t, 0 < t → t ≤ c → radii τ C r c t := by
  have h := small_pos τ hc r
  refine ⟨min (1/2) (small τ C r/8),by positivity,(min_le_left _ _).trans (by norm_num),?_⟩
  intro t ht ht'
  have h1 := min_le_left (1/2) (small τ C r/8)
  have h2 := min_le_right (1/2) (small τ C r/8)
  exact ⟨by positivity,by linarith,by linarith,ht,by linarith,by linarith⟩

theorem Regime.actual_fit (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (hwave : packet ω τ C r s) (m : ℕ) :
    ∃ c B : ℝ, ∃ P : ℕ → X → X, 0 < c ∧ c ≤ 1 ∧ 0 < B ∧ Section m ω r s P ∧
      ∀ t, 0 < t → t ≤ c → ShellData m ω (r-s) t c B (actual ω r s) P := by
  have hr : s ≤ r := by linarith [K_exponent hw hk]
  obtain ⟨B,hB,hphi⟩ := h.disk_phi hw hs hr hk hwave
  obtain ⟨c,hc,hc',hR⟩ := pick_radii τ r h.positive
  obtain ⟨P,hP,hP'⟩ := sections (ω := ω) (r := r) hs m
  exact ⟨c,B,P,hc,hc',hB,hP,fun t ht ht' =>
    shell_of_disk hw hs hc ht (hphi (hR t ht ht')) hP hP'⟩

theorem Regime.actual_compact (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Envelope.H n (Strip.K ω (r-s)))))
    {A : Jet.Forms} (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Jet.Extends ω r s j (fun x => diag A x j))
    {S : Set X} (hS : IsCompact S) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → ∀ x ∈ S,
      ‖actual ω r s (t • x) - ∑ j ∈ Finset.range (n+1+1), diag A (t • x) j‖ ≤ ε*t^(n+1) := by
  obtain ⟨B,hB,hphi⟩ := h.disk_power hw hs hk
  obtain ⟨c,hc,_,hR⟩ := pick_radii τ r h.positive
  let T (x : X) := ∑ j ∈ Finset.range (n+1+1), diag A x j
  have ht : Continuous T := continuous_finsetSum _ fun j _ => Jet.diag_continuous A j
  exact compact_directions hc hc hB ht (fun t hp ht' =>
    ray_of_disk (T := T) hw hs hc hp (hphi (hR t hp ht')) (global_section hz he)) hS

end KAM.I.Shell
