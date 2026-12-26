import KAM.III.ProfileClusterPaths
import KAM.III.ProfileBudget

/-! The exact physical leading-term interface at the second jump. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II KAM.II.Recovery
open Wiener (X proj)

def clusterLambda (P Q : ℝ) (N : ℕ) (c : ℝ) : ℝ :=
  max (gain r P Q ((N:ℝ)+1)) (c*Q^(2-r))

def clusterBudget (P Q t : ℝ) : ℝ := t*Q^3/P^r

def clusterLinearError (P : ℝ) (N : ℕ) : ℝ := P^(-0.01:ℝ)+P/((N:ℝ)+1)
def clusterNonlinearError (P : ℝ) (N : ℕ) : ℝ := P^(-c₀)+P/((N:ℝ)+1)

theorem clusterLambda_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (N : ℕ) (c : ℝ) :
    0 < clusterLambda P Q N c := by
  unfold clusterLambda
  apply lt_of_lt_of_le _ (le_max_left _ _)
  unfold gain
  positivity

theorem cluster_linear_from_rows {ω P Q e : ℝ} {N : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (he : 0 ≤ e) (hb : BddAbove (Set.range (Strip.K ω r)))
    (hup : ∀ q : ℕ, N < q →
      4*Real.pi^2*Strip.K ω r q ≤ clusterLambda P Q N W*(1+e))
    (hlo : ∃ q : ℕ, N < q ∧
      clusterLambda P Q N W*(1-e) ≤ 4*Real.pi^2*Strip.K ω r q) :
    |4*Real.pi^2*rho ω r N/clusterLambda P Q N W-1| ≤ e := by
  let D := clusterLambda P Q N W
  let a : ℝ := 4*Real.pi^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := clusterLambda_pos hP hQ N W
  have hR : rho ω r N ≤ D*(1+e)/a := by
    unfold rho Strip.phi
    apply ciSup_le
    intro q
    split
    next hq =>
      exact (le_div_iff₀ ha).2 (by simpa only [mul_comm (Strip.K ω r q)] using hup q (by exact_mod_cast hq))
    next => exact div_nonneg (mul_nonneg hD.le (by linarith)) ha.le
  obtain ⟨q,hq,hq₁⟩ := hlo
  have hq' := Strip.le_phi hb (x:=(N:ℝ)+1) (q:=q) (by exact_mod_cast hq)
  have hL : D*(1-e) ≤ a*rho ω r N := hq₁.trans (mul_le_mul_of_nonneg_left hq' ha.le)
  have hU : a*rho ω r N ≤ D*(1+e) := by
    have hx := (le_div_iff₀ ha).1 hR
    simpa only [mul_comm (rho ω r N)] using hx
  change |a*rho ω r N/D-1| ≤ e
  have hu := (div_le_iff₀ hD).2 (show a*rho ω r N ≤ (1+e)*D by simpa only [mul_comm D] using hU)
  have hl := (le_div_iff₀ hD).2 (show (1-e)*D ≤ a*rho ω r N by simpa only [mul_comm D] using hL)
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem cluster_nonlinear_from_tests {ω P Q η t e : ℝ} {N : ℕ}
    (a : Assumptions ω 2 1 r 0) (h : Shell.Regime ω 2 1 η r)
    (hP : 0 < P) (hQ : 0 < Q) (ht : 0 < t) (ht' : t ≤ Shell.small 2 η r) (he : 0 ≤ e)
    (hColumn : ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x = x →
      4*Real.pi^2*(t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤
        t*clusterLambda P Q N (C (clusterBudget P Q t))*(1+e))
    (hWitness : ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f = proj N g ∧
      2*(t*clusterLambda P Q N (C (clusterBudget P Q t)))*(1-e) ≤
        4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖) :
    |4*Real.pi^2*actualJ ω r 0 N (fun _ => True) t/
      (t*clusterLambda P Q N (C (clusterBudget P Q t)))-1| ≤ e ∧
    |4*Real.pi^2*actualB ω r 0 N (fun _ => True) t/
      (t*clusterLambda P Q N (C (clusterBudget P Q t)))-1| ≤ e := by
  let D := t*clusterLambda P Q N (C (clusterBudget P Q t))
  let k := 4*Real.pi^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hD : 0 < D := mul_pos ht (clusterLambda_pos hP hQ N _)
  let U := D*(1+e)/k
  let L := D*(1-e)/k
  have hU : 0 ≤ U := div_nonneg (mul_nonneg hD.le (by linarith)) hk.le
  have hcol (i : Hidden N) (x : X) (hx : ‖x‖ ≤ t) (hxp : proj i.L x = x) :
      (t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤ U := by
    apply (le_div_iff₀ hk).2
    have hh := hColumn i x hx hxp
    change k*(t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤ D*(1+e) at hh
    calc
      _ = k*(t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ := by ring
      _ ≤ _ := hh
  obtain ⟨f,g,hf,hg,hproj,hgap⟩ := hWitness
  have hlo : 2*L ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
    apply (mul_le_mul_iff_right₀ hk).mp
    have h' : k*(2*L) = 2*D*(1-e) := by
      rw [show k*(2*L) = 2*(k*L) by ring]
      dsimp only [L]
      rw [mul_div_cancel₀ _ hk.ne']
      ring
    rw [h']
    exact hgap
  have hb : L ≤ actualJ ω r 0 N (fun _ => True) t ∧
      actualJ ω r 0 N (fun _ => True) t ≤ actualB ω r 0 N (fun _ => True) t ∧
      actualB ω r 0 N (fun _ => True) t ≤ U := by
    apply Recovery.sandwich ⟨by simpa using ht.le,trivial⟩
    · intro f hf
      exact sharp_path_upper a h ht ht' hU hcol f hf.1
    · intro A s hs
      have hh := Recovery.pair_le ⟨hf,trivial⟩ ⟨hg,trivial⟩ hproj hs
      exact (mul_le_mul_iff_right₀ (by norm_num : 0 < (2:ℝ))).mp (by
        simpa only [mul_comm (2:ℝ)] using hlo.trans hh)
  have hrel (x : ℝ) (hx : L ≤ x) (hx' : x ≤ U) : |k*x/D-1| ≤ e := by
    have hu := (le_div_iff₀ hk).1 hx'
    have hl := (div_le_iff₀ hk).1 hx
    have hup' : k*x/D ≤ 1+e := (div_le_iff₀ hD).2 (by simpa only [mul_comm x,mul_comm D] using hu)
    have hlo' : 1-e ≤ k*x/D := (le_div_iff₀ hD).2 (by simpa only [mul_comm x,mul_comm D] using hl)
    exact abs_le.mpr ⟨by linarith only [hlo'],by linarith only [hup']⟩
  exact ⟨hrel _ hb.1 (hb.2.1.trans hb.2.2),hrel _ (hb.1.trans hb.2.1) hb.2.2⟩

end KAM.III.Profile
