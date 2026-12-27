import KAM.Supplement.DelayedConvergents
import KAM.Supplement.WideWitnessPrefix
import KAM.Supplement.ShiftPair
import KAM.III.ProfileShiftCoefficients

/-! Real affine columns at a fixed rotation and a general Diophantine constant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Recovery KAM.II.Transfer
open KAM.III KAM.III.Profile Filter Finset Set
open Wiener (X proj)
open scoped Topology ComplexConjugate

theorem wide_physical_test_column_gap {ω γ C t J : ℝ} {N : ℕ}
    (a : Assumptions ω 2 γ r 0) (reg : Shell.Regime ω 2 γ C r)
    (ht : t ≤ Shell.small 2 C r) (i : Hidden N) (g : X)
    (hg : ‖g‖ ≤ t) (hproj : proj N g = g)
    (hcost₁ : SingleCost ω ((1/128:ℝ)/i.L) J)
    (hcost₂ : SingleCost ω ((1/512:ℝ)/i.L) J) :
    ∀ z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖),
      ‖Hidden.v ω r 0 (g+z • i.H) i-Hidden.v ω r 0 g i‖ ≤
        (635000*120*Real.exp (8*Real.pi))*J^4*(i.L:ℝ)^(1-2*r)*|z| := by
  intro z hz
  let L := i.L
  let S := size (2/L) (Jet.unpack r i.H)
  let F (y : ℝ) := g+y • i.H
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr i.pos
  have hHg : observed (proj N) (fun _ => True) t g := ⟨hg,trivial,hproj⟩
  have hHun : ‖i.H‖ ≤ 1 := (cosine_norm i.pos i.z i.unit).le
  have hHid : proj N i.H = 0 := cosine_hidden i.high i.z i.unit
  have hLp : proj i.L g = g := by simpa only [hproj] using proj_embed i.high.le g
  have hH : proj i.L i.H = i.H := cosine_proj i.pos i.z i.unit
  have hF (y : ℝ) : proj i.L (F y)=F y := by unfold F; rw [map_add,map_smul,hLp,hH]
  have hFsmall (y : ℝ) (hy : |y| ≤ t-‖g‖) : ‖F y‖ ≤ t :=
    (hidden_feasible hHg hHun hHid hy).1.1
  have hZ : |z| ≤ t-‖g‖ := abs_le.mpr hz
  have hY (y : ℝ) (hy : y ∈ Set.Icc (-|z|) |z|) : ‖F y‖ ≤ t :=
    hFsmall y ((abs_le.mpr hy).trans hZ)
  let path (y : ℝ) := axis ω r 0 (F y)
  let v (y : ℝ) := Jet.unpack 0 (Hidden.v ω r 0 (F y) i)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|z|) |z|) (n : ℤ) :
      HasDerivAt (fun x => path x n) (v y n) y :=
    (readRow 0 n).hasFDerivAt.comp_hasDerivAt y (shift_deriv (column_at a reg ht i _ (hY y hy) (hF y)))
  have hPath := strip_path (t:=z) hd (fun y hy =>
    column_each reg a.irr (by norm_num : (0:ℝ)≤0) i.pos ((hY y hy).trans ht)
      (hF y) hH hcost₁)
  have hdiff := column_gap reg a.irr (by norm_num : (0:ℝ)≤0) i.pos
    ((hFsmall z hZ).trans ht) (hF z) (hg.trans ht) hLp hH hcost₂
  have hp : size ((1/64:ℝ)/L) (axis ω r 0 (F z)-axis ω r 0 g) ≤ 120*J^2*S*|z| := by
    simpa only [path,F,zero_smul,add_zero,S] using hPath.2
  have hnorm (x : X) : ‖x‖ = size 0 (Jet.unpack 0 x) := by
    rw [Jet.unpack_norm 0]
    simp [Wiener.size,Wiener.weight,size,Strip.mass,Strip.weight]
  rw [hnorm]
  change size 0 (Jet.unpack 0 (column ω r 0 (F z) i.H-column ω r 0 g i.H)) ≤ _
  refine ((hdiff.1.restrict (by positivity : 0 ≤ (1/256:ℝ)/L)).2.trans hdiff.2).trans ?_
  have hSource : S ≤ Real.exp (4*Real.pi)*(L:ℝ)^(-r) := cosine_source r i.pos i.z i.unit
  have hS : 0 ≤ S := size_nonneg _ _
  calc
    _ ≤ (635000*J^2*S*L)*(120*J^2*S*|z|) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (635000*120)*J^4*(L:ℝ)*(S^2)*|z| := by ring
    _ ≤ (635000*120)*J^4*(L:ℝ)*(Real.exp (4*Real.pi)*(L:ℝ)^(-r))^2*|z| := by
      gcongr
    _ = _ := by
      have hExp : (Real.exp (4*Real.pi))^2 = Real.exp (8*Real.pi) := by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      have hPow : (L:ℝ)*((L:ℝ)^(-r))^2 = (L:ℝ)^(1-2*r) := by
        rw [← Real.rpow_natCast ((L:ℝ)^(-r)) 2,← Real.rpow_mul hL.le]
        calc
          _ = (L:ℝ)^(1:ℝ)*(L:ℝ)^((-r)*(2:ℕ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hL]; congr 1; push_cast; ring
      rw [mul_pow,hExp,show (635000*120:ℝ)*J^4*(L:ℝ)*
        (Real.exp (8*Real.pi)*((L:ℝ)^(-r))^2)*|z|=
        (635000*120*Real.exp (8*Real.pi))*J^4*((L:ℝ)*((L:ℝ)^(-r))^2)*|z| by ring,hPow]

theorem wide_shift_pair_of_column_gap {ω γ C t E : ℝ} {N : ℕ}
    (a : Assumptions ω 2 γ r 0) (reg : Shell.Regime ω 2 γ C r)
    (ht : t ≤ Shell.small 2 C r) (i : Hidden N) (g : X)
    (hg : ‖g‖ ≤ t) (hproj : proj N g = g)
    (hgap : ∀ z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖),
      ‖Hidden.v ω r 0 (g+z • i.H) i-Hidden.v ω r 0 g i‖ ≤ E) :
    ∃ fplus fminus : X, ‖fplus‖ ≤ t ∧ ‖fminus‖ ≤ t ∧
      proj N fplus = g ∧ proj N fminus = g ∧
      2*((t-‖g‖)*(‖Hidden.v ω r 0 g i‖-E)) ≤
        ‖Shell.actual ω r 0 fplus-Shell.actual ω r 0 fminus‖ := by
  let b := t-‖g‖
  let fplus := g+b • i.H
  let fminus := g+(-b) • i.H
  have hb : 0 ≤ b := sub_nonneg.mpr hg
  have hHg : observed (proj N) (fun _ => True) t g := ⟨hg,trivial,hproj⟩
  have hHun : ‖i.H‖ ≤ 1 := (cosine_norm i.pos i.z i.unit).le
  have hHid : proj N i.H = 0 := cosine_hidden i.high i.z i.unit
  obtain ⟨h₁,h₁'⟩ := hidden_feasible hHg hHun hHid (z:=b) (abs_of_nonneg hb).le
  obtain ⟨h₂,h₂'⟩ := hidden_feasible hHg hHun hHid (z:=-b) (by rw [abs_neg,abs_of_nonneg hb])
  have hLp : proj i.L g = g := by simpa only [hproj] using proj_embed i.high.le g
  have hd (z : ℝ) (hz : z ∈ Set.Icc (-b) b) :
      HasDerivWithinAt (fun y => Shell.actual ω r 0 (g+y • i.H))
        (Hidden.v ω r 0 (g+z • i.H) i) (Set.Icc (-b) b) z := by
    have hF := (hidden_feasible hHg hHun hHid (show |z| ≤ b from abs_le.mpr hz)).1
    have hH : proj i.L i.H = i.H := cosine_proj i.pos i.z i.unit
    have hP : proj i.L (g+z • i.H)=g+z • i.H := by rw [map_add,map_smul,hLp,hH]
    exact (shift_deriv (column_at a reg ht i _ hF.1 hP)).hasDerivWithinAt
  have h := signed_estimate (Hidden.v ω r 0 g i) hb hd hgap
    (r:=‖Shell.actual ω r 0 fplus-Shell.actual ω r 0 fminus‖/2) (by dsimp [fplus,fminus]; linarith)
  refine ⟨fplus,fminus,h₁.1,h₂.1,h₁',h₂',?_⟩
  change 2*(b*(‖Hidden.v ω r 0 g i‖-E)) ≤ _
  linarith only [h]

theorem wide_shift_physical_pair {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ)
    {N : ℕ} (reg : Shell.Regime ω 2 h.γ C r) (ht : t ≤ Shell.small 2 C r)
    (i : Hidden N) (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ))
    (g : X) (hg : ‖g‖ ≤ t) (hproj : proj N g = g) :
    ∃ fplus fminus : X, ‖fplus‖ ≤ t ∧ ‖fminus‖ ≤ t ∧
      proj N fplus = g ∧ proj N fminus = g ∧
      2*((t-‖g‖)*(‖Hidden.v ω r 0 g i‖-
        (wideRealizationConstant h.H)*(h.Q j:ℝ)^4*(i.L:ℝ)^(1-2*r)*(t-‖g‖))) ≤
        ‖Shell.actual ω r 0 fplus-Shell.actual ω r 0 fminus‖ := by
  obtain ⟨h₁,h₂⟩ := wide_test_prefix_cost h j i.L i.pos hLQ
  apply wide_shift_pair_of_column_gap h.data reg ht i g hg hproj
  intro z hz
  refine (wide_physical_test_column_gap h.data reg ht i g hg hproj h₁ h₂ z hz).trans ?_
  rw [mul_pow,show (635000*120*Real.exp (8*Real.pi))*((wideTestInverseConstant h.H)^4*(h.Q j:ℝ)^4) =
    (wideRealizationConstant h.H)*(h.Q j:ℝ)^4 by unfold wideRealizationConstant; ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) (by unfold wideRealizationConstant; positivity)

theorem wide_axis_carrier_coeff {ω γ C : ℝ} (a : Assumptions ω 2 γ r 0)
    (reg : Shell.Regime ω 2 γ C r) {G : Wiener.X} (hG : ‖G‖ ≤ Shell.small 2 C r) (L i : ℤ) :
    carrier L (axis ω r 0 G) i =
      unitCoeff (fun x : ℝ => wave L (Shell.realLift (axis ω r 0 G) x)) i := by
  have hS := History.Loud.full_axis a reg hG
  have hR : RealSeq (axis ω r 0 G) := (Jet.unpack_real _ _).2
  have hh := (mem_carrier hS.mem le_rfl L).fourier le_rfl i
  simp_rw [wave_conjugate] at hh
  change unitCoeff (fun x : ℝ => eval (carrier L (axis ω r 0 G)) x) i = _ at hh
  have hF (x : ℝ) : eval (carrier L (axis ω r 0 G)) x =
      wave L (Shell.realLift (axis ω r 0 G) x) := by
    rw [eval_carrier hS.mem _ (by simp),Shell.axis_embedding hR]
  simp_rw [hF] at hh
  exact hh.symm

theorem wide_realization_theta_error {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
    0 ≤ δ ∧ δ ≤ 512*(h.P j:ℝ)^(-0.01:ℝ) := by
  obtain ⟨_,_,hθ⟩ := h.sparse_cluster_small_errors j
  have hg : 0.3<(1-golden) := by linarith [golden_bounds.2]
  have hpos : 0 < (1-golden) := by linarith only [hg]
  refine ⟨by positivity,?_⟩
  have H := div_le_div_of_nonneg_right hθ hpos.le
  refine (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤8)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  have hr : 0 ≤ (h.P j:ℝ)^(-0.01:ℝ) := by positivity
  nlinarith only [hr,mul_nonneg hr (show 0≤1-golden-0.3 by linarith only [hg])]

end KAM.Supplement
