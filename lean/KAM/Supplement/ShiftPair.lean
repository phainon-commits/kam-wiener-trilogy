import KAM.Supplement.Defs
import KAM.III.ProfileFlatRealization

/-! The indistinguishable pair with its common observation identified. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Recovery KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem shift_pair_of_column_gap {ω C t E : ℝ} {N : ℕ}
    (a : Assumptions ω 2 1 r 0) (reg : Shell.Regime ω 2 1 C r)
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

theorem shift_physical_pair {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {N : ℕ} (reg : Shell.Regime ω 2 1 C r) (ht : t ≤ Shell.small 2 C r)
    (i : Hidden N) (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ))
    (g : X) (hg : ‖g‖ ≤ t) (hproj : proj N g = g) :
    ∃ fplus fminus : X, ‖fplus‖ ≤ t ∧ ‖fminus‖ ≤ t ∧
      proj N fplus = g ∧ proj N fminus = g ∧
      2*((t-‖g‖)*(‖Hidden.v ω r 0 g i‖-
        realizationConstant*(h.Q j:ℝ)^4*(i.L:ℝ)^(1-2*r)*(t-‖g‖))) ≤
        ‖Shell.actual ω r 0 fplus-Shell.actual ω r 0 fminus‖ := by
  obtain ⟨h₁,h₂⟩ := test_prefix_cost h j i.L i.pos hLQ
  apply shift_pair_of_column_gap h.data reg ht i g hg hproj
  intro z hz
  refine (physical_test_column_gap h.data reg ht i g hg hproj h₁ h₂ z hz).trans ?_
  rw [mul_pow,show (635000*120*Real.exp (8*Real.pi))*(testInverseConstant^4*(h.Q j:ℝ)^4) =
    realizationConstant*(h.Q j:ℝ)^4 by unfold realizationConstant; ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) (by unfold realizationConstant; positivity)

/-- The zero-data test on the golden row uses two real forces on the original ball. -/
theorem shift_zero_pair_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {x : ℝ} (hx : x < W) :
    ∀ᶠ j in atTop,
      ∃ f g : X, ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f = 0 ∧ proj (cut (h.P j)) g = 0 ∧
        2 * scale (h.P j) (h.Q j) * x ≤
          ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨Creg,_,hsmall,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 1) r
  have reg := hreg h.data
  let A := 512*W
  let B := 4*Real.pi^2*realizationConstant
  have htTop : Tendsto (fun j => rad (h.P j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.004)).comp (Flow.p_top h)
  have hA : Tendsto (fun j => A*(h.P j:ℝ)^(-0.01:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.01)).comp (Flow.p_top h)).const_mul A
  have hB : Tendsto (fun j => B*(h.P j:ℝ)^(-c₀)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num [c₀] : (0:ℝ) < c₀)).comp
        (Flow.p_top h)).const_mul B
  have heTop : Tendsto (fun j => A*(h.P j:ℝ)^(-0.01:ℝ) + B*(h.P j:ℝ)^(-c₀))
      atTop (𝓝 0) := by simpa only [add_zero] using hA.add hB
  have hs : ∀ᶠ j in atTop, rad (h.P j) < Shell.small 2 Creg r :=
    htTop.eventually (eventually_lt_nhds hsmall)
  have hunit : ∀ᶠ j in atTop, rad (h.P j) < 1 :=
    htTop.eventually (eventually_lt_nhds (by norm_num))
  have hLate : ∀ᶠ j in atTop,
      A*(h.P j:ℝ)^(-0.01:ℝ) + B*(h.P j:ℝ)^(-c₀) < W-x :=
    heTop.eventually (eventually_lt_nhds (sub_pos.mpr hx))
  filter_upwards [crossover_bracket h, hs, hunit, hLate] with j hj hfit hunit hjErr
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let t := rad (h.P j)
  let k := crossoverK (h.P j)
  let N := cut (h.P j)
  let q := h.Q j+h.P j
  have hPn : 0 < h.P j := SparsePairs.den_pos hw _
  have hP : 1 ≤ P := Nat.one_le_cast.mpr hPn
  have hPQn : h.P j ≤ h.Q j := hj.1.trans hj.2
  have hPQ : P ≤ Q := Nat.cast_le.mpr hPQn
  have hQ := (zero_lt_one.trans_le hP).trans_le hPQ
  have ht : 0 < t := Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _
  have hk : 0 < k := hPn.trans_le hj.1
  have hN : N + 1 = k := Nat.sub_add_cancel hk
  have hNQ : N < h.Q j := Nat.lt_of_succ_le (hN.trans_le hj.2)
  have hq : N < q := hNQ.trans_le (Nat.le_add_right _ _)
  have hqQ : Q ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hLQ : (q : ℝ) ≤ 2*Q := by
    have hq' : q ≤ 2*h.Q j := by dsimp [q]; omega
    change (q : ℝ) ≤ 2*(h.Q j : ℝ)
    exact_mod_cast hq'
  let i : Hidden N := ⟨q,hq,1,norm_one⟩
  obtain ⟨f,g,hf,hg,hf0,hg0,hgap⟩ := shift_physical_pair h j reg hfit.le i hLQ 0
    (by simpa only [norm_zero] using ht.le) (map_zero _)
  have hFlat : ‖Hidden.v ω r 0 0 i‖ = Strip.K ω r q := by
    simpa only [Hidden.v,Hidden.H,i,sub_zero] using
      (cosine_gain reg hw (by norm_num : (0:ℝ) ≤ 0) i.pos 1 norm_one)
  rw [norm_zero,sub_zero,hFlat] at hgap
  let u := CF.pair hw (h.index j+1)
  let fee := 8*(P/Q+|clusterTheta u-golden|/(1-golden))
  obtain ⟨ha,_,hc⟩ := sparse_cluster_small_errors h j
  have hden : (0.3:ℝ) ≤ 1-golden := by linarith [golden_bounds.2]
  have hfee : fee ≤ 512*P^(-0.01:ℝ) := by
    unfold fee
    have h₁ := div_le_div_of_nonneg_left (abs_nonneg (clusterTheta u-golden)) (by norm_num) hden
    have h₂ := div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ)≤0.3)
    change P/Q ≤ 2*P^(-0.01:ℝ) at ha
    change |clusterTheta u-golden|/0.3 ≤ (16*P^(-0.01:ℝ))/0.3 at h₂
    have hh := h₁.trans (h₂.trans_eq (show _ = (160/3:ℝ)*P^(-0.01:ℝ) by ring))
    linarith only [ha,hh,(by positivity : 0 ≤ P^(-0.01:ℝ))]
  have hrow : W*Q^(2-r)*(1-fee) ≤ 4*Real.pi^2*Strip.K ω r q := by
    simpa only [mul_comm W] using Q_add_P_test h j
  have ho := golden_test_error hP hPQ hqQ
  have ho' : 4*Real.pi^2*realizationConstant*Q^4*(q:ℝ)^(1-2*r)*t ≤
      (B*P^(-c₀))*Q^(2-r) := by
    have h₀ := mul_le_mul_of_nonneg_left hunit.le
      (show 0 ≤ 4*Real.pi^2*realizationConstant*Q^4*(q:ℝ)^(1-2*r) by
        positivity [realizationConstant_nonneg])
    calc
      _ ≤ (4*Real.pi^2*realizationConstant*Q^4*(q:ℝ)^(1-2*r))*1 := h₀
      _ = B*(Q^4*(q:ℝ)^(1-2*r)) := by unfold B; ring
      _ ≤ B*(P^(-c₀)*Q^(2-r)) := mul_le_mul_of_nonneg_left ho
        (by unfold B; positivity [realizationConstant_nonneg])
      _ = _ := by ring
  have hW : 0 ≤ W := weight_nonneg 1
  have hR : 0 ≤ Q^(2-r) := by positivity
  have hp : W*fee+B*P^(-c₀) ≤ W-x := by
    have hmul := mul_le_mul_of_nonneg_left hfee hW
    change A*P^(-0.01:ℝ)+B*P^(-c₀) < W-x at hjErr
    exact ((show W*fee+B*P^(-c₀) ≤ A*P^(-0.01:ℝ)+B*P^(-c₀) by
      unfold A
      nlinarith only [hmul])).trans hjErr.le
  have hCol : x*Q^(2-r) ≤ 4*Real.pi^2*
      (Strip.K ω r q-realizationConstant*Q^4*(q:ℝ)^(1-2*r)*t) := by
    have hs := mul_le_mul_of_nonneg_right hp hR
    nlinarith only [hs,hrow,ho']
  have hπ : 0 < 4*Real.pi^2 := by positivity
  have hDiv : x*Q^(2-r)/(4*Real.pi^2) ≤
      Strip.K ω r q-realizationConstant*Q^4*(q:ℝ)^(1-2*r)*t :=
    (div_le_iff₀ hπ).mpr (by simpa only [mul_comm] using hCol)
  have hBound := mul_le_mul_of_nonneg_left hDiv (show 0 ≤ 2*t by positivity)
  refine ⟨f,g,hf,hg,hf0,hg0,?_⟩
  have he : 2 * scale (h.P j) (h.Q j) * x = 2*t*(x*Q^(2-r)/(4*Real.pi^2)) := by
    unfold scale t Q
    ring
  rw [he]
  exact hBound.trans (by simpa only [mul_assoc] using hgap)

end KAM.Supplement
