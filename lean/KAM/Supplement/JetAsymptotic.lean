import KAM.Supplement.JetUniform
import KAM.Supplement.Defs

/-! The physical cutoff lies inside the range on which the strip bootstrap
remainder tends to zero. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

theorem jet_rad_tendsto {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) :
    Tendsto (fun j => rad (sp.P j)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.004)).comp (Flow.p_top sp)

theorem jet_crossover_seed_ok {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (J : ℝ) : ∀ᶠ j in atTop,
    J*rad (sp.P j) ≤ 1/2 ∧ (J*rad (sp.P j))^2200*(cut (sp.P j):ℝ)^4 ≤ 1 := by
  have hT : Tendsto (fun j => J*rad (sp.P j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (jet_rad_tendsto sp)
  have hT' : Tendsto (fun j => (16*J^2200)*(sp.P j:ℝ)^(-1.92:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1.92)).comp (Flow.p_top sp))
  filter_upwards [(tendsto_order.mp hT).2 (1/2) (by norm_num),
    (tendsto_order.mp hT').2 1 zero_lt_one, Profile.crossover_bracket sp] with j hSmall hSmall' hj
  refine ⟨hSmall.le,?_⟩
  let P : ℝ := sp.P j
  have hP : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ : (sp.Q j:ℝ) ≤ 2*P^(1.72:ℝ) := (sp.Q_bounds j).2
  have hCut : (cut (sp.P j):ℝ) ≤ sp.Q j := Nat.cast_le.mpr (Nat.sub_le _ _ |>.trans hj.2)
  have hfour : (cut (sp.P j):ℝ)^4 ≤ (2*P^(1.72:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (hCut.trans hQ) _
  refine ((mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ (J*rad (sp.P j))^2200)).trans_eq ?_).trans
    hSmall'.le
  change (J*(P^(-0.004:ℝ)))^2200*(2*P^(1.72:ℝ))^4 = (16*J^2200)*P^(-1.92:ℝ)
  rw [mul_pow,mul_pow,
    show (P^(-0.004:ℝ))^2200 = P^(-8.8:ℝ) by
      rw [← Real.rpow_natCast (P^(-0.004:ℝ)) 2200,← Real.rpow_mul hP.le]; norm_num,
    show (P^(1.72:ℝ))^4 = P^(6.88:ℝ) by
      rw [← Real.rpow_natCast (P^(1.72:ℝ)) 4,← Real.rpow_mul hP.le]; norm_num]
  calc
    _ = 16*J^2200*(P^(-8.8:ℝ)*P^(6.88:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hP]; norm_num

theorem jet_uniform_crossover {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      jetGood (cut (sp.P j)) (jetU ω G) (1/128) (K*jetA ω G (cut (sp.P j))) ∧
        jetGood (cut (sp.P j)) (jetV ω G) (1/128) (K*jetC ω G (cut (sp.P j))) := by
  obtain ⟨K,J,hK,_,hPhys⟩ := jet_uniform sp reg
  refine ⟨K,hK,?_⟩
  filter_upwards [jet_crossover_seed_ok sp J,
    (tendsto_order.mp (jet_rad_tendsto sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hj ht
  exact fun G hG => hPhys G _ _ hG ht.le hj.1 hj.2

end KAM.Supplement
