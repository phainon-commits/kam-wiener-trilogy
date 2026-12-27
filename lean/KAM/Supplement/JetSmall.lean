import KAM.Supplement.JetSmallRates
import KAM.Supplement.JetSlice

/-! Physical linearization above `P^.8` in the small-displacement case. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

theorem jet_small_linear {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let P := sp.P j
      let N := cut P
      let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
      let u := axis ω r 0 (proj N G)-axis ω r 0 (proj H G) - flat ω (Jet.unpack r (proj N G-proj H G))
      H ≤ N → jetA ω G N ≤ (P:ℝ)^(-1.147:ℝ) →
        Mem 0 u ∧ (sp.Q j:ℝ)*size 0 u ≤ K*(P:ℝ)^(-0.000599:ℝ) := by
  obtain ⟨K₀,hK₀,hUG⟩ := jet_uniform_crossover sp reg
  obtain ⟨K₁,hK₁,hCost⟩ := jet_refined_single sp
  let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
  let K := 8*C₁*K₁^2*K₀
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hUG,Profile.crossover_bracket sp,
    (tendsto_order.mp (jet_rad_tendsto sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hUG hCut hR
  intro G hG
  dsimp only
  intro HN hA
  let P := sp.P j
  let Q := sp.Q j
  let p : ℝ := P
  let N := cut P
  let H := ⌊p^(0.8:ℝ)⌋₊
  let B := K₀*jetA ω G N
  have hQN : (N:ℝ) ≤ 2*(Q:ℝ) :=
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hCut.2)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hu := jet_slice_error reg sp HN j hQN (hG.trans hR.le) (hCost j) (hUG G hG).1
  refine ⟨hu.1,(mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _)).trans ?_⟩
  let b n := C₁*(K₁*jetScale P Q (n+1))^2*jetMass G (n+1)*((n+1:ℕ):ℝ)*B
  change (Q:ℝ)*(∑ n ∈ Finset.Ico H N, b n) ≤ K*p^(-0.000599:ℝ)
  have hQ := (sp.Q_bounds j).2
  have hp : 0 < P := SparsePairs.den_pos hw _
  have hT : 0 < rad P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _
  apply le_of_mul_le_mul_right _ hT
  rw [mul_right_comm,Finset.mul_sum]
  let ca := C₁*K₁^2*K₀
  let E := p^(-0.000599:ℝ)
  have hca : 0 ≤ ca := by dsimp [ca]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hRow (i : ℕ) (hi : i ∈ Finset.Ico H N) :
      ((Q:ℝ)*rad P)*b i ≤ K*E*(((i+1:ℕ):ℝ)^r*jetMass G (i+1)) := by
    have hiH : p^(0.8:ℝ) ≤ ((i+1:ℕ):ℝ) := (Nat.lt_floor_add_one _).le.trans (by
      change (H:ℝ)+1 ≤ ((i+1:ℕ):ℝ)
      rw [Nat.cast_succ]
      exact add_le_add (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) le_rfl)
    have hP := jet_small_power hp (Nat.succ_pos i) hQ hiH
    have hMass := jetMass_nonneg G (i+1)
    have hh := mul_le_mul_of_nonneg_right hA (show 0 ≤ (Q:ℝ)*rad P * C₁ *
      (K₁*jetScale P Q (i+1))^2*jetMass G (i+1)*((i+1:ℕ):ℝ)*K₀ by positivity)
    have hh' := mul_le_mul_of_nonneg_left hP (show 0 ≤ ca*jetMass G (i+1) by positivity)
    dsimp [b,B,ca,K,E] at hh hh' ⊢
    unfold rad Profile.crossoverT at hh ⊢
    nlinarith only [hh,hh']
  refine (Finset.sum_le_sum hRow).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le hE)
  refine le_trans ?_ ((Wiener.proj_norm N G).trans hG)
  rw [← jetMass_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    (fun i _ _ => mul_nonneg (by positivity) (jetMass_nonneg _ _))

end KAM.Supplement
